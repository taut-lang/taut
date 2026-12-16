//! Pass-5 0-Byte Ghost Record Erasure & Trivial SIMD Wrapper Inlining.
//! Split from `lower_interfaces/mod.rs` (`H15`).

use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn erase_ghost_records_in_block(
    blk: &mut Block,
    ghost_records: &BTreeSet<String>,
    fn_ghost_param_idxs: &BTreeMap<String, BTreeSet<usize>>,
    fn_ghost_ret_names: &BTreeSet<String>,
    fn_is_pure_no_inout: &BTreeSet<String>,
    erased_ghost_fns: &BTreeSet<String>,
    erased_locals: &mut BTreeSet<String>,
    drop_tail: bool,
    is_ghost_ty: &dyn Fn(&TypeExpr) -> bool,
) {
    let saved = erased_locals.clone();
    let mut new_stmts = Vec::with_capacity(blk.stmts.len());
    for mut s in std::mem::take(&mut blk.stmts) {
        match &mut s {
            Stmt::Assert { proof: Some(_), .. } | Stmt::Ghost { .. } => {
                continue;
            }
            Stmt::Assert { cond, proof: None, .. }
                if matches!(&cond.kind, ExprKind::Block(b) if b.tail.is_some()) =>
            {
                continue;
            }
            Stmt::Let {
                name,
                ty,
                value,
                span,
                ..
            } => {
                let val_is_ghost_lit = matches!(
                    &value.kind,
                    ExprKind::RecordLit { name: rn, .. } if ghost_records.contains(rn)
                ) || matches!(&value.kind, ExprKind::Ident(id) if erased_locals.contains(id));
                let val_is_ghost_call = match &value.kind {
                    ExprKind::Call { callee, .. } => match &callee.kind {
                        ExprKind::Ident(cn) => fn_ghost_ret_names.contains(cn),
                        _ => false,
                    },
                    _ => false,
                };
                if ty.as_ref().is_some_and(is_ghost_ty) || val_is_ghost_lit || val_is_ghost_call {
                    erased_locals.insert(name.clone());
                    // If the RHS is an impure / `inout` call returning a ghost linear token
                    // (e.g. `let tok = reserve(inv, 5)`), keep the side-effecting call as a
                    // void statement while erasing the token binding to 0 bytes!
                    if let ExprKind::Call { callee, .. } = &value.kind {
                        if let ExprKind::Ident(cn) = &callee.kind {
                            if !fn_is_pure_no_inout.contains(cn)
                                && cn != "reveal"
                                && !erased_ghost_fns.contains(cn)
                            {
                                erase_ghost_records_in_expr(
                                    value,
                                    ghost_records,
                                    fn_ghost_param_idxs,
                                    fn_ghost_ret_names,
                                    fn_is_pure_no_inout,
                                    erased_ghost_fns,
                                    erased_locals,
                                    is_ghost_ty,
                                );
                                new_stmts.push(Stmt::Expr {
                                    expr: value.clone(),
                                    is_discard: false,
                                    span: *span,
                                });
                            }
                        }
                    }
                    continue;
                }
                erased_locals.remove(name);
                erase_ghost_records_in_expr(
                    value,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::LetTuple { value, .. } => {
                erase_ghost_records_in_expr(
                    value,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::LetRecord { ty, fields, value, .. } => {
                if is_ghost_ty(ty) {
                    for (_, bname, _) in fields {
                        if bname != "_" {
                            erased_locals.insert(bname.clone());
                        }
                    }
                    continue;
                }
                for (_, bname, _) in fields {
                    erased_locals.remove(bname);
                }
                erase_ghost_records_in_expr(
                    value,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::Assign { target, value, .. } => {
                if let ExprKind::Ident(v) = &target.kind {
                    if erased_locals.contains(v) {
                        continue;
                    }
                }
                erase_ghost_records_in_expr(
                    target,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                erase_ghost_records_in_expr(
                    value,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::Return { value, .. } => {
                if drop_tail {
                    if let Some(v) = value {
                        let keep_call = match &v.kind {
                            ExprKind::Call { callee, .. } => match &callee.kind {
                                ExprKind::Ident(cn) => {
                                    !fn_is_pure_no_inout.contains(cn)
                                        && cn != "reveal"
                                        && !erased_ghost_fns.contains(cn)
                                }
                                _ => false,
                            },
                            _ => false,
                        };
                        if keep_call {
                            erase_ghost_records_in_expr(
                                v,
                                ghost_records,
                                fn_ghost_param_idxs,
                                fn_ghost_ret_names,
                                fn_is_pure_no_inout,
                                erased_ghost_fns,
                                erased_locals,
                                is_ghost_ty,
                            );
                            let sp = v.span;
                            new_stmts.push(Stmt::Expr {
                                expr: v.clone(),
                                is_discard: false,
                                span: sp,
                            });
                        }
                    }
                    *value = None;
                } else if let Some(v) = value {
                    erase_ghost_records_in_expr(
                        v,
                        ghost_records,
                        fn_ghost_param_idxs,
                        fn_ghost_ret_names,
                        fn_is_pure_no_inout,
                        erased_ghost_fns,
                        erased_locals,
                        is_ghost_ty,
                    );
                }
                new_stmts.push(s);
            }
            Stmt::Assert { cond, .. } => {
                erase_ghost_records_in_expr(
                    cond,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::Expr { expr, .. } => {
                if matches!(
                    &expr.kind,
                    ExprKind::Call { callee, .. }
                        if matches!(&callee.kind, ExprKind::Ident(cn) if cn == "reveal" || erased_ghost_fns.contains(cn))
                ) {
                    continue;
                }
                if matches!(
                    &expr.kind,
                    ExprKind::RecordLit { name: rn, .. } if ghost_records.contains(rn)
                ) || matches!(&expr.kind, ExprKind::Ident(id) if erased_locals.contains(id))
                {
                    continue;
                }
                erase_ghost_records_in_expr(
                    expr,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                erase_ghost_records_in_block(
                    body,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    false,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::While { cond, body, .. } => {
                erase_ghost_records_in_expr(
                    cond,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                erase_ghost_records_in_block(
                    body,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    false,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::For { iter, body, .. } => {
                erase_ghost_records_in_expr(
                    iter,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                erase_ghost_records_in_block(
                    body,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    false,
                    is_ghost_ty,
                );
                new_stmts.push(s);
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    erase_ghost_records_in_expr(
                        v,
                        ghost_records,
                        fn_ghost_param_idxs,
                        fn_ghost_ret_names,
                        fn_is_pure_no_inout,
                        erased_ghost_fns,
                        erased_locals,
                        is_ghost_ty,
                    );
                }
                new_stmts.push(s);
            }
            Stmt::Continue { .. } => new_stmts.push(s),
        }
    }
    blk.stmts = new_stmts;
    if let Some(mut tail) = blk.tail.take() {
        let is_erased_call = matches!(
            &tail.kind,
            ExprKind::Call { callee, .. }
                if matches!(&callee.kind, ExprKind::Ident(cn) if cn == "reveal" || erased_ghost_fns.contains(cn))
        );
        if is_erased_call {
            // Erase tail call to a 0-byte ghost fn or ghost-record method completely!
        } else if drop_tail {
            let keep_call = match &tail.kind {
                ExprKind::Call { callee, .. } => match &callee.kind {
                    ExprKind::Ident(cn) => {
                        !fn_is_pure_no_inout.contains(cn)
                            && cn != "reveal"
                            && !erased_ghost_fns.contains(cn)
                    }
                    _ => false,
                },
                _ => false,
            };
            if keep_call {
                erase_ghost_records_in_expr(
                    &mut tail,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
                let sp = tail.span;
                blk.stmts.push(Stmt::Expr {
                    expr: *tail,
                    is_discard: false,
                    span: sp,
                });
            }
        } else {
            erase_ghost_records_in_expr(
                &mut tail,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
            blk.tail = Some(tail);
        }
    }
    *erased_locals = saved;
}

#[allow(clippy::too_many_arguments)]
fn erase_ghost_records_in_expr(
    expr: &mut Expr,
    ghost_records: &BTreeSet<String>,
    fn_ghost_param_idxs: &BTreeMap<String, BTreeSet<usize>>,
    fn_ghost_ret_names: &BTreeSet<String>,
    fn_is_pure_no_inout: &BTreeSet<String>,
    erased_ghost_fns: &BTreeSet<String>,
    erased_locals: &mut BTreeSet<String>,
    is_ghost_ty: &dyn Fn(&TypeExpr) -> bool,
) {
    match &mut expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(cname) = &callee.kind {
                if let Some(gidxs) = fn_ghost_param_idxs.get(cname) {
                    let mut kept = Vec::with_capacity(args.len());
                    for (idx, a) in std::mem::take(args).into_iter().enumerate() {
                        if !gidxs.contains(&idx) {
                            kept.push(a);
                        }
                    }
                    *args = kept;
                }
            }
            erase_ghost_records_in_expr(
                callee,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
            for a in args {
                erase_ghost_records_in_expr(
                    &mut a.value,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            erase_ghost_records_in_expr(
                left,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
            erase_ghost_records_in_expr(
                right,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => {
            erase_ghost_records_in_expr(
                e,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
        }
        ExprKind::Index { target, index } => {
            erase_ghost_records_in_expr(
                target,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
            erase_ghost_records_in_expr(
                index,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                erase_ghost_records_in_expr(
                    v,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            erase_ghost_records_in_expr(
                base,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
            for (_, v) in fields {
                erase_ghost_records_in_expr(
                    v,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                erase_ghost_records_in_expr(
                    e,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            erase_ghost_records_in_expr(
                cond,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
            erase_ghost_records_in_block(
                then_block,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                false,
                is_ghost_ty,
            );
            if let Some(eb) = else_branch {
                erase_ghost_records_in_expr(
                    eb,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            erase_ghost_records_in_expr(
                scrutinee,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    erase_ghost_records_in_expr(
                        g,
                        ghost_records,
                        fn_ghost_param_idxs,
                        fn_ghost_ret_names,
                        fn_is_pure_no_inout,
                        erased_ghost_fns,
                        erased_locals,
                        is_ghost_ty,
                    );
                }
                erase_ghost_records_in_expr(
                    &mut arm.body,
                    ghost_records,
                    fn_ghost_param_idxs,
                    fn_ghost_ret_names,
                    fn_is_pure_no_inout,
                    erased_ghost_fns,
                    erased_locals,
                    is_ghost_ty,
                );
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            erase_ghost_records_in_block(
                b,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                false,
                is_ghost_ty,
            );
        }
        ExprKind::Lambda { body, .. } => {
            erase_ghost_records_in_expr(
                body,
                ghost_records,
                fn_ghost_param_idxs,
                fn_ghost_ret_names,
                fn_is_pure_no_inout,
                erased_ghost_fns,
                erased_locals,
                is_ghost_ty,
            );
        }
        _ => {}
    }
}

#[derive(Clone)]
enum SimdWrapArg {
    Param(usize),
    IntConst(i64),
}

pub(super) fn inline_trivial_simd_wrappers(items: &mut [Item]) {
    let mut wrappers: BTreeMap<String, (String, usize, Vec<SimdWrapArg>)> = BTreeMap::new();
    for item in items.iter() {
        let Item::Fn(f) = item else { continue };
        if !f.name.starts_with("__m__") || f.params.iter().any(|p| p.is_inout) {
            continue;
        }
        if !f.body.stmts.is_empty() {
            continue;
        }
        let Some(Expr {
            kind: ExprKind::Call { callee, args },
            ..
        }) = f.body.tail.as_deref()
        else {
            continue;
        };
        let ExprKind::Ident(cname) = &callee.kind else {
            continue;
        };
        if !cname.starts_with("simd_") {
            continue;
        }
        let mut mapped = Vec::with_capacity(args.len());
        let mut ok = true;
        for a in args {
            match &a.value.kind {
                ExprKind::Ident(pn) => {
                    if let Some(pidx) = f.params.iter().position(|p| &p.name == pn) {
                        mapped.push(SimdWrapArg::Param(pidx));
                    } else {
                        ok = false;
                        break;
                    }
                }
                ExprKind::Int(k) => mapped.push(SimdWrapArg::IntConst(*k)),
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            wrappers.insert(f.name.clone(), (cname.clone(), f.params.len(), mapped));
        }
    }
    if wrappers.is_empty() {
        return;
    }
    for item in items.iter_mut() {
        if let Item::Fn(f) = item {
            rewrite_simd_wrappers_block(&mut f.body, &wrappers);
        }
    }
}

fn rewrite_simd_wrappers_block(
    blk: &mut Block,
    wrappers: &BTreeMap<String, (String, usize, Vec<SimdWrapArg>)>,
) {
    for st in &mut blk.stmts {
        match st {
            Stmt::Let { value, .. } => rewrite_simd_wrappers_expr(value, wrappers),
            Stmt::Assign { target, value, .. } => {
                rewrite_simd_wrappers_expr(target, wrappers);
                rewrite_simd_wrappers_expr(value, wrappers);
            }
            Stmt::While { cond, body, .. } => {
                rewrite_simd_wrappers_expr(cond, wrappers);
                rewrite_simd_wrappers_block(body, wrappers);
            }
            Stmt::For { iter, body, .. } => {
                rewrite_simd_wrappers_expr(iter, wrappers);
                rewrite_simd_wrappers_block(body, wrappers);
            }
            Stmt::Defer { body, .. } => rewrite_simd_wrappers_block(body, wrappers),
            Stmt::Return { value: Some(v), .. } => rewrite_simd_wrappers_expr(v, wrappers),
            Stmt::Break { value: Some(v), .. } => rewrite_simd_wrappers_expr(v, wrappers),
            Stmt::Expr { expr: e, .. } => rewrite_simd_wrappers_expr(e, wrappers),
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        rewrite_simd_wrappers_expr(t, wrappers);
    }
}

fn rewrite_simd_wrappers_expr(
    expr: &mut Expr,
    wrappers: &BTreeMap<String, (String, usize, Vec<SimdWrapArg>)>,
) {
    match &mut expr.kind {
        ExprKind::Call { callee, args } => {
            rewrite_simd_wrappers_expr(callee, wrappers);
            for a in args.iter_mut() {
                rewrite_simd_wrappers_expr(&mut a.value, wrappers);
            }
            if let ExprKind::Ident(wname) = &callee.kind {
                if let Some((cname, expected_arity, mapping)) = wrappers.get(wname) {
                    if args.len() == *expected_arity && args.iter().all(|a| a.name.is_none()) {
                        let old_args = std::mem::take(args);
                        let mut new_args = Vec::with_capacity(mapping.len());
                        for m in mapping {
                            match m {
                                SimdWrapArg::Param(idx) => {
                                    new_args.push(old_args[*idx].clone());
                                }
                                SimdWrapArg::IntConst(k) => {
                                    new_args.push(CallArg {
                                        name: None,
                                        value: Expr {
                                            kind: ExprKind::Int(*k),
                                            span: expr.span,
                                            id: NodeId::default(),
                                        },
                                    });
                                }
                            }
                        }
                        callee.kind = ExprKind::Ident(cname.clone());
                        *args = new_args;
                    }
                }
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            rewrite_simd_wrappers_expr(left, wrappers);
            rewrite_simd_wrappers_expr(right, wrappers);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::MatchPred { scrutinee: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner) => rewrite_simd_wrappers_expr(inner, wrappers),
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            rewrite_simd_wrappers_expr(target, wrappers);
        }
        ExprKind::Index { target, index } => {
            rewrite_simd_wrappers_expr(target, wrappers);
            rewrite_simd_wrappers_expr(index, wrappers);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                rewrite_simd_wrappers_expr(e, wrappers);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => rewrite_simd_wrappers_expr(value, wrappers),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                rewrite_simd_wrappers_expr(v, wrappers);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            rewrite_simd_wrappers_expr(base, wrappers);
            for (_, v) in fields {
                rewrite_simd_wrappers_expr(v, wrappers);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            rewrite_simd_wrappers_expr(cond, wrappers);
            rewrite_simd_wrappers_block(then_block, wrappers);
            if let Some(eb) = else_branch {
                rewrite_simd_wrappers_expr(eb, wrappers);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            rewrite_simd_wrappers_expr(scrutinee, wrappers);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    rewrite_simd_wrappers_expr(g, wrappers);
                }
                rewrite_simd_wrappers_expr(&mut arm.body, wrappers);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            rewrite_simd_wrappers_block(b, wrappers);
        }
        ExprKind::Lambda { body, .. } => rewrite_simd_wrappers_expr(body, wrappers),
        _ => {}
    }
}
