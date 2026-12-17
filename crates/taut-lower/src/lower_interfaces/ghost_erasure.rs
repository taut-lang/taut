//! Pass-5 0-Byte Ghost Record Erasure & Trivial SIMD Wrapper Inlining.
//! Split from `lower_interfaces/mod.rs` (`H15`).

use super::*;

struct GhostRecordEraser<'a> {
    ghost_records: &'a BTreeSet<String>,
    fn_ghost_param_idxs: &'a BTreeMap<String, BTreeSet<usize>>,
    fn_ghost_ret_names: &'a BTreeSet<String>,
    fn_is_pure_no_inout: &'a BTreeSet<String>,
    erased_ghost_fns: &'a BTreeSet<String>,
    erased_locals: &'a mut BTreeSet<String>,
    drop_tail: bool,
    is_ghost_ty: &'a dyn Fn(&TypeExpr) -> bool,
}

impl GhostRecordEraser<'_> {
    fn is_erased_call(&self, expr: &Expr) -> bool {
        matches!(
            &expr.kind,
            ExprKind::Call { callee, .. }
                if matches!(
                    &callee.kind,
                    ExprKind::Ident(cn) if cn == "reveal" || self.erased_ghost_fns.contains(cn)
                )
        )
    }

    fn is_kept_impure_call(&self, expr: &Expr) -> bool {
        matches!(
            &expr.kind,
            ExprKind::Call { callee, .. }
                if matches!(
                    &callee.kind,
                    ExprKind::Ident(cn)
                        if !self.fn_is_pure_no_inout.contains(cn)
                            && cn != "reveal"
                            && !self.erased_ghost_fns.contains(cn)
                )
        )
    }
}

impl AstMutVisitor for GhostRecordEraser<'_> {
    fn visit_type_expr_mut(&mut self, _ty: &mut TypeExpr) {}
    fn visit_pattern_mut(&mut self, _pat: &mut Pattern) {}

    fn visit_block_mut(&mut self, blk: &mut Block) {
        let drop_tail = std::mem::replace(&mut self.drop_tail, false);
        let saved = self.erased_locals.clone();
        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        for mut s in std::mem::take(&mut blk.stmts) {
            match &mut s {
                Stmt::Assert { proof: Some(_), .. } | Stmt::Ghost { .. } => continue,
                Stmt::Assert { cond, proof: None, .. }
                    if matches!(&cond.kind, ExprKind::Block(b) if b.tail.is_some()) =>
                {
                    continue;
                }
                Stmt::Let { name, ty, value, span, .. } => {
                    let val_is_ghost_lit = matches!(
                        &value.kind,
                        ExprKind::RecordLit { name: rn, .. } if self.ghost_records.contains(rn)
                    ) || matches!(&value.kind, ExprKind::Ident(id) if self.erased_locals.contains(id));
                    let val_is_ghost_call = matches!(
                        &value.kind,
                        ExprKind::Call { callee, .. }
                            if matches!(&callee.kind, ExprKind::Ident(cn) if self.fn_ghost_ret_names.contains(cn))
                    );
                    if ty.as_ref().is_some_and(self.is_ghost_ty) || val_is_ghost_lit || val_is_ghost_call {
                        self.erased_locals.insert(name.clone());
                        // Keep impure / `inout` calls returning a ghost linear token
                        // (e.g. `let tok = reserve(inv, 5)`) as a void statement while erasing the binding to 0 bytes.
                        if self.is_kept_impure_call(value) {
                            self.visit_expr_mut(value);
                            new_stmts.push(Stmt::Expr {
                                expr: value.clone(),
                                is_discard: false,
                                span: *span,
                            });
                        }
                        continue;
                    }
                    self.erased_locals.remove(name);
                    self.visit_expr_mut(value);
                    new_stmts.push(s);
                }
                Stmt::LetTuple { names, value, .. } => {
                    for n in names {
                        if n != "_" {
                            self.erased_locals.remove(n);
                        }
                    }
                    self.visit_expr_mut(value);
                    new_stmts.push(s);
                }
                Stmt::LetRecord { ty, fields, value, .. } => {
                    if (self.is_ghost_ty)(ty) {
                        for (_, bname, _) in fields {
                            if bname != "_" {
                                self.erased_locals.insert(bname.clone());
                            }
                        }
                        continue;
                    }
                    for (_, bname, _) in fields {
                        self.erased_locals.remove(bname);
                    }
                    self.visit_expr_mut(value);
                    new_stmts.push(s);
                }
                Stmt::Assign { target, value, .. } => {
                    if matches!(&target.kind, ExprKind::Ident(v) if self.erased_locals.contains(v)) {
                        continue;
                    }
                    self.visit_expr_mut(target);
                    self.visit_expr_mut(value);
                    new_stmts.push(s);
                }
                Stmt::Return { value, .. } => {
                    if drop_tail {
                        if let Some(v) = value
                            && self.is_kept_impure_call(v)
                        {
                            self.visit_expr_mut(v);
                            let sp = v.span;
                            new_stmts.push(Stmt::Expr {
                                expr: v.clone(),
                                is_discard: false,
                                span: sp,
                            });
                        }
                        *value = None;
                    } else if let Some(v) = value {
                        self.visit_expr_mut(v);
                    }
                    new_stmts.push(s);
                }
                Stmt::Expr { expr, .. } => {
                    if self.is_erased_call(expr)
                        || matches!(&expr.kind, ExprKind::RecordLit { name: rn, .. } if self.ghost_records.contains(rn))
                        || matches!(&expr.kind, ExprKind::Ident(id) if self.erased_locals.contains(id))
                    {
                        continue;
                    }
                    self.visit_expr_mut(expr);
                    new_stmts.push(s);
                }
                _ => {
                    walk_stmt_mut(self, &mut s);
                    new_stmts.push(s);
                }
            }
        }
        blk.stmts = new_stmts;
        if let Some(mut tail) = blk.tail.take() {
            if self.is_erased_call(&tail) {
                // Erase tail call to a 0-byte ghost fn or ghost-record method completely!
            } else if drop_tail {
                if self.is_kept_impure_call(&tail) {
                    self.visit_expr_mut(&mut tail);
                    let sp = tail.span;
                    blk.stmts.push(Stmt::Expr {
                        expr: *tail,
                        is_discard: false,
                        span: sp,
                    });
                }
            } else {
                self.visit_expr_mut(&mut tail);
                blk.tail = Some(tail);
            }
        }
        *self.erased_locals = saved;
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if let ExprKind::Call { callee, args } = &mut expr.kind
            && let ExprKind::Ident(cname) = &callee.kind
            && let Some(gidxs) = self.fn_ghost_param_idxs.get(cname)
        {
            let mut idx = 0usize;
            args.retain(|_| {
                let keep = !gidxs.contains(&idx);
                idx += 1;
                keep
            });
        }
        walk_expr_mut(self, expr);
    }
}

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
    GhostRecordEraser {
        ghost_records,
        fn_ghost_param_idxs,
        fn_ghost_ret_names,
        fn_is_pure_no_inout,
        erased_ghost_fns,
        erased_locals,
        drop_tail,
        is_ghost_ty,
    }
    .visit_block_mut(blk);
}

#[derive(Clone)]
enum SimdWrapArg {
    Param(usize),
    IntConst(i64),
}

struct SimdWrapperInliner<'a> {
    wrappers: &'a BTreeMap<String, (String, usize, Vec<SimdWrapArg>)>,
}

impl AstMutVisitor for SimdWrapperInliner<'_> {
    fn visit_type_expr_mut(&mut self, _ty: &mut TypeExpr) {}
    fn visit_pattern_mut(&mut self, _pat: &mut Pattern) {}

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        walk_expr_mut(self, expr);
        if let ExprKind::Call { callee, args } = &mut expr.kind
            && let ExprKind::Ident(wname) = &callee.kind
            && let Some((cname, expected_arity, mapping)) = self.wrappers.get(wname)
            && args.len() == *expected_arity
            && args.iter().all(|a| a.name.is_none())
        {
            let old_args = std::mem::take(args);
            let mut new_args = Vec::with_capacity(mapping.len());
            for m in mapping {
                match m {
                    SimdWrapArg::Param(idx) => new_args.push(old_args[*idx].clone()),
                    SimdWrapArg::IntConst(k) => new_args.push(CallArg {
                        name: None,
                        value: Expr {
                            kind: ExprKind::Int(*k),
                            span: expr.span,
                            id: NodeId::default(),
                        },
                    }),
                }
            }
            callee.kind = ExprKind::Ident(cname.clone());
            *args = new_args;
        }
    }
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
    let mut inliner = SimdWrapperInliner { wrappers: &wrappers };
    for item in items.iter_mut() {
        if let Item::Fn(f) = item {
            inliner.visit_block_mut(&mut f.body);
        }
    }
}
