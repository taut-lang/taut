//! Confluent In-Process `simp` Normalizer for `L0Fast` (`S3`).
//!
//! Normalizes algebraic, boolean, bitwise, min/max/abs, piecewise `if`, and empty-range
//! quantifier expressions in microseconds before invoking `grind` / interval / relational rules.
//!
//! **Soundness Invariants**:
//! - Never flips float comparisons (`!(a < b) -> a >= b`) unless both operands are statically
//!   non-float (avoiding IEEE-754 `NaN` unsoundness).
//! - Never unwraps `ExprKind::Wrapping` blocks (preserving wraparound semantics).
//! - Strictly depth-bounded for guaranteed termination and confluence.

use super::*;

impl L0Env {
    /// Normalizes `expr` using confluent algebraic, boolean, bitwise, min/max/abs, and `if` rewrites.
    pub fn simp_expr(&self, expr: &Expr, self_var: Option<&str>) -> Expr {
        self.simp_expr_inner(expr, self_var, 0)
    }

    fn simp_expr_inner(&self, expr: &Expr, self_var: Option<&str>, depth: usize) -> Expr {
        if depth > 24 {
            return expr.clone();
        }
        let sp = expr.span;
        match &expr.kind {
            ExprKind::Block(b) if b.stmts.is_empty() => {
                if let Some(t) = b.tail.as_deref() {
                    self.simp_expr_inner(t, self_var, depth + 1)
                } else {
                    expr.clone()
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                let s = self.simp_expr_inner(inner, self_var, depth + 1);
                match op {
                    UnOp::Neg => match s.kind {
                        ExprKind::Int(n) if n != i64::MIN => Expr::new(ExprKind::Int(-n), sp),
                        ExprKind::Unary {
                            op: UnOp::Neg,
                            expr: dbl,
                        } => *dbl,
                        _ => Expr::new(
                            ExprKind::Unary {
                                op: UnOp::Neg,
                                expr: Box::new(s),
                            },
                            sp,
                        ),
                    },
                    UnOp::Not => match s.kind {
                        ExprKind::Bool(b) => Expr::new(ExprKind::Bool(!b), sp),
                        ExprKind::Unary {
                            op: UnOp::Not,
                            expr: dbl,
                        } => *dbl,
                        ExprKind::Binary { op: bop, left, right } => match bop {
                            BinOp::And => {
                                let nl = self.simp_expr_inner(
                                    &Expr::new(
                                        ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: left,
                                        },
                                        sp,
                                    ),
                                    self_var,
                                    depth + 1,
                                );
                                let nr = self.simp_expr_inner(
                                    &Expr::new(
                                        ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: right,
                                        },
                                        sp,
                                    ),
                                    self_var,
                                    depth + 1,
                                );
                                Expr::new(
                                    ExprKind::Binary {
                                        op: BinOp::Or,
                                        left: Box::new(nl),
                                        right: Box::new(nr),
                                    },
                                    sp,
                                )
                            }
                            BinOp::Or => {
                                let nl = self.simp_expr_inner(
                                    &Expr::new(
                                        ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: left,
                                        },
                                        sp,
                                    ),
                                    self_var,
                                    depth + 1,
                                );
                                let nr = self.simp_expr_inner(
                                    &Expr::new(
                                        ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: right,
                                        },
                                        sp,
                                    ),
                                    self_var,
                                    depth + 1,
                                );
                                Expr::new(
                                    ExprKind::Binary {
                                        op: BinOp::And,
                                        left: Box::new(nl),
                                        right: Box::new(nr),
                                    },
                                    sp,
                                )
                            }
                            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne
                                if !self.expr_is_float(&left, self_var)
                                    && !self.expr_is_float(&right, self_var) =>
                            {
                                let flipped = match bop {
                                    BinOp::Lt => BinOp::Ge,
                                    BinOp::Le => BinOp::Gt,
                                    BinOp::Gt => BinOp::Le,
                                    BinOp::Ge => BinOp::Lt,
                                    BinOp::Eq => BinOp::Ne,
                                    BinOp::Ne => BinOp::Eq,
                                    _ => unreachable!(),
                                };
                                Expr::new(
                                    ExprKind::Binary {
                                        op: flipped,
                                        left,
                                        right,
                                    },
                                    sp,
                                )
                            }
                            other => Expr::new(
                                ExprKind::Unary {
                                    op: UnOp::Not,
                                    expr: Box::new(Expr::new(
                                        ExprKind::Binary {
                                            op: other,
                                            left,
                                            right,
                                        },
                                        sp,
                                    )),
                                },
                                sp,
                            ),
                        },
                        other => Expr::new(
                            ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(Expr::new(other, sp)),
                            },
                            sp,
                        ),
                    },
                    _ => Expr::new(
                        ExprKind::Unary {
                            op: *op,
                            expr: Box::new(s),
                        },
                        sp,
                    ),
                }
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.simp_expr_inner(left, self_var, depth + 1);
                let r = self.simp_expr_inner(right, self_var, depth + 1);
                let is_float = self.expr_is_float(&l, self_var) || self.expr_is_float(&r, self_var);
                match op {
                    BinOp::Add if !is_float => {
                        if let (ExprKind::Int(a), ExprKind::Int(b)) = (&l.kind, &r.kind)
                            && let Some(sum) = a.checked_add(*b)
                        {
                            return Expr::new(ExprKind::Int(sum), sp);
                        }
                        if matches!(r.kind, ExprKind::Int(0)) {
                            return l;
                        }
                        if matches!(l.kind, ExprKind::Int(0)) {
                            return r;
                        }
                        // `(a - b) + b -> a`
                        if let ExprKind::Binary {
                            op: BinOp::Sub,
                            left: a,
                            right: b,
                        } = &l.kind
                            && expr_struct_eq(b, &r)
                        {
                            return (**a).clone();
                        }
                        // `(a + c1) + c2 -> a + (c1 + c2)`
                        if let (
                            ExprKind::Binary {
                                op: BinOp::Add,
                                left: a,
                                right: c1e,
                            },
                            ExprKind::Int(c2),
                        ) = (&l.kind, &r.kind)
                            && let ExprKind::Int(c1) = c1e.kind
                            && let Some(c) = c1.checked_add(*c2)
                        {
                            return if c == 0 {
                                (**a).clone()
                            } else {
                                Expr::new(
                                    ExprKind::Binary {
                                        op: BinOp::Add,
                                        left: a.clone(),
                                        right: Box::new(Expr::new(ExprKind::Int(c), sp)),
                                    },
                                    sp,
                                )
                            };
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::Add,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::Sub if !is_float => {
                        if let (ExprKind::Int(a), ExprKind::Int(b)) = (&l.kind, &r.kind)
                            && let Some(diff) = a.checked_sub(*b)
                        {
                            return Expr::new(ExprKind::Int(diff), sp);
                        }
                        if matches!(r.kind, ExprKind::Int(0)) {
                            return l;
                        }
                        if expr_struct_eq(&l, &r) {
                            return Expr::new(ExprKind::Int(0), sp);
                        }
                        // `(a + b) - b -> a`, `(b + a) - b -> a`
                        if let ExprKind::Binary {
                            op: BinOp::Add,
                            left: a,
                            right: b,
                        } = &l.kind
                        {
                            if expr_struct_eq(b, &r) {
                                return (**a).clone();
                            }
                            if expr_struct_eq(a, &r) {
                                return (**b).clone();
                            }
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::Sub,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::Mul if !is_float => {
                        if let (ExprKind::Int(a), ExprKind::Int(b)) = (&l.kind, &r.kind)
                            && let Some(prod) = a.checked_mul(*b)
                        {
                            return Expr::new(ExprKind::Int(prod), sp);
                        }
                        if matches!(l.kind, ExprKind::Int(0)) || matches!(r.kind, ExprKind::Int(0))
                        {
                            return Expr::new(ExprKind::Int(0), sp);
                        }
                        if matches!(r.kind, ExprKind::Int(1)) {
                            return l;
                        }
                        if matches!(l.kind, ExprKind::Int(1)) {
                            return r;
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::Mul,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::BitAnd => {
                        if matches!(l.kind, ExprKind::Int(0)) || matches!(r.kind, ExprKind::Int(0))
                        {
                            return Expr::new(ExprKind::Int(0), sp);
                        }
                        if expr_struct_eq(&l, &r) {
                            return l;
                        }
                        if let (ExprKind::Int(a), ExprKind::Int(b)) = (&l.kind, &r.kind) {
                            return Expr::new(ExprKind::Int(*a & *b), sp);
                        }
                        // `(x & c1) & c2 -> x & (c1 & c2)`
                        if let (
                            ExprKind::Binary {
                                op: BinOp::BitAnd,
                                left: x,
                                right: c1e,
                            },
                            ExprKind::Int(c2),
                        ) = (&l.kind, &r.kind)
                            && let ExprKind::Int(c1) = c1e.kind
                        {
                            return Expr::new(
                                ExprKind::Binary {
                                    op: BinOp::BitAnd,
                                    left: x.clone(),
                                    right: Box::new(Expr::new(ExprKind::Int(c1 & *c2), sp)),
                                },
                                sp,
                            );
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::BitAnd,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::BitOr => {
                        if matches!(r.kind, ExprKind::Int(0)) {
                            return l;
                        }
                        if matches!(l.kind, ExprKind::Int(0)) {
                            return r;
                        }
                        if expr_struct_eq(&l, &r) {
                            return l;
                        }
                        if let (ExprKind::Int(a), ExprKind::Int(b)) = (&l.kind, &r.kind) {
                            return Expr::new(ExprKind::Int(*a | *b), sp);
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::BitOr,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::BitXor => {
                        if matches!(r.kind, ExprKind::Int(0)) {
                            return l;
                        }
                        if matches!(l.kind, ExprKind::Int(0)) {
                            return r;
                        }
                        if expr_struct_eq(&l, &r) {
                            return Expr::new(ExprKind::Int(0), sp);
                        }
                        if let (ExprKind::Int(a), ExprKind::Int(b)) = (&l.kind, &r.kind) {
                            return Expr::new(ExprKind::Int(*a ^ *b), sp);
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::BitXor,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::Shl | BinOp::Shr => {
                        if matches!(r.kind, ExprKind::Int(0)) {
                            return l;
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: *op,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::And => {
                        if matches!(l.kind, ExprKind::Bool(false))
                            || matches!(r.kind, ExprKind::Bool(false))
                        {
                            return Expr::new(ExprKind::Bool(false), sp);
                        }
                        if matches!(l.kind, ExprKind::Bool(true)) {
                            return r;
                        }
                        if matches!(r.kind, ExprKind::Bool(true)) || expr_struct_eq(&l, &r) {
                            return l;
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::Or => {
                        if matches!(l.kind, ExprKind::Bool(true))
                            || matches!(r.kind, ExprKind::Bool(true))
                        {
                            return Expr::new(ExprKind::Bool(true), sp);
                        }
                        if matches!(l.kind, ExprKind::Bool(false)) {
                            return r;
                        }
                        if matches!(r.kind, ExprKind::Bool(false)) || expr_struct_eq(&l, &r) {
                            return l;
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    BinOp::Implies => {
                        if matches!(l.kind, ExprKind::Bool(false))
                            || matches!(r.kind, ExprKind::Bool(true))
                            || expr_struct_eq(&l, &r)
                        {
                            return Expr::new(ExprKind::Bool(true), sp);
                        }
                        if matches!(l.kind, ExprKind::Bool(true)) {
                            return r;
                        }
                        Expr::new(
                            ExprKind::Binary {
                                op: BinOp::Implies,
                                left: Box::new(l),
                                right: Box::new(r),
                            },
                            sp,
                        )
                    }
                    _ => Expr::new(
                        ExprKind::Binary {
                            op: *op,
                            left: Box::new(l),
                            right: Box::new(r),
                        },
                        sp,
                    ),
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch: Some(eb),
            } if then_block.stmts.is_empty() && then_block.tail.is_some() => {
                let sc = self.simp_expr_inner(cond, self_var, depth + 1);
                let st = self.simp_expr_inner(then_block.tail.as_deref().unwrap(), self_var, depth + 1);
                let se = self.simp_expr_inner(eb, self_var, depth + 1);
                if matches!(sc.kind, ExprKind::Bool(true)) {
                    return st;
                }
                if matches!(sc.kind, ExprKind::Bool(false)) {
                    return se;
                }
                if expr_struct_eq(&st, &se) {
                    return st;
                }
                Expr::new(
                    ExprKind::If {
                        cond: Box::new(sc),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(st)),
                            span: then_block.span,
                        },
                        else_branch: Some(Box::new(se)),
                    },
                    sp,
                )
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "abs" && args.len() == 1 {
                        let a = self.simp_expr_inner(&args[0].value, self_var, depth + 1);
                        if !self.expr_is_float(&a, self_var) {
                            let iv = self.eval_abs_int(&a, self_var).interval;
                            if iv.min >= 0 {
                                return a;
                            }
                            if iv.max <= 0 {
                                return Expr::new(
                                    ExprKind::Unary {
                                        op: UnOp::Neg,
                                        expr: Box::new(a),
                                    },
                                    sp,
                                );
                            }
                        }
                    } else if (fname == "min" || fname == "max") && args.len() == 2 {
                        let a = self.simp_expr_inner(&args[0].value, self_var, depth + 1);
                        let b = self.simp_expr_inner(&args[1].value, self_var, depth + 1);
                        if expr_struct_eq(&a, &b) {
                            return a;
                        }
                    }
                }
                expr.clone()
            }
            _ => expr.clone(),
        }
    }
}

/// Structural equality on pure AST expressions (ignoring `Span` and `NodeId`).
pub(super) fn expr_struct_eq(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
        (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
        (ExprKind::Ident(x), ExprKind::Ident(y)) => x == y,
        (
            ExprKind::Unary { op: o1, expr: e1 },
            ExprKind::Unary { op: o2, expr: e2 },
        ) => o1 == o2 && expr_struct_eq(e1, e2),
        (
            ExprKind::Binary {
                op: o1,
                left: l1,
                right: r1,
            },
            ExprKind::Binary {
                op: o2,
                left: l2,
                right: r2,
            },
        ) => o1 == o2 && expr_struct_eq(l1, l2) && expr_struct_eq(r1, r2),
        (
            ExprKind::Field {
                target: t1,
                field: f1,
            },
            ExprKind::Field {
                target: t2,
                field: f2,
            },
        ) => f1 == f2 && expr_struct_eq(t1, t2),
        (
            ExprKind::TupleIndex {
                target: t1,
                index: i1,
            },
            ExprKind::TupleIndex {
                target: t2,
                index: i2,
            },
        ) => i1 == i2 && expr_struct_eq(t1, t2),
        (ExprKind::Old(e1), ExprKind::Old(e2)) => expr_struct_eq(e1, e2),
        (
            ExprKind::Call {
                callee: c1,
                args: a1,
            },
            ExprKind::Call {
                callee: c2,
                args: a2,
            },
        ) => {
            a1.len() == a2.len()
                && expr_struct_eq(c1, c2)
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| x.name == y.name && expr_struct_eq(&x.value, &y.value))
        }
        (
            ExprKind::Index {
                target: t1,
                index: i1,
            },
            ExprKind::Index {
                target: t2,
                index: i2,
            },
        ) => expr_struct_eq(t1, t2) && expr_struct_eq(i1, i2),
        _ => false,
    }
}

/// Finds the first pure `if cond { t } else { e }` sub-expression inside `expr` and produces
/// `(cond, expr_with_then, expr_with_else)` for sound bounded case-splitting.
pub(super) fn split_first_pure_if(expr: &Expr, depth: usize) -> Option<(Expr, Expr, Expr)> {
    if depth > 10 {
        return None;
    }
    let sp = expr.span;
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } if then_block.stmts.is_empty() && then_block.tail.is_some() => {
            let t = then_block.tail.as_deref()?.clone();
            let e = match &eb.kind {
                ExprKind::Block(b) if b.stmts.is_empty() => b.tail.as_deref()?.clone(),
                _ => (**eb).clone(),
            };
            Some(((**cond).clone(), t, e))
        }
        ExprKind::Unary { op, expr: inner } => {
            let (c, t, e) = split_first_pure_if(inner, depth + 1)?;
            Some((
                c,
                Expr::new(ExprKind::Unary { op: *op, expr: Box::new(t) }, sp),
                Expr::new(ExprKind::Unary { op: *op, expr: Box::new(e) }, sp),
            ))
        }
        ExprKind::Binary { op, left, right } => {
            if let Some((c, tl, el)) = split_first_pure_if(left, depth + 1) {
                return Some((
                    c,
                    Expr::new(
                        ExprKind::Binary {
                            op: *op,
                            left: Box::new(tl),
                            right: right.clone(),
                        },
                        sp,
                    ),
                    Expr::new(
                        ExprKind::Binary {
                            op: *op,
                            left: Box::new(el),
                            right: right.clone(),
                        },
                        sp,
                    ),
                ));
            }
            if let Some((c, tr, er)) = split_first_pure_if(right, depth + 1) {
                return Some((
                    c,
                    Expr::new(
                        ExprKind::Binary {
                            op: *op,
                            left: left.clone(),
                            right: Box::new(tr),
                        },
                        sp,
                    ),
                    Expr::new(
                        ExprKind::Binary {
                            op: *op,
                            left: left.clone(),
                            right: Box::new(er),
                        },
                        sp,
                    ),
                ));
            }
            None
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            split_first_pure_if(b.tail.as_deref()?, depth + 1)
        }
        _ => None,
    }
}

/// Collects simple variable names appearing in `expr` (for fast disjunction relevance filtering).
pub(super) fn collect_expr_ident_roots(expr: &Expr, self_var: Option<&str>, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(n) => {
            out.insert(resolve_self(n, self_var));
        }
        ExprKind::Field { target, .. } => {
            if let Some(k) = expr_var_name(expr, self_var) {
                out.insert(k);
            }
            collect_expr_ident_roots(target, self_var, out);
        }
        ExprKind::Old(inner) | ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            collect_expr_ident_roots(inner, self_var, out);
        }
        ExprKind::Binary { left, right, .. } => {
            collect_expr_ident_roots(left, self_var, out);
            collect_expr_ident_roots(right, self_var, out);
        }
        ExprKind::Call { callee, args } => {
            if let Some(k) = expr_var_name(expr, self_var) {
                out.insert(k);
            }
            collect_expr_ident_roots(callee, self_var, out);
            for a in args {
                collect_expr_ident_roots(&a.value, self_var, out);
            }
        }
        ExprKind::Index { target, index } => {
            collect_expr_ident_roots(target, self_var, out);
            collect_expr_ident_roots(index, self_var, out);
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_expr_ident_roots(cond, self_var, out);
            if let Some(t) = then_block.tail.as_deref() {
                collect_expr_ident_roots(t, self_var, out);
            }
            if let Some(e) = else_branch.as_deref() {
                collect_expr_ident_roots(e, self_var, out);
            }
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            if let Some(t) = b.tail.as_deref() {
                collect_expr_ident_roots(t, self_var, out);
            }
        }
        _ => {}
    }
}

fn is_pure_disj_branch(expr: &Expr, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::Field { target, .. } | ExprKind::Old(target) => is_pure_disj_branch(target, depth + 1),
        ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            is_pure_disj_branch(inner, depth + 1)
        }
        ExprKind::Binary { left, right, .. } => {
            is_pure_disj_branch(left, depth + 1) && is_pure_disj_branch(right, depth + 1)
        }
        ExprKind::Call { callee, args } if args.len() <= 3 => {
            is_pure_disj_branch(callee, depth + 1)
                && args.iter().all(|a| is_pure_disj_branch(&a.value, depth + 1))
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            b.tail.as_deref().is_some_and(|t| is_pure_disj_branch(t, depth + 1))
        }
        _ => false,
    }
}

fn subst_self_expr(expr: &Expr, self_var: &str) -> Expr {
    let mut sm = BTreeMap::new();
    sm.insert(
        "self".to_string(),
        Expr::new(ExprKind::Ident(self_var.to_string()), expr.span),
    );
    L0Env::subst_pure_pred_expr(expr, &sm, 0)
}

impl L0Env {
    pub(super) fn assume_disj_fact(&mut self, left: &Expr, right: &Expr, self_var: Option<&str>) {
        if !is_pure_disj_branch(left, 0) || !is_pure_disj_branch(right, 0) {
            return;
        }
        let l = match self_var {
            Some(sv) => subst_self_expr(left, sv),
            None => left.clone(),
        };
        let r = match self_var {
            Some(sv) => subst_self_expr(right, sv),
            None => right.clone(),
        };
        // Sound 2-branch convex hull refinement: if BOTH branches bound the same integer variable
        // (e.g. `turn == 0 || turn == 1` -> `turn in [0, 1]`), refine `self.ints` with their join!
        let mut e1 = L0Env::default();
        e1.assume_expr(&l, None);
        let mut e2 = L0Env::default();
        e2.assume_expr(&r, None);
        for (k, &a1) in &e1.ints {
            if let Some(&a2) = e2.ints.get(k) {
                let hull = a1.join(a2);
                if !hull.interval.is_unbounded_min() || !hull.interval.is_unbounded_max() {
                    let cur = self.get_int(k);
                    self.set_int(k.clone(), cur.refine_interval(hull.interval));
                }
            }
        }
        if self.disj_facts.len() >= 12 {
            return;
        }
        if !self
            .disj_facts
            .iter()
            .any(|(a, b)| expr_struct_eq(a, &l) && expr_struct_eq(b, &r))
        {
            self.disj_facts.push((l, r));
        }
    }

    pub(super) fn invalidate_disj_var_matching(&mut self, name: &str) {
        self.disj_facts.retain(|(a, b)| {
            !Self::expr_mentions_var_matching(a, name) && !Self::expr_mentions_var_matching(b, name)
        });
    }

    /// Affine-offset 2D row-major bounds theorem:
    /// Proves `(row + r_off) * stride + (col + c_off) < bound` (including `((row * stride) + col) + k`)
    /// whenever `0 <= row + r_off < h`, `0 <= col + c_off < stride`, and `bound >= h * stride`.
    pub(super) fn try_prove_2d_index_lt_affine(
        &self,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> bool {
        // Peel outer `+ k` / `- k` constant offsets first: `(r * cols + j) + 1` -> `r * cols + (j + 1)`
        let mut cur = left;
        let mut extra_col_off: i128 = 0;
        for _ in 0..4 {
            if let ExprKind::Binary {
                op: BinOp::Add,
                left: l,
                right: r,
            } = &cur.kind
            {
                if let Some(c) = self.eval_const_int(r, self_var) {
                    let Some(s) = extra_col_off.checked_add(c) else {
                        return false;
                    };
                    extra_col_off = s;
                    cur = l;
                    continue;
                }
                if let Some(c) = self.eval_const_int(l, self_var) {
                    let Some(s) = extra_col_off.checked_add(c) else {
                        return false;
                    };
                    extra_col_off = s;
                    cur = r;
                    continue;
                }
            } else if let ExprKind::Binary {
                op: BinOp::Sub,
                left: l,
                right: r,
            } = &cur.kind
            {
                if let Some(c) = self.eval_const_int(r, self_var) {
                    let Some(s) = extra_col_off.checked_sub(c) else {
                        return false;
                    };
                    extra_col_off = s;
                    cur = l;
                    continue;
                }
            }
            break;
        }
        let (mul_a, mul_b, add_c) = match &cur.kind {
            ExprKind::Binary {
                op: BinOp::Add,
                left: l,
                right: r,
            } => {
                if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: ma,
                    right: mb,
                } = &l.kind
                {
                    (ma.as_ref(), mb.as_ref(), r.as_ref())
                } else if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: ma,
                    right: mb,
                } = &r.kind
                {
                    (ma.as_ref(), mb.as_ref(), l.as_ref())
                } else {
                    return false;
                }
            }
            _ => return false,
        };
        let (Some((a, ca)), Some((b, cb)), Some((c, cc0))) = (
            self.expr_var_offset(mul_a, self_var),
            self.expr_var_offset(mul_b, self_var),
            self.expr_var_offset(add_c, self_var),
        ) else {
            return false;
        };
        let Some(cc) = cc0.checked_add(extra_col_off) else {
            return false;
        };
        let var_off_non_neg = |v: &str, off: i128| -> bool {
            self.get_int(v)
                .interval
                .min
                .checked_add(off)
                .is_some_and(|m| m >= 0)
        };
        let var_off_lt = |v: &str, off: i128, bound: &str| -> bool {
            if let Some((d, _)) = self.diff_path_upper_bound(v, bound, 4)
                && d.checked_add(off).is_some_and(|s| s <= -1)
            {
                return true;
            }
            let vi = self.get_int(v).interval;
            let bi = self.get_int(bound).interval;
            !vi.is_unbounded_max()
                && !bi.is_unbounded_min()
                && vi.max.checked_add(off).is_some_and(|m| m < bi.min)
        };
        if !var_off_non_neg(&a, ca) || !var_off_non_neg(&b, cb) || !var_off_non_neg(&c, cc) {
            return false;
        }
        // Gather candidate `(d1, d2)` products such that `right >= d1 * d2`.
        let mut candidates: Vec<(String, String)> = Vec::new();
        if let ExprKind::Binary {
            op: BinOp::Mul,
            left: ra,
            right: rb,
        } = &right.kind
            && let (Some(x), Some(y)) = (expr_var_name(ra, self_var), expr_var_name(rb, self_var))
        {
            candidates.push((x, y));
        }
        if let Some(rname) = expr_var_name(right, self_var) {
            if let Some(prods) = self.product_lbs.get(&rname) {
                candidates.extend(prods.iter().cloned());
            }
            for ((m, target), &d) in &self.diffs {
                if target == &rname && d <= 0
                    && let Some(prods) = self.product_lbs.get(m)
                {
                    candidates.extend(prods.iter().cloned());
                }
            }
        }
        for (d1, d2) in candidates {
            // Orientation 1: `stride == b` (with `cb == 0`), `row == a + ca`, `col == c + cc`
            if cb == 0 {
                if b == d1 && var_off_lt(&a, ca, &d2) && var_off_lt(&c, cc, &b) {
                    return true;
                }
                if b == d2 && var_off_lt(&a, ca, &d1) && var_off_lt(&c, cc, &b) {
                    return true;
                }
            }
            // Orientation 2: `stride == a` (with `ca == 0`), `row == b + cb`, `col == c + cc`
            if ca == 0 {
                if a == d1 && var_off_lt(&b, cb, &d2) && var_off_lt(&c, cc, &a) {
                    return true;
                }
                if a == d2 && var_off_lt(&b, cb, &d1) && var_off_lt(&c, cc, &a) {
                    return true;
                }
            }
        }
        false
    }
}
