//! General `@verify.law` trait law verification, concrete `impl` unfolding,
//! certificate invalidation, and generic-caller proof reuse (`Slice 1`).
//!
//! Replaces hardcoded Rust trait-name whitelists (`Eq`, `Bounded`, `UnsignedInt`)
//! with a single universal mechanism driven directly by `@verify.law` declarations
//! on `trait` definitions in `std/` and user packages.

use super::*;
use crate::smt::{SmtQuery, SmtSort};

fn clear_expr_node_ids(expr: &mut Expr) {
    struct Clear;
    impl AstMutVisitor for Clear {
        fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
            if let Stmt::Assign { id, .. } = stmt {
                *id = NodeId::DUMMY;
            }
            walk_stmt_mut(self, stmt);
        }
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            expr.id = NodeId::DUMMY;
            walk_expr_mut(self, expr);
        }
    }
    Clear.visit_expr_mut(expr);
}

fn clear_block_node_ids(block: &mut Block) {
    struct Clear;
    impl AstMutVisitor for Clear {
        fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
            if let Stmt::Assign { id, .. } = stmt {
                *id = NodeId::DUMMY;
            }
            walk_stmt_mut(self, stmt);
        }
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            expr.id = NodeId::DUMMY;
            walk_expr_mut(self, expr);
        }
    }
    Clear.visit_block_mut(block);
}

/// Normalizes pure early `return` statements inside a block into nested `if ... else ...`
/// expressions so a method body can be safely inlined into expression position without
/// returning prematurely from the enclosing law function.
fn normalize_pure_early_returns_for_inline(block: &Block) -> Option<Expr> {
    fn go(stmts: &[Stmt], tail: Option<&Expr>, span: Span) -> Option<Expr> {
        if stmts.is_empty() {
            return tail.cloned();
        }
        match &stmts[0] {
            Stmt::Return { value: Some(v), .. } => Some(v.clone()),
            Stmt::Return { value: None, .. } => None,
            Stmt::Expr { expr, .. } => {
                if let ExprKind::If {
                    cond,
                    then_block,
                    else_branch: None,
                } = &expr.kind
                {
                    let then_has_ret = then_block
                        .stmts
                        .iter()
                        .any(|s| matches!(s, Stmt::Return { .. }));
                    if then_has_ret {
                        let then_val = go(&then_block.stmts, then_block.tail.as_deref(), then_block.span)?;
                        let rest_val = go(&stmts[1..], tail, span)?;
                        return Some(Expr::new(
                            ExprKind::If {
                                cond: cond.clone(),
                                then_block: Block {
                                    stmts: Vec::new(),
                                    tail: Some(Box::new(then_val)),
                                    span: then_block.span,
                                },
                                else_branch: Some(Box::new(Expr::new(
                                    ExprKind::Block(Block {
                                        stmts: Vec::new(),
                                        tail: Some(Box::new(rest_val)),
                                        span,
                                    }),
                                    span,
                                ))),
                            },
                            expr.span,
                        ));
                    }
                }
                let rest = go(&stmts[1..], tail, span)?;
                Some(Expr::new(
                    ExprKind::Block(Block {
                        stmts: vec![stmts[0].clone()],
                        tail: Some(Box::new(rest)),
                        span,
                    }),
                    span,
                ))
            }
            Stmt::Let {
                is_mut: false,
                name,
                value,
                ..
            } => {
                let rest = go(&stmts[1..], tail, span)?;
                let mut subst = BTreeMap::new();
                subst.insert(name.clone(), value.clone());
                let mut fid = 0usize;
                Some(subst_and_alpha_rename_inline_expr(&rest, &subst, &mut fid))
            }
            _ => None,
        }
    }
    go(&block.stmts, block.tail.as_deref(), block.span)
}

/// Replaces local `let` bindings and identifier occurrences in `expr` with fresh names
/// (and substitutes parameter names with argument expressions) to guarantee hygiene when
/// inlining a pure method multiple times (e.g. `x.eq(y) == y.eq(x)`).
fn subst_and_alpha_rename_inline_expr(
    expr: &Expr,
    param_map: &BTreeMap<String, Expr>,
    fresh_id: &mut usize,
) -> Expr {
    fn go(
        e: &Expr,
        env: &BTreeMap<String, Expr>,
        fresh_id: &mut usize,
    ) -> Expr {
        let sp = e.span;
        let kind = match &e.kind {
            ExprKind::Ident(name) => {
                if let Some(rep) = env.get(name) {
                    return rep.clone();
                }
                ExprKind::Ident(name.clone())
            }
            ExprKind::Field { target, field } => {
                let nt = go(target, env, fresh_id);
                // Beta-reduce `(Rec { f = v, ... }).f` -> `v`
                if let ExprKind::RecordLit { fields, .. } = &nt.kind {
                    if let Some((_, val)) = fields.iter().find(|(fnm, _)| fnm == field) {
                        return val.clone();
                    }
                }
                ExprKind::Field {
                    target: Box::new(nt),
                    field: field.clone(),
                }
            }
            ExprKind::TupleIndex { target, index } => {
                let nt = go(target, env, fresh_id);
                if let ExprKind::Tuple(elems) = &nt.kind {
                    if let Some(el) = elems.get(*index) {
                        return el.clone();
                    }
                }
                ExprKind::TupleIndex {
                    target: Box::new(nt),
                    index: *index,
                }
            }
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(go(left, env, fresh_id)),
                right: Box::new(go(right, env, fresh_id)),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(go(inner, env, fresh_id)),
            },
            ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
                expr: Box::new(go(inner, env, fresh_id)),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
                expr: Box::new(go(inner, env, fresh_id)),
                ty: ty.clone(),
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: Box::new(go(callee, env, fresh_id)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: go(&a.value, env, fresh_id),
                    })
                    .collect(),
            },
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => ExprKind::If {
                cond: Box::new(go(cond, env, fresh_id)),
                then_block: go_block(then_block, env, fresh_id),
                else_branch: else_branch.as_deref().map(|eb| Box::new(go(eb, env, fresh_id))),
            },
            ExprKind::Block(b) => ExprKind::Block(go_block(b, env, fresh_id)),
            ExprKind::Wrapping(b) => ExprKind::Wrapping(go_block(b, env, fresh_id)),
            ExprKind::RecordLit {
                name,
                version,
                fields,
            } => ExprKind::RecordLit {
                name: name.clone(),
                version: version.clone(),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), go(v, env, fresh_id)))
                    .collect(),
            },
            ExprKind::Tuple(elems) => {
                ExprKind::Tuple(elems.iter().map(|el| go(el, env, fresh_id)).collect())
            }
            ExprKind::List(elems) => {
                ExprKind::List(elems.iter().map(|el| go(el, env, fresh_id)).collect())
            }
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(go(target, env, fresh_id)),
                index: Box::new(go(index, env, fresh_id)),
            },
            ExprKind::Match { scrutinee, arms } => {
                let ns = go(scrutinee, env, fresh_id);
                let mut narms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut arm_env = env.clone();
                    let mut npats = Vec::with_capacity(arm.patterns.len());
                    for p in &arm.patterns {
                        npats.push(rename_pat_bindings(p, &mut arm_env, fresh_id));
                    }
                    narms.push(MatchArm {
                        patterns: npats,
                        guard: arm.guard.as_ref().map(|g| go(g, &arm_env, fresh_id)),
                        body: go(&arm.body, &arm_env, fresh_id),
                        span: arm.span,
                    });
                }
                ExprKind::Match {
                    scrutinee: Box::new(ns),
                    arms: narms,
                }
            }
            ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
                scrutinee: Box::new(go(scrutinee, env, fresh_id)),
                patterns: patterns.clone(),
            },
            other => other.clone(),
        };
        Expr::new(kind, sp)
    }

    fn rename_pat_bindings(
        pat: &Pattern,
        env: &mut BTreeMap<String, Expr>,
        fresh_id: &mut usize,
    ) -> Pattern {
        match pat {
            Pattern::Ident(name, sp) if name != "_" && name != "None" => {
                *fresh_id += 1;
                let fresh = format!("__law{}_{}", *fresh_id, name);
                env.insert(name.clone(), Expr::new(ExprKind::Ident(fresh.clone()), *sp));
                Pattern::Ident(fresh, *sp)
            }
            Pattern::Variant {
                name,
                binding: Some(b),
                span,
            } if b != "_" => {
                *fresh_id += 1;
                let fresh = format!("__law{}_{}", *fresh_id, b);
                env.insert(b.clone(), Expr::new(ExprKind::Ident(fresh.clone()), *span));
                Pattern::Variant {
                    name: name.clone(),
                    binding: Some(fresh),
                    span: *span,
                }
            }
            Pattern::VariantMulti {
                name,
                patterns,
                span,
            } => Pattern::VariantMulti {
                name: name.clone(),
                patterns: patterns
                    .iter()
                    .map(|p| rename_pat_bindings(p, env, fresh_id))
                    .collect(),
                span: *span,
            },
            Pattern::Tuple(ps, sp) => Pattern::Tuple(
                ps.iter()
                    .map(|p| rename_pat_bindings(p, env, fresh_id))
                    .collect(),
                *sp,
            ),
            other => other.clone(),
        }
    }

    fn go_block(
        blk: &Block,
        env: &BTreeMap<String, Expr>,
        fresh_id: &mut usize,
    ) -> Block {
        let mut cur_env = env.clone();
        let mut nstmts = Vec::with_capacity(blk.stmts.len());
        for st in &blk.stmts {
            match st {
                Stmt::Let {
                    is_mut,
                    name,
                    ty,
                    value,
                    span,
                } => {
                    let nv = go(value, &cur_env, fresh_id);
                    let new_name = if name == "_" {
                        "_".to_string()
                    } else {
                        *fresh_id += 1;
                        let fresh = format!("__law{}_{}", *fresh_id, name);
                        cur_env.insert(name.clone(), Expr::new(ExprKind::Ident(fresh.clone()), *span));
                        fresh
                    };
                    nstmts.push(Stmt::Let {
                        is_mut: *is_mut,
                        name: new_name,
                        ty: ty.clone(),
                        value: nv,
                        span: *span,
                    });
                }
                Stmt::Expr {
                    expr,
                    is_discard,
                    span,
                } => nstmts.push(Stmt::Expr {
                    expr: go(expr, &cur_env, fresh_id),
                    is_discard: *is_discard,
                    span: *span,
                }),
                Stmt::Return { value, span } => nstmts.push(Stmt::Return {
                    value: value.as_ref().map(|v| go(v, &cur_env, fresh_id)),
                    span: *span,
                }),
                other => nstmts.push(other.clone()),
            }
        }
        Block {
            stmts: nstmts,
            tail: blk.tail.as_deref().map(|t| Box::new(go(t, &cur_env, fresh_id))),
            span: blk.span,
        }
    }

    let mut out = go(expr, param_map, fresh_id);
    clear_expr_node_ids(&mut out);
    out
}

/// Checks whether a `TypeExpr` is a built-in scalar/primitive whose `<`/`<=`/`>`/`>=`/`==`/`!=`
/// operators are natively modeled in L0/SMT (no need to unfold via `Ord.cmp`/`PartialEq.eq`).
fn is_native_op_primitive(name: &str) -> bool {
    ScalarKind::from_name(name).is_some() || matches!(name, "Bool" | "Text")
}

/// Returns `true` if `ensures` proves `result == true`, `true == result`, or `result`.
fn ensures_proves_result_true(ensures: &[Expr]) -> bool {
    ensures.iter().any(|e| match &e.kind {
        ExprKind::Ident(v) if v == "result" => true,
        ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            (matches!(&left.kind, ExprKind::Ident(v) if v == "result")
                && matches!(right.kind, ExprKind::Bool(true)))
                || (matches!(left.kind, ExprKind::Bool(true))
                    && matches!(&right.kind, ExprKind::Ident(v) if v == "result"))
        }
        _ => false,
    })
}

/// Extracts the logical axiom predicate implied by a `@verify.law` trait method.
///
/// For `@verify.law pure fn law_foo(x Self, ...) Bool [requires R] ensures result == true { BODY }`:
/// returns `BODY` (or `R ==> BODY` when `requires` is non-empty).
/// For general `ensures E(result, ...)` on a pure single-expression body `BODY`:
/// substitutes `result -> BODY` in `E`.
pub(super) fn extract_law_axiom_expr(im: &InterfaceMethodDecl) -> Option<Expr> {
    let body = im.default_body.as_ref()?;
    let tail = if body.stmts.is_empty() {
        body.tail.as_deref()?.clone()
    } else {
        normalize_pure_early_returns_for_inline(body)?
    };
    let core_prop = if ensures_proves_result_true(&im.ensures) {
        tail
    } else if !im.ensures.is_empty() {
        let mut subst = BTreeMap::new();
        subst.insert("result".to_string(), tail);
        let mut fid = 0usize;
        let mut it = im
            .ensures
            .iter()
            .map(|e| subst_and_alpha_rename_inline_expr(e, &subst, &mut fid));
        let first = it.next()?;
        it.fold(first, |acc, next| {
            Expr::new(
                ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(acc),
                    right: Box::new(next),
                },
                im.span,
            )
        })
    } else {
        return None;
    };

    if im.requires.is_empty() {
        Some(core_prop)
    } else {
        let mut it = im.requires.iter().cloned();
        let req_all = it.next().map(|first| {
            it.fold(first, |acc, next| {
                Expr::new(
                    ExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(acc),
                        right: Box::new(next),
                    },
                    im.span,
                )
            })
        })?;
        Some(Expr::new(
            ExprKind::Binary {
                op: BinOp::Implies,
                left: Box::new(req_all),
                right: Box::new(core_prop),
            },
            im.span,
        ))
    }
}

fn split_conjuncts_owned(expr: Expr, out: &mut Vec<Expr>) {
    if let ExprKind::Binary {
        op: BinOp::And,
        left,
        right,
    } = expr.kind
    {
        split_conjuncts_owned(*left, out);
        split_conjuncts_owned(*right, out);
    } else {
        out.push(expr);
    }
}

/// Checks whether a unary `@verify.law` method states equality reflexivity (`p.eq(p)` or `p == p`).
fn law_states_reflexive_eq(im: &InterfaceMethodDecl) -> bool {
    if !im.is_verify_law() || im.params.len() != 1 {
        return false;
    }
    let p0 = &im.params[0].name;
    let Some(axiom) = extract_law_axiom_expr(im) else {
        return false;
    };
    let mut parts = Vec::new();
    split_conjuncts_owned(axiom, &mut parts);
    parts.iter().any(|e| match &e.kind {
        ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            matches!(&left.kind, ExprKind::Ident(a) if a == p0)
                && matches!(&right.kind, ExprKind::Ident(b) if b == p0)
        }
        ExprKind::Call { callee, args } if args.len() == 1 => {
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "eq"
                && matches!(&target.kind, ExprKind::Ident(a) if a == p0)
                && matches!(&args[0].value.kind, ExprKind::Ident(b) if b == p0)
            {
                return true;
            }
            false
        }
        _ => false,
    })
}

impl CheckerCtx {
    /// Returns `true` iff any trait in `all_bounds` declares a `@verify.law` establishing
    /// equality reflexivity (`x.eq(x)` or `x == x`), replacing any hardcoded `"Eq"` string check.
    pub(super) fn trait_bounds_have_reflexive_eq_law(&self, all_bounds: &[String]) -> bool {
        for b in all_bounds {
            if let Some(idecl) = self.defs.interfaces.get(b) {
                if idecl.methods.iter().any(law_states_reflexive_eq) {
                    return true;
                }
            }
        }
        false
    }

    /// Returns `true` iff `field` is a pure method declared on any trait in the active
    /// generic function's `cur_type_param_bounds` (including supertraits).
    pub(super) fn is_active_generic_trait_method(&self, field: &str) -> bool {
        for bounds in self.fn_state.cur_type_param_bounds.values() {
            for b in self.expand_supertraits(bounds) {
                if let Some(idecl) = self.defs.interfaces.get(&b) {
                    if idecl
                        .methods
                        .iter()
                        .any(|m| !m.is_verify_law() && m.is_pure && m.name == field)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Registers uninterpreted SMT functions for all pure non-law trait methods available
    /// on the current function's bounded generic type parameters so generic callers consume
    /// `@verify.law` axioms directly in L1 SMT.
    pub(super) fn register_cur_generic_trait_method_ufs(&self, q: &mut SmtQuery) {
        for (tp, bounds) in &self.fn_state.cur_type_param_bounds {
            let all_bounds = self.expand_supertraits(bounds);
            for b in &all_bounds {
                let Some(idecl) = self.defs.interfaces.get(b) else {
                    continue;
                };
                for im in &idecl.methods {
                    if im.is_verify_law() || !im.is_pure {
                        continue;
                    }
                    // `min_value`/`max_value`/`zero`/`one` keep their existing dedicated encodings
                    // in `try_encode_d80_typeclass_call` so L0 and L1 stay 100% unified.
                    if im.params.is_empty()
                        && matches!(
                            im.name.as_str(),
                            "min_value" | "max_value" | "zero" | "one" | "shift_mask"
                        )
                    {
                        continue;
                    }
                    let Some(rt) = &im.ret_ty else {
                        continue;
                    };
                    let ret_sort = if self.is_bool_ty(rt) {
                        SmtSort::Bool
                    } else if self.is_float_ty(rt) {
                        SmtSort::Float64
                    } else {
                        SmtSort::Int
                    };
                    let has_self = im.params.first().is_some_and(|p| p.name == "self");
                    let param_sorts: Vec<SmtSort> = im
                        .params
                        .iter()
                        .map(|p| {
                            if self.is_bool_ty(&p.ty) {
                                SmtSort::Bool
                            } else if self.is_float_ty(&p.ty) {
                                SmtSort::Float64
                            } else {
                                SmtSort::Int
                            }
                        })
                        .collect();
                    let prefix = if ret_sort == SmtSort::Bool {
                        "__taut_tmb__"
                    } else {
                        "__taut_tm__"
                    };
                    let uf_sym = format!("{}{}__{}", prefix, tp, im.name);
                    q.register_trait_method_uf(
                        tp.clone(),
                        im.name.clone(),
                        uf_sym,
                        has_self,
                        param_sorts,
                        ret_sort,
                    );
                }
            }
        }
    }

    /// Instantiates all unary `@verify.law` axioms from `all_bounds` for generic variable
    /// `var_name: tp_name` into L0 (`env`) and L1 (`smt_premises`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn assume_generic_param_trait_laws(
        &self,
        var_name: &str,
        tp_name: &str,
        all_bounds: &[String],
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if var_name == "_" {
            return;
        }
        let mut saw_any_law = false;
        let mut fid = 0usize;
        for b in all_bounds {
            let Some(idecl) = self.defs.interfaces.get(b) else {
                continue;
            };
            for im in &idecl.methods {
                if !im.is_verify_law() || im.params.len() != 1 {
                    continue;
                }
                let Some(axiom) = extract_law_axiom_expr(im) else {
                    continue;
                };
                saw_any_law = true;
                let mut subst = BTreeMap::new();
                subst.insert(
                    "Self".to_string(),
                    Expr::new(ExprKind::Ident(tp_name.to_string()), span),
                );
                subst.insert(
                    im.params[0].name.clone(),
                    Expr::new(ExprKind::Ident(var_name.to_string()), span),
                );
                let instantiated = subst_and_alpha_rename_inline_expr(&axiom, &subst, &mut fid);
                let mut conjuncts = Vec::new();
                split_conjuncts_owned(instantiated, &mut conjuncts);
                for c in conjuncts {
                    env.assume_expr(&c, None);
                    // If a unary `@verify.law` proves `var >= 0` (including `var >= T.zero()`),
                    // also cap upper bound cleanly to `u64::MAX` for L0 non-negative reasoning.
                    if let ExprKind::Binary {
                        op: BinOp::Ge,
                        left,
                        right,
                    } = &c.kind
                        && matches!(&left.kind, ExprKind::Ident(v) if v == var_name)
                        && env.eval_abs_int(right, None).interval.is_exact() == Some(0)
                    {
                        let cur = env.get_int(var_name);
                        env.set_int(
                            var_name,
                            cur.refine_interval(Interval {
                                min: 0,
                                max: u64::MAX as i128,
                            }),
                        );
                    }
                    smt_premises.push((c, BTreeMap::new()));
                }
            }
        }
        if saw_any_law {
            smt_int_vars.insert(var_name.to_string());
        }
    }

    /// Instantiates all binary `@verify.law` axioms (e.g. `Eq::law_sym`, `Ord::law_cmp_eq`,
    /// or user-defined 2-arg laws) across every pair of parameters sharing the same generic
    /// type parameter `T`.
    pub(super) fn assume_generic_binary_trait_laws(
        &self,
        params: &[ParamDecl],
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        // Group parameter names by their generic type parameter name.
        let mut by_tp: BTreeMap<String, Vec<(String, Span)>> = BTreeMap::new();
        for p in params {
            if p.name == "_" {
                continue;
            }
            let base = self.resolve_base_type(&p.effective_type());
            if let TypeExpr::Named { name, args, .. } = base
                && args.is_empty()
                && self.fn_state.cur_type_param_bounds.contains_key(&name)
            {
                by_tp.entry(name).or_default().push((p.name.clone(), p.span));
            }
        }
        let mut fid = 10_000usize;
        for (tp_name, pvars) in by_tp {
            let Some(bounds) = self.fn_state.cur_type_param_bounds.get(&tp_name) else {
                continue;
            };
            let all_bounds = self.expand_supertraits(bounds);
            for b in &all_bounds {
                let Some(idecl) = self.defs.interfaces.get(b) else {
                    continue;
                };
                for im in &idecl.methods {
                    if !im.is_verify_law() || im.params.len() != 2 {
                        continue;
                    }
                    let Some(axiom) = extract_law_axiom_expr(im) else {
                        continue;
                    };
                    for (pa, sp) in &pvars {
                        for (pb, _) in &pvars {
                            smt_int_vars.insert(pa.clone());
                            smt_int_vars.insert(pb.clone());
                            let mut subst = BTreeMap::new();
                            subst.insert(
                                "Self".to_string(),
                                Expr::new(ExprKind::Ident(tp_name.clone()), *sp),
                            );
                            subst.insert(
                                im.params[0].name.clone(),
                                Expr::new(ExprKind::Ident(pa.clone()), *sp),
                            );
                            subst.insert(
                                im.params[1].name.clone(),
                                Expr::new(ExprKind::Ident(pb.clone()), *sp),
                            );
                            let inst =
                                subst_and_alpha_rename_inline_expr(&axiom, &subst, &mut fid);
                            let mut conjuncts = Vec::new();
                            split_conjuncts_owned(inst, &mut conjuncts);
                            for c in conjuncts {
                                env.assume_expr(&c, None);
                                smt_premises.push((c, BTreeMap::new()));
                            }
                        }
                    }
                }
            }
        }
    }

    /// Looks up the full (unstripped) pure body of method `mname` on `tname` for law unfolding.
    /// Prefers trait-impl implementations first, falling back to inherent methods (or stepping
    /// from a trivial delegating trait impl `self.m(other)` to the inherent method).
    fn lookup_law_inline_method(
        &self,
        tname: &str,
        mname: &str,
        arg_count_with_self: usize,
        prefer_inherent: bool,
    ) -> Option<FnDecl> {
        let matches_arity = |f: &FnDecl| {
            f.is_pure
                && !f.is_verify_law()
                && !f.params.iter().any(|p| p.is_inout)
                && f.params.len() == arg_count_with_self
                && !f.attrs.iter().any(|a| a.name == "verify.opaque")
        };
        if !prefer_inherent
            && let Some(cands) = self
                .defs
                .trait_law_method_bodies
                .get(&(tname.to_string(), mname.to_string()))
        {
            if let Some((_, f)) = cands.iter().find(|(tr, f)| !tr.is_empty() && matches_arity(f)) {
                return Some(f.clone());
            }
        }
        if let Some(cands) = self
            .defs
            .trait_law_method_bodies
            .get(&(tname.to_string(), mname.to_string()))
        {
            if let Some((_, f)) = cands.iter().find(|(tr, f)| tr.is_empty() && matches_arity(f)) {
                return Some(f.clone());
            }
        }
        None
    }

    /// Unfolds pure methods and overloaded operators of `tname` inside a `@verify.law` body
    /// so L0/Z3 verifies the law directly against `tname`'s actual implementation.
    fn inline_target_methods_in_law_expr(
        &self,
        expr: &Expr,
        tname: &str,
        target_vars: &BTreeSet<String>,
        depth: usize,
        fresh_id: &mut usize,
    ) -> Expr {
        if depth > 8 {
            return expr.clone();
        }
        let sp = expr.span;
        let is_target_expr = |e: &Expr| -> bool {
            match &e.kind {
                ExprKind::Ident(v) => target_vars.contains(v),
                ExprKind::RecordLit { name, .. } => name == tname,
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::Field { target, field } = &callee.kind {
                        if let ExprKind::Ident(tn) = &target.kind
                            && (tn == tname || tn == "Self")
                            && matches!(
                                field.as_str(),
                                "min_value" | "max_value" | "zero" | "one" | "default" | "new" | "from"
                            )
                        {
                            return true;
                        }
                    }
                    false
                }
                _ => false,
            }
        };

        match &expr.kind {
            ExprKind::Call { callee, args } => {
                let inlined_args: Vec<CallArg> = args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: self.inline_target_methods_in_law_expr(
                            &a.value,
                            tname,
                            target_vars,
                            depth + 1,
                            fresh_id,
                        ),
                    })
                    .collect();
                if let ExprKind::Field { target, field } = &callee.kind {
                    // 1. Static associated call `Target.m(args...)` / `Self.m(args...)`
                    if let ExprKind::Ident(tn) = &target.kind
                        && (tn == tname || tn == "Self")
                    {
                        if let Some(mdecl) =
                            self.lookup_law_inline_method(tname, field, inlined_args.len(), false)
                        {
                            if let Some(norm) = normalize_pure_early_returns_for_inline(&mdecl.body) {
                                let mut pmap = BTreeMap::new();
                                for (p, a) in mdecl.params.iter().zip(inlined_args.iter()) {
                                    pmap.insert(p.name.clone(), a.value.clone());
                                }
                                let sub = subst_and_alpha_rename_inline_expr(&norm, &pmap, fresh_id);
                                return self.inline_target_methods_in_law_expr(
                                    &sub,
                                    tname,
                                    target_vars,
                                    depth + 1,
                                    fresh_id,
                                );
                            }
                        }
                    }
                    // 2. Instance method call `recv.m(args...)` on `tname`
                    let inlined_target = self.inline_target_methods_in_law_expr(
                        target,
                        tname,
                        target_vars,
                        depth + 1,
                        fresh_id,
                    );
                    if is_target_expr(&inlined_target) {
                        // Detect trivial 1-line trait-impl delegation `self.m(other)` to avoid infinite loop
                        // by stepping directly to the inherent method on the second hop.
                        let is_self_delegate = |f: &FnDecl| -> bool {
                            f.body.stmts.is_empty()
                                && matches!(
                                    f.body.tail.as_deref().map(|t| &t.kind),
                                    Some(ExprKind::Call { callee: dc, args: da })
                                        if matches!(&dc.kind, ExprKind::Field { target: dt, field: df }
                                            if matches!(&dt.kind, ExprKind::Ident(s) if s == "self")
                                                && df == field
                                                && da.len() == inlined_args.len())
                                )
                        };
                        let mdecl_opt = self
                            .lookup_law_inline_method(tname, field, inlined_args.len() + 1, false)
                            .and_then(|f| {
                                if is_self_delegate(&f) {
                                    self.lookup_law_inline_method(
                                        tname,
                                        field,
                                        inlined_args.len() + 1,
                                        true,
                                    )
                                } else {
                                    Some(f)
                                }
                            });
                        if let Some(mdecl) = mdecl_opt {
                            if let Some(norm) = normalize_pure_early_returns_for_inline(&mdecl.body) {
                                let mut pmap = BTreeMap::new();
                                pmap.insert(mdecl.params[0].name.clone(), inlined_target);
                                for (p, a) in mdecl.params.iter().skip(1).zip(inlined_args.iter()) {
                                    pmap.insert(p.name.clone(), a.value.clone());
                                }
                                let sub = subst_and_alpha_rename_inline_expr(&norm, &pmap, fresh_id);
                                return self.inline_target_methods_in_law_expr(
                                    &sub,
                                    tname,
                                    target_vars,
                                    depth + 1,
                                    fresh_id,
                                );
                            }
                        }
                    }
                    return Expr::new(
                        ExprKind::Call {
                            callee: Box::new(Expr::new(
                                ExprKind::Field {
                                    target: Box::new(inlined_target),
                                    field: field.clone(),
                                },
                                callee.span,
                            )),
                            args: inlined_args,
                        },
                        sp,
                    );
                }
                Expr::new(
                    ExprKind::Call {
                        callee: Box::new(self.inline_target_methods_in_law_expr(
                            callee,
                            tname,
                            target_vars,
                            depth + 1,
                            fresh_id,
                        )),
                        args: inlined_args,
                    },
                    sp,
                )
            }
            ExprKind::Binary { op, left, right } => {
                let nl = self.inline_target_methods_in_law_expr(
                    left,
                    tname,
                    target_vars,
                    depth + 1,
                    fresh_id,
                );
                let nr = self.inline_target_methods_in_law_expr(
                    right,
                    tname,
                    target_vars,
                    depth + 1,
                    fresh_id,
                );
                // Desugar overloaded comparison/equality operators on non-primitive target types
                // (e.g. `record BytePct` implementing `Ord`/`PartialEq`) into their actual methods!
                if !is_native_op_primitive(tname) && (is_target_expr(&nl) || is_target_expr(&nr)) {
                    match op {
                        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                            if self.lookup_law_inline_method(tname, "cmp", 2, false).is_some() {
                                let cmp_call = Expr::new(
                                    ExprKind::Call {
                                        callee: Box::new(Expr::new(
                                            ExprKind::Field {
                                                target: Box::new(nl),
                                                field: "cmp".into(),
                                            },
                                            sp,
                                        )),
                                        args: vec![CallArg {
                                            name: None,
                                            value: nr,
                                        }],
                                    },
                                    sp,
                                );
                                let inlined_cmp = self.inline_target_methods_in_law_expr(
                                    &cmp_call,
                                    tname,
                                    target_vars,
                                    depth + 1,
                                    fresh_id,
                                );
                                return Expr::new(
                                    ExprKind::Binary {
                                        op: *op,
                                        left: Box::new(inlined_cmp),
                                        right: Box::new(Expr::new(ExprKind::Int(0), sp)),
                                    },
                                    sp,
                                );
                            }
                        }
                        BinOp::Eq | BinOp::Ne => {
                            if self.lookup_law_inline_method(tname, "eq", 2, false).is_some() {
                                let eq_call = Expr::new(
                                    ExprKind::Call {
                                        callee: Box::new(Expr::new(
                                            ExprKind::Field {
                                                target: Box::new(nl),
                                                field: "eq".into(),
                                            },
                                            sp,
                                        )),
                                        args: vec![CallArg {
                                            name: None,
                                            value: nr,
                                        }],
                                    },
                                    sp,
                                );
                                let inlined_eq = self.inline_target_methods_in_law_expr(
                                    &eq_call,
                                    tname,
                                    target_vars,
                                    depth + 1,
                                    fresh_id,
                                );
                                if *op == BinOp::Ne {
                                    return Expr::new(
                                        ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: Box::new(inlined_eq),
                                        },
                                        sp,
                                    );
                                }
                                return inlined_eq;
                            }
                        }
                        _ => {}
                    }
                }
                Expr::new(
                    ExprKind::Binary {
                        op: *op,
                        left: Box::new(nl),
                        right: Box::new(nr),
                    },
                    sp,
                )
            }
            ExprKind::Unary { op, expr: inner } => Expr::new(
                ExprKind::Unary {
                    op: *op,
                    expr: Box::new(self.inline_target_methods_in_law_expr(
                        inner,
                        tname,
                        target_vars,
                        depth + 1,
                        fresh_id,
                    )),
                },
                sp,
            ),
            ExprKind::Field { target, field } => {
                let nt = self.inline_target_methods_in_law_expr(
                    target,
                    tname,
                    target_vars,
                    depth + 1,
                    fresh_id,
                );
                if let ExprKind::RecordLit { fields, .. } = &nt.kind {
                    if let Some((_, val)) = fields.iter().find(|(fnm, _)| fnm == field) {
                        return val.clone();
                    }
                }
                Expr::new(
                    ExprKind::Field {
                        target: Box::new(nt),
                        field: field.clone(),
                    },
                    sp,
                )
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => Expr::new(
                ExprKind::If {
                    cond: Box::new(self.inline_target_methods_in_law_expr(
                        cond,
                        tname,
                        target_vars,
                        depth + 1,
                        fresh_id,
                    )),
                    then_block: self.inline_target_methods_in_law_block(
                        then_block,
                        tname,
                        target_vars,
                        depth + 1,
                        fresh_id,
                    ),
                    else_branch: else_branch.as_deref().map(|eb| {
                        Box::new(self.inline_target_methods_in_law_expr(
                            eb,
                            tname,
                            target_vars,
                            depth + 1,
                            fresh_id,
                        ))
                    }),
                },
                sp,
            ),
            ExprKind::Block(b) => Expr::new(
                ExprKind::Block(self.inline_target_methods_in_law_block(
                    b,
                    tname,
                    target_vars,
                    depth + 1,
                    fresh_id,
                )),
                sp,
            ),
            ExprKind::Wrapping(b) => Expr::new(
                ExprKind::Wrapping(self.inline_target_methods_in_law_block(
                    b,
                    tname,
                    target_vars,
                    depth + 1,
                    fresh_id,
                )),
                sp,
            ),
            _ => expr.clone(),
        }
    }

    fn inline_target_methods_in_law_block(
        &self,
        blk: &Block,
        tname: &str,
        target_vars: &BTreeSet<String>,
        depth: usize,
        fresh_id: &mut usize,
    ) -> Block {
        let mut nstmts = Vec::with_capacity(blk.stmts.len());
        for st in &blk.stmts {
            match st {
                Stmt::Let {
                    is_mut,
                    name,
                    ty,
                    value,
                    span,
                } => nstmts.push(Stmt::Let {
                    is_mut: *is_mut,
                    name: name.clone(),
                    ty: ty.clone(),
                    value: self.inline_target_methods_in_law_expr(
                        value,
                        tname,
                        target_vars,
                        depth + 1,
                        fresh_id,
                    ),
                    span: *span,
                }),
                Stmt::Expr {
                    expr,
                    is_discard,
                    span,
                } => nstmts.push(Stmt::Expr {
                    expr: self.inline_target_methods_in_law_expr(
                        expr,
                        tname,
                        target_vars,
                        depth + 1,
                        fresh_id,
                    ),
                    is_discard: *is_discard,
                    span: *span,
                }),
                Stmt::Return { value, span } => nstmts.push(Stmt::Return {
                    value: value.as_ref().map(|v| {
                        self.inline_target_methods_in_law_expr(v, tname, target_vars, depth + 1, fresh_id)
                    }),
                    span: *span,
                }),
                Stmt::Assert { cond, proof, span } => nstmts.push(Stmt::Assert {
                    cond: self.inline_target_methods_in_law_expr(
                        cond,
                        tname,
                        target_vars,
                        depth + 1,
                        fresh_id,
                    ),
                    proof: proof.as_ref().map(|b| {
                        self.inline_target_methods_in_law_block(b, tname, target_vars, depth + 1, fresh_id)
                    }),
                    span: *span,
                }),
                other => nstmts.push(other.clone()),
            }
        }
        Block {
            stmts: nstmts,
            tail: blk.tail.as_deref().map(|t| {
                Box::new(self.inline_target_methods_in_law_expr(
                    t,
                    tname,
                    target_vars,
                    depth + 1,
                    fresh_id,
                ))
            }),
            span: blk.span,
        }
    }

    /// Instantiates and formally verifies every `@verify.law` obligation declared by `idecl`
    /// against `imp.target_ty`'s actual implementation.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_impl_laws(
        &mut self,
        imp: &ImplDecl,
        iname: &str,
        tname: &str,
        idecl: &InterfaceDecl,
        eff_assoc_bindings: &[(String, TypeExpr)],
        iface_tp_subst: &BTreeMap<String, TypeExpr>,
        provided_map: &BTreeMap<String, FnDecl>,
    ) {
        let mut any_failed = false;
        for im in &idecl.methods {
            if !im.is_verify_law() {
                continue;
            }
            let mut expected =
                iface_method_to_fn_decl_with_assoc(im, &imp.target_ty, eff_assoc_bindings);
            if !iface_tp_subst.is_empty() {
                for p in &mut expected.params {
                    p.ty = subst_type_expr(&p.ty, iface_tp_subst);
                }
                if let Some(rt) = &mut expected.ret_ty {
                    *rt = subst_type_expr(rt, iface_tp_subst);
                }
            }
            let mut law_fn = if let Some(override_m) = provided_map.get(&im.name) {
                let mut cm = subst_fn_with_assoc(override_m, &imp.target_ty, eff_assoc_bindings);
                self.check_liskov_method_contract(iname, tname, im, &expected, &mut cm);
                cm
            } else if let Some(def_body) = &im.default_body {
                let mut lf = expected.clone();
                lf.body = def_body.clone();
                lf
            } else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0501".into(),
                    message: format!(
                        "missing proof body for `@verify.law` method `{}` in `impl {} for {}`",
                        im.name, iname, tname
                    ),
                    span: imp.span,
                    notes: vec![format!(
                        "provide a `@verify.law` proof body for `{}` or add a default body on trait `{}`",
                        im.name, iname
                    )],
                    counterexample: BTreeMap::new(),
                    counterexample_kind: None,
                });
                any_failed = true;
                continue;
            };

            let target_vars: BTreeSet<String> = law_fn
                .params
                .iter()
                .filter(|p| type_head_name(&p.ty) == tname)
                .map(|p| p.name.clone())
                .collect();
            let mut fresh_id = 0usize;
            law_fn.body = self.inline_target_methods_in_law_block(
                &law_fn.body,
                tname,
                &target_vars,
                0,
                &mut fresh_id,
            );
            clear_block_node_ids(&mut law_fn.body);
            for req in &mut law_fn.requires {
                clear_expr_node_ids(req);
            }
            for ens in &mut law_fn.ensures {
                clear_expr_node_ids(ens);
            }
            law_fn.name = format!("{}::{}::{}", tname, iname, im.name);
            law_fn.span = imp.span;
            law_fn.is_pure = true;

            let diag_before = self.acc.diagnostics.len();
            let warn_before = self.acc.warnings.len();
            let prev_in_law = self.fn_state.in_trait_law_check;
            self.fn_state.in_trait_law_check = true;
            self.check_fn(&law_fn);
            self.fn_state.in_trait_law_check = prev_in_law;
            self.acc.warnings.truncate(warn_before);

            if self.acc.diagnostics.len() > diag_before {
                any_failed = true;
                for d in &mut self.acc.diagnostics[diag_before..] {
                    if matches!(
                        d.code.as_str(),
                        "E0402" | "E0403" | "E0401" | "V1001" | "V1002" | "V1003" | "V1004"
                    ) {
                        d.code = "E0504".into();
                        d.message = format!(
                            "`@verify.law` `{}` failed for `impl {} for {}`: {}",
                            im.name, iname, tname, d.message
                        );
                        d.span = imp.span;
                        d.notes.push(format!(
                            "trait `{}` law `{}` must hold for every valid value of `{}` (certificate invalidated)",
                            iname, im.name, tname
                        ));
                    }
                }
            } else {
                self.push_proof_for_fn(
                    format!("{}::{}::{}", tname, iname, im.name),
                    ObligationKind::FunctionalContract,
                    ObligationCategory::Postcondition,
                    ProofTier::L0Fast,
                    imp.span,
                    format!(
                        "`@verify.law` `{}` proved for `impl {} for {}`",
                        im.name, iname, tname
                    ),
                );
            }
        }
        if any_failed {
            self.acc
                .failed_trait_laws
                .insert((iname.to_string(), tname.to_string()));
        }
    }

    /// Post-verification certificate gate: refuses any generic caller whose type argument
    /// relies on a trait implementation whose `@verify.law` verification failed.
    pub(super) fn enforce_trait_law_certificates(&mut self) {
        if self.acc.failed_trait_laws.is_empty() || self.acc.generic_bound_uses.is_empty() {
            return;
        }
        let uses = std::mem::take(&mut self.acc.generic_bound_uses);
        let mut emitted: BTreeSet<(String, String, u32, usize, usize)> = BTreeSet::new();
        for (bound_trait, concrete_ty, span) in uses {
            let expanded = self.expand_supertraits(std::slice::from_ref(&bound_trait));
            if let Some(failed_tr) = expanded
                .iter()
                .find(|tr| self.acc.failed_trait_laws.contains(&((*tr).clone(), concrete_ty.clone())))
            {
                let dedup_key = (
                    bound_trait.clone(),
                    concrete_ty.clone(),
                    span.file_id,
                    span.start,
                    span.end,
                );
                if emitted.insert(dedup_key) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0505".into(),
                        message: format!(
                            "generic bound `{}` refused for `{}`: `@verify.law` verification failed for `impl {} for {}`",
                            bound_trait, concrete_ty, failed_tr, concrete_ty
                        ),
                        span,
                        notes: vec![format!(
                            "fix `impl {} for {}` so all `@verify.law` obligations pass before using `{}` as `{}`",
                            failed_tr, concrete_ty, concrete_ty, bound_trait
                        )],
                        counterexample: BTreeMap::new(),
                        counterexample_kind: None,
                    });
                }
            }
        }
    }
}
