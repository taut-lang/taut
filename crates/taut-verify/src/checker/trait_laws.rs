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
    fn norm_expr(e: &Expr) -> Option<Expr> {
        let sp = e.span;
        match &e.kind {
            ExprKind::Block(b) => go(&b.stmts, b.tail.as_deref(), b.span),
            ExprKind::Match { scrutinee, arms } => {
                let ns = norm_expr(scrutinee)?;
                let mut narms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let nb = norm_expr(&arm.body)?;
                    let ng = match &arm.guard {
                        Some(g) => Some(norm_expr(g)?),
                        None => None,
                    };
                    narms.push(MatchArm {
                        patterns: arm.patterns.clone(),
                        guard: ng,
                        body: nb,
                        span: arm.span,
                    });
                }
                Some(Expr::new(
                    ExprKind::Match {
                        scrutinee: Box::new(ns),
                        arms: narms,
                    },
                    sp,
                ))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let nc = norm_expr(cond)?;
                let nt = go(&then_block.stmts, then_block.tail.as_deref(), then_block.span)?;
                let ne = match else_branch.as_deref() {
                    Some(eb) => Some(Box::new(norm_expr(eb)?)),
                    None => None,
                };
                Some(Expr::new(
                    ExprKind::If {
                        cond: Box::new(nc),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(nt)),
                            span: then_block.span,
                        },
                        else_branch: ne,
                    },
                    sp,
                ))
            }
            _ => Some(e.clone()),
        }
    }
    fn go(stmts: &[Stmt], tail: Option<&Expr>, span: Span) -> Option<Expr> {
        if stmts.is_empty() {
            return tail.and_then(norm_expr);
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
    /// generic function's `cur_type_param_bounds` or concrete component law context
    /// `cur_law_component_types` (including supertraits).
    pub(super) fn is_active_generic_trait_method(&self, field: &str) -> bool {
        for bounds in self
            .fn_state
            .cur_type_param_bounds
            .values()
            .chain(self.fn_state.cur_law_component_types.values())
        {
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
        for tn in self.fn_state.cur_var_type_names.values() {
            if let Some(iface) = tn.strip_prefix("__dyn_") {
                for b in self.expand_supertraits(&[iface.to_string()]) {
                    if let Some(idecl) = self.defs.interfaces.get(&b)
                        && idecl.methods.iter().any(|m| {
                            !m.is_verify_law()
                                && m.is_pure
                                && m.params.first().is_some_and(|p| p.name == "self")
                                && m.name == field
                        })
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(super) fn record_dyn_coercion_use(
        &mut self,
        expected: &TypeExpr,
        actual: &TypeExpr,
        span: Span,
    ) {
        let base_exp = self.resolve_base_type(expected);
        if let TypeExpr::Dyn { interface, .. } = base_exp
            && !matches!(self.resolve_base_type(actual), TypeExpr::Dyn { .. })
            && self.type_implements(actual, &interface)
        {
            self.acc
                .generic_bound_uses
                .push((interface, type_head_name(actual), span));
        }
    }

    fn smt_sort_str_for_law_param(
        &self,
        ty: &TypeExpr,
        self_ty_name: &str,
        self_sort_str: &str,
    ) -> String {
        if let TypeExpr::Named { name, args, .. } = ty
            && args.is_empty()
            && (name == "Self" || name == self_ty_name)
        {
            return self_sort_str.to_string();
        }
        if self.is_bool_ty(ty) {
            return "Bool".to_string();
        }
        if self.is_float_ty(ty) {
            return "Float64".to_string();
        }
        if let TypeExpr::Named { name, args, .. } = self.resolve_base_type(ty)
            && args.is_empty()
            && let Some(ed) = self.smt.adt_registry.enums.get(&name)
        {
            return ed.sort_sym.clone();
        }
        "Int".to_string()
    }

    /// Registers uninterpreted SMT functions for all pure non-law trait methods available on:
    /// 1. The current generic function's bounded type parameters (`cur_type_param_bounds`).
    /// 2. Concrete component types (`cur_law_component_types`) during compositional `@verify.law`
    ///    verification, together with their quantified `@verify.law` SMT axioms (validated
    ///    fail-closed via `trait_law_deps` + `enforce_trait_law_certificates`).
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
                    let param_sorts: Vec<String> = im
                        .params
                        .iter()
                        .map(|p| self.smt_sort_str_for_law_param(&p.ty, tp, "Int"))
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

        // Receiver trait-method UFs for `dyn Trait` parameters (`__dyn_<Trait>`).
        let mut seen_dyn: BTreeSet<String> = BTreeSet::new();
        for tn in self.fn_state.cur_var_type_names.values() {
            let Some(iface) = tn.strip_prefix("__dyn_") else {
                continue;
            };
            if !seen_dyn.insert(tn.clone()) {
                continue;
            }
            for b in self.expand_supertraits(&[iface.to_string()]) {
                let Some(idecl) = self.defs.interfaces.get(&b) else {
                    continue;
                };
                for im in &idecl.methods {
                    if im.is_verify_law() || !im.is_pure {
                        continue;
                    }
                    let has_self = im.params.first().is_some_and(|p| p.name == "self");
                    if !has_self {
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
                    let param_sorts: Vec<String> = im
                        .params
                        .iter()
                        .map(|p| self.smt_sort_str_for_law_param(&p.ty, tn, "Int"))
                        .collect();
                    let prefix = if ret_sort == SmtSort::Bool {
                        "__taut_tmb__"
                    } else {
                        "__taut_tm__"
                    };
                    let uf_sym = format!("{}{}__{}", prefix, tn, im.name);
                    q.register_trait_method_uf(
                        tn.clone(),
                        im.name.clone(),
                        uf_sym,
                        true,
                        param_sorts,
                        ret_sort,
                    );
                }
            }
        }

        // Compositional concrete component trait UFs + quantified `@verify.law` axioms.
        for (comp_ty, raw_traits) in &self.fn_state.cur_law_component_types {
            let comp_sort_str = if let Some(ed) = self.smt.adt_registry.enums.get(comp_ty) {
                ed.sort_sym.clone()
            } else if comp_ty == "Bool" {
                "Bool".to_string()
            } else {
                "Int".to_string()
            };
            let is_adt = self.smt.adt_registry.enums.contains_key(comp_ty);
            let all_traits = self.expand_supertraits(raw_traits);
            let mut comp_ufs: Vec<String> = Vec::new();
            for b in &all_traits {
                let Some(idecl) = self.defs.interfaces.get(b) else {
                    continue;
                };
                for im in &idecl.methods {
                    if im.is_verify_law() || !im.is_pure {
                        continue;
                    }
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
                    let param_sorts: Vec<String> = im
                        .params
                        .iter()
                        .map(|p| self.smt_sort_str_for_law_param(&p.ty, comp_ty, &comp_sort_str))
                        .collect();
                    let prefix = if ret_sort == SmtSort::Bool {
                        "__taut_tmb__"
                    } else {
                        "__taut_tm__"
                    };
                    let uf_sym = format!("{}{}__{}", prefix, comp_ty, im.name);
                    q.register_trait_method_uf(
                        comp_ty.clone(),
                        im.name.clone(),
                        uf_sym.clone(),
                        has_self,
                        param_sorts,
                        ret_sort,
                    );
                    comp_ufs.push(uf_sym);
                }
            }
            if comp_ufs.is_empty() {
                continue;
            }
            let mut fid = 50_000usize;
            for b in &all_traits {
                let Some(idecl) = self.defs.interfaces.get(b) else {
                    continue;
                };
                for im in &idecl.methods {
                    if !im.is_verify_law() || !(im.params.len() == 1 || im.params.len() == 2) {
                        continue;
                    }
                    let Some(axiom) = extract_law_axiom_expr(im) else {
                        continue;
                    };
                    let mut subst = BTreeMap::new();
                    subst.insert(
                        "Self".to_string(),
                        Expr::new(ExprKind::Ident(comp_ty.clone()), im.span),
                    );
                    subst.insert(
                        im.params[0].name.clone(),
                        Expr::new(ExprKind::Ident("__law_p0".to_string()), im.span),
                    );
                    if im.params.len() == 2 {
                        subst.insert(
                            im.params[1].name.clone(),
                            Expr::new(ExprKind::Ident("__law_p1".to_string()), im.span),
                        );
                    }
                    let inst = subst_and_alpha_rename_inline_expr(&axiom, &subst, &mut fid);
                    // Temporarily register bound vars in `q` so canonicalization & encoding succeed.
                    q.var_type_names
                        .insert("__law_p0".to_string(), comp_ty.clone());
                    if is_adt {
                        q.adt_vars.insert("__law_p0".to_string(), comp_ty.clone());
                    } else if comp_sort_str == "Bool" {
                        q.vars.insert("__law_p0".to_string(), SmtSort::Bool);
                    } else {
                        q.vars.insert("__law_p0".to_string(), SmtSort::Int);
                    }
                    if im.params.len() == 2 {
                        q.var_type_names
                            .insert("__law_p1".to_string(), comp_ty.clone());
                        if is_adt {
                            q.adt_vars.insert("__law_p1".to_string(), comp_ty.clone());
                        } else if comp_sort_str == "Bool" {
                            q.vars.insert("__law_p1".to_string(), SmtSort::Bool);
                        } else {
                            q.vars.insert("__law_p1".to_string(), SmtSort::Int);
                        }
                    }
                    let canon = q.canonicalize_expr_calls_with_subst(&inst, &BTreeMap::new());
                    let encoded = q.encode_expr(&canon, &BTreeMap::new());
                    q.var_type_names.remove("__law_p0");
                    q.var_type_names.remove("__law_p1");
                    q.adt_vars.remove("__law_p0");
                    q.adt_vars.remove("__law_p1");
                    q.vars.remove("__law_p0");
                    q.vars.remove("__law_p1");
                    if let Ok(enc_str) = encoded {
                        let req_ufs: Vec<String> = comp_ufs
                            .iter()
                            .filter(|uf| enc_str.contains(uf.as_str()))
                            .cloned()
                            .collect();
                        if !req_ufs.is_empty() {
                            let binders = if im.params.len() == 1 {
                                format!("((__law_p0 {}))", comp_sort_str)
                            } else {
                                format!(
                                    "((__law_p0 {}) (__law_p1 {}))",
                                    comp_sort_str, comp_sort_str
                                )
                            };
                            q.add_trait_law_axiom(
                                req_ufs,
                                format!("(assert (forall {} {}))", binders, enc_str),
                            );
                        }
                    }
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
                    // 3. Pure IEEE-754 `total_cmp` on float fields (e.g. `TotalFloat.val.total_cmp(...)`)
                    if field == "total_cmp" && inlined_args.len() == 1 {
                        if let Some(mdecl) = self
                            .lookup_law_inline_method("Float", "total_cmp", 2, true)
                            .or_else(|| self.lookup_law_inline_method("Float", "total_cmp", 2, false))
                        {
                            if let Some(norm) = normalize_pure_early_returns_for_inline(&mdecl.body) {
                                let mut pmap = BTreeMap::new();
                                pmap.insert(mdecl.params[0].name.clone(), inlined_target);
                                pmap.insert(mdecl.params[1].name.clone(), inlined_args[0].value.clone());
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
                // Desugar overloaded `==`/`!=`/`<`/`<=`/`>`/`>=` on non-primitive component fields
                // (e.g. `self.a == other.a` where `a: ExprTag`) into `.eq`/`.cmp` so compositional
                // `@verify.law` axioms match uniformly whether written via operator or method syntax.
                let comp_field_ty = |e: &Expr| -> Option<String> {
                    if let ExprKind::Field { target, field } = &e.kind
                        && is_target_expr(target)
                        && let Some(rec) = self.defs.records.get(tname)
                        && let Some(fd) = rec.fields.iter().find(|f| f.name == *field)
                    {
                        let ft = type_head_name(&fd.ty);
                        if ft != tname && !is_native_op_primitive(&ft) {
                            return Some(ft);
                        }
                    }
                    None
                };
                if let Some(ft) = comp_field_ty(&nl).or_else(|| comp_field_ty(&nr)) {
                    match op {
                        BinOp::Eq | BinOp::Ne
                            if self
                                .defs
                                .interface_impls
                                .contains(&("PartialEq".to_string(), ft.clone()))
                                || self
                                    .defs
                                    .interface_impls
                                    .contains(&("Eq".to_string(), ft.clone())) =>
                        {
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
                            return if *op == BinOp::Ne {
                                Expr::new(
                                    ExprKind::Unary {
                                        op: UnOp::Not,
                                        expr: Box::new(eq_call),
                                    },
                                    sp,
                                )
                            } else {
                                eq_call
                            };
                        }
                        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                            if self
                                .defs
                                .interface_impls
                                .contains(&("Ord".to_string(), ft.clone())) =>
                        {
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
                            return Expr::new(
                                ExprKind::Binary {
                                    op: *op,
                                    left: Box::new(cmp_call),
                                    right: Box::new(Expr::new(ExprKind::Int(0), sp)),
                                },
                                sp,
                            );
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
            if let Some(override_m) = provided_map.get(&im.name) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0504".into(),
                    message: format!(
                        "cannot override sealed `@verify.law` method `{}` in `impl {} for {}`",
                        im.name, iname, tname
                    ),
                    span: override_m.span,
                    notes: vec![format!(
                        "trait `{}` seals `@verify.law` `{}` against concrete `impl` overrides (certificate invalidated); remove `{}` from `impl {} for {}` so the trait's canonical law body is verified",
                        iname, im.name, im.name, iname, tname
                    )],
                    counterexample: BTreeMap::new(),
                    counterexample_kind: None,
                });
                any_failed = true;
            }
            let mut law_fn = if let Some(def_body) = &im.default_body {
                let mut lf = expected.clone();
                lf.body = def_body.clone();
                lf
            } else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0501".into(),
                    message: format!(
                        "missing canonical body for `@verify.law` method `{}` on trait `{}` (required by `impl {} for {}`)",
                        im.name, iname, iname, tname
                    ),
                    span: imp.span,
                    notes: vec![format!(
                        "define the canonical `@verify.law` body for `{}` on trait `{}`",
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

            let comp_types = self.collect_law_component_types(tname, &law_fn.body);
            if !comp_types.is_empty() {
                let dep_entry = self
                    .acc
                    .trait_law_deps
                    .entry((iname.to_string(), tname.to_string()))
                    .or_default();
                for (comp_ty, trs) in &comp_types {
                    for tr in trs {
                        dep_entry.push((tr.clone(), comp_ty.clone(), imp.span));
                    }
                }
            }

            let diag_before = self.acc.diagnostics.len();
            let warn_before = self.acc.warnings.len();
            let prev_in_law = self.fn_state.in_trait_law_check;
            let prev_comp_types =
                std::mem::replace(&mut self.fn_state.cur_law_component_types, comp_types);
            self.fn_state.in_trait_law_check = true;
            self.check_fn(&law_fn);
            self.fn_state.in_trait_law_check = prev_in_law;
            self.fn_state.cur_law_component_types = prev_comp_types;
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
            }
            // Note: `self.check_fn(&law_fn)` already emitted the authentic, kernel-witnessed
            // `L0Fast` / `L1Smt` proof record for `{}::{}::{}` (no placeholder `L0Fast` record!).
        }
        if any_failed {
            self.acc
                .failed_trait_laws
                .insert((iname.to_string(), tname.to_string()));
        }
    }

    /// Collects concrete component types (record fields / enum payloads) of `tname` whose
    /// trait methods are called in `law_body` and that implement at least one `@verify.law` trait.
    fn collect_law_component_types(&self, tname: &str, law_body: &Block) -> BTreeMap<String, Vec<String>> {
        fn collect_methods_expr(e: &Expr, out: &mut BTreeSet<String>) {
            match &e.kind {
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Field { target, field } = &callee.kind {
                        out.insert(field.clone());
                        collect_methods_expr(target, out);
                    } else {
                        collect_methods_expr(callee, out);
                    }
                    for a in args {
                        collect_methods_expr(&a.value, out);
                    }
                }
                ExprKind::Binary { left, right, .. } => {
                    collect_methods_expr(left, out);
                    collect_methods_expr(right, out);
                }
                ExprKind::Unary { expr, .. }
                | ExprKind::Field { target: expr, .. }
                | ExprKind::TupleIndex { target: expr, .. }
                | ExprKind::Cast { expr, .. } => collect_methods_expr(expr, out),
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    collect_methods_expr(cond, out);
                    collect_methods_block(then_block, out);
                    if let Some(eb) = else_branch {
                        collect_methods_expr(eb, out);
                    }
                }
                ExprKind::Match { scrutinee, arms } => {
                    collect_methods_expr(scrutinee, out);
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            collect_methods_expr(g, out);
                        }
                        collect_methods_expr(&arm.body, out);
                    }
                }
                ExprKind::Block(b) | ExprKind::Wrapping(b) => collect_methods_block(b, out),
                _ => {}
            }
        }
        fn collect_methods_block(b: &Block, out: &mut BTreeSet<String>) {
            for st in &b.stmts {
                match st {
                    Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => {
                        collect_methods_expr(value, out)
                    }
                    Stmt::Return { value: Some(v), .. } => collect_methods_expr(v, out),
                    Stmt::Assert { cond, .. } => collect_methods_expr(cond, out),
                    _ => {}
                }
            }
            if let Some(t) = &b.tail {
                collect_methods_expr(t, out);
            }
        }

        let mut called_methods = BTreeSet::new();
        collect_methods_block(law_body, &mut called_methods);
        if called_methods.is_empty() {
            return BTreeMap::new();
        }

        let mut candidate_tys: BTreeSet<String> = BTreeSet::new();
        if let Some(rec) = self.defs.records.get(tname) {
            for fld in &rec.fields {
                let ft = type_head_name(&fld.ty);
                if ft != tname && !is_native_op_primitive(&ft) {
                    candidate_tys.insert(ft);
                }
            }
        }
        if let Some(en) = self.defs.enums.get(tname) {
            for v in &en.variants {
                for fty in &v.fields {
                    let ft = type_head_name(&fty.ty);
                    if ft != tname && !is_native_op_primitive(&ft) {
                        candidate_tys.insert(ft);
                    }
                }
            }
        }

        let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for comp_ty in candidate_tys {
            let mut impl_traits: Vec<String> = Vec::new();
            for (tr_name, ty_name) in self.defs.interface_impls.iter() {
                if ty_name == &comp_ty {
                    impl_traits.push(tr_name.clone());
                }
            }
            if let Some(ta) = self.defs.type_aliases.get(&comp_ty)
                && ta.is_distinct
            {
                impl_traits.extend(ta.distinct_derives());
            }
            if impl_traits.is_empty() {
                continue;
            }
            let expanded = self.expand_supertraits(&impl_traits);
            let mut active_law_traits = Vec::new();
            for tr in &expanded {
                let Some(idecl) = self.defs.interfaces.get(tr) else {
                    continue;
                };
                if !idecl.methods.iter().any(|m| m.is_verify_law()) {
                    continue;
                }
                let tr_expanded = self.expand_supertraits(std::slice::from_ref(tr));
                let matches_called = tr_expanded.iter().any(|st| {
                    self.defs.interfaces.get(st).is_some_and(|sd| {
                        sd.methods
                            .iter()
                            .any(|m| !m.is_verify_law() && m.is_pure && called_methods.contains(&m.name))
                    })
                });
                if matches_called {
                    active_law_traits.push(tr.clone());
                }
            }
            if !active_law_traits.is_empty() {
                out.insert(comp_ty, active_law_traits);
            }
        }
        out
    }

    /// Post-verification certificate gate:
    /// 1. Fail-closed cycle detection on compositional `trait_law_deps`.
    /// 2. Fixed-point failure propagation through `trait_law_deps` (if a component type `BadField`
    ///    failed `Eq`, any composite `Wrapper` relying on `(Eq, BadField)` is invalidated too!).
    /// 3. Refuses any generic caller / generic type / `dyn` coercion whose type argument relies on
    ///    a trait implementation whose `@verify.law` verification failed (`E0505`).
    pub(super) fn enforce_trait_law_certificates(&mut self) {
        let deps = std::mem::take(&mut self.acc.trait_law_deps);
        if !deps.is_empty() {
            // 1. Detect circular compositional law dependencies (fail-closed!).
            let mut emitted_comp: BTreeSet<(String, String, String, String)> = BTreeSet::new();
            for (node, node_deps) in &deps {
                let mut visited: BTreeSet<(String, String)> = BTreeSet::new();
                let mut stack: Vec<(String, String)> = node_deps
                    .iter()
                    .map(|(dt, dy, _)| (dt.clone(), dy.clone()))
                    .collect();
                let mut has_cycle = false;
                while let Some(cur) = stack.pop() {
                    if &cur == node {
                        has_cycle = true;
                        break;
                    }
                    if !visited.insert(cur.clone()) {
                        continue;
                    }
                    if let Some(nexts) = deps.get(&cur) {
                        for (nt, ny, _) in nexts {
                            stack.push((nt.clone(), ny.clone()));
                        }
                    }
                }
                if has_cycle {
                    self.acc.failed_trait_laws.insert(node.clone());
                    let sp = node_deps.first().map(|(_, _, s)| *s).unwrap_or_default();
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0504".into(),
                        message: format!(
                            "`@verify.law` verification failed for `impl {} for {}`: cyclic trait-law dependency detected",
                            node.0, node.1
                        ),
                        span: sp,
                        notes: vec![
                            "compositional `@verify.law` proofs must be acyclic (fail-closed)".into(),
                        ],
                        counterexample: BTreeMap::new(),
                        counterexample_kind: None,
                    });
                }
            }

            // 2. Fixed-point failure propagation through `trait_law_deps`.
            loop {
                let mut changed = false;
                for ((tr, ty), node_deps) in &deps {
                    if self.acc.failed_trait_laws.contains(&(tr.clone(), ty.clone())) {
                        continue;
                    }
                    for (dep_tr, dep_ty, sp) in node_deps {
                        let expanded = self.expand_supertraits(std::slice::from_ref(dep_tr));
                        if let Some(failed_tr) = expanded.iter().find(|st| {
                            self.acc
                                .failed_trait_laws
                                .contains(&((*st).clone(), dep_ty.clone()))
                        }) {
                            self.acc.failed_trait_laws.insert((tr.clone(), ty.clone()));
                            if emitted_comp.insert((
                                tr.clone(),
                                ty.clone(),
                                failed_tr.clone(),
                                dep_ty.clone(),
                            )) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0504".into(),
                                    message: format!(
                                        "`@verify.law` verification invalidated for `impl {} for {}`: component type `{}` failed `{}` law verification",
                                        tr, ty, dep_ty, failed_tr
                                    ),
                                    span: *sp,
                                    notes: vec![format!(
                                        "fix `impl {} for {}` so its `@verify.law` obligations pass",
                                        failed_tr, dep_ty
                                    )],
                                    counterexample: BTreeMap::new(),
                                    counterexample_kind: None,
                                });
                            }
                            changed = true;
                            break;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }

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
