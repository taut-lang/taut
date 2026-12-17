//! Pure early-return normalization, higher-order callback contract rendering/synthesis,
//! and shared named-constant collection for Lean 4 export (`D-78` Phase 3A.1).

use super::pkg_export::short_named_type;
use super::synth::{
    expr_is_pure_decidable_arith, is_int_or_bool_ty, pattern_is_decidable_scalar, strip_casts,
};
use super::{
    LeanRenderCtx, RefinedAliasMap, TypeDomainResolver, conjoin_lean_props,
    render_domain_alias_prop, render_lean_expr_with_ctx, render_lean_type_erased,
    sanitize_lean_ident, sanitize_lean_ident_raw,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Shared normalizing `simp only` lemma set converting Lean 4 `Bool`/`decide`/`ite` goals and
/// hypotheses into pure `Prop` arithmetic/logic without looping (`Bool.eq_iff_iff` is deliberately
/// applied once via `apply Bool.eq_iff_iff.mpr`, never placed inside this `simp` set).
pub(super) const LEAN_BOOL_PROP_SIMP: &str = "Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff";

// =========================================================================
// 1. Named-Constant Collection Across Expressions, Patterns & Type Domains
// =========================================================================

struct ConstRefCollector<'a> {
    known_consts: &'a BTreeSet<String>,
    out: &'a mut BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for ConstRefCollector<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}

    fn visit_pattern(&mut self, pat: &'ast Pattern) {
        match pat {
            Pattern::Variant {
                name,
                binding: None,
                ..
            }
            | Pattern::Ident(name, _) => {
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                if self.known_consts.contains(short) {
                    self.out.insert(short.to_string());
                }
            }
            Pattern::ConstRange {
                start_const,
                end_const,
                ..
            } => {
                if let Some(s) = start_const {
                    let short = s.rsplit('.').next().unwrap_or(s.as_str());
                    if self.known_consts.contains(short) {
                        self.out.insert(short.to_string());
                    }
                }
                if let Some(e) = end_const {
                    let short = e.rsplit('.').next().unwrap_or(e.as_str());
                    if self.known_consts.contains(short) {
                        self.out.insert(short.to_string());
                    }
                }
            }
            _ => {}
        }
        walk_pattern(self, pat);
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Ident(name) = &expr.kind {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            if self.known_consts.contains(short) {
                self.out.insert(short.to_string());
            }
        }
        walk_expr(self, expr);
    }
}

/// Collects sanitized Lean 4 names of every top-level scalar `const` referenced across `f.body`,
/// `f.requires`, `ens`, inline parameter refinements, `type ... where` / `alias ... where`
/// domains, element domains, and higher-order callback contracts (including transitive
/// const-to-const dependencies).
pub(super) fn collect_used_const_lean_names(
    f: &FnDecl,
    ens: Option<&Expr>,
    domain_resolver: &TypeDomainResolver,
    consts: &BTreeMap<String, i64>,
    const_deps: &BTreeMap<String, BTreeSet<String>>,
) -> Vec<String> {
    let known: BTreeSet<String> = consts
        .keys()
        .filter(|k| !k.contains('.'))
        .cloned()
        .chain(const_deps.keys().cloned())
        .collect();
    if known.is_empty() {
        return Vec::new();
    }
    let mut found: BTreeSet<String> = BTreeSet::new();
    {
        let mut vis = ConstRefCollector {
            known_consts: &known,
            out: &mut found,
        };
        vis.visit_block(&f.body);
        for req in &f.requires {
            vis.visit_expr(req);
        }
        if let Some(e) = ens {
            vis.visit_expr(e);
        }
        for p in &f.params {
            if let Some(pred) = &p.predicate {
                vis.visit_expr(pred);
            }
            let dom = domain_resolver.resolve(&p.ty);
            for r in &dom.refinements {
                vis.visit_expr(r);
            }
            if let Some(ed) = dom.elem_domain.as_deref() {
                for r in &ed.refinements {
                    vis.visit_expr(r);
                }
            }
            if let TypeExpr::Fn {
                params: cb_params,
                contract: Some(fc),
                ..
            } = &dom.base_ty
            {
                for cp in cb_params {
                    for r in &domain_resolver.resolve(cp).refinements {
                        vis.visit_expr(r);
                    }
                }
                for r in &fc.requires {
                    vis.visit_expr(r);
                }
                for e in &fc.ensures {
                    vis.visit_expr(e);
                }
            }
        }
    }
    // Fixed-point closure over const-to-const references (`const HI = LO + 15`).
    let mut work: Vec<String> = found.iter().cloned().collect();
    while let Some(cur) = work.pop() {
        if let Some(deps) = const_deps.get(&cur) {
            for d in deps {
                if found.insert(d.clone()) {
                    work.push(d.clone());
                }
            }
        }
    }
    found.into_iter().map(|c| sanitize_lean_ident(&c)).collect()
}

/// Collects direct `const` names referenced in a single constant initializer expression.
pub(super) fn collect_const_expr_refs(
    expr: &Expr,
    known_consts: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut vis = ConstRefCollector {
        known_consts,
        out: &mut out,
    };
    vis.visit_expr(expr);
    out
}

// =========================================================================
// 2. Pure Early-Return Normalization (`if c { return a }; b` -> `if c { a } else { b }`)
// =========================================================================

struct ReturnFinder(bool);

impl<'ast> AstVisitor<'ast> for ReturnFinder {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}
    fn visit_stmt(&mut self, st: &'ast Stmt) {
        if self.0 {
            return;
        }
        if matches!(st, Stmt::Return { .. }) {
            self.0 = true;
            return;
        }
        walk_stmt(self, st);
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.0 {
            return;
        }
        // Do not descend into nested lambdas (their `return` targets the lambda, not outer fn).
        if matches!(expr.kind, ExprKind::Lambda { .. }) {
            return;
        }
        walk_expr(self, expr);
    }
}

fn block_has_return_stmt(blk: &Block) -> bool {
    let mut f = ReturnFinder(false);
    f.visit_block(blk);
    f.0
}

fn expr_has_return_stmt(expr: &Expr) -> bool {
    let mut f = ReturnFinder(false);
    f.visit_expr(expr);
    f.0
}

fn block_always_returns_pure(blk: &Block) -> bool {
    for st in &blk.stmts {
        match st {
            Stmt::Return { value: Some(_), .. } => return true,
            Stmt::Expr { expr, .. } if expr_always_returns_pure(expr) => return true,
            _ => {}
        }
    }
    blk.tail.as_deref().is_some_and(expr_always_returns_pure)
}

fn expr_always_returns_pure(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) => block_always_returns_pure(b),
        ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } => block_always_returns_pure(then_block) && expr_always_returns_pure(eb),
        ExprKind::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| expr_always_returns_pure(&a.body))
        }
        _ => false,
    }
}

fn pattern_binds_no_vars(pat: &Pattern) -> bool {
    match pat {
        Pattern::Wildcard(_)
        | Pattern::Int(..)
        | Pattern::Bool(..)
        | Pattern::Str(..)
        | Pattern::Range { .. }
        | Pattern::ConstRange { .. } => true,
        Pattern::Variant { binding, .. } => binding.is_none(),
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            patterns.iter().all(pattern_binds_no_vars)
        }
        Pattern::Record { fields, .. } => fields.iter().all(|(_, p)| pattern_binds_no_vars(p)),
        Pattern::Ident(..) | Pattern::Bind { .. } => false,
    }
}

fn norm_expr_with_cont(
    expr: &Expr,
    cont: Option<&Block>,
    budget: &mut usize,
) -> Option<Expr> {
    if cont.is_none() && !expr_has_return_stmt(expr) {
        return Some(expr.clone());
    }
    match &expr.kind {
        ExprKind::Block(b) => {
            let nb = norm_slice_with_cont(&b.stmts, b.tail.as_deref(), cont, b.span, budget)?;
            Some(Expr {
                kind: ExprKind::Block(nb),
                span: expr.span,
                id: expr.id,
            })
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            if expr_has_return_stmt(cond) {
                return None;
            }
            let then_needs_cont = !block_always_returns_pure(then_block);
            let else_needs_cont = else_branch
                .as_deref()
                .is_none_or(|eb| !expr_always_returns_pure(eb));
            if cont.is_some() && then_needs_cont && else_needs_cont {
                if *budget == 0 {
                    return None;
                }
                *budget -= 1;
            }
            let nthen = norm_slice_with_cont(
                &then_block.stmts,
                then_block.tail.as_deref(),
                if then_needs_cont { cont } else { None },
                then_block.span,
                budget,
            )?;
            let nelse = if let Some(eb) = else_branch.as_deref() {
                let eb_cont = if else_needs_cont { cont } else { None };
                norm_expr_with_cont(eb, eb_cont, budget)?
            } else {
                let c = cont?;
                Expr::new(ExprKind::Block(c.clone()), expr.span)
            };
            Some(Expr {
                kind: ExprKind::If {
                    cond: cond.clone(),
                    then_block: nthen,
                    else_branch: Some(Box::new(nelse)),
                },
                span: expr.span,
                id: expr.id,
            })
        }
        ExprKind::Match { scrutinee, arms } => {
            if expr_has_return_stmt(scrutinee) {
                return None;
            }
            let cont_users = arms
                .iter()
                .filter(|a| !expr_always_returns_pure(&a.body))
                .count();
            if cont.is_some() && cont_users > 1 {
                let extra = cont_users - 1;
                if *budget < extra {
                    return None;
                }
                *budget -= extra;
            }
            let mut narms = Vec::with_capacity(arms.len());
            for arm in arms {
                if arm.guard.as_ref().is_some_and(expr_has_return_stmt) {
                    return None;
                }
                let arm_cont = if expr_always_returns_pure(&arm.body) {
                    None
                } else {
                    if cont.is_some() && !arm.patterns.iter().all(pattern_binds_no_vars) {
                        return None;
                    }
                    cont
                };
                let nbody = norm_expr_with_cont(&arm.body, arm_cont, budget)?;
                narms.push(MatchArm {
                    patterns: arm.patterns.clone(),
                    guard: arm.guard.clone(),
                    body: nbody,
                    span: arm.span,
                });
            }
            Some(Expr {
                kind: ExprKind::Match {
                    scrutinee: scrutinee.clone(),
                    arms: narms,
                },
                span: expr.span,
                id: expr.id,
            })
        }
        _ => None,
    }
}

fn norm_slice_with_cont(
    stmts: &[Stmt],
    tail: Option<&Expr>,
    cont: Option<&Block>,
    span: Span,
    budget: &mut usize,
) -> Option<Block> {
    let mut prefix: Vec<Stmt> = Vec::new();
    for (idx, st) in stmts.iter().enumerate() {
        match st {
            Stmt::Ghost { .. } | Stmt::Assert { .. } => {}
            Stmt::Let {
                is_mut: false,
                value,
                ..
            }
            | Stmt::LetRecord {
                is_mut: false,
                value,
                ..
            } => {
                // Fail closed if splicing an outer continuation into a block that
                // introduces local `let` bindings, preventing variable capture.
                if cont.is_some() || expr_has_return_stmt(value) {
                    return None;
                }
                prefix.push(st.clone());
            }
            Stmt::Return {
                value: Some(v), ..
            } => {
                if expr_has_return_stmt(v) {
                    return None;
                }
                return Some(Block {
                    stmts: prefix,
                    tail: Some(Box::new(v.clone())),
                    span,
                });
            }
            Stmt::Expr { expr, .. } => match &expr.kind {
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    if expr_has_return_stmt(cond) {
                        return None;
                    }
                    let rest = &stmts[idx + 1..];
                    let then_rets = block_always_returns_pure(then_block);
                    match else_branch.as_deref() {
                        None => {
                            let nrest = norm_slice_with_cont(rest, tail, cont, span, budget)?;
                            let then_cont = if then_rets {
                                None
                            } else {
                                if *budget == 0 {
                                    return None;
                                }
                                *budget -= 1;
                                Some(&nrest)
                            };
                            let nthen = norm_slice_with_cont(
                                &then_block.stmts,
                                then_block.tail.as_deref(),
                                then_cont,
                                then_block.span,
                                budget,
                            )?;
                            let if_expr = Expr {
                                kind: ExprKind::If {
                                    cond: cond.clone(),
                                    then_block: nthen,
                                    else_branch: Some(Box::new(Expr::new(
                                        ExprKind::Block(nrest),
                                        expr.span,
                                    ))),
                                },
                                span: expr.span,
                                id: expr.id,
                            };
                            return Some(Block {
                                stmts: prefix,
                                tail: Some(Box::new(if_expr)),
                                span,
                            });
                        }
                        Some(eb) => {
                            let else_rets = expr_always_returns_pure(eb);
                            if then_rets && else_rets {
                                let nthen = norm_slice_with_cont(
                                    &then_block.stmts,
                                    then_block.tail.as_deref(),
                                    None,
                                    then_block.span,
                                    budget,
                                )?;
                                let nelse = norm_expr_with_cont(eb, None, budget)?;
                                let if_expr = Expr {
                                    kind: ExprKind::If {
                                        cond: cond.clone(),
                                        then_block: nthen,
                                        else_branch: Some(Box::new(nelse)),
                                    },
                                    span: expr.span,
                                    id: expr.id,
                                };
                                return Some(Block {
                                    stmts: prefix,
                                    tail: Some(Box::new(if_expr)),
                                    span,
                                });
                            }
                            if *budget == 0 {
                                return None;
                            }
                            *budget -= 1;
                            let nrest = norm_slice_with_cont(rest, tail, cont, span, budget)?;
                            let nthen = norm_slice_with_cont(
                                &then_block.stmts,
                                then_block.tail.as_deref(),
                                if then_rets { None } else { Some(&nrest) },
                                then_block.span,
                                budget,
                            )?;
                            let nelse = norm_expr_with_cont(
                                eb,
                                if else_rets { None } else { Some(&nrest) },
                                budget,
                            )?;
                            let if_expr = Expr {
                                kind: ExprKind::If {
                                    cond: cond.clone(),
                                    then_block: nthen,
                                    else_branch: Some(Box::new(nelse)),
                                },
                                span: expr.span,
                                id: expr.id,
                            };
                            return Some(Block {
                                stmts: prefix,
                                tail: Some(Box::new(if_expr)),
                                span,
                            });
                        }
                    }
                }
                ExprKind::Match { .. } if expr_always_returns_pure(expr) => {
                    let nm = norm_expr_with_cont(expr, None, budget)?;
                    return Some(Block {
                        stmts: prefix,
                        tail: Some(Box::new(nm)),
                        span,
                    });
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    if let Some(t) = tail {
        if cont.is_some()
            && !matches!(
                t.kind,
                ExprKind::Block(_) | ExprKind::If { .. } | ExprKind::Match { .. }
            )
        {
            return None;
        }
        let nt = norm_expr_with_cont(t, cont, budget)?;
        return Some(Block {
            stmts: prefix,
            tail: Some(Box::new(nt)),
            span,
        });
    }
    if let Some(c) = cont {
        let mut combined = prefix;
        combined.extend(c.stmts.iter().cloned());
        return Some(Block {
            stmts: combined,
            tail: c.tail.clone(),
            span,
        });
    }
    None
}

/// Normalizes a pure function body containing early `return` guards (`if c { return v }; rest`)
/// into an equivalent structured value-returning `Block` with zero `Stmt::Return`.
/// Returns `None` when the block has no `return` or contains imperative/unsupported statements.
pub(super) fn normalize_pure_early_returns(blk: &Block) -> Option<Block> {
    if !block_has_return_stmt(blk) {
        return None;
    }
    let mut budget = 16usize;
    norm_slice_with_cont(&blk.stmts, blk.tail.as_deref(), None, blk.span, &mut budget)
}

// =========================================================================
// 3. Higher-Order Callback Contract Hypotheses & Proof Synthesis (`57_callback`)
// =========================================================================

pub(super) struct ResolvedFnCallback<'a> {
    pub(super) param_name: &'a str,
    pub(super) arg_types: Vec<TypeExpr>,
    pub(super) ret_ty: Option<TypeExpr>,
    pub(super) contract: FnTypeContract,
}

/// Resolves a function parameter whose type (directly or through aliases) is a contract-bearing
/// pure function type (`pure fn(...) ... requires ... ensures ...`) with non-empty `ensures`.
pub(super) fn resolve_param_fn_callback<'a>(
    p: &'a ParamDecl,
    domain_resolver: &TypeDomainResolver,
) -> Option<ResolvedFnCallback<'a>> {
    let dom = domain_resolver.resolve(&p.ty);
    let TypeExpr::Fn {
        params,
        ret,
        contract: Some(fc),
        ..
    } = dom.base_ty
    else {
        return None;
    };
    if fc.ensures.is_empty() || fc.param_inout.iter().any(|&io| io) {
        return None;
    }
    Some(ResolvedFnCallback {
        param_name: p.name.as_str(),
        arg_types: params,
        ret_ty: ret.map(|b| *b),
        contract: *fc,
    })
}

/// Renders the Lean 4 proposition expressing a callback parameter's `requires`/`ensures` contract:
/// `∀ (n : Int), Pre(n) → (let result := (f n); Post(n, result))`.
pub(super) fn render_param_callback_contract_prop(
    cb: &ResolvedFnCallback<'_>,
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
    render_ctx: &LeanRenderCtx<'_>,
) -> Option<String> {
    let pname_lean = sanitize_lean_ident(cb.param_name);
    let mut cb_locals = render_ctx.local_types.clone();
    let mut binders: Vec<String> = Vec::with_capacity(cb.arg_types.len());
    let mut arg_leans: Vec<String> = Vec::with_capacity(cb.arg_types.len());
    let mut arg_names: Vec<String> = Vec::with_capacity(cb.arg_types.len());

    for (j, aty) in cb.arg_types.iter().enumerate() {
        let aname = cb
            .contract
            .param_names
            .get(j)
            .and_then(|o| o.clone())
            .unwrap_or_else(|| format!("_cb_arg_{}", j));
        let alean = sanitize_lean_ident(&aname);
        let aty_lean = render_lean_type_erased(aty, refined_aliases);
        binders.push(format!("({} : {})", alean, aty_lean));
        if let Some(short) = short_named_type(aty) {
            cb_locals.insert(aname.clone(), short);
        }
        arg_names.push(aname);
        arg_leans.push(alean);
    }
    let cb_ctx = LeanRenderCtx {
        local_types: &cb_locals,
        ..*render_ctx
    };

    let mut pre_parts: Vec<String> = Vec::new();
    for (j, aty) in cb.arg_types.iter().enumerate() {
        let adom = domain_resolver.resolve(aty);
        if let Some(aprop) =
            render_domain_alias_prop(&adom, &arg_names[j], &arg_leans[j], &cb_ctx)
        {
            pre_parts.push(aprop);
        }
    }
    for req in &cb.contract.requires {
        pre_parts.push(render_lean_expr_with_ctx(req, true, &cb_ctx));
    }

    let mut cb_post_locals = cb_locals.clone();
    if let Some(rt) = &cb.ret_ty
        && let Some(short) = short_named_type(rt)
    {
        cb_post_locals.insert("result".to_string(), short);
    }
    let cb_post_ctx = LeanRenderCtx {
        local_types: &cb_post_locals,
        ..*render_ctx
    };
    let post_parts: Vec<String> = cb
        .contract
        .ensures
        .iter()
        .map(|e| render_lean_expr_with_ctx(e, true, &cb_post_ctx))
        .collect();
    let post_conj = conjoin_lean_props(&post_parts)?;
    let cb_call = if arg_leans.is_empty() {
        pname_lean
    } else {
        format!("({} {})", pname_lean, arg_leans.join(" "))
    };
    let post_body = format!("(let result := {}; {})", cb_call, post_conj);
    let impl_body = match conjoin_lean_props(&pre_parts) {
        Some(pre) => format!("({} → {})", pre, post_body),
        None => post_body,
    };
    if binders.is_empty() {
        Some(impl_body)
    } else {
        Some(format!("∀ {}, {}", binders.join(" "), impl_body))
    }
}

struct CallbackCallCollector<'a> {
    cb_params: &'a BTreeMap<String, (usize, bool)>,
    let_env: BTreeMap<String, Expr>,
    has_if: bool,
    calls: Vec<(String, Vec<Expr>, bool)>,
}

impl<'ast> AstVisitor<'ast> for CallbackCallCollector<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        let saved_let_env = self.let_env.clone();
        walk_block(self, blk);
        self.let_env = saved_let_env;
    }

    fn visit_stmt(&mut self, st: &'ast Stmt) {
        if let Stmt::Let {
            is_mut: false,
            name,
            value,
            ..
        } = st
        {
            self.visit_expr(value);
            let sub = subst_expr_map(value, &self.let_env);
            self.let_env.insert(name.clone(), sub);
            return;
        }
        walk_stmt(self, st);
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::MatchPred { .. } => {
                self.has_if = true;
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(cname) = &callee.kind
                    && let Some(&(arity, has_pre)) = self.cb_params.get(cname)
                    && args.len() == arity
                {
                    let sub_args: Vec<Expr> = args
                        .iter()
                        .map(|a| subst_expr_map(&a.value, &self.let_env))
                        .collect();
                    self.calls.push((cname.clone(), sub_args, has_pre));
                }
            }
            ExprKind::Lambda { .. } => return,
            _ => {}
        }
        walk_expr(self, expr);
    }
}

/// Synthesizes a 0-`sorry` Lean 4 proof for a pure function invoking one or more
/// contract-bearing callback parameters (instantiating each `h_cb_<param>` at the exact
/// call-site arguments and discharging the goal via Lean's `omega`/`decide`/`split`).
#[allow(clippy::too_many_arguments)]
pub(super) fn try_synth_callback_proof(
    f: &FnDecl,
    ens: &Expr,
    fname: &str,
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
    consts: &BTreeMap<String, i64>,
    const_deps: &BTreeMap<String, BTreeSet<String>>,
    render_ctx: &LeanRenderCtx<'_>,
) -> Option<String> {
    let mut cb_params: BTreeMap<String, (usize, bool)> = BTreeMap::new();
    for p in &f.params {
        if let Some(cb) = resolve_param_fn_callback(p, domain_resolver) {
            let has_pre = !cb.contract.requires.is_empty()
                || cb
                    .arg_types
                    .iter()
                    .any(|aty| !domain_resolver.resolve(aty).refinements.is_empty());
            cb_params.insert(p.name.clone(), (cb.arg_types.len(), has_pre));
        } else if !is_int_or_bool_ty(&p.ty, refined_aliases) {
            return None;
        }
    }
    if cb_params.is_empty() {
        return None;
    }
    if !f
        .ret_ty
        .as_ref()
        .is_some_and(|rt| is_int_or_bool_ty(rt, refined_aliases))
    {
        return None;
    }

    let mut collector = CallbackCallCollector {
        cb_params: &cb_params,
        let_env: BTreeMap::new(),
        has_if: false,
        calls: Vec::new(),
    };
    collector.visit_block(&f.body);
    if collector.calls.is_empty() {
        return None;
    }

    let used_consts = collect_used_const_lean_names(f, Some(ens), domain_resolver, consts, const_deps);
    let const_unfold_step = if used_consts.is_empty() {
        String::new()
    } else {
        format!(" | dsimp only [{}] at *", used_consts.join(", "))
    };
    let pre_proof = if used_consts.is_empty() {
        format!(
            "(by repeat' (first | omega | decide | simp only [{}] at *))",
            LEAN_BOOL_PROP_SIMP
        )
    } else {
        format!(
            "(by repeat' (first | omega | decide | simp only [{}] at * | dsimp only [{}] at *))",
            LEAN_BOOL_PROP_SIMP,
            used_consts.join(", ")
        )
    };

    let mut seen_apps: BTreeSet<String> = BTreeSet::new();
    let mut cb_haves: Vec<(String, String)> = Vec::new();
    for (cb_name, arg_exprs, has_pre) in &collector.calls {
        let cb_hyp = format!("h_cb_{}", sanitize_lean_ident_raw(cb_name));
        let rendered_args: Vec<String> = arg_exprs
            .iter()
            .map(|a| format!("({})", render_lean_expr_with_ctx(a, false, render_ctx)))
            .collect();
        let app = match (rendered_args.is_empty(), *has_pre) {
            (true, true) => format!("{} {}", cb_hyp, pre_proof),
            (true, false) => cb_hyp,
            (false, true) => format!("{} {} {}", cb_hyp, rendered_args.join(" "), pre_proof),
            (false, false) => format!("{} {}", cb_hyp, rendered_args.join(" ")),
        };
        if seen_apps.insert(app.clone()) {
            let hname = format!("_h_cb_{}", cb_haves.len());
            cb_haves.push((hname, app));
        }
    }

    if !collector.has_if {
        let mut lines = vec![format!("  dsimp only [{}] at *", fname)];
        if !used_consts.is_empty() {
            lines.push(format!(
                "  try simp only [{}] at *",
                LEAN_BOOL_PROP_SIMP
            ));
            lines.push(format!("  try dsimp only [{}] at *", used_consts.join(", ")));
        }
        for (hname, app) in &cb_haves {
            lines.push(format!("  have {} := {}", hname, app));
            lines.push(format!("  try dsimp only at {}", hname));
        }
        lines.push(format!(
            "  repeat' (first | omega | decide | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [{s}]) | simp only [{s}] at *{cu} | intro _h | trivial)",
            s = LEAN_BOOL_PROP_SIMP,
            cu = const_unfold_step,
        ));
        Some(format!("by\n{}", lines.join("\n")))
    } else {
        let mut try_haves = Vec::new();
        for (hname, app) in &cb_haves {
            try_haves.push(format!(
                "  all_goals try (have {} := {}; try dsimp only at {})",
                hname, app, hname
            ));
        }
        Some(format!(
            "by\n  dsimp only [{fname}] at *\n  repeat' (first | omega | decide | split | apply And.intro | apply Iff.intro | simp only [{s}] at *{cu} | intro _h | trivial)\n{haves}\n  all_goals repeat' (first | omega | decide | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [{s}]) | simp only [{s}] at *{cu} | intro _h | trivial)",
            fname = fname,
            s = LEAN_BOOL_PROP_SIMP,
            cu = const_unfold_step,
            haves = try_haves.join("\n"),
        ))
    }
}

// =========================================================================
// 4. Unit-Enum `match` / `.match(...)` / `if` Proof Synthesis (`50_enum_match`)
// =========================================================================

fn is_unit_enum_match_pattern(pat: &Pattern) -> bool {
    match pat {
        Pattern::Wildcard(_) | Pattern::Ident(_, _) => true,
        Pattern::Variant { binding: None, .. } => true,
        Pattern::VariantMulti { patterns, .. } => patterns.is_empty(),
        _ => false,
    }
}

fn expr_is_pure_enum_decidable(expr: &Expr) -> bool {
    match &strip_casts(expr).kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::Field { target, .. } => matches!(target.kind, ExprKind::Ident(_)),
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Neg | UnOp::Not) && expr_is_pure_enum_decidable(inner)
        }
        ExprKind::Binary { op, left, right } => {
            let op_ok = match op {
                BinOp::Add
                | BinOp::Sub
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => true,
                BinOp::Mul => {
                    matches!(strip_casts(left).kind, ExprKind::Int(_))
                        || matches!(strip_casts(right).kind, ExprKind::Int(_))
                }
                BinOp::Div | BinOp::Mod => {
                    matches!(strip_casts(right).kind, ExprKind::Int(d) if d > 0)
                }
                _ => false,
            };
            op_ok && expr_is_pure_enum_decidable(left) && expr_is_pure_enum_decidable(right)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_is_pure_enum_decidable(cond)
                && block_is_pure_enum_decidable(then_block)
                && else_branch
                    .as_deref()
                    .is_some_and(expr_is_pure_enum_decidable)
        }
        ExprKind::Block(b) | ExprKind::Comptime(b) => block_is_pure_enum_decidable(b),
        ExprKind::MatchPred {
            scrutinee,
            patterns,
        } => {
            !patterns.is_empty()
                && expr_is_pure_enum_decidable(scrutinee)
                && patterns
                    .iter()
                    .all(|p| is_unit_enum_match_pattern(p) || pattern_is_decidable_scalar(p))
        }
        ExprKind::Match { scrutinee, arms } => {
            !arms.is_empty()
                && expr_is_pure_enum_decidable(scrutinee)
                && arms.iter().all(|a| {
                    !a.patterns.is_empty()
                        && a.patterns
                            .iter()
                            .all(|p| is_unit_enum_match_pattern(p) || pattern_is_decidable_scalar(p))
                        && a.guard.as_ref().is_none_or(expr_is_pure_enum_decidable)
                        && expr_is_pure_enum_decidable(&a.body)
                })
        }
        _ => expr_is_pure_decidable_arith(expr, false),
    }
}

fn block_is_pure_enum_decidable(b: &Block) -> bool {
    b.stmts.iter().all(|st| match st {
        Stmt::Let {
            is_mut: false,
            value,
            ..
        } => expr_is_pure_enum_decidable(value),
        _ => false,
    }) && b.tail.as_deref().is_some_and(expr_is_pure_enum_decidable)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_synth_enum_match_proof(
    f: &FnDecl,
    ens: &Expr,
    fname: &str,
    extra_callees: &[String],
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
    consts: &BTreeMap<String, i64>,
    const_deps: &BTreeMap<String, BTreeSet<String>>,
    render_ctx: &LeanRenderCtx<'_>,
) -> Option<String> {
    if !f
        .ret_ty
        .as_ref()
        .is_some_and(|rt| is_int_or_bool_ty(rt, refined_aliases))
    {
        return None;
    }
    let mut enum_params: Vec<String> = Vec::new();
    for p in &f.params {
        if is_int_or_bool_ty(&p.ty, refined_aliases) {
            continue;
        }
        let is_unit_enum = short_named_type(&p.ty)
            .map(|s| sanitize_lean_ident(&s))
            .is_some_and(|san| render_ctx.enum_variant_sets.contains_key(&san));
        if is_unit_enum {
            enum_params.push(sanitize_lean_ident(&p.name));
        } else {
            return None;
        }
    }
    if enum_params.is_empty() || enum_params.len() > 2 {
        return None;
    }
    if !block_is_pure_enum_decidable(&f.body)
        || !f.requires.iter().all(expr_is_pure_enum_decidable)
        || !expr_is_pure_enum_decidable(ens)
    {
        return None;
    }

    let used_consts =
        collect_used_const_lean_names(f, Some(ens), domain_resolver, consts, const_deps);
    let cases_prefix = enum_params
        .iter()
        .map(|ep| format!("cases {}", ep))
        .collect::<Vec<_>>()
        .join(" <;> ");
    let callee_step = if extra_callees.is_empty() {
        String::new()
    } else {
        format!(" | dsimp only [{}] at *", extra_callees.join(", "))
    };
    let const_step = if used_consts.is_empty() {
        String::new()
    } else {
        format!(" | dsimp only [{}] at *", used_consts.join(", "))
    };
    let s = LEAN_BOOL_PROP_SIMP;
    Some(format!(
        "by\n  {cases_prefix} <;> dsimp only [{fname}] at * <;> repeat' (first | rfl | decide | omega | split | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [{s}]) | simp only [{s}] at *{callee_step}{const_step} | intro _h | trivial)"
    ))
}
