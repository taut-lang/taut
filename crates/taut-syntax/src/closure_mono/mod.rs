//! Non-escaping higher-order closure monomorphization (`Wave L-2b`).
//!
//! Specializes call sites of higher-order functions taking non-escaping `fn(...)` parameters
//! (such as `apply(x, |v| v + 1)`, `with_tx(|inout tx| ...)`, `Option.map`, `Result.map`,
//! `List.filter`) into direct static `Item::Fn` calls with explicit capture parameters.
//!
//! Shared identically by `taut-lower` (LLVM AOT, Kova AOT, Cranelift JIT, Wasm Direct) and
//! direct `taut-mir` lowering (MIR Eval & M5 MIR verification) while preserving zero extra
//! crate dependencies in `taut-syntax`.

mod rewrite;

use crate::ast::*;
pub(super) use crate::ast_helpers::pattern_binds_name;
pub(super) use crate::ast_visit::{
    AstVisitor, collect_free_idents_block, collect_free_idents_expr, collect_free_idents_stmt,
    collect_pattern_bound_vars, walk_block, walk_expr, walk_stmt,
};
use crate::span::Span;
use rewrite::ClosureMonoCtx;
use std::collections::{BTreeMap, BTreeSet};

/// Returns `true` if `ty` (after unwrapping transparent non-distinct aliases) is a `TypeExpr::Fn`.
pub(super) fn resolve_fn_type(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<(Vec<TypeExpr>, Option<TypeExpr>, Option<FnTypeContract>)> {
    let mut cur = ty.clone();
    for _ in 0..16 {
        match cur {
            TypeExpr::Fn {
                params,
                ret,
                contract,
                ..
            } => {
                return Some((params, ret.map(|r| *r), contract.map(|c| *c)));
            }
            TypeExpr::Named { name, args, .. } => {
                if let Some(ta) = aliases.get(&name)
                    && !ta.is_distinct
                {
                    cur = instantiate_alias_base(ta, &args);
                    continue;
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

/// Returns `true` iff `program` contains any non-generic function with a `TypeExpr::Fn` param.
pub fn program_has_fn_params(program: &Program) -> bool {
    let aliases: BTreeMap<String, TypeAliasDecl> = program
        .items
        .iter()
        .filter_map(|it| match it {
            Item::TypeAlias(ta) => Some((ta.name.clone(), ta.clone())),
            _ => None,
        })
        .collect();
    program.items.iter().any(|it| match it {
        Item::Fn(f) if f.type_params.is_empty() && !f.is_async && !f.is_ghost => f
            .params
            .iter()
            .any(|p| resolve_fn_type(&p.ty, &aliases).is_some()),
        _ => false,
    })
}

/// Conservative static check: returns `true` iff `param_name` is invoked **at most once**
/// and **at least once** (exactly once along every execution path — normal fallthrough,
/// early `return`, `?` propagation, `&&`/`||` short-circuit, `if`/`match`, loops, and
/// recursion) inside `f.body` and never escapes. Used by `taut-verify` linear-resource
/// analysis for single-shot callbacks (`with_tx`, `apply_once`, etc.).
pub fn is_fn_param_single_shot(f: &FnDecl, param_name: &str) -> bool {
    let Some(param_idx) = f.params.iter().position(|p| p.name == param_name) else {
        return false;
    };
    let empty_hofs = BTreeMap::new();
    // Never allow recursive self-forwarding for single-shot linear callbacks: recursion can
    // execute `param_name` an unbounded number of times across frames.
    if !is_param_non_escaping_block(
        &f.body,
        param_name,
        param_idx,
        &f.name,
        &empty_hofs,
        false,
    ) {
        return false;
    }
    let Some(flow) = count_param_calls_block(&f.body, param_name, &f.name, 0) else {
        return false;
    };
    let fallthrough_ok = flow.fallthrough.is_none_or(|n| n == 1);
    let early_ok = match flow.early_exit {
        None => true,
        Some(Some(1)) => true,
        Some(_) => false,
    };
    let has_exit = flow.fallthrough.is_some() || flow.early_exit.is_some();
    has_exit && fallthrough_ok && early_ok
}

/// Exact call-count flow summary for a single callback parameter across control-flow exits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CallFlow {
    /// Exact invocation count along the normal fall-through path, or `None` if all paths diverge.
    fallthrough: Option<usize>,
    /// Exact invocation count along EVERY early-exit path (`return` or `?`) taken inside this node:
    /// - `None`: no early exit can occur here.
    /// - `Some(Some(k))`: every early exit from this node executed `param_name` exactly `k` times.
    /// - `Some(None)`: conflicting/uncertain early-exit counts (fail closed).
    early_exit: Option<Option<usize>>,
}

impl CallFlow {
    const ZERO: Self = Self {
        fallthrough: Some(0),
        early_exit: None,
    };

    fn merge_early(a: Option<Option<usize>>, b: Option<Option<usize>>) -> Option<Option<usize>> {
        match (a, b) {
            (None, x) | (x, None) => x,
            (Some(Some(x)), Some(Some(y))) if x == y => Some(Some(x)),
            _ => Some(None),
        }
    }

    fn shift_early(e: Option<Option<usize>>, delta: usize) -> Option<Option<usize>> {
        e.map(|opt| opt.map(|k| k + delta))
    }

    /// Sequential composition `self ; next`.
    fn seq(self, next: impl FnOnce() -> Option<Self>) -> Option<Self> {
        let Some(n_a) = self.fallthrough else {
            return Some(self);
        };
        let fb = next()?;
        let merged_early = Self::merge_early(self.early_exit, Self::shift_early(fb.early_exit, n_a));
        if matches!(merged_early, Some(None)) {
            return None;
        }
        Some(Self {
            fallthrough: fb.fallthrough.map(|n_b| n_a + n_b),
            early_exit: merged_early,
        })
    }

    /// Branch join `a | b` (e.g. `if`/`else`, `match` arms, short-circuit `&&`/`||`).
    fn join(a: Self, b: Self) -> Option<Self> {
        let fallthrough = match (a.fallthrough, b.fallthrough) {
            (Some(x), Some(y)) if x == y => Some(x),
            (Some(_), Some(_)) => return None,
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        };
        let early_exit = Self::merge_early(a.early_exit, b.early_exit);
        if matches!(early_exit, Some(None)) {
            return None;
        }
        Some(Self {
            fallthrough,
            early_exit,
        })
    }

    fn with_try_early_exit(self) -> Option<Self> {
        let Some(n) = self.fallthrough else {
            return Some(self);
        };
        let early_exit = Self::merge_early(self.early_exit, Some(Some(n)));
        if matches!(early_exit, Some(None)) {
            return None;
        }
        Some(Self {
            fallthrough: Some(n),
            early_exit,
        })
    }

    fn into_return(self) -> Option<Self> {
        let early_exit = match self.fallthrough {
            Some(n) => Self::merge_early(self.early_exit, Some(Some(n))),
            None => self.early_exit,
        };
        if matches!(early_exit, Some(None)) {
            return None;
        }
        Some(Self {
            fallthrough: None,
            early_exit,
        })
    }
}

fn count_param_calls_block(
    blk: &Block,
    param_name: &str,
    cur_fn_name: &str,
    loop_depth: usize,
) -> Option<CallFlow> {
    let mut flow = CallFlow::ZERO;
    let mut shadowed = false;
    for stmt in &blk.stmts {
        if shadowed || flow.fallthrough.is_none() {
            break;
        }
        match stmt {
            Stmt::Let { name, value, .. } => {
                flow = flow.seq(|| count_param_calls_expr(value, param_name, cur_fn_name, loop_depth))?;
                if name == param_name {
                    shadowed = true;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                flow = flow.seq(|| count_param_calls_expr(value, param_name, cur_fn_name, loop_depth))?;
                if names.iter().any(|n| n == param_name) {
                    shadowed = true;
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                flow = flow.seq(|| count_param_calls_expr(value, param_name, cur_fn_name, loop_depth))?;
                if fields.iter().any(|(_, b, _)| b == param_name) {
                    shadowed = true;
                }
            }
            Stmt::Assign { target, value, .. } => {
                flow = flow.seq(|| count_param_calls_expr(target, param_name, cur_fn_name, loop_depth))?;
                flow = flow.seq(|| count_param_calls_expr(value, param_name, cur_fn_name, loop_depth))?;
            }
            Stmt::Expr { expr, .. } => {
                flow = flow.seq(|| count_param_calls_expr(expr, param_name, cur_fn_name, loop_depth))?;
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    flow = flow.seq(|| count_param_calls_expr(v, param_name, cur_fn_name, loop_depth))?;
                }
                flow = flow.into_return()?;
                break;
            }
            Stmt::Break { value, .. } => {
                if loop_depth == 0 {
                    return None;
                }
                if let Some(v) = value {
                    flow = flow.seq(|| count_param_calls_expr(v, param_name, cur_fn_name, loop_depth))?;
                }
                // Inside a loop (already verified 0 calls to `param_name`), break exits the loop.
                flow.fallthrough = None;
                break;
            }
            Stmt::Continue { .. } => {
                if loop_depth == 0 {
                    return None;
                }
                flow.fallthrough = None;
                break;
            }
            Stmt::While { cond, body, .. } => {
                // Loop condition & body run 0..N times: ANY call to `param_name` fails closed,
                // and any early-exit (`return`/`?`) inside the loop exits with pre-loop count.
                let cf = count_param_calls_expr(cond, param_name, cur_fn_name, loop_depth + 1)?;
                let bf = count_param_calls_block(body, param_name, cur_fn_name, loop_depth + 1)?;
                if cf.fallthrough.unwrap_or(0) > 0 || bf.fallthrough.unwrap_or(0) > 0 {
                    return None;
                }
                let pre_n = flow.fallthrough.unwrap_or(0);
                let loop_early = CallFlow::merge_early(cf.early_exit, bf.early_exit);
                let merged_early =
                    CallFlow::merge_early(flow.early_exit, CallFlow::shift_early(loop_early, pre_n));
                if matches!(merged_early, Some(None)) {
                    return None;
                }
                flow.early_exit = merged_early;
            }
            Stmt::For {
                binding,
                iter,
                step,
                body,
                ..
            } => {
                flow = flow.seq(|| count_param_calls_expr(iter, param_name, cur_fn_name, loop_depth))?;
                if let Some(s) = step {
                    flow = flow.seq(|| count_param_calls_expr(s, param_name, cur_fn_name, loop_depth))?;
                }
                let shadows = match binding {
                    ForBinding::Ident(n) => n == param_name,
                    ForBinding::Tuple(ns) => ns.iter().any(|n| n == param_name),
                };
                if !shadows {
                    let bf = count_param_calls_block(body, param_name, cur_fn_name, loop_depth + 1)?;
                    if bf.fallthrough.unwrap_or(0) > 0 {
                        return None;
                    }
                    let pre_n = flow.fallthrough.unwrap_or(0);
                    let merged_early = CallFlow::merge_early(
                        flow.early_exit,
                        CallFlow::shift_early(bf.early_exit, pre_n),
                    );
                    if matches!(merged_early, Some(None)) {
                        return None;
                    }
                    flow.early_exit = merged_early;
                }
            }
            Stmt::Defer { body, .. } => {
                // Fail closed if a `defer` block invokes `param_name` or can early-exit.
                let df = count_param_calls_block(body, param_name, cur_fn_name, loop_depth + 1)?;
                if df.fallthrough.unwrap_or(0) > 0 || df.early_exit.is_some() {
                    return None;
                }
            }
            Stmt::Phase { body, .. } => {
                flow = flow.seq(|| count_param_calls_block(body, param_name, cur_fn_name, loop_depth))?;
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } => {}
        }
    }
    if !shadowed
        && flow.fallthrough.is_some()
        && let Some(tail) = &blk.tail
    {
        flow = flow.seq(|| count_param_calls_expr(tail, param_name, cur_fn_name, loop_depth))?;
    }
    Some(flow)
}

fn count_param_calls_expr(
    expr: &Expr,
    param_name: &str,
    cur_fn_name: &str,
    loop_depth: usize,
) -> Option<CallFlow> {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            // Recursive self-call passing `param_name` is never single-shot.
            if matches!(&callee.kind, ExprKind::Ident(c) if c == cur_fn_name)
                && args.iter().any(|a| expr_mentions_free_ident(&a.value, param_name))
            {
                return None;
            }
            let mut flow = CallFlow::ZERO;
            let is_direct_param = matches!(&callee.kind, ExprKind::Ident(s) if s == param_name);
            if !is_direct_param {
                flow = flow.seq(|| count_param_calls_expr(callee, param_name, cur_fn_name, loop_depth))?;
            }
            for a in args {
                flow = flow.seq(|| count_param_calls_expr(&a.value, param_name, cur_fn_name, loop_depth))?;
            }
            if is_direct_param {
                if loop_depth > 0 {
                    return None;
                }
                flow = flow.seq(|| {
                    Some(CallFlow {
                        fallthrough: Some(1),
                        early_exit: None,
                    })
                })?;
            }
            Some(flow)
        }
        ExprKind::Binary { op, left, right } => {
            let fl = count_param_calls_expr(left, param_name, cur_fn_name, loop_depth)?;
            if matches!(op, BinOp::And | BinOp::Or) {
                // Short-circuit RHS executes conditionally (0 or 1 times): branch `(skip, eval_rhs)`.
                let Some(nl) = fl.fallthrough else {
                    return Some(fl);
                };
                let fr = count_param_calls_expr(right, param_name, cur_fn_name, loop_depth)?;
                let skip_branch = CallFlow {
                    fallthrough: Some(nl),
                    early_exit: fl.early_exit,
                };
                let eval_branch = fl.seq(|| Some(fr))?;
                CallFlow::join(skip_branch, eval_branch)
            } else {
                fl.seq(|| count_param_calls_expr(right, param_name, cur_fn_name, loop_depth))
            }
        }
        ExprKind::Try(e) => {
            let fe = count_param_calls_expr(e, param_name, cur_fn_name, loop_depth)?;
            fe.with_try_early_exit()
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            count_param_calls_expr(e, param_name, cur_fn_name, loop_depth)
        }
        ExprKind::Index { target, index } => {
            let ft = count_param_calls_expr(target, param_name, cur_fn_name, loop_depth)?;
            ft.seq(|| count_param_calls_expr(index, param_name, cur_fn_name, loop_depth))
        }
        ExprKind::Range { start, end } => {
            let fs = count_param_calls_expr(start, param_name, cur_fn_name, loop_depth)?;
            fs.seq(|| count_param_calls_expr(end, param_name, cur_fn_name, loop_depth))
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            let mut flow = CallFlow::ZERO;
            for e in es {
                flow = flow.seq(|| count_param_calls_expr(e, param_name, cur_fn_name, loop_depth))?;
            }
            Some(flow)
        }
        ExprKind::RecordLit { fields, .. } => {
            let mut flow = CallFlow::ZERO;
            for (_, v) in fields {
                flow = flow.seq(|| count_param_calls_expr(v, param_name, cur_fn_name, loop_depth))?;
            }
            Some(flow)
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            let mut flow = count_param_calls_expr(base, param_name, cur_fn_name, loop_depth)?;
            for (_, v) in fields {
                flow = flow.seq(|| count_param_calls_expr(v, param_name, cur_fn_name, loop_depth))?;
            }
            Some(flow)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let fc = count_param_calls_expr(cond, param_name, cur_fn_name, loop_depth)?;
            fc.seq(|| {
                let ft = count_param_calls_block(then_block, param_name, cur_fn_name, loop_depth)?;
                let fe = match else_branch {
                    Some(eb) => count_param_calls_expr(eb, param_name, cur_fn_name, loop_depth)?,
                    None => CallFlow::ZERO,
                };
                CallFlow::join(ft, fe)
            })
        }
        ExprKind::Match { scrutinee, arms } => {
            if arms.is_empty() {
                return None;
            }
            let fs = count_param_calls_expr(scrutinee, param_name, cur_fn_name, loop_depth)?;
            fs.seq(|| {
                let mut merged: Option<CallFlow> = None;
                for arm in arms {
                    if arm.patterns.iter().any(|p| pattern_binds_name(p, param_name)) {
                        return None;
                    }
                    if let Some(g) = &arm.guard {
                        let gf = count_param_calls_expr(g, param_name, cur_fn_name, loop_depth + 1)?;
                        if gf.fallthrough.unwrap_or(0) > 0 || gf.early_exit.is_some() {
                            return None;
                        }
                    }
                    let af = count_param_calls_expr(&arm.body, param_name, cur_fn_name, loop_depth)?;
                    merged = Some(match merged {
                        None => af,
                        Some(prev) => CallFlow::join(prev, af)?,
                    });
                }
                merged
            })
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            count_param_calls_block(b, param_name, cur_fn_name, loop_depth)
        }
        ExprKind::Lambda { params, body, .. } => {
            if params.iter().any(|p| p.name == param_name) {
                return Some(CallFlow::ZERO);
            }
            let bf = count_param_calls_expr(body, param_name, cur_fn_name, loop_depth + 1)?;
            if bf.fallthrough.unwrap_or(0) > 0 || bf.early_exit.is_some() {
                return None;
            }
            Some(CallFlow::ZERO)
        }
        _ => Some(CallFlow::ZERO),
    }
}

pub(super) fn collect_pattern_binds(pat: &Pattern, out: &mut BTreeSet<String>) {
    let mut vars = Vec::new();
    collect_pattern_bound_vars(pat, &mut vars);
    out.extend(vars);
}

struct NonEscapingVisitor<'a> {
    param_name: &'a str,
    param_idx: usize,
    cur_fn_name: &'a str,
    hof_non_escaping_slots: &'a BTreeMap<String, BTreeSet<usize>>,
    allow_self_recursion: bool,
    shadowed: bool,
    ok: bool,
}

impl<'ast> AstVisitor<'ast> for NonEscapingVisitor<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_block(&mut self, block: &'ast Block) {
        if !self.ok || self.shadowed {
            return;
        }
        let saved = self.shadowed;
        walk_block(self, block);
        self.shadowed = saved;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if !self.ok || self.shadowed {
            return;
        }
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                if name == self.param_name {
                    self.shadowed = true;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                if names.iter().any(|n| n == self.param_name) {
                    self.shadowed = true;
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                if fields.iter().any(|(_, b, _)| b == self.param_name) {
                    self.shadowed = true;
                }
            }
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                let shadows = match binding {
                    ForBinding::Ident(n) => n == self.param_name,
                    ForBinding::Tuple(ns) => ns.iter().any(|n| n == self.param_name),
                };
                if !shadows {
                    self.visit_block(body);
                }
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if !self.ok || self.shadowed {
            return;
        }
        match &expr.kind {
            ExprKind::Ident(s) => {
                if s == self.param_name {
                    self.ok = false;
                }
            }
            ExprKind::Call { callee, args } => {
                if matches!(&callee.kind, ExprKind::Ident(s) if s == self.param_name) {
                    for a in args {
                        self.visit_expr(&a.value);
                    }
                    return;
                }
                self.visit_expr(callee);
                if !self.ok {
                    return;
                }
                let is_self_rec =
                    matches!(&callee.kind, ExprKind::Ident(cname) if cname == self.cur_fn_name);
                if is_self_rec {
                    // Every recursive self-call MUST either pass `param_name` identically in its own
                    // positional slot `param_idx` (when `allow_self_recursion` is true) or fail closed.
                    if !self.allow_self_recursion {
                        if args.iter().any(|a| expr_mentions_free_ident(&a.value, self.param_name))
                        {
                            self.ok = false;
                            return;
                        }
                    } else {
                        let slot_matches = args.get(self.param_idx).is_some_and(|a| {
                            a.name.is_none()
                                && matches!(&a.value.kind, ExprKind::Ident(s) if s == self.param_name)
                        });
                        if !slot_matches {
                            self.ok = false;
                            return;
                        }
                    }
                }
                let callee_slots = match &callee.kind {
                    ExprKind::Ident(cname) if !is_self_rec => {
                        self.hof_non_escaping_slots.get(cname)
                    }
                    _ => None,
                };
                for (idx, a) in args.iter().enumerate() {
                    if matches!(&a.value.kind, ExprKind::Ident(s) if s == self.param_name) {
                        let allowed_forward = (is_self_rec
                            && self.allow_self_recursion
                            && idx == self.param_idx
                            && a.name.is_none())
                            || callee_slots.is_some_and(|s| s.contains(&idx) && a.name.is_none());
                        if !allowed_forward {
                            self.ok = false;
                            return;
                        }
                    } else {
                        self.visit_expr(&a.value);
                        if !self.ok {
                            return;
                        }
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    if !self.ok {
                        return;
                    }
                    if !arm.patterns.iter().any(|p| pattern_binds_name(p, self.param_name)) {
                        if let Some(g) = &arm.guard {
                            self.visit_expr(g);
                        }
                        self.visit_expr(&arm.body);
                    }
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                if !params.iter().any(|p| p.name == self.param_name)
                    && expr_mentions_free_ident(body, self.param_name)
                {
                    self.ok = false;
                }
            }
            ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::MatchPred { .. } => {}
            _ => walk_expr(self, expr),
        }
    }
}

fn is_param_non_escaping_block(
    blk: &Block,
    param_name: &str,
    param_idx: usize,
    cur_fn_name: &str,
    hof_non_escaping_slots: &BTreeMap<String, BTreeSet<usize>>,
    allow_self_recursion: bool,
) -> bool {
    let mut v = NonEscapingVisitor {
        param_name,
        param_idx,
        cur_fn_name,
        hof_non_escaping_slots,
        allow_self_recursion,
        shadowed: false,
        ok: true,
    };
    v.visit_block(blk);
    v.ok
}

fn expr_mentions_free_ident(expr: &Expr, target: &str) -> bool {
    let mut free = BTreeSet::new();
    collect_free_idents_expr(expr, &BTreeSet::new(), &mut free);
    free.contains(target)
}

pub(super) fn root_ident_of_lvalue(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Index { target, .. } => root_ident_of_lvalue(target),
        _ => None,
    }
}

struct MutatedIdentsVisitor<'a> {
    bound: BTreeSet<String>,
    fn_inout_params: &'a BTreeMap<String, Vec<usize>>,
    out: &'a mut BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for MutatedIdentsVisitor<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_block(&mut self, block: &'ast Block) {
        let saved = self.bound.clone();
        walk_block(self, block);
        self.bound = saved;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                if name != "_" {
                    self.bound.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                for n in names {
                    if n != "_" {
                        self.bound.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    if b != "_" {
                        self.bound.insert(b.clone());
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                if let Some(root) = root_ident_of_lvalue(target)
                    && !self.bound.contains(root)
                {
                    self.out.insert(root.to_string());
                }
                self.visit_expr(target);
                self.visit_expr(value);
            }
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                let saved = self.bound.clone();
                match binding {
                    ForBinding::Ident(n) if n != "_" => {
                        self.bound.insert(n.clone());
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                self.bound.insert(n.clone());
                            }
                        }
                    }
                    _ => {}
                }
                self.visit_block(body);
                self.bound = saved;
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(cname) = &callee.kind
                    && let Some(io_idxs) = self.fn_inout_params.get(cname)
                {
                    for &idx in io_idxs {
                        if let Some(arg) = args.get(idx)
                            && let Some(root) = root_ident_of_lvalue(&arg.value)
                            && !self.bound.contains(root)
                        {
                            self.out.insert(root.to_string());
                        }
                    }
                }
                if let ExprKind::Field { target, field } = &callee.kind
                    && matches!(
                        field.as_str(),
                        "push" | "pop" | "clear" | "extend" | "set" | "swap" | "reverse"
                    )
                    && let Some(root) = root_ident_of_lvalue(target)
                    && !self.bound.contains(root)
                {
                    self.out.insert(root.to_string());
                }
                walk_expr(self, expr);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    let saved = self.bound.clone();
                    for p in &arm.patterns {
                        collect_pattern_binds(p, &mut self.bound);
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.bound = saved;
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                let saved = self.bound.clone();
                for p in params {
                    if p.name != "_" {
                        self.bound.insert(p.name.clone());
                    }
                }
                self.visit_expr(body);
                self.bound = saved;
            }
            ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::MatchPred { .. }
            | ExprKind::Old(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

pub(super) fn collect_mutated_idents_block(
    blk: &Block,
    bound: &BTreeSet<String>,
    fn_inout_params: &BTreeMap<String, Vec<usize>>,
    out: &mut BTreeSet<String>,
) {
    MutatedIdentsVisitor { bound: bound.clone(), fn_inout_params, out }.visit_block(blk);
}

pub(super) fn collect_mutated_idents_expr(
    expr: &Expr,
    bound: &BTreeSet<String>,
    fn_inout_params: &BTreeMap<String, Vec<usize>>,
    out: &mut BTreeSet<String>,
) {
    MutatedIdentsVisitor { bound: bound.clone(), fn_inout_params, out }.visit_expr(expr);
}

pub(super) fn named_ty(name: &str, span: Span) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span,
    }
}

/// Computes the fixed-point map of `fn_name -> non-escaping TypeExpr::Fn parameter indices`
/// across all non-async, non-ghost, uniquely-named functions in `program` (including generic
/// HOFs that monomorphize before `monomorphize_non_escaping_closures`).
///
/// Reuses the exact same `is_param_non_escaping_block` fixed-point analysis as
/// `monomorphize_non_escaping_closures` so `@mem.no_heap` verification in `taut-verify`
/// agrees 1:1 with zero-allocation closure specialization in `taut-lower`.
pub fn compute_non_escaping_hof_slots(program: &Program) -> BTreeMap<String, BTreeSet<usize>> {
    let mut aliases = BTreeMap::new();
    let mut name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.clone());
            }
            Item::Fn(f) => {
                *name_counts.entry(f.name.clone()).or_insert(0) += 1;
            }
            _ => {}
        }
    }
    let mut fn_decls: BTreeMap<String, &FnDecl> = BTreeMap::new();
    let mut hof_slots: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item
            && !f.is_async
            && !f.is_ghost
            && name_counts.get(&f.name).copied() == Some(1)
        {
            let fn_idxs: BTreeSet<usize> = f
                .params
                .iter()
                .enumerate()
                .filter(|(_, p)| resolve_fn_type(&p.ty, &aliases).is_some())
                .map(|(i, _)| i)
                .collect();
            if !fn_idxs.is_empty() {
                fn_decls.insert(f.name.clone(), f);
                hof_slots.insert(f.name.clone(), fn_idxs);
            }
        }
    }
    loop {
        let mut removed_any = false;
        let snapshot = hof_slots.clone();
        for (fname, slots) in hof_slots.iter_mut() {
            let f = fn_decls[fname];
            slots.retain(|&idx| {
                let keep = is_param_non_escaping_block(
                    &f.body,
                    &f.params[idx].name,
                    idx,
                    fname,
                    &snapshot,
                    true,
                );
                if !keep {
                    removed_any = true;
                }
                keep
            });
        }
        hof_slots.retain(|_, s| !s.is_empty());
        if !removed_any {
            break;
        }
    }
    hof_slots
}

/// Monomorphizes all call sites of non-escaping higher-order functions in `program` into
/// direct static `Item::Fn` calls with explicit capture parameters.
pub fn monomorphize_non_escaping_closures(program: &mut Program) -> bool {
    if !program_has_fn_params(program) {
        return false;
    }
    let mut aliases = BTreeMap::new();
    let mut fn_decls = BTreeMap::new();
    let mut fn_ret_tys = BTreeMap::new();
    let mut impl_method_ret_tys = BTreeMap::new();
    let mut fn_inout_params = BTreeMap::new();
    let mut record_fields = BTreeMap::new();
    let mut const_tys = BTreeMap::new();
    let mut name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            *name_counts.entry(f.name.clone()).or_insert(0) += 1;
        }
    }
    for item in &program.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.clone());
            }
            Item::Record(r) => {
                let mut fs = BTreeMap::new();
                for f in &r.fields {
                    fs.insert(f.name.clone(), f.ty.clone());
                }
                record_fields.insert(r.name.clone(), fs);
            }
            Item::Const(c) => {
                const_tys.insert(c.name.clone(), c.ty.clone());
            }
            Item::Impl(imp) if imp.type_params.is_empty() => {
                let tname = imp.target_ty.display_name();
                for m in &imp.methods {
                    if let Some(rt) = &m.ret_ty {
                        let eff = if rt.display_name() == "Self" {
                            imp.target_ty.clone()
                        } else {
                            rt.clone()
                        };
                        impl_method_ret_tys.insert((tname.clone(), m.name.clone()), eff);
                    }
                }
            }
            Item::Fn(f)
                if f.type_params.is_empty() && name_counts.get(&f.name).copied() == Some(1) =>
            {
                if let Some(rt) = &f.ret_ty {
                    fn_ret_tys.insert(f.name.clone(), rt.clone());
                }
                let io: Vec<usize> = f
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| p.is_inout)
                    .map(|(i, _)| i)
                    .collect();
                if !io.is_empty() {
                    fn_inout_params.insert(f.name.clone(), io);
                }
                fn_decls.insert(f.name.clone(), f.clone());
            }
            _ => {}
        }
    }

    // Compute fixed-point non-escaping `TypeExpr::Fn` parameter slots for every candidate HOF.
    let mut hof_slots: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for (fname, f) in &fn_decls {
        if f.is_async || f.is_ghost {
            continue;
        }
        let fn_idxs: BTreeSet<usize> = f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| resolve_fn_type(&p.ty, &aliases).is_some())
            .map(|(i, _)| i)
            .collect();
        if !fn_idxs.is_empty() {
            hof_slots.insert(fname.clone(), fn_idxs);
        }
    }
    loop {
        let mut removed_any = false;
        let snapshot = hof_slots.clone();
        for (fname, slots) in hof_slots.iter_mut() {
            let f = &fn_decls[fname];
            slots.retain(|&idx| {
                let keep = is_param_non_escaping_block(
                    &f.body,
                    &f.params[idx].name,
                    idx,
                    fname,
                    &snapshot,
                    true,
                );
                if !keep {
                    removed_any = true;
                }
                keep
            });
        }
        hof_slots.retain(|_, s| !s.is_empty());
        if !removed_any {
            break;
        }
    }
    if hof_slots.is_empty() {
        return false;
    }

    let mut ctx = ClosureMonoCtx {
        aliases,
        fn_decls,
        fn_ret_tys,
        impl_method_ret_tys,
        fn_inout_params,
        record_fields,
        const_tys,
        hof_slots,
        generated_fns: Vec::new(),
        specialized_hofs: BTreeSet::new(),
        next_id: 0,
    };

    let mut any_changed = false;
    for _round in 0..16 {
        let mut round_changed = false;
        let mut cur_fns_start = 0usize;
        for item in &mut program.items {
            match item {
                Item::Fn(f) if f.type_params.is_empty() && !f.is_ghost => {
                    let mut locals = BTreeMap::new();
                    for p in &f.params {
                        locals.insert(p.name.clone(), p.ty.clone());
                    }
                    let mut lams = BTreeMap::new();
                    if ctx.rewrite_block(&mut f.body, &mut locals, &mut lams) {
                        round_changed = true;
                    }
                }
                Item::Impl(imp) if imp.type_params.is_empty() => {
                    for m in &mut imp.methods {
                        if !m.type_params.is_empty() || m.is_ghost {
                            continue;
                        }
                        let mut locals = BTreeMap::new();
                        for p in &m.params {
                            let pty = if p.name == "self" || p.ty.display_name() == "Self" {
                                imp.target_ty.clone()
                            } else {
                                p.ty.clone()
                            };
                            locals.insert(p.name.clone(), pty);
                        }
                        let mut lams = BTreeMap::new();
                        if ctx.rewrite_block(&mut m.body, &mut locals, &mut lams) {
                            round_changed = true;
                        }
                    }
                }
                _ => {}
            }
        }
        while cur_fns_start < ctx.generated_fns.len() {
            let mut f = ctx.generated_fns[cur_fns_start].clone();
            let mut locals = BTreeMap::new();
            for p in &f.params {
                locals.insert(p.name.clone(), p.ty.clone());
            }
            let mut lams = BTreeMap::new();
            if ctx.rewrite_block(&mut f.body, &mut locals, &mut lams) {
                round_changed = true;
            }
            ctx.generated_fns[cur_fns_start] = f;
            cur_fns_start += 1;
        }
        if !ctx.generated_fns.is_empty() {
            let new_items: Vec<Item> = ctx.generated_fns.drain(..).map(Item::Fn).collect();
            program.items.extend(new_items);
            round_changed = true;
        }
        if round_changed {
            any_changed = true;
        } else {
            break;
        }
    }

    if !any_changed {
        return false;
    }

    let mut still_referenced: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        match item {
            Item::Fn(f) if !ctx.specialized_hofs.contains(&f.name) => {
                collect_free_idents_block(&f.body, &BTreeSet::new(), &mut still_referenced);
            }
            Item::Const(c) => {
                collect_free_idents_expr(&c.value, &BTreeSet::new(), &mut still_referenced);
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    collect_free_idents_block(&m.body, &BTreeSet::new(), &mut still_referenced);
                }
            }
            _ => {}
        }
    }
    program.items.retain(|it| match it {
        Item::Fn(f) if ctx.specialized_hofs.contains(&f.name) => {
            let keep_exported = f.name == "main"
                || f.is_test
                || f.attrs
                    .iter()
                    .any(|a| a.name == "ffi.export" || a.name == "codegen.used" || a.name == "test");
            keep_exported || still_referenced.contains(&f.name)
        }
        _ => true,
    });

    true
}
