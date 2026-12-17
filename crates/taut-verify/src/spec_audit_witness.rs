//! Conservative termination & trap-freedom witness classifier for `--audit-specs`.
//!
//! Partial-correctness verification can prove `ensures false` with zero diagnostics when a
//! function body diverges (`while true {}`, unguarded recursion) or aborts (`panic`,
//! `unreachable`, `assert`, unproved runtime trap). This pass computes the closed set of
//! functions that MUST NOT be trusted as terminating realizability witnesses so Z3 verifies
//! `∀x. P(x) ⇒ ∃y. R(y) ∧ Q(x, y)` directly instead.

use crate::checker::{CheckReport, CheckerCtx, expr_simple_path, type_head_name};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::{
    AstVisitor, CastMode, Expr, ExprKind, FnDecl, Item, Program, Stmt, collect_pattern_bound_vars,
    walk_expr, walk_stmt,
};

fn is_aborting_or_trapping_name(name: &str) -> bool {
    matches!(
        name,
        "panic"
            | "unreachable"
            | "trap"
            | "abort"
            | "exit"
            | "todo"
            | "unimplemented"
            | "assert"
            | "debug_assert"
            | "expect"
            | "unwrap"
    ) || [
        "panic_", "assert_", "sys_", "raw_", "ptr_", "c_", "extern_", "thread_", "net_", "chan_",
        "mutex_", "reactor_", "tn_gpu_",
    ]
    .iter()
    .any(|p| name.starts_with(p))
}

struct WitnessVisitor<'a> {
    ctx: &'a CheckerCtx,
    f: &'a FnDecl,
    short_name: &'a str,
    rep: Option<&'a CheckReport>,
    locals: BTreeSet<String>,
    fn_callees: BTreeSet<String>,
    method_callees: BTreeSet<String>,
    bad: bool,
}

impl<'ast> AstVisitor<'ast> for WitnessVisitor<'_> {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.bad {
            return;
        }
        match stmt {
            Stmt::Assert { .. } => {
                self.bad = true;
            }
            Stmt::Ghost { .. } | Stmt::Continue { .. } => {}
            Stmt::While { cond, decreases, body, .. } => {
                if decreases.is_none() {
                    self.bad = true;
                    return;
                }
                self.visit_expr(cond);
                let saved = self.locals.clone();
                self.visit_block(body);
                self.locals = saved;
            }
            Stmt::For { binding, iter, body, .. } => {
                if !matches!(iter.kind, ExprKind::Range { .. }) {
                    self.bad = true;
                    return;
                }
                self.visit_expr(iter);
                let saved = self.locals.clone();
                match binding {
                    taut_syntax::ForBinding::Ident(n) if n != "_" => {
                        self.locals.insert(n.clone());
                    }
                    taut_syntax::ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                self.locals.insert(n.clone());
                            }
                        }
                    }
                    _ => {}
                }
                self.visit_block(body);
                self.locals = saved;
            }
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                if name != "_" {
                    self.locals.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                for n in names {
                    if n != "_" {
                        self.locals.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, bn, _) in fields {
                    if bn != "_" {
                        self.locals.insert(bn.clone());
                    }
                }
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                let saved = self.locals.clone();
                self.visit_block(body);
                self.locals = saved;
            }
            Stmt::Assign { .. } | Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Expr { .. } => {
                walk_stmt(self, stmt);
            }
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.bad {
            return;
        }
        match &expr.kind {
            ExprKind::Unsafe(_) | ExprKind::Try(_) | ExprKind::Await(_) => {
                self.bad = true;
            }
            ExprKind::Lambda { .. } | ExprKind::Quantifier { .. } => {}
            ExprKind::Cast { expr: inner, mode, .. } => {
                if *mode == CastMode::CheckedTrap
                    && !self.rep.is_some_and(|r| r.infallible_casts.contains_for(expr.id, None))
                {
                    self.bad = true;
                    return;
                }
                self.visit_expr(inner);
            }
            ExprKind::Index { target, index } => {
                if !self.rep.is_some_and(|r| r.proved_safe_indices.contains_for(expr.id, None)) {
                    self.bad = true;
                    return;
                }
                self.visit_expr(target);
                self.visit_expr(index);
            }
            ExprKind::Call { callee, args } => {
                let head = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    _ => callee.as_ref(),
                };
                match &head.kind {
                    ExprKind::Ident(n) => {
                        self.fn_callees.insert(n.clone());
                        if is_aborting_or_trapping_name(n)
                            || self.locals.contains(n)
                            || ((n == &self.f.name || n == self.short_name) && self.f.decreases.is_empty())
                            || self.ctx.defs.non_total_fns.contains(n)
                            || (self.ctx.defs.recursive_sccs.contains_key(n) && self.f.decreases.is_empty())
                        {
                            self.bad = true;
                            return;
                        }
                    }
                    ExprKind::Field { target, field } => {
                        self.method_callees.insert(field.clone());
                        if let Some(p) = expr_simple_path(target) {
                            self.fn_callees.insert(format!("{}::{}", p, field));
                        }
                        if is_aborting_or_trapping_name(field)
                            || (field == self.short_name && self.f.decreases.is_empty())
                            || self.ctx.defs.non_total_fns.contains(field)
                        {
                            self.bad = true;
                            return;
                        }
                        self.visit_expr(target);
                    }
                    _ => {
                        self.bad = true;
                        return;
                    }
                }
                for a in args {
                    self.visit_expr(&a.value);
                    if self.bad {
                        return;
                    }
                }
            }
            ExprKind::Block(b) | ExprKind::Wrapping(b) => {
                let saved = self.locals.clone();
                self.visit_block(b);
                self.locals = saved;
            }
            ExprKind::If { cond, then_block, else_branch } => {
                self.visit_expr(cond);
                let saved = self.locals.clone();
                self.visit_block(then_block);
                self.locals = saved;
                if let Some(eb) = else_branch {
                    self.visit_expr(eb);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    let saved = self.locals.clone();
                    let mut bound = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut bound);
                    }
                    for b in bound {
                        self.locals.insert(b);
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.locals = saved;
                    if self.bad {
                        return;
                    }
                }
            }
            _ => walk_expr(self, expr),
        }
    }
}

/// Computes the call-graph-closed set of functions and `impl` methods (`Type::method`) that may
/// diverge, abort, trap, or recurse without a verified `decreases` clause.
pub(crate) fn compute_non_witness_fns(
    program: &Program,
    ctx: &CheckerCtx,
    rep: Option<&CheckReport>,
) -> BTreeSet<String> {
    struct NodeInfo {
        short_method: Option<String>,
        has_decreases: bool,
        fn_callees: BTreeSet<String>,
        method_callees: BTreeSet<String>,
    }
    let mut non_witness: BTreeSet<String> = BTreeSet::new();
    let mut non_witness_methods: BTreeSet<String> = BTreeSet::new();
    let mut nodes: BTreeMap<String, NodeInfo> = BTreeMap::new();
    let mut by_method: BTreeMap<String, Vec<String>> = BTreeMap::new();

    let mut visit = |f: &FnDecl, canon_name: String, short_method: Option<String>| {
        let short = short_method.as_deref().unwrap_or(&f.name);
        let mut locals: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        locals.remove("self");
        let pre_bad = (f.body.stmts.is_empty() && f.body.tail.is_none())
            || f.is_unsafe
            || f.is_ghost
            || f.is_async
            || f.attrs.iter().any(|a| a.name == "verify.opaque")
            || ctx.defs.non_total_fns.contains(&f.name)
            || (ctx.defs.recursive_sccs.contains_key(&f.name) && f.decreases.is_empty());
        let mut wv = WitnessVisitor {
            ctx,
            f,
            short_name: short,
            rep,
            locals,
            fn_callees: BTreeSet::new(),
            method_callees: BTreeSet::new(),
            bad: pre_bad,
        };
        if !wv.bad {
            wv.visit_block(&f.body);
        }
        let direct_bad = wv.bad;
        let fn_callees = wv.fn_callees;
        let method_callees = wv.method_callees;
        if direct_bad {
            non_witness.insert(canon_name.clone());
            if let Some(ref m) = short_method {
                non_witness_methods.insert(m.clone());
            }
        }
        if let Some(ref m) = short_method {
            by_method.entry(m.clone()).or_default().push(canon_name.clone());
        }
        nodes.insert(
            canon_name,
            NodeInfo {
                short_method,
                has_decreases: !f.decreases.is_empty(),
                fn_callees,
                method_callees,
            },
        );
    };

    for item in &program.items {
        match item {
            Item::Fn(f) => visit(f, f.name.clone(), None),
            Item::Impl(imp) => {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    visit(m, format!("{}::{}", tname, m.name), Some(m.name.clone()));
                }
            }
            _ => {}
        }
    }
    drop(visit);
    for item in &program.items {
        match item {
            Item::ExternFn(ef) => {
                non_witness.insert(ef.name.clone());
            }
            Item::Interface(iface) => {
                for m in &iface.methods {
                    non_witness.insert(format!("{}::{}", iface.name, m.name));
                    non_witness_methods.insert(m.name.clone());
                }
            }
            _ => {}
        }
    }

    // Also mark any mutually-recursive function or impl method lacking `decreases`.
    for (start, info) in &nodes {
        if info.has_decreases || non_witness.contains(start) {
            continue;
        }
        let mut stack: Vec<String> = Vec::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        for c in &info.fn_callees {
            stack.push(c.clone());
        }
        for m in &info.method_callees {
            if let Some(ms) = by_method.get(m) {
                stack.extend(ms.iter().cloned());
            }
        }
        while let Some(cur) = stack.pop() {
            if cur == *start {
                non_witness.insert(start.clone());
                if let Some(ref m) = info.short_method {
                    non_witness_methods.insert(m.clone());
                }
                break;
            }
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(ci) = nodes.get(&cur) {
                for c in &ci.fn_callees {
                    stack.push(c.clone());
                }
                for m in &ci.method_callees {
                    if let Some(ms) = by_method.get(m) {
                        stack.extend(ms.iter().cloned());
                    }
                }
            }
        }
    }

    // Transitive call-graph closure: any caller of a non-witness function/method is non-witness.
    loop {
        let mut changed = false;
        for (name, info) in &nodes {
            if !non_witness.contains(name)
                && (info.fn_callees.iter().any(|c| non_witness.contains(c))
                    || info.method_callees.iter().any(|m| non_witness_methods.contains(m)))
            {
                non_witness.insert(name.clone());
                if let Some(ref m) = info.short_method {
                    non_witness_methods.insert(m.clone());
                }
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    non_witness
}
