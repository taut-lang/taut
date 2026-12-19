//! Call-chain `@verify.checkfree` soundness verification (`E0622`).
//!
//! Propagates remaining managed runtime checks (bounds checks, checked integer overflow/div/shift,
//! and checked narrowing casts) across synchronous direct calls, method calls, higher-order
//! combinators, callback arguments (both named functions and inline closures), wrapper forwarding,
//! and recursive call groups via a conservative monotone fixpoint.

use super::*;
use taut_syntax::ast_visit::{AstVisitor, collect_pattern_bound_vars, walk_block, walk_expr, walk_stmt};

type CallableIdx = usize;

struct CallableInfo<'a> {
    display_name: String,
    fn_name: String,
    params: &'a [ParamDecl],
    has_self: bool,
    is_checkfree: bool,
    body: &'a Block,
    local_types: BTreeMap<String, TypeExpr>,
}

#[derive(Clone)]
enum ArgSource {
    /// Forwards enclosing callable's parameter `param_idx` (e.g. `wrap_apply(x, f)`).
    Param(usize),
    /// Passes a named top-level function (`cands`, `name`, `span`).
    NamedFn(Vec<CallableIdx>, String, Span),
    /// Passes an inline lambda expression (local failure + inner calls).
    Lambda {
        local_failure: Option<String>,
        inner_calls: Vec<CallSite>,
        span: Span,
    },
    /// Any other expression (opaque dynamic fn value if passed to an invoked callback slot).
    Other(Span),
}

#[derive(Clone)]
enum CallTarget {
    DirectFn {
        name: String,
        cands: Vec<CallableIdx>,
    },
    Method {
        label: String,
        cands: Vec<CallableIdx>,
        builtin_combinator_slot: Option<usize>,
        is_dyn: bool,
        dyn_is_checkfree: bool,
    },
    ParamCallback {
        param_idx: usize,
    },
    DynamicIndirect {
        desc: String,
    },
}

#[derive(Clone)]
struct CallSite {
    target: CallTarget,
    /// Arguments aligned to explicit (non-`self`) parameter indices when known, or positional order.
    args: Vec<ArgSource>,
    span: Span,
}

struct CallableIndex<'a> {
    callables: Vec<CallableInfo<'a>>,
    fn_by_name: BTreeMap<String, Vec<CallableIdx>>,
    method_by_span: BTreeMap<(String, String, (u32, usize, usize)), CallableIdx>,
    method_by_name: BTreeMap<(String, String), Vec<CallableIdx>>,
    dyn_method_checkfree: BTreeSet<(String, String)>,
}

impl<'a> CallableIndex<'a> {
    fn build(program: &'a Program) -> Self {
        let mut callables = Vec::new();
        let mut fn_by_name: BTreeMap<String, Vec<CallableIdx>> = BTreeMap::new();
        let mut method_by_span: BTreeMap<(String, String, (u32, usize, usize)), CallableIdx> =
            BTreeMap::new();
        let mut method_by_name: BTreeMap<(String, String), Vec<CallableIdx>> = BTreeMap::new();
        let mut dyn_method_checkfree: BTreeSet<(String, String)> = BTreeSet::new();

        for item in &program.items {
            match item {
                Item::Interface(iface) => {
                    for m in &iface.methods {
                        if m.attrs.iter().any(|a| a.name == "verify.checkfree") {
                            dyn_method_checkfree.insert((iface.name.clone(), m.name.clone()));
                        }
                    }
                }
                Item::Fn(f) if !f.is_ghost => {
                    let idx = callables.len();
                    let mut local_types = BTreeMap::new();
                    for p in &f.params {
                        if p.name != "_" {
                            local_types.insert(p.name.clone(), p.ty.clone());
                        }
                    }
                    callables.push(CallableInfo {
                        display_name: f.name.clone(),
                        fn_name: f.name.clone(),
                        params: &f.params,
                        has_self: false,
                        is_checkfree: f.attrs.iter().any(|a| a.name == "verify.checkfree"),
                        body: &f.body,
                        local_types,
                    });
                    fn_by_name.entry(f.name.clone()).or_default().push(idx);
                }
                Item::Impl(imp) => {
                    let target_head = type_head_name(&imp.target_ty);
                    for m in &imp.methods {
                        if m.is_ghost {
                            continue;
                        }
                        let idx = callables.len();
                        let has_self = m.params.first().is_some_and(|p| p.name == "self");
                        let mut local_types = BTreeMap::new();
                        for p in &m.params {
                            if p.name != "_" {
                                let pty = if p.name == "self" || p.ty.display_name() == "Self" {
                                    imp.target_ty.clone()
                                } else {
                                    p.ty.clone()
                                };
                                local_types.insert(p.name.clone(), pty);
                            }
                        }
                        let disp = format!("{}.{}", target_head, m.name);
                        callables.push(CallableInfo {
                            display_name: disp,
                            fn_name: m.name.clone(),
                            params: &m.params,
                            has_self,
                            is_checkfree: m.attrs.iter().any(|a| a.name == "verify.checkfree"),
                            body: &m.body,
                            local_types,
                        });
                        method_by_span.insert(
                            (target_head.clone(), m.name.clone(), (m.span.file_id, m.span.start, m.span.end)),
                            idx,
                        );
                        method_by_name
                            .entry((target_head.clone(), m.name.clone()))
                            .or_default()
                            .push(idx);
                    }
                }
                _ => {}
            }
        }

        Self {
            callables,
            fn_by_name,
            method_by_span,
            method_by_name,
            dyn_method_checkfree,
        }
    }
}

fn is_non_int_arith(
    ctx: &CheckerCtx,
    op_node_id: NodeId,
    left: &Expr,
    right: Option<&Expr>,
    local_types: &BTreeMap<String, TypeExpr>,
) -> bool {
    if op_node_id.is_valid() && ctx.acc.hir.op_calls.contains_key(&op_node_id) {
        return true;
    }
    let expr_is_non_int = |e: &Expr| -> bool {
        if matches!(e.kind, ExprKind::Float(_)) {
            return true;
        }
        let ty = ctx
            .acc
            .hir
            .expr_type(e.id)
            .cloned()
            .unwrap_or_else(|| ctx.infer_expr_type(e, local_types));
        let base = ctx.resolve_base_type(&ty);
        match &base {
            TypeExpr::Named { name, .. } => {
                matches!(
                    name.as_str(),
                    "Float"
                        | "Float16"
                        | "BFloat16"
                        | "Float32"
                        | "Float64"
                        | "Float32x4"
                        | "Float32x8"
                        | "Float64x2"
                        | "Float64x4"
                        | "Text"
                        | "Bool"
                ) || ctx.defs.records.contains_key(name)
            }
            _ => false,
        }
    };
    expr_is_non_int(left) || right.is_some_and(expr_is_non_int)
}

/// Scans a block or expression for any local unproved runtime check (excluding nested lambdas,
/// which are scanned independently when reachable via call sites).
struct LocalCheckScanner<'a> {
    ctx: &'a CheckerCtx,
    fn_name: &'a str,
    display_name: &'a str,
    local_types: &'a BTreeMap<String, TypeExpr>,
    in_wrapping: bool,
    first_failure: Option<String>,
}

impl<'a> LocalCheckScanner<'a> {
    fn fail(&mut self, msg: String) {
        if self.first_failure.is_none() {
            self.first_failure = Some(msg);
        }
    }
}

impl<'ast> AstVisitor<'ast> for LocalCheckScanner<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.first_failure.is_some() {
            return;
        }
        match stmt {
            Stmt::Assign { id, target, op, value, .. } => {
                self.visit_expr(target);
                self.visit_expr(value);
                if self.first_failure.is_some() {
                    return;
                }
                let non_int = is_non_int_arith(self.ctx, *id, target, Some(value), self.local_types);
                if !self.in_wrapping
                    && !non_int
                    && matches!(op, AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet)
                    && !self.ctx.acc.proved_no_overflow.contains_for(*id, Some(self.fn_name))
                {
                    self.fail(format!(
                        "compound assignment `{:?}` in `{}` is not statically proved overflow-free",
                        op, self.display_name
                    ));
                }
                if !non_int && matches!(op, AssignOp::DivSet) {
                    if !self.ctx.acc.proved_nonzero_divs.contains_for(*id, Some(self.fn_name)) {
                        self.fail(format!(
                            "divisor in `/=` in `{}` is not statically proved non-zero",
                            self.display_name
                        ));
                    } else if !self.ctx.acc.proved_no_overflow.contains_for(*id, Some(self.fn_name)) {
                        self.fail(format!(
                            "signed `/=` in `{}` is not statically proved free of `MIN / -1` overflow",
                            self.display_name
                        ));
                    }
                }
                if !non_int
                    && matches!(op, AssignOp::ShlSet | AssignOp::ShrSet)
                    && !self.ctx.acc.proved_no_overflow.contains_for(*id, Some(self.fn_name))
                {
                    self.fail(format!(
                        "compound shift `{:?}` in `{}` is not statically proved within bit width",
                        op, self.display_name
                    ));
                }
            }
            Stmt::Assert { cond, proof: None, .. } => self.visit_expr(cond),
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                self.visit_block(body);
            }
            Stmt::Assert { proof: Some(_), .. }
            | Stmt::Ghost { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.first_failure.is_some() {
            return;
        }
        match &expr.kind {
            ExprKind::Index { .. } => {
                if !self.ctx.acc.proved_safe_indices.contains_for(expr.id, Some(self.fn_name)) {
                    self.fail(format!(
                        "unproved runtime bounds check on index access in `{}`",
                        self.display_name
                    ));
                    return;
                }
                walk_expr(self, expr);
            }
            ExprKind::Binary { op, left, right } => {
                let non_int =
                    is_non_int_arith(self.ctx, expr.id, left, Some(right), self.local_types);
                if !self.in_wrapping
                    && !non_int
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    && !self.ctx.acc.proved_no_overflow.contains_for(expr.id, Some(self.fn_name))
                {
                    self.fail(format!(
                        "integer `{:?}` in `{}` is not statically proved overflow-free",
                        op, self.display_name
                    ));
                    return;
                }
                if !non_int && matches!(op, BinOp::Div | BinOp::Mod) {
                    if !self.ctx.acc.proved_nonzero_divs.contains_for(expr.id, Some(self.fn_name)) {
                        self.fail(format!(
                            "divisor in `{}` is not statically proved non-zero",
                            self.display_name
                        ));
                        return;
                    }
                    if !self.ctx.acc.proved_no_overflow.contains_for(expr.id, Some(self.fn_name)) {
                        self.fail(format!(
                            "signed `{:?}` in `{}` is not statically proved free of `MIN / -1` overflow",
                            op, self.display_name
                        ));
                        return;
                    }
                }
                if !non_int
                    && matches!(op, BinOp::Shl | BinOp::Shr)
                    && !self.ctx.acc.proved_no_overflow.contains_for(expr.id, Some(self.fn_name))
                {
                    self.fail(format!(
                        "shift `{:?}` count in `{}` is not statically proved within bit width",
                        op, self.display_name
                    ));
                    return;
                }
                walk_expr(self, expr);
            }
            ExprKind::Unary { op, expr: e } => {
                if *op == UnOp::Neg
                    && !self.in_wrapping
                    && !is_non_int_arith(self.ctx, expr.id, e, None, self.local_types)
                    && !self.ctx.acc.proved_no_overflow.contains_for(expr.id, Some(self.fn_name))
                {
                    self.fail(format!(
                        "unary integer negation `-x` in `{}` is not statically proved overflow-free",
                        self.display_name
                    ));
                    return;
                }
                walk_expr(self, expr);
            }
            ExprKind::Cast { mode, ty, .. } => {
                if *mode == CastMode::CheckedTrap
                    && !self.in_wrapping
                    && !self.ctx.acc.infallible_casts.contains_for(expr.id, Some(self.fn_name))
                {
                    self.fail(format!(
                        "checked cast `.as!({})` in `{}` is not statically proved in-range",
                        ty.display_name(),
                        self.display_name
                    ));
                    return;
                }
                walk_expr(self, expr);
            }
            ExprKind::Wrapping(b) => {
                let prev = self.in_wrapping;
                self.in_wrapping = true;
                self.visit_block(b);
                self.in_wrapping = prev;
            }
            ExprKind::Lambda { .. }
            | ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::Range { .. }
            | ExprKind::RecordUpdate { .. } => {}
            _ => walk_expr(self, expr),
        }
    }
}

fn scan_block_local_failure(
    ctx: &CheckerCtx,
    blk: &Block,
    fn_name: &str,
    display_name: &str,
    local_types: &BTreeMap<String, TypeExpr>,
) -> Option<String> {
    let mut s = LocalCheckScanner {
        ctx,
        fn_name,
        display_name,
        local_types,
        in_wrapping: false,
        first_failure: None,
    };
    s.visit_block(blk);
    s.first_failure
}

fn scan_expr_local_failure(
    ctx: &CheckerCtx,
    expr: &Expr,
    fn_name: &str,
    display_name: &str,
    local_types: &BTreeMap<String, TypeExpr>,
) -> Option<String> {
    let mut s = LocalCheckScanner {
        ctx,
        fn_name,
        display_name,
        local_types,
        in_wrapping: false,
        first_failure: None,
    };
    s.visit_expr(expr);
    s.first_failure
}

fn builtin_combinator_cb_slot(recv_head: &str, method: &str, argc: usize) -> Option<usize> {
    match (recv_head, method, argc) {
        ("List", "fold", 2) => Some(1),
        ("List", "map" | "filter" | "any" | "all", 1) => Some(0),
        ("Option", "map" | "and_then" | "filter" | "unwrap_or_else" | "or_else", 1) => Some(0),
        ("Result", "map" | "map_err" | "and_then" | "unwrap_or_else" | "or_else", 1) => Some(0),
        _ => None,
    }
}

/// Collects direct, method, callback, and indirect call sites within a block or expression.
struct CallSiteCollector<'a> {
    ctx: &'a CheckerCtx,
    index: &'a CallableIndex<'a>,
    fn_name: &'a str,
    display_name: &'a str,
    /// Maps enclosing callable's parameter name -> parameter index in `CallableInfo.params`.
    param_indices: BTreeMap<String, usize>,
    /// Shadowed local variable names currently in scope (excluding unshadowed params).
    shadowed_locals: BTreeSet<String>,
    /// Simple immutable local aliases (`let cb = fn_or_lambda`) so `let f = inc; apply_eff(x, f)` resolves.
    local_fn_aliases: BTreeMap<String, ArgSource>,
    local_types: BTreeMap<String, TypeExpr>,
    calls: Vec<CallSite>,
}

impl<'a> CallSiteCollector<'a> {
    fn classify_arg(&self, expr: &Expr) -> ArgSource {
        match &expr.kind {
            ExprKind::Ident(id) => {
                if let Some(alias) = self.local_fn_aliases.get(id) {
                    return alias.clone();
                }
                if !self.shadowed_locals.contains(id)
                    && let Some(&pidx) = self.param_indices.get(id)
                {
                    return ArgSource::Param(pidx);
                }
                if !self.shadowed_locals.contains(id)
                    && !self.param_indices.contains_key(id)
                    && let Some(cands) = self.index.fn_by_name.get(id)
                {
                    return ArgSource::NamedFn(cands.clone(), id.clone(), expr.span);
                }
                ArgSource::Other(expr.span)
            }
            ExprKind::Lambda { params, body, .. } => {
                let mut inner_shadowed = self.shadowed_locals.clone();
                let mut inner_aliases = self.local_fn_aliases.clone();
                let mut inner_types = self.local_types.clone();
                for p in params {
                    if p.name != "_" {
                        inner_shadowed.insert(p.name.clone());
                        inner_aliases.remove(&p.name);
                        if let Some(ref pty) = p.ty {
                            inner_types.insert(p.name.clone(), pty.clone());
                        }
                    }
                }
                let local_failure = scan_expr_local_failure(
                    self.ctx,
                    body,
                    self.fn_name,
                    &format!("closure in `{}`", self.display_name),
                    &inner_types,
                );
                let mut inner = CallSiteCollector {
                    ctx: self.ctx,
                    index: self.index,
                    fn_name: self.fn_name,
                    display_name: self.display_name,
                    param_indices: self.param_indices.clone(),
                    shadowed_locals: inner_shadowed,
                    local_fn_aliases: inner_aliases,
                    local_types: inner_types,
                    calls: Vec::new(),
                };
                inner.visit_expr(body);
                ArgSource::Lambda {
                    local_failure,
                    inner_calls: inner.calls,
                    span: expr.span,
                }
            }
            _ => ArgSource::Other(expr.span),
        }
    }

    fn resolve_args_for_params(&self, params: &[ParamDecl], args: &[CallArg]) -> Vec<ArgSource> {
        let mut out = vec![ArgSource::Other(Span::default()); params.len()];
        let mut next_pos = 0usize;
        for a in args {
            let idx = if let Some(ref k) = a.name {
                params.iter().position(|p| p.name == *k)
            } else {
                let i = next_pos;
                next_pos += 1;
                Some(i)
            };
            if let Some(i) = idx
                && i < out.len()
            {
                out[i] = self.classify_arg(&a.value);
            }
        }
        out
    }
}

impl<'ast> AstVisitor<'ast> for CallSiteCollector<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        let saved_shadow = self.shadowed_locals.clone();
        let saved_aliases = self.local_fn_aliases.clone();
        walk_block(self, blk);
        self.shadowed_locals = saved_shadow;
        self.local_fn_aliases = saved_aliases;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, value, is_mut, .. } => {
                // Visit value (unless it's a lambda stored into a local alias, whose inner calls
                // are recorded inside the alias when invoked).
                if !matches!(value.kind, ExprKind::Lambda { .. }) {
                    self.visit_expr(value);
                }
                if name != "_" {
                    self.shadowed_locals.insert(name.clone());
                    if !*is_mut {
                        let classified = self.classify_arg(value);
                        if !matches!(classified, ArgSource::Other(_)) {
                            self.local_fn_aliases.insert(name.clone(), classified);
                        } else {
                            self.local_fn_aliases.remove(name);
                        }
                    } else {
                        self.local_fn_aliases.remove(name);
                    }
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                for n in names {
                    if n != "_" {
                        self.shadowed_locals.insert(n.clone());
                        self.local_fn_aliases.remove(n);
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    if b != "_" {
                        self.shadowed_locals.insert(b.clone());
                        self.local_fn_aliases.remove(b);
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                if let Some(root) = expr_root_ident(target) {
                    self.local_fn_aliases.remove(root);
                }
                self.visit_expr(target);
                self.visit_expr(value);
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                let saved_shadow = self.shadowed_locals.clone();
                let saved_aliases = self.local_fn_aliases.clone();
                match binding {
                    ForBinding::Ident(n) if n != "_" => {
                        self.shadowed_locals.insert(n.clone());
                        self.local_fn_aliases.remove(n);
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                self.shadowed_locals.insert(n.clone());
                                self.local_fn_aliases.remove(n);
                            }
                        }
                    }
                    _ => {}
                }
                self.visit_block(body);
                self.shadowed_locals = saved_shadow;
                self.local_fn_aliases = saved_aliases;
            }
            Stmt::Assert { cond, proof: None, .. } => self.visit_expr(cond),
            Stmt::Assert { proof: Some(_), .. }
            | Stmt::Ghost { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                let base_callee = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    _ => callee.as_ref(),
                };
                // Visit non-lambda argument subexpressions (e.g. nested calls in args).
                for a in args {
                    if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                        self.visit_expr(&a.value);
                    }
                }
                match &base_callee.kind {
                    ExprKind::Ident(fname) => {
                        if let Some(alias) = self.local_fn_aliases.get(fname).cloned() {
                            match alias {
                                ArgSource::Param(pidx) => {
                                    self.calls.push(CallSite {
                                        target: CallTarget::ParamCallback {
                                            param_idx: pidx,
                                        },
                                        args: Vec::new(),
                                        span: expr.span,
                                    });
                                }
                                ArgSource::NamedFn(cands, target_name, _) => {
                                    let mapped = if cands.len() == 1 {
                                        self.resolve_args_for_params(
                                            self.index.callables[cands[0]].params,
                                            args,
                                        )
                                    } else {
                                        args.iter().map(|a| self.classify_arg(&a.value)).collect()
                                    };
                                    self.calls.push(CallSite {
                                        target: CallTarget::DirectFn {
                                            name: target_name,
                                            cands,
                                        },
                                        args: mapped,
                                        span: expr.span,
                                    });
                                }
                                ArgSource::Lambda {
                                    local_failure,
                                    inner_calls,
                                    span: lam_sp,
                                } => {
                                    if let Some(msg) = local_failure {
                                        self.calls.push(CallSite {
                                            target: CallTarget::DynamicIndirect {
                                                desc: format!("{}: {}", fname, msg),
                                            },
                                            args: Vec::new(),
                                            span: lam_sp,
                                        });
                                    }
                                    self.calls.extend(inner_calls);
                                }
                                ArgSource::Other(_) => {
                                    self.calls.push(CallSite {
                                        target: CallTarget::DynamicIndirect { desc: fname.clone() },
                                        args: Vec::new(),
                                        span: expr.span,
                                    });
                                }
                            }
                        } else if !self.shadowed_locals.contains(fname)
                            && let Some(&pidx) = self.param_indices.get(fname)
                        {
                            self.calls.push(CallSite {
                                target: CallTarget::ParamCallback {
                                    param_idx: pidx,
                                },
                                args: Vec::new(),
                                span: expr.span,
                            });
                        } else if self.shadowed_locals.contains(fname) {
                            self.calls.push(CallSite {
                                target: CallTarget::DynamicIndirect { desc: fname.clone() },
                                args: Vec::new(),
                                span: expr.span,
                            });
                        } else if let Some(cands) = self.index.fn_by_name.get(fname) {
                            let mapped = if cands.len() == 1 {
                                self.resolve_args_for_params(
                                    self.index.callables[cands[0]].params,
                                    args,
                                )
                            } else {
                                args.iter().map(|a| self.classify_arg(&a.value)).collect()
                            };
                            self.calls.push(CallSite {
                                target: CallTarget::DirectFn {
                                    name: fname.clone(),
                                    cands: cands.clone(),
                                },
                                args: mapped,
                                span: expr.span,
                            });
                        }
                        // Else: builtin / enum variant / extern "C" (not a user-defined managed fn).
                    }
                    ExprKind::Field { target: recv, field } => {
                        self.visit_expr(recv);
                        let (label, cands, builtin_cb, is_dyn, dyn_cf) =
                            if let Some(mc) = self.ctx.acc.hir.method_calls.get(&expr.id) {
                                let recv_base = self.ctx.resolve_base_type(&mc.receiver_ty);
                                let (recv_head, is_dyn_ty, dyn_cf_ok) = match &recv_base {
                                    TypeExpr::Dyn { interface, .. } => (
                                        interface.clone(),
                                        true,
                                        self.index
                                            .dyn_method_checkfree
                                            .contains(&(interface.clone(), mc.method_name.clone())),
                                    ),
                                    _ => (type_head_name(&recv_base), false, false),
                                };
                                let label = format!("{}.{}", recv_head, mc.method_name);
                                let cb_slot =
                                    builtin_combinator_cb_slot(&recv_head, &mc.method_name, args.len());
                                let mut cands = Vec::new();
                                if let Some(def_sp) = mc.method_def_span
                                    && let Some(&idx) = self.index.method_by_span.get(&(
                                        recv_head.clone(),
                                        mc.method_name.clone(),
                                        (def_sp.file_id, def_sp.start, def_sp.end),
                                    ))
                                {
                                    cands.push(idx);
                                } else if let Some(list) = self
                                    .index
                                    .method_by_name
                                    .get(&(recv_head.clone(), mc.method_name.clone()))
                                {
                                    cands.extend(list.iter().copied());
                                }
                                (label, cands, cb_slot, is_dyn_ty, dyn_cf_ok)
                            } else {
                                let recv_ty = self
                                    .ctx
                                    .acc
                                    .hir
                                    .expr_type(recv.id)
                                    .cloned()
                                    .unwrap_or_else(|| {
                                        self.ctx.infer_expr_type(recv, &self.local_types)
                                    });
                                let recv_head = type_head_name(&self.ctx.resolve_base_type(&recv_ty));
                                let cb_slot =
                                    builtin_combinator_cb_slot(&recv_head, field, args.len());
                                (format!("{}.{}", recv_head, field), Vec::new(), cb_slot, false, false)
                            };
                        let mapped = if cands.len() == 1 {
                            let ci = &self.index.callables[cands[0]];
                            let explicit_ps = if ci.has_self && !ci.params.is_empty() {
                                &ci.params[1..]
                            } else {
                                ci.params
                            };
                            self.resolve_args_for_params(explicit_ps, args)
                        } else {
                            args.iter().map(|a| self.classify_arg(&a.value)).collect()
                        };
                        self.calls.push(CallSite {
                            target: CallTarget::Method {
                                label,
                                cands,
                                builtin_combinator_slot: builtin_cb,
                                is_dyn,
                                dyn_is_checkfree: dyn_cf,
                            },
                            args: mapped,
                            span: expr.span,
                        });
                    }
                    _ => {
                        self.visit_expr(callee);
                        self.calls.push(CallSite {
                            target: CallTarget::DynamicIndirect {
                                desc: "<indirect fn expr>".into(),
                            },
                            args: Vec::new(),
                            span: expr.span,
                        });
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    let saved_shadow = self.shadowed_locals.clone();
                    let saved_aliases = self.local_fn_aliases.clone();
                    let mut bound = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut bound);
                    }
                    for b in bound {
                        self.shadowed_locals.insert(b.clone());
                        self.local_fn_aliases.remove(&b);
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.shadowed_locals = saved_shadow;
                    self.local_fn_aliases = saved_aliases;
                }
            }
            ExprKind::Lambda { .. }
            | ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

fn eval_arg_as_invoked_callback(
    arg: &ArgSource,
    via_label: &str,
    own_failure: &[Option<String>],
    invoked_params: &[BTreeSet<usize>],
    out_failure: &mut Option<(String, Span)>,
    out_invoked: &mut BTreeSet<usize>,
) {
    match arg {
        ArgSource::Param(pm) => {
            out_invoked.insert(*pm);
        }
        ArgSource::NamedFn(cb_cands, cb_name, sp) => {
            if cb_cands.is_empty() {
                if out_failure.is_none() {
                    *out_failure = Some((
                        format!(
                            "callback `{}` passed to `{}` cannot be statically proved check-free",
                            cb_name, via_label
                        ),
                        *sp,
                    ));
                }
                return;
            }
            for &cb_idx in cb_cands {
                if let Some(ref reason) = own_failure[cb_idx] {
                    if out_failure.is_none() {
                        *out_failure = Some((
                            format!(
                                "callback `{}` passed to `{}` retains an unproved runtime check: {}",
                                cb_name, via_label, reason
                            ),
                            *sp,
                        ));
                    }
                    return;
                }
                if !invoked_params[cb_idx].is_empty() {
                    if out_failure.is_none() {
                        *out_failure = Some((
                            format!(
                                "callback `{}` passed to `{}` invokes an unverified nested callback parameter",
                                cb_name, via_label
                            ),
                            *sp,
                        ));
                    }
                    return;
                }
            }
        }
        ArgSource::Lambda {
            local_failure,
            inner_calls,
            span,
        } => {
            if let Some(reason) = local_failure {
                if out_failure.is_none() {
                    *out_failure = Some((
                        format!(
                            "closure callback passed to `{}` retains an unproved runtime check: {}",
                            via_label, reason
                        ),
                        *span,
                    ));
                }
                return;
            }
            for cs in inner_calls {
                eval_call_site(cs, own_failure, invoked_params, out_failure, out_invoked);
            }
        }
        ArgSource::Other(sp) => {
            if out_failure.is_none() {
                *out_failure = Some((
                    format!(
                        "callback argument passed to `{}` cannot be statically proved check-free",
                        via_label
                    ),
                    *sp,
                ));
            }
        }
    }
}

fn eval_call_site(
    cs: &CallSite,
    own_failure: &[Option<String>],
    invoked_params: &[BTreeSet<usize>],
    out_failure: &mut Option<(String, Span)>,
    out_invoked: &mut BTreeSet<usize>,
) {
    match &cs.target {
        CallTarget::ParamCallback { param_idx, .. } => {
            out_invoked.insert(*param_idx);
        }
        CallTarget::DynamicIndirect { desc } => {
            if out_failure.is_none() {
                *out_failure = Some((
                    format!(
                        "indirect call `{}` cannot be statically proved check-free",
                        desc
                    ),
                    cs.span,
                ));
            }
        }
        CallTarget::DirectFn { name, cands } => {
            for &cand in cands {
                if let Some(ref reason) = own_failure[cand] {
                    if out_failure.is_none() {
                        *out_failure = Some((
                            format!("call to `{}` retains an unproved runtime check: {}", name, reason),
                            cs.span,
                        ));
                    }
                }
                for &slot in &invoked_params[cand] {
                    if let Some(arg) = cs.args.get(slot) {
                        eval_arg_as_invoked_callback(
                            arg,
                            name,
                            own_failure,
                            invoked_params,
                            out_failure,
                            out_invoked,
                        );
                    }
                }
            }
        }
        CallTarget::Method {
            label,
            cands,
            builtin_combinator_slot,
            is_dyn,
            dyn_is_checkfree,
        } => {
            if *is_dyn && !*dyn_is_checkfree {
                if out_failure.is_none() {
                    *out_failure = Some((
                        format!(
                            "dynamic dispatch `{}` is not annotated `@verify.checkfree` on its trait",
                            label
                        ),
                        cs.span,
                    ));
                }
                return;
            }
            let mut checked_arg_slots = BTreeSet::new();
            for &cand in cands {
                if let Some(ref reason) = own_failure[cand] {
                    if out_failure.is_none() {
                        *out_failure = Some((
                            format!(
                                "call to method `{}` retains an unproved runtime check: {}",
                                label, reason
                            ),
                            cs.span,
                        ));
                    }
                }
                for &slot in &invoked_params[cand] {
                    // For `self`-taking methods, explicit arg index is `slot - 1`.
                    let arg_idx = if slot > 0 { slot - 1 } else { 0 };
                    checked_arg_slots.insert(arg_idx);
                    if let Some(arg) = cs.args.get(arg_idx) {
                        eval_arg_as_invoked_callback(
                            arg,
                            label,
                            own_failure,
                            invoked_params,
                            out_failure,
                            out_invoked,
                        );
                    }
                }
            }
            if let Some(cb_arg_idx) = builtin_combinator_slot
                && !checked_arg_slots.contains(cb_arg_idx)
                && let Some(arg) = cs.args.get(*cb_arg_idx)
            {
                eval_arg_as_invoked_callback(
                    arg,
                    label,
                    own_failure,
                    invoked_params,
                    out_failure,
                    out_invoked,
                );
            }
        }
    }
}

/// Whole-program post-pass enforcing `@verify.checkfree` call-chain soundness (`E0622`).
pub(super) fn verify_checkfree_call_chains(ctx: &mut CheckerCtx, program: &Program) {
    let has_any_checkfree = program.items.iter().any(|it| match it {
        Item::Fn(f) if !f.is_ghost => f.attrs.iter().any(|a| a.name == "verify.checkfree"),
        Item::Impl(imp) => imp
            .methods
            .iter()
            .any(|m| !m.is_ghost && m.attrs.iter().any(|a| a.name == "verify.checkfree")),
        _ => false,
    });
    if !has_any_checkfree {
        return;
    }

    let index = CallableIndex::build(program);
    let n = index.callables.len();
    if n == 0 {
        return;
    }

    let mut own_failure: Vec<Option<String>> = Vec::with_capacity(n);
    let mut invoked_params: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    let mut all_calls: Vec<Vec<CallSite>> = Vec::with_capacity(n);

    for ci in &index.callables {
        let local_fail = scan_block_local_failure(
            ctx,
            ci.body,
            &ci.fn_name,
            &ci.display_name,
            &ci.local_types,
        );
        own_failure.push(local_fail);

        let mut param_indices = BTreeMap::new();
        for (i, p) in ci.params.iter().enumerate() {
            if p.name != "_" {
                param_indices.insert(p.name.clone(), i);
            }
        }
        let mut collector = CallSiteCollector {
            ctx,
            index: &index,
            fn_name: &ci.fn_name,
            display_name: &ci.display_name,
            param_indices,
            shadowed_locals: BTreeSet::new(),
            local_fn_aliases: BTreeMap::new(),
            local_types: ci.local_types.clone(),
            calls: Vec::new(),
        };
        collector.visit_block(ci.body);
        all_calls.push(collector.calls);
    }

    // Monotone least-fixpoint propagation over (own_failure, invoked_params).
    for _ in 0..(n + 4) {
        let mut changed = false;
        for idx in 0..n {
            let mut new_fail: Option<(String, Span)> = None;
            let mut new_inv: BTreeSet<usize> = BTreeSet::new();
            for cs in &all_calls[idx] {
                eval_call_site(cs, &own_failure, &invoked_params, &mut new_fail, &mut new_inv);
            }
            if own_failure[idx].is_none()
                && let Some((reason, _)) = new_fail
            {
                own_failure[idx] = Some(reason);
                changed = true;
            }
            for pm in new_inv {
                if invoked_params[idx].insert(pm) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Emit `E0622` for every `@verify.checkfree` callable that violates call-chain soundness.
    for (idx, ci) in index.callables.iter().enumerate() {
        if !ci.is_checkfree {
            continue;
        }
        let mut emitted_any = false;
        for cs in &all_calls[idx] {
            let mut site_fail: Option<(String, Span)> = None;
            let mut site_inv: BTreeSet<usize> = BTreeSet::new();
            eval_call_site(cs, &own_failure, &invoked_params, &mut site_fail, &mut site_inv);
            if let Some((reason, sp)) = site_fail {
                let err_span = if sp.end > sp.start { sp } else { cs.span };
                // Avoid duplicate `E0622` when `verify_checkfree_function` already emitted
                // a local `E0622` for the exact same inline lambda body inside `ci`.
                let already_reported_in_span = ctx.acc.diagnostics.iter().any(|d| {
                    d.code == "E0622"
                        && d.span.file_id == err_span.file_id
                        && d.span.start >= err_span.start
                        && d.span.end <= err_span.end
                });
                if !already_reported_in_span {
                    ctx.acc.diagnostics.push(Diagnostic {
                        code: "E0622".into(),
                        message: format!(
                            "`@verify.checkfree` contract violated in `{}`: {}",
                            ci.display_name, reason
                        ),
                        span: err_span,
                        notes: vec![
                            "prove the callee/callback check-free with sufficient `requires` / `where` bounds, use `wrapping { ... }`, or remove `@verify.checkfree`".into(),
                        ],
                        counterexample: BTreeMap::new(),
                        counterexample_kind: None,
                    });
                }
                emitted_any = true;
            }
            if !site_inv.is_empty() {
                let pnames: Vec<String> = site_inv
                    .iter()
                    .filter_map(|&pi| ci.params.get(pi).map(|p| format!("`{}`", p.name)))
                    .collect();
                ctx.acc.diagnostics.push(Diagnostic {
                    code: "E0622".into(),
                    message: format!(
                        "`@verify.checkfree` contract violated in `{}`: invoking unconstrained callback parameter {} cannot be statically proved check-free",
                        ci.display_name,
                        pnames.join(", ")
                    ),
                    span: cs.span,
                    notes: vec![
                        "remove `@verify.checkfree` from the higher-order combinator and place `@verify.checkfree` on concrete call sites passing check-free callbacks".into(),
                    ],
                    counterexample: BTreeMap::new(),
                    counterexample_kind: None,
                });
                emitted_any = true;
            }
        }
        if emitted_any {
            ctx.acc.checkfree_verified_fns.remove(&ci.fn_name);
            let proof_prefix = format!(
                "@verify.checkfree zero-runtime-checks proof for `{}`",
                ci.fn_name
            );
            ctx.acc
                .proofs
                .retain(|p| !p.obligation.starts_with(&proof_prefix));
        }
    }
}
