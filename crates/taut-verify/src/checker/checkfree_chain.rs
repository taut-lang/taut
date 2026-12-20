//! Call-chain `@verify.checkfree` soundness verification (`E0622`).
//!
//! Propagates remaining managed runtime checks (bounds checks, checked integer overflow/div/shift,
//! and checked narrowing casts) across synchronous direct calls, method calls, higher-order
//! combinators, callback arguments (both named functions and inline closures), wrapper forwarding,
//! and recursive call groups via a conservative monotone fixpoint.

use super::*;
use super::exprs_overflow_hir::scalar_int_bounds_and_bits;
use taut_prove::l0::Congruence;
use taut_syntax::ast_visit::{AstVisitor, collect_pattern_bound_vars, walk_block, walk_expr, walk_stmt};

type CallableIdx = usize;

struct CallableInfo<'a> {
    display_name: String,
    fn_name: String,
    file_id: u32,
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
    /// Union of conditional/match branch function values: safe only if EVERY branch is safe.
    Choice(Vec<ArgSource>),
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
                Item::Fn(f) => {
                    if f.is_ghost {
                        continue;
                    }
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
                        file_id: f.span.file_id,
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
                            file_id: m.span.file_id,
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
                Item::Import { .. } | Item::Macro(_) | Item::AttrDecl(_)
                | Item::ComptimeBlock(_) | Item::MacroCall { .. } | Item::TypeAlias(_)
                | Item::Record(_) | Item::Enum(_) | Item::ExternFn(_)
                | Item::Bitfield(_) | Item::Union(_) | Item::Const(_) => {}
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
            TypeExpr::Dyn { .. } | TypeExpr::Tuple(_, _) | TypeExpr::Fn { .. } | TypeExpr::Array { .. } => false,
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
            Stmt::Let { .. } | Stmt::LetTuple { .. } | Stmt::LetRecord { .. }
            | Stmt::Return { .. } | Stmt::Phase { .. } | Stmt::Defer { .. }
            | Stmt::Expr { .. } => walk_stmt(self, stmt),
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
            ExprKind::Lambda { .. } | ExprKind::Old(_) | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_) | ExprKind::ComptimeIf { .. } | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. } | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) | ExprKind::Range { .. } | ExprKind::RecordUpdate { .. } => {}
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Ident(_) | ExprKind::Call { .. }
            | ExprKind::GenericInst { .. } | ExprKind::Field { .. } | ExprKind::TupleIndex { .. }
            | ExprKind::Try(_) | ExprKind::RecordLit { .. } | ExprKind::Tuple(_)
            | ExprKind::List(_) | ExprKind::ArrayRepeat { .. } | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_) | ExprKind::If { .. } | ExprKind::Match { .. }
            | ExprKind::MatchPred { .. } | ExprKind::Block(_) | ExprKind::Await(_)
            | ExprKind::UnitValue { .. } => walk_expr(self, expr),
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
    file_id: u32,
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
    fn resolve_fn_cands(&self, id: &str) -> Option<Vec<CallableIdx>> {
        let cands = self.index.fn_by_name.get(id)?;
        if cands.len() <= 1 {
            return Some(cands.clone());
        }
        let same_pkg: Vec<CallableIdx> = cands
            .iter()
            .copied()
            .filter(|&idx| {
                self.ctx
                    .same_package(self.file_id, self.index.callables[idx].file_id)
            })
            .collect();
        if !same_pkg.is_empty() {
            Some(same_pkg)
        } else {
            Some(cands.clone())
        }
    }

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
                    && let Some(cands) = self.resolve_fn_cands(id)
                {
                    return ArgSource::NamedFn(cands, id.clone(), expr.span);
                }
                ArgSource::Other(expr.span)
            }
            ExprKind::Block(blk) => {
                if blk.stmts.is_empty()
                    && let Some(t) = &blk.tail
                {
                    self.classify_arg(t)
                } else {
                    ArgSource::Other(expr.span)
                }
            }
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                let mut branches = Vec::new();
                if then_block.stmts.is_empty()
                    && let Some(t) = &then_block.tail
                {
                    branches.push(self.classify_arg(t));
                } else {
                    branches.push(ArgSource::Other(then_block.span));
                }
                if let Some(eb) = else_branch {
                    branches.push(self.classify_arg(eb));
                } else {
                    branches.push(ArgSource::Other(expr.span));
                }
                ArgSource::Choice(branches)
            }
            ExprKind::Match { arms, .. } => {
                if arms.is_empty() {
                    return ArgSource::Other(expr.span);
                }
                ArgSource::Choice(arms.iter().map(|a| self.classify_arg(&a.body)).collect())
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
                    file_id: self.file_id,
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
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Binary { .. }
            | ExprKind::Unary { .. } | ExprKind::Call { .. } | ExprKind::GenericInst { .. }
            | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
            | ExprKind::Try(_) | ExprKind::Range { .. } | ExprKind::RecordLit { .. }
            | ExprKind::RecordUpdate { .. } | ExprKind::Tuple(_) | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. } | ExprKind::Cast { .. } | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_) | ExprKind::Wrapping(_) | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. } | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. } | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) | ExprKind::MatchPred { .. } | ExprKind::Await(_)
            | ExprKind::Old(_) | ExprKind::Quantifier { .. }
            | ExprKind::UnitValue { .. } => ArgSource::Other(expr.span),
        }
    }

    fn is_callable_field_expr(&self, recv: &Expr, field: &str, callee: &Expr) -> bool {
        if let Some(ty) = self.ctx.acc.hir.expr_type(callee.id)
            && matches!(self.ctx.resolve_base_type(ty), TypeExpr::Fn { .. })
        {
            return true;
        }
        let recv_ty = self
            .ctx
            .acc
            .hir
            .expr_type(recv.id)
            .cloned()
            .unwrap_or_else(|| self.ctx.infer_expr_type(recv, &self.local_types));
        if let TypeExpr::Named { name, args, .. } = self.ctx.resolve_base_type(&recv_ty) {
            if let Some(rec) = self.ctx.defs.records.get(&name)
                && let Some(fdecl) = rec.fields.iter().find(|fl| fl.name == field)
            {
                let fty = if !rec.type_params.is_empty() && !args.is_empty() {
                    let mut subst = BTreeMap::new();
                    for (tp, ra) in rec.type_params.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), ra.clone());
                    }
                    subst_type_expr(&fdecl.ty, &subst)
                } else {
                    fdecl.ty.clone()
                };
                if matches!(self.ctx.resolve_base_type(&fty), TypeExpr::Fn { .. }) {
                    return true;
                }
            }
            if let Some(u) = self.ctx.defs.unions.get(&name)
                && let Some(fdecl) = u.fields.iter().find(|fl| fl.name == field)
                && matches!(self.ctx.resolve_base_type(&fdecl.ty), TypeExpr::Fn { .. })
            {
                return true;
            }
        }
        let inferred = self.ctx.infer_expr_type(callee, &self.local_types);
        matches!(self.ctx.resolve_base_type(&inferred), TypeExpr::Fn { .. })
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
        let saved_types = self.local_types.clone();
        walk_block(self, blk);
        self.shadowed_locals = saved_shadow;
        self.local_fn_aliases = saved_aliases;
        self.local_types = saved_types;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, is_mut, .. } => {
                // Visit value (unless it's a lambda stored into a local alias, whose inner calls
                // are recorded inside the alias when invoked).
                if !matches!(value.kind, ExprKind::Lambda { .. }) {
                    self.visit_expr(value);
                }
                if name != "_" {
                    self.shadowed_locals.insert(name.clone());
                    let inferred_ty = ty
                        .clone()
                        .or_else(|| self.ctx.acc.hir.expr_type(value.id).cloned())
                        .unwrap_or_else(|| self.ctx.infer_expr_type(value, &self.local_types));
                    self.local_types.insert(name.clone(), inferred_ty);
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
                        self.local_types.remove(n);
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    if b != "_" {
                        self.shadowed_locals.insert(b.clone());
                        self.local_fn_aliases.remove(b);
                        self.local_types.remove(b);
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
                let saved_types = self.local_types.clone();
                match binding {
                    ForBinding::Ident(n) => {
                        if n != "_" {
                            self.shadowed_locals.insert(n.clone());
                            self.local_fn_aliases.remove(n);
                            self.local_types.remove(n);
                        }
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                self.shadowed_locals.insert(n.clone());
                                self.local_fn_aliases.remove(n);
                                self.local_types.remove(n);
                            }
                        }
                    }
                }
                self.visit_block(body);
                self.shadowed_locals = saved_shadow;
                self.local_fn_aliases = saved_aliases;
                self.local_types = saved_types;
            }
            Stmt::Assert { cond, proof: None, .. } => self.visit_expr(cond),
            Stmt::Assert { proof: Some(_), .. }
            | Stmt::Ghost { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
            Stmt::Return { .. } | Stmt::Phase { .. } | Stmt::While { .. }
            | Stmt::Defer { .. } | Stmt::Expr { .. } => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                let base_callee = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
                    | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Ident(_)
                    | ExprKind::Binary { .. } | ExprKind::Unary { .. } | ExprKind::Call { .. }
                    | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
                    | ExprKind::Try(_) | ExprKind::Range { .. } | ExprKind::Lambda { .. }
                    | ExprKind::RecordLit { .. } | ExprKind::RecordUpdate { .. }
                    | ExprKind::Tuple(_) | ExprKind::List(_) | ExprKind::ArrayRepeat { .. }
                    | ExprKind::Cast { .. } | ExprKind::TryCast { .. } | ExprKind::Unsafe(_)
                    | ExprKind::Wrapping(_) | ExprKind::Comptime(_) | ExprKind::ComptimeIf { .. }
                    | ExprKind::ComptimeFor { .. } | ExprKind::MacroCall { .. }
                    | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_) | ExprKind::If { .. } | ExprKind::Match { .. }
                    | ExprKind::MatchPred { .. } | ExprKind::Block(_) | ExprKind::Await(_)
                    | ExprKind::Old(_) | ExprKind::Quantifier { .. }
                    | ExprKind::UnitValue { .. } => callee.as_ref(),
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
                                ArgSource::Choice(branches) => {
                                    for br in branches {
                                        match br {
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
                                                    args.iter()
                                                        .map(|a| self.classify_arg(&a.value))
                                                        .collect()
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
                                            ArgSource::Choice(_) | ArgSource::Other(_) => {
                                                self.calls.push(CallSite {
                                                    target: CallTarget::DynamicIndirect {
                                                        desc: fname.clone(),
                                                    },
                                                    args: Vec::new(),
                                                    span: expr.span,
                                                });
                                            }
                                        }
                                    }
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
                        } else if let Some(cands) = self.resolve_fn_cands(fname) {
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
                                    cands,
                                },
                                args: mapped,
                                span: expr.span,
                            });
                        } else if let Some((cdecl, _, _)) = self.ctx.defs.consts.get(fname)
                            && matches!(self.ctx.resolve_base_type(&cdecl.ty), TypeExpr::Fn { .. })
                        {
                            self.calls.push(CallSite {
                                target: CallTarget::DynamicIndirect { desc: fname.clone() },
                                args: Vec::new(),
                                span: expr.span,
                            });
                        }
                        // Else: builtin / enum variant / extern "C" (not a user-defined managed fn).
                    }
                    ExprKind::Field { target: recv, field } => {
                        self.visit_expr(recv);
                        let resolved_mc = self.ctx.acc.hir.method_calls.get(&expr.id);
                        if resolved_mc.is_none() && self.is_callable_field_expr(recv, field, base_callee) {
                            let recv_ty = self
                                .ctx
                                .acc
                                .hir
                                .expr_type(recv.id)
                                .cloned()
                                .unwrap_or_else(|| self.ctx.infer_expr_type(recv, &self.local_types));
                            let recv_head = type_head_name(&self.ctx.resolve_base_type(&recv_ty));
                            self.calls.push(CallSite {
                                target: CallTarget::DynamicIndirect {
                                    desc: format!("{}.{}", recv_head, field),
                                },
                                args: Vec::new(),
                                span: expr.span,
                            });
                        } else {
                            let (label, cands, builtin_cb, is_dyn, dyn_cf) =
                                if let Some(mc) = resolved_mc {
                                    let recv_base = self.ctx.resolve_base_type(&mc.receiver_ty);
                                    let (recv_head, is_dyn_ty, dyn_cf_ok) = match &recv_base {
                                        TypeExpr::Dyn { interface, .. } => (
                                            interface.clone(),
                                            true,
                                            self.index
                                                .dyn_method_checkfree
                                                .contains(&(interface.clone(), mc.method_name.clone())),
                                        ),
                                        TypeExpr::Named { .. }
                                        | TypeExpr::Tuple(_, _)
                                        | TypeExpr::Fn { .. }
                                        | TypeExpr::Array { .. } => {
                                            (type_head_name(&recv_base), false, false)
                                        }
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
                    }
                    ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
                    | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Binary { .. }
                    | ExprKind::Unary { .. } | ExprKind::Call { .. } | ExprKind::GenericInst { .. }
                    | ExprKind::TupleIndex { .. } | ExprKind::Index { .. } | ExprKind::Try(_)
                    | ExprKind::Range { .. } | ExprKind::Lambda { .. } | ExprKind::RecordLit { .. }
                    | ExprKind::RecordUpdate { .. } | ExprKind::Tuple(_) | ExprKind::List(_)
                    | ExprKind::ArrayRepeat { .. } | ExprKind::Cast { .. }
                    | ExprKind::TryCast { .. } | ExprKind::Unsafe(_) | ExprKind::Wrapping(_)
                    | ExprKind::Comptime(_) | ExprKind::ComptimeIf { .. }
                    | ExprKind::ComptimeFor { .. } | ExprKind::MacroCall { .. }
                    | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_) | ExprKind::If { .. } | ExprKind::Match { .. }
                    | ExprKind::MatchPred { .. } | ExprKind::Block(_) | ExprKind::Await(_)
                    | ExprKind::Old(_) | ExprKind::Quantifier { .. }
                    | ExprKind::UnitValue { .. } => {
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
                    let saved_types = self.local_types.clone();
                    let mut bound = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut bound);
                    }
                    for b in bound {
                        self.shadowed_locals.insert(b.clone());
                        self.local_fn_aliases.remove(&b);
                        self.local_types.remove(&b);
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.shadowed_locals = saved_shadow;
                    self.local_fn_aliases = saved_aliases;
                    self.local_types = saved_types;
                }
            }
            ExprKind::Lambda { .. } | ExprKind::Old(_) | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_) | ExprKind::ComptimeIf { .. } | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. } | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Ident(_)
            | ExprKind::Binary { .. } | ExprKind::Unary { .. } | ExprKind::GenericInst { .. }
            | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
            | ExprKind::Try(_) | ExprKind::Range { .. } | ExprKind::RecordLit { .. }
            | ExprKind::RecordUpdate { .. } | ExprKind::Tuple(_) | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. } | ExprKind::Cast { .. } | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_) | ExprKind::Wrapping(_) | ExprKind::If { .. }
            | ExprKind::MatchPred { .. } | ExprKind::Block(_) | ExprKind::Await(_)
            | ExprKind::UnitValue { .. } => walk_expr(self, expr),
        }
    }
}

fn eval_arg_as_invoked_callback(
    arg: &ArgSource,
    via_label: &str,
    callable_has_self: &[bool],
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
                eval_call_site(
                    cs,
                    callable_has_self,
                    own_failure,
                    invoked_params,
                    out_failure,
                    out_invoked,
                );
            }
        }
        ArgSource::Choice(branches) => {
            for br in branches {
                eval_arg_as_invoked_callback(
                    br,
                    via_label,
                    callable_has_self,
                    own_failure,
                    invoked_params,
                    out_failure,
                    out_invoked,
                );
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
    callable_has_self: &[bool],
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
                            callable_has_self,
                            own_failure,
                            invoked_params,
                            out_failure,
                            out_invoked,
                        );
                    } else if out_failure.is_none() {
                        *out_failure = Some((
                            format!(
                                "callback argument slot #{} passed to `{}` cannot be statically proved check-free",
                                slot, name
                            ),
                            cs.span,
                        ));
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
                let has_self = callable_has_self.get(cand).copied().unwrap_or(false);
                for &slot in &invoked_params[cand] {
                    if has_self && slot == 0 {
                        if out_failure.is_none() {
                            *out_failure = Some((
                                format!(
                                    "method `{}` invokes callable receiver `self` which cannot be statically proved check-free",
                                    label
                                ),
                                cs.span,
                            ));
                        }
                        continue;
                    }
                    let arg_idx = if has_self { slot - 1 } else { slot };
                    checked_arg_slots.insert(arg_idx);
                    if let Some(arg) = cs.args.get(arg_idx) {
                        eval_arg_as_invoked_callback(
                            arg,
                            label,
                            callable_has_self,
                            own_failure,
                            invoked_params,
                            out_failure,
                            out_invoked,
                        );
                    } else if out_failure.is_none() {
                        *out_failure = Some((
                            format!(
                                "callback argument slot #{} passed to `{}` cannot be statically proved check-free",
                                arg_idx, label
                            ),
                            cs.span,
                        ));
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
                    callable_has_self,
                    own_failure,
                    invoked_params,
                    out_failure,
                    out_invoked,
                );
            }
        }
    }
}

/// Whole-program audit of direct call sites vs non-call (address-taken) references to
/// top-level private functions, used to gate closed-world call-site interval narrowing.
struct ProgramFnRefAudit<'a> {
    tracked: &'a BTreeSet<String>,
    shadowed: BTreeSet<String>,
    direct_call_spans: BTreeMap<String, BTreeSet<(u32, usize, usize)>>,
    address_taken: BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for ProgramFnRefAudit<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        let saved = self.shadowed.clone();
        walk_block(self, blk);
        self.shadowed = saved;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                if name != "_" {
                    self.shadowed.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                for n in names {
                    if n != "_" {
                        self.shadowed.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    if b != "_" {
                        self.shadowed.insert(b.clone());
                    }
                }
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                let saved = self.shadowed.clone();
                match binding {
                    ForBinding::Ident(n) => {
                        if n != "_" {
                            self.shadowed.insert(n.clone());
                        }
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                self.shadowed.insert(n.clone());
                            }
                        }
                    }
                }
                self.visit_block(body);
                self.shadowed = saved;
            }
            Stmt::Assert { cond, proof: None, .. } => self.visit_expr(cond),
            Stmt::Assert { proof: Some(_), .. }
            | Stmt::Ghost { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
            Stmt::Assign { .. } | Stmt::Return { .. } | Stmt::Phase { .. }
            | Stmt::While { .. } | Stmt::Defer { .. } | Stmt::Expr { .. } => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(name) => {
                if !self.shadowed.contains(name) && self.tracked.contains(name) {
                    self.address_taken.insert(name.clone());
                }
            }
            ExprKind::Call { callee, args } => {
                let base_callee = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
                    | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Ident(_)
                    | ExprKind::Binary { .. } | ExprKind::Unary { .. } | ExprKind::Call { .. }
                    | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
                    | ExprKind::Try(_) | ExprKind::Range { .. } | ExprKind::Lambda { .. }
                    | ExprKind::RecordLit { .. } | ExprKind::RecordUpdate { .. }
                    | ExprKind::Tuple(_) | ExprKind::List(_) | ExprKind::ArrayRepeat { .. }
                    | ExprKind::Cast { .. } | ExprKind::TryCast { .. } | ExprKind::Unsafe(_)
                    | ExprKind::Wrapping(_) | ExprKind::Comptime(_) | ExprKind::ComptimeIf { .. }
                    | ExprKind::ComptimeFor { .. } | ExprKind::MacroCall { .. }
                    | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_) | ExprKind::If { .. } | ExprKind::Match { .. }
                    | ExprKind::MatchPred { .. } | ExprKind::Block(_) | ExprKind::Await(_)
                    | ExprKind::Old(_) | ExprKind::Quantifier { .. }
                    | ExprKind::UnitValue { .. } => callee.as_ref(),
                };
                if let ExprKind::Ident(fname) = &base_callee.kind
                    && !self.shadowed.contains(fname)
                    && self.tracked.contains(fname)
                {
                    self.direct_call_spans
                        .entry(fname.clone())
                        .or_default()
                        .insert((expr.span.file_id, expr.span.start, expr.span.end));
                } else {
                    self.visit_expr(callee);
                }
                for a in args {
                    self.visit_expr(&a.value);
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                let saved = self.shadowed.clone();
                for p in params {
                    if p.name != "_" {
                        self.shadowed.insert(p.name.clone());
                    }
                }
                self.visit_expr(body);
                self.shadowed = saved;
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    let saved = self.shadowed.clone();
                    let mut bound = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut bound);
                    }
                    self.shadowed.extend(bound);
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.shadowed = saved;
                }
            }
            ExprKind::Old(_) | ExprKind::Quantifier { .. } | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. } | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. } | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Binary { .. }
            | ExprKind::Unary { .. } | ExprKind::GenericInst { .. } | ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. } | ExprKind::Index { .. } | ExprKind::Try(_)
            | ExprKind::Range { .. } | ExprKind::RecordLit { .. } | ExprKind::RecordUpdate { .. }
            | ExprKind::Tuple(_) | ExprKind::List(_) | ExprKind::ArrayRepeat { .. }
            | ExprKind::Cast { .. } | ExprKind::TryCast { .. } | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_) | ExprKind::If { .. } | ExprKind::MatchPred { .. }
            | ExprKind::Block(_) | ExprKind::Await(_)
            | ExprKind::UnitValue { .. } => walk_expr(self, expr),
        }
    }
}

fn collect_assigned_vars_in_block(blk: &Block, out: &mut BTreeSet<String>) {
    struct AssignFinder<'a>(&'a mut BTreeSet<String>);
    impl<'ast> AstVisitor<'ast> for AssignFinder<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if let Stmt::Assign { target, .. } = stmt
                && let Some(root) = expr_root_ident(target)
            {
                self.0.insert(root.to_string());
            }
            walk_stmt(self, stmt);
        }
    }
    AssignFinder(out).visit_block(blk);
}

struct NarrowedL0Prover<'a> {
    ctx: &'a CheckerCtx,
    local_types: &'a BTreeMap<String, TypeExpr>,
    in_wrapping: bool,
    new_no_ovf: Vec<NodeId>,
    new_nz_div: Vec<NodeId>,
}

impl NarrowedL0Prover<'_> {
    fn scalar_bounds_for_expr(&self, expr: &Expr) -> (i128, i128, i128, bool) {
        let ty = self
            .ctx
            .acc
            .hir
            .expr_type(expr.id)
            .cloned()
            .unwrap_or_else(|| self.ctx.infer_expr_type(expr, self.local_types));
        scalar_int_bounds_and_bits(self.ctx.scalar_kind_of_ty(&ty))
    }

    fn eval_block(&mut self, blk: &Block, env: &mut L0Env) {
        for stmt in &blk.stmts {
            self.eval_stmt(stmt, env);
        }
        if let Some(t) = &blk.tail {
            self.eval_expr(t, env);
        }
    }

    fn eval_stmt(&mut self, stmt: &Stmt, env: &mut L0Env) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.eval_expr(value, env);
                if name != "_" {
                    let v = env.eval_abs_int(value, None);
                    env.set_int(name.clone(), v);
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.eval_expr(value, env);
                for n in names {
                    if n != "_" {
                        env.remove_var_and_fields(n);
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.eval_expr(value, env);
                for (_, b, _) in fields {
                    if b != "_" {
                        env.remove_var_and_fields(b);
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                self.eval_expr(target, env);
                self.eval_expr(value, env);
                if let Some(root) = expr_root_ident(target) {
                    env.remove_var_and_fields(root);
                }
            }
            Stmt::Expr { expr, .. } => self.eval_expr(expr, env),
            Stmt::Return { value: Some(v), .. } => self.eval_expr(v, env),
            Stmt::While { cond, body, .. } => {
                let mut mutated = BTreeSet::new();
                collect_assigned_vars_in_block(body, &mut mutated);
                for m in &mutated {
                    env.remove_var_and_fields(m);
                }
                self.eval_expr(cond, env);
                let mut loop_env = env.clone();
                loop_env.assume_expr(cond, None);
                self.eval_block(body, &mut loop_env);
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.eval_expr(iter, env);
                if let Some(s) = step {
                    self.eval_expr(s, env);
                }
                let mut mutated = BTreeSet::new();
                collect_assigned_vars_in_block(body, &mut mutated);
                for m in &mutated {
                    env.remove_var_and_fields(m);
                }
                let mut loop_env = env.clone();
                match binding {
                    ForBinding::Ident(n) => {
                        if n != "_" {
                            loop_env.remove_var_and_fields(n);
                        }
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                loop_env.remove_var_and_fields(n);
                            }
                        }
                    }
                }
                self.eval_block(body, &mut loop_env);
            }
            Stmt::Assert { cond, proof: None, .. } => {
                self.eval_expr(cond, env);
                env.assume_expr(cond, None);
            }
            Stmt::Return { value: None, .. }
            | Stmt::Assert { proof: Some(_), .. }
            | Stmt::Phase { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Defer { .. }
            | Stmt::Ghost { .. } => {}
        }
    }

    fn eval_expr(&mut self, expr: &Expr, env: &mut L0Env) {
        match &expr.kind {
            ExprKind::If { cond, then_block, else_branch } => {
                self.eval_expr(cond, env);
                let mut then_env = env.clone();
                then_env.assume_expr(cond, None);
                self.eval_block(then_block, &mut then_env);
                if let Some(eb) = else_branch {
                    let mut else_env = env.clone();
                    let neg_cond = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new((**cond).clone()),
                        },
                        span: cond.span,
                        id: NodeId::DUMMY,
                    };
                    else_env.assume_expr(&neg_cond, None);
                    self.eval_expr(eb, &mut else_env);
                }
            }
            ExprKind::Block(b) => {
                let mut sub = env.clone();
                self.eval_block(b, &mut sub);
            }
            ExprKind::Unsafe(b) => {
                let mut sub = env.clone();
                self.eval_block(b, &mut sub);
            }
            ExprKind::Wrapping(b) => {
                let prev = self.in_wrapping;
                self.in_wrapping = true;
                let mut sub = env.clone();
                self.eval_block(b, &mut sub);
                self.in_wrapping = prev;
            }
            ExprKind::Binary { op, left, right } => {
                self.eval_expr(left, env);
                self.eval_expr(right, env);
                if !is_non_int_arith(self.ctx, expr.id, left, Some(right), self.local_types) {
                    let (ty_min, ty_max, bits, is_unsigned) = self.scalar_bounds_for_expr(expr);
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul if !self.in_wrapping => {
                            let iv = env.eval_abs_int(expr, None).interval;
                            if iv.min >= ty_min && iv.max <= ty_max {
                                self.new_no_ovf.push(expr.id);
                            }
                        }
                        BinOp::Div | BinOp::Mod => {
                            let l_iv = env.eval_abs_int(left, None).interval;
                            let r_iv = env.eval_abs_int(right, None).interval;
                            if r_iv.min > 0 || r_iv.max < 0 {
                                self.new_nz_div.push(expr.id);
                            }
                            if is_unsigned || l_iv.min > ty_min || r_iv.min >= 0 || r_iv.max < -1 {
                                self.new_no_ovf.push(expr.id);
                            }
                        }
                        BinOp::Shl | BinOp::Shr => {
                            let r_iv = env.eval_abs_int(right, None).interval;
                            if r_iv.min >= 0 && r_iv.max < bits {
                                self.new_no_ovf.push(expr.id);
                            }
                        }
                        BinOp::Add | BinOp::Sub | BinOp::Mul
                        | BinOp::Or | BinOp::And | BinOp::Implies
                        | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                        | BinOp::MatMul | BinOp::Concat
                        | BinOp::BitOr | BinOp::BitXor | BinOp::BitAnd => {}
                    }
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                self.eval_expr(inner, env);
                if *op == UnOp::Neg
                    && !self.in_wrapping
                    && !is_non_int_arith(self.ctx, expr.id, inner, None, self.local_types)
                {
                    let (ty_min, _, _, is_unsigned) = self.scalar_bounds_for_expr(expr);
                    let iv = env.eval_abs_int(inner, None).interval;
                    let safe = if is_unsigned {
                        iv.min == 0 && iv.max == 0
                    } else {
                        iv.min > ty_min
                    };
                    if safe {
                        self.new_no_ovf.push(expr.id);
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                self.eval_expr(callee, env);
                for a in args {
                    self.eval_expr(&a.value, env);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.eval_expr(scrutinee, env);
                for arm in arms {
                    let mut arm_env = env.clone();
                    let mut bound = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut bound);
                    }
                    for b in bound {
                        arm_env.remove_var_and_fields(&b);
                    }
                    if let Some(g) = &arm.guard {
                        self.eval_expr(g, &mut arm_env);
                        arm_env.assume_expr(g, None);
                    }
                    self.eval_expr(&arm.body, &mut arm_env);
                }
            }
            ExprKind::Index { target, index } => {
                self.eval_expr(target, env);
                self.eval_expr(index, env);
            }
            ExprKind::Field { target, .. }
            | ExprKind::TupleIndex { target, .. }
            | ExprKind::Cast { expr: target, .. }
            | ExprKind::TryCast { expr: target, .. }
            | ExprKind::Try(target)
            | ExprKind::Await(target) => self.eval_expr(target, env),
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.eval_expr(e, env);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.eval_expr(v, env);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.eval_expr(base, env);
                for (_, v) in fields {
                    self.eval_expr(v, env);
                }
            }
            ExprKind::ArrayRepeat { value, len: _ } => {
                self.eval_expr(value, env);
            }
            ExprKind::Range { start, end, .. } => {
                self.eval_expr(start, env);
                self.eval_expr(end, env);
            }
            ExprKind::MatchPred { scrutinee, .. } => self.eval_expr(scrutinee, env),
            ExprKind::GenericInst { expr: inner, .. } => self.eval_expr(inner, env),
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Ident(_)
            | ExprKind::Lambda { .. } | ExprKind::Comptime(_) | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. } | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_)
            | ExprKind::Old(_) | ExprKind::Quantifier { .. } | ExprKind::UnitValue { .. } => {}
        }
    }
}

/// Closed-world call-site interval narrowing for private, non-exported, non-address-taken,
/// non-recursive helpers: when EVERY call site in the program satisfies tighter integer bounds
/// (e.g. `safe_slot(i, len(xs))` with `len(xs) > 0`), re-proves helper arithmetic under the
/// joined call-site intervals and records proved `NodeId`s in `ctx.acc.proved_no_overflow` /
/// `proved_nonzero_divs` so both `@verify.checkfree` and LLVM/Cranelift/Kova elide the checks.
fn prove_private_helper_ops_under_call_bounds(ctx: &mut CheckerCtx, program: &Program) {
    if ctx.acc.private_fn_call_bounds.is_empty() {
        return;
    }
    let mut fn_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            *fn_counts.entry(f.name.clone()).or_insert(0) += 1;
        }
    }
    let mut candidates: BTreeMap<String, &FnDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item
            && !f.is_pub
            && !f.is_pub_pkg
            && f.name != "main"
            && !f.is_test
            && !f.is_async
            && !f.is_ghost
            && f.type_params.is_empty()
            && !f.params.iter().any(|p| p.is_inout)
            && !f.attrs.iter().any(|a| {
                matches!(
                    a.name.as_str(),
                    "ffi.export" | "codegen.used" | "gpu.kernel" | "test" | "verify.opaque"
                )
            })
            && fn_counts.get(&f.name).copied() == Some(1)
            && !ctx.defs.recursive_sccs.contains_key(&f.name)
            && ctx.acc.private_fn_call_bounds.contains_key(&f.name)
        {
            candidates.insert(f.name.clone(), f);
        }
    }
    if candidates.is_empty() {
        return;
    }

    let tracked: BTreeSet<String> = candidates.keys().cloned().collect();
    let mut audit = ProgramFnRefAudit {
        tracked: &tracked,
        shadowed: BTreeSet::new(),
        direct_call_spans: BTreeMap::new(),
        address_taken: BTreeSet::new(),
    };
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !f.is_ghost {
                    audit.shadowed = f
                        .params
                        .iter()
                        .filter(|p| p.name != "_")
                        .map(|p| p.name.clone())
                        .collect();
                    audit.visit_block(&f.body);
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if !m.is_ghost {
                        audit.shadowed = m
                            .params
                            .iter()
                            .filter(|p| p.name != "_")
                            .map(|p| p.name.clone())
                            .collect();
                        audit.visit_block(&m.body);
                    }
                }
            }
            Item::Const(c) => {
                audit.shadowed.clear();
                audit.visit_expr(&c.value);
            }
            Item::Import { .. } | Item::Macro(_) | Item::AttrDecl(_) | Item::ComptimeBlock(_)
            | Item::MacroCall { .. } | Item::TypeAlias(_) | Item::Record(_) | Item::Enum(_)
            | Item::Interface(_) | Item::ExternFn(_) | Item::Bitfield(_) | Item::Union(_) => {}
        }
    }

    let mut all_new_no_ovf = Vec::new();
    let mut all_new_nz_div = Vec::new();

    for (fname, f) in candidates {
        if audit.address_taken.contains(&fname) {
            continue;
        }
        let Some(expected_spans) = audit.direct_call_spans.get(&fname) else {
            continue;
        };
        if expected_spans.is_empty() {
            continue;
        }
        let Some((recorded_spans, joined_bounds)) = ctx.acc.private_fn_call_bounds.get(&fname)
        else {
            continue;
        };
        if recorded_spans != expected_spans || joined_bounds.len() != f.params.len() {
            continue;
        }
        // Only re-prove when at least one integer parameter has a strictly narrowed bound.
        let mut any_narrowed = false;
        let mut env = L0Env::default();
        for (cname, (_, cint, _)) in ctx.defs.consts.iter() {
            if let Some(v) = cint {
                env.set_int(cname.clone(), AbsInt::exact(*v as i128));
            }
        }
        let mut local_types = BTreeMap::new();
        for (p, bopt) in f.params.iter().zip(joined_bounds.iter()) {
            if p.name != "_" {
                local_types.insert(p.name.clone(), p.ty.clone());
            }
            if p.name == "_" || !ctx.is_repr_int_ty(&p.ty) {
                continue;
            }
            let (ty_min, ty_max, _, _) = scalar_int_bounds_and_bits(ctx.scalar_kind_of_ty(&p.ty));
            if let Some((lo, hi)) = *bopt {
                if lo > ty_min || hi < ty_max {
                    any_narrowed = true;
                }
                env.set_int(
                    p.name.clone(),
                    AbsInt {
                        interval: Interval { min: lo, max: hi },
                        cong: Congruence::TOP,
                        non_zero: lo > 0 || hi < 0,
                    },
                );
            } else {
                env.set_int(
                    p.name.clone(),
                    AbsInt {
                        interval: Interval { min: ty_min, max: ty_max },
                        cong: Congruence::TOP,
                        non_zero: false,
                    },
                );
            }
        }
        if !any_narrowed {
            continue;
        }
        for req in &f.requires {
            env.assume_expr(req, None);
        }
        let mut prover = NarrowedL0Prover {
            ctx,
            local_types: &local_types,
            in_wrapping: false,
            new_no_ovf: Vec::new(),
            new_nz_div: Vec::new(),
        };
        prover.eval_block(&f.body, &mut env);
        all_new_no_ovf.extend(prover.new_no_ovf);
        all_new_nz_div.extend(prover.new_nz_div);
    }

    for id in all_new_no_ovf {
        ctx.acc.proved_no_overflow.insert_poly(id);
    }
    for id in all_new_nz_div {
        ctx.acc.proved_nonzero_divs.insert_poly(id);
    }
}

/// Whole-program post-pass enforcing `@verify.checkfree` call-chain soundness (`E0622`).
pub(super) fn verify_checkfree_call_chains(ctx: &mut CheckerCtx, program: &Program) {
    let has_any_checkfree = program.items.iter().any(|it| match it {
        Item::Fn(f) => !f.is_ghost && f.attrs.iter().any(|a| a.name == "verify.checkfree"),
        Item::Impl(imp) => imp
            .methods
            .iter()
            .any(|m| !m.is_ghost && m.attrs.iter().any(|a| a.name == "verify.checkfree")),
        Item::Import { .. } | Item::Macro(_) | Item::AttrDecl(_) | Item::ComptimeBlock(_)
        | Item::MacroCall { .. } | Item::TypeAlias(_) | Item::Record(_) | Item::Enum(_)
        | Item::Interface(_) | Item::ExternFn(_) | Item::Bitfield(_) | Item::Union(_)
        | Item::Const(_) => false,
    });
    if !has_any_checkfree {
        return;
    }

    prove_private_helper_ops_under_call_bounds(ctx, program);

    let index = CallableIndex::build(program);
    let n = index.callables.len();
    if n == 0 {
        return;
    }

    let mut own_failure: Vec<Option<String>> = Vec::with_capacity(n);
    let mut invoked_params: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    let mut all_calls: Vec<Vec<CallSite>> = Vec::with_capacity(n);

    for ci in &index.callables {
        let ci_pkg = program
            .file_packages
            .get(ci.body.span.file_id as usize)
            .copied()
            .unwrap_or(0);
        let in_skipped_meta_pkg = ctx.acc.skipped_pkg_ids.contains(&ci_pkg);
        // If canonical `verify_checkfree_function` (fresh or restored from fn-cache) already
        // verified `ci`'s local body check-free, or `ci` is a `@verify.checkfree` item inside a
        // SHA-256-sealed `.tautmeta`-hit dependency package (whose local + call-chain checks
        // already succeeded when sealed), trust that verdict; for non-skipped packages we still
        // run call-chain propagation below.
        let local_fail = if ctx.acc.checkfree_verified_fns.contains(&ci.fn_name)
            || (in_skipped_meta_pkg && ci.is_checkfree)
        {
            None
        } else {
            scan_block_local_failure(
                ctx,
                ci.body,
                &ci.fn_name,
                &ci.display_name,
                &ci.local_types,
            )
        };
        own_failure.push(local_fail);

        if in_skipped_meta_pkg && ci.is_checkfree {
            all_calls.push(Vec::new());
            continue;
        }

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
            file_id: ci.file_id,
            param_indices,
            shadowed_locals: BTreeSet::new(),
            local_fn_aliases: BTreeMap::new(),
            local_types: ci.local_types.clone(),
            calls: Vec::new(),
        };
        collector.visit_block(ci.body);
        all_calls.push(collector.calls);
    }

    let callable_has_self: Vec<bool> = index.callables.iter().map(|ci| ci.has_self).collect();

    // Monotone least-fixpoint propagation over (own_failure, invoked_params).
    for _ in 0..(n + 4) {
        let mut changed = false;
        for idx in 0..n {
            let mut new_fail: Option<(String, Span)> = None;
            let mut new_inv: BTreeSet<usize> = BTreeSet::new();
            for cs in &all_calls[idx] {
                eval_call_site(
                    cs,
                    &callable_has_self,
                    &own_failure,
                    &invoked_params,
                    &mut new_fail,
                    &mut new_inv,
                );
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
        let ci_pkg = program
            .file_packages
            .get(ci.body.span.file_id as usize)
            .copied()
            .unwrap_or(0);
        if ctx.acc.skipped_pkg_ids.contains(&ci_pkg) {
            continue;
        }
        let mut emitted_any = false;
        for cs in &all_calls[idx] {
            let mut site_fail: Option<(String, Span)> = None;
            let mut site_inv: BTreeSet<usize> = BTreeSet::new();
            eval_call_site(
                cs,
                &callable_has_self,
                &own_failure,
                &invoked_params,
                &mut site_fail,
                &mut site_inv,
            );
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
