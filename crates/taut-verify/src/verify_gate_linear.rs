//! `D-72` Part 1: Anti-Mint-and-Consume `@linear` Capability-Theatre Checker (`E0823`).

use crate::checker::Diagnostic;
use crate::verify_gate::{ProgramRegistry, pretty_fn_name, strip_pkg_prefix};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

pub(crate) struct LinearTheatreChecker<'a> {
    reg: &'a ProgramRegistry,
    hir: &'a VerifiedHir,
    caller_pkg: u32,
    fn_display: String,
    /// Local variable -> `(linear_type_name, mint_span)`.
    minted: BTreeMap<String, (String, Span)>,
    /// Variables whose value crosses the function return boundary.
    returned: BTreeSet<String>,
    /// Recorded local consumes of locally-minted bindings: `(var, ty, mint_span, consume_span)`.
    local_consumes: Vec<(String, String, Span, Span)>,
    /// Direct inline `Tok { ... }` passed to a consuming call/method/discard.
    inline_consumes: Vec<(String, Span)>,
}

impl<'a> LinearTheatreChecker<'a> {
    pub(crate) fn check_fn(
        reg: &'a ProgramRegistry,
        hir: &'a VerifiedHir,
        f: &FnDecl,
        canon: &str,
        diags: &mut Vec<Diagnostic>,
    ) {
        let Some(meta) = reg.fns.get(canon) else {
            return;
        };
        if meta.is_test || meta.is_gate || meta.is_std {
            return;
        }
        if reg.linear_records.is_empty() {
            return;
        }
        let mut checker = Self {
            reg,
            hir,
            caller_pkg: meta.pkg_id,
            fn_display: pretty_fn_name(canon),
            minted: BTreeMap::new(),
            returned: BTreeSet::new(),
            local_consumes: Vec::new(),
            inline_consumes: Vec::new(),
        };
        checker.walk_block(&f.body, true);

        let mut reported_vars: BTreeSet<String> = BTreeSet::new();
        for (var, ty, mint_span, consume_span) in checker.local_consumes {
            if checker.returned.contains(&var) || !reported_vars.insert(var.clone()) {
                continue;
            }
            let pretty_ty = strip_pkg_prefix(&ty);
            diags.push(Diagnostic {
                code: "E0823".into(),
                message: format!(
                    "local mint-and-consume of `@linear` type `{}` inside `{}` bypasses cross-phase typestate enforcement; mint `{}` inside a `@verify.gate` function and thread it across state transitions",
                    pretty_ty, checker.fn_display, pretty_ty
                ),
                span: consume_span,
                notes: vec![format!(
                    "`{}` was constructed via `{} {{ ... }}` at line {} and consumed in the same function without crossing a return/parameter boundary; move construction into a `@verify.gate` constructor or annotate `{}` with `@verify.gate`",
                    var, pretty_ty, mint_span.line, checker.fn_display
                )],
                counterexample: BTreeMap::new(),
            });
        }
        for (ty, span) in checker.inline_consumes {
            let pretty_ty = strip_pkg_prefix(&ty);
            diags.push(Diagnostic {
                code: "E0823".into(),
                message: format!(
                    "local mint-and-consume of `@linear` type `{}` inside `{}` bypasses cross-phase typestate enforcement; mint `{}` inside a `@verify.gate` function and thread it across state transitions",
                    pretty_ty, checker.fn_display, pretty_ty
                ),
                span,
                notes: vec![format!(
                    "`{} {{ ... }}` was constructed and immediately consumed in `{}` without crossing a return/parameter boundary",
                    pretty_ty, checker.fn_display
                )],
                counterexample: BTreeMap::new(),
            });
        }
    }

    fn minted_info_of_expr(&self, expr: &Expr) -> Option<(String, Span)> {
        match &expr.kind {
            ExprKind::RecordLit { name, .. } if self.reg.is_linear_record(name) => {
                Some((name.clone(), expr.span))
            }
            ExprKind::Ident(v) => self.minted.get(v).cloned(),
            ExprKind::Block(b) => b.tail.as_deref().and_then(|t| self.minted_info_of_expr(t)),
            ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                b.tail.as_deref().and_then(|t| self.minted_info_of_expr(t))
            }
            ExprKind::Call { callee, args } if self.reg.is_enum_variant_callee(callee) => {
                args.iter().find_map(|a| self.minted_info_of_expr(&a.value))
            }
            ExprKind::Tuple(es) => es.iter().find_map(|e| self.minted_info_of_expr(e)),
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => then_block
                .tail
                .as_deref()
                .and_then(|t| self.minted_info_of_expr(t))
                .or_else(|| {
                    else_branch
                        .as_deref()
                        .and_then(|e| self.minted_info_of_expr(e))
                }),
            ExprKind::Match { arms, .. } => arms
                .iter()
                .find_map(|a| self.minted_info_of_expr(&a.body)),
            _ => None,
        }
    }

    fn mark_returned_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Ident(v) => {
                if self.minted.contains_key(v) {
                    self.returned.insert(v.clone());
                }
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.mark_returned_expr(e);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    self.mark_returned_expr(fe);
                }
            }
            ExprKind::Call { callee, args } if self.reg.is_enum_variant_callee(callee) => {
                for a in args {
                    self.mark_returned_expr(&a.value);
                }
            }
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                if let Some(t) = &then_block.tail {
                    self.mark_returned_expr(t);
                }
                if let Some(eb) = else_branch {
                    self.mark_returned_expr(eb);
                }
            }
            ExprKind::Match { arms, .. } => {
                for arm in arms {
                    self.mark_returned_expr(&arm.body);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                if let Some(t) = &b.tail {
                    self.mark_returned_expr(t);
                }
            }
            _ => {}
        }
    }

    fn record_consume(&mut self, expr: &Expr, consume_span: Span) {
        match &expr.kind {
            ExprKind::Ident(v) => {
                if let Some((ty, mspan)) = self.minted.get(v).cloned() {
                    self.local_consumes.push((v.clone(), ty, mspan, consume_span));
                }
            }
            ExprKind::RecordLit { name, .. } if self.reg.is_linear_record(name) => {
                self.inline_consumes.push((name.clone(), expr.span));
            }
            _ => {}
        }
    }

    fn walk_block(&mut self, blk: &Block, is_return_pos: bool) {
        for stmt in &blk.stmts {
            self.walk_stmt(stmt);
        }
        if let Some(tail) = &blk.tail {
            self.walk_expr(tail, is_return_pos);
            if is_return_pos {
                self.mark_returned_expr(tail);
            }
        }
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.walk_expr(value, false);
                if let Some(info) = self.minted_info_of_expr(value) {
                    self.minted.insert(name.clone(), info);
                } else {
                    self.minted.remove(name);
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.walk_expr(value, false);
                if let ExprKind::Tuple(es) = &value.kind {
                    for (n, e) in names.iter().zip(es.iter()) {
                        if let Some(info) = self.minted_info_of_expr(e) {
                            self.minted.insert(n.clone(), info);
                        } else {
                            self.minted.remove(n);
                        }
                    }
                } else if let Some(info) = self.minted_info_of_expr(value) {
                    for n in names {
                        self.minted.insert(n.clone(), info.clone());
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                self.walk_expr(value, false);
                if let ExprKind::Ident(v) = &target.kind {
                    if let Some(info) = self.minted_info_of_expr(value) {
                        self.minted.insert(v.clone(), info);
                    } else {
                        self.minted.remove(v);
                    }
                } else {
                    self.walk_expr(target, false);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.walk_expr(v, true);
                    self.mark_returned_expr(v);
                }
            }
            Stmt::Assert { cond, .. } => {
                self.walk_expr(cond, false);
            }
            Stmt::While { cond, body, .. } => {
                self.walk_expr(cond, false);
                self.walk_block(body, false);
            }
            Stmt::For { iter, step, body, .. } => {
                self.walk_expr(iter, false);
                if let Some(st) = step {
                    self.walk_expr(st, false);
                }
                self.walk_block(body, false);
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                self.walk_block(body, false);
            }
            Stmt::Ghost { body, .. } => {
                // Ghost linear tokens (`@linear ghost record`) also enforce anti-theatre.
                self.walk_block(body, false);
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    self.walk_expr(v, false);
                }
            }
            Stmt::Continue { .. } => {}
            Stmt::Expr {
                expr,
                is_discard,
                span,
            } => {
                self.walk_expr(expr, false);
                if *is_discard {
                    self.record_consume(expr, *span);
                }
            }
        }
    }

    fn bind_pattern_minted(&mut self, pat: &Pattern, info: &(String, Span)) {
        match pat {
            Pattern::Ident(n, _) => {
                self.minted.insert(n.clone(), info.clone());
            }
            Pattern::Variant {
                binding: Some(b), ..
            } => {
                self.minted.insert(b.clone(), info.clone());
            }
            Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
                for p in patterns {
                    self.bind_pattern_minted(p, info);
                }
            }
            Pattern::Bind { name, pat: inner, .. } => {
                self.minted.insert(name.clone(), info.clone());
                self.bind_pattern_minted(inner, info);
            }
            _ => {}
        }
    }

    fn walk_expr(&mut self, expr: &Expr, is_return_pos: bool) {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                let is_enum_ctor = self.reg.is_enum_variant_callee(callee);
                let resolved_target = self
                    .reg
                    .resolve_call_target(expr, callee, self.hir, self.caller_pkg);
                let fn_meta = resolved_target
                    .as_deref()
                    .and_then(|c| self.reg.fns.get(c));

                if let ExprKind::Field { target, .. } = &callee.kind {
                    self.walk_expr(target, false);
                } else {
                    self.walk_expr(callee, false);
                }
                for a in args {
                    self.walk_expr(&a.value, false);
                }

                if is_enum_ctor {
                    return;
                }

                let is_borrow_fn = fn_meta.is_some_and(|m| m.is_borrow_fn);
                let mut arg_param_offset = 0usize;
                if let ExprKind::Field { target: recv, field } = &callee.kind {
                    let is_instance_method = self
                        .hir
                        .method_calls
                        .get(&expr.id)
                        .map(|mc| mc.has_self)
                        .or_else(|| fn_meta.map(|m| m.has_self))
                        .unwrap_or_else(|| self.minted_info_of_expr(recv).is_some());
                    if is_instance_method {
                        arg_param_offset = 1;
                        let recv_is_borrow = is_borrow_fn
                            || fn_meta.is_some_and(|m| m.self_is_inout)
                            || self
                                .minted_info_of_expr(recv)
                                .and_then(|(ty, _)| {
                                    self.reg
                                        .by_type_method
                                        .get(&(ty.clone(), field.clone()))
                                        .or_else(|| {
                                            self.reg.by_type_method.get(&(
                                                strip_pkg_prefix(&ty).to_string(),
                                                field.clone(),
                                            ))
                                        })
                                })
                                .and_then(|c| self.reg.fns.get(c))
                                .is_some_and(|m| m.self_is_inout || m.is_borrow_fn);
                        if !recv_is_borrow {
                            self.record_consume(recv, expr.span);
                        }
                    }
                }

                if !is_borrow_fn {
                    for (i, a) in args.iter().enumerate() {
                        let p_idx = i + arg_param_offset;
                        let param_inout = fn_meta
                            .and_then(|m| m.param_is_inout.get(p_idx).copied())
                            .unwrap_or(false);
                        if !param_inout {
                            self.record_consume(&a.value, expr.span);
                        }
                    }
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.walk_expr(left, false);
                self.walk_expr(right, false);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Await(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => {
                self.walk_expr(inner, false);
            }
            ExprKind::Index { target, index } => {
                self.walk_expr(target, false);
                self.walk_expr(index, false);
            }
            ExprKind::Range { start, end } => {
                self.walk_expr(start, false);
                self.walk_expr(end, false);
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.walk_expr(e, false);
                }
            }
            ExprKind::ArrayRepeat { value, .. } => {
                self.walk_expr(value, false);
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    self.walk_expr(fe, false);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.walk_expr(base, false);
                for (_, fe) in fields {
                    self.walk_expr(fe, false);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.walk_expr(cond, false);
                self.walk_block(then_block, is_return_pos);
                if let Some(eb) = else_branch {
                    self.walk_expr(eb, is_return_pos);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.walk_expr(scrutinee, false);
                let scrut_info = self.minted_info_of_expr(scrutinee);
                for arm in arms {
                    let saved = self.minted.clone();
                    if let Some(info) = &scrut_info {
                        for p in &arm.patterns {
                            self.bind_pattern_minted(p, info);
                        }
                    }
                    if let Some(g) = &arm.guard {
                        self.walk_expr(g, false);
                    }
                    self.walk_expr(&arm.body, is_return_pos);
                    if is_return_pos {
                        self.mark_returned_expr(&arm.body);
                    }
                    self.minted = saved;
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                self.walk_block(b, is_return_pos);
            }
            ExprKind::Lambda { body, .. } => {
                self.walk_expr(body, false);
            }
            _ => {}
        }
    }
}
