//! `D-72` Part 1: Anti-Mint-and-Consume `@linear` Capability-Theatre Checker (`E0823`).
//!
//! Enforces three interlocking invariants against `@linear` capability forgery (`DEF-131`):
//! 1. **Intraprocedural Anti-Mint-and-Consume**: Non-`@verify.gate`, non-`@test` functions cannot
//!    directly construct `Tok { ... }` and consume it locally in the same function.
//! 2. **Gate-Governed `@linear` Exclusivity**: Once any `@verify.gate` function in a package
//!    constructs `@linear record T { ... }`, bare `T { ... }` literals are forbidden in all
//!    non-`@verify.gate` functions/methods of that package unless the function receives a
//!    prerequisite `@linear` parameter (typestate transition).
//! 3. **N-Hop Interprocedural Unauthenticated Mint-Helper Detection**: Detects non-`@verify.gate`,
//!    non-`pub-impl` helper functions (with no `@linear` parameters and no `@verify.gate` calls)
//!    that construct and return a `@linear` value (directly or transitively) and flags any
//!    non-gate caller that invokes the helper and consumes the returned token locally (`E0823`).

use crate::checker::Diagnostic;
use crate::verify_gate::{
    ProgramRegistry, impl_target_name, pretty_fn_name, short_type_stem, strip_pkg_prefix,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

#[derive(Debug, Clone)]
enum MintedOrigin {
    DirectLit,
    HelperCall(String),
}

fn type_contains_linear(ty: &TypeExpr, reg: &ProgramRegistry, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if reg.is_linear_record(name) {
                return true;
            }
            if args.is_empty() {
                let stem = short_type_stem(name);
                if let Some(base) = reg.type_aliases.get(name).or_else(|| reg.type_aliases.get(stem)) {
                    return type_contains_linear(base, reg, depth + 1);
                }
            }
            args.iter().any(|a| type_contains_linear(a, reg, depth + 1))
        }
        TypeExpr::Tuple(ts, _) => ts.iter().any(|t| type_contains_linear(t, reg, depth + 1)),
        TypeExpr::Array { elem, .. } => type_contains_linear(elem, reg, depth + 1),
        _ => false,
    }
}

pub(crate) fn fn_has_linear_param(
    f: &FnDecl,
    owner_ty: Option<&str>,
    reg: &ProgramRegistry,
) -> bool {
    for p in &f.params {
        if p.name == "self" {
            if let Some(ot) = owner_ty
                && reg.is_linear_record(ot)
            {
                return true;
            }
        } else if type_contains_linear(&p.ty, reg, 0) {
            return true;
        }
    }
    false
}

fn collect_block_linear_lits(blk: &Block, reg: &ProgramRegistry, out: &mut Vec<(String, Span)>) {
    struct LinearLitCollector<'a> {
        reg: &'a ProgramRegistry,
        out: &'a mut Vec<(String, Span)>,
    }
    impl<'ast> AstVisitor<'ast> for LinearLitCollector<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, step, body, .. } => {
                    self.visit_expr(iter);
                    if let Some(st) = step {
                        self.visit_expr(st);
                    }
                    self.visit_block(body);
                }
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                _ => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if let ExprKind::RecordLit { name, .. } = &expr.kind
                && self.reg.is_linear_record(name)
            {
                self.out.push((name.clone(), expr.span));
            }
            walk_expr(self, expr);
        }
    }
    LinearLitCollector { reg, out }.visit_block(blk);
}

pub(crate) fn block_mints_any_linear(blk: &Block, reg: &ProgramRegistry) -> bool {
    if reg.linear_records.is_empty() {
        return false;
    }
    let mut lits = Vec::new();
    collect_block_linear_lits(blk, reg, &mut lits);
    !lits.is_empty()
}

pub(crate) fn collect_gate_minted_linear_types(program: &Program, reg: &mut ProgramRegistry) {
    if reg.linear_records.is_empty() {
        return;
    }
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let Some(meta) = reg.fns.get(&f.name).cloned() else {
                    continue;
                };
                if !meta.is_gate || meta.is_test {
                    continue;
                }
                let mut lits = Vec::new();
                collect_block_linear_lits(&f.body, reg, &mut lits);
                for (ty, _) in lits {
                    reg.gate_minted_linear_types
                        .entry((meta.pkg_id, short_type_stem(&ty).to_string()))
                        .or_default()
                        .insert(pretty_fn_name(&f.name));
                }
            }
            Item::Impl(imp) => {
                let target_name = impl_target_name(&imp.target_ty);
                for m in &imp.methods {
                    let canon = format!("__m__{}__{}", target_name, m.name);
                    let Some(meta) = reg.fns.get(&canon).cloned() else {
                        continue;
                    };
                    if !meta.is_gate || meta.is_test {
                        continue;
                    }
                    let mut lits = Vec::new();
                    collect_block_linear_lits(&m.body, reg, &mut lits);
                    for (ty, _) in lits {
                        reg.gate_minted_linear_types
                            .entry((meta.pkg_id, short_type_stem(&ty).to_string()))
                            .or_default()
                            .insert(pretty_fn_name(&canon));
                    }
                }
            }
            _ => {}
        }
    }
}

fn block_calls_any_gate(
    blk: &Block,
    reg: &ProgramRegistry,
    hir: &VerifiedHir,
    caller_pkg: u32,
) -> bool {
    struct GateCallFinder<'a> {
        reg: &'a ProgramRegistry,
        hir: &'a VerifiedHir,
        caller_pkg: u32,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for GateCallFinder<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.found {
                return;
            }
            match stmt {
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
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                Stmt::Ghost { .. } | Stmt::Continue { .. } => {}
                _ => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            if let ExprKind::Call { callee, .. } = &expr.kind
                && let Some(canon) =
                    self.reg.resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                && self.reg.fns.get(&canon).is_some_and(|m| m.is_gate)
            {
                self.found = true;
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut v = GateCallFinder { reg, hir, caller_pkg, found: false };
    v.visit_block(blk);
    v.found
}

fn minted_return_of_expr(
    expr: &Expr,
    locals: &BTreeMap<String, (String, Span)>,
    reg: &ProgramRegistry,
    hir: &VerifiedHir,
    caller_pkg: u32,
) -> Option<(String, Span)> {
    match &expr.kind {
        ExprKind::RecordLit { name, .. } if reg.is_linear_record(name) => {
            Some((name.clone(), expr.span))
        }
        ExprKind::Ident(v) => locals.get(v).cloned(),
        ExprKind::Try(inner) => minted_return_of_expr(inner, locals, reg, hir, caller_pkg),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            let mut sub = locals.clone();
            find_block_returned_mint(b, &mut sub, reg, hir, caller_pkg, true)
        }
        ExprKind::Call { callee, args } => {
            if reg.is_enum_variant_callee(callee) {
                return args
                    .iter()
                    .find_map(|a| minted_return_of_expr(&a.value, locals, reg, hir, caller_pkg));
            }
            if let Some(target) = reg.resolve_call_target(expr, callee, hir, caller_pkg)
                && let Some((ty, _)) = reg.unauth_mint_helpers.get(&target)
            {
                return Some((ty.clone(), expr.span));
            }
            None
        }
        ExprKind::Tuple(es) => es
            .iter()
            .find_map(|e| minted_return_of_expr(e, locals, reg, hir, caller_pkg)),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            let mut ts = locals.clone();
            find_block_returned_mint(then_block, &mut ts, reg, hir, caller_pkg, true).or_else(|| {
                else_branch
                    .as_deref()
                    .and_then(|eb| minted_return_of_expr(eb, locals, reg, hir, caller_pkg))
            })
        }
        ExprKind::Match { arms, .. } => arms
            .iter()
            .find_map(|a| minted_return_of_expr(&a.body, locals, reg, hir, caller_pkg)),
        _ => None,
    }
}

fn find_block_returned_mint(
    blk: &Block,
    locals: &mut BTreeMap<String, (String, Span)>,
    reg: &ProgramRegistry,
    hir: &VerifiedHir,
    caller_pkg: u32,
    is_return_pos: bool,
) -> Option<(String, Span)> {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                if let Some(info) = minted_return_of_expr(value, locals, reg, hir, caller_pkg) {
                    locals.insert(name.clone(), info);
                } else {
                    locals.remove(name);
                }
            }
            Stmt::Assign { target, value, .. } => {
                if let ExprKind::Ident(v) = &target.kind {
                    if let Some(info) = minted_return_of_expr(value, locals, reg, hir, caller_pkg) {
                        locals.insert(v.clone(), info);
                    } else {
                        locals.remove(v);
                    }
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if let Some(info) = minted_return_of_expr(v, locals, reg, hir, caller_pkg) {
                    return Some(info);
                }
            }
            Stmt::Expr { expr, .. } => {
                if let ExprKind::If {
                    then_block,
                    else_branch,
                    ..
                } = &expr.kind
                {
                    let mut ts = locals.clone();
                    if let Some(info) =
                        find_block_returned_mint(then_block, &mut ts, reg, hir, caller_pkg, false)
                    {
                        return Some(info);
                    }
                    if let Some(eb) = else_branch
                        && let ExprKind::Block(eb_blk) = &eb.kind
                    {
                        let mut es = locals.clone();
                        if let Some(info) =
                            find_block_returned_mint(eb_blk, &mut es, reg, hir, caller_pkg, false)
                        {
                            return Some(info);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if is_return_pos
        && let Some(tail) = &blk.tail
    {
        return minted_return_of_expr(tail, locals, reg, hir, caller_pkg);
    }
    None
}

/// Fixed-point N-hop discovery of unauthenticated non-`@verify.gate` minting helpers (`DEF-131`).
pub(crate) fn collect_unauth_mint_helpers(
    program: &Program,
    hir: &VerifiedHir,
    reg: &mut ProgramRegistry,
) {
    if reg.linear_records.is_empty() {
        return;
    }
    let mut candidates: Vec<(&FnDecl, String, u32)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if let Some(meta) = reg.fns.get(&f.name)
                    && !meta.is_gate
                    && !meta.is_test
                    && !meta.is_std
                    && !meta.has_linear_param
                    && !block_calls_any_gate(&f.body, reg, hir, meta.pkg_id)
                {
                    candidates.push((f, f.name.clone(), meta.pkg_id));
                }
            }
            Item::Impl(imp) => {
                let target_name = impl_target_name(&imp.target_ty);
                for m in &imp.methods {
                    let canon = format!("__m__{}__{}", target_name, m.name);
                    if let Some(meta) = reg.fns.get(&canon)
                        && !meta.is_gate
                        && !meta.is_test
                        && !meta.is_std
                        && !meta.has_linear_param
                        // Canonical `pub` associated OOP constructors on `impl T` remain permitted
                        // for non-gate-governed RAII handles (`OpenChannel.open`, `Mem.alloc`, etc.);
                        // gate-governed types are already strictly locked by Rule 2A even inside `impl T`.
                        && !meta.is_pub
                        && !block_calls_any_gate(&m.body, reg, hir, meta.pkg_id)
                    {
                        candidates.push((m, canon, meta.pkg_id));
                    }
                }
            }
            _ => {}
        }
    }

    for _ in 0..16 {
        let mut newly_found: Vec<(String, (String, Span))> = Vec::new();
        for &(f, ref canon, pkg_id) in &candidates {
            if reg.unauth_mint_helpers.contains_key(canon) {
                continue;
            }
            let mut locals = BTreeMap::new();
            if let Some(info) =
                find_block_returned_mint(&f.body, &mut locals, reg, hir, pkg_id, true)
            {
                newly_found.push((canon.clone(), info));
            }
        }
        if newly_found.is_empty() {
            break;
        }
        for (c, info) in newly_found {
            reg.unauth_mint_helpers.insert(c, info);
        }
    }
}

pub(crate) struct LinearTheatreChecker<'a> {
    reg: &'a ProgramRegistry,
    hir: &'a VerifiedHir,
    caller_pkg: u32,
    has_linear_param: bool,
    fn_display: String,
    /// Local variable -> `(linear_type_name, mint_span, origin)`.
    minted: BTreeMap<String, (String, Span, MintedOrigin)>,
    /// Variables whose value crosses the function return boundary.
    returned: BTreeSet<String>,
    /// Forbidden bare `T { ... }` of a gate-governed `@linear` type outside `@verify.gate`.
    forbidden_gate_lits: Vec<(String, Span, BTreeSet<String>)>,
    /// Recorded local consumes of locally-minted bindings: `(var, ty, mint_span, origin, consume_span)`.
    local_consumes: Vec<(String, String, Span, MintedOrigin, Span)>,
    /// Direct inline `Tok { ... }` or `fake_mint()` passed to a consuming call/method/discard.
    inline_consumes: Vec<(String, Span, MintedOrigin, Span)>,
    in_return_pos: bool,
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
            has_linear_param: meta.has_linear_param,
            fn_display: pretty_fn_name(canon),
            minted: BTreeMap::new(),
            returned: BTreeSet::new(),
            forbidden_gate_lits: Vec::new(),
            local_consumes: Vec::new(),
            inline_consumes: Vec::new(),
            in_return_pos: true,
        };
        checker.visit_block(&f.body);

        let mut reported_lit_spans: BTreeSet<(usize, usize)> = BTreeSet::new();
        for (ty, span, gates) in checker.forbidden_gate_lits {
            if !reported_lit_spans.insert((span.start, span.end)) {
                continue;
            }
            let pretty_ty = strip_pkg_prefix(&ty);
            let gate_list: Vec<&str> = gates.iter().map(|s| s.as_str()).collect();
            diags.push(Diagnostic {
                code: "E0823".into(),
                message: format!(
                    "cannot construct gate-governed `@linear` type `{}` outside `@verify.gate` in `{}`",
                    pretty_ty, checker.fn_display
                ),
                span,
                notes: vec![format!(
                    "`{}` is minted by `@verify.gate` function(s) `{}`; construct it only inside a `@verify.gate` function or a typestate transition consuming an existing `@linear` capability",
                    pretty_ty,
                    gate_list.join("`, `")
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }

        let mut reported_vars: BTreeSet<String> = BTreeSet::new();
        for (var, ty, mint_span, origin, consume_span) in checker.local_consumes {
            if checker.returned.contains(&var)
                || reported_lit_spans.contains(&(mint_span.start, mint_span.end))
                || !reported_vars.insert(var.clone())
            {
                continue;
            }
            let pretty_ty = strip_pkg_prefix(&ty);
            let note = match origin {
                MintedOrigin::DirectLit => format!(
                    "`{}` was constructed via `{} {{ ... }}` at line {} and consumed in the same function without crossing a return/parameter boundary; move construction into a `@verify.gate` constructor or annotate `{}` with `@verify.gate`",
                    var, pretty_ty, mint_span.line, checker.fn_display
                ),
                MintedOrigin::HelperCall(helper) => format!(
                    "`{}` was obtained from unauthenticated non-`@verify.gate` minting helper `{}` at line {} and consumed in the same function; annotate `{}` with `@verify.gate` (or use a `pub` constructor on `impl {}`)",
                    var, helper, mint_span.line, helper, pretty_ty
                ),
            };
            diags.push(Diagnostic {
                code: "E0823".into(),
                message: format!(
                    "local mint-and-consume of `@linear` type `{}` inside `{}` bypasses cross-phase typestate enforcement; mint `{}` inside a `@verify.gate` function and thread it across state transitions",
                    pretty_ty, checker.fn_display, pretty_ty
                ),
                span: consume_span,
                notes: vec![note],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        for (ty, mint_span, origin, consume_span) in checker.inline_consumes {
            if reported_lit_spans.contains(&(mint_span.start, mint_span.end)) {
                continue;
            }
            let pretty_ty = strip_pkg_prefix(&ty);
            let note = match origin {
                MintedOrigin::DirectLit => format!(
                    "`{} {{ ... }}` was constructed and immediately consumed in `{}` without crossing a return/parameter boundary",
                    pretty_ty, checker.fn_display
                ),
                MintedOrigin::HelperCall(helper) => format!(
                    "`{}(...)` is an unauthenticated non-`@verify.gate` minting helper whose returned `{}` was immediately consumed in `{}`; annotate `{}` with `@verify.gate`",
                    helper, pretty_ty, checker.fn_display, helper
                ),
            };
            diags.push(Diagnostic {
                code: "E0823".into(),
                message: format!(
                    "local mint-and-consume of `@linear` type `{}` inside `{}` bypasses cross-phase typestate enforcement; mint `{}` inside a `@verify.gate` function and thread it across state transitions",
                    pretty_ty, checker.fn_display, pretty_ty
                ),
                span: consume_span,
                notes: vec![note],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    fn minted_info_of_expr(&self, expr: &Expr) -> Option<(String, Span, MintedOrigin)> {
        match &expr.kind {
            ExprKind::RecordLit { name, .. } if self.reg.is_linear_record(name) => {
                Some((name.clone(), expr.span, MintedOrigin::DirectLit))
            }
            ExprKind::Ident(v) => self.minted.get(v).cloned(),
            ExprKind::Try(inner) => self.minted_info_of_expr(inner),
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                b.tail.as_deref().and_then(|t| self.minted_info_of_expr(t))
            }
            ExprKind::Call { callee, args } => {
                if self.reg.is_enum_variant_callee(callee) {
                    return args.iter().find_map(|a| self.minted_info_of_expr(&a.value));
                }
                if let Some(target) =
                    self.reg
                        .resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                    && let Some((ty, _)) = self.reg.unauth_mint_helpers.get(&target)
                {
                    return Some((
                        ty.clone(),
                        expr.span,
                        MintedOrigin::HelperCall(pretty_fn_name(&target)),
                    ));
                }
                None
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
                if let Some((ty, mspan, origin)) = self.minted.get(v).cloned() {
                    self.local_consumes
                        .push((v.clone(), ty, mspan, origin, consume_span));
                }
            }
            _ => {
                if let Some((ty, mspan, origin)) = self.minted_info_of_expr(expr) {
                    self.inline_consumes.push((ty, mspan, origin, consume_span));
                }
            }
        }
    }

    fn bind_pattern_minted(&mut self, pat: &Pattern, info: &(String, Span, MintedOrigin)) {
        match pat {
            Pattern::Ident(n, _) => {
                self.minted.insert(n.clone(), info.clone());
            }
            Pattern::Variant { binding: Some(b), .. } => {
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

    fn visit_block_pos(&mut self, blk: &Block, is_return_pos: bool) {
        let prev = self.in_return_pos;
        self.in_return_pos = is_return_pos;
        self.visit_block(blk);
        self.in_return_pos = prev;
    }

    fn visit_expr_pos(&mut self, expr: &Expr, is_return_pos: bool) {
        let prev = self.in_return_pos;
        self.in_return_pos = is_return_pos;
        self.visit_expr(expr);
        self.in_return_pos = prev;
    }
}

impl<'ast> AstVisitor<'ast> for LinearTheatreChecker<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        let is_ret = self.in_return_pos;
        self.in_return_pos = false;
        for stmt in &blk.stmts {
            self.visit_stmt(stmt);
        }
        if let Some(tail) = &blk.tail {
            self.visit_expr_pos(tail, is_ret);
            if is_ret {
                self.mark_returned_expr(tail);
            }
        }
        self.in_return_pos = is_ret;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr_pos(value, false);
                if let Some(info) = self.minted_info_of_expr(value) {
                    self.minted.insert(name.clone(), info);
                } else {
                    self.minted.remove(name);
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr_pos(value, false);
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
            Stmt::LetRecord { fields, value, span, .. } => {
                self.visit_expr_pos(value, false);
                // Destructuring a locally minted `@linear` record counts as local consumption
                // for D-72 anti-mint-and-consume (`E0823`) enforcement!
                self.record_consume(value, *span);
                for (_, bname, _) in fields {
                    if bname != "_" {
                        self.minted.remove(bname);
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                self.visit_expr_pos(value, false);
                if let ExprKind::Ident(v) = &target.kind {
                    if let Some(info) = self.minted_info_of_expr(value) {
                        self.minted.insert(v.clone(), info);
                    } else {
                        self.minted.remove(v);
                    }
                } else {
                    self.visit_expr_pos(target, false);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.visit_expr_pos(v, true);
                    self.mark_returned_expr(v);
                }
            }
            Stmt::Assert { cond, .. } => self.visit_expr_pos(cond, false),
            Stmt::While { cond, body, .. } => {
                self.visit_expr_pos(cond, false);
                self.visit_block_pos(body, false);
            }
            Stmt::For { iter, step, body, .. } => {
                self.visit_expr_pos(iter, false);
                if let Some(st) = step {
                    self.visit_expr_pos(st, false);
                }
                self.visit_block_pos(body, false);
            }
            Stmt::Expr { expr, is_discard, span } => {
                self.visit_expr_pos(expr, false);
                if *is_discard {
                    self.record_consume(expr, *span);
                }
            }
            _ => {
                let prev = self.in_return_pos;
                self.in_return_pos = false;
                walk_stmt(self, stmt);
                self.in_return_pos = prev;
            }
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        let is_return_pos = self.in_return_pos;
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
                    self.visit_expr_pos(target, false);
                } else {
                    self.visit_expr_pos(callee, false);
                }
                for a in args {
                    self.visit_expr_pos(&a.value, false);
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
                                .and_then(|(ty, _, _)| {
                                    self.reg
                                        .by_type_method
                                        .get(&(ty.clone(), field.clone()))
                                        .or_else(|| {
                                            self.reg.by_type_method.get(&(
                                                short_type_stem(&ty).to_string(),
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
            ExprKind::RecordLit { name, fields, .. } => {
                if !self.has_linear_param
                    && self.reg.is_linear_record(name)
                    && let Some(gates) = self.reg.gate_minters_for(name, self.caller_pkg)
                {
                    self.forbidden_gate_lits
                        .push((name.clone(), expr.span, gates.clone()));
                }
                for (_, fe) in fields {
                    self.visit_expr_pos(fe, false);
                }
            }
            ExprKind::If { cond, then_block, else_branch } => {
                self.visit_expr_pos(cond, false);
                self.visit_block_pos(then_block, is_return_pos);
                if let Some(eb) = else_branch {
                    self.visit_expr_pos(eb, is_return_pos);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr_pos(scrutinee, false);
                let scrut_info = self.minted_info_of_expr(scrutinee);
                for arm in arms {
                    let saved = self.minted.clone();
                    if let Some(info) = &scrut_info {
                        for p in &arm.patterns {
                            self.bind_pattern_minted(p, info);
                        }
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr_pos(g, false);
                    }
                    self.visit_expr_pos(&arm.body, is_return_pos);
                    if is_return_pos {
                        self.mark_returned_expr(&arm.body);
                    }
                    self.minted = saved;
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                self.visit_block_pos(b, is_return_pos);
            }
            _ => {
                self.in_return_pos = false;
                walk_expr(self, expr);
                self.in_return_pos = is_return_pos;
            }
        }
    }
}
