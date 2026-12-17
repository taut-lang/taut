//! Centralized IDE/LSP AST queries & exhaustive compile-time enum coverage auditor (`ide_ast.rs`).
//!
//! Keeps all `ExprKind` / `Stmt` / `Pattern` traversals for IDE features (selection ranges,
//! inlay hints, record-literal field jumps, local-binding fallback, `@ffi.c_src` links)
//! inside `taut-syntax` so downstream crates (`taut-cli`) stay free of duplicated AST matching.
//!
//! Zero `_ =>` wildcards in the coverage audit functions (`#![deny(unreachable_patterns)]`):
//! adding ANY new variant to `Item`, `Stmt`, `ExprKind`, `Pattern`, `ForBinding`, `TypeExpr`,
//! or `ScalarKind` fails to compile right here until IDE handling is updated!

#![deny(unreachable_patterns)]

use crate::ast::*;
use crate::lang_inventory::{BUILTIN_TYPES, scalar_kind_canonical_name};
use crate::layout::ScalarKind;
use crate::span::Span;
use std::collections::BTreeMap;

// =========================================================================
// 1. Exhaustive Compile-Time IDE Completeness Gate (Zero Wildcards)
// =========================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IdeCoverage {
    pub nav_def_hover: bool,
    pub inlay_hints: bool,
    pub symbols_or_folding: bool,
    pub selection_range: bool,
}

impl IdeCoverage {
    pub const FULL: Self = Self {
        nav_def_hover: true,
        inlay_hints: true,
        symbols_or_folding: true,
        selection_range: true,
    };
}

/// Exhaustive audit of every top-level `Item` variant across all LSP subsystems.
pub fn audit_item_ide_coverage(item: &Item) -> IdeCoverage {
    match item {
        Item::Import { .. }
        | Item::Macro(_)
        | Item::AttrDecl(_)
        | Item::ComptimeBlock(_)
        | Item::MacroCall { .. }
        | Item::TypeAlias(_)
        | Item::Record(_)
        | Item::Enum(_)
        | Item::Interface(_)
        | Item::Impl(_)
        | Item::Fn(_)
        | Item::ExternFn(_)
        | Item::Bitfield(_)
        | Item::Union(_)
        | Item::Const(_) => IdeCoverage::FULL,
    }
}

/// Exhaustive audit of every `Stmt` variant across LSP hints, resolution, and selection ranges.
pub fn audit_stmt_ide_coverage(stmt: &Stmt) -> IdeCoverage {
    match stmt {
        Stmt::Let { .. }
        | Stmt::LetTuple { .. }
        | Stmt::LetRecord { .. }
        | Stmt::Assign { .. }
        | Stmt::Return { .. }
        | Stmt::Assert { .. }
       
        | Stmt::Phase { .. }
        | Stmt::While { .. }
        | Stmt::For { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::Defer { .. }
        | Stmt::Ghost { .. }
        | Stmt::Expr { .. } => IdeCoverage::FULL,
    }
}

/// Exhaustive audit of every `ExprKind` variant across LSP hints, resolution, and selection ranges.
pub fn audit_expr_ide_coverage(kind: &ExprKind) -> IdeCoverage {
    match kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::Binary { .. }
        | ExprKind::Unary { .. }
        | ExprKind::Call { .. }
        | ExprKind::GenericInst { .. }
        | ExprKind::Field { .. }
        | ExprKind::TupleIndex { .. }
        | ExprKind::Index { .. }
        | ExprKind::Try(_)
        | ExprKind::Range { .. }
        | ExprKind::Lambda { .. }
        | ExprKind::RecordLit { .. }
        | ExprKind::RecordUpdate { .. }
        | ExprKind::Tuple(_)
        | ExprKind::List(_)
        | ExprKind::ArrayRepeat { .. }
        | ExprKind::Cast { .. }
        | ExprKind::TryCast { .. }
        | ExprKind::Unsafe(_)
        | ExprKind::Wrapping(_)
        | ExprKind::Comptime(_)
        | ExprKind::ComptimeIf { .. }
        | ExprKind::ComptimeFor { .. }
        | ExprKind::MacroCall { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_)
        | ExprKind::If { .. }
        | ExprKind::Match { .. }
        | ExprKind::MatchPred { .. }
        | ExprKind::Block(_)
        | ExprKind::Await(_)
        | ExprKind::Old(_)
        | ExprKind::Quantifier { .. }
        | ExprKind::UnitValue { .. } => IdeCoverage::FULL,
    }
}

/// Exhaustive audit of every `Pattern` variant across LSP resolution.
pub fn audit_pattern_ide_coverage(pat: &Pattern) -> IdeCoverage {
    match pat {
        Pattern::Wildcard(_)
        | Pattern::Int(_, _)
        | Pattern::Bool(_, _)
        | Pattern::Str(_, _)
        | Pattern::Ident(_, _)
        | Pattern::Variant { .. }
        | Pattern::VariantMulti { .. }
        | Pattern::Tuple(_, _)
        | Pattern::Record { .. }
        | Pattern::Range { .. }
        | Pattern::ConstRange { .. }
        | Pattern::Bind { .. } => IdeCoverage::FULL,
    }
}

/// Exhaustive audit of every `ForBinding` variant.
pub fn audit_for_binding_ide_coverage(b: &ForBinding) -> IdeCoverage {
    match b {
        ForBinding::Ident(_) | ForBinding::Tuple(_) => IdeCoverage::FULL,
    }
}

/// Exhaustive audit of every `TypeExpr` variant.
pub fn audit_type_expr_ide_coverage(t: &TypeExpr) -> IdeCoverage {
    match t {
        TypeExpr::Named { .. }
        | TypeExpr::Dyn { .. }
        | TypeExpr::Tuple(_, _)
        | TypeExpr::Fn { .. }
        | TypeExpr::Array { .. } => IdeCoverage::FULL,
    }
}

/// Exhaustive audit of every `ScalarKind` variant against `lang_inventory::BUILTIN_TYPES`.
pub fn audit_scalar_kind_in_inventory(sk: ScalarKind) -> bool {
    let name = scalar_kind_canonical_name(sk);
    BUILTIN_TYPES.contains(&name)
}

// =========================================================================
// 2. AST Selection Ranges (`textDocument/selectionRange`) & Attribute Links
// =========================================================================

pub fn collect_attr_string_args<'a>(
    attrs: &'a [Attr],
    exact_name: &str,
    suffix: &str,
) -> Vec<(&'a str, Span)> {
    let mut out = Vec::new();
    for attr in attrs {
        if attr.name == exact_name || attr.name.ends_with(suffix) {
            for arg in &attr.args {
                if let ExprKind::Str(rel) = &arg.value.kind {
                    out.push((rel.as_str(), arg.value.span));
                }
            }
        }
    }
    out
}

fn push_if_contains(span: Span, off: usize, out: &mut Vec<(usize, usize)>) {
    if span.end > span.start && span.start <= off && off <= span.end {
        out.push((span.start, span.end));
    }
}

/// Collects all enclosing `(start, end)` byte spans containing `off` for `selectionRange`.
pub fn collect_enclosing_spans(prog: &Program, off: usize, out: &mut Vec<(usize, usize)>) {
    for it in &prog.items {
        match it {
            Item::Fn(f) => {
                let end = f.body.span.end.max(f.span.end);
                if f.span.start <= off && off <= end {
                    out.push((f.span.start, end));
                    collect_block_spans(&f.body, off, out);
                }
            }
            Item::Impl(im) => {
                let end = im
                    .methods
                    .iter()
                    .map(|m| m.body.span.end.max(m.span.end))
                    .max()
                    .unwrap_or(im.span.end)
                    .max(im.span.end);
                if im.span.start <= off && off <= end {
                    out.push((im.span.start, end));
                    for m in &im.methods {
                        let mend = m.body.span.end.max(m.span.end);
                        if m.span.start <= off && off <= mend {
                            out.push((m.span.start, mend));
                            collect_block_spans(&m.body, off, out);
                        }
                    }
                }
            }
            Item::Record(r) => push_if_contains(r.span, off, out),
            Item::Enum(e) => push_if_contains(e.span, off, out),
            Item::Union(u) => push_if_contains(u.span, off, out),
            Item::Bitfield(b) => push_if_contains(b.span, off, out),
            Item::Interface(i) => push_if_contains(i.span, off, out),
            Item::TypeAlias(t) => push_if_contains(t.span, off, out),
            Item::Const(c) => {
                let end = c.value.span.end.max(c.span.end);
                if c.span.start <= off && off <= end {
                    out.push((c.span.start, end));
                    collect_expr_spans(&c.value, off, out);
                }
            }
            Item::ComptimeBlock(b) => collect_block_spans(b, off, out),
            Item::Import { span, .. } | Item::MacroCall { span, .. } => {
                push_if_contains(*span, off, out);
            }
            Item::ExternFn(ef) => push_if_contains(ef.span, off, out),
            Item::Macro(m) => push_if_contains(m.span, off, out),
            Item::AttrDecl(a) => push_if_contains(a.span, off, out),
        }
    }
}

fn collect_block_spans(blk: &Block, off: usize, out: &mut Vec<(usize, usize)>) {
    push_if_contains(blk.span, off, out);
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { value, span, .. }
            | Stmt::LetTuple { value, span, .. }
            | Stmt::LetRecord { value, span, .. } => {
                let end = value.span.end.max(span.end);
                if span.start <= off && off <= end {
                    out.push((span.start, end));
                    collect_expr_spans(value, off, out);
                }
            }
            Stmt::Assign { target, value, span, .. } => {
                let end = value.span.end.max(span.end);
                if span.start <= off && off <= end {
                    out.push((span.start, end));
                    collect_expr_spans(target, off, out);
                    collect_expr_spans(value, off, out);
                }
            }
            Stmt::Return { value, span } => {
                push_if_contains(*span, off, out);
                if let Some(v) = value {
                    collect_expr_spans(v, off, out);
                }
            }
            Stmt::Assert { cond, proof, span } => {
                push_if_contains(*span, off, out);
                collect_expr_spans(cond, off, out);
                if let Some(pb) = proof {
                    collect_block_spans(pb, off, out);
                }
            }
            Stmt::While { cond, body, span, .. } => {
                let end = body.span.end.max(span.end);
                if span.start <= off && off <= end {
                    out.push((span.start, end));
                    collect_expr_spans(cond, off, out);
                    collect_block_spans(body, off, out);
                }
            }
            Stmt::For { iter, body, span, .. } => {
                let end = body.span.end.max(span.end);
                if span.start <= off && off <= end {
                    out.push((span.start, end));
                    collect_expr_spans(iter, off, out);
                    collect_block_spans(body, off, out);
                }
            }
            Stmt::Phase { body, span, .. }
            | Stmt::Defer { body, span }
            | Stmt::Ghost { body, span, .. } => {
                let end = body.span.end.max(span.end);
                if span.start <= off && off <= end {
                    out.push((span.start, end));
                    collect_block_spans(body, off, out);
                }
            }
            Stmt::Break { value, span, .. } => {
                push_if_contains(*span, off, out);
                if let Some(v) = value {
                    collect_expr_spans(v, off, out);
                }
            }
            Stmt::Continue { span, .. } => push_if_contains(*span, off, out),
            Stmt::Expr { expr, span, .. } => {
                push_if_contains(*span, off, out);
                collect_expr_spans(expr, off, out);
            }
        }
    }
    if let Some(t) = &blk.tail {
        collect_expr_spans(t, off, out);
    }
}

fn collect_expr_spans(expr: &Expr, off: usize, out: &mut Vec<(usize, usize)>) {
    if expr.span.start > off || off > expr.span.end {
        return;
    }
    push_if_contains(expr.span, off, out);
    match &expr.kind {
        ExprKind::Binary { left, right, .. } => {
            collect_expr_spans(left, off, out);
            collect_expr_spans(right, off, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. } => collect_expr_spans(e, off, out),
        ExprKind::Call { callee, args } => {
            collect_expr_spans(callee, off, out);
            for a in args {
                collect_expr_spans(&a.value, off, out);
            }
        }
        ExprKind::Index { target, index } => {
            collect_expr_spans(target, off, out);
            collect_expr_spans(index, off, out);
        }
        ExprKind::Range { start, end } => {
            collect_expr_spans(start, off, out);
            collect_expr_spans(end, off, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                collect_expr_spans(e, off, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_spans(v, off, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_expr_spans(base, off, out);
            for (_, v) in fields {
                collect_expr_spans(v, off, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_expr_spans(cond, off, out);
            collect_block_spans(then_block, off, out);
            if let Some(eb) = else_branch {
                collect_expr_spans(eb, off, out);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            collect_expr_spans(iter, off, out);
            collect_block_spans(body, off, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_spans(scrutinee, off, out);
            for arm in arms {
                push_if_contains(arm.span, off, out);
                if let Some(g) = &arm.guard {
                    collect_expr_spans(g, off, out);
                }
                collect_expr_spans(&arm.body, off, out);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => collect_block_spans(b, off, out),
        ExprKind::Lambda { body, .. } => collect_expr_spans(body, off, out),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_expr_spans(lo, off, out);
            collect_expr_spans(hi, off, out);
            collect_expr_spans(body, off, out);
        }
        ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_)
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => {}
    }
}

// =========================================================================
// 3. Record-Literal Field Jump & Lexical Local-Binding Fallback
// =========================================================================

/// Returns the enclosing record name if `cursor_off` sits on field key `word` inside a
/// `RecordLit`, `RecordUpdate`, or `Pattern::Record`.
pub fn find_record_lit_field_owner(prog: &Program, cursor_off: usize, word: &str) -> Option<String> {
    let mut best: Option<(usize, String)> = None;

    fn visit_block(blk: &Block, off: usize, word: &str, best: &mut Option<(usize, String)>) {
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. }
                | Stmt::Expr { expr: value, .. } => visit_expr(value, off, word, best),
                Stmt::Assign { target, value, .. } => {
                    visit_expr(target, off, word, best);
                    visit_expr(value, off, word, best);
                }
                Stmt::Return { value: Some(v), .. } => visit_expr(v, off, word, best),
                Stmt::Break { value: Some(v), .. } => visit_expr(v, off, word, best),
                Stmt::Assert { cond, proof, .. } => {
                    visit_expr(cond, off, word, best);
                    if let Some(pb) = proof {
                        visit_block(pb, off, word, best);
                    }
                }
                Stmt::While { cond, body, .. } => {
                    visit_expr(cond, off, word, best);
                    visit_block(body, off, word, best);
                }
                Stmt::For { iter, body, .. } => {
                    visit_expr(iter, off, word, best);
                    visit_block(body, off, word, best);
                }
                Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. }
                | Stmt::Ghost { body, .. } => visit_block(body, off, word, best),
                Stmt::Return { value: None, .. }
                | Stmt::Break { value: None, .. }
                | Stmt::Continue { .. } => {}
            }
        }
        if let Some(t) = &blk.tail {
            visit_expr(t, off, word, best);
        }
    }

    fn visit_pattern(pat: &Pattern, off: usize, word: &str, best: &mut Option<(usize, String)>) {
        match pat {
            Pattern::Record { name, fields, span, .. } => {
                if span.start <= off && off <= span.end {
                    if fields.iter().any(|(fname, _)| fname == word) {
                        let width = span.end.saturating_sub(span.start);
                        if best.as_ref().is_none_or(|(bw, _)| width < *bw) {
                            *best = Some((width, name.clone()));
                        }
                    }
                    for (_, sub) in fields {
                        visit_pattern(sub, off, word, best);
                    }
                }
            }
            Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
                for sub in patterns {
                    visit_pattern(sub, off, word, best);
                }
            }
            Pattern::Bind { pat, .. } => visit_pattern(pat, off, word, best),
            Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Str(_, _)
            | Pattern::Ident(_, _)
            | Pattern::Variant { .. }
            | Pattern::Range { .. }
            | Pattern::ConstRange { .. } => {}
        }
    }

    fn visit_expr(expr: &Expr, off: usize, word: &str, best: &mut Option<(usize, String)>) {
        if expr.span.start > off || off > expr.span.end {
            return;
        }
        match &expr.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                let mut inside_any_value = false;
                for (_, fv) in fields {
                    if fv.span.start <= off && off <= fv.span.end {
                        if !matches!(&fv.kind, ExprKind::Ident(id) if id == word) {
                            inside_any_value = true;
                        }
                        visit_expr(fv, off, word, best);
                    }
                }
                if !inside_any_value && fields.iter().any(|(fname, _)| fname == word) {
                    let width = expr.span.end.saturating_sub(expr.span.start);
                    if best.as_ref().is_none_or(|(bw, _)| width < *bw) {
                        *best = Some((width, name.clone()));
                    }
                }
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                visit_expr(base, off, word, best);
                let mut inside_any_value = base.span.start <= off && off <= base.span.end;
                for (_, fv) in fields {
                    if fv.span.start <= off && off <= fv.span.end {
                        if !matches!(&fv.kind, ExprKind::Ident(id) if id == word) {
                            inside_any_value = true;
                        }
                        visit_expr(fv, off, word, best);
                    }
                }
                if !inside_any_value && fields.iter().any(|(fname, _)| fname == word) {
                    let width = expr.span.end.saturating_sub(expr.span.start);
                    if best.as_ref().is_none_or(|(bw, _)| width < *bw) {
                        *best = Some((width, name.clone()));
                    }
                }
            }
            ExprKind::Binary { left, right, .. } => {
                visit_expr(left, off, word, best);
                visit_expr(right, off, word, best);
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Await(e)
            | ExprKind::Old(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::GenericInst { expr: e, .. }
            | ExprKind::ArrayRepeat { value: e, .. }
            | ExprKind::MatchPred { scrutinee: e, .. } => visit_expr(e, off, word, best),
            ExprKind::Call { callee, args } => {
                visit_expr(callee, off, word, best);
                for a in args {
                    visit_expr(&a.value, off, word, best);
                }
            }
            ExprKind::Index { target, index } => {
                visit_expr(target, off, word, best);
                visit_expr(index, off, word, best);
            }
            ExprKind::Range { start, end } => {
                visit_expr(start, off, word, best);
                visit_expr(end, off, word, best);
            }
            ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
                for e in es {
                    visit_expr(e, off, word, best);
                }
            }
            ExprKind::If { cond, then_block, else_branch }
            | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                visit_expr(cond, off, word, best);
                visit_block(then_block, off, word, best);
                if let Some(eb) = else_branch {
                    visit_expr(eb, off, word, best);
                }
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                visit_expr(iter, off, word, best);
                visit_block(body, off, word, best);
            }
            ExprKind::Match { scrutinee, arms } => {
                visit_expr(scrutinee, off, word, best);
                for arm in arms {
                    for p in &arm.patterns {
                        visit_pattern(p, off, word, best);
                    }
                    if let Some(g) = &arm.guard {
                        visit_expr(g, off, word, best);
                    }
                    visit_expr(&arm.body, off, word, best);
                }
            }
            ExprKind::Block(b)
            | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
            | ExprKind::Comptime(b)
            | ExprKind::QuoteExpr(b) => visit_block(b, off, word, best),
            ExprKind::Lambda { body, .. } => visit_expr(body, off, word, best),
            ExprKind::Quantifier { lo, hi, body, .. } => {
                visit_expr(lo, off, word, best);
                visit_expr(hi, off, word, best);
                visit_expr(body, off, word, best);
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::UnitValue { .. } => {}
        }
    }

    for it in &prog.items {
        match it {
            Item::Fn(f)
                if f.span.start <= cursor_off && cursor_off <= f.body.span.end.max(f.span.end) =>
            {
                visit_block(&f.body, cursor_off, word, &mut best);
            }
            Item::Impl(im) => {
                for m in &im.methods {
                    if m.span.start <= cursor_off && cursor_off <= m.body.span.end.max(m.span.end) {
                        visit_block(&m.body, cursor_off, word, &mut best);
                    }
                }
            }
            Item::Const(c)
                if c.span.start <= cursor_off && cursor_off <= c.value.span.end.max(c.span.end) =>
            {
                visit_expr(&c.value, cursor_off, word, &mut best);
            }
            _ => {}
        }
    }
    best.map(|(_, rec_name)| rec_name)
}

/// AST fallback for local variable / parameter / `for` / `match` pattern bindings.
pub fn resolve_local_binding_span(prog: &Program, cursor_off: usize, name: &str) -> Option<Span> {
    fn check_pattern(pat: &Pattern, name: &str) -> Option<Span> {
        match pat {
            Pattern::Ident(n, sp) if n == name => Some(*sp),
            Pattern::Variant { binding: Some(b), span, .. } if b == name => Some(*span),
            Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
                patterns.iter().find_map(|p| check_pattern(p, name))
            }
            Pattern::Record { fields, .. } => {
                fields.iter().find_map(|(_, p)| check_pattern(p, name))
            }
            Pattern::Bind { name: b, pat, span } => {
                if b == name {
                    Some(*span)
                } else {
                    check_pattern(pat, name)
                }
            }
            Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Str(_, _)
            | Pattern::Ident(_, _)
            | Pattern::Variant { .. }
            | Pattern::Range { .. }
            | Pattern::ConstRange { .. } => None,
        }
    }
    fn scan_block(blk: &Block, off: usize, name: &str, found: &mut Option<Span>) {
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let { name: n, value, span, .. } => {
                    if value.span.start <= off && off <= value.span.end {
                        scan_expr(value, off, name, found);
                    }
                    if n == name && span.start <= off {
                        *found = Some(*span);
                    }
                }
                Stmt::LetTuple { names, value, span, .. } => {
                    if value.span.start <= off && off <= value.span.end {
                        scan_expr(value, off, name, found);
                    }
                    if names.iter().any(|n| n == name) && span.start <= off {
                        *found = Some(*span);
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    if value.span.start <= off && off <= value.span.end {
                        scan_expr(value, off, name, found);
                    }
                    for (_, bname, fsp) in fields {
                        if bname == name && fsp.start <= off {
                            *found = Some(*fsp);
                        }
                    }
                }
                Stmt::For { binding, body, span, .. }
                    if body.span.start <= off && off <= body.span.end =>
                {
                    match binding {
                        ForBinding::Ident(n) if n == name => *found = Some(*span),
                        ForBinding::Tuple(ns) if ns.iter().any(|n| n == name) => *found = Some(*span),
                        ForBinding::Ident(_) | ForBinding::Tuple(_) => {}
                    }
                    scan_block(body, off, name, found);
                }
                Stmt::While { body, .. }
               
                | Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. }
                | Stmt::Ghost { body, .. }
                    if body.span.start <= off && off <= body.span.end =>
                {
                    scan_block(body, off, name, found);
                }
                Stmt::Expr { expr, .. } if expr.span.start <= off && off <= expr.span.end => {
                    scan_expr(expr, off, name, found);
                }
                Stmt::Return { value: Some(v), .. }
                    if v.span.start <= off && off <= v.span.end =>
                {
                    scan_expr(v, off, name, found);
                }
                Stmt::Assign { .. }
                | Stmt::Assert { .. }
                | Stmt::Break { .. }
                | Stmt::Continue { .. }
                | Stmt::For { .. }
                | Stmt::While { .. }
               
                | Stmt::Phase { .. }
                | Stmt::Defer { .. }
                | Stmt::Ghost { .. }
                | Stmt::Expr { .. }
                | Stmt::Return { .. } => {}
            }
        }
        if let Some(t) = &blk.tail {
            if t.span.start <= off && off <= t.span.end {
                scan_expr(t, off, name, found);
            }
        }
    }
    fn scan_expr(expr: &Expr, off: usize, name: &str, found: &mut Option<Span>) {
        match &expr.kind {
            ExprKind::If { then_block, else_branch, .. }
            | ExprKind::ComptimeIf { then_block, else_branch, .. } => {
                if then_block.span.start <= off && off <= then_block.span.end {
                    scan_block(then_block, off, name, found);
                } else if let Some(eb) = else_branch {
                    if eb.span.start <= off && off <= eb.span.end {
                        scan_expr(eb, off, name, found);
                    }
                }
            }
            ExprKind::Match { arms, .. } => {
                for arm in arms {
                    if arm.span.start <= off && off <= arm.span.end {
                        for p in &arm.patterns {
                            if let Some(sp) = check_pattern(p, name) {
                                *found = Some(sp);
                            }
                        }
                        scan_expr(&arm.body, off, name, found);
                    }
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                if b.span.start <= off && off <= b.span.end {
                    scan_block(b, off, name, found);
                }
            }
            ExprKind::Lambda { params, body, .. }
                if expr.span.start <= off && off <= expr.span.end =>
            {
                for p in params {
                    if p.name == name {
                        *found = Some(expr.span);
                    }
                }
                scan_expr(body, off, name, found);
            }
            _ => {}
        }
    }
    fn scan_fn(f: &FnDecl, off: usize, name: &str) -> Option<Span> {
        let end = f.body.span.end.max(f.span.end);
        if off < f.span.start || off > end {
            return None;
        }
        let mut found: Option<Span> = None;
        for p in &f.params {
            if p.name == name {
                found = Some(p.span);
            }
        }
        scan_block(&f.body, off, name, &mut found);
        found
    }

    for it in &prog.items {
        match it {
            Item::Fn(f) => {
                if let Some(sp) = scan_fn(f, cursor_off, name) {
                    return Some(sp);
                }
            }
            Item::Impl(im) => {
                for m in &im.methods {
                    if let Some(sp) = scan_fn(m, cursor_off, name) {
                        return Some(sp);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

// =========================================================================
// 4. Callee Shape, For-Loop Element Inference & Scoped Inlay-Hint Walker
// =========================================================================

pub enum CalleeShape<'a> {
    Ident(&'a str),
    FieldOnIdent { recv: &'a str, field: &'a str, span: Span },
    Other,
}

pub fn extract_callee_shape(callee: &Expr) -> CalleeShape<'_> {
    match &callee.kind {
        ExprKind::Ident(name) => CalleeShape::Ident(name.as_str()),
        ExprKind::GenericInst { expr, .. } => extract_callee_shape(expr),
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(recv) = &target.kind {
                CalleeShape::FieldOnIdent {
                    recv: recv.as_str(),
                    field: field.as_str(),
                    span: callee.span,
                }
            } else {
                CalleeShape::Other
            }
        }
        _ => CalleeShape::Other,
    }
}

pub fn infer_for_iter_elem_type(iter: &Expr, locals: &BTreeMap<String, String>) -> Option<String> {
    match &iter.kind {
        ExprKind::Range { .. } => Some("Int".to_string()),
        ExprKind::Ident(name) => {
            let ty = locals.get(name)?;
            if let Some(inner) = ty.strip_prefix("List[").and_then(|s| s.strip_suffix(']')) {
                Some(inner.to_string())
            } else if ty == "Bytes" || ty == "BytesSlice" {
                Some("UInt8".to_string())
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn should_show_param_hint_for_expr(
    param_name: &str,
    arg_expr: &Expr,
    total_non_self_params: usize,
) -> bool {
    if param_name.is_empty()
        || param_name == "_"
        || param_name == "self"
        || param_name.starts_with("__")
    {
        return false;
    }
    match &arg_expr.kind {
        ExprKind::Ident(arg_id) => {
            if arg_id == param_name
                || arg_id.trim_start_matches('_') == param_name.trim_start_matches('_')
                || arg_id.ends_with(&format!("_{}", param_name))
                || param_name.ends_with(&format!("_{}", arg_id))
            {
                return false;
            }
            total_non_self_params > 1
        }
        ExprKind::Field { field, .. } => field != param_name && total_non_self_params > 1,
        ExprKind::Bool(_) => true,
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Str(_) => total_non_self_params >= 2,
        _ => total_non_self_params >= 2,
    }
}

/// Callback visitor for lexically-scoped inlay hint emission (`taut-cli/src/lsp/hints.rs`).
pub trait InlayHintVisitor {
    fn on_call(
        &mut self,
        call_expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        locals: &BTreeMap<String, String>,
    );
    fn on_let(
        &mut self,
        name: &str,
        ty: Option<&TypeExpr>,
        value: &Expr,
        is_mut: bool,
        span: Span,
        locals: &mut BTreeMap<String, String>,
    );
    fn on_let_tuple(
        &mut self,
        names: &[String],
        ty: Option<&TypeExpr>,
        value: &Expr,
        span: Span,
        locals: &mut BTreeMap<String, String>,
    );
}

pub fn walk_block_for_inlay_hints<V: InlayHintVisitor>(
    blk: &Block,
    locals: &mut BTreeMap<String, String>,
    visitor: &mut V,
) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, ty, value, is_mut, span } => {
                walk_expr_for_inlay_hints(value, locals, visitor);
                visitor.on_let(name, ty.as_ref(), value, *is_mut, *span, locals);
            }
            Stmt::LetTuple { names, ty, value, span, .. } => {
                walk_expr_for_inlay_hints(value, locals, visitor);
                visitor.on_let_tuple(names, ty.as_ref(), value, *span, locals);
            }
            Stmt::LetRecord { value, .. } => {
                walk_expr_for_inlay_hints(value, locals, visitor);
            }
            Stmt::Expr { expr, .. } => walk_expr_for_inlay_hints(expr, locals, visitor),
            Stmt::Return { value: Some(v), .. } => walk_expr_for_inlay_hints(v, locals, visitor),
            Stmt::Break { value: Some(v), .. } => walk_expr_for_inlay_hints(v, locals, visitor),
            Stmt::Assign { target, value, .. } => {
                walk_expr_for_inlay_hints(target, locals, visitor);
                walk_expr_for_inlay_hints(value, locals, visitor);
            }
            Stmt::Assert { cond, proof, .. } => {
                walk_expr_for_inlay_hints(cond, locals, visitor);
                if let Some(pb) = proof {
                    let mut inner = locals.clone();
                    walk_block_for_inlay_hints(pb, &mut inner, visitor);
                }
            }
            Stmt::While { cond, body, .. } => {
                walk_expr_for_inlay_hints(cond, locals, visitor);
                let mut inner = locals.clone();
                walk_block_for_inlay_hints(body, &mut inner, visitor);
            }
            Stmt::For { binding, iter, body, .. } => {
                walk_expr_for_inlay_hints(iter, locals, visitor);
                let mut inner = locals.clone();
                if let Some(elem_ty) = infer_for_iter_elem_type(iter, locals) {
                    if let ForBinding::Ident(n) = binding {
                        if n != "_" {
                            inner.insert(n.clone(), elem_ty);
                        }
                    }
                }
                walk_block_for_inlay_hints(body, &mut inner, visitor);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                let mut inner = locals.clone();
                walk_block_for_inlay_hints(body, &mut inner, visitor);
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { value: None, .. }
            | Stmt::Continue { .. } => {}
        }
    }
    if let Some(tail) = &blk.tail {
        walk_expr_for_inlay_hints(tail, locals, visitor);
    }
}

fn walk_expr_for_inlay_hints<V: InlayHintVisitor>(
    expr: &Expr,
    locals: &BTreeMap<String, String>,
    visitor: &mut V,
) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            walk_expr_for_inlay_hints(callee, locals, visitor);
            visitor.on_call(expr, callee, args, locals);
            for a in args {
                walk_expr_for_inlay_hints(&a.value, locals, visitor);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            walk_expr_for_inlay_hints(cond, locals, visitor);
            let mut inner = locals.clone();
            walk_block_for_inlay_hints(then_block, &mut inner, visitor);
            if let Some(eb) = else_branch {
                walk_expr_for_inlay_hints(eb, locals, visitor);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr_for_inlay_hints(scrutinee, locals, visitor);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    walk_expr_for_inlay_hints(g, locals, visitor);
                }
                walk_expr_for_inlay_hints(&arm.body, locals, visitor);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            let mut inner = locals.clone();
            walk_block_for_inlay_hints(b, &mut inner, visitor);
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            walk_expr_for_inlay_hints(iter, locals, visitor);
            let mut inner = locals.clone();
            walk_block_for_inlay_hints(body, &mut inner, visitor);
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner = locals.clone();
            for p in params {
                if let Some(t) = &p.ty {
                    inner.insert(p.name.clone(), t.display_name());
                }
            }
            walk_expr_for_inlay_hints(body, &inner, visitor);
        }
        ExprKind::Binary { left, right, .. } => {
            walk_expr_for_inlay_hints(left, locals, visitor);
            walk_expr_for_inlay_hints(right, locals, visitor);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. } => walk_expr_for_inlay_hints(e, locals, visitor),
        ExprKind::Index { target, index } => {
            walk_expr_for_inlay_hints(target, locals, visitor);
            walk_expr_for_inlay_hints(index, locals, visitor);
        }
        ExprKind::Range { start, end } => {
            walk_expr_for_inlay_hints(start, locals, visitor);
            walk_expr_for_inlay_hints(end, locals, visitor);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                walk_expr_for_inlay_hints(e, locals, visitor);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                walk_expr_for_inlay_hints(v, locals, visitor);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            walk_expr_for_inlay_hints(base, locals, visitor);
            for (_, v) in fields {
                walk_expr_for_inlay_hints(v, locals, visitor);
            }
        }
        ExprKind::QuoteExpr(b) => {
            let mut inner = locals.clone();
            walk_block_for_inlay_hints(b, &mut inner, visitor);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            walk_expr_for_inlay_hints(lo, locals, visitor);
            walk_expr_for_inlay_hints(hi, locals, visitor);
            walk_expr_for_inlay_hints(body, locals, visitor);
        }
        ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_)
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => {}
    }
}
