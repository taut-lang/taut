//! Shared frontend AST query helpers (`ast_helpers.rs`).
//!
//! Centralizes common `ExprKind` / `Stmt` traversals (human-readable expression summaries,
//! fallback inlay type inference, and call-site collection) inside `taut-syntax` so
//! downstream crates (`taut-cli`, `taut-pkg`, etc.) avoid duplicating `ExprKind::` matches.

use crate::ast::*;
use crate::ast_visit::{
    AstVisitor, collect_pattern_bound_vars, walk_expr, walk_stmt,
};
use crate::span::Span;
use std::collections::BTreeMap;

/// Concise single-line human-readable summary of an expression (used by LSP hover/diagnostics).
pub fn expr_brief(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Float(f) => f.to_string(),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Str(s) => format!("{:?}", s),
        ExprKind::Ident(s) => s.clone(),
        ExprKind::Binary { op, left, right } => {
            let op_s = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::MatMul => "@",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Implies => "==>",
                BinOp::Concat => "++",
            };
            format!("{} {} {}", expr_brief(left), op_s, expr_brief(right))
        }
        ExprKind::Field { target, field } => format!("{}.{}", expr_brief(target), field),
        ExprKind::Call { callee, args } => {
            let a: Vec<String> = args.iter().map(|x| expr_brief(&x.value)).collect();
            format!("{}({})", expr_brief(callee), a.join(", "))
        }
        _ => "...".into(),
    }
}

/// Best-effort syntactic fallback type hint for `let`/`var` bindings when authoritative
/// `SemanticIndex` information is unavailable (e.g. during transient syntax errors).
pub fn infer_expr_display_type(
    expr: &Expr,
    prog: &Program,
    locals: &BTreeMap<String, String>,
) -> Option<String> {
    match &expr.kind {
        ExprKind::Int(_) => Some("Int".into()),
        ExprKind::Float(_) => Some("Float".into()),
        ExprKind::Bool(_) => Some("Bool".into()),
        ExprKind::Str(_) => Some("Text".into()),
        ExprKind::Ident(s) => locals.get(s).cloned(),
        ExprKind::RecordLit { name, .. } => Some(name.clone()),
        ExprKind::Cast { ty, .. } => Some(ty.display_name()),
        ExprKind::MatchPred { .. } => Some("Bool".into()),
        ExprKind::List(es) => {
            let elem = es
                .first()
                .and_then(|e| infer_expr_display_type(e, prog, locals))
                .unwrap_or_else(|| "Any".into());
            Some(format!("List[{}]", elem))
        }
        ExprKind::Tuple(es) => {
            let parts: Vec<String> = es
                .iter()
                .map(|e| infer_expr_display_type(e, prog, locals).unwrap_or_else(|| "_".into()))
                .collect();
            Some(format!("({})", parts.join(", ")))
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnOp::Not => Some("Bool".into()),
            _ => infer_expr_display_type(inner, prog, locals),
        },
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies => Some("Bool".into()),
            BinOp::Concat => Some("Text".into()),
            _ => infer_expr_display_type(left, prog, locals)
                .or_else(|| infer_expr_display_type(right, prog, locals)),
        },
        ExprKind::Field { target, field } => {
            let recv_ty = infer_expr_display_type(target, prog, locals)?;
            let short_recv = recv_ty.rsplit("__").next().unwrap_or(&recv_ty);
            for item in &prog.items {
                if let Item::Record(r) = item {
                    let rshort = r.name.rsplit("__").next().unwrap_or(&r.name);
                    if r.name == recv_ty || rshort == short_recv {
                        if let Some(f) = r.fields.iter().find(|fd| fd.name == *field) {
                            return Some(f.ty.display_name());
                        }
                    }
                }
            }
            None
        }
        ExprKind::Call { callee, .. } => {
            let fname = match &callee.kind {
                ExprKind::Ident(s) => Some(s.as_str()),
                ExprKind::Field { field, .. } => Some(field.as_str()),
                _ => None,
            }?;
            match fname {
                "len" | "byte_at" | "float_to_int" | "time_now_ms" | "thread_spawn"
                | "thread_join" | "task_spawn" | "task_join" => return Some("Int".into()),
                "int_to_float" | "parse_float" => return Some("Float".into()),
                "is_finite" | "float_is_nan" => return Some("Bool".into()),
                "str_slice" | "str_concat" | "float_to_text" | "int_to_text"
                | "float_fmt_fixed" | "int_fmt_radix" => return Some("Text".into()),
                "atomic_new" => return Some("AtomicInt".into()),
                _ => {}
            }
            for item in &prog.items {
                match item {
                    Item::Fn(f) if f.name == fname || f.name.ends_with(&format!("__{}", fname)) => {
                        if let Some(rt) = &f.ret_ty {
                            return Some(rt.display_name());
                        }
                    }
                    Item::Impl(imp) => {
                        for m in &imp.methods {
                            if m.name == fname {
                                if let Some(rt) = &m.ret_ty {
                                    return Some(rt.display_name());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => then_block
            .tail
            .as_deref()
            .and_then(|e| infer_expr_display_type(e, prog, locals))
            .or_else(|| {
                else_branch
                    .as_deref()
                    .and_then(|e| infer_expr_display_type(e, prog, locals))
            }),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => b
            .tail
            .as_deref()
            .and_then(|e| infer_expr_display_type(e, prog, locals)),
        _ => None,
    }
}

struct CallSitesVisitor<'a>(&'a mut Vec<(String, Span)>);

impl<'ast> AstVisitor<'ast> for CallSitesVisitor<'_> {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                match &callee.kind {
                    ExprKind::Ident(name) => self.0.push((name.clone(), callee.span)),
                    ExprKind::Field { target, field } => {
                        self.0.push((field.clone(), callee.span));
                        self.visit_expr(target);
                    }
                    ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                        ExprKind::Ident(name) => self.0.push((name.clone(), inner.span)),
                        ExprKind::Field { target, field } => {
                            self.0.push((field.clone(), inner.span));
                            self.visit_expr(target);
                        }
                        _ => self.visit_expr(inner),
                    },
                    _ => self.visit_expr(callee),
                }
                for a in args {
                    self.visit_expr(&a.value);
                }
            }
            ExprKind::Quantifier { .. }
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

/// Collects every direct/method/generic call site `(callee_name, span)` inside an expression.
pub fn collect_call_sites_expr(expr: &Expr, out: &mut Vec<(String, Span)>) {
    CallSitesVisitor(out).visit_expr(expr);
}

/// Collects every call site `(callee_name, span)` inside a block.
pub fn collect_call_sites_block(blk: &Block, out: &mut Vec<(String, Span)>) {
    CallSitesVisitor(out).visit_block(blk);
}

/// Pushes `Stmt::Return` down through trailing `Block` / `If` / `Match` arms so every
/// tail-position call in a `@codegen.musttail` dispatcher lowers via `musttail call`.
pub fn rewrite_block_tail_return_for_musttail(body: &Block) -> Block {
    fn wrap_expr_with_return(e: Expr) -> Block {
        let sp = e.span;
        match e.kind {
            ExprKind::Block(mut b) => {
                if let Some(t) = b.tail.take() {
                    b.stmts.push(stmt_return_tail(*t));
                }
                b
            }
            other => Block {
                stmts: vec![stmt_return_tail(Expr { kind: other, span: sp, id: e.id })],
                tail: None,
                span: sp,
            },
        }
    }

    fn stmt_return_tail(e: Expr) -> Stmt {
        let sp = e.span;
        match e.kind {
            ExprKind::If { cond, mut then_block, else_branch: Some(eb) } => {
                if let Some(t) = then_block.tail.take() {
                    then_block.stmts.push(stmt_return_tail(*t));
                }
                let new_else = match eb.kind {
                    ExprKind::If { .. } => {
                        let eb_sp = eb.span;
                        Expr {
                            kind: ExprKind::Block(Block {
                                stmts: vec![stmt_return_tail(*eb)],
                                tail: None,
                                span: eb_sp,
                            }),
                            span: eb_sp,
                            id: Default::default(),
                        }
                    }
                    _ => {
                        let eb_sp = eb.span;
                        Expr {
                            kind: ExprKind::Block(wrap_expr_with_return(*eb)),
                            span: eb_sp,
                            id: Default::default(),
                        }
                    }
                };
                Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::If {
                            cond,
                            then_block,
                            else_branch: Some(Box::new(new_else)),
                        },
                        span: sp,
                        id: e.id,
                    },
                    is_discard: false,
                    span: sp,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let new_arms = arms
                    .into_iter()
                    .map(|mut arm| {
                        let asp = arm.body.span;
                        arm.body = Expr {
                            kind: ExprKind::Block(wrap_expr_with_return(arm.body)),
                            span: asp,
                            id: Default::default(),
                        };
                        arm
                    })
                    .collect();
                Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Match { scrutinee, arms: new_arms },
                        span: sp,
                        id: e.id,
                    },
                    is_discard: false,
                    span: sp,
                }
            }
            ExprKind::Block(mut b) => {
                if let Some(t) = b.tail.take() {
                    b.stmts.push(stmt_return_tail(*t));
                }
                Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Block(b),
                        span: sp,
                        id: e.id,
                    },
                    is_discard: false,
                    span: sp,
                }
            }
            other => Stmt::Return {
                value: Some(Expr { kind: other, span: sp, id: e.id }),
                span: sp,
            },
        }
    }

    let mut pushed_body = body.clone();
    if let Some(tail) = pushed_body.tail.take() {
        pushed_body.stmts.push(stmt_return_tail(*tail));
    }
    pushed_body
}

/// Returns true iff `pat` introduces a binding named `name`.
pub fn pattern_binds_name(pat: &Pattern, name: &str) -> bool {
    let mut vars = Vec::new();
    collect_pattern_bound_vars(pat, &mut vars);
    vars.iter().any(|b| b == name)
}

struct IdentCountVisitor<'a> {
    name: &'a str,
    count: usize,
}

impl<'ast> AstVisitor<'ast> for IdentCountVisitor<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(s) => {
                if s == self.name {
                    self.count += 1;
                }
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unary { .. }
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Await(_)
            | ExprKind::MatchPred { .. }
            | ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Index { .. }
            | ExprKind::Call { .. }
            | ExprKind::RecordLit { .. }
            | ExprKind::List(_)
            | ExprKind::Tuple(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Block(_)
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_) => walk_expr(self, expr),
            _ => {
                self.count += 1;
            }
        }
    }
}

/// Counts identifier occurrences of `name` inside `e` (conservatively returns `1` on unknown forms).
pub fn count_ident_occurrences_expr(e: &Expr, name: &str) -> usize {
    let mut v = IdentCountVisitor { name, count: 0 };
    v.visit_expr(e);
    v.count
}

/// Counts identifier occurrences of `name` inside `blk`.
pub fn count_ident_occurrences_block(blk: &Block, name: &str) -> usize {
    let mut v = IdentCountVisitor { name, count: 0 };
    v.visit_block(blk);
    v.count
}

struct IdentMentionVisitor<'a> {
    name: &'a str,
    found: bool,
}

impl<'ast> AstVisitor<'ast> for IdentMentionVisitor<'_> {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.found {
            return;
        }
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            Stmt::Phase { target, body, .. } => {
                if target == self.name {
                    self.found = true;
                } else {
                    self.visit_block(body);
                }
            }
            Stmt::Ghost { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.found {
            return;
        }
        match &expr.kind {
            ExprKind::Ident(s) if s == self.name => self.found = true,
            ExprKind::Quantifier { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::ComptimeIf { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

/// Returns true iff `expr` mentions identifier `name`.
pub fn expr_mentions_ident(name: &str, expr: &Expr) -> bool {
    let mut v = IdentMentionVisitor { name, found: false };
    v.visit_expr(expr);
    v.found
}

/// Returns true iff `blk` mentions identifier `name`.
pub fn block_mentions_ident(name: &str, blk: &Block) -> bool {
    let mut v = IdentMentionVisitor { name, found: false };
    v.visit_block(blk);
    v.found
}

struct NoReturnOrBreakVisitor(bool);

impl<'ast> AstVisitor<'ast> for NoReturnOrBreakVisitor {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if !self.0 {
            return;
        }
        match stmt {
            Stmt::Return { .. }
            | Stmt::Break { .. }
            | Stmt::For { .. }
            | Stmt::Defer { .. }
            | Stmt::Ghost { .. } => self.0 = false,
            Stmt::Continue { .. } => {}
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if !self.0 {
            return;
        }
        match &expr.kind {
            ExprKind::Ident(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unary { .. }
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Await(_)
            | ExprKind::MatchPred { .. }
            | ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Index { .. }
            | ExprKind::Call { .. }
            | ExprKind::RecordLit { .. }
            | ExprKind::List(_)
            | ExprKind::Tuple(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Block(_)
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_) => walk_expr(self, expr),
            _ => self.0 = false,
        }
    }
}

/// Returns true iff `e` contains no `return` or `break` control transfer (fail-closed on exotic forms).
pub fn expr_has_no_return_or_break(e: &Expr) -> bool {
    let mut v = NoReturnOrBreakVisitor(true);
    v.visit_expr(e);
    v.0
}

/// Returns true iff `blk` contains no `return` or `break` control transfer.
pub fn block_has_no_return_or_break(blk: &Block) -> bool {
    let mut v = NoReturnOrBreakVisitor(true);
    v.visit_block(blk);
    v.0
}

/// Collects every explicit `return` expression inside `blk` (descending into blocks/ifs/matches).
pub fn collect_fn_return_exprs<'a>(blk: &'a Block, out: &mut Vec<Option<&'a Expr>>) {
    struct ReturnExprCollector<'b, 'ast>(&'b mut Vec<Option<&'ast Expr>>);
    impl<'ast> AstVisitor<'ast> for ReturnExprCollector<'_, 'ast> {
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::Return { value, .. } => self.0.push(value.as_ref()),
                Stmt::While { body, .. }
                | Stmt::For { body, .. }
                | Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. } => self.visit_block(body),
                Stmt::Expr { expr, .. } => self.visit_expr(expr),
                _ => {}
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::If { then_block, else_branch, .. } => {
                    self.visit_block(then_block);
                    if let Some(eb) = else_branch {
                        self.visit_expr(eb);
                    }
                }
                ExprKind::Match { arms, .. } => {
                    for a in arms {
                        self.visit_expr(&a.body);
                    }
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                    self.visit_block(b);
                }
                _ => {}
            }
        }
    }
    ReturnExprCollector(out).visit_block(blk);
}

/// Returns true iff `f` has <= 32 AST nodes, no loops/defers, and no direct self-recursion.
pub fn fn_is_small_non_recursive_leaf(f: &FnDecl) -> bool {
    struct SmallLeafVisitor<'a> {
        fname: &'a str,
        count: usize,
        ok: bool,
    }
    impl<'ast> AstVisitor<'ast> for SmallLeafVisitor<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if !self.ok {
                return;
            }
            self.count += 1;
            if self.count > 32 {
                self.ok = false;
                return;
            }
            match stmt {
                Stmt::While { .. } | Stmt::For { .. } | Stmt::Defer { .. } => self.ok = false,
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Ghost { .. } => {}
                _ => walk_stmt(self, stmt),
            }
        }

        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.ok {
                return;
            }
            self.count += 1;
            if self.count > 32 {
                self.ok = false;
                return;
            }
            match &expr.kind {
                ExprKind::Call { callee, .. } => {
                    if matches!(&callee.kind, ExprKind::Ident(c) if c == self.fname) {
                        self.ok = false;
                        return;
                    }
                    walk_expr(self, expr);
                }
                ExprKind::Binary { .. }
                | ExprKind::Index { .. }
                | ExprKind::Unary { .. }
                | ExprKind::Field { .. }
                | ExprKind::TupleIndex { .. }
                | ExprKind::RecordLit { .. }
                | ExprKind::If { .. }
                | ExprKind::Block(_) => walk_expr(self, expr),
                _ => {}
            }
        }
    }
    let mut v = SmallLeafVisitor { fname: &f.name, count: 0, ok: true };
    v.visit_block(&f.body);
    v.ok
}

/// Shared zero-sprawl AST accessors used by backends (`H15:ast-sprawl`).
pub fn expr_as_str_lit(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

pub fn expr_as_array_repeat(e: &Expr) -> Option<(&Expr, usize)> {
    match &e.kind {
        ExprKind::ArrayRepeat { value, len } => Some((value.as_ref(), *len)),
        _ => None,
    }
}

pub fn expr_as_list_elems(e: &Expr) -> Option<&[Expr]> {
    match &e.kind {
        ExprKind::List(elems) => Some(elems.as_slice()),
        _ => None,
    }
}

pub fn expr_as_field_access(e: &Expr) -> Option<(&Expr, &str)> {
    match &e.kind {
        ExprKind::Field { target, field } => Some((target.as_ref(), field.as_str())),
        _ => None,
    }
}

/// Packed little-endian constant scalar fixed-size lookup table extracted from an immutable
/// `const` declaration (`pub const LUT [UInt8; N] = ...` or `comptime { ... }`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RodataArraySpec {
    pub name: String,
    pub elem_ty_name: String,
    pub elem_bytes: u8,
    pub signed: bool,
    pub is_float: bool,
    pub is_bool: bool,
    pub len: usize,
    pub raw_bytes: Vec<u8>,
}

impl RodataArraySpec {
    /// Reads element `idx` as a sign/zero-extended `i64` (for integer/bool tables).
    pub fn read_int(&self, idx: usize) -> Option<i64> {
        if idx >= self.len || self.is_float {
            return None;
        }
        let off = idx * (self.elem_bytes as usize);
        let slice = self.raw_bytes.get(off..off + self.elem_bytes as usize)?;
        Some(match (self.elem_bytes, self.signed) {
            (1, true) => (slice[0] as i8) as i64,
            (1, false) => slice[0] as i64,
            (2, true) => i16::from_le_bytes([slice[0], slice[1]]) as i64,
            (2, false) => u16::from_le_bytes([slice[0], slice[1]]) as i64,
            (4, true) => i32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]) as i64,
            (4, false) => u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]) as i64,
            (8, _) => i64::from_le_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ]),
            _ => return None,
        })
    }

    /// Reads element `idx` as `f64` (for `Float32` / `Float64` tables).
    pub fn read_float(&self, idx: usize) -> Option<f64> {
        if idx >= self.len || !self.is_float {
            return None;
        }
        let off = idx * (self.elem_bytes as usize);
        let slice = self.raw_bytes.get(off..off + self.elem_bytes as usize)?;
        match self.elem_bytes {
            4 => Some(f32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]) as f64),
            8 => Some(f64::from_le_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ])),
            _ => None,
        }
    }

    /// Canonical sanitized symbol suffix safe for LLVM IR and Kova KIR identifiers.
    pub fn sanitized_symbol(&self) -> String {
        self.name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
            .collect()
    }
}

fn eval_const_scalar_int(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Bool(b) => Some(if *b { 1 } else { 0 }),
        ExprKind::Unary { op: UnOp::Neg, expr } => eval_const_scalar_int(expr).map(|v| v.wrapping_neg()),
        ExprKind::Unary { op: UnOp::BitNot, expr } => eval_const_scalar_int(expr).map(|v| !v),
        ExprKind::Cast { expr, .. } => eval_const_scalar_int(expr),
        _ => None,
    }
}

fn eval_const_scalar_float(e: &Expr) -> Option<f64> {
    match &e.kind {
        ExprKind::Float(x) => Some(*x),
        ExprKind::Int(n) => Some(*n as f64),
        ExprKind::Unary { op: UnOp::Neg, expr } => eval_const_scalar_float(expr).map(|v| -v),
        ExprKind::Cast { expr, .. } => eval_const_scalar_float(expr),
        _ => None,
    }
}

/// Extracts a packed little-endian `.rodata` array spec from an immutable `const` declaration
/// of scalar fixed-size array type (`[UInt8; N]`, `[Int32; N]`, `[Int; N]`, `[Float64; N]`, etc.).
pub fn extract_rodata_array_spec(c: &ConstDecl) -> Option<RodataArraySpec> {
    if c.is_mutable_static() {
        return None;
    }
    let TypeExpr::Array { elem, len, .. } = &c.ty else {
        return None;
    };
    if *len == 0 || *len > 65_536 {
        return None;
    }
    let TypeExpr::Named { name: elem_ty_name, args, .. } = elem.as_ref() else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    let short = elem_ty_name.rsplit('.').next().unwrap_or(elem_ty_name.as_str());
    let (elem_bytes, signed, is_float, is_bool): (u8, bool, bool, bool) = match short {
        "Int8" => (1, true, false, false),
        "UInt8" | "Byte" => (1, false, false, false),
        "Bool" => (1, false, false, true),
        "Int16" => (2, true, false, false),
        "UInt16" => (2, false, false, false),
        "Int32" => (4, true, false, false),
        "UInt32" => (4, false, false, false),
        "Int" | "Int64" | "ISize" => (8, true, false, false),
        "UInt64" | "USize" => (8, false, false, false),
        "Float32" => (4, false, true, false),
        "Float" | "Float64" => (8, false, true, false),
        _ => return None,
    };

    let mut raw_bytes = Vec::with_capacity(*len * elem_bytes as usize);
    let mut push_elem = |e: &Expr| -> Option<()> {
        if is_float {
            let x = eval_const_scalar_float(e)?;
            if elem_bytes == 4 {
                raw_bytes.extend_from_slice(&(x as f32).to_le_bytes());
            } else {
                raw_bytes.extend_from_slice(&x.to_le_bytes());
            }
        } else {
            let n = eval_const_scalar_int(e)?;
            match elem_bytes {
                1 => raw_bytes.push((if is_bool { u8::from(n != 0) } else { n as u8 }) as u8),
                2 => raw_bytes.extend_from_slice(&(n as u16).to_le_bytes()),
                4 => raw_bytes.extend_from_slice(&(n as u32).to_le_bytes()),
                8 => raw_bytes.extend_from_slice(&(n as u64).to_le_bytes()),
                _ => return None,
            }
        }
        Some(())
    };

    match &c.value.kind {
        ExprKind::List(elems) if elems.len() == *len => {
            for e in elems {
                push_elem(e)?;
            }
        }
        ExprKind::ArrayRepeat { value, len: rlen } if *rlen == *len => {
            for _ in 0..*rlen {
                push_elem(value)?;
            }
        }
        _ => return None,
    }

    Some(RodataArraySpec {
        name: c.name.clone(),
        elem_ty_name: short.to_string(),
        elem_bytes,
        signed,
        is_float,
        is_bool,
        len: *len,
        raw_bytes,
    })
}

/// Extracts a string or identifier literal from an attribute argument expression.
pub fn attr_str_or_ident(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Str(s) | ExprKind::Ident(s) => Some(s.clone()),
        _ => None,
    }
}

/// Extracts a string literal from an attribute argument expression.
pub fn attr_str_lit(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

/// Extracts a signed 64-bit integer literal (including negated literals) from an expression.
pub fn attr_int(expr: &Expr) -> Option<i64> {
    match &expr.kind {
        ExprKind::Int(v) => Some(*v),
        ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
            ExprKind::Int(v) => v.checked_neg(),
            _ => None,
        },
        _ => None,
    }
}

fn expr_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Str(s) => Some(s.split('.').map(str::to_string).collect()),
        ExprKind::Ident(s) => Some(vec![s.clone()]),
        ExprKind::Field { target, field } => {
            let mut segs = expr_dotted_path(target)?;
            segs.push(field.clone());
            Some(segs)
        }
        ExprKind::TupleIndex { target, index } => {
            let mut segs = expr_dotted_path(target)?;
            segs.push(index.to_string());
            Some(segs)
        }
        _ => None,
    }
}

/// Extracts a string, identifier, dotted field path, or list of them from an attribute argument.
pub fn attr_str_list(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Str(s) | ExprKind::Ident(s) => Some(vec![s.clone()]),
        ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
            Some(vec![expr_dotted_path(expr)?.join(".")])
        }
        ExprKind::List(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(expr_dotted_path(e)?.join("."));
            }
            Some(out)
        }
        _ => None,
    }
}

/// Integer interval bounds extracted from simple `where` refinement predicates.
#[derive(Default, Clone, Copy, Debug)]
pub struct IntRangeBounds {
    pub min: Option<i64>,
    pub max: Option<i64>,
    pub has_non_const_pred: bool,
}

impl IntRangeBounds {
    pub fn intersect_min(&mut self, v: i64) {
        self.min = Some(match self.min {
            Some(cur) => cur.max(v),
            None => v,
        });
    }
    pub fn intersect_max(&mut self, v: i64) {
        self.max = Some(match self.max {
            Some(cur) => cur.min(v),
            None => v,
        });
    }
    pub fn merge(&mut self, other: IntRangeBounds) {
        if let Some(lo) = other.min {
            self.intersect_min(lo);
        }
        if let Some(hi) = other.max {
            self.intersect_max(hi);
        }
        self.has_non_const_pred |= other.has_non_const_pred;
    }
}

/// Extracts conjunctive integer bounds on `var_name` from a refinement predicate expression.
pub fn extract_int_bounds_for_var(expr: &Expr, var_name: &str, out: &mut IntRangeBounds) {
    match &expr.kind {
        ExprKind::Binary { op: BinOp::And, left, right } => {
            extract_int_bounds_for_var(left, var_name, out);
            extract_int_bounds_for_var(right, var_name, out);
        }
        ExprKind::Binary { op, left, right } => {
            let left_is_var = matches!(&left.kind, ExprKind::Ident(s) if s == var_name);
            let right_is_var = matches!(&right.kind, ExprKind::Ident(s) if s == var_name);
            if left_is_var {
                if let Some(k) = attr_int(right) {
                    match op {
                        BinOp::Ge => { out.intersect_min(k); return; }
                        BinOp::Gt => { if let Some(v) = k.checked_add(1) { out.intersect_min(v); return; } }
                        BinOp::Le => { out.intersect_max(k); return; }
                        BinOp::Lt => { if let Some(v) = k.checked_sub(1) { out.intersect_max(v); return; } }
                        BinOp::Eq => { out.intersect_min(k); out.intersect_max(k); return; }
                        _ => {}
                    }
                }
            } else if right_is_var {
                if let Some(k) = attr_int(left) {
                    match op {
                        BinOp::Le => { out.intersect_min(k); return; }
                        BinOp::Lt => { if let Some(v) = k.checked_add(1) { out.intersect_min(v); return; } }
                        BinOp::Ge => { out.intersect_max(k); return; }
                        BinOp::Gt => { if let Some(v) = k.checked_sub(1) { out.intersect_max(v); return; } }
                        BinOp::Eq => { out.intersect_min(k); out.intersect_max(k); return; }
                        _ => {}
                    }
                }
            }
            out.has_non_const_pred = true;
        }
        _ => {
            out.has_non_const_pred = true;
        }
    }
}

/// Collects all named type and `dyn` interface identifiers referenced inside `ty`.
pub fn collect_type_expr_names(ty: &TypeExpr, out: &mut std::collections::BTreeSet<String>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            out.insert(name.clone());
            args.iter().for_each(|a| collect_type_expr_names(a, out));
        }
        TypeExpr::Dyn { interface, args, .. } => {
            out.insert(interface.clone());
            args.iter().for_each(|a| collect_type_expr_names(a, out));
        }
        TypeExpr::Tuple(ts, _) => ts.iter().for_each(|t| collect_type_expr_names(t, out)),
        TypeExpr::Array { elem, .. } => collect_type_expr_names(elem, out),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().for_each(|p| collect_type_expr_names(p, out));
            if let Some(r) = ret {
                collect_type_expr_names(r, out);
            }
        }
    }
}

struct SymbolRefsVisitor<'a> {
    idents: &'a mut std::collections::BTreeSet<String>,
    fields: &'a mut std::collections::BTreeSet<String>,
    ty_names: &'a mut std::collections::BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for SymbolRefsVisitor<'_> {
    fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
        collect_type_expr_names(ty, self.ty_names);
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::LetRecord { fields, .. } => {
                for (fname, _, _) in fields {
                    self.fields.insert(fname.clone());
                }
                walk_stmt(self, stmt);
            }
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
            Stmt::Ghost { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(s) => {
                self.idents.insert(s.clone());
            }
            ExprKind::Field { field, .. } => {
                self.fields.insert(field.clone());
                walk_expr(self, expr);
            }
            ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. } => {
                self.ty_names.insert(name.clone());
                walk_expr(self, expr);
            }
            ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

/// Collects all identifier, field/method name, and type/interface references inside `blk`.
pub fn collect_block_symbol_refs(
    blk: &Block,
    idents: &mut std::collections::BTreeSet<String>,
    fields: &mut std::collections::BTreeSet<String>,
    ty_names: &mut std::collections::BTreeSet<String>,
) {
    SymbolRefsVisitor { idents, fields, ty_names }.visit_block(blk);
}

/// Exhaustively collects all identifier, field/method name, and type/interface references in `expr`.
pub fn collect_expr_symbol_refs(
    expr: &Expr,
    idents: &mut std::collections::BTreeSet<String>,
    fields: &mut std::collections::BTreeSet<String>,
    ty_names: &mut std::collections::BTreeSet<String>,
) {
    SymbolRefsVisitor { idents, fields, ty_names }.visit_expr(expr);
}
