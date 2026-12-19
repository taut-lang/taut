//! Identifier, Var-Ref, Closure-Capture & Const-Inlining Helpers for `taut-verify`.
//! Split from `helpers.rs` (`H15`).

use super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

pub(super) fn is_reserved_verifier_local(name: &str) -> bool {
    matches!(name, "result" | "self") || name.contains("__")
}

struct AllIdentsVisitor<'a>(&'a mut BTreeSet<String>);

impl<'ast> AstVisitor<'ast> for AllIdentsVisitor<'_> {
    fn visit_pattern(&mut self, pat: &'ast Pattern) {
        let mut vars = Vec::new();
        collect_pattern_bound_vars(pat, &mut vars);
        self.0.extend(vars);
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, .. } => {
                self.0.insert(name.clone());
                walk_stmt(self, stmt);
            }
            Stmt::LetTuple { names, .. } => {
                self.0.extend(names.iter().cloned());
                walk_stmt(self, stmt);
            }
            Stmt::LetRecord { fields, .. } => {
                for (_, b, _) in fields {
                    self.0.insert(b.clone());
                }
                walk_stmt(self, stmt);
            }
            Stmt::Phase { target, .. } => {
                self.0.insert(target.clone());
                walk_stmt(self, stmt);
            }
            Stmt::For { binding, iter, body, .. } => {
                match binding {
                    ForBinding::Ident(v) => {
                        self.0.insert(v.clone());
                    }
                    ForBinding::Tuple(vs) => self.0.extend(vs.iter().cloned()),
                }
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
                self.0.insert(s.clone());
            }
            ExprKind::Lambda { params, .. } => {
                for p in params {
                    self.0.insert(p.name.clone());
                }
                walk_expr(self, expr);
            }
            ExprKind::ComptimeFor { binding, .. } => {
                self.0.insert(binding.clone());
                walk_expr(self, expr);
            }
            ExprKind::Quantifier { var, lo, hi, body, .. } => {
                self.0.insert(var.clone());
                self.visit_expr(lo);
                self.visit_expr(hi);
                self.visit_expr(body);
            }
            ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

pub(super) fn collect_all_idents_block(blk: &Block, out: &mut BTreeSet<String>) {
    AllIdentsVisitor(out).visit_block(blk);
}

pub(super) fn collect_all_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    AllIdentsVisitor(out).visit_expr(expr);
}

pub(crate) fn premise_mentions_target(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    target: &str,
) -> bool {
    let mut pvars = BTreeSet::new();
    collect_expr_var_refs(expr, subst, &mut pvars);
    pvars.iter().any(|k| crate::l0::key_matches_var(k, target))
}

pub(super) fn insert_var_and_root(v: &str, out: &mut BTreeSet<String>) {
    out.insert(v.to_string());
    if let Some((root, _)) = v.split_once('.') {
        out.insert(root.to_string());
    }
    for pfx in ["__len__", "__arr__", "__set__", "__view__"] {
        if let Some(rest) = v.strip_prefix(pfx) {
            if rest.starts_with("old__") {
                continue;
            }
            out.insert(rest.to_string());
            if let Some((root, _)) = rest.split_once("__") {
                if !root.is_empty() {
                    out.insert(root.to_string());
                }
            }
        }
    }
}

struct VarRefsVisitor<'a> {
    subst: &'a BTreeMap<String, String>,
    out: &'a mut BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for VarRefsVisitor<'_> {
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
            Stmt::Phase { target, body, .. } => {
                insert_var_and_root(target, self.out);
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
                let name = self.subst.get(s).map(|v| v.as_str()).unwrap_or(s.as_str());
                insert_var_and_root(name, self.out);
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Index { target: arr_t, index } = &target.kind {
                    if let Some(lp) = expr_simple_path(arr_t) {
                        let flat = lp.replace('.', "__");
                        self.out.insert(format!("__arr__{}__f_{}", flat, field));
                        self.out.insert(format!("__len__{}", flat));
                    } else if let ExprKind::Old(inner_t) = &arr_t.kind
                        && let Some(lp) = expr_simple_path(inner_t)
                    {
                        let flat = lp.replace('.', "__");
                        self.out.insert(format!("__arr__old__{}__f_{}", flat, field));
                        self.out.insert(format!("__len__old__{}", flat));
                    }
                    self.visit_expr(arr_t);
                    self.visit_expr(index);
                    return;
                }
                if let Some(full) = expr_simple_path(expr)
                    && let Some((root, rest)) = full.split_once('.')
                {
                    let base = self.subst.get(root).map(|s| s.as_str()).unwrap_or(root);
                    insert_var_and_root(&format!("{}.{}", base, rest), self.out);
                }
                if let ExprKind::Ident(b) = &target.kind {
                    let base = self.subst.get(b).map(|s| s.as_str()).unwrap_or(b.as_str());
                    insert_var_and_root(&format!("{}.{}", base, field), self.out);
                    insert_var_and_root(base, self.out);
                } else {
                    self.visit_expr(target);
                }
            }
            ExprKind::Old(inner) => {
                let mut inner_refs = BTreeSet::new();
                VarRefsVisitor {
                    subst: self.subst,
                    out: &mut inner_refs,
                }
                .visit_expr(inner);
                for r in inner_refs {
                    if let Some(rest) = r.strip_prefix("__len__") {
                        if rest.starts_with("old__") {
                            self.out.insert(r);
                        } else {
                            self.out.insert(format!("__len__old__{}", rest));
                        }
                    } else if let Some(rest) = r.strip_prefix("__arr__") {
                        if rest.starts_with("old__") {
                            self.out.insert(r);
                        } else {
                            self.out.insert(format!("__arr__old__{}", rest));
                        }
                    } else if let Some(rest) = r.strip_prefix("__set__") {
                        if rest.starts_with("old__") {
                            self.out.insert(r);
                        } else {
                            self.out.insert(format!("__set__old__{}", rest));
                        }
                    } else if let Some(rest) = r.strip_prefix("__view__") {
                        if rest.starts_with("old__") {
                            self.out.insert(r);
                        } else {
                            self.out.insert(format!("__view__old__{}", rest));
                        }
                    } else if r.starts_with("old__") {
                        self.out.insert(r);
                    } else {
                        self.out.insert(format!("old__{}", r.replace('.', "__")));
                        self.out.insert(r);
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                if is_list_view_call_expr(callee, args.len()) {
                    if let ExprKind::Old(inner_t) = &args[0].value.kind
                        && let Some(lp) = expr_simple_path(inner_t)
                    {
                        let flat = lp.replace('.', "__");
                        self.out.insert(format!("__view__old__{}", flat));
                        self.out.insert(format!("__arr__old__{}", flat));
                        self.out.insert(format!("__len__old__{}", flat));
                    } else if let Some(lp) = expr_simple_path(&args[0].value) {
                        let flat = lp.replace('.', "__");
                        self.out.insert(format!("__view__{}", flat));
                        self.out.insert(format!("__arr__{}", flat));
                        self.out.insert(format!("__len__{}", flat));
                    }
                }
                if matches!(&callee.kind, ExprKind::Ident(f) if f == "len" || f == "bytes_len")
                    && args.len() == 1
                {
                    if let Some(lp) = expr_simple_path(&args[0].value) {
                        self.out.insert(format!("__len__{}", lp.replace('.', "__")));
                    }
                } else if let ExprKind::Field { target, field } = &callee.kind {
                    if matches!(field.as_str(), "len" | "byte_len" | "is_empty") && args.is_empty()
                    {
                        if let Some(lp) = expr_simple_path(target) {
                            self.out.insert(format!("__len__{}", lp.replace('.', "__")));
                        }
                    } else if matches!(
                        field.as_str(),
                        "read_u16_le"
                            | "read_u16_be"
                            | "read_u32_le"
                            | "read_u32_be"
                            | "read_u64_le"
                            | "read_u64_be"
                            | "get"
                    ) && args.len() == 1
                        && let Some(lp) = expr_simple_path(target)
                    {
                        let flat = lp.replace('.', "__");
                        self.out.insert(format!("__arr__{}", flat));
                        self.out.insert(format!("__len__{}", flat));
                        if field == "get" {
                            self.out.insert(format!("__set__{}", flat));
                            self.out.insert(format!("__arr__map__{}", flat));
                        }
                    } else if matches!(field.as_str(), "contains_key" | "has")
                        && args.len() == 1
                        && let Some(lp) = expr_simple_path(target)
                    {
                        let flat = lp.replace('.', "__");
                        self.out.insert(format!("__set__{}", flat));
                    } else if field == "get_or"
                        && args.len() == 2
                        && let Some(lp) = expr_simple_path(target)
                    {
                        let flat = lp.replace('.', "__");
                        self.out.insert(format!("__set__{}", flat));
                        self.out.insert(format!("__arr__map__{}", flat));
                    }
                    self.visit_expr(callee);
                } else if !matches!(&callee.kind, ExprKind::Ident(_)) {
                    self.visit_expr(callee);
                }
                for a in args {
                    self.visit_expr(&a.value);
                }
            }
            ExprKind::Index { target, index } => {
                if let Some(lp) = expr_simple_path(target) {
                    let ak = if lp.starts_with("__arr__") {
                        lp
                    } else {
                        format!("__arr__{}", lp.replace('.', "__"))
                    };
                    self.out.insert(ak);
                } else if let ExprKind::Old(inner_t) = &target.kind
                    && let Some(lp) = expr_simple_path(inner_t)
                {
                    let flat = lp.replace('.', "__");
                    self.out.insert(format!("__arr__old__{}", flat));
                    self.out.insert(format!("__len__old__{}", flat));
                }
                self.visit_expr(target);
                self.visit_expr(index);
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.visit_expr(lo);
                self.visit_expr(hi);
                self.visit_expr(body);
            }
            ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

pub(super) fn collect_expr_var_refs(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    VarRefsVisitor { subst, out }.visit_expr(expr);
}

pub(super) fn is_untyped_int_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) => true,
        ExprKind::Unary {
            op: UnOp::Neg | UnOp::BitNot,
            expr: inner,
        } => is_untyped_int_expr(inner),
        ExprKind::Binary { op, left, right }
            if matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr
            ) =>
        {
            is_untyped_int_expr(left) && is_untyped_int_expr(right)
        }
        _ => false,
    }
}

pub(super) fn is_untyped_float_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Float(_) => true,
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => is_untyped_float_expr(inner),
        _ => false,
    }
}

pub(super) fn strip_pkg_prefix(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("__p") {
        if let Some(idx) = rest.find("__") {
            if idx > 0 && rest[..idx].bytes().all(|b| b.is_ascii_digit()) {
                return &rest[idx + 2..];
            }
        }
    }
    name
}

pub(super) fn root_assign_ident(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, .. }
        | ExprKind::Index { target, .. }
        | ExprKind::TupleIndex { target, .. } => root_assign_ident(target),
        _ => None,
    }
}

struct CapturedIdentsVisitor<'a> {
    bound: &'a mut BTreeSet<String>,
    out: &'a mut BTreeSet<String>,
    mutated_only: bool,
}

impl<'ast> AstVisitor<'ast> for CapturedIdentsVisitor<'_> {
    fn visit_block(&mut self, block: &'ast Block) {
        let saved = self.bound.clone();
        walk_block(self, block);
        *self.bound = saved;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                self.bound.insert(name.clone());
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                self.bound.extend(names.iter().cloned());
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    self.bound.insert(b.clone());
                }
            }
            Stmt::Assign { target, value, .. } => {
                if self.mutated_only
                    && let Some(root) = root_assign_ident(target)
                    && !self.bound.contains(&root)
                {
                    self.out.insert(root);
                }
                self.visit_expr(target);
                self.visit_expr(value);
            }
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { binding, iter, body, .. } => {
                self.visit_expr(iter);
                let saved = self.bound.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        self.bound.insert(v.clone());
                    }
                    ForBinding::Tuple(vs) => self.bound.extend(vs.iter().cloned()),
                }
                self.visit_block(body);
                *self.bound = saved;
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(s) => {
                if !self.mutated_only && !self.bound.contains(s) {
                    self.out.insert(s.clone());
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    let saved = self.bound.clone();
                    for p in &arm.patterns {
                        collect_pattern_bindings(p, self.bound);
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    *self.bound = saved;
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                let saved = self.bound.clone();
                for p in params {
                    self.bound.insert(p.name.clone());
                }
                self.visit_expr(body);
                *self.bound = saved;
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

pub(super) fn collect_mutated_captured_idents_expr(
    expr: &Expr,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    CapturedIdentsVisitor { bound, out, mutated_only: true }.visit_expr(expr);
}

pub(super) fn collect_captured_idents_expr(
    expr: &Expr,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    CapturedIdentsVisitor { bound, out, mutated_only: false }.visit_expr(expr);
}

pub(super) fn collect_captured_idents_block(
    blk: &Block,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    CapturedIdentsVisitor { bound, out, mutated_only: false }.visit_block(blk);
}

pub(super) fn inline_int_consts_in_block(
    blk: &mut Block,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    bound: &BTreeSet<String>,
) {
    let mut local_bound = bound.clone();
    for s in &mut blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                inline_int_consts_in_expr(value, consts, &local_bound);
                if name != "_" {
                    local_bound.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                inline_int_consts_in_expr(value, consts, &local_bound);
                for n in names {
                    if n != "_" {
                        local_bound.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                inline_int_consts_in_expr(value, consts, &local_bound);
                for (_, b, _) in fields {
                    if b != "_" {
                        local_bound.insert(b.clone());
                    }
                }
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Expr { expr: e, .. }
            | Stmt::Assert { cond: e, .. } => {
                inline_int_consts_in_expr(e, consts, &local_bound);
            }
            Stmt::Assign { value, .. } => {
                inline_int_consts_in_expr(value, consts, &local_bound);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                inline_int_consts_in_expr(cond, consts, &local_bound);
                for inv in invariants {
                    inline_int_consts_in_expr(inv, consts, &local_bound);
                }
                if let Some(dec) = decreases {
                    inline_int_consts_in_expr(dec, consts, &local_bound);
                }
                inline_int_consts_in_block(body, consts, &local_bound);
            }
            Stmt::For { binding, iter, body, .. } => {
                inline_int_consts_in_expr(iter, consts, &local_bound);
                let mut loop_bound = local_bound.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        if v != "_" {
                            loop_bound.insert(v.clone());
                        }
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            if v != "_" {
                                loop_bound.insert(v.clone());
                            }
                        }
                    }
                }
                inline_int_consts_in_block(body, consts, &loop_bound);
            }
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        inline_int_consts_in_expr(t, consts, &local_bound);
    }
}

pub(super) fn inline_int_consts_in_expr(
    expr: &mut Expr,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    bound: &BTreeSet<String>,
) {
    if let ExprKind::Ident(name) = &expr.kind {
        if !bound.contains(name) {
            if let Some((_, Some(iv), _)) = consts.get(name) {
                expr.kind = ExprKind::Int(*iv);
                return;
            }
        }
    }
    match &mut expr.kind {
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            inline_int_consts_in_expr(left, consts, bound);
            inline_int_consts_in_expr(right, consts, bound);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e) => inline_int_consts_in_expr(e, consts, bound),
        ExprKind::Call { args, .. } => {
            for a in args {
                inline_int_consts_in_expr(&mut a.value, consts, bound);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            inline_int_consts_in_expr(cond, consts, bound);
            inline_int_consts_in_block(then_block, consts, bound);
            if let Some(eb) = else_branch {
                inline_int_consts_in_expr(eb, consts, bound);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            inline_int_consts_in_expr(scrutinee, consts, bound);
            for a in arms {
                let mut arm_bound = bound.clone();
                for p in &a.patterns {
                    collect_pattern_bindings(p, &mut arm_bound);
                }
                if let Some(g) = &mut a.guard {
                    inline_int_consts_in_expr(g, consts, &arm_bound);
                }
                inline_int_consts_in_expr(&mut a.body, consts, &arm_bound);
            }
        }
        ExprKind::Block(b) => inline_int_consts_in_block(b, consts, bound),
        ExprKind::Lambda { params, body, .. } => {
            let mut lam_bound = bound.clone();
            for p in params {
                if p.name != "_" {
                    lam_bound.insert(p.name.clone());
                }
            }
            inline_int_consts_in_expr(body, consts, &lam_bound);
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            inline_int_consts_in_expr(lo, consts, bound);
            inline_int_consts_in_expr(hi, consts, bound);
            let mut q_bound = bound.clone();
            q_bound.insert(var.clone());
            inline_int_consts_in_expr(body, consts, &q_bound);
        }
        _ => {}
    }
}

pub(crate) fn expr_simple_path(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let base = expr_simple_path(target)?;
            Some(format!("{}.{}", base, field))
        }
        _ => None,
    }
}

pub(super) fn expr_mentions_self_field(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Field { target, .. } => {
            matches!(&target.kind, ExprKind::Ident(s) if s == "self") || expr_mentions_self_field(target)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_self_field(left) || expr_mentions_self_field(right)
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            expr_mentions_self_field(inner)
        }
        ExprKind::Call { callee, args } => {
            expr_mentions_self_field(callee) || args.iter().any(|a| expr_mentions_self_field(&a.value))
        }
        ExprKind::Index { target, index } => {
            expr_mentions_self_field(target) || expr_mentions_self_field(index)
        }
        _ => false,
    }
}

pub(super) fn substitute_self_fields_from_lit(expr: &Expr, fields: &[(String, Expr)]) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Field { target, field } => {
            if matches!(&target.kind, ExprKind::Ident(s) if s == "self") {
                if let Some((_, fval)) = fields.iter().find(|(k, _)| k == field) {
                    return fval.clone();
                }
            }
            ExprKind::Field {
                target: Box::new(substitute_self_fields_from_lit(target, fields)),
                field: field.clone(),
            }
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(substitute_self_fields_from_lit(left, fields)),
            right: Box::new(substitute_self_fields_from_lit(right, fields)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_self_fields_from_lit(inner, fields)),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(substitute_self_fields_from_lit(callee, fields)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: substitute_self_fields_from_lit(&a.value, fields),
                })
                .collect(),
        },
        _ => expr.kind.clone(),
    };
    Expr { kind, span: expr.span , id: Default::default() }
}

fn collect_idents_in_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(v, _) => {
            out.insert(v.clone());
        }
        Pattern::Variant { binding: Some(b), .. } => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_idents_in_pattern(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            out.insert(name.clone());
            collect_idents_in_pattern(pat, out);
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_idents_in_pattern(p, out);
            }
        }
        _ => {}
    }
}

fn collect_idents_in_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Unary { expr: target, .. }
        | ExprKind::Old(target)
        | ExprKind::Cast { expr: target, .. }
        | ExprKind::TryCast { expr: target, .. }
        | ExprKind::Try(target)
        | ExprKind::Await(target)
        | ExprKind::ArrayRepeat { value: target, .. }
        | ExprKind::GenericInst { expr: target, .. } => collect_idents_in_expr(target, out),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_idents_in_expr(left, out);
            collect_idents_in_expr(right, out);
        }
        ExprKind::Call { callee, args } => {
            collect_idents_in_expr(callee, out);
            for a in args {
                collect_idents_in_expr(&a.value, out);
            }
        }
        ExprKind::Quantifier {
            var: qv,
            triggers: trs,
            lo: qlo,
            hi: qhi,
            body: qb,
            ..
        } => {
            out.insert(qv.clone());
            collect_idents_in_expr(qlo, out);
            collect_idents_in_expr(qhi, out);
            for t in trs {
                collect_idents_in_expr(t, out);
            }
            collect_idents_in_expr(qb, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        }
        | ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            collect_idents_in_expr(cond, out);
            collect_idents_in_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_idents_in_expr(eb, out);
            }
        }
        ExprKind::ComptimeFor {
            binding,
            iter,
            body,
        } => {
            out.insert(binding.clone());
            collect_idents_in_expr(iter, out);
            collect_idents_in_block(body, out);
        }
        ExprKind::Block(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => {
            collect_idents_in_block(b, out);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            for item in es {
                collect_idents_in_expr(item, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, fv) in fields {
                collect_idents_in_expr(fv, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_idents_in_expr(base, out);
            for (_, fv) in fields {
                collect_idents_in_expr(fv, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_idents_in_expr(scrutinee, out);
            for arm in arms {
                for p in &arm.patterns {
                    collect_idents_in_pattern(p, out);
                }
                if let Some(g) = &arm.guard {
                    collect_idents_in_expr(g, out);
                }
                collect_idents_in_expr(&arm.body, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            for p in params {
                out.insert(p.name.clone());
            }
            collect_idents_in_expr(body, out);
        }
        _ => {}
    }
}

fn collect_idents_in_stmt(st: &Stmt, out: &mut BTreeSet<String>) {
    match st {
        Stmt::Let { name, value, .. } => {
            out.insert(name.clone());
            collect_idents_in_expr(value, out);
        }
        Stmt::LetTuple { names, value, .. } => {
            for n in names {
                out.insert(n.clone());
            }
            collect_idents_in_expr(value, out);
        }
        Stmt::LetRecord { fields, value, .. } => {
            for (_, b, _) in fields {
                out.insert(b.clone());
            }
            collect_idents_in_expr(value, out);
        }
        Stmt::Assign { target, value, .. } => {
            collect_idents_in_expr(target, out);
            collect_idents_in_expr(value, out);
        }
        Stmt::Expr { expr, .. } => collect_idents_in_expr(expr, out),
        Stmt::Assert { cond, proof, .. } => {
            collect_idents_in_expr(cond, out);
            if let Some(p) = proof {
                collect_idents_in_block(p, out);
            }
        }
        Stmt::Return { value: Some(e), .. } => collect_idents_in_expr(e, out),
        Stmt::Break { value: Some(e), .. } => collect_idents_in_expr(e, out),
        Stmt::Phase { target, body, .. } => {
            out.insert(target.clone());
            collect_idents_in_block(body, out);
        }
        Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
            collect_idents_in_block(body, out);
        }
        Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            collect_idents_in_expr(cond, out);
            for inv in invariants {
                collect_idents_in_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_idents_in_expr(d, out);
            }
            collect_idents_in_block(body, out);
        }
        Stmt::For {
            binding,
            iter,
            step,
            invariants,
            decreases,
            body,
            ..
        } => {
            match binding {
                ForBinding::Ident(v) => {
                    out.insert(v.clone());
                }
                ForBinding::Tuple(vs) => {
                    for v in vs {
                        out.insert(v.clone());
                    }
                }
            }
            collect_idents_in_expr(iter, out);
            if let Some(s) = step {
                collect_idents_in_expr(s, out);
            }
            for inv in invariants {
                collect_idents_in_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_idents_in_expr(d, out);
            }
            collect_idents_in_block(body, out);
        }
        Stmt::Return { value: None, .. }
        | Stmt::Break { value: None, .. }
        | Stmt::Continue { .. } => {}
    }
}

fn collect_idents_in_block(b: &Block, out: &mut BTreeSet<String>) {
    for st in &b.stmts {
        collect_idents_in_stmt(st, out);
    }
    if let Some(t) = &b.tail {
        collect_idents_in_expr(t, out);
    }
}

fn pick_fresh_alpha(var: &str, avoid: &mut BTreeSet<String>) -> String {
    let mut k = 0usize;
    loop {
        let cand = format!("__alpha_{}_{}", var, k);
        if avoid.insert(cand.clone()) {
            return cand;
        }
        k += 1;
    }
}

pub(super) fn type_expr_is_definitely_non_callable(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { name, .. } => matches!(
            name.as_str(),
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "CSize"
                | "Byte" | "CInt" | "CUInt"
                | "Float" | "Float16" | "BFloat16" | "Float32" | "Float64"
                | "Bool" | "Char" | "Text" | "Unit"
                | "List" | "Option" | "Result" | "Map" | "Set" | "Bytes" | "Range"
        ),
        TypeExpr::Tuple(_, _) | TypeExpr::Array { .. } => true,
        _ => false,
    }
}

pub(super) fn non_callable_idents_from_params(params: &[ParamDecl]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in params {
        if type_expr_is_definitely_non_callable(&p.ty) {
            out.insert(p.name.clone());
        }
    }
    out
}

pub(super) fn non_callable_idents_from_fn_decl(f: &FnDecl) -> BTreeSet<String> {
    let mut out = non_callable_idents_from_params(&f.params);
    if f.ret_ty
        .as_ref()
        .is_some_and(type_expr_is_definitely_non_callable)
    {
        out.insert("result".to_string());
    }
    out
}

pub(super) fn non_callable_idents_from_type_map(
    var_types: &BTreeMap<String, TypeExpr>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (name, ty) in var_types {
        if type_expr_is_definitely_non_callable(ty) {
            out.insert(name.clone());
        }
    }
    out
}

struct SubstEnv<'a> {
    map: &'a BTreeMap<String, Expr>,
    binder_renames: &'a BTreeMap<String, String>,
    non_callable: &'a BTreeSet<String>,
    repl_non_callable: &'a BTreeSet<String>,
}

impl<'a> SubstEnv<'a> {
    fn new(
        map: &'a BTreeMap<String, Expr>,
        binder_renames: &'a BTreeMap<String, String>,
        non_callable: &'a BTreeSet<String>,
        repl_non_callable: &'a BTreeSet<String>,
    ) -> Self {
        Self {
            map,
            binder_renames,
            non_callable,
            repl_non_callable,
        }
    }
}

pub(super) fn expr_is_definitely_non_callable_in_scope(
    expr: &Expr,
    non_callable: &BTreeSet<String>,
) -> bool {
    let (empty_map, empty_renames) = (BTreeMap::new(), BTreeMap::new());
    let env = SubstEnv::new(&empty_map, &empty_renames, non_callable, non_callable);
    expr_is_definitely_non_callable(expr, &env)
}

fn expr_is_definitely_non_callable(expr: &Expr, env: &SubstEnv<'_>) -> bool {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::List(_)
        | ExprKind::Tuple(_)
        | ExprKind::ArrayRepeat { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Unary { .. }
        | ExprKind::Range { .. }
        | ExprKind::Quantifier { .. } => true,
        ExprKind::Ident(name) => {
            if env.binder_renames.contains_key(name) {
                return false;
            }
            env.non_callable.contains(name)
                || env.map.get(name).is_some_and(|rep| {
                    let (empty_map, empty_renames) = (BTreeMap::new(), BTreeMap::new());
                    let repl_env = SubstEnv::new(
                        &empty_map,
                        &empty_renames,
                        env.repl_non_callable,
                        env.repl_non_callable,
                    );
                    expr_is_definitely_non_callable(rep, &repl_env)
                })
        }
        ExprKind::TupleIndex { target, index } => match &target.kind {
            ExprKind::Tuple(es) => es
                .get(*index)
                .is_some_and(|e| expr_is_definitely_non_callable(e, env)),
            _ => false,
        },
        ExprKind::Block(blk) if blk.stmts.is_empty() => blk
            .tail
            .as_deref()
            .is_some_and(|t| expr_is_definitely_non_callable(t, env)),
        ExprKind::Cast { ty, .. } => type_expr_is_definitely_non_callable(ty),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn bind_capture_avoiding_batch(
    names: &[String],
    callable_flags: &[bool],
    span: Span,
    rest_stmts: &[Stmt],
    rest_tail: Option<&Expr>,
    extra_exprs: &[&Expr],
    cur_map: &mut BTreeMap<String, Expr>,
    binder_renames: &mut BTreeMap<String, String>,
    non_callable: &mut BTreeSet<String>,
) -> Vec<String> {
    for (idx, n) in names.iter().enumerate() {
        cur_map.remove(n);
        binder_renames.remove(n);
        let is_callable = callable_flags.get(idx).copied().unwrap_or(false);
        if is_callable {
            non_callable.remove(n);
        } else if n != "_" {
            non_callable.insert(n.clone());
        }
    }
    let mut repl_idents = BTreeSet::new();
    for val in cur_map.values() {
        collect_idents_in_expr(val, &mut repl_idents);
    }
    for renamed in binder_renames.values() {
        repl_idents.insert(renamed.clone());
    }
    let mut avoid = repl_idents.clone();
    for n in names {
        avoid.insert(n.clone());
    }
    for st in rest_stmts {
        collect_idents_in_stmt(st, &mut avoid);
    }
    if let Some(t) = rest_tail {
        collect_idents_in_expr(t, &mut avoid);
    }
    for e in extra_exprs {
        collect_idents_in_expr(e, &mut avoid);
    }
    let mut out = Vec::with_capacity(names.len());
    for (idx, n) in names.iter().enumerate() {
        if n != "_" && repl_idents.contains(n) {
            let fresh = pick_fresh_alpha(n, &mut avoid);
            cur_map.insert(
                n.clone(),
                Expr {
                    kind: ExprKind::Ident(fresh.clone()),
                    span,
                    id: Default::default(),
                },
            );
            if callable_flags.get(idx).copied().unwrap_or(false) {
                binder_renames.insert(n.clone(), fresh.clone());
            }
            out.push(fresh);
        } else {
            out.push(n.clone());
        }
    }
    out
}

fn collect_pattern_binders_with_callability(
    pat: &Pattern,
    scrutinee: Option<&Expr>,
    env: &SubstEnv<'_>,
    names: &mut Vec<String>,
    callables: &mut Vec<bool>,
) {
    let mut push_binder = |name: &str, callable: bool| {
        if name == "_" {
            return;
        }
        if let Some(pos) = names.iter().position(|n| n == name) {
            callables[pos] |= callable;
        } else {
            names.push(name.to_string());
            callables.push(callable);
        }
    };
    match pat {
        Pattern::Ident(v, _) => {
            let callable =
                scrutinee.is_none_or(|s| !expr_is_definitely_non_callable(s, env));
            push_binder(v, callable);
        }
        Pattern::Variant { binding: Some(b), .. } => {
            push_binder(b, true);
        }
        Pattern::Tuple(patterns, _) => {
            let elems = scrutinee.and_then(|s| match &s.kind {
                ExprKind::Tuple(es) if es.len() == patterns.len() => Some(es.as_slice()),
                _ => None,
            });
            for (idx, p) in patterns.iter().enumerate() {
                collect_pattern_binders_with_callability(
                    p,
                    elems.and_then(|es| es.get(idx)),
                    env,
                    names,
                    callables,
                );
            }
        }
        Pattern::VariantMulti { patterns, .. } => {
            for p in patterns {
                collect_pattern_binders_with_callability(p, None, env, names, callables);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            let callable =
                scrutinee.is_none_or(|s| !expr_is_definitely_non_callable(s, env));
            push_binder(name, callable);
            collect_pattern_binders_with_callability(pat, scrutinee, env, names, callables);
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_binders_with_callability(p, None, env, names, callables);
            }
        }
        _ => {}
    }
}

fn rename_pattern_binders(pat: &Pattern, renames: &BTreeMap<String, String>) -> Pattern {
    match pat {
        Pattern::Ident(v, sp) => {
            Pattern::Ident(renames.get(v).cloned().unwrap_or_else(|| v.clone()), *sp)
        }
        Pattern::Variant { name, binding, span } => Pattern::Variant {
            name: name.clone(),
            binding: binding
                .as_ref()
                .map(|b| renames.get(b).cloned().unwrap_or_else(|| b.clone())),
            span: *span,
        },
        Pattern::VariantMulti {
            name,
            patterns,
            span,
        } => Pattern::VariantMulti {
            name: name.clone(),
            patterns: patterns
                .iter()
                .map(|p| rename_pattern_binders(p, renames))
                .collect(),
            span: *span,
        },
        Pattern::Bind { name, pat, span } => Pattern::Bind {
            name: renames.get(name).cloned().unwrap_or_else(|| name.clone()),
            pat: Box::new(rename_pattern_binders(pat, renames)),
            span: *span,
        },
        Pattern::Tuple(ps, sp) => Pattern::Tuple(
            ps.iter().map(|p| rename_pattern_binders(p, renames)).collect(),
            *sp,
        ),
        Pattern::Record {
            name,
            fields,
            has_rest,
            span,
        } => Pattern::Record {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(fname, p)| (fname.clone(), rename_pattern_binders(p, renames)))
                .collect(),
            has_rest: *has_rest,
            span: *span,
        },
        other => other.clone(),
    }
}

fn substitute_block_idents_inner(blk: &Block, env: &SubstEnv<'_>) -> Block {
    let mut cur_map = env.map.clone();
    let mut cur_renames = env.binder_renames.clone();
    let mut cur_nc = env.non_callable.clone();
    let repl_nc = env.repl_non_callable;
    let mut out_stmts = Vec::with_capacity(blk.stmts.len());
    for (idx, st) in blk.stmts.iter().enumerate() {
        let rest_stmts = &blk.stmts[idx + 1..];
        let rest_tail = blk.tail.as_deref();
        let new_st = match st {
            Stmt::Let {
                name,
                ty,
                value,
                is_mut,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                let new_val = substitute_expr_idents_inner(value, &cur_env);
                let is_callable = if let Some(t) = ty {
                    !type_expr_is_definitely_non_callable(t)
                } else {
                    !expr_is_definitely_non_callable(value, &cur_env)
                };
                let new_name = bind_capture_avoiding_batch(
                    std::slice::from_ref(name),
                    &[is_callable],
                    *span,
                    rest_stmts,
                    rest_tail,
                    &[],
                    &mut cur_map,
                    &mut cur_renames,
                    &mut cur_nc,
                )
                .pop()
                .unwrap();
                Stmt::Let {
                    name: new_name,
                    ty: ty.clone(),
                    value: new_val,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::LetTuple {
                names,
                ty,
                value,
                is_mut,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                let new_val = substitute_expr_idents_inner(value, &cur_env);
                let callable_flags: Vec<bool> = match &value.kind {
                    ExprKind::Tuple(elems) => (0..names.len())
                        .map(|i| {
                            elems
                                .get(i)
                                .is_none_or(|e| !expr_is_definitely_non_callable(e, &cur_env))
                        })
                        .collect(),
                    _ => vec![true; names.len()],
                };
                let new_names = bind_capture_avoiding_batch(
                    names,
                    &callable_flags,
                    *span,
                    rest_stmts,
                    rest_tail,
                    &[],
                    &mut cur_map,
                    &mut cur_renames,
                    &mut cur_nc,
                );
                Stmt::LetTuple {
                    names: new_names,
                    ty: ty.clone(),
                    value: new_val,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::LetRecord {
                ty,
                fields,
                has_rest,
                value,
                is_mut,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                let new_val = substitute_expr_idents_inner(value, &cur_env);
                let orig_binds: Vec<String> = fields.iter().map(|(_, b, _)| b.clone()).collect();
                let callable_flags = vec![true; orig_binds.len()];
                let new_binds = bind_capture_avoiding_batch(
                    &orig_binds,
                    &callable_flags,
                    *span,
                    rest_stmts,
                    rest_tail,
                    &[],
                    &mut cur_map,
                    &mut cur_renames,
                    &mut cur_nc,
                );
                let new_fields = fields
                    .iter()
                    .zip(new_binds)
                    .map(|((f, _, fsp), nb)| (f.clone(), nb, *fsp))
                    .collect();
                Stmt::LetRecord {
                    ty: ty.clone(),
                    fields: new_fields,
                    has_rest: *has_rest,
                    value: new_val,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::Assign {
                id,
                target,
                op,
                value,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Assign {
                    id: *id,
                    target: substitute_expr_idents_inner(target, &cur_env),
                    op: *op,
                    value: substitute_expr_idents_inner(value, &cur_env),
                    span: *span,
                }
            }
            Stmt::Return { value, span } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Return {
                    value: value
                        .as_ref()
                        .map(|e| substitute_expr_idents_inner(e, &cur_env)),
                    span: *span,
                }
            }
            Stmt::Assert { cond, proof, span } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Assert {
                    cond: substitute_expr_idents_inner(cond, &cur_env),
                    proof: proof
                        .as_ref()
                        .map(|p| substitute_block_idents_inner(p, &cur_env)),
                    span: *span,
                }
            }
            Stmt::Phase { target, body, span } => {
                let new_target = match cur_map.get(target) {
                    Some(Expr {
                        kind: ExprKind::Ident(new_t),
                        ..
                    }) => new_t.clone(),
                    _ => target.clone(),
                };
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Phase {
                    target: new_target,
                    body: substitute_block_idents_inner(body, &cur_env),
                    span: *span,
                }
            }
            Stmt::While {
                label,
                cond,
                invariants,
                decreases,
                body,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::While {
                    label: label.clone(),
                    cond: substitute_expr_idents_inner(cond, &cur_env),
                    invariants: invariants
                        .iter()
                        .map(|inv| substitute_expr_idents_inner(inv, &cur_env))
                        .collect(),
                    decreases: decreases
                        .as_deref()
                        .map(|d| Box::new(substitute_expr_idents_inner(d, &cur_env))),
                    body: substitute_block_idents_inner(body, &cur_env),
                    span: *span,
                }
            }
            Stmt::For {
                label,
                binding,
                iter,
                step,
                invariants,
                decreases,
                body,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                let new_iter = substitute_expr_idents_inner(iter, &cur_env);
                let new_step = step
                    .as_deref()
                    .map(|s| Box::new(substitute_expr_idents_inner(s, &cur_env)));
                let mut loop_map = cur_map.clone();
                let mut loop_renames = cur_renames.clone();
                let mut loop_nc = cur_nc.clone();
                let mut extra_exprs: Vec<&Expr> = invariants.iter().collect();
                if let Some(d) = decreases.as_deref() {
                    extra_exprs.push(d);
                }
                let iter_is_range = matches!(iter.kind, ExprKind::Range { .. });
                let new_binding = match binding {
                    ForBinding::Ident(v) => ForBinding::Ident(
                        bind_capture_avoiding_batch(
                            std::slice::from_ref(v),
                            &[!iter_is_range],
                            *span,
                            &body.stmts,
                            body.tail.as_deref(),
                            &extra_exprs,
                            &mut loop_map,
                            &mut loop_renames,
                            &mut loop_nc,
                        )
                        .pop()
                        .unwrap(),
                    ),
                    ForBinding::Tuple(vs) => ForBinding::Tuple(bind_capture_avoiding_batch(
                        vs,
                        &vec![!iter_is_range; vs.len()],
                        *span,
                        &body.stmts,
                        body.tail.as_deref(),
                        &extra_exprs,
                        &mut loop_map,
                        &mut loop_renames,
                        &mut loop_nc,
                    )),
                };
                let loop_env = SubstEnv::new(&loop_map, &loop_renames, &loop_nc, repl_nc);
                Stmt::For {
                    label: label.clone(),
                    binding: new_binding,
                    iter: new_iter,
                    step: new_step,
                    invariants: invariants
                        .iter()
                        .map(|inv| substitute_expr_idents_inner(inv, &loop_env))
                        .collect(),
                    decreases: decreases
                        .as_deref()
                        .map(|d| Box::new(substitute_expr_idents_inner(d, &loop_env))),
                    body: substitute_block_idents_inner(body, &loop_env),
                    span: *span,
                }
            }
            Stmt::Break { label, value, span } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Break {
                    label: label.clone(),
                    value: value
                        .as_deref()
                        .map(|e| Box::new(substitute_expr_idents_inner(e, &cur_env))),
                    span: *span,
                }
            }
            Stmt::Continue { label, span } => Stmt::Continue {
                label: label.clone(),
                span: *span,
            },
            Stmt::Defer { body, span } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Defer {
                    body: substitute_block_idents_inner(body, &cur_env),
                    span: *span,
                }
            }
            Stmt::Ghost {
                body,
                proof_steps,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Ghost {
                    body: substitute_block_idents_inner(body, &cur_env),
                    proof_steps: proof_steps.clone(),
                    span: *span,
                }
            }
            Stmt::Expr {
                expr,
                is_discard,
                span,
            } => {
                let cur_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
                Stmt::Expr {
                    expr: substitute_expr_idents_inner(expr, &cur_env),
                    is_discard: *is_discard,
                    span: *span,
                }
            }
        };
        out_stmts.push(new_st);
    }
    let tail_env = SubstEnv::new(&cur_map, &cur_renames, &cur_nc, repl_nc);
    Block {
        stmts: out_stmts,
        tail: blk
            .tail
            .as_ref()
            .map(|t| Box::new(substitute_expr_idents_inner(t, &tail_env))),
        span: blk.span,
    }
}

#[cfg(test)]
fn substitute_block_idents(blk: &Block, map: &BTreeMap<String, Expr>) -> Block {
    let (empty_renames, empty_nc) = (BTreeMap::new(), BTreeSet::new());
    substitute_block_idents_inner(blk, &SubstEnv::new(map, &empty_renames, &empty_nc, &empty_nc))
}

#[cfg(test)]
fn substitute_block_idents_with_non_callable(
    blk: &Block,
    map: &BTreeMap<String, Expr>,
    non_callable: &BTreeSet<String>,
) -> Block {
    let empty_renames = BTreeMap::new();
    substitute_block_idents_inner(
        blk,
        &SubstEnv::new(map, &empty_renames, non_callable, non_callable),
    )
}

#[cfg(test)]
fn substitute_expr_idents(expr: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    let (empty_renames, empty_nc) = (BTreeMap::new(), BTreeSet::new());
    substitute_expr_idents_inner(expr, &SubstEnv::new(map, &empty_renames, &empty_nc, &empty_nc))
}

pub(super) fn substitute_expr_idents_with_non_callable(
    expr: &Expr,
    map: &BTreeMap<String, Expr>,
    non_callable: &BTreeSet<String>,
) -> Expr {
    substitute_expr_idents_with_non_callable_env(expr, map, non_callable, non_callable)
}

pub(super) fn substitute_expr_idents_with_non_callable_env(
    expr: &Expr,
    map: &BTreeMap<String, Expr>,
    non_callable: &BTreeSet<String>,
    repl_non_callable: &BTreeSet<String>,
) -> Expr {
    let empty_renames = BTreeMap::new();
    substitute_expr_idents_inner(
        expr,
        &SubstEnv::new(map, &empty_renames, non_callable, repl_non_callable),
    )
}

fn substitute_expr_idents_inner(expr: &Expr, env: &SubstEnv<'_>) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(repl) = env.map.get(s) {
                return repl.clone();
            }
            expr.kind.clone()
        }
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(substitute_expr_idents_inner(target, env)),
            field: field.clone(),
        },
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(substitute_expr_idents_inner(left, env)),
            right: Box::new(substitute_expr_idents_inner(right, env)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_expr_idents_inner(inner, env)),
        },
        ExprKind::Old(inner) => ExprKind::Old(Box::new(substitute_expr_idents_inner(inner, env))),
        ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
            expr: Box::new(substitute_expr_idents_inner(inner, env)),
            ty: ty.clone(),
            mode: *mode,
        },
        ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
            scrutinee: Box::new(substitute_expr_idents_inner(scrutinee, env)),
            patterns: patterns.clone(),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(substitute_expr_idents_inner(target, env)),
            index: Box::new(substitute_expr_idents_inner(index, env)),
        },
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            triggers,
            lo,
            hi,
            body,
        } => {
            let mut inner_map = env.map.clone();
            let mut inner_renames = env.binder_renames.clone();
            let mut inner_nc = env.non_callable.clone();
            let mut extra: Vec<&Expr> = triggers.iter().collect();
            extra.push(body.as_ref());
            let new_var = bind_capture_avoiding_batch(
                std::slice::from_ref(var),
                &[false],
                expr.span,
                &[],
                None,
                &extra,
                &mut inner_map,
                &mut inner_renames,
                &mut inner_nc,
            )
            .pop()
            .unwrap();
            let inner_env = SubstEnv::new(&inner_map, &inner_renames, &inner_nc, env.repl_non_callable);
            ExprKind::Quantifier {
                is_forall: *is_forall,
                var: new_var,
                var_ty: var_ty.clone(),
                triggers: triggers
                    .iter()
                    .map(|t| substitute_expr_idents_inner(t, &inner_env))
                    .collect(),
                lo: Box::new(substitute_expr_idents_inner(lo, env)),
                hi: Box::new(substitute_expr_idents_inner(hi, env)),
                body: Box::new(substitute_expr_idents_inner(body, &inner_env)),
            }
        }
        ExprKind::Lambda {
            params,
            ret_ty,
            body,
        } => {
            let mut lam_map = env.map.clone();
            let mut lam_renames = env.binder_renames.clone();
            let mut lam_nc = env.non_callable.clone();
            let pnames: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
            let pcallable: Vec<bool> = params
                .iter()
                .map(|p| p.ty.as_ref().is_none_or(|t| !type_expr_is_definitely_non_callable(t)))
                .collect();
            let new_names = bind_capture_avoiding_batch(
                &pnames,
                &pcallable,
                expr.span,
                &[],
                Some(body.as_ref()),
                &[],
                &mut lam_map,
                &mut lam_renames,
                &mut lam_nc,
            );
            let lam_env = SubstEnv::new(&lam_map, &lam_renames, &lam_nc, env.repl_non_callable);
            let new_params = params
                .iter()
                .zip(new_names)
                .map(|(p, nm)| LambdaParam {
                    is_inout: p.is_inout,
                    name: nm,
                    ty: p.ty.clone(),
                    span: p.span,
                })
                .collect();
            ExprKind::Lambda {
                params: new_params,
                ret_ty: ret_ty.clone(),
                body: Box::new(substitute_expr_idents_inner(body, &lam_env)),
            }
        }
        ExprKind::Call { callee, args } => {
            let new_callee = match &callee.kind {
                ExprKind::Ident(cname) => {
                    if let Some(renamed) = env.binder_renames.get(cname) {
                        Box::new(Expr {
                            kind: ExprKind::Ident(renamed.clone()),
                            span: callee.span,
                            id: Default::default(),
                        })
                    } else {
                        callee.clone()
                    }
                }
                ExprKind::GenericInst {
                    expr: inner,
                    type_args,
                } => match &inner.kind {
                    ExprKind::Ident(_) => callee.clone(),
                    _ => Box::new(Expr {
                        kind: ExprKind::GenericInst {
                            expr: Box::new(substitute_expr_idents_inner(inner, env)),
                            type_args: type_args.clone(),
                        },
                        span: callee.span,
                        id: Default::default(),
                    }),
                },
                _ => Box::new(substitute_expr_idents_inner(callee, env)),
            };
            ExprKind::Call {
                callee: new_callee,
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: substitute_expr_idents_inner(&a.value, env),
                    })
                    .collect(),
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => ExprKind::If {
            cond: Box::new(substitute_expr_idents_inner(cond, env)),
            then_block: substitute_block_idents_inner(then_block, env),
            else_branch: else_branch
                .as_ref()
                .map(|eb| Box::new(substitute_expr_idents_inner(eb, env))),
        },
        ExprKind::Match { scrutinee, arms } => ExprKind::Match {
            scrutinee: Box::new(substitute_expr_idents_inner(scrutinee, env)),
            arms: arms
                .iter()
                .map(|arm| {
                    let mut arm_map = env.map.clone();
                    let mut arm_renames = env.binder_renames.clone();
                    let mut arm_nc = env.non_callable.clone();
                    let mut pat_binders = Vec::new();
                    let mut pat_callable = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_binders_with_callability(
                            p,
                            Some(scrutinee.as_ref()),
                            env,
                            &mut pat_binders,
                            &mut pat_callable,
                        );
                    }
                    let mut extra: Vec<&Expr> = vec![&arm.body];
                    if let Some(g) = &arm.guard {
                        extra.push(g);
                    }
                    let new_binders = bind_capture_avoiding_batch(
                        &pat_binders,
                        &pat_callable,
                        arm.span,
                        &[],
                        None,
                        &extra,
                        &mut arm_map,
                        &mut arm_renames,
                        &mut arm_nc,
                    );
                    let mut renames = BTreeMap::new();
                    for (old_b, new_b) in pat_binders.into_iter().zip(new_binders) {
                        if old_b != new_b {
                            renames.insert(old_b, new_b);
                        }
                    }
                    let new_patterns = if renames.is_empty() {
                        arm.patterns.clone()
                    } else {
                        arm.patterns
                            .iter()
                            .map(|p| rename_pattern_binders(p, &renames))
                            .collect()
                    };
                    let arm_env = SubstEnv::new(&arm_map, &arm_renames, &arm_nc, env.repl_non_callable);
                    MatchArm {
                        patterns: new_patterns,
                        guard: arm
                            .guard
                            .as_ref()
                            .map(|g| substitute_expr_idents_inner(g, &arm_env)),
                        body: substitute_expr_idents_inner(&arm.body, &arm_env),
                        span: arm.span,
                    }
                })
                .collect(),
        },
        ExprKind::Block(blk) => ExprKind::Block(substitute_block_idents_inner(blk, env)),
        ExprKind::Wrapping(blk) => ExprKind::Wrapping(substitute_block_idents_inner(blk, env)),
        ExprKind::Unsafe(blk) => ExprKind::Unsafe(substitute_block_idents_inner(blk, env)),
        ExprKind::Comptime(blk) => ExprKind::Comptime(substitute_block_idents_inner(blk, env)),
        ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => ExprKind::ComptimeIf {
            cond: Box::new(substitute_expr_idents_inner(cond, env)),
            then_block: substitute_block_idents_inner(then_block, env),
            else_branch: else_branch
                .as_ref()
                .map(|eb| Box::new(substitute_expr_idents_inner(eb, env))),
        },
        ExprKind::ComptimeFor {
            binding,
            iter,
            body,
        } => {
            let new_iter = substitute_expr_idents_inner(iter, env);
            let mut loop_map = env.map.clone();
            let mut loop_renames = env.binder_renames.clone();
            let mut loop_nc = env.non_callable.clone();
            let new_binding = bind_capture_avoiding_batch(
                std::slice::from_ref(binding),
                &[false],
                expr.span,
                &body.stmts,
                body.tail.as_deref(),
                &[],
                &mut loop_map,
                &mut loop_renames,
                &mut loop_nc,
            )
            .pop()
            .unwrap();
            let loop_env = SubstEnv::new(&loop_map, &loop_renames, &loop_nc, env.repl_non_callable);
            ExprKind::ComptimeFor {
                binding: new_binding,
                iter: Box::new(new_iter),
                body: substitute_block_idents_inner(body, &loop_env),
            }
        }
        ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
            value: Box::new(substitute_expr_idents_inner(value, env)),
            len: *len,
        },
        ExprKind::GenericInst {
            expr: inner,
            type_args,
        } => match &inner.kind {
            ExprKind::Ident(_) => expr.kind.clone(),
            _ => ExprKind::GenericInst {
                expr: Box::new(substitute_expr_idents_inner(inner, env)),
                type_args: type_args.clone(),
            },
        },
        ExprKind::MacroCall { name, args } => ExprKind::MacroCall {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| substitute_expr_idents_inner(a, env))
                .collect(),
        },
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(substitute_expr_idents_inner(target, env)),
            index: *index,
        },
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(substitute_expr_idents_inner(start, env)),
            end: Box::new(substitute_expr_idents_inner(end, env)),
        },
        ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
            expr: Box::new(substitute_expr_idents_inner(inner, env)),
            ty: ty.clone(),
        },
        ExprKind::Try(inner) => ExprKind::Try(Box::new(substitute_expr_idents_inner(inner, env))),
        ExprKind::Await(inner) => {
            ExprKind::Await(Box::new(substitute_expr_idents_inner(inner, env)))
        }
        ExprKind::RecordLit {
            name,
            fields,
            version,
        } => ExprKind::RecordLit {
            name: name.clone(),
            version: version.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), substitute_expr_idents_inner(v, env)))
                .collect(),
        },
        ExprKind::RecordUpdate {
            name,
            base,
            fields,
            version,
        } => ExprKind::RecordUpdate {
            name: name.clone(),
            version: version.clone(),
            base: Box::new(substitute_expr_idents_inner(base, env)),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), substitute_expr_idents_inner(v, env)))
                .collect(),
        },
        ExprKind::List(es) => ExprKind::List(
            es.iter()
                .map(|e| substitute_expr_idents_inner(e, env))
                .collect(),
        ),
        ExprKind::Tuple(es) => ExprKind::Tuple(
            es.iter()
                .map(|e| substitute_expr_idents_inner(e, env))
                .collect(),
        ),
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
        id: Default::default(),
    }
}

#[cfg(test)]
#[path = "helpers_idents_tests.rs"]
mod subst_capture_tests;

