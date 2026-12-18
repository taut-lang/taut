//! CFG-Level Stackless Coroutine State Machine Lowering (`async fn` -> `AsyncCfg`).
//!
//! Supports `await` inside arbitrary control flow: `while`, `for` (pre-lowered to `while`),
//! `if`/`else` (both statement and expression), `match` (with patterns/guards), nested blocks,
//! `break`/`continue`, early `return`, and nested sub-expressions containing `await`, while
//! maintaining exact Perceus RC frame masks for zero-leak suspension & resumption.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast_subst::{rename_idents_in_block, rename_idents_in_expr};
use taut_syntax::ast_visit::{AstVisitor, walk_expr, walk_stmt};
use taut_syntax::*;

use crate::{generic_ty, is_rc_type_expr, named_ty, resolve_alias_ty};

#[derive(Debug, Clone)]
pub struct AsyncCfg {
    pub frame_slots: BTreeMap<String, i64>,
    pub var_types: BTreeMap<String, TypeExpr>,
    pub rc_vars: BTreeSet<String>,
    pub rc_mask: u64,
    pub rc_mask_words: Vec<u64>,
    pub total_slots: i64,
    pub blocks: Vec<AsyncCfgBlock>,
    pub stack_only_vars: BTreeSet<String>,
    pub referenced_vars: BTreeSet<String>,
    pub await_states: BTreeMap<usize, usize>,
    pub preempt_states: BTreeMap<usize, usize>,
    pub live_at_state: Vec<Vec<String>>,
    pub opt_stats: crate::async_frame_opt::AsyncFrameOptStats,
}

#[derive(Debug, Clone)]
pub struct AsyncCfgBlock {
    pub stmts: Vec<Stmt>,
    pub term: AsyncCfgTerm,
}

#[derive(Debug, Clone)]
pub enum AsyncCfgTerm {
    Goto(usize),
    /// Stackless loop back-edge in an `async fn`: fast-path checks global preemption hint,
    /// slow-path checks Per-P preemption / Coop Poll Budget and yields `0` (Pending) with
    /// zero OS stack nesting (`WAIT_KIND_YIELD`) before resuming directly at the loop header.
    PreemptBackEdge(usize),
    Branch {
        cond: Expr,
        then_bb: usize,
        else_bb: usize,
    },
    Await {
        child_expr: Expr,
        bind_var: Option<String>,
        next_bb: usize,
    },
    Return(Option<Expr>),
}

struct AwaitFinder(bool);
impl<'ast> AstVisitor<'ast> for AwaitFinder {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.0 {
            return;
        }
        walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.0 {
            return;
        }
        match &expr.kind {
            ExprKind::Await(_) => self.0 = true,
            ExprKind::Lambda { .. }
            | ExprKind::Quantifier { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. } => {}
            _ => walk_expr(self, expr),
        }
    }
}

pub fn block_contains_await(blk: &Block) -> bool {
    let mut f = AwaitFinder(false);
    f.visit_block(blk);
    f.0
}

pub fn stmt_contains_await(stmt: &Stmt) -> bool {
    let mut f = AwaitFinder(false);
    f.visit_stmt(stmt);
    f.0
}

pub fn expr_contains_await(expr: &Expr) -> bool {
    let mut f = AwaitFinder(false);
    f.visit_expr(expr);
    f.0
}

struct AsyncCfgBuilder<'a> {
    alias_bases: &'a BTreeMap<String, TypeExpr>,
    record_names: &'a BTreeSet<String>,
    enum_names: &'a BTreeSet<String>,
    enum_tags: &'a BTreeMap<String, i64>,
    fn_ret_tys: &'a BTreeMap<String, Option<TypeExpr>>,
    layout_engine: Option<&'a taut_syntax::layout::LayoutEngine>,
    hir: Option<&'a VerifiedHir>,
    frame_slots: BTreeMap<String, i64>,
    var_types: BTreeMap<String, TypeExpr>,
    next_slot: i64,
    next_tmp: usize,
    blocks: Vec<AsyncCfgBlock>,
    cur_bb: usize,
    cur_terminated: bool,
    loop_stack: Vec<(Option<String>, usize, usize)>, // (label, continue_bb, break_bb)
    lift_sync_while_loops: bool,
}

impl<'a> AsyncCfgBuilder<'a> {
    fn alloc_slot(&mut self, name: &str, ty: TypeExpr) -> String {
        if let Some(&_) = self.frame_slots.get(name) {
            if self
                .var_types
                .get(name)
                .is_some_and(|t| t.display_name() == "Any")
                && ty.display_name() != "Any"
            {
                self.var_types.insert(name.to_string(), ty);
            }
            return name.to_string();
        }
        let slot = self.next_slot;
        self.next_slot += 1;
        self.frame_slots.insert(name.to_string(), slot);
        self.var_types.insert(name.to_string(), ty);
        name.to_string()
    }

    fn fresh_slot(&mut self, prefix: &str, ty: TypeExpr) -> String {
        let id = self.next_tmp;
        self.next_tmp += 1;
        let name = format!("__{}_{}", prefix, id);
        self.alloc_slot(&name, ty)
    }

    fn new_block(&mut self) -> usize {
        let id = self.blocks.len();
        self.blocks.push(AsyncCfgBlock {
            stmts: Vec::new(),
            term: AsyncCfgTerm::Return(None),
        });
        id
    }

    fn switch_to(&mut self, bb: usize) {
        self.cur_bb = bb;
        self.cur_terminated = false;
    }

    fn push_stmt(&mut self, stmt: Stmt) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb].stmts.push(stmt);
        }
    }

    fn set_term(&mut self, term: AsyncCfgTerm) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb].term = term;
            self.cur_terminated = true;
        }
    }

    fn resolve_alias_deep(&self, ty: &TypeExpr) -> TypeExpr {
        if self.layout_engine.is_some_and(|le| le.niche_option_spec(ty).is_some()) {
            return ty.clone();
        }
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, version, args, span } => TypeExpr::Named {
                name,
                version,
                args: args.iter().map(|a| self.resolve_alias_deep(a)).collect(),
                span,
            },
            TypeExpr::Dyn { interface, args, span } => TypeExpr::Dyn {
                interface,
                args: args.iter().map(|a| self.resolve_alias_deep(a)).collect(),
                span,
            },
            TypeExpr::Tuple(es, span) => {
                TypeExpr::Tuple(es.iter().map(|e| self.resolve_alias_deep(e)).collect(), span)
            }
            TypeExpr::Fn { params, ret, effects, contract, span } => TypeExpr::Fn {
                params: params.iter().map(|p| self.resolve_alias_deep(p)).collect(),
                ret: ret.as_ref().map(|r| Box::new(self.resolve_alias_deep(r))),
                effects,
                contract,
                span,
            },
            TypeExpr::Array { elem, len, span } => TypeExpr::Array {
                elem: Box::new(self.resolve_alias_deep(&elem)),
                len,
                span,
            },
        }
    }

    fn ty_is_async_usable(&self, ty: &TypeExpr) -> bool {
        if self.layout_engine.is_some_and(|le| le.niche_option_spec(ty).is_some()) {
            return true;
        }
        match ty {
            TypeExpr::Named { name, args, .. } => {
                if matches!(name.as_str(), "Any" | "Self" | "Unit" | "Never") {
                    return false;
                }
                let known = self.record_names.contains(name)
                    || self.enum_names.contains(name)
                    || ScalarKind::from_name(name).is_some()
                    || SimdKind::from_name(name).is_some()
                    || matches!(
                        name.as_str(),
                        "Bool"
                            | "Text"
                            | "Bytes"
                            | "BytesSlice"
                            | "Option"
                            | "Result"
                            | "List"
                            | "Range"
                            | "Array"
                            | "Ptr"
                            | "MutPtr"
                            | "CStr"
                            | "CVoid"
                            | "AtomicInt"
                            | "Mutex"
                            | "Channel"
                            | "Weak"
                            | "Future"
                            | "Cell"
                            | "Span"
                            | "MutSpan"
                    );
                known && args.iter().all(|a| self.ty_is_async_usable(a))
            }
            TypeExpr::Dyn { args, .. } => args.iter().all(|a| self.ty_is_async_usable(a)),
            TypeExpr::Tuple(es, _) => es.iter().all(|e| self.ty_is_async_usable(e)),
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().all(|p| self.ty_is_async_usable(p))
                    && ret.as_ref().is_none_or(|r| self.ty_is_async_usable(r))
            }
            TypeExpr::Array { elem, .. } => self.ty_is_async_usable(elem),
        }
    }

    fn hir_expr_ty(&self, expr: &Expr) -> Option<TypeExpr> {
        if !expr.id.is_valid() {
            return None;
        }
        let raw = self.hir?.expr_type(expr.id)?;
        let resolved = self.resolve_alias_deep(raw);
        self.ty_is_async_usable(&resolved).then_some(resolved)
    }

    fn infer_ty_preferring(&self, orig: &Expr, lowered: &Expr) -> TypeExpr {
        self.hir_expr_ty(orig).unwrap_or_else(|| self.infer_ty(lowered))
    }

    fn infer_ty(&self, expr: &Expr) -> TypeExpr {
        if let ExprKind::Ident(s) = &expr.kind
            && let Some(t) = self.var_types.get(s)
            && t.display_name() != "Any"
        {
            return t.clone();
        }
        if let Some(ty) = self.hir_expr_ty(expr) {
            return ty;
        }
        // Compact fallback for synthetic `NodeId::DUMMY` slots and unverified tests.
        match &expr.kind {
            ExprKind::Int(_) => named_ty("Int"),
            ExprKind::Float(_) => named_ty("Float"),
            ExprKind::Bool(_) => named_ty("Bool"),
            ExprKind::Str(_) => named_ty("Text"),
            ExprKind::Ident(s) => self.var_types.get(s).cloned().unwrap_or_else(|| named_ty("Any")),
            ExprKind::Await(inner) | ExprKind::Unary { expr: inner, .. } if !matches!(expr.kind, ExprKind::Unary { op: UnOp::Not, .. }) => {
                self.infer_ty(inner)
            }
            ExprKind::Unary { op: UnOp::Not, .. } => named_ty("Bool"),
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::RecordLit { name, .. } => named_ty(name),
            ExprKind::List(es) => generic_ty(
                "List",
                vec![es.first().map(|e| self.infer_ty(e)).unwrap_or_else(|| named_ty("Any"))],
            ),
            ExprKind::Tuple(es) => {
                TypeExpr::Tuple(es.iter().map(|e| self.infer_ty(e)).collect(), expr.span)
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    match (fname.as_str(), args.len()) {
                        ("__call_closure", n) if n >= 1 => {
                            if let TypeExpr::Fn { ret: Some(rt), .. } =
                                resolve_alias_ty(&self.infer_ty(&args[0].value), self.alias_bases)
                            {
                                return *rt;
                            }
                        }
                        ("yield_val", 1) => return self.infer_ty(&args[0].value),
                        ("Some", 1) => return generic_ty("Option", vec![self.infer_ty(&args[0].value)]),
                        ("Ok", 1) => {
                            return generic_ty("Result", vec![self.infer_ty(&args[0].value), named_ty("Any")]);
                        }
                        ("Err", 1) => {
                            return generic_ty("Result", vec![named_ty("Any"), self.infer_ty(&args[0].value)]);
                        }
                        _ => {}
                    }
                    if let Some(Some(rt)) = self.fn_ret_tys.get(fname) {
                        return rt.clone();
                    }
                    if let Some(vty) = self.var_types.get(fname)
                        && let TypeExpr::Fn { ret: Some(rt), .. } = resolve_alias_ty(vty, self.alias_bases)
                    {
                        return *rt;
                    }
                }
                named_ty("Any")
            }
            ExprKind::Binary { op, left, .. } => match op {
                BinOp::Concat => named_ty("Text"),
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                | BinOp::And | BinOp::Or | BinOp::Implies => named_ty("Bool"),
                _ => self.infer_ty(left),
            },
            ExprKind::If { then_block, .. }
            | ExprKind::Block(then_block)
            | ExprKind::Unsafe(then_block)
            | ExprKind::Wrapping(then_block) => then_block
                .tail
                .as_deref()
                .map(|t| self.infer_ty(t))
                .unwrap_or_else(|| named_ty("Any")),
            ExprKind::Match { arms, .. } => arms
                .first()
                .map(|a| self.infer_ty(&a.body))
                .unwrap_or_else(|| named_ty("Any")),
            _ => named_ty("Any"),
        }
    }

    fn lower_block(&mut self, blk: &Block, rename: &BTreeMap<String, String>) -> Option<Expr> {
        let mut scope_ren = rename.clone();
        for stmt in &blk.stmts {
            if self.cur_terminated {
                break;
            }
            self.lower_stmt(stmt, &mut scope_ren);
        }
        if self.cur_terminated {
            return None;
        }
        blk.tail
            .as_deref()
            .map(|t| self.lower_expr_to_sync(t, &scope_ren))
    }

    fn lower_stmt(&mut self, stmt: &Stmt, rename: &mut BTreeMap<String, String>) {
        if self.cur_terminated {
            return;
        }
        match stmt {
            Stmt::Let {
                name,
                ty,
                value,
                span,
                ..
            } => {
                let eff_name = if self.frame_slots.contains_key(name)
                    && rename.get(name).map(|s| s.as_str()) != Some(name.as_str())
                {
                    let id = self.next_tmp;
                    self.next_tmp += 1;
                    format!("{}_s{}", name, id)
                } else if rename.contains_key(name) {
                    let id = self.next_tmp;
                    self.next_tmp += 1;
                    format!("{}_s{}", name, id)
                } else {
                    name.clone()
                };
                if let ExprKind::Await(inner) = &value.kind {
                    let child = self.lower_expr_to_sync(inner, rename);
                    let vty = ty.clone().unwrap_or_else(|| {
                        self.hir_expr_ty(inner)
                            .or_else(|| self.hir_expr_ty(value))
                            .unwrap_or_else(|| self.infer_ty(&child))
                    });
                    let slot_name = self.alloc_slot(&eff_name, vty);
                    rename.insert(name.clone(), slot_name.clone());
                    let next_bb = self.new_block();
                    self.set_term(AsyncCfgTerm::Await {
                        child_expr: child,
                        bind_var: Some(slot_name),
                        next_bb,
                    });
                    self.switch_to(next_bb);
                } else {
                    let lv = self.lower_expr_to_sync(value, rename);
                    let vty = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_ty_preferring(value, &lv));
                    let slot_name = self.alloc_slot(&eff_name, vty);
                    rename.insert(name.clone(), slot_name.clone());
                    self.push_stmt(Stmt::Assign {
                        target: Expr {
                            kind: ExprKind::Ident(slot_name),
                            span: *span,
                         id: Default::default() },
                        op: AssignOp::Set,
                        value: lv,
                        span: *span,
                     id: Default::default() });
                }
            }
            Stmt::Assign {
                id,
                target,
                op,
                value,
                span,
            } => {
                let lt = self.lower_expr_to_sync(target, rename);
                let lv = self.lower_expr_to_sync(value, rename);
                self.push_stmt(Stmt::Assign {
                    id: *id,
                    target: lt,
                    op: *op,
                    value: lv,
                    span: *span,
                });
            }
            Stmt::Return { value, .. } => {
                let rv = value
                    .as_ref()
                    .map(|e| self.lower_expr_to_sync(e, rename));
                self.set_term(AsyncCfgTerm::Return(rv));
            }
            Stmt::Break { label, .. } => {
                let target = if let Some(lbl) = label {
                    self.loop_stack
                        .iter()
                        .rev()
                        .find(|(l, _, _)| l.as_deref() == Some(lbl.as_str()))
                        .map(|(_, _, ex)| *ex)
                } else {
                    self.loop_stack.last().map(|(_, _, ex)| *ex)
                };
                if let Some(exit_bb) = target {
                    self.set_term(AsyncCfgTerm::Goto(exit_bb));
                }
            }
            Stmt::Continue { label, .. } => {
                let target = if let Some(lbl) = label {
                    self.loop_stack
                        .iter()
                        .rev()
                        .find(|(l, _, _)| l.as_deref() == Some(lbl.as_str()))
                        .map(|(_, hdr, _)| *hdr)
                } else {
                    self.loop_stack.last().map(|(_, hdr, _)| *hdr)
                };
                if let Some(hdr_bb) = target {
                    self.set_term(AsyncCfgTerm::PreemptBackEdge(hdr_bb));
                }
            }
            Stmt::Assert { cond, proof, span } => {
                if proof.is_some() {
                    // `assert P by { ... }` is statically verified and 0-byte erased at runtime.
                } else {
                    let lc = self.lower_expr_to_sync(cond, rename);
                    self.push_stmt(Stmt::Assert {
                        cond: lc,
                        proof: None,
                        span: *span,
                    });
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
                if !self.lift_sync_while_loops
                    && !expr_contains_await(cond)
                    && !block_contains_await(body)
                {
                    // Synchronous loop — still check if it contains `return` so we lift it to CFG if needed!
                    if !block_contains_return(body) {
                        self.push_stmt(Stmt::While {
                            label: label.clone(),
                            cond: rename_expr(cond, rename),
                            invariants: invariants.iter().map(|e| rename_expr(e, rename)).collect(),
                            decreases: decreases
                .as_deref()
                .map(|e| Box::new(rename_expr(e, rename))),
                            body: rename_block(body, rename),
                            span: *span,
                        });
                        return;
                    }
                }
                let hdr_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();
                self.set_term(AsyncCfgTerm::Goto(hdr_bb));

                self.switch_to(hdr_bb);
                let lc = self.lower_expr_to_sync(cond, rename);
                self.set_term(AsyncCfgTerm::Branch {
                    cond: lc,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });

                self.loop_stack.push((label.clone(), hdr_bb, exit_bb));
                self.switch_to(body_bb);
                let tail_v = self.lower_block(body, rename);
                if let Some(tv) = tail_v {
                    self.push_stmt(Stmt::Expr {
                        expr: tv,
                        is_discard: false,
                        span: body.span,
                    });
                }
                if !self.cur_terminated {
                    self.set_term(AsyncCfgTerm::PreemptBackEdge(hdr_bb));
                }
                self.loop_stack.pop();
                self.switch_to(exit_bb);
            }
            Stmt::Expr {
                expr,
                is_discard,
                span,
            } => {
                if let ExprKind::Await(inner) = &expr.kind {
                    let child = self.lower_expr_to_sync(inner, rename);
                    let next_bb = self.new_block();
                    self.set_term(AsyncCfgTerm::Await {
                        child_expr: child,
                        bind_var: None,
                        next_bb,
                    });
                    self.switch_to(next_bb);
                } else if self.expr_needs_cfg_lift(expr) {
                    let _ = self.lower_expr_to_sync(expr, rename);
                } else {
                    self.push_stmt(Stmt::Expr {
                        expr: rename_expr(expr, rename),
                        is_discard: *is_discard,
                        span: *span,
                    });
                }
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                let tail_v = self.lower_block(body, rename);
                if let Some(tv) = tail_v {
                    self.push_stmt(Stmt::Expr {
                        expr: tv,
                        is_discard: false,
                        span: body.span,
                    });
                }
            }
            Stmt::Ghost { .. } | Stmt::LetTuple { .. } | Stmt::LetRecord { .. } | Stmt::For { .. } => {}
        }
    }

    fn expr_needs_cfg_lift(&self, expr: &Expr) -> bool {
        expr_contains_await(expr)
            || expr_contains_return(expr)
            || (!self.loop_stack.is_empty() && expr_contains_loop_exit(expr))
    }

    /// Lowers any expression (possibly containing `await`, `if`, `match`, `block`, `return`)
    /// into a purely synchronous `Expr` guaranteed to have ZERO `ExprKind::Await`, emitting
    /// any required CFG suspension blocks along the way!
    fn lower_expr_to_sync(&mut self, expr: &Expr, rename: &BTreeMap<String, String>) -> Expr {
        let sp = expr.span;
        if !self.expr_needs_cfg_lift(expr) {
            return rename_expr(expr, rename);
        }
        match &expr.kind {
            ExprKind::Await(inner) => {
                let child = self.lower_expr_to_sync(inner, rename);
                let ty = self
                    .hir_expr_ty(expr)
                    .or_else(|| self.hir_expr_ty(inner))
                    .unwrap_or_else(|| self.infer_ty(&child));
                let tmp = self.fresh_slot("await_v", ty);
                let next_bb = self.new_block();
                self.set_term(AsyncCfgTerm::Await {
                    child_expr: child,
                    bind_var: Some(tmp.clone()),
                    next_bb,
                });
                self.switch_to(next_bb);
                Expr {
                    kind: ExprKind::Ident(tmp),
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                match self.lower_block(b, rename) {
                    Some(t) => t,
                    None => Expr {
                        kind: ExprKind::Int(0),
                        span: sp,
                     id: Default::default() },
                }
            }
            ExprKind::Wrapping(b) => {
                match self.lower_block(b, rename) {
                    Some(t) => Expr {
                        kind: ExprKind::Wrapping(Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(t)),
                            span: sp,
                        }),
                        span: sp,
                        id: expr.id,
                    },
                    None => Expr {
                        kind: ExprKind::Int(0),
                        span: sp,
                        id: Default::default(),
                    },
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let lc = self.lower_expr_to_sync(cond, rename);
                let res_ty = self.infer_ty(expr);
                let res_slot = self.fresh_slot("if_res", res_ty);
                let then_bb = self.new_block();
                let else_bb = self.new_block();
                let join_bb = self.new_block();
                self.set_term(AsyncCfgTerm::Branch {
                    cond: lc,
                    then_bb,
                    else_bb,
                });

                self.switch_to(then_bb);
                let tv = self.lower_block(then_block, rename);
                if !self.cur_terminated {
                    if let Some(v) = tv {
                        self.push_stmt(Stmt::Assign {
                            target: Expr {
                                kind: ExprKind::Ident(res_slot.clone()),
                                span: sp,
                             id: Default::default() },
                            op: AssignOp::Set,
                            value: v,
                            span: sp,
                         id: Default::default() });
                    }
                    self.set_term(AsyncCfgTerm::Goto(join_bb));
                }

                self.switch_to(else_bb);
                if let Some(eb) = else_branch {
                    let ev = self.lower_expr_to_sync(eb, rename);
                    if !self.cur_terminated {
                        self.push_stmt(Stmt::Assign {
                            target: Expr {
                                kind: ExprKind::Ident(res_slot.clone()),
                                span: sp,
                             id: Default::default() },
                            op: AssignOp::Set,
                            value: ev,
                            span: sp,
                         id: Default::default() });
                        self.set_term(AsyncCfgTerm::Goto(join_bb));
                    }
                } else {
                    self.set_term(AsyncCfgTerm::Goto(join_bb));
                }

                self.switch_to(join_bb);
                Expr {
                    kind: ExprKind::Ident(res_slot),
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::Match { scrutinee, arms } => {
                let ls = self.lower_expr_to_sync(scrutinee, rename);
                let scrut_ty = self.infer_ty_preferring(scrutinee, &ls);
                let scrut_slot = self.fresh_slot("m_scrut", scrut_ty.clone());
                self.push_stmt(Stmt::Assign {
                    target: Expr {
                        kind: ExprKind::Ident(scrut_slot.clone()),
                        span: sp,
                     id: Default::default() },
                    op: AssignOp::Set,
                    value: ls,
                    span: sp,
                 id: Default::default() });
                let res_ty = self.infer_ty(expr);
                let res_slot = self.fresh_slot("m_res", res_ty);
                let join_bb = self.new_block();

                for arm in arms {
                    let arm_bb = self.new_block();
                    let next_bb = self.new_block();
                    let mut arm_ren = rename.clone();
                    let mut bind_stmts = Vec::new();
                    let cond = self.build_pattern_match_cond(
                        &arm.patterns,
                        &scrut_slot,
                        &scrut_ty,
                        &mut arm_ren,
                        &mut bind_stmts,
                        arm.span,
                    );
                    if let Some(c) = cond {
                        self.set_term(AsyncCfgTerm::Branch {
                            cond: c,
                            then_bb: arm_bb,
                            else_bb: next_bb,
                        });
                    } else {
                        self.set_term(AsyncCfgTerm::Goto(arm_bb));
                    }

                    self.switch_to(arm_bb);
                    for bs in bind_stmts {
                        self.push_stmt(bs);
                    }
                    if let Some(guard) = &arm.guard {
                        let g_expr = self.lower_expr_to_sync(guard, &arm_ren);
                        let body_bb = self.new_block();
                        self.set_term(AsyncCfgTerm::Branch {
                            cond: g_expr,
                            then_bb: body_bb,
                            else_bb: next_bb,
                        });
                        self.switch_to(body_bb);
                    }
                    let av = self.lower_expr_to_sync(&arm.body, &arm_ren);
                    if !self.cur_terminated {
                        self.push_stmt(Stmt::Assign {
                            target: Expr {
                                kind: ExprKind::Ident(res_slot.clone()),
                                span: arm.span,
                             id: Default::default() },
                            op: AssignOp::Set,
                            value: av,
                            span: arm.span,
                         id: Default::default() });
                        self.set_term(AsyncCfgTerm::Goto(join_bb));
                    }
                    self.switch_to(next_bb);
                }
                if !self.cur_terminated {
                    self.set_term(AsyncCfgTerm::Goto(join_bb));
                }
                self.switch_to(join_bb);
                Expr {
                    kind: ExprKind::Ident(res_slot),
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::Binary { op, left, right } => {
                // Short-circuit `&&` / `||` if RHS contains await!
                if matches!(op, BinOp::And | BinOp::Or) && expr_contains_await(right) {
                    let ll = self.lower_expr_to_sync(left, rename);
                    let res_slot = self.fresh_slot("sc_res", named_ty("Bool"));
                    let rhs_bb = self.new_block();
                    let short_bb = self.new_block();
                    let join_bb = self.new_block();
                    if *op == BinOp::And {
                        self.set_term(AsyncCfgTerm::Branch {
                            cond: ll,
                            then_bb: rhs_bb,
                            else_bb: short_bb,
                        });
                    } else {
                        self.set_term(AsyncCfgTerm::Branch {
                            cond: ll,
                            then_bb: short_bb,
                            else_bb: rhs_bb,
                        });
                    }
                    self.switch_to(short_bb);
                    self.push_stmt(Stmt::Assign {
                        target: Expr {
                            kind: ExprKind::Ident(res_slot.clone()),
                            span: sp,
                         id: Default::default() },
                        op: AssignOp::Set,
                        value: Expr {
                            kind: ExprKind::Bool(*op == BinOp::Or),
                            span: sp,
                         id: Default::default() },
                        span: sp,
                     id: Default::default() });
                    self.set_term(AsyncCfgTerm::Goto(join_bb));
                    self.switch_to(rhs_bb);
                    let lr = self.lower_expr_to_sync(right, rename);
                    if !self.cur_terminated {
                        self.push_stmt(Stmt::Assign {
                            target: Expr {
                                kind: ExprKind::Ident(res_slot.clone()),
                                span: sp,
                             id: Default::default() },
                            op: AssignOp::Set,
                            value: lr,
                            span: sp,
                         id: Default::default() });
                        self.set_term(AsyncCfgTerm::Goto(join_bb));
                    }
                    self.switch_to(join_bb);
                    return Expr {
                        kind: ExprKind::Ident(res_slot),
                        span: sp,
                     id: Default::default() };
                }
                let ll = self.lower_expr_to_sync(left, rename);
                // Spill LHS to a frame slot if RHS will suspend!
                let ll_safe = if expr_contains_await(right) {
                    let lty = self.infer_ty_preferring(left, &ll);
                    let tmp = self.fresh_slot("bin_l", lty);
                    self.push_stmt(Stmt::Assign {
                        target: Expr {
                            kind: ExprKind::Ident(tmp.clone()),
                            span: sp,
                         id: Default::default() },
                        op: AssignOp::Set,
                        value: ll,
                        span: sp,
                     id: Default::default() });
                    Expr {
                        kind: ExprKind::Ident(tmp),
                        span: sp,
                     id: Default::default() }
                } else {
                    ll
                };
                let lr = self.lower_expr_to_sync(right, rename);
                Expr {
                    kind: ExprKind::Binary {
                        op: *op,
                        left: Box::new(ll_safe),
                        right: Box::new(lr),
                    },
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::Unary { op, expr: inner } => Expr {
                kind: ExprKind::Unary {
                    op: *op,
                    expr: Box::new(self.lower_expr_to_sync(inner, rename)),
                },
                span: sp,
             id: Default::default() },
            ExprKind::Cast { expr: inner, ty, mode } => Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(self.lower_expr_to_sync(inner, rename)),
                    ty: ty.clone(),
                    mode: *mode,
                },
                span: sp,
             id: Default::default() },
            ExprKind::MatchPred { scrutinee, patterns } => Expr {
                kind: ExprKind::MatchPred {
                    scrutinee: Box::new(self.lower_expr_to_sync(scrutinee, rename)),
                    patterns: patterns.clone(),
                },
                span: sp,
                id: Default::default(),
            },
            ExprKind::Field { target, field } => Expr {
                kind: ExprKind::Field {
                    target: Box::new(self.lower_expr_to_sync(target, rename)),
                    field: field.clone(),
                },
                span: sp,
             id: Default::default() },
            ExprKind::TupleIndex { target, index } => Expr {
                kind: ExprKind::TupleIndex {
                    target: Box::new(self.lower_expr_to_sync(target, rename)),
                    index: *index,
                },
                span: sp,
             id: Default::default() },
            ExprKind::Index { target, index } => {
                let lt = self.lower_expr_to_sync(target, rename);
                let lt_safe = if expr_contains_await(index) {
                    let tty = self.infer_ty_preferring(target, &lt);
                    let tmp = self.fresh_slot("idx_t", tty);
                    self.push_stmt(Stmt::Assign {
                        target: Expr {
                            kind: ExprKind::Ident(tmp.clone()),
                            span: sp,
                         id: Default::default() },
                        op: AssignOp::Set,
                        value: lt,
                        span: sp,
                     id: Default::default() });
                    Expr {
                        kind: ExprKind::Ident(tmp),
                        span: sp,
                     id: Default::default() }
                } else {
                    lt
                };
                let li = self.lower_expr_to_sync(index, rename);
                Expr {
                    kind: ExprKind::Index {
                        target: Box::new(lt_safe),
                        index: Box::new(li),
                    },
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::Call { callee, args } => {
                let lc = self.lower_expr_to_sync(callee, rename);
                let mut largs = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let later_await = args[i + 1..].iter().any(|x| expr_contains_await(&x.value));
                    let lv = self.lower_expr_to_sync(&a.value, rename);
                    let safe_v = if later_await {
                        let aty = self.infer_ty_preferring(&a.value, &lv);
                        let tmp = self.fresh_slot("arg", aty);
                        self.push_stmt(Stmt::Assign {
                            target: Expr {
                                kind: ExprKind::Ident(tmp.clone()),
                                span: sp,
                             id: Default::default() },
                            op: AssignOp::Set,
                            value: lv,
                            span: sp,
                         id: Default::default() });
                        Expr {
                            kind: ExprKind::Ident(tmp),
                            span: sp,
                         id: Default::default() }
                    } else {
                        lv
                    };
                    largs.push(CallArg {
                        name: a.name.clone(),
                        value: safe_v,
                    });
                }
                Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(lc),
                        args: largs,
                    },
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::List(es) => {
                let mut les = Vec::with_capacity(es.len());
                for (i, e) in es.iter().enumerate() {
                    let later = es[i + 1..].iter().any(expr_contains_await);
                    let lv = self.lower_expr_to_sync(e, rename);
                    les.push(if later {
                        let ty = self.infer_ty_preferring(e, &lv);
                        let tmp = self.fresh_slot("el", ty);
                        self.push_stmt(Stmt::Assign {
                            target: Expr { kind: ExprKind::Ident(tmp.clone()), span: sp , id: Default::default() },
                            op: AssignOp::Set,
                            value: lv,
                            span: sp,
                         id: Default::default() });
                        Expr { kind: ExprKind::Ident(tmp), span: sp , id: Default::default() }
                    } else {
                        lv
                    });
                }
                Expr {
                    kind: ExprKind::List(les),
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::Tuple(es) => {
                let mut les = Vec::with_capacity(es.len());
                for (i, e) in es.iter().enumerate() {
                    let later = es[i + 1..].iter().any(expr_contains_await);
                    let lv = self.lower_expr_to_sync(e, rename);
                    les.push(if later {
                        let ty = self.infer_ty_preferring(e, &lv);
                        let tmp = self.fresh_slot("tup", ty);
                        self.push_stmt(Stmt::Assign {
                            target: Expr { kind: ExprKind::Ident(tmp.clone()), span: sp , id: Default::default() },
                            op: AssignOp::Set,
                            value: lv,
                            span: sp,
                         id: Default::default() });
                        Expr { kind: ExprKind::Ident(tmp), span: sp , id: Default::default() }
                    } else {
                        lv
                    });
                }
                Expr {
                    kind: ExprKind::Tuple(les),
                    span: sp,
                 id: Default::default() }
            }
            ExprKind::RecordLit {
                name,
                version,
                fields,
            } => {
                let mut lfields = Vec::with_capacity(fields.len());
                for (i, (k, v)) in fields.iter().enumerate() {
                    let later = fields[i + 1..].iter().any(|(_, x)| expr_contains_await(x));
                    let lv = self.lower_expr_to_sync(v, rename);
                    let sv = if later {
                        let ty = self.infer_ty_preferring(v, &lv);
                        let tmp = self.fresh_slot("fld", ty);
                        self.push_stmt(Stmt::Assign {
                            target: Expr { kind: ExprKind::Ident(tmp.clone()), span: sp , id: Default::default() },
                            op: AssignOp::Set,
                            value: lv,
                            span: sp,
                         id: Default::default() });
                        Expr { kind: ExprKind::Ident(tmp), span: sp , id: Default::default() }
                    } else {
                        lv
                    };
                    lfields.push((k.clone(), sv));
                }
                Expr {
                    kind: ExprKind::RecordLit {
                        name: name.clone(),
                        version: version.clone(),
                        fields: lfields,
                    },
                    span: sp,
                 id: Default::default() }
            }
            _ => rename_expr(expr, rename),
        }
    }

    fn build_pattern_match_cond(
        &mut self,
        patterns: &[Pattern],
        scrut_slot: &str,
        scrut_ty: &TypeExpr,
        arm_ren: &mut BTreeMap<String, String>,
        bind_stmts: &mut Vec<Stmt>,
        sp: Span,
    ) -> Option<Expr> {
        let mut combined: Option<Expr> = None;
        for pat in patterns {
            let scrut_id = Expr {
                kind: ExprKind::Ident(scrut_slot.to_string()),
                span: sp,
             id: Default::default() };
            let this_cond = match pat {
                Pattern::Wildcard(_) => None,
                Pattern::Ident(v, _) => {
                    if v != "_" {
                        let sname = self.fresh_slot(v, scrut_ty.clone());
                        arm_ren.insert(v.clone(), sname.clone());
                        bind_stmts.push(Stmt::Assign {
                            target: Expr { kind: ExprKind::Ident(sname), span: sp , id: Default::default() },
                            op: AssignOp::Set,
                            value: scrut_id,
                            span: sp,
                         id: Default::default() });
                    }
                    None
                }
                Pattern::Int(n, _) => Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(scrut_id),
                        right: Box::new(Expr { kind: ExprKind::Int(*n), span: sp , id: Default::default() }),
                    },
                    span: sp,
                 id: Default::default() }),
                Pattern::Bool(b, _) => Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(scrut_id),
                        right: Box::new(Expr { kind: ExprKind::Bool(*b), span: sp , id: Default::default() }),
                    },
                    span: sp,
                 id: Default::default() }),
                Pattern::Str(s, _) => Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(scrut_id),
                        right: Box::new(Expr { kind: ExprKind::Str(s.clone()), span: sp , id: Default::default() }),
                    },
                    span: sp,
                 id: Default::default() }),
                Pattern::Variant { name, binding, .. } => {
                    let expected_tag = match name.as_str() {
                        "Err" => Some(0i64),
                        "Ok" => Some(1i64),
                        "None" => Some(2i64),
                        "Some" => Some(3i64),
                        other => self.enum_tags.get(other).copied(),
                    };
                    if let Some(b) = binding {
                        if b != "_" {
                            let payload_ty = match resolve_alias_ty(scrut_ty, self.alias_bases) {
                                TypeExpr::Named { name: sn, args, .. }
                                    if (sn == "Option" && name == "Some" && !args.is_empty())
                                        || (sn == "Result" && name == "Ok" && !args.is_empty()) =>
                                {
                                    args[0].clone()
                                }
                                TypeExpr::Named { name: sn, args, .. }
                                    if sn == "Result" && name == "Err" && args.len() >= 2 =>
                                {
                                    args[1].clone()
                                }
                                _ => named_ty("Any"),
                            };
                            let sname = self.fresh_slot(b, payload_ty);
                            arm_ren.insert(b.clone(), sname.clone());
                            bind_stmts.push(Stmt::Assign {
                                target: Expr { kind: ExprKind::Ident(sname), span: sp , id: Default::default() },
                                op: AssignOp::Set,
                                value: Expr {
                                    kind: ExprKind::TupleIndex {
                                        target: Box::new(scrut_id.clone()),
                                        index: 0,
                                    },
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                             id: Default::default() });
                        }
                    }
                    expected_tag.map(|tag| Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("__rc_tag".into()),
                                        span: sp,
                                     id: Default::default() }),
                                    args: vec![CallArg { name: None, value: scrut_id }],
                                },
                                span: sp,
                             id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(tag), span: sp , id: Default::default() }),
                        },
                        span: sp,
                     id: Default::default() })
                }
                _ => None,
            };
            match (&combined, this_cond) {
                (_, None) => return None,
                (None, Some(c)) => combined = Some(c),
                (Some(prev), Some(c)) => {
                    combined = Some(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Or,
                            left: Box::new(prev.clone()),
                            right: Box::new(c),
                        },
                        span: sp,
                     id: Default::default() });
                }
            }
        }
        combined
    }
}

struct ReturnFinder(bool);
impl<'ast> AstVisitor<'ast> for ReturnFinder {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.0 {
            return;
        }
        if matches!(stmt, Stmt::Return { .. }) {
            self.0 = true;
            return;
        }
        walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.0 || matches!(expr.kind, ExprKind::Lambda { .. }) {
            return;
        }
        walk_expr(self, expr);
    }
}

fn block_contains_return(blk: &Block) -> bool {
    let mut f = ReturnFinder(false);
    f.visit_block(blk);
    f.0
}

fn expr_contains_return(expr: &Expr) -> bool {
    let mut f = ReturnFinder(false);
    f.visit_expr(expr);
    f.0
}

struct LoopExitFinder(bool);
impl<'ast> AstVisitor<'ast> for LoopExitFinder {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.0 {
            return;
        }
        match stmt {
            Stmt::Break { .. } | Stmt::Continue { .. } => self.0 = true,
            // Inner `while`/`for` captures its own `break`/`continue`.
            Stmt::While { cond, .. } => self.visit_expr(cond),
            Stmt::For { iter, .. } => self.visit_expr(iter),
            _ => walk_stmt(self, stmt),
        }
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.0 || matches!(expr.kind, ExprKind::Lambda { .. }) {
            return;
        }
        walk_expr(self, expr);
    }
}

fn expr_contains_loop_exit(expr: &Expr) -> bool {
    let mut f = LoopExitFinder(false);
    f.visit_expr(expr);
    f.0
}

fn rename_block(blk: &Block, rename: &BTreeMap<String, String>) -> Block {
    rename_idents_in_block(blk, rename)
}

fn rename_expr(expr: &Expr, rename: &BTreeMap<String, String>) -> Expr {
    rename_idents_in_expr(expr, rename)
}

pub fn build_async_cfg(
    f: &FnDecl,
    alias_bases: &BTreeMap<String, TypeExpr>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
    enum_tags: &BTreeMap<String, i64>,
    fn_ret_tys: &BTreeMap<String, Option<TypeExpr>>,
) -> AsyncCfg {
    build_async_cfg_inner(
        f,
        alias_bases,
        record_names,
        enum_names,
        enum_tags,
        fn_ret_tys,
        None,
        None,
        false,
    )
}

/// Builds an `AsyncCfg` lifting ALL `while` loops (including await-free CPU-hog loops) into
/// `PreemptBackEdge` states so MIR-only backends emit stackless M:N cooperative preemption hooks.
#[allow(clippy::too_many_arguments)]
pub fn build_async_cfg_preempt_all_loops(
    f: &FnDecl,
    alias_bases: &BTreeMap<String, TypeExpr>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
    enum_tags: &BTreeMap<String, i64>,
    fn_ret_tys: &BTreeMap<String, Option<TypeExpr>>,
    layout_engine: Option<&taut_syntax::layout::LayoutEngine>,
    hir: Option<&VerifiedHir>,
) -> AsyncCfg {
    build_async_cfg_inner(
        f,
        alias_bases,
        record_names,
        enum_names,
        enum_tags,
        fn_ret_tys,
        layout_engine,
        hir,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_async_cfg_inner(
    f: &FnDecl,
    alias_bases: &BTreeMap<String, TypeExpr>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
    enum_tags: &BTreeMap<String, i64>,
    fn_ret_tys: &BTreeMap<String, Option<TypeExpr>>,
    layout_engine: Option<&taut_syntax::layout::LayoutEngine>,
    hir: Option<&VerifiedHir>,
    lift_sync_while_loops: bool,
) -> AsyncCfg {
    let mut builder = AsyncCfgBuilder {
        alias_bases,
        record_names,
        enum_names,
        enum_tags,
        fn_ret_tys,
        layout_engine,
        hir,
        frame_slots: BTreeMap::new(),
        var_types: BTreeMap::new(),
        next_slot: 4,
        next_tmp: 0,
        blocks: Vec::new(),
        cur_bb: 0,
        cur_terminated: false,
        loop_stack: Vec::new(),
        lift_sync_while_loops,
    };
    let entry_bb = builder.new_block();
    builder.switch_to(entry_bb);

    let mut rename = BTreeMap::new();
    let mut param_names = Vec::with_capacity(f.params.len());
    for p in &f.params {
        let s = builder.alloc_slot(&p.name, p.ty.clone());
        param_names.push(s.clone());
        rename.insert(p.name.clone(), s);
    }

    let tail = builder.lower_block(&f.body, &rename);
    if !builder.cur_terminated {
        builder.set_term(AsyncCfgTerm::Return(tail));
    }

    let mut rc_vars = BTreeSet::new();
    for (vname, ty) in &builder.var_types {
        let eff_ty = layout_engine
            .map(|le| le.erase_niche_option_ty(ty))
            .unwrap_or_else(|| ty.clone());
        if is_rc_type_expr(&eff_ty, alias_bases, record_names, enum_names) {
            rc_vars.insert(vname.clone());
        }
    }

    let plan = crate::async_frame_opt::optimize_async_frame(
        &builder.blocks,
        &param_names,
        &builder.var_types,
        &rc_vars,
    );

    AsyncCfg {
        frame_slots: plan.frame_slots,
        var_types: builder.var_types,
        rc_vars,
        rc_mask: plan.rc_mask,
        rc_mask_words: plan.rc_mask_words,
        total_slots: plan.total_slots,
        blocks: builder.blocks,
        stack_only_vars: plan.stack_only_vars,
        referenced_vars: plan.referenced_vars,
        await_states: plan.await_states,
        preempt_states: plan.preempt_states,
        live_at_state: plan.live_at_state,
        opt_stats: plan.stats,
    }
}
