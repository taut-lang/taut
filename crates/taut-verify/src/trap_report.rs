//! Residual Runtime-Trap Report (`taut check --report-traps` & LSP Hints/Hover).
//!
//! Audits every runtime trap-check site across checked functions — including concrete generic
//! instantiations — covering array/list/bytes/span bounds checks (reads & `IndexAssignKind`
//! writes), checked integer arithmetic/shifts/negation, integer division/modulo by zero, and
//! narrowing/fallible casts against `CheckReport`'s verified `ProofSet`s with strict per-
//! instantiation proof isolation and authoritative `VerifiedHir` expression types.

use crate::checker::CheckReport;
use crate::db::canonical_std_rel_path;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_syntax::{
    AssignOp, AstVisitor, BinOp, Expr, ExprKind, FnDecl, IndexAssignKind, IndexTargetKind, Item,
    NodeId, Program, ProofSet, ScalarKind, Span, Stmt, TypeAliasDecl, TypeExpr, UnOp, VerifiedHir,
    mangle_mono_fn_name, subst_type_expr, type_expr_contains_any_name, walk_block, walk_expr,
    walk_stmt,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TrapKind {
    BoundsCheck,
    IntOverflow,
    DivByZero,
    NarrowingCast,
}

impl TrapKind {
    pub fn as_str(self) -> &'static str {
        match self {
            TrapKind::BoundsCheck => "bounds_check",
            TrapKind::IntOverflow => "int_overflow",
            TrapKind::DivByZero => "div_by_zero",
            TrapKind::NarrowingCast => "narrowing_cast",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            TrapKind::BoundsCheck => "bounds-check",
            TrapKind::IntOverflow => "int-overflow",
            TrapKind::DivByZero => "div-by-zero",
            TrapKind::NarrowingCast => "narrowing-cast",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResidualTrapSite {
    pub file: String,
    pub file_id: u32,
    pub line: usize,
    pub col: usize,
    pub span_start: usize,
    pub span_end: usize,
    pub function: String,
    pub kind: TrapKind,
    pub op: String,
    pub reason: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrapReportSummary {
    pub total_sites: usize,
    pub eliminated_sites: usize,
    pub residual_sites: usize,
    pub bounds_eliminated: usize,
    pub bounds_residual: usize,
    pub overflow_eliminated: usize,
    pub overflow_residual: usize,
    pub div_zero_eliminated: usize,
    pub div_zero_residual: usize,
    pub cast_eliminated: usize,
    pub cast_residual: usize,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResidualTrapReport {
    pub summary: TrapReportSummary,
    pub residual_traps: Vec<ResidualTrapSite>,
}

impl ResidualTrapReport {
    pub fn render_text(&self) -> String {
        let s = &self.summary;
        let mut out = String::new();
        out.push_str(&format!(
            "Residual Runtime-Trap Report: {}/{} statically eliminated ({} residual)\n",
            s.eliminated_sites, s.total_sites, s.residual_sites
        ));
        out.push_str(&format!(
            "  bounds: {}/{} eliminated ({} residual) | overflow: {}/{} ({} residual) | div-by-zero: {}/{} ({} residual) | narrowing-cast: {}/{} ({} residual)\n",
            s.bounds_eliminated,
            s.bounds_eliminated + s.bounds_residual,
            s.bounds_residual,
            s.overflow_eliminated,
            s.overflow_eliminated + s.overflow_residual,
            s.overflow_residual,
            s.div_zero_eliminated,
            s.div_zero_eliminated + s.div_zero_residual,
            s.div_zero_residual,
            s.cast_eliminated,
            s.cast_eliminated + s.cast_residual,
            s.cast_residual,
        ));
        if self.residual_traps.is_empty() {
            out.push_str("  [OK] 0 residual runtime trap checks\n");
        } else {
            for t in &self.residual_traps {
                out.push_str(&format!(
                    "  {}:{}:{} [{}] in `{}`: `{}` — {}\n",
                    t.file, t.line, t.col, t.kind.label(), t.function, t.op, t.reason
                ));
            }
        }
        out
    }
}

fn named_ty(name: &str) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span: Span::default(),
    }
}

fn active_hir(report: &CheckReport) -> &VerifiedHir {
    if !report.mir.hir.is_empty() {
        &report.mir.hir
    } else {
        &report.semantic.hir
    }
}

struct TrapScanCtx<'a> {
    program: &'a Program,
    report: &'a CheckReport,
    hir: &'a VerifiedHir,
    type_aliases: BTreeMap<String, &'a TypeAliasDecl>,
    discovered_generic_calls: VecDeque<(String, Vec<TypeExpr>)>,
    discovered_method_calls: VecDeque<(TypeExpr, String, Vec<TypeExpr>)>,
    summary: TrapReportSummary,
    residual: Vec<ResidualTrapSite>,
}

impl<'a> TrapScanCtx<'a> {
    fn new(program: &'a Program, report: &'a CheckReport) -> Self {
        let mut type_aliases = BTreeMap::new();
        for item in &program.items {
            if let Item::TypeAlias(ta) = item {
                type_aliases.insert(ta.name.clone(), ta);
            }
        }
        Self {
            program,
            report,
            hir: active_hir(report),
            type_aliases,
            discovered_generic_calls: VecDeque::new(),
            discovered_method_calls: VecDeque::new(),
            summary: TrapReportSummary::default(),
            residual: Vec::new(),
        }
    }

    fn resolve_base_ty(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..16 {
            if let TypeExpr::Named { name, args, .. } = &cur
                && let Some(ta) = self.type_aliases.get(name)
            {
                let mut subst = BTreeMap::new();
                for (tp, ta_arg) in ta.type_params.iter().zip(args.iter()) {
                    subst.insert(tp.clone(), ta_arg.clone());
                }
                cur = subst_type_expr(&ta.base, &subst);
                continue;
            }
            break;
        }
        cur
    }

    fn resolve_scalar_kind(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        let base = self.resolve_base_ty(ty);
        if let TypeExpr::Named { name, args, .. } = base
            && args.is_empty()
        {
            let ptr_width_bits = if self.program.target_cfg.pointer_width == 32 {
                32
            } else {
                64
            };
            return ScalarKind::from_name_for_ptr_width(&name, ptr_width_bits);
        }
        None
    }

    /// Resolves `expr`'s type from authoritative `VerifiedHir` first (applying `subst` for
    /// generic instantiations), with a minimal literal/cast/op fallback for unannotated sites.
    fn resolve_expr_ty(&self, expr: &Expr, subst: &BTreeMap<String, TypeExpr>) -> Option<TypeExpr> {
        if let Some(ty) = self.hir.expr_type(expr.id) {
            return Some(subst_type_expr(ty, subst));
        }
        if let Some(io) = self.hir.index_ops.get(&expr.id) {
            return Some(subst_type_expr(&io.output_ty, subst));
        }
        if let Some(mc) = self.hir.method_calls.get(&expr.id) {
            return Some(subst_type_expr(&mc.ret_ty, subst));
        }
        if let Some(gc) = self.hir.generic_calls.get(&expr.id) {
            return Some(subst_type_expr(&gc.ret_ty, subst));
        }
        if let Some(oc) = self.hir.op_calls.get(&expr.id) {
            return Some(subst_type_expr(&oc.ret_ty, subst));
        }
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::UnitValue { .. } => Some(named_ty("Int")),
            ExprKind::Float(_) => Some(named_ty("Float")),
            ExprKind::Bool(_) => Some(named_ty("Bool")),
            ExprKind::Str(_) => Some(named_ty("Text")),
            ExprKind::Cast { ty, .. } | ExprKind::TryCast { ty, .. } => {
                Some(subst_type_expr(ty, subst))
            }
            ExprKind::Unary {
                op: UnOp::Neg | UnOp::BitNot,
                expr: inner,
            } => self.resolve_expr_ty(inner, subst),
            ExprKind::Binary { left, right, .. } => self
                .resolve_expr_ty(left, subst)
                .or_else(|| self.resolve_expr_ty(right, subst)),
            _ => None,
        }
    }

    fn infer_scalar_kind(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> Option<ScalarKind> {
        self.resolve_expr_ty(expr, subst)
            .and_then(|ty| self.resolve_scalar_kind(&ty))
    }

    fn is_integer_arith_operands(
        &self,
        node_id: NodeId,
        left: &Expr,
        right: &Expr,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        if self.hir.op_calls.contains_key(&node_id) {
            return false;
        }
        let lt = self.resolve_expr_ty(left, subst);
        let rt = self.resolve_expr_ty(right, subst);
        let lk = lt.as_ref().and_then(|t| self.resolve_scalar_kind(t));
        let rk = rt.as_ref().and_then(|t| self.resolve_scalar_kind(t));
        if lk.is_some_and(|k| k.is_float()) || rk.is_some_and(|k| k.is_float()) {
            return false;
        }
        lk.is_some_and(|k| k.is_int()) || rk.is_some_and(|k| k.is_int())
    }

    fn is_narrowing_int_cast(
        &self,
        inner: &Expr,
        dst_ty: &TypeExpr,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        let eff_dst = subst_type_expr(dst_ty, subst);
        let Some(dst_sk) = self.resolve_scalar_kind(&eff_dst) else {
            return false;
        };
        if !dst_sk.is_int() {
            return false;
        }
        let Some(src_sk) = self.infer_scalar_kind(inner, subst) else {
            return false;
        };
        if !src_sk.is_int() {
            return false;
        }
        match (
            src_sk.min_i128(),
            src_sk.max_i128(),
            dst_sk.min_i128(),
            dst_sk.max_i128(),
        ) {
            (Some(smin), Some(smax), Some(dmin), Some(dmax)) => smin < dmin || smax > dmax,
            _ => false,
        }
    }

    /// Strict per-instantiation proof lookup (`inst = None` for non-generic functions,
    /// `inst = Some(canonical_mono_name)` for concrete generic specializations). Never
    /// crosses instantiation boundaries via `contains_any_inst`.
    fn proved_in(set: &ProofSet, id: NodeId, inst: Option<&str>) -> bool {
        id.is_valid() && set.contains_for(id, inst)
    }

    fn file_display(&self, fid: u32) -> String {
        self.program
            .source_files
            .get(fid as usize)
            .cloned()
            .unwrap_or_else(|| "<input>".into())
    }

    fn record_site(
        &mut self,
        fn_disp: &str,
        kind: TrapKind,
        proved: bool,
        span: Span,
        op: impl Into<String>,
        reason: impl Into<String>,
    ) {
        self.summary.total_sites += 1;
        if proved {
            self.summary.eliminated_sites += 1;
            match kind {
                TrapKind::BoundsCheck => self.summary.bounds_eliminated += 1,
                TrapKind::IntOverflow => self.summary.overflow_eliminated += 1,
                TrapKind::DivByZero => self.summary.div_zero_eliminated += 1,
                TrapKind::NarrowingCast => self.summary.cast_eliminated += 1,
            }
        } else {
            self.summary.residual_sites += 1;
            match kind {
                TrapKind::BoundsCheck => self.summary.bounds_residual += 1,
                TrapKind::IntOverflow => self.summary.overflow_residual += 1,
                TrapKind::DivByZero => self.summary.div_zero_residual += 1,
                TrapKind::NarrowingCast => self.summary.cast_residual += 1,
            }
            self.residual.push(ResidualTrapSite {
                file: self.file_display(span.file_id),
                file_id: span.file_id,
                line: span.line,
                col: span.col,
                span_start: span.start,
                span_end: span.end,
                function: fn_disp.to_string(),
                kind,
                op: op.into(),
                reason: reason.into(),
            });
        }
    }

    fn scan_fn_with_subst(
        &mut self,
        f: &FnDecl,
        inst: Option<&str>,
        fn_disp: &str,
        subst: &BTreeMap<String, TypeExpr>,
    ) {
        if f.is_ghost {
            return;
        }
        let mut scanner = FnTrapVisitor {
            ctx: self,
            inst,
            fn_disp,
            subst,
            in_wrapping: false,
        };
        scanner.visit_block(&f.body);
    }
}

struct FnTrapVisitor<'a, 'b> {
    ctx: &'b mut TrapScanCtx<'a>,
    inst: Option<&'b str>,
    fn_disp: &'b str,
    subst: &'b BTreeMap<String, TypeExpr>,
    in_wrapping: bool,
}

impl<'ast> AstVisitor<'ast> for FnTrapVisitor<'_, '_> {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Assign {
                id,
                target,
                op,
                value,
                span,
            } => {
                // Use `hir.index_assigns` (`IndexAssignKind`) for indexed writes instead of
                // misclassifying custom `IndexMut` targets via `hir.index_ops`.
                if let ExprKind::Index {
                    target: rec_target,
                    index,
                } = &target.kind
                {
                    self.visit_expr(rec_target);
                    self.visit_expr(index);
                    let is_user_impl = self
                        .ctx
                        .hir
                        .index_assigns
                        .get(id)
                        .is_some_and(|aop| matches!(aop.kind, IndexAssignKind::UserImpl { .. }));
                    if !is_user_impl && !matches!(index.kind, ExprKind::Range { .. }) {
                        let proved = TrapScanCtx::proved_in(
                            &self.ctx.report.mir.proved_safe_indices,
                            target.id,
                            self.inst,
                        ) || TrapScanCtx::proved_in(
                            &self.ctx.report.mir.proved_safe_indices,
                            *id,
                            self.inst,
                        );
                        self.ctx.record_site(
                            self.fn_disp,
                            TrapKind::BoundsCheck,
                            proved,
                            target.span,
                            "index[]=",
                            "indexed write not statically proved within `0 <= idx < len(target)`",
                        );
                    }
                } else {
                    self.visit_expr(target);
                }
                self.visit_expr(value);
                let eff_wrap =
                    self.in_wrapping || self.ctx.hir.wrapping_arith_nodes.contains(id);
                let is_int_op =
                    self.ctx
                        .is_integer_arith_operands(*id, target, value, self.subst);
                if is_int_op
                    && !eff_wrap
                    && matches!(op, AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet)
                {
                    let proved = TrapScanCtx::proved_in(
                        &self.ctx.report.mir.proved_no_overflow,
                        *id,
                        self.inst,
                    );
                    let sym = match op {
                        AssignOp::AddSet => "+=",
                        AssignOp::SubSet => "-=",
                        AssignOp::MulSet => "*=",
                        _ => "op=",
                    };
                    self.ctx.record_site(
                        self.fn_disp,
                        TrapKind::IntOverflow,
                        proved,
                        *span,
                        sym,
                        "compound integer assignment not statically proved overflow-free",
                    );
                }
                if is_int_op && matches!(op, AssignOp::DivSet) {
                    let proved = TrapScanCtx::proved_in(
                        &self.ctx.report.mir.proved_nonzero_divs,
                        *id,
                        self.inst,
                    );
                    self.ctx.record_site(
                        self.fn_disp,
                        TrapKind::DivByZero,
                        proved,
                        *span,
                        "/=",
                        "compound assignment divisor not statically proved != 0",
                    );
                }
                if is_int_op && matches!(op, AssignOp::ShlSet | AssignOp::ShrSet) {
                    let proved = TrapScanCtx::proved_in(
                        &self.ctx.report.mir.proved_no_overflow,
                        *id,
                        self.inst,
                    );
                    let sym = if matches!(op, AssignOp::ShlSet) { "<<=" } else { ">>=" };
                    self.ctx.record_site(
                        self.fn_disp,
                        TrapKind::IntOverflow,
                        proved,
                        *span,
                        sym,
                        "compound shift count not statically proved within `0 <= shift < bit_width`",
                    );
                }
            }
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            Stmt::Assert { proof: Some(_), .. }
            | Stmt::Ghost { .. }
            | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let Some(gc) = self.ctx.hir.generic_calls.get(&expr.id) {
            let sub_args: Vec<TypeExpr> = gc
                .type_args
                .iter()
                .map(|ta| subst_type_expr(ta, self.subst))
                .collect();
            self.ctx
                .discovered_generic_calls
                .push_back((gc.callee_name.clone(), sub_args));
        }
        if let Some(mc) = self.ctx.hir.method_calls.get(&expr.id) {
            let sub_recv = subst_type_expr(&mc.receiver_ty, self.subst);
            let sub_args: Vec<TypeExpr> = mc
                .type_args
                .iter()
                .map(|ta| subst_type_expr(ta, self.subst))
                .collect();
            self.ctx
                .discovered_method_calls
                .push_back((sub_recv, mc.method_name.clone(), sub_args));
        }
        let eff_wrap = self.in_wrapping || self.ctx.hir.wrapping_arith_nodes.contains(&expr.id);
        match &expr.kind {
            ExprKind::Index { index, .. } => {
                let is_user_impl = self
                    .ctx
                    .hir
                    .index_ops
                    .get(&expr.id)
                    .is_some_and(|op| matches!(op.kind, IndexTargetKind::UserImpl { .. }));
                if !is_user_impl && !matches!(index.kind, ExprKind::Range { .. }) {
                    let proved = TrapScanCtx::proved_in(
                        &self.ctx.report.mir.proved_safe_indices,
                        expr.id,
                        self.inst,
                    );
                    self.ctx.record_site(
                        self.fn_disp,
                        TrapKind::BoundsCheck,
                        proved,
                        expr.span,
                        "index[]",
                        "index not statically proved within `0 <= idx < len(target)`",
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Binary { op, left, right } => {
                if self
                    .ctx
                    .is_integer_arith_operands(expr.id, left, right, self.subst)
                {
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul if !eff_wrap => {
                            let proved = TrapScanCtx::proved_in(
                                &self.ctx.report.mir.proved_no_overflow,
                                expr.id,
                                self.inst,
                            );
                            let sym = match op {
                                BinOp::Add => "+",
                                BinOp::Sub => "-",
                                BinOp::Mul => "*",
                                _ => "op",
                            };
                            self.ctx.record_site(
                                self.fn_disp,
                                TrapKind::IntOverflow,
                                proved,
                                expr.span,
                                sym,
                                "integer arithmetic not statically proved within target width bounds",
                            );
                        }
                        BinOp::Shl | BinOp::Shr => {
                            let proved = TrapScanCtx::proved_in(
                                &self.ctx.report.mir.proved_no_overflow,
                                expr.id,
                                self.inst,
                            );
                            let sym = if matches!(op, BinOp::Shl) { "<<" } else { ">>" };
                            self.ctx.record_site(
                                self.fn_disp,
                                TrapKind::IntOverflow,
                                proved,
                                expr.span,
                                sym,
                                "shift count not statically proved within `0 <= shift < bit_width`",
                            );
                        }
                        BinOp::Div | BinOp::Mod => {
                            let nz_proved = TrapScanCtx::proved_in(
                                &self.ctx.report.mir.proved_nonzero_divs,
                                expr.id,
                                self.inst,
                            );
                            let sym = if matches!(op, BinOp::Div) { "/" } else { "%" };
                            self.ctx.record_site(
                                self.fn_disp,
                                TrapKind::DivByZero,
                                nz_proved,
                                expr.span,
                                sym,
                                "divisor not statically proved != 0",
                            );
                        }
                        _ => {}
                    }
                }
                walk_expr(self, expr);
            }
            ExprKind::Unary { op, expr: inner } => {
                let inner_is_int = !self.ctx.hir.op_calls.contains_key(&expr.id)
                    && self
                        .ctx
                        .infer_scalar_kind(inner, self.subst)
                        .is_some_and(|k| k.is_int());
                if matches!(op, UnOp::Neg)
                    && !eff_wrap
                    && inner_is_int
                    && !matches!(inner.kind, ExprKind::Int(_))
                {
                    let proved = TrapScanCtx::proved_in(
                        &self.ctx.report.mir.proved_no_overflow,
                        expr.id,
                        self.inst,
                    );
                    self.ctx.record_site(
                        self.fn_disp,
                        TrapKind::IntOverflow,
                        proved,
                        expr.span,
                        "unary -",
                        "signed negation not statically proved != MIN",
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Cast {
                expr: inner,
                ty,
                mode,
            } => {
                if !eff_wrap
                    && !matches!(mode, taut_syntax::CastMode::Wrapping)
                    && self.ctx.is_narrowing_int_cast(inner, ty, self.subst)
                {
                    let eff_ty = subst_type_expr(ty, self.subst);
                    let proved = TrapScanCtx::proved_in(
                        &self.ctx.report.mir.infallible_casts,
                        expr.id,
                        self.inst,
                    );
                    self.ctx.record_site(
                        self.fn_disp,
                        TrapKind::NarrowingCast,
                        proved,
                        expr.span,
                        format!("as {}", eff_ty.display_name()),
                        "narrowing integer cast not statically proved truncation-free",
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Wrapping(b) => {
                let prev = self.in_wrapping;
                self.in_wrapping = true;
                walk_block(self, b);
                self.in_wrapping = prev;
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

/// Collects a complete residual runtime-trap report across `program` (including concrete generic
/// instantiations) using the verified `ProofSet`s and `VerifiedHir` in `report`.
/// Set `include_std = false` to focus on user code (matching `taut check`).
pub fn collect_residual_traps(
    program: &Program,
    report: &CheckReport,
    include_std: bool,
) -> ResidualTrapReport {
    let mut ctx = TrapScanCtx::new(program, report);
    let hir = active_hir(report);
    let is_std_fid = |fid: u32| -> bool {
        program
            .source_files
            .get(fid as usize)
            .is_some_and(|p| canonical_std_rel_path(p).is_some())
    };
    let empty_subst = BTreeMap::new();

    // Index generic function & impl templates so we can transitively specialize every concrete
    // instantiation (`outer[Int] -> inner[T] -> inner[Int]`) with exact canonical `ProofKey`
    // isolation and ZERO global type-parameter name collisions!
    let mut generic_fns: BTreeMap<String, &FnDecl> = BTreeMap::new();
    let mut generic_impls: BTreeMap<(String, String), (&taut_syntax::ImplDecl, &FnDecl)> =
        BTreeMap::new();

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !include_std && is_std_fid(f.span.file_id) {
                    continue;
                }
                if f.type_params.is_empty() {
                    ctx.scan_fn_with_subst(f, None, &f.name, &empty_subst);
                } else {
                    generic_fns.insert(f.name.clone(), f);
                }
            }
            Item::Impl(imp) => {
                if !include_std && is_std_fid(imp.span.file_id) {
                    continue;
                }
                let tname = imp.target_ty.display_name();
                let head = tname.split('[').next().unwrap_or(&tname).to_string();
                for m in &imp.methods {
                    if imp.type_params.is_empty() && m.type_params.is_empty() {
                        let disp = format!("{}.{}", head, m.name);
                        ctx.scan_fn_with_subst(m, None, &disp, &empty_subst);
                    } else {
                        generic_impls.insert((head.clone(), m.name.clone()), (imp, m));
                    }
                }
            }
            _ => {}
        }
    }

    // Build a worklist closure over ALL concrete generic function & method instantiations
    // discovered from concrete roots (including transitive calls inside generic bodies after
    // substituting the enclosing template's type parameters!).
    let mut seen_mono_fns: BTreeSet<String> = BTreeSet::new();
    let mut seen_mono_methods: BTreeSet<String> = BTreeSet::new();

    // Track each generic item's OWN type parameters by exact span so concrete HIR calls
    // originating outside scanned user items can seed the worklist without EVER rejecting a
    // concrete nominal type that happens to share a name with an unrelated generic parameter.
    let mut generic_item_scopes: Vec<(u32, usize, usize, BTreeSet<String>)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) if !f.type_params.is_empty() => {
                generic_item_scopes.push((
                    f.span.file_id,
                    f.span.start,
                    f.body.span.end.max(f.span.end),
                    f.type_params.iter().cloned().collect(),
                ));
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if !imp.type_params.is_empty() || !m.type_params.is_empty() {
                        let mut tps: BTreeSet<String> = imp.type_params.iter().cloned().collect();
                        tps.extend(m.type_params.iter().cloned());
                        generic_item_scopes.push((
                            m.span.file_id,
                            m.span.start,
                            m.body.span.end.max(m.span.end),
                            tps,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    let scope_tps_for_span = |sp: Span| -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (fid, s, e, tps) in &generic_item_scopes {
            if *fid == sp.file_id && sp.start >= *s && sp.start <= *e {
                out.extend(tps.iter().cloned());
            }
        }
        out
    };
    for gc in hir.generic_calls.values() {
        if gc.type_args.is_empty() {
            continue;
        }
        let mut stps = scope_tps_for_span(gc.span);
        stps.insert("Any".to_string());
        if gc
            .type_args
            .iter()
            .any(|ta| type_expr_contains_any_name(ta, &stps))
        {
            continue;
        }
        ctx.discovered_generic_calls
            .push_back((gc.callee_name.clone(), gc.type_args.clone()));
    }
    for mc in hir.method_calls.values() {
        let mut stps = scope_tps_for_span(mc.span);
        stps.insert("Any".to_string());
        if type_expr_contains_any_name(&mc.receiver_ty, &stps)
            || mc
                .type_args
                .iter()
                .any(|ta| type_expr_contains_any_name(ta, &stps))
        {
            continue;
        }
        ctx.discovered_method_calls.push_back((
            mc.receiver_ty.clone(),
            mc.method_name.clone(),
            mc.type_args.clone(),
        ));
    }

    while !ctx.discovered_generic_calls.is_empty() || !ctx.discovered_method_calls.is_empty() {
        while let Some((callee_name, type_args)) = ctx.discovered_generic_calls.pop_front() {
            if type_args.is_empty() {
                continue;
            }
            let Some(&f) = generic_fns.get(&callee_name) else {
                continue;
            };
            if f.type_params.len() != type_args.len() {
                continue;
            }
            let mut subst = BTreeMap::new();
            for (tp, ta) in f.type_params.iter().zip(type_args.iter()) {
                subst.insert(tp.clone(), ta.clone());
            }
            let mono_key = mangle_mono_fn_name(&f.name, &f.type_params, &subst);
            if !seen_mono_fns.insert(mono_key.clone()) {
                continue;
            }
            let ta_disp: Vec<String> = type_args.iter().map(|t| t.display_name()).collect();
            let disp = format!("{}[{}]", f.name, ta_disp.join(", "));
            ctx.scan_fn_with_subst(f, Some(&mono_key), &disp, &subst);
        }

        while let Some((receiver_ty, method_name, type_args)) =
            ctx.discovered_method_calls.pop_front()
        {
            let TypeExpr::Named {
                name: rname,
                args: rargs,
                ..
            } = &receiver_ty
            else {
                continue;
            };
            let Some(&(imp, m)) = generic_impls.get(&(rname.clone(), method_name.clone())) else {
                continue;
            };
            let mut combined_tps = Vec::new();
            for tp in &imp.type_params {
                if !combined_tps.contains(tp) {
                    combined_tps.push(tp.clone());
                }
            }
            for tp in &m.type_params {
                if !combined_tps.contains(tp) {
                    combined_tps.push(tp.clone());
                }
            }
            let mut combined_args = rargs.clone();
            combined_args.extend(type_args.iter().cloned());
            if combined_tps.len() != combined_args.len() {
                continue;
            }
            let mut subst = BTreeMap::new();
            for (tp, ta) in combined_tps.iter().zip(combined_args.iter()) {
                subst.insert(tp.clone(), ta.clone());
            }
            let base_sym = format!("__m__{}__{}", rname, m.name);
            let mono_key = mangle_mono_fn_name(&base_sym, &combined_tps, &subst);
            if !seen_mono_methods.insert(mono_key.clone()) {
                continue;
            }
            let disp = format!("{}.{}", receiver_ty.display_name(), m.name);
            ctx.scan_fn_with_subst(m, Some(&mono_key), &disp, &subst);
        }
    }

    ctx.residual.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.col.cmp(&b.col))
            .then_with(|| a.function.cmp(&b.function))
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.op.cmp(&b.op))
    });
    ResidualTrapReport {
        summary: ctx.summary,
        residual_traps: ctx.residual,
    }
}
