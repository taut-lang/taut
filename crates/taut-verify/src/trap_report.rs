//! Residual Runtime-Trap Report (`taut check --report-traps` & LSP Hints/Hover).
//!
//! Audits every runtime trap-check site across checked functions — array/list/bytes/span
//! bounds checks, checked integer arithmetic/shifts/negation, integer division/modulo by zero,
//! and narrowing/fallible casts — against `CheckReport`'s verified `ProofSet`s, reporting
//! statically eliminated vs residual runtime trap sites with exact `file:line:col` spans.

use crate::checker::CheckReport;
use crate::db::canonical_std_rel_path;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use taut_syntax::{
    AssignOp, BinOp, Block, Expr, ExprKind, FnDecl, ForBinding, IndexTargetKind, Item, NodeId,
    Program, ProofSet, ScalarKind, Span, Stmt, TypeAliasDecl, TypeExpr, UnOp,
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

struct TrapScanCtx<'a> {
    program: &'a Program,
    report: &'a CheckReport,
    type_aliases: BTreeMap<String, &'a TypeAliasDecl>,
    fn_ret_tys: BTreeMap<String, &'a TypeExpr>,
    summary: TrapReportSummary,
    residual: Vec<ResidualTrapSite>,
}

impl<'a> TrapScanCtx<'a> {
    fn new(program: &'a Program, report: &'a CheckReport) -> Self {
        let mut type_aliases = BTreeMap::new();
        let mut fn_ret_tys = BTreeMap::new();
        for item in &program.items {
            match item {
                Item::TypeAlias(ta) => {
                    type_aliases.insert(ta.name.clone(), ta);
                }
                Item::Fn(f) => {
                    if let Some(rt) = &f.ret_ty {
                        fn_ret_tys.insert(f.name.clone(), rt);
                    }
                }
                Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    let head = tname.split('[').next().unwrap_or(&tname);
                    for m in &imp.methods {
                        if let Some(rt) = &m.ret_ty {
                            fn_ret_tys.insert(format!("{}.{}", head, m.name), rt);
                        }
                    }
                }
                _ => {}
            }
        }
        Self {
            program,
            report,
            type_aliases,
            fn_ret_tys,
            summary: TrapReportSummary::default(),
            residual: Vec::new(),
        }
    }

    fn resolve_scalar_kind(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        let mut cur = ty;
        for _ in 0..8 {
            match cur {
                TypeExpr::Named { name, .. } => {
                    if let Some(sk) = ScalarKind::from_name(name) {
                        return Some(sk);
                    }
                    if let Some(ta) = self.type_aliases.get(name) {
                        cur = &ta.base;
                        continue;
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    fn infer_scalar_kind(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, ScalarKind>,
    ) -> Option<ScalarKind> {
        match &expr.kind {
            ExprKind::Float(_) => Some(ScalarKind::F64),
            ExprKind::Int(_) | ExprKind::UnitValue { .. } => Some(ScalarKind::I64),
            ExprKind::Ident(n) => locals.get(n).copied(),
            ExprKind::Cast { ty, .. } | ExprKind::TryCast { ty, .. } => {
                self.resolve_scalar_kind(ty)
            }
            ExprKind::Unary { expr: inner, .. } => self.infer_scalar_kind(inner, locals),
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    let lk = self.infer_scalar_kind(left, locals);
                    let rk = self.infer_scalar_kind(right, locals);
                    if lk.is_some_and(|k| k.is_float()) {
                        lk
                    } else if rk.is_some_and(|k| k.is_float()) {
                        rk
                    } else {
                        lk.or(rk)
                    }
                }
                _ => None,
            },
            ExprKind::Call { callee, .. } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if let Some(rt) = self.fn_ret_tys.get(fname) {
                        return self.resolve_scalar_kind(rt);
                    }
                    if matches!(fname.as_str(), "int_to_float" | "sqrt" | "sin" | "cos" | "exp" | "ln") {
                        return Some(ScalarKind::F64);
                    }
                }
                None
            }
            ExprKind::Block(b) | ExprKind::Wrapping(b) => {
                b.tail.as_deref().and_then(|t| self.infer_scalar_kind(t, locals))
            }
            ExprKind::If { then_block, else_branch, .. } => then_block
                .tail
                .as_deref()
                .and_then(|t| self.infer_scalar_kind(t, locals))
                .or_else(|| else_branch.as_deref().and_then(|e| self.infer_scalar_kind(e, locals))),
            _ => None,
        }
    }

    fn is_float_expr(&self, expr: &Expr, locals: &BTreeMap<String, ScalarKind>) -> bool {
        self.infer_scalar_kind(expr, locals)
            .is_some_and(|k| k.is_float())
    }

    fn is_narrowing_int_cast(
        &self,
        inner: &Expr,
        dst_ty: &TypeExpr,
        locals: &BTreeMap<String, ScalarKind>,
    ) -> bool {
        let Some(dst_sk) = self.resolve_scalar_kind(dst_ty) else {
            return false;
        };
        if !dst_sk.is_int() || dst_sk == ScalarKind::I64 {
            return false;
        }
        let Some(src_sk) = self.infer_scalar_kind(inner, locals) else {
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

    fn proved_in(set: &ProofSet, id: NodeId, fn_key: &str) -> bool {
        id.is_valid() && (set.contains_for(id, Some(fn_key)) || set.contains_any_inst(id))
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

    fn scan_fn(&mut self, f: &FnDecl, fn_key: &str, fn_disp: &str) {
        if f.is_ghost || !f.type_params.is_empty() {
            return;
        }
        let mut locals = BTreeMap::new();
        for p in &f.params {
            if let Some(sk) = self.resolve_scalar_kind(&p.ty) {
                locals.insert(p.name.clone(), sk);
            }
        }
        self.scan_block(&f.body, fn_key, fn_disp, &mut locals, false);
    }

    fn scan_block(
        &mut self,
        blk: &Block,
        fn_key: &str,
        fn_disp: &str,
        locals: &mut BTreeMap<String, ScalarKind>,
        in_wrapping: bool,
    ) {
        for s in &blk.stmts {
            match s {
                Stmt::Let {
                    name, ty, value, ..
                } => {
                    self.scan_expr(value, fn_key, fn_disp, locals, in_wrapping);
                    if let Some(sk) = ty
                        .as_ref()
                        .and_then(|t| self.resolve_scalar_kind(t))
                        .or_else(|| self.infer_scalar_kind(value, locals))
                    {
                        locals.insert(name.clone(), sk);
                    }
                }
                Stmt::LetTuple { value, .. } => {
                    self.scan_expr(value, fn_key, fn_disp, locals, in_wrapping);
                }
                Stmt::Assign {
                    id,
                    target,
                    op,
                    value,
                    span,
                } => {
                    self.scan_expr(target, fn_key, fn_disp, locals, in_wrapping);
                    self.scan_expr(value, fn_key, fn_disp, locals, in_wrapping);
                    let flt = self.is_float_expr(target, locals) || self.is_float_expr(value, locals);
                    if !flt
                        && !in_wrapping
                        && matches!(op, AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet)
                    {
                        let proved =
                            Self::proved_in(&self.report.mir.proved_no_overflow, *id, fn_key);
                        let sym = match op {
                            AssignOp::AddSet => "+=",
                            AssignOp::SubSet => "-=",
                            AssignOp::MulSet => "*=",
                            _ => "op=",
                        };
                        self.record_site(
                            fn_disp,
                            TrapKind::IntOverflow,
                            proved,
                            *span,
                            sym,
                            "compound integer assignment not statically proved overflow-free",
                        );
                    }
                    if !flt && matches!(op, AssignOp::DivSet) {
                        let proved =
                            Self::proved_in(&self.report.mir.proved_nonzero_divs, *id, fn_key);
                        self.record_site(
                            fn_disp,
                            TrapKind::DivByZero,
                            proved,
                            *span,
                            "/=",
                            "compound assignment divisor not statically proved != 0",
                        );
                    }
                    if !flt && matches!(op, AssignOp::ShlSet | AssignOp::ShrSet) {
                        let proved =
                            Self::proved_in(&self.report.mir.proved_no_overflow, *id, fn_key);
                        let sym = if matches!(op, AssignOp::ShlSet) { "<<=" } else { ">>=" };
                        self.record_site(
                            fn_disp,
                            TrapKind::IntOverflow,
                            proved,
                            *span,
                            sym,
                            "compound shift count not statically proved within `0 <= shift < bit_width`",
                        );
                    }
                }
                Stmt::Return { value: Some(e), .. }
                | Stmt::Expr { expr: e, .. }
                | Stmt::Assert {
                    cond: e,
                    proof: None,
                    ..
                } => {
                    self.scan_expr(e, fn_key, fn_disp, locals, in_wrapping);
                }
                Stmt::While { cond, body, .. } => {
                    self.scan_expr(cond, fn_key, fn_disp, locals, in_wrapping);
                    let mut inner = locals.clone();
                    self.scan_block(body, fn_key, fn_disp, &mut inner, in_wrapping);
                }
                Stmt::For {
                    binding,
                    iter,
                    body,
                    ..
                } => {
                    self.scan_expr(iter, fn_key, fn_disp, locals, in_wrapping);
                    let mut inner = locals.clone();
                    match binding {
                        ForBinding::Ident(v) => {
                            inner.insert(v.clone(), ScalarKind::I64);
                        }
                        ForBinding::Tuple(vs) => {
                            if let Some(first) = vs.first() {
                                inner.insert(first.clone(), ScalarKind::I64);
                            }
                        }
                    }
                    self.scan_block(body, fn_key, fn_disp, &mut inner, in_wrapping);
                }
                Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                    let mut inner = locals.clone();
                    self.scan_block(body, fn_key, fn_disp, &mut inner, in_wrapping);
                }
                Stmt::Assert { proof: Some(_), .. }
                | Stmt::Ghost { .. }
                | Stmt::Return { value: None, .. }
                | Stmt::Break { .. }
                | Stmt::Continue { .. } => {}
            }
        }
        if let Some(tail) = &blk.tail {
            self.scan_expr(tail, fn_key, fn_disp, locals, in_wrapping);
        }
    }

    fn scan_expr(
        &mut self,
        expr: &Expr,
        fn_key: &str,
        fn_disp: &str,
        locals: &BTreeMap<String, ScalarKind>,
        in_wrapping: bool,
    ) {
        match &expr.kind {
            ExprKind::Index { target, index } => {
                let is_user_impl = self
                    .report
                    .semantic
                    .hir
                    .index_ops
                    .get(&expr.id)
                    .is_some_and(|op| matches!(op.kind, IndexTargetKind::UserImpl { .. }));
                if !is_user_impl && !matches!(index.kind, ExprKind::Range { .. }) {
                    let proved = Self::proved_in(
                        &self.report.mir.proved_safe_indices,
                        expr.id,
                        fn_key,
                    );
                    self.record_site(
                        fn_disp,
                        TrapKind::BoundsCheck,
                        proved,
                        expr.span,
                        "index[]",
                        "index not statically proved within `0 <= idx < len(target)`",
                    );
                }
                self.scan_expr(target, fn_key, fn_disp, locals, in_wrapping);
                self.scan_expr(index, fn_key, fn_disp, locals, in_wrapping);
            }
            ExprKind::Binary { op, left, right } => {
                let flt = self.is_float_expr(left, locals) || self.is_float_expr(right, locals);
                if !flt {
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul if !in_wrapping => {
                            let proved = Self::proved_in(
                                &self.report.mir.proved_no_overflow,
                                expr.id,
                                fn_key,
                            );
                            let sym = match op {
                                BinOp::Add => "+",
                                BinOp::Sub => "-",
                                BinOp::Mul => "*",
                                _ => "op",
                            };
                            self.record_site(
                                fn_disp,
                                TrapKind::IntOverflow,
                                proved,
                                expr.span,
                                sym,
                                "integer arithmetic not statically proved within target width bounds",
                            );
                        }
                        BinOp::Shl | BinOp::Shr => {
                            let proved = Self::proved_in(
                                &self.report.mir.proved_no_overflow,
                                expr.id,
                                fn_key,
                            );
                            let sym = if matches!(op, BinOp::Shl) { "<<" } else { ">>" };
                            self.record_site(
                                fn_disp,
                                TrapKind::IntOverflow,
                                proved,
                                expr.span,
                                sym,
                                "shift count not statically proved within `0 <= shift < bit_width`",
                            );
                        }
                        BinOp::Div | BinOp::Mod => {
                            let nz_proved = Self::proved_in(
                                &self.report.mir.proved_nonzero_divs,
                                expr.id,
                                fn_key,
                            );
                            let sym = if matches!(op, BinOp::Div) { "/" } else { "%" };
                            self.record_site(
                                fn_disp,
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
                self.scan_expr(left, fn_key, fn_disp, locals, in_wrapping);
                self.scan_expr(right, fn_key, fn_disp, locals, in_wrapping);
            }
            ExprKind::Unary { op, expr: inner } => {
                if matches!(op, UnOp::Neg)
                    && !in_wrapping
                    && !self.is_float_expr(inner, locals)
                    && !matches!(inner.kind, ExprKind::Int(_))
                {
                    let proved = Self::proved_in(
                        &self.report.mir.proved_no_overflow,
                        expr.id,
                        fn_key,
                    );
                    self.record_site(
                        fn_disp,
                        TrapKind::IntOverflow,
                        proved,
                        expr.span,
                        "unary -",
                        "signed negation not statically proved != MIN",
                    );
                }
                self.scan_expr(inner, fn_key, fn_disp, locals, in_wrapping);
            }
            ExprKind::TryCast { expr: inner, ty } => {
                let proved = Self::proved_in(
                    &self.report.mir.infallible_casts,
                    expr.id,
                    fn_key,
                );
                self.record_site(
                    fn_disp,
                    TrapKind::NarrowingCast,
                    proved,
                    expr.span,
                    format!("as? {}", ty.display_name()),
                    "fallible refinement/narrowing cast not statically proved infallible",
                );
                self.scan_expr(inner, fn_key, fn_disp, locals, in_wrapping);
            }
            ExprKind::Cast { expr: inner, ty } => {
                if !in_wrapping && self.is_narrowing_int_cast(inner, ty, locals) {
                    let proved = Self::proved_in(
                        &self.report.mir.infallible_casts,
                        expr.id,
                        fn_key,
                    );
                    self.record_site(
                        fn_disp,
                        TrapKind::NarrowingCast,
                        proved,
                        expr.span,
                        format!("as {}", ty.display_name()),
                        "narrowing integer cast not statically proved truncation-free",
                    );
                }
                self.scan_expr(inner, fn_key, fn_disp, locals, in_wrapping);
            }
            ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Await(e)
            | ExprKind::ArrayRepeat { value: e, .. }
            | ExprKind::GenericInst { expr: e, .. } => {
                self.scan_expr(e, fn_key, fn_disp, locals, in_wrapping);
            }
            ExprKind::Call { callee, args } => {
                self.scan_expr(callee, fn_key, fn_disp, locals, in_wrapping);
                for a in args {
                    self.scan_expr(&a.value, fn_key, fn_disp, locals, in_wrapping);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.scan_expr(v, fn_key, fn_disp, locals, in_wrapping);
                }
            }
            ExprKind::List(es) | ExprKind::Tuple(es) => {
                for e in es {
                    self.scan_expr(e, fn_key, fn_disp, locals, in_wrapping);
                }
            }
            ExprKind::Range { start, end } => {
                self.scan_expr(start, fn_key, fn_disp, locals, in_wrapping);
                self.scan_expr(end, fn_key, fn_disp, locals, in_wrapping);
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.scan_expr(cond, fn_key, fn_disp, locals, in_wrapping);
                let mut inner = locals.clone();
                self.scan_block(then_block, fn_key, fn_disp, &mut inner, in_wrapping);
                if let Some(eb) = else_branch {
                    self.scan_expr(eb, fn_key, fn_disp, locals, in_wrapping);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.scan_expr(scrutinee, fn_key, fn_disp, locals, in_wrapping);
                for a in arms {
                    if let Some(g) = &a.guard {
                        self.scan_expr(g, fn_key, fn_disp, locals, in_wrapping);
                    }
                    self.scan_expr(&a.body, fn_key, fn_disp, locals, in_wrapping);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                let mut inner = locals.clone();
                self.scan_block(b, fn_key, fn_disp, &mut inner, in_wrapping);
            }
            ExprKind::Wrapping(b) => {
                let mut inner = locals.clone();
                self.scan_block(b, fn_key, fn_disp, &mut inner, true);
            }
            ExprKind::Lambda { body, .. } => {
                self.scan_expr(body, fn_key, fn_disp, locals, in_wrapping);
            }
            _ => {}
        }
    }
}

/// Collects a complete residual runtime-trap report across `program` using the `ProofSet`s
/// proved in `report`. Set `include_std = false` to focus on user code (matching `taut check`).
pub fn collect_residual_traps(
    program: &Program,
    report: &CheckReport,
    include_std: bool,
) -> ResidualTrapReport {
    let mut ctx = TrapScanCtx::new(program, report);
    let is_std_fid = |fid: u32| -> bool {
        program
            .source_files
            .get(fid as usize)
            .is_some_and(|p| canonical_std_rel_path(p).is_some())
    };
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !include_std && is_std_fid(f.span.file_id) {
                    continue;
                }
                ctx.scan_fn(f, &f.name, &f.name);
            }
            Item::Impl(imp) => {
                if !include_std && is_std_fid(imp.span.file_id) {
                    continue;
                }
                if !imp.type_params.is_empty() {
                    continue;
                }
                let tname = imp.target_ty.display_name();
                let head = tname.split('[').next().unwrap_or(&tname);
                for m in &imp.methods {
                    let key = format!("__m__{}__{}", head, m.name);
                    let disp = format!("{}.{}", head, m.name);
                    ctx.scan_fn(m, &key, &disp);
                }
            }
            _ => {}
        }
    }
    ctx.residual.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.col.cmp(&b.col))
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.op.cmp(&b.op))
    });
    ResidualTrapReport {
        summary: ctx.summary,
        residual_traps: ctx.residual,
    }
}
