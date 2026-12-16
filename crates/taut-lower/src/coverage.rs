//! Backend-agnostic source-level dynamic coverage instrumentation (`taut test --coverage`,
//! `taut coverage`).
//!
//! Runs strictly AFTER `taut-verify` succeeds on a cloned [`Program`]:
//! - Preserves every original AST `NodeId` so `VerifiedHir` / `ProofSet` lookups stay 100% intact;
//! - Assigns `NodeId::DUMMY` to injected `taut_cov_hit(site_id)` probes;
//! - Skips `@test` wrappers, `ghost` / `proof fn` / `comptime fn`, `Stmt::Ghost`, `assert ... by`,
//!   `@gpu.kernel`, `@codegen.naked`, and `std/` files (unless `include_std` is set) so coverage
//!   denominators reflect real production code only;
//! - Works identically across all 4 execution backends (`mir`, `jit`, `aot`, `kova`).

use std::collections::BTreeMap;
use taut_syntax::ast::*;
use taut_syntax::{NodeId, Span};

/// Symbol name of the single-source C11 / MIR coverage counter probe (`void taut_cov_hit(int64_t)`).
pub const COV_HIT_FN: &str = "taut_cov_hit";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoverageSiteKind {
    Function,
    Line,
    Branch {
        block: u32,
        arm: u32,
        label: &'static str,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoverageSite {
    pub site_id: i64,
    pub node_id: NodeId,
    pub file_id: u32,
    pub file_path: String,
    pub line: usize,
    pub col: usize,
    pub fn_name: String,
    pub kind: CoverageSiteKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoverageFunctionInfo {
    pub fn_name: String,
    pub file_id: u32,
    pub file_path: String,
    pub start_line: usize,
    pub end_line: usize,
    pub entry_site_id: i64,
    pub is_pub: bool,
}

#[derive(Debug, Clone, Default)]
pub struct CoverageSiteMap {
    pub sites: Vec<CoverageSite>,
    pub functions: Vec<CoverageFunctionInfo>,
    pub source_files: Vec<String>,
}

impl CoverageSiteMap {
    /// Merge another site map's raw counts into a unified count map (useful across multi-package runs).
    pub fn remap_counts_by_key<'a>(
        &'a self,
        raw_counts: &BTreeMap<i64, u64>,
    ) -> Vec<(&'a CoverageSite, u64)> {
        self.sites
            .iter()
            .map(|s| (s, raw_counts.get(&s.site_id).copied().unwrap_or(0)))
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct InstrumentOptions {
    /// Include `std/` library files in coverage denominators (default: `false`).
    pub include_std: bool,
    /// Include `*_test.taut` helper non-test functions in coverage denominators (default: `false`).
    pub include_test_files: bool,
}

impl Default for InstrumentOptions {
    fn default() -> Self {
        Self {
            include_std: false,
            include_test_files: false,
        }
    }
}

/// Checks whether a source file path belongs to Taut's built-in `std/` library.
pub fn is_std_source_path(path: &str) -> bool {
    let norm = path.replace('\\', "/");
    norm.starts_with("std/")
        || norm.starts_with("<std>/")
        || norm.contains("/std/")
        || norm == "<builtin>"
}

/// Checks whether a source file path is a dedicated test file (`*_test.taut` or `*_test.taut.md`).
pub fn is_test_source_path(path: &str) -> bool {
    let norm = path.replace('\\', "/");
    let fname = norm.rsplit('/').next().unwrap_or(&norm);
    fname.ends_with("_test.taut") || fname.ends_with("_test.taut.md")
}

/// Instruments a cloned [`Program`] with `taut_cov_hit(site_id)` probes and returns
/// `(instrumented_program, site_map)`.
pub fn instrument_program_for_coverage(
    program: &Program,
    opts: &InstrumentOptions,
) -> (Program, CoverageSiteMap) {
    let mut out = program.clone();
    let mut instr = CoverageInstrumenter::new(out.source_files.clone(), opts.clone());

    let mut has_cov_extern = false;
    for item in &out.items {
        if let Item::ExternFn(ef) = item
            && ef.name == COV_HIT_FN
        {
            has_cov_extern = true;
            break;
        }
    }

    for item in &mut out.items {
        match item {
            Item::Fn(f) => instr.instrument_fn(f, None),
            Item::Impl(imp) => {
                let target_name = imp.target_ty.display_name();
                for m in &mut imp.methods {
                    instr.instrument_fn(m, Some(&target_name));
                }
            }
            _ => {}
        }
    }

    if !has_cov_extern {
        out.items.push(make_cov_extern_decl());
    }

    (out, instr.into_site_map())
}

fn make_cov_extern_decl() -> Item {
    Item::ExternFn(ExternFnDecl {
        attrs: Vec::new(),
        is_pub: false,
        is_pub_pkg: false,
        abi: "C".to_string(),
        name: COV_HIT_FN.to_string(),
        c_symbol: Some(COV_HIT_FN.to_string()),
        params: vec![ParamDecl {
            is_inout: false,
            is_comptime: false,
            is_variadic: false,
            name: "site_id".to_string(),
            ty: TypeExpr::Named {
                name: "Int".to_string(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            },
            predicate: None,
            default: None,
            span: Span::default(),
        }],
        ret_ty: None,
        is_variadic: false,
        link_lib: None,
        span: Span::default(),
    })
}

fn make_hit_expr(site_id: i64, span: Span) -> Expr {
    Expr::new(
        ExprKind::Call {
            callee: Box::new(Expr::new(ExprKind::Ident(COV_HIT_FN.to_string()), span)),
            args: vec![CallArg {
                name: None,
                value: Expr::new(ExprKind::Int(site_id), span),
            }],
        },
        span,
    )
}

fn make_hit_stmt(site_id: i64, span: Span) -> Stmt {
    Stmt::Expr {
        expr: make_hit_expr(site_id, span),
        is_discard: false,
        span,
    }
}

fn stmt_span(stmt: &Stmt) -> Span {
    match stmt {
        Stmt::Let { span, .. }
        | Stmt::LetTuple { span, .. }
        | Stmt::LetRecord { span, .. }
        | Stmt::Assign { span, .. }
        | Stmt::Return { span, .. }
        | Stmt::Assert { span, .. }
       
        | Stmt::Phase { span, .. }
        | Stmt::While { span, .. }
        | Stmt::For { span, .. }
        | Stmt::Break { span, .. }
        | Stmt::Continue { span, .. }
        | Stmt::Defer { span, .. }
        | Stmt::Ghost { span, .. }
        | Stmt::Expr { span, .. } => *span,
    }
}

fn max_line_in_block(block: &Block) -> usize {
    let mut best = block.span.line;
    for s in &block.stmts {
        best = best.max(stmt_span(s).line);
        match s {
            Stmt::While { body, .. }
            | Stmt::For { body, .. }
           
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => {
                best = best.max(max_line_in_block(body));
            }
            Stmt::Expr { expr, .. }
            | Stmt::Let { value: expr, .. }
            | Stmt::LetTuple { value: expr, .. }
            | Stmt::LetRecord { value: expr, .. }
            | Stmt::Assign { value: expr, .. }
            | Stmt::Assert { cond: expr, .. } => {
                best = best.max(max_line_in_expr(expr));
            }
            Stmt::Return { value: Some(expr), .. } => {
                best = best.max(max_line_in_expr(expr));
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        best = best.max(max_line_in_expr(tail));
    }
    best
}

fn max_line_in_expr(expr: &Expr) -> usize {
    let mut best = expr.span.line;
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            best = best.max(max_line_in_expr(cond));
            best = best.max(max_line_in_block(then_block));
            if let Some(eb) = else_branch {
                best = best.max(max_line_in_expr(eb));
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            best = best.max(max_line_in_expr(scrutinee));
            for a in arms {
                best = best.max(a.span.line);
                best = best.max(max_line_in_expr(&a.body));
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            best = best.max(max_line_in_block(b));
        }
        ExprKind::Lambda { body, .. } => {
            best = best.max(max_line_in_expr(body));
        }
        ExprKind::Binary { left, right, .. } => {
            best = best.max(max_line_in_expr(left));
            best = best.max(max_line_in_expr(right));
        }
        ExprKind::Call { callee, args } => {
            best = best.max(max_line_in_expr(callee));
            for a in args {
                best = best.max(max_line_in_expr(&a.value));
            }
        }
        _ => {}
    }
    best
}

struct CoverageInstrumenter {
    source_files: Vec<String>,
    opts: InstrumentOptions,
    sites: Vec<CoverageSite>,
    functions: Vec<CoverageFunctionInfo>,
    next_site_id: i64,
    next_branch_block: u32,
}

impl CoverageInstrumenter {
    fn new(source_files: Vec<String>, opts: InstrumentOptions) -> Self {
        Self {
            source_files,
            opts,
            sites: Vec::new(),
            functions: Vec::new(),
            next_site_id: 0,
            next_branch_block: 0,
        }
    }

    fn into_site_map(self) -> CoverageSiteMap {
        CoverageSiteMap {
            sites: self.sites,
            functions: self.functions,
            source_files: self.source_files,
        }
    }

    fn file_path_for(&self, file_id: u32) -> String {
        self.source_files
            .get(file_id as usize)
            .cloned()
            .unwrap_or_else(|| "<input>".to_string())
    }

    fn should_instrument_span(&self, span: Span) -> bool {
        if span.line == 0 {
            return false;
        }
        let path = self.file_path_for(span.file_id);
        if !self.opts.include_std && is_std_source_path(&path) {
            return false;
        }
        if !self.opts.include_test_files && is_test_source_path(&path) {
            return false;
        }
        true
    }

    fn alloc_site(
        &mut self,
        fn_name: &str,
        node_id: NodeId,
        span: Span,
        kind: CoverageSiteKind,
    ) -> i64 {
        let site_id = self.next_site_id;
        self.next_site_id += 1;
        let file_path = self.file_path_for(span.file_id);
        self.sites.push(CoverageSite {
            site_id,
            node_id,
            file_id: span.file_id,
            file_path,
            line: span.line,
            col: span.col,
            fn_name: fn_name.to_string(),
            kind,
        });
        site_id
    }

    fn alloc_branch_block(&mut self) -> u32 {
        let b = self.next_branch_block;
        self.next_branch_block += 1;
        b
    }

    fn instrument_fn(&mut self, f: &mut FnDecl, owner_ty: Option<&str>) {
        // Never instrument @test wrappers, ghost/proof fns, comptime fns, GPU kernels, or naked fns.
        if f.is_test
            || f.is_ghost
            || f.is_comptime
            || f.attrs.iter().any(|a| {
                matches!(
                    a.name.as_str(),
                    "test" | "gpu.kernel" | "codegen.naked" | "verify.model_check"
                )
            })
        {
            return;
        }
        if f.name.starts_with("__") && f.span.line == 0 {
            return;
        }
        if !self.should_instrument_span(f.span) {
            return;
        }

        let display_name = match owner_ty {
            Some(ty) => format!("{}.{}", ty, f.name),
            None => f.name.clone(),
        };
        let end_line = max_line_in_block(&f.body).max(f.span.line);
        let entry_id = self.alloc_site(&display_name, NodeId::DUMMY, f.span, CoverageSiteKind::Function);
        self.functions.push(CoverageFunctionInfo {
            fn_name: display_name.clone(),
            file_id: f.span.file_id,
            file_path: self.file_path_for(f.span.file_id),
            start_line: f.span.line,
            end_line,
            entry_site_id: entry_id,
            is_pub: f.is_pub,
        });

        self.instrument_block(&display_name, &mut f.body);
        f.body.stmts.insert(0, make_hit_stmt(entry_id, f.span));
    }

    fn instrument_block(&mut self, fn_name: &str, block: &mut Block) {
        let old_stmts = std::mem::take(&mut block.stmts);
        let mut new_stmts = Vec::with_capacity(old_stmts.len() * 2 + 2);

        for mut stmt in old_stmts {
            // Skip ghost and Layer-3 proof blocks completely (0-byte erased, not runtime code).
            if matches!(stmt, Stmt::Ghost { .. }) {
                new_stmts.push(stmt);
                continue;
            }

            let sp = stmt_span(&stmt);
            let mut post_stmt: Option<Stmt> = None;

            if self.should_instrument_span(sp) {
                let nid = match &stmt {
                    Stmt::Assign { id, .. } => *id,
                    Stmt::Expr { expr, .. } => expr.id,
                    Stmt::Let { value, .. }
                    | Stmt::LetTuple { value, .. }
                    | Stmt::LetRecord { value, .. } => value.id,
                    Stmt::Return { value: Some(v), .. } => v.id,
                    Stmt::Assert { cond, .. } => cond.id,
                    _ => NodeId::DUMMY,
                };
                let line_id = self.alloc_site(fn_name, nid, sp, CoverageSiteKind::Line);
                new_stmts.push(make_hit_stmt(line_id, sp));
            }

            match &mut stmt {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. } => {
                    self.instrument_expr(fn_name, value);
                }
                Stmt::Assign { value, .. } => {
                    // Preserve `target` untouched so lvalues / `inout` projections never break.
                    self.instrument_expr(fn_name, value);
                }
                Stmt::Return { value: Some(v), .. } => {
                    self.instrument_expr(fn_name, v);
                }
                Stmt::Return { value: None, .. } | Stmt::Continue { .. } => {}
                Stmt::Break { value: Some(v), .. } => {
                    self.instrument_expr(fn_name, v);
                }
                Stmt::Break { value: None, .. } => {}
                Stmt::Assert { cond, .. } => {
                    // Instrument the runtime assertion condition; never touch `proof: Option<Block>`.
                    self.instrument_expr(fn_name, cond);
                }
                Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                    self.instrument_block(fn_name, body);
                }
                Stmt::While { cond, body, span, .. } => {
                    let wsp = *span;
                    self.instrument_expr(fn_name, cond);
                    self.instrument_block(fn_name, body);
                    if self.should_instrument_span(wsp) {
                        let b = self.alloc_branch_block();
                        let enter_id = self.alloc_site(
                            fn_name,
                            cond.id,
                            wsp,
                            CoverageSiteKind::Branch {
                                block: b,
                                arm: 0,
                                label: "while-enter",
                            },
                        );
                        let exit_id = self.alloc_site(
                            fn_name,
                            cond.id,
                            wsp,
                            CoverageSiteKind::Branch {
                                block: b,
                                arm: 1,
                                label: "while-exit",
                            },
                        );
                        let orig_cond = std::mem::replace(
                            cond,
                            Expr::new(ExprKind::Bool(false), wsp),
                        );
                        *cond = wrap_bool_branch(orig_cond, enter_id, exit_id, wsp);
                    }
                }
                Stmt::For {
                    iter,
                    step,
                    body,
                    span,
                    ..
                } => {
                    let fsp = *span;
                    self.instrument_expr(fn_name, iter);
                    if let Some(st) = step {
                        self.instrument_expr(fn_name, st);
                    }
                    self.instrument_block(fn_name, body);
                    if self.should_instrument_span(fsp) {
                        let b = self.alloc_branch_block();
                        let enter_id = self.alloc_site(
                            fn_name,
                            iter.id,
                            fsp,
                            CoverageSiteKind::Branch {
                                block: b,
                                arm: 0,
                                label: "for-enter",
                            },
                        );
                        let after_id = self.alloc_site(
                            fn_name,
                            iter.id,
                            fsp,
                            CoverageSiteKind::Branch {
                                block: b,
                                arm: 1,
                                label: "for-after",
                            },
                        );
                        body.stmts.insert(0, make_hit_stmt(enter_id, fsp));
                        post_stmt = Some(make_hit_stmt(after_id, fsp));
                    }
                }
                Stmt::Expr { expr, .. } => {
                    self.instrument_expr(fn_name, expr);
                }
                Stmt::Ghost { .. } => {}
            }

            new_stmts.push(stmt);
            if let Some(ps) = post_stmt {
                new_stmts.push(ps);
            }
        }

        if let Some(tail) = &mut block.tail {
            let tsp = tail.span;
            if self.should_instrument_span(tsp) {
                let line_id = self.alloc_site(fn_name, tail.id, tsp, CoverageSiteKind::Line);
                new_stmts.push(make_hit_stmt(line_id, tsp));
            }
            self.instrument_expr(fn_name, tail);
        }

        block.stmts = new_stmts;
    }

    fn instrument_expr(&mut self, fn_name: &str, expr: &mut Expr) {
        let sp = expr.span;
        let nid = expr.id;
        match &mut expr.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.instrument_expr(fn_name, cond);
                self.instrument_block(fn_name, then_block);
                if self.should_instrument_span(sp) {
                    let b = self.alloc_branch_block();
                    let then_id = self.alloc_site(
                        fn_name,
                        nid,
                        sp,
                        CoverageSiteKind::Branch {
                            block: b,
                            arm: 0,
                            label: "if-then",
                        },
                    );
                    let else_id = self.alloc_site(
                        fn_name,
                        nid,
                        sp,
                        CoverageSiteKind::Branch {
                            block: b,
                            arm: 1,
                            label: "if-else",
                        },
                    );
                    then_block.stmts.insert(0, make_hit_stmt(then_id, sp));
                    match else_branch {
                        Some(eb) => {
                            if let ExprKind::Block(ref mut blk) = eb.kind {
                                self.instrument_block(fn_name, blk);
                                blk.stmts.insert(0, make_hit_stmt(else_id, eb.span));
                            } else {
                                self.instrument_expr(fn_name, eb);
                                let inner = std::mem::replace(
                                    eb.as_mut(),
                                    Expr::new(ExprKind::Int(0), sp),
                                );
                                let esp = inner.span;
                                *eb.as_mut() = Expr::new(
                                    ExprKind::Block(Block {
                                        stmts: vec![make_hit_stmt(else_id, esp)],
                                        tail: Some(Box::new(inner)),
                                        span: esp,
                                    }),
                                    esp,
                                );
                            }
                        }
                        None => {
                            *else_branch = Some(Box::new(Expr::new(
                                ExprKind::Block(Block {
                                    stmts: vec![make_hit_stmt(else_id, sp)],
                                    tail: None,
                                    span: sp,
                                }),
                                sp,
                            )));
                        }
                    }
                } else if let Some(eb) = else_branch {
                    self.instrument_expr(fn_name, eb);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.instrument_expr(fn_name, scrutinee);
                let do_branch = self.should_instrument_span(sp) && !arms.is_empty();
                let b = if do_branch {
                    self.alloc_branch_block()
                } else {
                    0
                };
                for (arm_idx, arm) in arms.iter_mut().enumerate() {
                    if let Some(g) = &mut arm.guard {
                        self.instrument_expr(fn_name, g);
                    }
                    self.instrument_expr(fn_name, &mut arm.body);
                    if do_branch {
                        let arm_sp = if arm.span.line > 0 { arm.span } else { sp };
                        let arm_id = self.alloc_site(
                            fn_name,
                            arm.body.id,
                            arm_sp,
                            CoverageSiteKind::Branch {
                                block: b,
                                arm: arm_idx as u32,
                                label: "match-arm",
                            },
                        );
                        if let ExprKind::Block(ref mut blk) = arm.body.kind {
                            blk.stmts.insert(0, make_hit_stmt(arm_id, arm_sp));
                        } else {
                            let orig = std::mem::replace(
                                &mut arm.body,
                                Expr::new(ExprKind::Int(0), arm_sp),
                            );
                            arm.body = Expr::new(
                                ExprKind::Block(Block {
                                    stmts: vec![make_hit_stmt(arm_id, arm_sp)],
                                    tail: Some(Box::new(orig)),
                                    span: arm_sp,
                                }),
                                arm_sp,
                            );
                        }
                    }
                }
            }
            ExprKind::Binary { op, left, right } => {
                let op_val = *op;
                self.instrument_expr(fn_name, left);
                self.instrument_expr(fn_name, right);
                if matches!(op_val, BinOp::And | BinOp::Or) && self.should_instrument_span(sp) {
                    let b = self.alloc_branch_block();
                    let (id0, id1, short_val, rhs_on_true) = if op_val == BinOp::And {
                        (
                            self.alloc_site(
                                fn_name,
                                nid,
                                sp,
                                CoverageSiteKind::Branch {
                                    block: b,
                                    arm: 0,
                                    label: "and-rhs",
                                },
                            ),
                            self.alloc_site(
                                fn_name,
                                nid,
                                sp,
                                CoverageSiteKind::Branch {
                                    block: b,
                                    arm: 1,
                                    label: "and-short",
                                },
                            ),
                            false,
                            true,
                        )
                    } else {
                        (
                            self.alloc_site(
                                fn_name,
                                nid,
                                sp,
                                CoverageSiteKind::Branch {
                                    block: b,
                                    arm: 0,
                                    label: "or-short",
                                },
                            ),
                            self.alloc_site(
                                fn_name,
                                nid,
                                sp,
                                CoverageSiteKind::Branch {
                                    block: b,
                                    arm: 1,
                                    label: "or-rhs",
                                },
                            ),
                            true,
                            false,
                        )
                    };
                    let l_expr = std::mem::replace(left.as_mut(), Expr::new(ExprKind::Bool(false), sp));
                    let r_expr = std::mem::replace(right.as_mut(), Expr::new(ExprKind::Bool(false), sp));
                    let (then_blk, else_blk) = if rhs_on_true {
                        (
                            Block {
                                stmts: vec![make_hit_stmt(id0, sp)],
                                tail: Some(Box::new(r_expr)),
                                span: sp,
                            },
                            Block {
                                stmts: vec![make_hit_stmt(id1, sp)],
                                tail: Some(Box::new(Expr::new(ExprKind::Bool(short_val), sp))),
                                span: sp,
                            },
                        )
                    } else {
                        (
                            Block {
                                stmts: vec![make_hit_stmt(id0, sp)],
                                tail: Some(Box::new(Expr::new(ExprKind::Bool(short_val), sp))),
                                span: sp,
                            },
                            Block {
                                stmts: vec![make_hit_stmt(id1, sp)],
                                tail: Some(Box::new(r_expr)),
                                span: sp,
                            },
                        )
                    };
                    expr.kind = ExprKind::If {
                        cond: Box::new(l_expr),
                        then_block: then_blk,
                        else_branch: Some(Box::new(Expr::new(ExprKind::Block(else_blk), sp))),
                    };
                }
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) | ExprKind::Wrapping(blk) => {
                self.instrument_block(fn_name, blk);
            }
            ExprKind::Lambda { body, .. } => {
                self.instrument_expr(fn_name, body);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::MatchPred { scrutinee: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::ArrayRepeat { value: inner, .. } => {
                self.instrument_expr(fn_name, inner);
            }
            ExprKind::Index { target, index } => {
                self.instrument_expr(fn_name, target);
                self.instrument_expr(fn_name, index);
            }
            ExprKind::Range { start, end } => {
                self.instrument_expr(fn_name, start);
                self.instrument_expr(fn_name, end);
            }
            ExprKind::Call { callee, args } => {
                self.instrument_expr(fn_name, callee);
                for a in args {
                    self.instrument_expr(fn_name, &mut a.value);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.instrument_expr(fn_name, v);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.instrument_expr(fn_name, base);
                for (_, v) in fields {
                    self.instrument_expr(fn_name, v);
                }
            }
            ExprKind::Tuple(elems) | ExprKind::List(elems) => {
                for e in elems {
                    self.instrument_expr(fn_name, e);
                }
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::UnitValue { .. }
            | ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
        }
    }
}

fn wrap_bool_branch(cond: Expr, true_id: i64, false_id: i64, span: Span) -> Expr {
    Expr::new(
        ExprKind::If {
            cond: Box::new(cond),
            then_block: Block {
                stmts: vec![make_hit_stmt(true_id, span)],
                tail: Some(Box::new(Expr::new(ExprKind::Bool(true), span))),
                span,
            },
            else_branch: Some(Box::new(Expr::new(
                ExprKind::Block(Block {
                    stmts: vec![make_hit_stmt(false_id, span)],
                    tail: Some(Box::new(Expr::new(ExprKind::Bool(false), span))),
                    span,
                }),
                span,
            ))),
        },
        span,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_mir::{
        MirProofHints, MirValue, eval_mir_fn, lower_program_to_ssa_mir, reset_cov_counts,
        snapshot_cov_counts, verify_mir_program,
    };

    #[test]
    fn coverage_instrumentation_tracks_fn_line_branch_and_skips_ghost_and_test() {
        let src = r#"
pub fn classify(x Int, flag Bool) Int {
    ghost {
        let g = x + 1
    }
    if x > 0 && flag {
        var acc = 0
        var i = 0
        while i < x {
            acc = acc + i
            i = i + 1
        }
        return acc
    } else {
        match x {
            0 => 10,
            _ => 20,
        }
    }
}

pub fn untouched(n Int) Int {
    n + 1
}

@test
fn test_classify() {
    assert classify(3, true) == 3
    assert classify(0, false) == 10
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let (inst, site_map) = instrument_program_for_coverage(&prog, &InstrumentOptions::default());

        // `@test` wrapper must NOT be in the production coverage function list.
        let fn_names: Vec<&str> = site_map.functions.iter().map(|f| f.fn_name.as_str()).collect();
        assert_eq!(fn_names, vec!["classify", "untouched"]);

        // `ghost { let g = x + 1 }` line 4 must have ZERO coverage sites.
        assert!(
            site_map.sites.iter().all(|s| s.line != 4),
            "ghost block statements must be excluded from coverage sites"
        );

        let lowered = crate::lower_interfaces::prepare_program_for_codegen(&inst)
            .expect("prepare_program_for_codegen")
            .program;
        let mir = lower_program_to_ssa_mir(&lowered, &MirProofHints::default());
        verify_mir_program(&mir).expect("instrumented MIR must pass static verifier");

        reset_cov_counts();
        let rv = eval_mir_fn(&mir, "test_classify", &[]).expect("eval instrumented test");
        assert_eq!(rv, MirValue::Unit);
        let counts = snapshot_cov_counts();

        // `classify` hit twice; `untouched` hit 0 times.
        let classify_fn = site_map
            .functions
            .iter()
            .find(|f| f.fn_name == "classify")
            .unwrap();
        let untouched_fn = site_map
            .functions
            .iter()
            .find(|f| f.fn_name == "untouched")
            .unwrap();
        assert_eq!(counts.get(&classify_fn.entry_site_id).copied().unwrap_or(0), 2);
        assert_eq!(counts.get(&untouched_fn.entry_site_id).copied().unwrap_or(0), 0);

        // Verify branch hits: `while` entered 3 times & exited 1 time; `match` arm 0 hit 1 time, arm 1 hit 0 times.
        let while_enter = site_map
            .sites
            .iter()
            .find(|s| matches!(s.kind, CoverageSiteKind::Branch { label: "while-enter", .. }))
            .unwrap();
        let while_exit = site_map
            .sites
            .iter()
            .find(|s| matches!(s.kind, CoverageSiteKind::Branch { label: "while-exit", .. }))
            .unwrap();
        assert_eq!(counts.get(&while_enter.site_id).copied().unwrap_or(0), 3);
        assert_eq!(counts.get(&while_exit.site_id).copied().unwrap_or(0), 1);

        let match_arms: Vec<&CoverageSite> = site_map
            .sites
            .iter()
            .filter(|s| matches!(s.kind, CoverageSiteKind::Branch { label: "match-arm", .. }))
            .collect();
        assert_eq!(match_arms.len(), 2);
        assert_eq!(counts.get(&match_arms[0].site_id).copied().unwrap_or(0), 1);
        assert_eq!(counts.get(&match_arms[1].site_id).copied().unwrap_or(0), 0);
    }
}
