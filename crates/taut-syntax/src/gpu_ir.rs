//! Shared GPU Analysis IR & Pure AST Kernel Preparation (`taut-syntax`).
//!
//! Decouples GPU safety verification (`taut-verify`) from GPU shader emission (`taut-gpu`):
//! - `taut-verify` runs GPU graph hazard/fusion/barrier & Z3 write-disjointness analysis and
//!   produces [`GpuProgramAnalysis`] alongside diagnostics and proof records.
//! - `taut-gpu` consumes `(&Program, &GpuProgramAnalysis)` with ZERO dependency on `taut-verify`.

use crate::ast::*;
use crate::ast_visit::{
    AstMutVisitor, AstVisitor, walk_block_mut, walk_expr, walk_expr_mut, walk_stmt_mut,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GpuGraphNode {
    pub id: usize,
    pub kernel_name: String,
    pub output_var: Option<String>,
    pub input_vars: Vec<String>,
    pub depends_on: Vec<usize>,
    pub is_elementwise: bool,
    pub barrier_before: bool,
    pub vram_slot: Option<usize>,
    pub fused_into: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GpuFusionPlan {
    pub fused_name: String,
    pub first_kernel: String,
    pub second_kernel: String,
    pub eliminated_buffer: String,
    #[serde(default)]
    pub chain_kernels: Vec<String>,
    #[serde(default)]
    pub eliminated_buffers: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GpuGraphPlan {
    pub fn_name: String,
    pub nodes: Vec<GpuGraphNode>,
    pub barriers: usize,
    pub vram_slots_used: usize,
    pub transient_buffers_aliased: usize,
    pub fusions: Vec<GpuFusionPlan>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct GpuDispatchBinding {
    pub bytes: u64,
    pub storage: bool,
    pub writable: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct GpuDispatchContract {
    pub grid: [i64; 3],
    pub group: [i64; 3],
    pub bindings: Vec<GpuDispatchBinding>,
}

/// Verified GPU semantic analysis results passed from `taut-verify` to `taut-gpu` emitters.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct GpuProgramAnalysis {
    pub gpu_graphs: Vec<GpuGraphPlan>,
    pub f64_shader_items: BTreeSet<String>,
    pub bf16_shader_items: Option<BTreeSet<String>>,
    /// Pre-verified WebGPU dispatch contracts keyed by `@gpu.kernel` function name.
    #[serde(default)]
    pub kernel_dispatch_contracts: BTreeMap<String, Result<GpuDispatchContract, String>>,
}

pub fn has_kernel_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "gpu.kernel")
}

pub fn has_device_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "gpu.device")
}

pub fn has_gpu_graph_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "gpu.graph")
}

pub fn gpu_attr_dims(attr: &Attr, prefix: &str) -> Result<Option<[i64; 3]>, String> {
    let mut sizes = [None; 3];
    for a in &attr.args {
        let Some(key) = &a.key else { continue };
        let Some(axis) = key.strip_prefix(prefix) else {
            continue;
        };
        let i = match axis {
            "x" => 0,
            "y" => 1,
            "z" => 2,
            _ => return Err(format!("unknown {key}")),
        };
        let ExprKind::Int(n) = a.value.kind else {
            return Err(format!("{key} must be an integer literal"));
        };
        if !(1..=i32::MAX as i64).contains(&n) || sizes[i].replace(n).is_some() {
            return Err(format!("invalid or repeated {key}"));
        }
    }
    match sizes {
        [None, None, None] => Ok(None),
        [Some(x), Some(y), Some(z)] => Ok(Some([x, y, z])),
        _ => Err(format!("supply all three {prefix} dimensions")),
    }
}

pub fn bounded_attribute(f: &FnDecl) -> Option<&Attr> {
    f.attrs.iter().find(|a| {
        a.name == "gpu.kernel"
            && a.args.iter().any(|v| {
                v.key
                    .as_deref()
                    .is_some_and(|k| k.starts_with("grid_") || k.starts_with("group_"))
            })
    })
}

pub fn wgsl_geometry(attr: &Attr) -> Result<([i64; 3], [i64; 3]), String> {
    let grid = gpu_attr_dims(attr, "grid_")?.ok_or("missing grid")?;
    let group = gpu_attr_dims(attr, "group_")?.unwrap_or_else(|| {
        let x = (1..=64).rev().find(|n| grid[0] % n == 0).unwrap();
        [x, 1, 1]
    });
    Ok((grid, group))
}

// =========================================================================
// Single-Source `@gpu.device` Hygienic AST Inlining & Target Capability Folding
// =========================================================================

struct GpuPrefixRenamer<'a> {
    prefix: &'a str,
    env: BTreeMap<String, String>,
}

impl GpuPrefixRenamer<'_> {
    fn bind(&mut self, name: &mut String) {
        if name != "_" {
            let rn = format!("{}{}", self.prefix, name);
            self.env.insert(name.clone(), rn.clone());
            *name = rn;
        }
    }
}

impl AstMutVisitor for GpuPrefixRenamer<'_> {
    fn visit_block_mut(&mut self, block: &mut Block) {
        let saved = self.env.clone();
        walk_block_mut(self, block);
        self.env = saved;
    }

    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr_mut(value);
                self.bind(name);
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr_mut(value);
                for n in names {
                    self.bind(n);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr_mut(value);
                for (_, bname, _) in fields {
                    self.bind(bname);
                }
            }
            Stmt::Assign { id, target, value, .. } => {
                *id = Default::default();
                self.visit_expr_mut(target);
                self.visit_expr_mut(value);
            }
            Stmt::For { binding, iter, step, invariants, decreases, body, .. } => {
                self.visit_expr_mut(iter);
                if let Some(s) = step {
                    self.visit_expr_mut(s);
                }
                let saved = self.env.clone();
                match binding {
                    ForBinding::Ident(v) => self.bind(v),
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            self.bind(v);
                        }
                    }
                }
                for inv in invariants {
                    self.visit_expr_mut(inv);
                }
                if let Some(d) = decreases {
                    self.visit_expr_mut(d);
                }
                self.visit_block_mut(body);
                self.env = saved;
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } | Stmt::Defer { .. } | Stmt::Phase { .. } => {}
            _ => walk_stmt_mut(self, stmt),
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        expr.id = Default::default();
        match &mut expr.kind {
            ExprKind::Ident(s) => {
                if let Some(rn) = self.env.get(s) {
                    *s = rn.clone();
                }
            }
            ExprKind::Call { callee, args } => {
                if !matches!(callee.kind, ExprKind::Ident(_)) {
                    self.visit_expr_mut(callee);
                }
                for a in args {
                    self.visit_expr_mut(&mut a.value);
                }
            }
            _ => walk_expr_mut(self, expr),
        }
    }
}

struct GpuDeviceInliner<'a> {
    device_fns: &'a BTreeMap<String, FnDecl>,
    counter: usize,
    depth: usize,
}

impl<'a> GpuDeviceInliner<'a> {
    fn fresh_prefix(&mut self) -> String {
        self.counter += 1;
        format!("taut_gd{}_", self.counter)
    }

    fn is_buffer_ty(ty: &TypeExpr) -> bool {
        matches!(ty, TypeExpr::Named { name, .. } if name == "List" || name == "Bytes")
            || matches!(ty, TypeExpr::Array { .. })
    }

    fn try_expand_device_call(&mut self, expr: &Expr) -> Option<(Vec<Stmt>, Option<Expr>)> {
        if self.depth >= 8 {
            return None;
        }
        let ExprKind::Call { callee, args } = &expr.kind else {
            return None;
        };
        let ExprKind::Ident(fname) = &callee.kind else {
            return None;
        };
        let dev_fn = self.device_fns.get(fname)?;
        if args.len() != dev_fn.params.len() {
            return None;
        }
        let prefix = self.fresh_prefix();
        let mut subst_ident: BTreeMap<String, String> = BTreeMap::new();
        let mut preamble: Vec<Stmt> = Vec::new();
        self.depth += 1;
        for (p, a) in dev_fn.params.iter().zip(args.iter()) {
            let mut arg_inlined = a.value.clone();
            self.visit_expr_mut(&mut arg_inlined);
            if let ExprKind::Ident(arg_name) = &arg_inlined.kind
                && (p.is_inout || Self::is_buffer_ty(&p.ty))
            {
                subst_ident.insert(p.name.clone(), arg_name.clone());
                continue;
            }
            let bound_name = format!("{}{}", prefix, p.name);
            subst_ident.insert(p.name.clone(), bound_name.clone());
            preamble.push(Stmt::Let {
                name: bound_name,
                ty: Some(p.ty.clone()),
                value: arg_inlined,
                is_mut: p.is_inout,
                span: a.value.span,
            });
        }
        let mut renamed_body = dev_fn.body.clone();
        GpuPrefixRenamer { prefix: &prefix, env: subst_ident }.visit_block_mut(&mut renamed_body);
        self.visit_block_mut(&mut renamed_body);
        self.depth -= 1;
        preamble.extend(renamed_body.stmts);
        Some((preamble, renamed_body.tail.map(|t| *t)))
    }
}

impl AstMutVisitor for GpuDeviceInliner<'_> {
    fn visit_block_mut(&mut self, block: &mut Block) {
        let old_stmts = std::mem::take(&mut block.stmts);
        let mut out_stmts = Vec::with_capacity(old_stmts.len());
        for mut s in old_stmts {
            match &mut s {
                Stmt::Expr { expr, is_discard, span } => {
                    if let Some((stmts, tail)) = self.try_expand_device_call(expr) {
                        out_stmts.extend(stmts);
                        if let Some(t) = tail {
                            out_stmts.push(Stmt::Expr {
                                expr: t,
                                is_discard: *is_discard,
                                span: *span,
                            });
                        }
                        continue;
                    }
                    self.visit_expr_mut(expr);
                }
                Stmt::Let { value, .. } => {
                    if let Some((stmts, Some(tail))) = self.try_expand_device_call(value) {
                        out_stmts.extend(stmts);
                        *value = tail;
                    } else {
                        self.visit_expr_mut(value);
                    }
                }
                Stmt::Assign { id, target, value, .. } => {
                    *id = Default::default();
                    self.visit_expr_mut(target);
                    if let Some((stmts, Some(tail))) = self.try_expand_device_call(value) {
                        out_stmts.extend(stmts);
                        *value = tail;
                    } else {
                        self.visit_expr_mut(value);
                    }
                }
                Stmt::While { cond, body, .. } => {
                    self.visit_expr_mut(cond);
                    self.visit_block_mut(body);
                }
                Stmt::For { iter, step, body, .. } => {
                    self.visit_expr_mut(iter);
                    if let Some(st) = step {
                        self.visit_expr_mut(st);
                    }
                    self.visit_block_mut(body);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        self.visit_expr_mut(v);
                    }
                }
                Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => {
                    self.visit_expr_mut(value);
                }
                _ => {}
            }
            out_stmts.push(s);
        }
        block.stmts = out_stmts;
        if let Some(tail) = &mut block.tail {
            self.visit_expr_mut(tail);
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if let Some((stmts, tail)) = self.try_expand_device_call(expr) {
            if stmts.is_empty()
                && let Some(t) = tail
            {
                *expr = t;
                return;
            }
            *expr = Expr {
                kind: ExprKind::Block(Block {
                    stmts,
                    tail: tail.map(Box::new),
                    span: expr.span,
                }),
                span: expr.span,
                id: Default::default(),
            };
            return;
        }
        expr.id = Default::default();
        walk_expr_mut(self, expr);
    }
}

pub fn inline_gpu_device_calls_in_fn(f: &FnDecl, all_fns: &BTreeMap<String, FnDecl>) -> FnDecl {
    let device_fns: BTreeMap<String, FnDecl> = all_fns
        .iter()
        .filter(|(_, fd)| has_device_attr(&fd.attrs))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if device_fns.is_empty() {
        return f.clone();
    }
    let mut inliner = GpuDeviceInliner { device_fns: &device_fns, counter: 0, depth: 0 };
    let mut out = f.clone();
    inliner.visit_block_mut(&mut out.body);
    out
}

pub fn inline_gpu_device_calls(program: &Program) -> Program {
    let mut device_fns = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item
            && has_device_attr(&f.attrs)
        {
            device_fns.insert(f.name.clone(), f.clone());
        }
    }
    if device_fns.is_empty() {
        return program.clone();
    }
    let mut inliner = GpuDeviceInliner { device_fns: &device_fns, counter: 0, depth: 0 };
    let mut out = program.clone();
    for item in &mut out.items {
        if let Item::Fn(f) = item
            && has_kernel_attr(&f.attrs)
        {
            inliner.visit_block_mut(&mut f.body);
        }
    }
    out
}

struct GpuCapFolder {
    has_sg: bool,
    has_f16: bool,
    is_wgsl: bool,
}

impl AstMutVisitor for GpuCapFolder {
    fn visit_block_mut(&mut self, block: &mut Block) {
        let old_stmts = std::mem::take(&mut block.stmts);
        let mut out = Vec::with_capacity(old_stmts.len());
        for mut s in old_stmts {
            match &mut s {
                Stmt::Expr { expr, is_discard, span } => {
                    let was_if = matches!(expr.kind, ExprKind::If { .. });
                    self.visit_expr_mut(expr);
                    if was_if && matches!(expr.kind, ExprKind::Block(_)) {
                        let ExprKind::Block(inner) =
                            std::mem::replace(&mut expr.kind, ExprKind::Bool(false))
                        else {
                            unreachable!()
                        };
                        out.extend(inner.stmts);
                        if let Some(t) = inner.tail {
                            out.push(Stmt::Expr {
                                expr: *t,
                                is_discard: *is_discard,
                                span: *span,
                            });
                        }
                        continue;
                    }
                }
                Stmt::Let { value, .. } => {
                    let was_if = matches!(value.kind, ExprKind::If { .. });
                    self.visit_expr_mut(value);
                    if was_if && matches!(value.kind, ExprKind::Block(_)) {
                        let ExprKind::Block(inner) =
                            std::mem::replace(&mut value.kind, ExprKind::Bool(false))
                        else {
                            unreachable!()
                        };
                        out.extend(inner.stmts);
                        if let Some(t) = inner.tail {
                            *value = *t;
                            out.push(s);
                        }
                        continue;
                    }
                }
                Stmt::Assign { id, target, value, .. } => {
                    *id = Default::default();
                    let was_if = matches!(value.kind, ExprKind::If { .. });
                    self.visit_expr_mut(target);
                    self.visit_expr_mut(value);
                    if was_if
                        && matches!(&value.kind, ExprKind::Block(inner) if inner.tail.is_some())
                    {
                        let ExprKind::Block(inner) =
                            std::mem::replace(&mut value.kind, ExprKind::Bool(false))
                        else {
                            unreachable!()
                        };
                        out.extend(inner.stmts);
                        *value = *inner.tail.unwrap();
                    }
                }
                Stmt::While { cond, body, .. } => {
                    self.visit_expr_mut(cond);
                    self.visit_block_mut(body);
                }
                Stmt::For { iter, step, body, .. } => {
                    self.visit_expr_mut(iter);
                    if let Some(st) = step {
                        self.visit_expr_mut(st);
                    }
                    self.visit_block_mut(body);
                }
                _ => {}
            }
            out.push(s);
        }
        block.stmts = out;
        if let Some(tail) = &mut block.tail {
            self.visit_expr_mut(tail);
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        let sp = expr.span;
        if let ExprKind::If { cond, .. } = &mut expr.kind {
            self.visit_expr_mut(cond);
            if let ExprKind::Bool(b) = cond.kind {
                let ExprKind::If { mut then_block, else_branch, .. } =
                    std::mem::replace(&mut expr.kind, ExprKind::Bool(false))
                else {
                    unreachable!()
                };
                if b {
                    self.visit_block_mut(&mut then_block);
                    if then_block.stmts.is_empty()
                        && let Some(t) = then_block.tail
                    {
                        *expr = *t;
                    } else {
                        *expr = Expr { kind: ExprKind::Block(then_block), span: sp, id: Default::default() };
                    }
                } else if let Some(mut eb) = else_branch {
                    self.visit_expr_mut(&mut eb);
                    *expr = *eb;
                } else {
                    *expr = Expr {
                        kind: ExprKind::Block(Block { stmts: Vec::new(), tail: None, span: sp }),
                        span: sp,
                        id: Default::default(),
                    };
                }
                return;
            }
        }
        walk_expr_mut(self, expr);
        expr.id = Default::default();
        match &mut expr.kind {
            ExprKind::Call { callee, args } if args.is_empty() => {
                if let ExprKind::Ident(name) = &callee.kind {
                    let folded = match name.as_str() {
                        "gpu_target_has_subgroups" => Some(self.has_sg),
                        "gpu_target_has_f16" => Some(self.has_f16),
                        "gpu_target_is_wgsl" => Some(self.is_wgsl),
                        _ => None,
                    };
                    if let Some(b) = folded {
                        expr.kind = ExprKind::Bool(b);
                    }
                }
            }
            ExprKind::Unary { op: UnOp::Not, expr: inner } => {
                if let ExprKind::Bool(b) = inner.kind {
                    expr.kind = ExprKind::Bool(!b);
                }
            }
            ExprKind::Binary { op, left, right } => match (*op, &left.kind, &right.kind) {
                (BinOp::And, ExprKind::Bool(false), _) | (BinOp::And, _, ExprKind::Bool(false)) => {
                    expr.kind = ExprKind::Bool(false);
                }
                (BinOp::And, ExprKind::Bool(true), _) | (BinOp::Or, ExprKind::Bool(false), _) => {
                    let ExprKind::Binary { right: r, .. } =
                        std::mem::replace(&mut expr.kind, ExprKind::Bool(false))
                    else {
                        unreachable!()
                    };
                    *expr = *r;
                }
                (BinOp::And, _, ExprKind::Bool(true)) | (BinOp::Or, _, ExprKind::Bool(false)) => {
                    let ExprKind::Binary { left: l, .. } =
                        std::mem::replace(&mut expr.kind, ExprKind::Bool(false))
                    else {
                        unreachable!()
                    };
                    *expr = *l;
                }
                (BinOp::Or, ExprKind::Bool(true), _) | (BinOp::Or, _, ExprKind::Bool(true)) => {
                    expr.kind = ExprKind::Bool(true);
                }
                _ => {}
            },
            _ => {}
        }
    }
}

/// Statically folds `gpu_target_has_subgroups()`, `gpu_target_has_f16()`, and `gpu_target_is_wgsl()`
/// and prunes dead `if` branches in `@gpu.kernel` functions so one single-source kernel can target
/// both hardware subgroup/f16 Metal/CUDA and zero-extension portable WebGPU WGSL.
pub fn fold_gpu_target_capabilities(
    program: &Program,
    has_subgroups: bool,
    has_f16: bool,
    is_wgsl: bool,
) -> Program {
    let mut folder = GpuCapFolder { has_sg: has_subgroups, has_f16, is_wgsl };
    let mut out = program.clone();
    for item in &mut out.items {
        if let Item::Fn(f) = item
            && has_kernel_attr(&f.attrs)
        {
            folder.visit_block_mut(&mut f.body);
        }
    }
    out
}

/// Folds target capability intrinsics (`gpu_target_has_subgroups`, `gpu_target_has_f16`,
/// `gpu_target_is_wgsl`) for a single `@gpu.kernel` function.
pub fn fold_gpu_target_capabilities_in_fn(
    f: &FnDecl,
    has_subgroups: bool,
    has_f16: bool,
    is_wgsl: bool,
) -> FnDecl {
    let mut out = f.clone();
    if has_kernel_attr(&out.attrs) {
        let mut folder = GpuCapFolder { has_sg: has_subgroups, has_f16, is_wgsl };
        folder.visit_block_mut(&mut out.body);
    }
    out
}

/// The graph shader ABIs expose binary16, bfloat16 and binary32 activations; reject Float64 fail-closed (`E0844`).
pub fn validate_graph_export_precision(analysis: &GpuProgramAnalysis) -> Result<(), String> {
    if let Some(name) = analysis.f64_shader_items.first() {
        return Err(format!(
            "E0844: GPU shader export cannot preserve Float64 in `{name}`; use host evaluation or explicitly convert the graph inputs to Float32"
        ));
    }
    Ok(())
}

/// Summary of `gpu_embedded_*` intrinsic calls present in a `Program`.
#[derive(Debug, Clone, Default)]
pub struct EmbeddedGpuNeeds {
    /// `[msl, wgsl, cuda, stablehlo, plan]`
    pub basic: [bool; 5],
    /// Unique `(kind, opt_spec)` pairs for `gpu_embedded_{msl,plan,cuda,stablehlo}_opt(spec)`
    /// where `0=msl, 1=plan, 2=cuda, 3=stablehlo`.
    pub opt_specs: BTreeSet<(u8, String)>,
}

impl EmbeddedGpuNeeds {
    pub fn is_empty(&self) -> bool {
        !self.basic.iter().any(|&b| b) && self.opt_specs.is_empty()
    }
}

fn match_embedded_gpu_basic(name: &str) -> Option<usize> {
    match name {
        "gpu_embedded_msl" => Some(0),
        "gpu_embedded_wgsl" => Some(1),
        "gpu_embedded_cuda" => Some(2),
        "gpu_embedded_stablehlo" => Some(3),
        "gpu_embedded_plan" => Some(4),
        _ => None,
    }
}

fn match_embedded_gpu_opt(name: &str) -> Option<u8> {
    match name {
        "gpu_embedded_msl_opt" => Some(0),
        "gpu_embedded_plan_opt" => Some(1),
        "gpu_embedded_cuda_opt" => Some(2),
        "gpu_embedded_stablehlo_opt" => Some(3),
        _ => None,
    }
}

struct EmbeddedGpuScanner<'a>(&'a mut EmbeddedGpuNeeds);

impl<'ast> AstVisitor<'ast> for EmbeddedGpuScanner<'_> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Call { callee, args } = &expr.kind {
            if args.is_empty()
                && let ExprKind::Ident(name) = &callee.kind
                && let Some(idx) = match_embedded_gpu_basic(name)
            {
                self.0.basic[idx] = true;
                return;
            }
            if args.len() == 1
                && let (ExprKind::Ident(name), ExprKind::Str(spec)) =
                    (&callee.kind, &args[0].value.kind)
                && let Some(k) = match_embedded_gpu_opt(name)
            {
                self.0.opt_specs.insert((k, spec.clone()));
                return;
            }
        }
        walk_expr(self, expr);
    }
}

struct EmbeddedGpuReplacer<'a> {
    srcs: &'a [Option<&'a str>; 5],
    opt_cache: &'a BTreeMap<(u8, String), String>,
}

impl AstMutVisitor for EmbeddedGpuReplacer<'_> {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if let ExprKind::Call { callee, args } = &expr.kind {
            if args.is_empty()
                && let ExprKind::Ident(name) = &callee.kind
                && let Some(idx) = match_embedded_gpu_basic(name)
                && let Some(s) = self.srcs[idx]
            {
                expr.kind = ExprKind::Str(s.to_string());
                return;
            }
            if args.len() == 1
                && let (ExprKind::Ident(name), ExprKind::Str(spec)) =
                    (&callee.kind, &args[0].value.kind)
                && let Some(k) = match_embedded_gpu_opt(name)
                && let Some(s) = self.opt_cache.get(&(k, spec.clone()))
            {
                expr.kind = ExprKind::Str(s.clone());
                return;
            }
        }
        walk_expr_mut(self, expr);
    }
}

pub fn scan_embedded_gpu_calls(prog: &Program) -> EmbeddedGpuNeeds {
    let mut needs = EmbeddedGpuNeeds::default();
    let mut scanner = EmbeddedGpuScanner(&mut needs);
    for item in &prog.items {
        match item {
            Item::Fn(f) => scanner.visit_block(&f.body),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    scanner.visit_block(&m.body);
                }
            }
            _ => {}
        }
    }
    needs
}

pub fn replace_embedded_gpu_calls(
    prog: &mut Program,
    srcs: &[Option<&str>; 5],
    opt_cache: &BTreeMap<(u8, String), String>,
) {
    let mut replacer = EmbeddedGpuReplacer { srcs, opt_cache };
    for item in &mut prog.items {
        match item {
            Item::Fn(f) => replacer.visit_block_mut(&mut f.body),
            Item::Impl(imp) => {
                for m in &mut imp.methods {
                    replacer.visit_block_mut(&mut m.body);
                }
            }
            _ => {}
        }
    }
}
