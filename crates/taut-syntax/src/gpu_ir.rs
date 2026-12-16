//! Shared GPU Analysis IR & Pure AST Kernel Preparation (`taut-syntax`).
//!
//! Decouples GPU safety verification (`taut-verify`) from GPU shader emission (`taut-gpu`):
//! - `taut-verify` runs GPU graph hazard/fusion/barrier & Z3 write-disjointness analysis and
//!   produces [`GpuProgramAnalysis`] alongside diagnostics and proof records.
//! - `taut-gpu` consumes `(&Program, &GpuProgramAnalysis)` with ZERO dependency on `taut-verify`.

use crate::ast::*;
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

struct GpuDeviceInliner<'a> {
    device_fns: &'a BTreeMap<String, FnDecl>,
    counter: usize,
}

impl<'a> GpuDeviceInliner<'a> {
    fn fresh_prefix(&mut self) -> String {
        self.counter += 1;
        format!("taut_gd{}_", self.counter)
    }

    fn is_buffer_ty(ty: &TypeExpr) -> bool {
        matches!(
            ty,
            TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
        ) || matches!(ty, TypeExpr::Array { .. })
    }

    fn inline_block(&mut self, blk: &Block, depth: usize) -> Block {
        let mut out_stmts = Vec::with_capacity(blk.stmts.len());
        for s in &blk.stmts {
            self.inline_stmt(s, depth, &mut out_stmts);
        }
        let tail = blk.tail.as_deref().map(|t| Box::new(self.inline_expr(t, depth)));
        Block {
            stmts: out_stmts,
            tail,
            span: blk.span,
        }
    }

    fn try_expand_device_call(
        &mut self,
        expr: &Expr,
        depth: usize,
    ) -> Option<(Vec<Stmt>, Option<Expr>)> {
        if depth >= 8 {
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
        for (p, a) in dev_fn.params.iter().zip(args.iter()) {
            let arg_inlined = self.inline_expr(&a.value, depth + 1);
            // Direct alias substitution for `inout` or buffer (`List[...]`) identifier args so
            // shared memory (`var<workgroup>`) and storage buffers pass zero-copy across all GPU backends.
            if let ExprKind::Ident(arg_name) = &arg_inlined.kind {
                if p.is_inout || Self::is_buffer_ty(&p.ty) {
                    subst_ident.insert(p.name.clone(), arg_name.clone());
                    continue;
                }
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

        let mut renamed_body = self.rename_block(&dev_fn.body, &prefix, &subst_ident);
        // Recursively expand any nested `@gpu.device` calls inside the inlined body.
        renamed_body = self.inline_block(&renamed_body, depth + 1);
        preamble.extend(renamed_body.stmts);
        let tail = renamed_body.tail.map(|t| *t);
        Some((preamble, tail))
    }

    fn inline_stmt(&mut self, stmt: &Stmt, depth: usize, out: &mut Vec<Stmt>) {
        match stmt {
            Stmt::Expr { expr, is_discard, span } => {
                if let Some((stmts, tail)) = self.try_expand_device_call(expr, depth) {
                    out.extend(stmts);
                    if let Some(t) = tail {
                        out.push(Stmt::Expr { expr: t, is_discard: *is_discard, span: *span });
                    }
                    return;
                }
                out.push(Stmt::Expr {
                    expr: self.inline_expr(expr, depth),
                    is_discard: *is_discard,
                    span: *span,
                });
            }
            Stmt::Let { name, ty, value, is_mut, span } => {
                if let Some((stmts, Some(tail))) = self.try_expand_device_call(value, depth) {
                    out.extend(stmts);
                    out.push(Stmt::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        value: tail,
                        is_mut: *is_mut,
                        span: *span,
                    });
                    return;
                }
                out.push(Stmt::Let {
                    name: name.clone(),
                    ty: ty.clone(),
                    value: self.inline_expr(value, depth),
                    is_mut: *is_mut,
                    span: *span,
                });
            }
            Stmt::Assign { target, op, value, span , .. } => {
                if let Some((stmts, Some(tail))) = self.try_expand_device_call(value, depth) {
                    out.extend(stmts);
                    out.push(Stmt::Assign {
                        target: self.inline_expr(target, depth),
                        op: *op,
                        value: tail,
                        span: *span,
                     id: Default::default() });
                    return;
                }
                out.push(Stmt::Assign {
                    target: self.inline_expr(target, depth),
                    op: *op,
                    value: self.inline_expr(value, depth),
                    span: *span,
                 id: Default::default() });
            }
            Stmt::While { label, cond, invariants, decreases, body, span } => {
                out.push(Stmt::While {
                    label: label.clone(),
                    cond: self.inline_expr(cond, depth),
                    invariants: invariants.clone(),
                    decreases: decreases.clone(),
                    body: self.inline_block(body, depth),
                    span: *span,
                });
            }
            Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => {
                out.push(Stmt::For {
                    label: label.clone(),
                    binding: binding.clone(),
                    iter: self.inline_expr(iter, depth),
                    step: step.as_deref().map(|e| Box::new(self.inline_expr(e, depth))),
                    invariants: invariants.clone(),
                    decreases: decreases.clone(),
                    body: self.inline_block(body, depth),
                    span: *span,
                });
            }
            Stmt::Return { value, span } => {
                out.push(Stmt::Return {
                    value: value.as_ref().map(|e| self.inline_expr(e, depth)),
                    span: *span,
                });
            }
            Stmt::LetTuple { names, ty, value, is_mut, span } => {
                out.push(Stmt::LetTuple {
                    names: names.clone(),
                    ty: ty.clone(),
                    value: self.inline_expr(value, depth),
                    is_mut: *is_mut,
                    span: *span,
                });
            }
            Stmt::LetRecord { ty, fields, has_rest, value, is_mut, span } => {
                out.push(Stmt::LetRecord {
                    ty: ty.clone(),
                    fields: fields.clone(),
                    has_rest: *has_rest,
                    value: self.inline_expr(value, depth),
                    is_mut: *is_mut,
                    span: *span,
                });
            }
            other => out.push(other.clone()),
        }
    }

    fn inline_expr(&mut self, expr: &Expr, depth: usize) -> Expr {
        if let Some((stmts, tail)) = self.try_expand_device_call(expr, depth) {
            if stmts.is_empty() {
                if let Some(t) = tail {
                    return t;
                }
            }
            return Expr {
                kind: ExprKind::Block(Block {
                    stmts,
                    tail: tail.map(Box::new),
                    span: expr.span,
                }),
                span: expr.span,
             id: Default::default() };
        }
        let kind = match &expr.kind {
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.inline_expr(inner, depth)),
            },
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(self.inline_expr(left, depth)),
                right: Box::new(self.inline_expr(right, depth)),
            },
            ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
                expr: Box::new(self.inline_expr(inner, depth)),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(self.inline_expr(target, depth)),
                index: Box::new(self.inline_expr(index, depth)),
            },
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(self.inline_expr(target, depth)),
                field: field.clone(),
            },
            ExprKind::Range { start, end } => ExprKind::Range {
                start: Box::new(self.inline_expr(start, depth)),
                end: Box::new(self.inline_expr(end, depth)),
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: Box::new(self.inline_expr(callee, depth)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: self.inline_expr(&a.value, depth),
                    })
                    .collect(),
            },
            ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
                cond: Box::new(self.inline_expr(cond, depth)),
                then_block: self.inline_block(then_block, depth),
                else_branch: else_branch.as_deref().map(|e| Box::new(self.inline_expr(e, depth))),
            },
            ExprKind::Block(b) => ExprKind::Block(self.inline_block(b, depth)),
            ExprKind::Unsafe(b) => ExprKind::Unsafe(self.inline_block(b, depth)),
            ExprKind::Wrapping(b) => ExprKind::Wrapping(self.inline_block(b, depth)),
            ExprKind::List(es) => {
                ExprKind::List(es.iter().map(|e| self.inline_expr(e, depth)).collect())
            }
            ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
                value: Box::new(self.inline_expr(value, depth)),
                len: *len,
            },
            other => other.clone(),
        };
        Expr { kind, span: expr.span , id: Default::default() }
    }

    fn rename_block(&self, blk: &Block, prefix: &str, env: &BTreeMap<String, String>) -> Block {
        let mut cur_env = env.clone();
        let mut stmts = Vec::with_capacity(blk.stmts.len());
        for s in &blk.stmts {
            match s {
                Stmt::Let { name, ty, value, is_mut, span } => {
                    let nv = self.rename_expr(value, prefix, &cur_env);
                    let new_name = if name == "_" {
                        "_".into()
                    } else {
                        let rn = format!("{}{}", prefix, name);
                        cur_env.insert(name.clone(), rn.clone());
                        rn
                    };
                    stmts.push(Stmt::Let {
                        name: new_name,
                        ty: ty.clone(),
                        value: nv,
                        is_mut: *is_mut,
                        span: *span,
                    });
                }
                Stmt::LetTuple { names, ty, value, is_mut, span } => {
                    let nv = self.rename_expr(value, prefix, &cur_env);
                    let mut new_names = Vec::with_capacity(names.len());
                    for n in names {
                        if n == "_" {
                            new_names.push("_".into());
                        } else {
                            let rn = format!("{}{}", prefix, n);
                            cur_env.insert(n.clone(), rn.clone());
                            new_names.push(rn);
                        }
                    }
                    stmts.push(Stmt::LetTuple {
                        names: new_names,
                        ty: ty.clone(),
                        value: nv,
                        is_mut: *is_mut,
                        span: *span,
                    });
                }
                Stmt::LetRecord { ty, fields, has_rest, value, is_mut, span } => {
                    let nv = self.rename_expr(value, prefix, &cur_env);
                    let mut new_fields = Vec::with_capacity(fields.len());
                    for (fname, bname, fsp) in fields {
                        if bname == "_" {
                            new_fields.push((fname.clone(), "_".into(), *fsp));
                        } else {
                            let rn = format!("{}{}", prefix, bname);
                            cur_env.insert(bname.clone(), rn.clone());
                            new_fields.push((fname.clone(), rn, *fsp));
                        }
                    }
                    stmts.push(Stmt::LetRecord {
                        ty: ty.clone(),
                        fields: new_fields,
                        has_rest: *has_rest,
                        value: nv,
                        is_mut: *is_mut,
                        span: *span,
                    });
                }
                Stmt::Assign { target, op, value, span , .. } => {
                    stmts.push(Stmt::Assign {
                        target: self.rename_expr(target, prefix, &cur_env),
                        op: *op,
                        value: self.rename_expr(value, prefix, &cur_env),
                        span: *span,
                     id: Default::default() });
                }
                Stmt::Expr { expr, is_discard, span } => {
                    stmts.push(Stmt::Expr {
                        expr: self.rename_expr(expr, prefix, &cur_env),
                        is_discard: *is_discard,
                        span: *span,
                    });
                }
                Stmt::While { label, cond, invariants, decreases, body, span } => {
                    stmts.push(Stmt::While {
                        label: label.clone(),
                        cond: self.rename_expr(cond, prefix, &cur_env),
                        invariants: invariants.iter().map(|e| self.rename_expr(e, prefix, &cur_env)).collect(),
                        decreases: decreases
                            .as_deref()
                            .map(|e| Box::new(self.rename_expr(e, prefix, &cur_env))),
                        body: self.rename_block(body, prefix, &cur_env),
                        span: *span,
                    });
                }
                Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => {
                    let ni = self.rename_expr(iter, prefix, &cur_env);
                    let ns = step.as_deref().map(|e| Box::new(self.rename_expr(e, prefix, &cur_env)));
                    let mut b_env = cur_env.clone();
                    let new_binding = match binding {
                        ForBinding::Ident(v) => {
                            if v == "_" {
                                ForBinding::Ident("_".into())
                            } else {
                                let rn = format!("{}{}", prefix, v);
                                b_env.insert(v.clone(), rn.clone());
                                ForBinding::Ident(rn)
                            }
                        }
                        ForBinding::Tuple(vs) => ForBinding::Tuple(
                            vs.iter()
                                .map(|v| {
                                    if v == "_" {
                                        "_".into()
                                    } else {
                                        let rn = format!("{}{}", prefix, v);
                                        b_env.insert(v.clone(), rn.clone());
                                        rn
                                    }
                                })
                                .collect(),
                        ),
                    };
                    stmts.push(Stmt::For {
                        label: label.clone(),
                        binding: new_binding,
                        iter: ni,
                        step: ns,
                        invariants: invariants.iter().map(|e| self.rename_expr(e, prefix, &b_env)).collect(),
                        decreases: decreases
                            .as_deref()
                            .map(|e| Box::new(self.rename_expr(e, prefix, &b_env))),
                        body: self.rename_block(body, prefix, &b_env),
                        span: *span,
                    });
                }
                Stmt::Return { value, span } => {
                    stmts.push(Stmt::Return {
                        value: value.as_ref().map(|e| self.rename_expr(e, prefix, &cur_env)),
                        span: *span,
                    });
                }
                other => stmts.push(other.clone()),
            }
        }
        let tail = blk.tail.as_deref().map(|t| Box::new(self.rename_expr(t, prefix, &cur_env)));
        Block { stmts, tail, span: blk.span }
    }

    fn rename_expr(&self, expr: &Expr, prefix: &str, env: &BTreeMap<String, String>) -> Expr {
        let kind = match &expr.kind {
            ExprKind::Ident(s) => ExprKind::Ident(env.get(s).cloned().unwrap_or_else(|| s.clone())),
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.rename_expr(inner, prefix, env)),
            },
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(self.rename_expr(left, prefix, env)),
                right: Box::new(self.rename_expr(right, prefix, env)),
            },
            ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
                expr: Box::new(self.rename_expr(inner, prefix, env)),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(self.rename_expr(target, prefix, env)),
                index: Box::new(self.rename_expr(index, prefix, env)),
            },
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(self.rename_expr(target, prefix, env)),
                field: field.clone(),
            },
            ExprKind::Range { start, end } => ExprKind::Range {
                start: Box::new(self.rename_expr(start, prefix, env)),
                end: Box::new(self.rename_expr(end, prefix, env)),
            },
            ExprKind::Call { callee, args } => {
                // Keep function/builtin names intact while renaming arguments.
                let new_callee = match &callee.kind {
                    ExprKind::Ident(_) => (**callee).clone(),
                    _ => self.rename_expr(callee, prefix, env),
                };
                ExprKind::Call {
                    callee: Box::new(new_callee),
                    args: args
                        .iter()
                        .map(|a| CallArg {
                            name: a.name.clone(),
                            value: self.rename_expr(&a.value, prefix, env),
                        })
                        .collect(),
                }
            }
            ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
                cond: Box::new(self.rename_expr(cond, prefix, env)),
                then_block: self.rename_block(then_block, prefix, env),
                else_branch: else_branch
                    .as_deref()
                    .map(|e| Box::new(self.rename_expr(e, prefix, env))),
            },
            ExprKind::Block(b) => ExprKind::Block(self.rename_block(b, prefix, env)),
            ExprKind::Unsafe(b) => ExprKind::Unsafe(self.rename_block(b, prefix, env)),
            ExprKind::Wrapping(b) => ExprKind::Wrapping(self.rename_block(b, prefix, env)),
            ExprKind::List(es) => {
                ExprKind::List(es.iter().map(|e| self.rename_expr(e, prefix, env)).collect())
            }
            ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
                value: Box::new(self.rename_expr(value, prefix, env)),
                len: *len,
            },
            other => other.clone(),
        };
        Expr { kind, span: expr.span , id: Default::default() }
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
    let mut inliner = GpuDeviceInliner {
        device_fns: &device_fns,
        counter: 0,
    };
    let mut out = f.clone();
    out.body = inliner.inline_block(&f.body, 0);
    out
}

pub fn inline_gpu_device_calls(program: &Program) -> Program {
    let mut device_fns = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            if has_device_attr(&f.attrs) {
                device_fns.insert(f.name.clone(), f.clone());
            }
        }
    }
    if device_fns.is_empty() {
        return program.clone();
    }
    let mut inliner = GpuDeviceInliner {
        device_fns: &device_fns,
        counter: 0,
    };
    let mut out = program.clone();
    for item in &mut out.items {
        if let Item::Fn(f) = item {
            if has_kernel_attr(&f.attrs) {
                f.body = inliner.inline_block(&f.body, 0);
            }
        }
    }
    out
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
    fn fold_expr(e: &Expr, has_sg: bool, has_f16: bool, is_wgsl: bool) -> Expr {
        match &e.kind {
            ExprKind::Call { callee, args } if args.is_empty() => {
                if let ExprKind::Ident(name) = &callee.kind {
                    if name == "gpu_target_has_subgroups" {
                        return Expr { kind: ExprKind::Bool(has_sg), span: e.span , id: Default::default() };
                    }
                    if name == "gpu_target_has_f16" {
                        return Expr { kind: ExprKind::Bool(has_f16), span: e.span , id: Default::default() };
                    }
                    if name == "gpu_target_is_wgsl" {
                        return Expr { kind: ExprKind::Bool(is_wgsl), span: e.span , id: Default::default() };
                    }
                }
                e.clone()
            }
            ExprKind::Unary { op: UnOp::Not, expr: inner } => {
                let ni = fold_expr(inner, has_sg, has_f16, is_wgsl);
                if let ExprKind::Bool(b) = ni.kind {
                    return Expr { kind: ExprKind::Bool(!b), span: e.span , id: Default::default() };
                }
                Expr { kind: ExprKind::Unary { op: UnOp::Not, expr: Box::new(ni) }, span: e.span , id: Default::default() }
            }
            ExprKind::Unary { op, expr: inner } => Expr {
                kind: ExprKind::Unary { op: *op, expr: Box::new(fold_expr(inner, has_sg, has_f16, is_wgsl)) },
                span: e.span,
             id: Default::default() },
            ExprKind::Binary { op, left, right } => {
                let nl = fold_expr(left, has_sg, has_f16, is_wgsl);
                let nr = fold_expr(right, has_sg, has_f16, is_wgsl);
                match (op, &nl.kind, &nr.kind) {
                    (BinOp::And, ExprKind::Bool(false), _) | (BinOp::And, _, ExprKind::Bool(false)) => {
                        return Expr { kind: ExprKind::Bool(false), span: e.span , id: Default::default() };
                    }
                    (BinOp::And, ExprKind::Bool(true), _) => return nr,
                    (BinOp::And, _, ExprKind::Bool(true)) => return nl,
                    (BinOp::Or, ExprKind::Bool(true), _) | (BinOp::Or, _, ExprKind::Bool(true)) => {
                        return Expr { kind: ExprKind::Bool(true), span: e.span , id: Default::default() };
                    }
                    (BinOp::Or, ExprKind::Bool(false), _) => return nr,
                    (BinOp::Or, _, ExprKind::Bool(false)) => return nl,
                    _ => {}
                }
                Expr {
                    kind: ExprKind::Binary { op: *op, left: Box::new(nl), right: Box::new(nr) },
                    span: e.span,
                 id: Default::default() }
            }
            ExprKind::If { cond, then_block, else_branch } => {
                let nc = fold_expr(cond, has_sg, has_f16, is_wgsl);
                if let ExprKind::Bool(b) = nc.kind {
                    if b {
                        let nb = fold_block(then_block, has_sg, has_f16, is_wgsl);
                        if nb.stmts.is_empty() {
                            if let Some(t) = nb.tail {
                                return *t;
                            }
                        }
                        return Expr { kind: ExprKind::Block(nb), span: e.span , id: Default::default() };
                    } else if let Some(eb) = else_branch {
                        return fold_expr(eb, has_sg, has_f16, is_wgsl);
                    } else {
                        return Expr {
                            kind: ExprKind::Block(Block { stmts: Vec::new(), tail: None, span: e.span }),
                            span: e.span,
                         id: Default::default() };
                    }
                }
                Expr {
                    kind: ExprKind::If {
                        cond: Box::new(nc),
                        then_block: fold_block(then_block, has_sg, has_f16, is_wgsl),
                        else_branch: else_branch
                            .as_deref()
                            .map(|eb| Box::new(fold_expr(eb, has_sg, has_f16, is_wgsl))),
                    },
                    span: e.span,
                 id: Default::default() }
            }
            ExprKind::Block(b) => Expr { kind: ExprKind::Block(fold_block(b, has_sg, has_f16, is_wgsl)), span: e.span , id: Default::default() },
            ExprKind::Unsafe(b) => Expr { kind: ExprKind::Unsafe(fold_block(b, has_sg, has_f16, is_wgsl)), span: e.span , id: Default::default() },
            ExprKind::Wrapping(b) => Expr { kind: ExprKind::Wrapping(fold_block(b, has_sg, has_f16, is_wgsl)), span: e.span , id: Default::default() },
            ExprKind::Cast { expr: inner, ty, mode } => Expr {
                kind: ExprKind::Cast { expr: Box::new(fold_expr(inner, has_sg, has_f16, is_wgsl)), ty: ty.clone(), mode: *mode },
                span: e.span,
             id: Default::default() },
            ExprKind::Index { target, index } => Expr {
                kind: ExprKind::Index {
                    target: Box::new(fold_expr(target, has_sg, has_f16, is_wgsl)),
                    index: Box::new(fold_expr(index, has_sg, has_f16, is_wgsl)),
                },
                span: e.span,
             id: Default::default() },
            ExprKind::Field { target, field } => Expr {
                kind: ExprKind::Field {
                    target: Box::new(fold_expr(target, has_sg, has_f16, is_wgsl)),
                    field: field.clone(),
                },
                span: e.span,
             id: Default::default() },
            ExprKind::Call { callee, args } => Expr {
                kind: ExprKind::Call {
                    callee: Box::new(fold_expr(callee, has_sg, has_f16, is_wgsl)),
                    args: args
                        .iter()
                        .map(|a| CallArg {
                            name: a.name.clone(),
                            value: fold_expr(&a.value, has_sg, has_f16, is_wgsl),
                        })
                        .collect(),
                },
                span: e.span,
             id: Default::default() },
            _ => e.clone(),
        }
    }

    fn fold_block(blk: &Block, has_sg: bool, has_f16: bool, is_wgsl: bool) -> Block {
        let mut out = Vec::with_capacity(blk.stmts.len());
        for s in &blk.stmts {
            match s {
                Stmt::Expr { expr, is_discard, span } => {
                    let was_if = matches!(expr.kind, ExprKind::If { .. });
                    let fe = fold_expr(expr, has_sg, has_f16, is_wgsl);
                    if was_if {
                        if let ExprKind::Block(inner) = fe.kind {
                            out.extend(inner.stmts);
                            if let Some(t) = inner.tail {
                                out.push(Stmt::Expr { expr: *t, is_discard: *is_discard, span: *span });
                            }
                            continue;
                        }
                    }
                    out.push(Stmt::Expr { expr: fe, is_discard: *is_discard, span: *span });
                }
                Stmt::Let { name, ty, value, is_mut, span } => {
                    let was_if = matches!(value.kind, ExprKind::If { .. });
                    let fv = fold_expr(value, has_sg, has_f16, is_wgsl);
                    if was_if {
                        if let ExprKind::Block(inner) = fv.kind {
                            if let Some(t) = inner.tail {
                                out.extend(inner.stmts);
                                out.push(Stmt::Let {
                                    name: name.clone(),
                                    ty: ty.clone(),
                                    value: *t,
                                    is_mut: *is_mut,
                                    span: *span,
                                });
                                continue;
                            }
                            out.extend(inner.stmts);
                            continue;
                        }
                    }
                    out.push(Stmt::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        value: fv,
                        is_mut: *is_mut,
                        span: *span,
                    });
                }
                Stmt::Assign { target, op, value, span , .. } => {
                    let was_if = matches!(value.kind, ExprKind::If { .. });
                    let fv = fold_expr(value, has_sg, has_f16, is_wgsl);
                    let fspan = fv.span;
                    match fv.kind {
                        ExprKind::Block(inner) if was_if && inner.tail.is_some() => {
                            out.extend(inner.stmts);
                            out.push(Stmt::Assign {
                                target: fold_expr(target, has_sg, has_f16, is_wgsl),
                                op: *op,
                                value: *inner.tail.unwrap(),
                                span: *span,
                             id: Default::default() });
                        }
                        other => {
                            out.push(Stmt::Assign {
                                target: fold_expr(target, has_sg, has_f16, is_wgsl),
                                op: *op,
                                value: Expr { kind: other, span: fspan , id: Default::default() },
                                span: *span,
                             id: Default::default() });
                        }
                    }
                }
                Stmt::While { label, cond, invariants, decreases, body, span } => {
                    out.push(Stmt::While {
                        label: label.clone(),
                        cond: fold_expr(cond, has_sg, has_f16, is_wgsl),
                        invariants: invariants.clone(),
                        decreases: decreases.clone(),
                        body: fold_block(body, has_sg, has_f16, is_wgsl),
                        span: *span,
                    });
                }
                Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => {
                    out.push(Stmt::For {
                        label: label.clone(),
                        binding: binding.clone(),
                        iter: fold_expr(iter, has_sg, has_f16, is_wgsl),
                        step: step.as_deref().map(|e| Box::new(fold_expr(e, has_sg, has_f16, is_wgsl))),
                        invariants: invariants.clone(),
                        decreases: decreases.clone(),
                        body: fold_block(body, has_sg, has_f16, is_wgsl),
                        span: *span,
                    });
                }
                other => out.push(other.clone()),
            }
        }
        let tail = blk.tail.as_deref().map(|t| Box::new(fold_expr(t, has_sg, has_f16, is_wgsl)));
        Block { stmts: out, tail, span: blk.span }
    }

    let mut out = program.clone();
    for item in &mut out.items {
        if let Item::Fn(f) = item {
            if has_kernel_attr(&f.attrs) {
                f.body = fold_block(&f.body, has_subgroups, has_f16, is_wgsl);
            }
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
    let tmp = Program {
        items: vec![Item::Fn(f.clone())],
        source_files: Vec::new(),
        file_packages: Vec::new(),
        file_pkg_roots: Vec::new(),
        test_file_ids: Vec::new(),
        file_visibility: Vec::new(),
        build_config: BTreeMap::new(),
        comptime_items: Vec::new(),
        comptime_diagnostics: Vec::new(),
        comptime_artifacts: BTreeMap::new(),
        node_provenance: BTreeMap::new(),
        target_cfg: crate::active_target_cfg(),
        target_filtered_files: Default::default(),
        embedded_assets: Vec::new(),
        embedded_dir_consts: Default::default(),
    };
    let folded = fold_gpu_target_capabilities(&tmp, has_subgroups, has_f16, is_wgsl);
    match folded.items.into_iter().next() {
        Some(Item::Fn(out)) => out,
        _ => f.clone(),
    }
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

pub fn scan_embedded_gpu_calls(prog: &Program) -> EmbeddedGpuNeeds {
    let mut needs = EmbeddedGpuNeeds::default();
    for item in &prog.items {
        match item {
            Item::Fn(f) => scan_block_for_embedded_gpu(&f.body, &mut needs),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    scan_block_for_embedded_gpu(&m.body, &mut needs);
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
    for item in &mut prog.items {
        match item {
            Item::Fn(f) => replace_block_embedded_gpu(&mut f.body, srcs, opt_cache),
            Item::Impl(imp) => {
                for m in &mut imp.methods {
                    replace_block_embedded_gpu(&mut m.body, srcs, opt_cache);
                }
            }
            _ => {}
        }
    }
}

fn scan_block_for_embedded_gpu(blk: &Block, needs: &mut EmbeddedGpuNeeds) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => {
                scan_expr_for_embedded_gpu(value, needs);
            }
            Stmt::Assign { target, value, .. } => {
                scan_expr_for_embedded_gpu(target, needs);
                scan_expr_for_embedded_gpu(value, needs);
            }
            Stmt::Return { value: Some(v), .. } => scan_expr_for_embedded_gpu(v, needs),
            Stmt::Assert { cond, .. } => scan_expr_for_embedded_gpu(cond, needs),
            Stmt::While { cond, body, .. } => {
                scan_expr_for_embedded_gpu(cond, needs);
                scan_block_for_embedded_gpu(body, needs);
            }
            Stmt::For { iter, body, .. } => {
                scan_expr_for_embedded_gpu(iter, needs);
                scan_block_for_embedded_gpu(body, needs);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                scan_block_for_embedded_gpu(body, needs);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        scan_expr_for_embedded_gpu(t, needs);
    }
}

fn scan_expr_for_embedded_gpu(expr: &Expr, needs: &mut EmbeddedGpuNeeds) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if args.is_empty() {
                if let ExprKind::Ident(name) = &callee.kind {
                    match name.as_str() {
                        "gpu_embedded_msl" => { needs.basic[0] = true; return; }
                        "gpu_embedded_wgsl" => { needs.basic[1] = true; return; }
                        "gpu_embedded_cuda" => { needs.basic[2] = true; return; }
                        "gpu_embedded_stablehlo" => { needs.basic[3] = true; return; }
                        "gpu_embedded_plan" => { needs.basic[4] = true; return; }
                        _ => {}
                    }
                }
            } else if args.len() == 1 {
                if let (ExprKind::Ident(name), ExprKind::Str(spec)) = (&callee.kind, &args[0].value.kind) {
                    let kind = match name.as_str() {
                        "gpu_embedded_msl_opt" => Some(0u8),
                        "gpu_embedded_plan_opt" => Some(1u8),
                        "gpu_embedded_cuda_opt" => Some(2u8),
                        "gpu_embedded_stablehlo_opt" => Some(3u8),
                        _ => None,
                    };
                    if let Some(k) = kind {
                        needs.opt_specs.insert((k, spec.clone()));
                        return;
                    }
                }
            }
            scan_expr_for_embedded_gpu(callee, needs);
            for a in args {
                scan_expr_for_embedded_gpu(&a.value, needs);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            scan_expr_for_embedded_gpu(left, needs);
            scan_expr_for_embedded_gpu(right, needs);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => scan_expr_for_embedded_gpu(e, needs),
        ExprKind::Index { target, index } => {
            scan_expr_for_embedded_gpu(target, needs);
            scan_expr_for_embedded_gpu(index, needs);
        }
        ExprKind::If { cond, then_block, else_branch } => {
            scan_expr_for_embedded_gpu(cond, needs);
            scan_block_for_embedded_gpu(then_block, needs);
            if let Some(eb) = else_branch {
                scan_expr_for_embedded_gpu(eb, needs);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            scan_expr_for_embedded_gpu(scrutinee, needs);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    scan_expr_for_embedded_gpu(g, needs);
                }
                scan_expr_for_embedded_gpu(&arm.body, needs);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) => scan_block_for_embedded_gpu(b, needs),
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                scan_expr_for_embedded_gpu(e, needs);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_for_embedded_gpu(v, needs);
            }
        }
        _ => {}
    }
}

fn replace_block_embedded_gpu(
    blk: &mut Block,
    srcs: &[Option<&str>; 5],
    opt_cache: &BTreeMap<(u8, String), String>,
) {
    for s in &mut blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => {
                replace_expr_embedded_gpu(value, srcs, opt_cache);
            }
            Stmt::Assign { target, value, .. } => {
                replace_expr_embedded_gpu(target, srcs, opt_cache);
                replace_expr_embedded_gpu(value, srcs, opt_cache);
            }
            Stmt::Return { value: Some(v), .. } => replace_expr_embedded_gpu(v, srcs, opt_cache),
            Stmt::Assert { cond, .. } => replace_expr_embedded_gpu(cond, srcs, opt_cache),
            Stmt::While { cond, body, .. } => {
                replace_expr_embedded_gpu(cond, srcs, opt_cache);
                replace_block_embedded_gpu(body, srcs, opt_cache);
            }
            Stmt::For { iter, body, .. } => {
                replace_expr_embedded_gpu(iter, srcs, opt_cache);
                replace_block_embedded_gpu(body, srcs, opt_cache);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                replace_block_embedded_gpu(body, srcs, opt_cache);
            }
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        replace_expr_embedded_gpu(t, srcs, opt_cache);
    }
}

fn replace_expr_embedded_gpu(
    expr: &mut Expr,
    srcs: &[Option<&str>; 5],
    opt_cache: &BTreeMap<(u8, String), String>,
) {
    if let ExprKind::Call { callee, args } = &expr.kind {
        if args.is_empty() {
            if let ExprKind::Ident(name) = &callee.kind {
                let idx = match name.as_str() {
                    "gpu_embedded_msl" => Some(0),
                    "gpu_embedded_wgsl" => Some(1),
                    "gpu_embedded_cuda" => Some(2),
                    "gpu_embedded_stablehlo" => Some(3),
                    "gpu_embedded_plan" => Some(4),
                    _ => None,
                };
                if let Some(k) = idx {
                    if let Some(s) = srcs[k] {
                        expr.kind = ExprKind::Str(s.to_string());
                        return;
                    }
                }
            }
        } else if args.len() == 1 {
            if let (ExprKind::Ident(name), ExprKind::Str(spec)) = (&callee.kind, &args[0].value.kind) {
                let kind = match name.as_str() {
                    "gpu_embedded_msl_opt" => Some(0u8),
                    "gpu_embedded_plan_opt" => Some(1u8),
                    "gpu_embedded_cuda_opt" => Some(2u8),
                    "gpu_embedded_stablehlo_opt" => Some(3u8),
                    _ => None,
                };
                if let Some(k) = kind {
                    if let Some(s) = opt_cache.get(&(k, spec.clone())) {
                        expr.kind = ExprKind::Str(s.clone());
                        return;
                    }
                }
            }
        }
    }
    match &mut expr.kind {
        ExprKind::Call { callee, args } => {
            replace_expr_embedded_gpu(callee, srcs, opt_cache);
            for a in args {
                replace_expr_embedded_gpu(&mut a.value, srcs, opt_cache);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            replace_expr_embedded_gpu(left, srcs, opt_cache);
            replace_expr_embedded_gpu(right, srcs, opt_cache);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => replace_expr_embedded_gpu(e, srcs, opt_cache),
        ExprKind::Index { target, index } => {
            replace_expr_embedded_gpu(target, srcs, opt_cache);
            replace_expr_embedded_gpu(index, srcs, opt_cache);
        }
        ExprKind::If { cond, then_block, else_branch } => {
            replace_expr_embedded_gpu(cond, srcs, opt_cache);
            replace_block_embedded_gpu(then_block, srcs, opt_cache);
            if let Some(eb) = else_branch {
                replace_expr_embedded_gpu(eb, srcs, opt_cache);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            replace_expr_embedded_gpu(scrutinee, srcs, opt_cache);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    replace_expr_embedded_gpu(g, srcs, opt_cache);
                }
                replace_expr_embedded_gpu(&mut arm.body, srcs, opt_cache);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) => replace_block_embedded_gpu(b, srcs, opt_cache),
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                replace_expr_embedded_gpu(e, srcs, opt_cache);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                replace_expr_embedded_gpu(v, srcs, opt_cache);
            }
        }
        _ => {}
    }
}
