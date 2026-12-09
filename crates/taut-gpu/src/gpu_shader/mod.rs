//! Single-Source `@gpu.kernel` + `@gpu.struct` + `@gpu.graph` -> Apple Metal (MSL), WebGPU (WGSL),
//! and Browser WebGPU ESM Host Dispatcher (`--emit-msl`, `--emit-wgsl`, `--emit-webgpu`).
//!
//! Zero new keywords: lowers pure Taut `@gpu.struct` records and `@gpu.kernel` functions (including
//! `gpu_shared_f32(N)` threadgroup/workgroup memory and `gpu_barrier()` synchronization) directly
//! into BOTH native Apple Silicon Metal Shading Language (`.metal`) AND portable WebGPU Shading
//! Language (`.wgsl`), with real AST-level producer-consumer kernel fusion for `@gpu.graph`!

mod pointwise_hlo;

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ShaderTarget {
    Msl,
    Wgsl,
}

pub(super) fn map_gpu_scalar(name: &str, target: ShaderTarget) -> &'static str {
    match (name, target) {
        ("Float16", ShaderTarget::Msl) => "half",
        ("Float16", ShaderTarget::Wgsl) => "f16",
        ("BFloat16", ShaderTarget::Msl) => "bfloat",
        // WGSL computes BFloat16 values in f32 registers with exact 2-byte packed u32 storage & RNE rounding.
        ("BFloat16", ShaderTarget::Wgsl) => "f32",
        ("Float32" | "Float" | "Float64", ShaderTarget::Msl) => "float",
        ("Float32" | "Float" | "Float64", ShaderTarget::Wgsl) => "f32",
        ("Int32" | "Int" | "Int64", ShaderTarget::Msl) => "int",
        ("Int32" | "Int" | "Int64", ShaderTarget::Wgsl) => "i32",
        ("UInt32" | "UInt64" | "USize", ShaderTarget::Msl) => "uint",
        ("UInt32" | "UInt64" | "USize", ShaderTarget::Wgsl) => "u32",
        ("UInt8" | "Bytes", ShaderTarget::Msl) => "uchar",
        ("UInt8" | "Bytes", ShaderTarget::Wgsl) => "u32",
        ("Int8", ShaderTarget::Msl) => "char",
        ("Int8", ShaderTarget::Wgsl) => "i32",
        ("UInt16", ShaderTarget::Msl) => "ushort",
        ("UInt16", ShaderTarget::Wgsl) => "u32",
        ("Int16", ShaderTarget::Msl) => "short",
        ("Int16", ShaderTarget::Wgsl) => "i32",
        ("Bool", _) => "bool",
        _ => match target {
            ShaderTarget::Msl => "float",
            ShaderTarget::Wgsl => "f32",
        },
    }
}

pub(super) fn collect_type_aliases(program: &Program) -> BTreeMap<String, TypeExpr> {
    let mut aliases = BTreeMap::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            aliases.insert(ta.name.clone(), ta.base.clone());
        }
    }
    aliases
}

pub(super) fn resolve_type_alias<'a>(
    ty: &'a TypeExpr,
    aliases: &'a BTreeMap<String, TypeExpr>,
) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        if let TypeExpr::Named { name, args, .. } = cur {
            if args.is_empty() {
                if let Some(next) = aliases.get(name) {
                    cur = next;
                    continue;
                }
            }
        }
        break;
    }
    cur
}

pub(super) fn is_bf16_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_type_alias(ty, aliases),
        TypeExpr::Named { name, args, .. } if name == "BFloat16" && args.is_empty()
    )
}

pub(super) fn is_bf16_buf(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_type_alias(ty, aliases) {
        TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
            is_bf16_type(&args[0], aliases)
        }
        _ => false,
    }
}

pub(super) fn map_type_name_with_aliases(
    ty: &TypeExpr,
    target: ShaderTarget,
    aliases: &BTreeMap<String, TypeExpr>,
) -> String {
    match resolve_type_alias(ty, aliases) {
        TypeExpr::Named { name, args, .. } => {
            if name == "List" && args.len() == 1 {
                return map_type_name_with_aliases(&args[0], target, aliases);
            }
            if name == "SimdVec" && args.len() == 2 {
                let elem = map_type_name_with_aliases(&args[0], target, aliases);
                let lanes = args[1].display_name();
                return match target {
                    ShaderTarget::Msl => format!("{}{}", elem, lanes),
                    ShaderTarget::Wgsl => format!("vec{}<{}>", lanes, elem),
                };
            }
            if matches!(
                name.as_str(),
                "Float16" | "BFloat16" | "Float32" | "Float" | "Float64" | "Int32" | "Int" | "Int64" | "UInt32" | "UInt64" | "USize" | "UInt8" | "Int8" | "UInt16" | "Int16" | "Bytes" | "Bool"
            ) {
                map_gpu_scalar(name, target).to_string()
            } else {
                name.clone()
            }
        }
        TypeExpr::Array { elem, len, .. } => {
            let et = map_type_name_with_aliases(elem, target, aliases);
            match target {
                ShaderTarget::Msl => format!("{}[{}]", et, len),
                ShaderTarget::Wgsl => format!("array<{}, {}>", et, len),
            }
        }
        _ => map_gpu_scalar("Float32", target).to_string(),
    }
}

pub(super) fn map_type_name(ty: &TypeExpr, target: ShaderTarget) -> String {
    let empty = BTreeMap::new();
    map_type_name_with_aliases(ty, target, &empty)
}

pub(super) fn is_buffer_param(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named { name, .. } if name == "List" || name == "Bytes")
}

/// Returns `(byte_width, is_signed)` for packed sub-32-bit storage buffers on WGSL
/// (which packs `UInt8`/`Int8`/`UInt16`/`Int16` inside `array<u32>`).
pub(super) fn subword_buf_info_with_aliases(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
) -> Option<(u8, bool)> {
    match resolve_type_alias(ty, aliases) {
        TypeExpr::Named { name, args, .. } => {
            if name == "Bytes" {
                return Some((1, false));
            }
            if name == "List" && args.len() == 1 {
                if let TypeExpr::Named { name: elem, .. } = resolve_type_alias(&args[0], aliases) {
                    return match elem.as_str() {
                        "UInt8" => Some((1, false)),
                        "Int8" => Some((1, true)),
                        "UInt16" => Some((2, false)),
                        "Int16" => Some((2, true)),
                        _ => None,
                    };
                }
            }
            None
        }
        _ => None,
    }
}

#[derive(Clone, Debug)]
pub(super) struct PackedStructField {
    pub byte_offset: usize,
    pub kind: &'static str, // "bf16" | "f32" | "i32" | "u32" | "f16"
}

/// Computes packed 2-byte std430 layouts for `@gpu.struct` records containing `BFloat16` fields
/// so WGSL preserves exact 2-byte field offsets via `_bf16_words: array<u32, N>`.
pub(super) fn collect_wgsl_bf16_packed_structs(
    program: &Program,
    aliases: &BTreeMap<String, TypeExpr>,
) -> (BTreeMap<String, usize>, BTreeMap<(String, String), PackedStructField>) {
    let mut struct_words = BTreeMap::new();
    let mut field_map = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            if !taut_syntax::has_gpu_struct(&r.attrs) {
                continue;
            }
            let has_bf16 = r.fields.iter().any(|f| is_bf16_type(&f.ty, aliases));
            if !has_bf16 {
                continue;
            }
            let mut off = 0usize;
            for f in &r.fields {
                let resolved = resolve_type_alias(&f.ty, aliases);
                let (sz, align, kind) = match resolved {
                    TypeExpr::Named { name, .. } => match name.as_str() {
                        "BFloat16" => (2, 2, "bf16"),
                        "Float16" => (2, 2, "f16"),
                        "Float32" | "Float" | "Float64" => (4, 4, "f32"),
                        "UInt32" | "UInt64" | "USize" | "Bool" => (4, 4, "u32"),
                        _ => (4, 4, "i32"),
                    },
                    _ => (4, 4, "i32"),
                };
                off = (off + align - 1) & !(align - 1);
                field_map.insert(
                    (r.name.clone(), f.name.clone()),
                    PackedStructField { byte_offset: off, kind },
                );
                off += sz;
            }
            let words = ((off + 3) / 4).max(1);
            struct_words.insert(r.name.clone(), words);
        }
    }
    (struct_words, field_map)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SharedElemKind {
    F32,
    F16,
    I32,
    U32,
}

impl SharedElemKind {
    pub(super) fn from_builtin(name: &str) -> Option<Self> {
        match name {
            "gpu_shared_f32" => Some(Self::F32),
            "gpu_shared_f16" => Some(Self::F16),
            "gpu_shared_i32" => Some(Self::I32),
            "gpu_shared_u32" => Some(Self::U32),
            _ => None,
        }
    }

    pub(super) fn taut_scalar_name(self) -> &'static str {
        match self {
            Self::F32 => "Float32",
            Self::F16 => "Float16",
            Self::I32 => "Int32",
            Self::U32 => "UInt32",
        }
    }

    pub(super) fn wgsl_ty(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F16 => "f16",
            Self::I32 => "i32",
            Self::U32 => "u32",
        }
    }

    pub(super) fn glsl_ty(self) -> &'static str {
        match self {
            Self::F32 => "float",
            Self::F16 => "float16_t",
            Self::I32 => "int",
            Self::U32 => "uint",
        }
    }
}

/// Scans a block (recursively) for `let/var name = gpu_shared_{f32,f16,i32,u32}(N)`
/// declarations (used for WGSL module-level `var<workgroup>` and Vulkan GLSL `shared`).
pub(super) fn collect_shared_arrays(blk: &Block, out: &mut Vec<(String, i64, SharedElemKind)>) {
    pub(super) fn collect_in_expr(e: &Expr, out: &mut Vec<(String, i64, SharedElemKind)>) {
        match &e.kind {
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                collect_shared_arrays(b, out);
            }
            ExprKind::If { cond, then_block, else_branch } => {
                collect_in_expr(cond, out);
                collect_shared_arrays(then_block, out);
                if let Some(eb) = else_branch {
                    collect_in_expr(eb, out);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                collect_in_expr(scrutinee, out);
                for a in arms {
                    if let Some(g) = &a.guard {
                        collect_in_expr(g, out);
                    }
                    collect_in_expr(&a.body, out);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                collect_in_expr(left, out);
                collect_in_expr(right, out);
            }
            ExprKind::Unary { expr, .. }
            | ExprKind::Cast { expr, .. }
            | ExprKind::Field { target: expr, .. } => collect_in_expr(expr, out),
            ExprKind::Index { target, index } => {
                collect_in_expr(target, out);
                collect_in_expr(index, out);
            }
            ExprKind::Call { callee, args } => {
                collect_in_expr(callee, out);
                for a in args {
                    collect_in_expr(&a.value, out);
                }
            }
            _ => {}
        }
    }
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                if let ExprKind::Call { callee, args } = &value.kind {
                    if let ExprKind::Ident(s) = &callee.kind {
                        if let Some(kind) = SharedElemKind::from_builtin(s) {
                            if args.len() == 1 {
                                if let ExprKind::Int(sz) = &args[0].value.kind {
                                    out.push((name.clone(), (*sz).max(1), kind));
                                    continue;
                                }
                            }
                        }
                    }
                }
                collect_in_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_in_expr(target, out);
                collect_in_expr(value, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_in_expr(cond, out);
                collect_shared_arrays(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_in_expr(iter, out);
                collect_shared_arrays(body, out);
            }
            Stmt::Expr { expr, .. } => collect_in_expr(expr, out),
            Stmt::Return { value: Some(v), .. } => collect_in_expr(v, out),
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_in_expr(tail, out);
    }
}

pub(super) fn block_uses_builtin(blk: &Block, names: &[&str]) -> bool {
    pub(super) fn expr_uses(e: &Expr, names: &[&str]) -> bool {
        match &e.kind {
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(s) = &callee.kind {
                    if names.contains(&s.as_str()) {
                        return true;
                    }
                }
                expr_uses(callee, names) || args.iter().any(|a| expr_uses(&a.value, names))
            }
            ExprKind::Binary { left, right, .. } => expr_uses(left, names) || expr_uses(right, names),
            ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::Field { target: expr, .. } => {
                expr_uses(expr, names)
            }
            ExprKind::Index { target, index } => expr_uses(target, names) || expr_uses(index, names),
            ExprKind::Range { start, end } => expr_uses(start, names) || expr_uses(end, names),
            ExprKind::If { cond, then_block, else_branch } => {
                expr_uses(cond, names)
                    || block_uses_builtin(then_block, names)
                    || else_branch.as_deref().is_some_and(|eb| expr_uses(eb, names))
            }
            ExprKind::Match { scrutinee, arms } => {
                expr_uses(scrutinee, names)
                    || arms.iter().any(|a| {
                        a.guard.as_ref().is_some_and(|g| expr_uses(g, names))
                            || expr_uses(&a.body, names)
                    })
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                block_uses_builtin(b, names)
            }
            ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(|x| expr_uses(x, names)),
            ExprKind::ArrayRepeat { value, .. } => expr_uses(value, names),
            _ => false,
        }
    }
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => {
                if expr_uses(value, names) {
                    return true;
                }
            }
            Stmt::Assign { target, value, .. } => {
                if expr_uses(target, names) || expr_uses(value, names) {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_uses(cond, names) || block_uses_builtin(body, names) {
                    return true;
                }
            }
            Stmt::For { iter, body, .. } => {
                if expr_uses(iter, names) || block_uses_builtin(body, names) {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_uses(v, names) {
                    return true;
                }
            }
            _ => {}
        }
    }
    blk.tail.as_deref().is_some_and(|e| expr_uses(e, names))
}

/// Returns `true` if lowering `expr` requires emitting statements (e.g., block statements,
/// statement-bearing `if`, `match`, or any subexpression containing one).
pub(super) fn expr_has_stmts(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            !b.stmts.is_empty() || b.tail.as_deref().is_some_and(expr_has_stmts)
        }
        ExprKind::If { cond, then_block, else_branch } => {
            expr_has_stmts(cond)
                || !then_block.stmts.is_empty()
                || then_block.tail.as_deref().is_some_and(expr_has_stmts)
                || match else_branch.as_deref() {
                    None => true,
                    Some(eb) => match &eb.kind {
                        ExprKind::Block(b) => {
                            !b.stmts.is_empty() || b.tail.as_deref().is_some_and(expr_has_stmts)
                        }
                        _ => expr_has_stmts(eb),
                    },
                }
        }
        ExprKind::Match { .. } => true,
        ExprKind::Binary { left, right, .. } => expr_has_stmts(left) || expr_has_stmts(right),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. } => expr_has_stmts(inner),
        ExprKind::Index { target, index } => expr_has_stmts(target) || expr_has_stmts(index),
        ExprKind::Call { callee, args } => {
            expr_has_stmts(callee) || args.iter().any(|a| expr_has_stmts(&a.value))
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(expr_has_stmts),
        ExprKind::ArrayRepeat { value, .. } => expr_has_stmts(value),
        _ => false,
    }
}

pub(super) fn is_pure_literal_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) => true,
        ExprKind::Cast { expr: inner, .. } => is_pure_literal_expr(inner),
        _ => false,
    }
}

pub(super) fn is_zero_literal_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(0) | ExprKind::Bool(false) => true,
        ExprKind::Float(f) if *f == 0.0 => true,
        ExprKind::Cast { expr: inner, .. } => is_zero_literal_expr(inner),
        _ => false,
    }
}

pub(super) fn is_gpu_barrier_call(expr: &Expr) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::Ident(s) if s == "gpu_barrier")
    )
}

pub(super) fn zero_init_for_msl_type(cty: &str) -> Option<&'static str> {
    match cty {
        "int" => Some("0"),
        "uint" => Some("0u"),
        "float" => Some("0.0f"),
        "half" => Some("((half)(0.0f))"),
        "bfloat" => Some("((bfloat)(0.0f))"),
        "bool" => Some("false"),
        _ => None,
    }
}

pub(super) fn collect_gpu_struct_field_types(
    program: &Program,
    target: ShaderTarget,
) -> BTreeMap<(String, String), String> {
    let aliases = collect_type_aliases(program);
    let mut fields = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            if taut_syntax::has_gpu_struct(&r.attrs) {
                for f in &r.fields {
                    fields.insert(
                        (r.name.clone(), f.name.clone()),
                        map_type_name_with_aliases(&f.ty, target, &aliases),
                    );
                }
            }
        }
    }
    fields
}


mod backends;
mod emit_ctx;
mod fusion;

#[cfg(test)]
mod tests;

pub use backends::{
    emit_cuda, emit_msl, emit_spirv_glsl, emit_stablehlo, emit_universal_cuda_opt,
    emit_universal_msl_and_plan, emit_universal_stablehlo_opt, emit_webgpu_host_mjs, emit_wgsl,
    inline_embedded_gpu_shaders_with_analysis, validate_graph_export_precision,
};
