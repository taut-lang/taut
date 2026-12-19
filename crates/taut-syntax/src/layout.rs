//! Exact scalar width metadata, SIMD vector descriptors, and C-ABI struct/union/bitfield layout engine.
//!
//! Shared across `taut-verify`, `taut-codegen` (Cranelift JIT & LLVM 22 AOT), and C header generation
//! so `size_of[T]()`, `align_of[T]()`, `offset_of(T, f)`, `@ffi.repr(C)`, `@ffi.packed`, `@ffi.align(N)`, `union`,
//! and `bitfield` agree down to the exact bit and byte.

use crate::ast::*;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ScalarKind {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F16,
    BF16,
    F32,
    F64,
}

impl ScalarKind {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Int8" | "CChar" => Some(Self::I8),
            "Int16" => Some(Self::I16),
            "Int32" | "CInt" => Some(Self::I32),
            "Int" | "Int64" | "ISize" => Some(Self::I64),
            "UInt8" | "Byte" => Some(Self::U8),
            "UInt16" => Some(Self::U16),
            "UInt32" | "CUInt" => Some(Self::U32),
            "UInt64" | "USize" | "CSize" => Some(Self::U64),
            "Float16" => Some(Self::F16),
            "BFloat16" => Some(Self::BF16),
            "Float32" => Some(Self::F32),
            "Float" | "Float64" => Some(Self::F64),
            _ => None,
        }
    }

    /// Target-pointer-width-aware variant of [`Self::from_name`]: maps `ISize` -> `I32` and
    /// `USize`/`CSize` -> `U32` when `ptr_width_bits == 32` (and `I64`/`U64` on 64-bit targets).
    pub fn from_name_for_ptr_width(name: &str, ptr_width_bits: u8) -> Option<Self> {
        if ptr_width_bits == 32 {
            match name {
                "ISize" => return Some(Self::I32),
                "USize" | "CSize" => return Some(Self::U32),
                _ => {}
            }
        }
        Self::from_name(name)
    }

    pub fn is_int(self) -> bool {
        !self.is_float()
    }

    pub fn is_float(self) -> bool {
        matches!(self, Self::F16 | Self::BF16 | Self::F32 | Self::F64)
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
    }

    pub fn is_unsigned(self) -> bool {
        matches!(self, Self::U8 | Self::U16 | Self::U32 | Self::U64)
    }

    pub fn bit_width(self) -> u32 {
        match self {
            Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 | Self::F16 | Self::BF16 => 16,
            Self::I32 | Self::U32 | Self::F32 => 32,
            Self::I64 | Self::U64 | Self::F64 => 64,
        }
    }

    pub fn byte_size(self) -> usize {
        (self.bit_width() / 8) as usize
    }

    pub fn align(self) -> usize {
        self.byte_size()
    }

    pub fn min_i128(self) -> Option<i128> {
        match self {
            Self::I8 => Some(i8::MIN as i128),
            Self::I16 => Some(i16::MIN as i128),
            Self::I32 => Some(i32::MIN as i128),
            Self::I64 => Some(i64::MIN as i128),
            Self::U8 | Self::U16 | Self::U32 | Self::U64 => Some(0),
            Self::F16 | Self::BF16 | Self::F32 | Self::F64 => None,
        }
    }

    pub fn max_i128(self) -> Option<i128> {
        match self {
            Self::I8 => Some(i8::MAX as i128),
            Self::I16 => Some(i16::MAX as i128),
            Self::I32 => Some(i32::MAX as i128),
            Self::I64 => Some(i64::MAX as i128),
            Self::U8 => Some(u8::MAX as i128),
            Self::U16 => Some(u16::MAX as i128),
            Self::U32 => Some(u32::MAX as i128),
            Self::U64 => Some(u64::MAX as i128),
            Self::F16 | Self::BF16 | Self::F32 | Self::F64 => None,
        }
    }

    pub fn mask_u64(self) -> u64 {
        match self {
            Self::I8 | Self::U8 => 0xFF,
            Self::I16 | Self::U16 | Self::F16 | Self::BF16 => 0xFFFF,
            Self::I32 | Self::U32 | Self::F32 => 0xFFFF_FFFF,
            Self::I64 | Self::U64 | Self::F64 => u64::MAX,
        }
    }

    pub fn llvm_ty(self) -> &'static str {
        match self {
            Self::I8 | Self::U8 => "i8",
            Self::I16 | Self::U16 => "i16",
            Self::I32 | Self::U32 => "i32",
            Self::I64 | Self::U64 => "i64",
            Self::F16 => "half",
            Self::BF16 => "bfloat",
            Self::F32 => "float",
            Self::F64 => "double",
        }
    }

    pub fn c_ty(self) -> &'static str {
        match self {
            Self::I8 => "int8_t",
            Self::I16 => "int16_t",
            Self::I32 => "int32_t",
            Self::I64 => "int64_t",
            Self::U8 => "uint8_t",
            Self::U16 | Self::F16 | Self::BF16 => "uint16_t",
            Self::U32 => "uint32_t",
            Self::U64 => "uint64_t",
            Self::F32 => "float",
            Self::F64 => "double",
        }
    }

    pub fn canonical_name(self) -> &'static str {
        match self {
            Self::I8 => "Int8",
            Self::I16 => "Int16",
            Self::I32 => "Int32",
            Self::I64 => "Int",
            Self::U8 => "UInt8",
            Self::U16 => "UInt16",
            Self::U32 => "UInt32",
            Self::U64 => "UInt64",
            Self::F16 => "Float16",
            Self::BF16 => "BFloat16",
            Self::F32 => "Float32",
            Self::F64 => "Float",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SimdKind {
    F16x8,
    F32x4,
    F32x8,
    F64x4,
    I32x4,
    I64x4,
    U8x16,
}

impl SimdKind {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Float16x8" | "F16x8" => Some(Self::F16x8),
            "Float32x4" | "F32x4" => Some(Self::F32x4),
            "Float32x8" | "F32x8" => Some(Self::F32x8),
            "Float64x4" | "F64x4" => Some(Self::F64x4),
            "Int32x4" | "I32x4" => Some(Self::I32x4),
            "Int64x4" | "I64x4" => Some(Self::I64x4),
            "UInt8x16" | "U8x16" => Some(Self::U8x16),
            _ => None,
        }
    }

    pub fn from_type_expr(ty: &TypeExpr) -> Option<Self> {
        if let TypeExpr::Named { name, args, .. } = ty {
            if let Some(k) = Self::from_name(name) {
                return Some(k);
            }
            if (name == "Simd" || name == "SimdVec") && args.len() == 2 {
                let elem = args[0].display_name();
                let lanes = args[1].display_name().parse::<usize>().ok()?;
                return match (ScalarKind::from_name(&elem)?, lanes) {
                    (ScalarKind::F16, 8) => Some(Self::F16x8),
                    (ScalarKind::F32, 4) => Some(Self::F32x4),
                    (ScalarKind::F32, 8) => Some(Self::F32x8),
                    (ScalarKind::F64, 4) => Some(Self::F64x4),
                    (ScalarKind::I32, 4) => Some(Self::I32x4),
                    (ScalarKind::I64, 4) => Some(Self::I64x4),
                    (ScalarKind::U8, 16) => Some(Self::U8x16),
                    _ => None,
                };
            }
        }
        None
    }

    pub fn lane_kind(self) -> ScalarKind {
        match self {
            Self::F16x8 => ScalarKind::F16,
            Self::F32x4 | Self::F32x8 => ScalarKind::F32,
            Self::F64x4 => ScalarKind::F64,
            Self::I32x4 => ScalarKind::I32,
            Self::I64x4 => ScalarKind::I64,
            Self::U8x16 => ScalarKind::U8,
        }
    }

    pub fn lanes(self) -> usize {
        match self {
            Self::F16x8 | Self::F32x8 => 8,
            Self::U8x16 => 16,
            _ => 4,
        }
    }

    pub fn byte_size(self) -> usize {
        self.lanes() * self.lane_kind().byte_size()
    }

    pub fn align(self) -> usize {
        self.byte_size()
    }

    pub fn llvm_vec_ty(self) -> &'static str {
        match self {
            Self::F16x8 => "<8 x half>",
            Self::F32x4 => "<4 x float>",
            Self::F32x8 => "<8 x float>",
            Self::F64x4 => "<4 x double>",
            Self::I32x4 => "<4 x i32>",
            Self::I64x4 => "<4 x i64>",
            Self::U8x16 => "<16 x i8>",
        }
    }

    pub fn canonical_name(self) -> &'static str {
        match self {
            Self::F16x8 => "Float16x8",
            Self::F32x4 => "Float32x4",
            Self::F32x8 => "Float32x8",
            Self::F64x4 => "Float64x4",
            Self::I32x4 => "Int32x4",
            Self::I64x4 => "Int64x4",
            Self::U8x16 => "UInt8x16",
        }
    }

    /// Maps first-class arithmetic/bitwise SIMD operators (`+`, `-`, `*`, `/`, `^`)
    /// to `(builtin_name, op_code)`.
    pub fn binop_builtin(self, op: crate::ast::BinOp) -> Option<(&'static str, i64)> {
        use crate::ast::BinOp;
        match self {
            Self::F32x4 => match op {
                BinOp::Add => Some(("simd_f32x4_binop", 0)),
                BinOp::Sub => Some(("simd_f32x4_binop", 1)),
                BinOp::Mul => Some(("simd_f32x4_binop", 2)),
                BinOp::Div => Some(("simd_f32x4_binop", 3)),
                _ => None,
            },
            Self::F32x8 => match op {
                BinOp::Add => Some(("simd_f32x8_binop", 0)),
                BinOp::Sub => Some(("simd_f32x8_binop", 1)),
                BinOp::Mul => Some(("simd_f32x8_binop", 2)),
                BinOp::Div => Some(("simd_f32x8_binop", 3)),
                _ => None,
            },
            Self::F64x4 => match op {
                BinOp::Add => Some(("simd_f64x4_binop", 0)),
                BinOp::Sub => Some(("simd_f64x4_binop", 1)),
                BinOp::Mul => Some(("simd_f64x4_binop", 2)),
                BinOp::Div => Some(("simd_f64x4_binop", 3)),
                _ => None,
            },
            Self::I32x4 => match op {
                BinOp::Add => Some(("simd_i32x4_binop", 0)),
                BinOp::Sub => Some(("simd_i32x4_binop", 1)),
                BinOp::Mul => Some(("simd_i32x4_binop", 2)),
                _ => None,
            },
            Self::I64x4 => match op {
                BinOp::Add => Some(("simd_i64x4_binop", 0)),
                BinOp::Sub => Some(("simd_i64x4_binop", 1)),
                BinOp::Mul => Some(("simd_i64x4_binop", 2)),
                _ => None,
            },
            Self::U8x16 => match op {
                BinOp::Add => Some(("simd_u8x16_binop", 0)),
                BinOp::Sub => Some(("simd_u8x16_binop", 1)),
                BinOp::BitXor => Some(("simd_u8x16_binop", 2)),
                _ => None,
            },
            Self::F16x8 => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct FieldByteLayout {
    pub name: String,
    pub ty: TypeExpr,
    pub byte_offset: usize,
    pub byte_size: usize,
    pub align: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct StructByteLayout {
    pub name: String,
    pub is_c_repr: bool,
    pub is_packed: bool,
    pub is_union: bool,
    pub size: usize,
    pub align: usize,
    pub fields: Vec<FieldByteLayout>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitfieldFieldLayout {
    pub name: String,
    pub bit_offset: u32,
    pub bit_width: u32,
    pub mask: u64,
    pub is_bool: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PackedBitfieldSlot {
    pub field_name: String,
    pub field_ty: TypeExpr,
    pub storage_field: String,
    pub storage_ty: ScalarKind,
    pub byte_offset: usize,
    pub bit_offset: u32,
    pub bit_width: u32,
    pub mask: u64,
    pub is_bool: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackedStorageWord {
    pub storage_field: String,
    pub storage_ty: ScalarKind,
    pub byte_offset: usize,
    pub used_bits: u32,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MixedBitfieldPlan {
    pub record_name: String,
    pub words: Vec<PackedStorageWord>,
    pub slots: Vec<PackedBitfieldSlot>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitfieldLayout {
    pub name: String,
    pub backing: ScalarKind,
    pub total_bits: u32,
    pub fields: Vec<BitfieldFieldLayout>,
}

pub use crate::layout_niche::{
    NicheSpec, eval_const_niche_int_expr, extract_niche_attr_raw, is_target_dependent_niche_int,
    parse_niche_spec_for_scalar,
};

pub fn has_repr_c(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        if a.name == "ffi.repr" {
            a.args.iter().any(|arg| {
                matches!(&arg.value.kind, ExprKind::Ident(s) | ExprKind::Str(s) if s == "C" || s == "c")
            })
        } else {
            false
        }
    })
}

pub fn explicit_int_repr_attr(attrs: &[Attr]) -> Option<TypeExpr> {
    for a in attrs {
        if a.name == "ffi.repr" {
            for arg in &a.args {
                if let ExprKind::Ident(s) | ExprKind::Str(s) = &arg.value.kind {
                    if ScalarKind::from_name(s).is_some_and(|k| k.is_int()) {
                        return Some(TypeExpr::Named {
                            name: s.clone(),
                            version: None,
                            args: Vec::new(),
                            span: arg.value.span,
                        });
                    }
                }
            }
        }
    }
    None
}

/// Returns the backing integer `ScalarKind` if `e` carries `@ffi.repr(UInt8|...|Int64)`.
pub fn enum_repr_int_scalar(e: &EnumDecl) -> Option<ScalarKind> {
    let TypeExpr::Named { name, .. } = explicit_int_repr_attr(&e.attrs)? else {
        return None;
    };
    ScalarKind::from_name(&name).filter(|k| k.is_int())
}

/// Computes `(variant_name, discriminant)` for a unit-only enum (supporting optional `= N`
/// discriminants and sequential auto-increment), validating unit-only variants, uniqueness,
/// and fit inside the `@ffi.repr(<IntTy>)` range when present.
pub fn enum_variant_discriminants(e: &EnumDecl) -> Result<Vec<(String, i64)>, String> {
    let repr_sk = enum_repr_int_scalar(e);
    let mut out = Vec::with_capacity(e.variants.len());
    let mut seen: std::collections::BTreeSet<i64> = std::collections::BTreeSet::new();
    let mut next_val: i128 = 0;
    for v in &e.variants {
        if !v.fields.is_empty() {
            return Err(format!(
                "enum `{}` with `@ffi.repr(...)` or explicit discriminants must have unit-only variants (variant `{}` has payload fields)",
                e.name, v.name
            ));
        }
        let val_i128 = match v.discriminant {
            Some(d) => i128::from(d),
            None => next_val,
        };
        if let Some(sk) = repr_sk
            && let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128())
            && (val_i128 < lo || val_i128 > hi)
        {
            return Err(format!(
                "variant `{}.{}` discriminant {} does not fit in `@ffi.repr({:?})` range {}..={}",
                e.name, v.name, val_i128, sk, lo, hi
            ));
        }
        let val = i64::try_from(val_i128).map_err(|_| {
            format!(
                "variant `{}.{}` discriminant {} overflows 64-bit integer",
                e.name, v.name, val_i128
            )
        })?;
        if !seen.insert(val) {
            return Err(format!(
                "duplicate discriminant value {} on variant `{}.{}`",
                val, e.name, v.name
            ));
        }
        out.push((v.name.clone(), val));
        next_val = val_i128 + 1;
    }
    Ok(out)
}

/// Shared single-source lowering for verified `@ffi.repr(<IntTy>)` unit enums across
/// `taut-lower` (JIT/LLVM/Wasm) and `taut-mir` (MIR/Kova): rewrites every `Op.Add` / `Add`
/// value expression and `Pattern::Variant` into its exact integer discriminant literal.
pub fn lower_repr_int_enum_items(items: &mut [Item]) {
    let mut variant_map: BTreeMap<String, i64> = BTreeMap::new();
    let mut variant_owner: BTreeMap<String, String> = BTreeMap::new();
    let mut enum_discs: BTreeMap<String, std::collections::BTreeSet<i64>> = BTreeMap::new();
    let mut enum_names: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut unqual_counts: BTreeMap<String, usize> = BTreeMap::new();
    // Prelude Option/Result variants MUST NEVER be hijacked unqualified by a `@ffi.repr(<IntTy>)`
    // enum that happens to declare a variant named `None`, `Some`, `Ok`, or `Err` (e.g.
    // `ShiftKind.None = 0` shadowing `Option.None` across `std.text` and user code!).
    for builtin_v in ["None", "Some", "Ok", "Err"] {
        unqual_counts.insert(builtin_v.to_string(), 1);
    }
    for item in items.iter() {
        match item {
            Item::Enum(e) => {
                if e.type_params.is_empty()
                    && enum_repr_int_scalar(e).is_some()
                    && let Ok(discs) = enum_variant_discriminants(e)
                {
                    enum_names.insert(e.name.clone());
                    for (vname, _) in &discs {
                        *unqual_counts.entry(vname.clone()).or_insert(0) += 1;
                    }
                } else {
                    for v in &e.variants {
                        *unqual_counts.entry(v.name.clone()).or_insert(0) += 1;
                    }
                }
            }
            Item::Fn(f) => {
                *unqual_counts.entry(f.name.clone()).or_insert(0) += 1;
            }
            Item::ExternFn(ef) => {
                *unqual_counts.entry(ef.name.clone()).or_insert(0) += 1;
            }
            Item::Const(c) => {
                *unqual_counts.entry(c.name.clone()).or_insert(0) += 1;
            }
            Item::Record(r) => {
                *unqual_counts.entry(r.name.clone()).or_insert(0) += 1;
            }
            _ => {}
        }
    }
    if enum_names.is_empty() {
        return;
    }
    for item in items.iter() {
        if let Item::Enum(e) = item
            && enum_names.contains(&e.name)
            && let Ok(discs) = enum_variant_discriminants(e)
        {
            let mut set = std::collections::BTreeSet::new();
            for (vname, val) in discs {
                set.insert(val);
                let qual = format!("{}.{}", e.name, vname);
                variant_map.insert(qual.clone(), val);
                variant_owner.insert(qual, e.name.clone());
                if unqual_counts.get(&vname).copied() == Some(1) {
                    variant_map.insert(vname.clone(), val);
                    variant_owner.insert(vname, e.name.clone());
                }
            }
            enum_discs.insert(e.name.clone(), set);
        }
    }
    let mut fn_ret_enums: BTreeMap<String, String> = BTreeMap::new();
    for item in items.iter() {
        match item {
            Item::Fn(f) => {
                if let Some(TypeExpr::Named { name, .. }) = &f.ret_ty
                    && enum_names.contains(name)
                {
                    fn_ret_enums.insert(f.name.clone(), name.clone());
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if let Some(TypeExpr::Named { name, .. }) = &m.ret_ty
                        && enum_names.contains(name)
                    {
                        fn_ret_enums.insert(m.name.clone(), name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    let ctx = ReprEnumLowerCtx {
        vmap: variant_map,
        vowner: variant_owner,
        enum_discs,
        enames: enum_names,
        fn_ret_enums,
    };
    let shadowed = std::collections::BTreeSet::new();
    let empty_var_enums = BTreeMap::new();
    for item in items.iter_mut() {
        match item {
            Item::Fn(f) => rewrite_repr_enum_fn(f, None, &ctx),
            Item::Impl(imp) => {
                let self_en = match &imp.target_ty {
                    TypeExpr::Named { name, .. } if ctx.enames.contains(name) => {
                        Some(name.as_str())
                    }
                    _ => None,
                };
                for m in &mut imp.methods {
                    rewrite_repr_enum_fn(m, self_en, &ctx);
                }
            }
            Item::Const(c) => {
                rewrite_repr_enum_expr(&mut c.value, &ctx, &shadowed, &empty_var_enums)
            }
            _ => {}
        }
    }
}

struct ReprEnumLowerCtx {
    vmap: BTreeMap<String, i64>,
    vowner: BTreeMap<String, String>,
    enum_discs: BTreeMap<String, std::collections::BTreeSet<i64>>,
    enames: std::collections::BTreeSet<String>,
    fn_ret_enums: BTreeMap<String, String>,
}

fn type_expr_repr_enum<'a>(ty: &TypeExpr, ctx: &'a ReprEnumLowerCtx) -> Option<&'a str> {
    if let TypeExpr::Named { name, .. } = ty {
        if let Some(en) = ctx.enames.get(name.as_str()) {
            return Some(en.as_str());
        }
        if let Some(leaf) = name.rsplit('.').next()
            && let Some(en) = ctx.enames.get(leaf)
        {
            return Some(en.as_str());
        }
    }
    None
}

fn infer_repr_enum_expr(
    expr: &Expr,
    ctx: &ReprEnumLowerCtx,
    var_enums: &BTreeMap<String, String>,
) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(en) = var_enums.get(s) {
                return Some(en.clone());
            }
            ctx.vowner.get(s.as_str()).cloned()
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(en) = &target.kind
                && ctx.enames.contains(en)
                && ctx.vmap.contains_key(&format!("{}.{}", en, field))
            {
                return Some(en.clone());
            }
            None
        }
        ExprKind::Call { callee, .. } => {
            if let ExprKind::Ident(fn_name) = &callee.kind {
                return ctx.fn_ret_enums.get(fn_name).cloned();
            }
            None
        }
        _ => None,
    }
}

fn arms_known_repr_enum(arms: &[MatchArm], ctx: &ReprEnumLowerCtx) -> Option<String> {
    for arm in arms {
        for p in &arm.patterns {
            if let Pattern::Variant {
                name,
                binding: None,
                ..
            } = p
                && let Some((_, owner)) = lookup_repr_variant(name, ctx)
            {
                return Some(owner.to_string());
            }
        }
    }
    None
}

fn rewrite_repr_enum_fn(f: &mut FnDecl, self_enum: Option<&str>, ctx: &ReprEnumLowerCtx) {
    let mut shadowed: std::collections::BTreeSet<String> =
        f.params.iter().map(|p| p.name.clone()).collect();
    let mut var_enums: BTreeMap<String, String> = BTreeMap::new();
    for p in &f.params {
        if let Some(en) = type_expr_repr_enum(&p.ty, ctx) {
            var_enums.insert(p.name.clone(), en.to_string());
        } else if p.name == "self"
            && let Some(se) = self_enum
        {
            var_enums.insert(p.name.clone(), se.to_string());
        }
    }
    for r in &mut f.requires {
        rewrite_repr_enum_expr(r, ctx, &shadowed, &var_enums);
    }
    for e in &mut f.ensures {
        rewrite_repr_enum_expr(e, ctx, &shadowed, &var_enums);
    }
    rewrite_repr_enum_block(&mut f.body, ctx, &mut shadowed, &mut var_enums);
}

fn lookup_repr_variant<'a>(
    name: &str,
    ctx: &'a ReprEnumLowerCtx,
) -> Option<(i64, &'a str)> {
    if let Some(&val) = ctx.vmap.get(name)
        && let Some(owner) = ctx.vowner.get(name)
    {
        return Some((val, owner.as_str()));
    }
    // For module-qualified names like `pkg.ShiftKind.None`, ONLY match when the enclosing enum
    // segment (`ShiftKind`) is a known `@ffi.repr(<IntTy>)` enum — NEVER strip `Option.None` or
    // `OtherEnum.None` down to a bare leaf variant!
    let (prefix, leaf) = name.rsplit_once('.')?;
    let en = prefix.rsplit('.').next()?;
    if !ctx.enames.contains(en) {
        return None;
    }
    let qual = format!("{}.{}", en, leaf);
    let &val = ctx.vmap.get(&qual)?;
    let owner = ctx.vowner.get(&qual)?;
    Some((val, owner.as_str()))
}

fn collect_repr_pat_bindings(pat: &Pattern, out: &mut std::collections::BTreeSet<String>) {
    match pat {
        Pattern::Ident(n, _) => {
            out.insert(n.clone());
        }
        Pattern::Variant {
            binding: Some(b), ..
        } => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_repr_pat_bindings(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_repr_pat_bindings(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            out.insert(name.clone());
            collect_repr_pat_bindings(pat, out);
        }
        _ => {}
    }
}

fn match_has_payload_variant_arm(arms: &[MatchArm]) -> bool {
    arms.iter().any(|arm| {
        arm.patterns.iter().any(|p| {
            matches!(
                p,
                Pattern::Variant {
                    binding: Some(_),
                    ..
                } | Pattern::VariantMulti { .. }
            )
        })
    })
}

fn lookup_repr_variant_with_hint<'a>(
    name: &str,
    ctx: &'a ReprEnumLowerCtx,
    expected_enum: Option<&'a str>,
) -> Option<(i64, &'a str)> {
    if let Some(hit) = lookup_repr_variant(name, ctx) {
        return Some(hit);
    }
    // DEF-112: When matching on a scrutinee known to have `@ffi.repr(<IntTy>)` enum type `en`,
    // resolve bare variant patterns (e.g. `NotFound`, `Ok`, `Err`) against `en.<name>` even if
    // another enum in the program shares that variant name.
    if !name.contains('.')
        && let Some(en) = expected_enum
    {
        let qual = format!("{}.{}", en, name);
        if let Some(&val) = ctx.vmap.get(&qual)
            && let Some(owner) = ctx.vowner.get(&qual)
        {
            return Some((val, owner.as_str()));
        }
    }
    None
}

fn eval_repr_const_int(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(v) => Some(*v),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => eval_repr_const_int(expr).and_then(|v| v.checked_neg()),
        ExprKind::Binary {
            op: BinOp::Sub,
            left,
            right,
        } => {
            let l = eval_repr_const_int(left)?;
            let r = eval_repr_const_int(right)?;
            l.checked_sub(r)
        }
        ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } => {
            let l = eval_repr_const_int(left)?;
            let r = eval_repr_const_int(right)?;
            l.checked_add(r)
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            b.tail.as_deref().and_then(eval_repr_const_int)
        }
        _ => None,
    }
}

fn match_arms_cover_repr_enum(
    arms: &[MatchArm],
    ctx: &ReprEnumLowerCtx,
    expected_enum: Option<&str>,
) -> bool {
    let Some(last) = arms.last() else {
        return false;
    };
    if last.guard.is_some() {
        return false;
    }
    let mut enum_owner: Option<&str> = None;
    let mut covered: std::collections::BTreeSet<i64> = std::collections::BTreeSet::new();
    for arm in arms {
        if arm.guard.is_some() {
            continue;
        }
        for p in &arm.patterns {
            match p {
                Pattern::Wildcard(_) | Pattern::Ident(_, _) => return false,
                Pattern::Variant {
                    name,
                    binding: None,
                    ..
                } => {
                    let Some((val, owner)) =
                        lookup_repr_variant_with_hint(name, ctx, expected_enum)
                    else {
                        return false;
                    };
                    if let Some(prev) = enum_owner {
                        if prev != owner {
                            return false;
                        }
                    } else {
                        enum_owner = Some(owner);
                    }
                    covered.insert(val);
                }
                _ => return false,
            }
        }
    }
    enum_owner
        .and_then(|o| ctx.enum_discs.get(o))
        .is_some_and(|all| !all.is_empty() && covered == *all)
}

fn rewrite_repr_enum_pat(
    pat: &mut Pattern,
    ctx: &ReprEnumLowerCtx,
    expected_enum: Option<&str>,
) {
    match pat {
        Pattern::Variant {
            name,
            binding: None,
            span,
        } => {
            if let Some((val, _)) = lookup_repr_variant_with_hint(name, ctx, expected_enum) {
                *pat = Pattern::Int(val, *span);
            }
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                rewrite_repr_enum_pat(p, ctx, None);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                rewrite_repr_enum_pat(p, ctx, None);
            }
        }
        Pattern::Bind { pat: inner, .. } => rewrite_repr_enum_pat(inner, ctx, expected_enum),
        _ => {}
    }
}

fn rewrite_repr_enum_block(
    blk: &mut Block,
    ctx: &ReprEnumLowerCtx,
    shadowed: &mut std::collections::BTreeSet<String>,
    var_enums: &mut BTreeMap<String, String>,
) {
    let mut added = Vec::new();
    let mut saved_var_enums: Vec<(String, Option<String>)> = Vec::new();
    for stmt in &mut blk.stmts {
        match stmt {
            Stmt::Let {
                name, ty, value, ..
            } => {
                let inferred = ty
                    .as_ref()
                    .and_then(|t| type_expr_repr_enum(t, ctx).map(str::to_string))
                    .or_else(|| infer_repr_enum_expr(value, ctx, var_enums));
                rewrite_repr_enum_expr(value, ctx, shadowed, var_enums);
                if shadowed.insert(name.clone()) {
                    added.push(name.clone());
                }
                let prev = match inferred {
                    Some(en) => var_enums.insert(name.clone(), en),
                    None => var_enums.remove(name.as_str()),
                };
                saved_var_enums.push((name.clone(), prev));
            }
            Stmt::LetTuple { names, value, .. } => {
                rewrite_repr_enum_expr(value, ctx, shadowed, var_enums);
                for n in names {
                    if shadowed.insert(n.clone()) {
                        added.push(n.clone());
                    }
                    let prev = var_enums.remove(n.as_str());
                    saved_var_enums.push((n.clone(), prev));
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                rewrite_repr_enum_expr(value, ctx, shadowed, var_enums);
                for (_, bname, _) in fields {
                    if bname == "_" {
                        continue;
                    }
                    if shadowed.insert(bname.clone()) {
                        added.push(bname.clone());
                    }
                    let prev = var_enums.remove(bname.as_str());
                    saved_var_enums.push((bname.clone(), prev));
                }
            }
            Stmt::Assign { target, value, .. } => {
                rewrite_repr_enum_expr(target, ctx, shadowed, var_enums);
                rewrite_repr_enum_expr(value, ctx, shadowed, var_enums);
            }
            Stmt::Expr { expr, .. } => rewrite_repr_enum_expr(expr, ctx, shadowed, var_enums),
            Stmt::Return { value: Some(v), .. } => {
                rewrite_repr_enum_expr(v, ctx, shadowed, var_enums);
            }
            Stmt::Break { value: Some(v), .. } => {
                rewrite_repr_enum_expr(v, ctx, shadowed, var_enums);
            }
            Stmt::Assert { cond, proof, .. } => {
                rewrite_repr_enum_expr(cond, ctx, shadowed, var_enums);
                if let Some(pb) = proof {
                    rewrite_repr_enum_block(pb, ctx, shadowed, var_enums);
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                rewrite_repr_enum_expr(cond, ctx, shadowed, var_enums);
                for inv in invariants {
                    rewrite_repr_enum_expr(inv, ctx, shadowed, var_enums);
                }
                if let Some(d) = decreases {
                    rewrite_repr_enum_expr(d, ctx, shadowed, var_enums);
                }
                rewrite_repr_enum_block(body, ctx, shadowed, var_enums);
            }
            Stmt::For {
                binding,
                iter,
                step,
                invariants,
                body,
                ..
            } => {
                rewrite_repr_enum_expr(iter, ctx, shadowed, var_enums);
                if let Some(st) = step {
                    rewrite_repr_enum_expr(st, ctx, shadowed, var_enums);
                }
                let mut loop_added = Vec::new();
                let mut loop_saved_ve: Vec<(String, Option<String>)> = Vec::new();
                match binding {
                    ForBinding::Ident(n) => {
                        if shadowed.insert(n.clone()) {
                            loop_added.push(n.clone());
                        }
                        loop_saved_ve.push((n.clone(), var_enums.remove(n.as_str())));
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if shadowed.insert(n.clone()) {
                                loop_added.push(n.clone());
                            }
                            loop_saved_ve.push((n.clone(), var_enums.remove(n.as_str())));
                        }
                    }
                }
                for inv in invariants {
                    rewrite_repr_enum_expr(inv, ctx, shadowed, var_enums);
                }
                rewrite_repr_enum_block(body, ctx, shadowed, var_enums);
                for n in loop_added {
                    shadowed.remove(&n);
                }
                for (n, prev) in loop_saved_ve.into_iter().rev() {
                    match prev {
                        Some(en) => {
                            var_enums.insert(n, en);
                        }
                        None => {
                            var_enums.remove(&n);
                        }
                    }
                }
            }
            Stmt::Defer { body, .. } => rewrite_repr_enum_block(body, ctx, shadowed, var_enums),
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        rewrite_repr_enum_expr(t, ctx, shadowed, var_enums);
    }
    for n in added {
        shadowed.remove(&n);
    }
    for (n, prev) in saved_var_enums.into_iter().rev() {
        match prev {
            Some(en) => {
                var_enums.insert(n, en);
            }
            None => {
                var_enums.remove(&n);
            }
        }
    }
}

fn rewrite_repr_enum_expr(
    expr: &mut Expr,
    ctx: &ReprEnumLowerCtx,
    shadowed: &std::collections::BTreeSet<String>,
    var_enums: &BTreeMap<String, String>,
) {
    match &mut expr.kind {
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(en) = &target.kind
                && ctx.enames.contains(en)
                && !shadowed.contains(en)
                && let Some(&val) = ctx.vmap.get(&format!("{}.{}", en, field))
            {
                expr.kind = ExprKind::Int(val);
                return;
            }
            rewrite_repr_enum_expr(target, ctx, shadowed, var_enums);
        }
        ExprKind::Ident(s) => {
            if !shadowed.contains(s)
                && let Some(&val) = ctx.vmap.get(s.as_str())
            {
                expr.kind = ExprKind::Int(val);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            let has_payload_arm = match_has_payload_variant_arm(arms);
            let scrutinee_enum = if has_payload_arm {
                None
            } else {
                infer_repr_enum_expr(scrutinee, ctx, var_enums)
                    .or_else(|| arms_known_repr_enum(arms, ctx))
            };
            let exhaustive_enum = !has_payload_arm
                && match_arms_cover_repr_enum(arms, ctx, scrutinee_enum.as_deref());
            rewrite_repr_enum_expr(scrutinee, ctx, shadowed, var_enums);
            for arm in arms.iter_mut() {
                let mut arm_shadowed = shadowed.clone();
                let mut arm_var_enums = var_enums.clone();
                for p in &mut arm.patterns {
                    if !has_payload_arm {
                        rewrite_repr_enum_pat(p, ctx, scrutinee_enum.as_deref());
                    } else {
                        // Top-level match is on a payload-bearing enum (e.g. Option/Result);
                        // only rewrite nested patterns inside payload bindings if qualified.
                        match p {
                            Pattern::VariantMulti { patterns, .. } => {
                                for sp in patterns {
                                    rewrite_repr_enum_pat(sp, ctx, None);
                                }
                            }
                            Pattern::Bind { pat: inner, .. } => {
                                rewrite_repr_enum_pat(inner, ctx, None)
                            }
                            _ => {}
                        }
                    }
                    let mut pat_bindings = std::collections::BTreeSet::new();
                    collect_repr_pat_bindings(p, &mut pat_bindings);
                    for bn in pat_bindings {
                        arm_var_enums.remove(&bn);
                        arm_shadowed.insert(bn);
                    }
                }
                if let Some(g) = &mut arm.guard {
                    rewrite_repr_enum_expr(g, ctx, &arm_shadowed, &arm_var_enums);
                }
                rewrite_repr_enum_expr(&mut arm.body, ctx, &arm_shadowed, &arm_var_enums);
            }
            if exhaustive_enum {
                // If every arm of an exhaustive `@ffi.repr(<IntTy>)` match is the identity
                // discriminant map (`d => d` or `d => d.as(<IntTy>)`, as in synthesized `.tag()`),
                // collapse the entire switch directly to `scrutinee` (or `scrutinee.wrapping_as(T)`).
                let mut identity_cast_ty: Option<Option<TypeExpr>> = Some(None);
                let mut all_identity = !arms.is_empty();
                for arm in arms.iter() {
                    if arm.guard.is_some() || arm.patterns.len() != 1 {
                        all_identity = false;
                        break;
                    }
                    let Pattern::Int(pat_v, _) = &arm.patterns[0] else {
                        all_identity = false;
                        break;
                    };
                    let (body_inner, arm_cast_ty) = match &arm.body.kind {
                        ExprKind::Cast { expr: inner, ty, .. } => (inner.as_ref(), Some(ty.clone())),
                        _ => (&arm.body, None),
                    };
                    let body_val = eval_repr_const_int(body_inner);
                    if body_val != Some(*pat_v) {
                        all_identity = false;
                        break;
                    }
                    match (&identity_cast_ty, &arm_cast_ty) {
                        (Some(None), Some(t)) => {
                            if arm.span == arms[0].span {
                                identity_cast_ty = Some(Some(t.clone()));
                            } else {
                                all_identity = false;
                                break;
                            }
                        }
                        (Some(Some(prev)), Some(cur)) if prev.display_name() == cur.display_name() => {}
                        (Some(None), None) => {}
                        _ => {
                            all_identity = false;
                            break;
                        }
                    }
                }
                if all_identity {
                    let sp = expr.span;
                    let scrut = scrutinee.as_ref().clone();
                    expr.kind = match identity_cast_ty.flatten() {
                        Some(cast_ty) => ExprKind::Cast {
                            expr: Box::new(scrut),
                            ty: cast_ty,
                            mode: CastMode::Wrapping,
                        },
                        None => scrut.kind,
                    };
                    expr.span = sp;
                    return;
                }
                if let Some(last) = arms.last_mut() {
                    last.patterns = vec![Pattern::Wildcard(last.span)];
                }
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            rewrite_repr_enum_expr(cond, ctx, shadowed, var_enums);
            let mut sh = shadowed.clone();
            let mut ve = var_enums.clone();
            rewrite_repr_enum_block(then_block, ctx, &mut sh, &mut ve);
            if let Some(eb) = else_branch {
                rewrite_repr_enum_expr(eb, ctx, shadowed, var_enums);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b) => {
            let mut sh = shadowed.clone();
            let mut ve = var_enums.clone();
            rewrite_repr_enum_block(b, ctx, &mut sh, &mut ve);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => {
            rewrite_repr_enum_expr(e, ctx, shadowed, var_enums);
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            rewrite_repr_enum_expr(left, ctx, shadowed, var_enums);
            rewrite_repr_enum_expr(right, ctx, shadowed, var_enums);
        }
        ExprKind::Call { callee, args } => {
            rewrite_repr_enum_expr(callee, ctx, shadowed, var_enums);
            for a in args {
                rewrite_repr_enum_expr(&mut a.value, ctx, shadowed, var_enums);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                rewrite_repr_enum_expr(e, ctx, shadowed, var_enums);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                rewrite_repr_enum_expr(v, ctx, shadowed, var_enums);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            rewrite_repr_enum_expr(base, ctx, shadowed, var_enums);
            for (_, v) in fields {
                rewrite_repr_enum_expr(v, ctx, shadowed, var_enums);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut sh = shadowed.clone();
            let mut ve = var_enums.clone();
            for p in params {
                sh.insert(p.name.clone());
                if let Some(en) = p.ty.as_ref().and_then(|t| type_expr_repr_enum(t, ctx)) {
                    ve.insert(p.name.clone(), en.to_string());
                } else {
                    ve.remove(&p.name);
                }
            }
            rewrite_repr_enum_expr(body, ctx, &sh, &ve);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            rewrite_repr_enum_expr(lo, ctx, shadowed, var_enums);
            rewrite_repr_enum_expr(hi, ctx, shadowed, var_enums);
            rewrite_repr_enum_expr(body, ctx, shadowed, var_enums);
        }
        _ => {}
    }
}

pub fn has_packed_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "ffi.packed"
            || a.name == "mem.packed"
            || (a.name == "ffi.repr"
                && a.args.iter().any(|arg| {
                    matches!(&arg.value.kind, ExprKind::Ident(s) | ExprKind::Str(s) if s == "packed")
                }))
    })
}

pub fn explicit_align_attr(attrs: &[Attr]) -> Option<usize> {
    for a in attrs {
        if a.name == "ffi.align" || a.name == "mem.align" {
            if let Some(arg) = a.args.first() {
                if let ExprKind::Int(n) = arg.value.kind {
                    if n > 0 && (n as usize).is_power_of_two() {
                        return Some(n as usize);
                    }
                }
            }
        }
    }
    None
}

pub fn has_gpu_struct(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "gpu.struct")
}

pub fn gpu_struct_mode(attrs: &[Attr]) -> Option<String> {
    for a in attrs {
        if a.name == "gpu.struct" {
            if let Some(arg) = a.args.first() {
                if let ExprKind::Str(s) | ExprKind::Ident(s) = &arg.value.kind {
                    return Some(s.clone());
                }
            }
            return Some("std430".to_string());
        }
    }
    None
}

pub fn is_c_layout_attrs(attrs: &[Attr]) -> bool {
    has_repr_c(attrs)
        || has_packed_attr(attrs)
        || explicit_align_attr(attrs).is_some()
        || has_gpu_struct(attrs)
}

pub fn has_thread_local_type_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "mem.thread_local")
}

pub fn is_valid_link_section_name(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_graphic() && b != b'"' && b != b'\\')
}

pub fn codegen_link_section_attr(attrs: &[Attr]) -> Option<&str> {
    for a in attrs {
        if a.name == "codegen.link_section" {
            if let Some(arg) = a.args.first() {
                if let ExprKind::Str(s) = &arg.value.kind {
                    if is_valid_link_section_name(s) {
                        return Some(s.as_str());
                    }
                }
            }
        }
    }
    None
}

pub fn has_codegen_naked_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "codegen.naked")
}

pub fn has_codegen_used_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "codegen.used")
}

pub fn extract_export_name(attrs: &[Attr], default_name: &str) -> Option<String> {
    for a in attrs {
        if a.name == "ffi.export" {
            if let Some(arg) = a.args.first() {
                if let ExprKind::Str(s) = &arg.value.kind {
                    return Some(s.clone());
                }
            }
            return Some(default_name.to_string());
        }
    }
    None
}

fn host_target_os() -> &'static str {
    if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    }
}

fn attr_matches_target_os(attr: &Attr, target_os: &str) -> bool {
    for arg in &attr.args {
        if arg.key.as_deref() == Some("os") {
            if let ExprKind::Str(want) = &arg.value.kind {
                return match want.as_str() {
                    "macos" | "darwin" | "apple" => target_os == "macos",
                    "linux" => target_os == "linux",
                    "windows" | "win32" => target_os == "windows",
                    "unix" => target_os == "macos" || target_os == "linux",
                    "non_macos" | "non_apple" => target_os != "macos",
                    other => other == target_os,
                };
            }
        }
    }
    true
}

pub fn extract_link_libs(attrs: &[Attr]) -> Vec<String> {
    extract_link_libs_for_os(attrs, host_target_os())
}

pub fn extract_link_libs_for_os(attrs: &[Attr], target_os: &str) -> Vec<String> {
    let mut libs = Vec::new();
    for a in attrs {
        if a.name == "ffi.link" && attr_matches_target_os(a, target_os) {
            for arg in &a.args {
                if matches!(arg.key.as_deref(), Some("framework") | Some("os")) {
                    continue;
                }
                if let ExprKind::Str(s) = &arg.value.kind {
                    libs.push(s.clone());
                }
            }
        }
    }
    libs
}

pub fn extract_link_frameworks(attrs: &[Attr]) -> Vec<String> {
    extract_link_frameworks_for_os(attrs, host_target_os())
}

pub fn extract_link_frameworks_for_os(attrs: &[Attr], target_os: &str) -> Vec<String> {
    let mut fws = Vec::new();
    for a in attrs {
        if a.name == "ffi.link" && attr_matches_target_os(a, target_os) {
            for arg in &a.args {
                if arg.key.as_deref() == Some("framework") {
                    if let ExprKind::Str(s) = &arg.value.kind {
                        fws.push(s.clone());
                    }
                }
            }
        }
    }
    fws
}

/// Extracts `@ffi.c_src("relative/or/repo/path.c|.m")` companion native sources attached to extern/fn items.
/// Supports optional OS scoping: `@ffi.c_src(os = "macos", path = "metal_hal.m")`.
pub fn extract_c_sources(attrs: &[Attr]) -> Vec<String> {
    extract_c_sources_for_os(attrs, host_target_os())
}

pub fn extract_c_sources_for_os(attrs: &[Attr], target_os: &str) -> Vec<String> {
    let mut srcs = Vec::new();
    for a in attrs {
        if a.name == "ffi.c_src" && attr_matches_target_os(a, target_os) {
            for arg in &a.args {
                if arg.key.as_deref() == Some("os") {
                    continue;
                }
                if let ExprKind::Str(s) = &arg.value.kind {
                    if !srcs.contains(s) {
                        srcs.push(s.clone());
                    }
                }
            }
        }
    }
    srcs
}

pub fn align_up(offset: usize, align: usize) -> usize {
    if align <= 1 {
        return offset;
    }
    (offset + align - 1) & !(align - 1)
}

#[derive(Debug, Clone)]
pub struct LayoutEngine {
    pub aliases: BTreeMap<String, TypeExpr>,
    pub distinct_aliases: std::collections::BTreeSet<String>,
    pub generic_aliases: BTreeMap<String, (Vec<String>, TypeExpr)>,
    pub niches: BTreeMap<String, NicheSpec>,
    pub records: BTreeMap<String, RecordDecl>,
    pub unions: BTreeMap<String, UnionDecl>,
    pub bitfields: BTreeMap<String, BitfieldDecl>,
    pub target_os: String,
    pub pointer_width: usize,
}

impl Default for LayoutEngine {
    fn default() -> Self {
        let cfg = crate::active_target_cfg();
        Self {
            aliases: BTreeMap::new(),
            distinct_aliases: std::collections::BTreeSet::new(),
            generic_aliases: BTreeMap::new(),
            niches: BTreeMap::new(),
            records: BTreeMap::new(),
            unions: BTreeMap::new(),
            bitfields: BTreeMap::new(),
            target_os: cfg.os,
            pointer_width: cfg.pointer_width,
        }
    }
}

impl LayoutEngine {
    pub fn from_program(program: &Program) -> Self {
        if program.target_cfg.pointer_width != 0 {
            Self::from_program_for_target(program, &program.target_cfg)
        } else {
            let cfg = crate::active_target_cfg();
            Self::from_program_for_target(program, &cfg)
        }
    }

    pub fn from_program_for_target(program: &Program, cfg: &crate::TargetCfg) -> Self {
        let mut eng = Self {
            target_os: cfg.os.clone(),
            pointer_width: cfg.pointer_width,
            ..Self::default()
        };
        let mut refined_alias_names: std::collections::BTreeSet<String> =
            std::collections::BTreeSet::new();
        for item in &program.items {
            match item {
                Item::TypeAlias(ta) => {
                    if ta.is_distinct {
                        eng.distinct_aliases.insert(ta.name.clone());
                    }
                    if ta.predicate.is_some() {
                        refined_alias_names.insert(ta.name.clone());
                    }
                    if ta.type_params.is_empty() {
                        eng.aliases.insert(ta.name.clone(), ta.base.clone());
                    } else {
                        eng.generic_aliases
                            .insert(ta.name.clone(), (ta.type_params.clone(), ta.base.clone()));
                    }
                }
                Item::Enum(e) if e.type_params.is_empty() => {
                    if let Some(repr_ty) = explicit_int_repr_attr(&e.attrs) {
                        eng.aliases.insert(e.name.clone(), repr_ty);
                    }
                }
                Item::Record(r) if r.type_params.is_empty() => {
                    eng.records.insert(r.name.clone(), r.clone());
                }
                Item::Union(u) => {
                    eng.unions.insert(u.name.clone(), u.clone());
                }
                Item::Bitfield(b) => {
                    eng.bitfields.insert(b.name.clone(), b.clone());
                }
                _ => {}
            }
        }
        // Second pass: collect valid `@layout.niche(val)` specifications after all aliases are registered.
        for item in &program.items {
            match item {
                Item::TypeAlias(ta) if ta.is_distinct => {
                    let has_pred_in_chain = ta.predicate.is_some()
                        || eng.alias_chain_matches(&ta.base, |n| refined_alias_names.contains(n));
                    if !has_pred_in_chain || eng.has_target_dependent_niche_int(&ta.base) {
                        continue;
                    }
                    let base_resolved = eng.resolve_alias(&ta.base);
                    if let TypeExpr::Named { name, args, .. } = &base_resolved
                        && args.is_empty()
                        && !is_target_dependent_niche_int(name)
                        && let Some(sk) = ScalarKind::from_name(name).filter(|k| k.is_int())
                        && let Some(Ok((spec, _))) = parse_niche_spec_for_scalar(&ta.attrs, sk)
                    {
                        eng.niches.insert(ta.name.clone(), spec);
                    }
                }
                Item::Enum(e) if e.type_params.is_empty() => {
                    let repr_target_dep = explicit_int_repr_attr(&e.attrs)
                        .is_some_and(|rt| eng.has_target_dependent_niche_int(&rt));
                    if !repr_target_dep
                        && let Some(sk) = enum_repr_int_scalar(e)
                        && let Some(Ok((spec, _))) = parse_niche_spec_for_scalar(&e.attrs, sk)
                        && let Ok(discs) = enum_variant_discriminants(e)
                    {
                        let collides = discs.iter().any(|(_, d)| {
                            let dv = if sk == ScalarKind::U64 {
                                i128::from(*d as u64)
                            } else {
                                i128::from(*d)
                            };
                            dv == spec.value_i128
                        });
                        if !collides {
                            eng.niches.insert(e.name.clone(), spec);
                        }
                    }
                }
                _ => {}
            }
        }
        eng
    }

    pub(crate) fn alias_chain_matches<F: Fn(&str) -> bool>(&self, ty: &TypeExpr, pred: F) -> bool {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur {
                if pred(name) {
                    return true;
                }
                if args.is_empty()
                    && let Some(base) = self.aliases.get(name)
                {
                    cur = base.clone();
                    continue;
                }
            }
            break;
        }
        false
    }

    pub fn pointer_bytes(&self) -> usize {
        if self.pointer_width == 0 {
            8
        } else {
            (self.pointer_width / 8).max(1)
        }
    }

    pub fn resolve_alias(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur {
                if args.is_empty() {
                    if let Some(base) = self.aliases.get(name) {
                        cur = base.clone();
                        continue;
                    }
                } else if let Some((tps, base)) = self.generic_aliases.get(name) {
                    if tps.len() == args.len() {
                        let mut subst = BTreeMap::new();
                        for (tp, arg) in tps.iter().zip(args.iter()) {
                            subst.insert(tp.clone(), arg.clone());
                        }
                        cur = crate::ast_visit::subst_type_expr(base, &subst);
                        continue;
                    }
                }
            }
            break;
        }
        cur
    }

    pub fn resolve_alias_name(&self, type_name: &str) -> String {
        let mut cur = type_name.to_string();
        for _ in 0..8 {
            if let Some(TypeExpr::Named { name, args, .. }) = self.aliases.get(&cur)
                && args.is_empty()
            {
                cur = name.clone();
                continue;
            }
            break;
        }
        cur
    }

    pub fn is_c_layout_record(&self, name: &str) -> bool {
        self.records
            .get(name)
            .is_some_and(|r| is_c_layout_attrs(&r.attrs))
    }

    pub fn bitfield_layout(&self, name: &str) -> Option<BitfieldLayout> {
        let bf = self.bitfields.get(name)?;
        let resolved = self.resolve_alias(&bf.backing_ty);
        let backing = match &resolved {
            TypeExpr::Named { name: bn, .. } => ScalarKind::from_name(bn)?,
            _ => return None,
        };
        let mut offset = 0u32;
        let mut fields = Vec::with_capacity(bf.fields.len());
        for f in &bf.fields {
            let mask = if f.bits >= 64 {
                u64::MAX
            } else {
                (1u64 << f.bits) - 1
            };
            let is_bool = f
                .ty
                .as_ref()
                .map(|t| self.resolve_alias(t))
                .is_some_and(|t| matches!(t, TypeExpr::Named { name, .. } if name == "Bool"));
            fields.push(BitfieldFieldLayout {
                name: f.name.clone(),
                bit_offset: offset,
                bit_width: f.bits,
                mask,
                is_bool,
            });
            offset += f.bits;
        }
        Some(BitfieldLayout {
            name: bf.name.clone(),
            backing,
            total_bits: offset,
            fields,
        })
    }

    pub fn size_and_align(&self, ty: &TypeExpr) -> (usize, usize) {
        self.size_and_align_depth(ty, 0)
    }

    fn size_and_align_depth(&self, ty: &TypeExpr, depth: usize) -> (usize, usize) {
        if depth > 16 {
            return (8, 8);
        }
        if let Some(niche) = self.niche_option_spec(ty) {
            return (niche.scalar.byte_size(), niche.scalar.align());
        }
        let resolved = self.resolve_alias(ty);
        match &resolved {
            TypeExpr::Array { elem, len, .. } => {
                let (es, ea) = self.size_and_align_depth(elem, depth + 1);
                let stride = align_up(es, ea);
                (stride * (*len), ea.max(1))
            }
            TypeExpr::Named { name, args, .. } => {
                let ptr_b = self.pointer_bytes();
                if matches!(
                    name.as_str(),
                    "Ptr" | "MutPtr" | "CStr" | "ISize" | "USize" | "CSize"
                ) {
                    return (ptr_b, ptr_b);
                }
                if matches!(name.as_str(), "CShort" | "CUShort") {
                    return (2, 2);
                }
                if matches!(name.as_str(), "CLong" | "CULong") {
                    // LP64 (Linux/macOS 64-bit) = 8B; Win64 LLP64 & 32-bit = 4B (D-56).
                    let sz = if self.target_os == "windows" || ptr_b <= 4 {
                        4
                    } else {
                        8
                    };
                    return (sz, sz);
                }
                if matches!(name.as_str(), "CLongLong" | "CULongLong") {
                    return (8, 8);
                }
                if let Some(sk) = ScalarKind::from_name(name) {
                    return (sk.byte_size(), sk.align());
                }
                if let Some(simd) = SimdKind::from_type_expr(&resolved) {
                    return (simd.byte_size(), simd.align());
                }
                if name == "Bool" {
                    return (1, 1);
                }
                if matches!(name.as_str(), "CVoid" | "Unit") {
                    return (0, 1);
                }
                if name == "Array" && args.len() == 2 {
                    if let Ok(n) = args[1].display_name().parse::<usize>() {
                        let (es, ea) = self.size_and_align_depth(&args[0], depth + 1);
                        let stride = align_up(es, ea);
                        return (stride * n, ea.max(1));
                    }
                }
                if let Some(bl) = self.bitfield_layout(name) {
                    return (bl.backing.byte_size(), bl.backing.align());
                }
                if let Some(ul) = self.union_layout_depth(name, depth + 1) {
                    return (ul.size, ul.align);
                }
                if let Some(sl) = self.struct_layout_depth(name, depth + 1) {
                    return (sl.size, sl.align);
                }
                (ptr_b, ptr_b)
            }
            TypeExpr::Tuple(_, _) | TypeExpr::Dyn { .. } | TypeExpr::Fn { .. } => {
                let ptr_b = self.pointer_bytes();
                (ptr_b, ptr_b)
            }
        }
    }

    pub fn mixed_bitfield_plan(&self, name: &str) -> Option<MixedBitfieldPlan> {
        let rec = self.records.get(name)?;
        if !rec.fields.iter().any(|f| !f.is_ghost && f.bit_width.is_some()) {
            return None;
        }
        let is_packed = has_packed_attr(&rec.attrs);
        let gpu_mode = gpu_struct_mode(&rec.attrs);
        let is_c_repr = has_repr_c(&rec.attrs)
            || is_packed
            || explicit_align_attr(&rec.attrs).is_some()
            || gpu_mode.is_some();

        let mut offset = 0usize;
        let mut words: Vec<PackedStorageWord> = Vec::new();
        let mut slots: Vec<PackedBitfieldSlot> = Vec::new();
        // Active open bitfield storage unit: (word_idx, unit_kind, bit_cursor)
        let mut open_unit: Option<(usize, ScalarKind, u32)> = None;

        for f in &rec.fields {
            if f.is_ghost {
                continue;
            }
            if let Some(bw) = f.bit_width {
                let rty = self.resolve_alias(&f.ty);
                let is_bool = matches!(&rty, TypeExpr::Named { name, .. } if name == "Bool");
                let unit_ty = if is_bool {
                    if let Some((_, cur_k, cur_bits)) = open_unit {
                        if cur_bits + bw <= cur_k.bit_width() {
                            cur_k
                        } else {
                            ScalarKind::U8
                        }
                    } else {
                        ScalarKind::U8
                    }
                } else if let TypeExpr::Named { name: tn, .. } = &rty {
                    match ScalarKind::from_name(tn) {
                        Some(ScalarKind::I8 | ScalarKind::U8) => ScalarKind::U8,
                        Some(ScalarKind::I16 | ScalarKind::U16) => ScalarKind::U16,
                        Some(ScalarKind::I32 | ScalarKind::U32) => ScalarKind::U32,
                        _ => ScalarKind::U64,
                    }
                } else {
                    ScalarKind::U64
                };
                let can_pack = match open_unit {
                    Some((_, cur_k, cur_bits)) => {
                        cur_k == unit_ty && cur_bits + bw <= cur_k.bit_width()
                    }
                    None => false,
                };
                let (widx, bit_off, byte_off, sname) = if can_pack {
                    let (wi, _, cb) = open_unit.unwrap();
                    let w = &mut words[wi];
                    w.used_bits = cb + bw;
                    open_unit = Some((wi, unit_ty, cb + bw));
                    (wi, cb, w.byte_offset, w.storage_field.clone())
                } else {
                    let (usize_b, ualign) = if is_c_repr {
                        (unit_ty.byte_size(), unit_ty.align())
                    } else {
                        (8, 8)
                    };
                    let eff_align = if is_packed { 1 } else { ualign.max(1) };
                    offset = align_up(offset, eff_align);
                    let wi = words.len();
                    let sname = format!("__bf_{}", wi);
                    words.push(PackedStorageWord {
                        storage_field: sname.clone(),
                        storage_ty: unit_ty,
                        byte_offset: offset,
                        used_bits: bw,
                    });
                    let bo = offset;
                    offset += usize_b;
                    open_unit = Some((wi, unit_ty, bw));
                    (wi, 0, bo, sname)
                };
                let _ = widx;
                let mask = if bw >= 64 { u64::MAX } else { (1u64 << bw) - 1 };
                slots.push(PackedBitfieldSlot {
                    field_name: f.name.clone(),
                    field_ty: f.ty.clone(),
                    storage_field: sname,
                    storage_ty: unit_ty,
                    byte_offset: byte_off,
                    bit_offset: bit_off,
                    bit_width: bw,
                    mask,
                    is_bool,
                });
            } else {
                open_unit = None;
                let (fsize, falign) = if is_c_repr {
                    self.size_and_align_depth(&f.ty, 1)
                } else {
                    (8, 8)
                };
                let eff_align = if is_packed { 1 } else { falign.max(1) };
                offset = align_up(offset, eff_align);
                offset += fsize;
            }
        }

        Some(MixedBitfieldPlan {
            record_name: rec.name.clone(),
            words,
            slots,
        })
    }

    pub fn struct_layout(&self, name: &str) -> Option<StructByteLayout> {
        self.struct_layout_depth(name, 0)
    }

    fn struct_layout_depth(&self, name: &str, depth: usize) -> Option<StructByteLayout> {
        let rec = self.records.get(name)?;
        let is_packed = has_packed_attr(&rec.attrs);
        let gpu_mode = gpu_struct_mode(&rec.attrs);
        let is_c_repr = has_repr_c(&rec.attrs)
            || is_packed
            || explicit_align_attr(&rec.attrs).is_some()
            || gpu_mode.is_some();
        let explicit_align = explicit_align_attr(&rec.attrs);

        let mut offset = 0usize;
        let mut max_align = if gpu_mode.as_deref() == Some("std140") { 16 } else { 1 };
        let mut fields = Vec::with_capacity(rec.fields.len());

        if let Some(plan) = self.mixed_bitfield_plan(name) {
            let mut emitted_words = std::collections::BTreeSet::new();
            for f in &rec.fields {
                if f.is_ghost {
                    continue;
                }
                if f.bit_width.is_some() {
                    if let Some(slot) = plan.slots.iter().find(|s| s.field_name == f.name) {
                        if emitted_words.insert(slot.storage_field.clone()) {
                            let (wsize, walign) = if is_c_repr {
                                (slot.storage_ty.byte_size(), slot.storage_ty.align())
                            } else {
                                (8, 8)
                            };
                            let eff_align = if is_packed { 1 } else { walign.max(1) };
                            offset = align_up(offset, eff_align);
                            fields.push(FieldByteLayout {
                                name: slot.storage_field.clone(),
                                ty: TypeExpr::Named {
                                    name: slot.storage_ty.canonical_name().to_string(),
                                    version: None,
                                    args: Vec::new(),
                                    span: f.span,
                                },
                                byte_offset: offset,
                                byte_size: wsize,
                                align: eff_align,
                            });
                            offset += wsize;
                            if eff_align > max_align {
                                max_align = eff_align;
                            }
                        }
                    }
                    continue;
                }
                let (fsize, falign) = if is_c_repr {
                    self.size_and_align_depth(&f.ty, depth + 1)
                } else {
                    (8, 8)
                };
                let eff_align = if is_packed { 1 } else { falign.max(1) };
                offset = align_up(offset, eff_align);
                fields.push(FieldByteLayout {
                    name: f.name.clone(),
                    ty: f.ty.clone(),
                    byte_offset: offset,
                    byte_size: fsize,
                    align: eff_align,
                });
                offset += fsize;
                if eff_align > max_align {
                    max_align = eff_align;
                }
            }
        } else {
            for f in &rec.fields {
                if f.is_ghost {
                    continue;
                }
                let (fsize, falign) = if is_c_repr {
                    self.size_and_align_depth(&f.ty, depth + 1)
                } else {
                    (8, 8)
                };
                let eff_align = if is_packed { 1 } else { falign.max(1) };
                offset = align_up(offset, eff_align);
                fields.push(FieldByteLayout {
                    name: f.name.clone(),
                    ty: f.ty.clone(),
                    byte_offset: offset,
                    byte_size: fsize,
                    align: eff_align,
                });
                offset += fsize;
                if eff_align > max_align {
                    max_align = eff_align;
                }
            }
        }

        if let Some(ea) = explicit_align {
            if ea > max_align {
                max_align = ea;
            }
        }
        let total_size = if is_packed && explicit_align.is_none() {
            offset
        } else {
            align_up(offset, max_align)
        };

        Some(StructByteLayout {
            name: rec.name.clone(),
            is_c_repr,
            is_packed,
            is_union: false,
            size: total_size,
            align: max_align,
            fields,
        })
    }

    pub fn union_layout(&self, name: &str) -> Option<StructByteLayout> {
        self.union_layout_depth(name, 0)
    }

    fn union_layout_depth(&self, name: &str, depth: usize) -> Option<StructByteLayout> {
        let u = self.unions.get(name)?;
        let is_packed = has_packed_attr(&u.attrs);
        let explicit_align = explicit_align_attr(&u.attrs);
        let mut max_size = 0usize;
        let mut max_align = 1usize;
        let mut fields = Vec::with_capacity(u.fields.len());

        for f in &u.fields {
            let (fsize, falign) = self.size_and_align_depth(&f.ty, depth + 1);
            let eff_align = if is_packed { 1 } else { falign.max(1) };
            fields.push(FieldByteLayout {
                name: f.name.clone(),
                ty: f.ty.clone(),
                byte_offset: 0,
                byte_size: fsize,
                align: eff_align,
            });
            if fsize > max_size {
                max_size = fsize;
            }
            if eff_align > max_align {
                max_align = eff_align;
            }
        }
        if let Some(ea) = explicit_align {
            if ea > max_align {
                max_align = ea;
            }
        }
        let total_size = if is_packed && explicit_align.is_none() {
            max_size
        } else {
            align_up(max_size, max_align)
        };

        Some(StructByteLayout {
            name: u.name.clone(),
            is_c_repr: true,
            is_packed,
            is_union: true,
            size: total_size,
            align: max_align,
            fields,
        })
    }

    pub fn offset_of(&self, type_name: &str, field_name: &str) -> Option<usize> {
        let resolved_name = self.resolve_alias_name(type_name);
        let type_name = resolved_name.as_str();
        if let Some(sl) = self.struct_layout(type_name) {
            if let Some(off) = sl
                .fields
                .iter()
                .find(|f| f.name == field_name)
                .map(|f| f.byte_offset)
            {
                return Some(off);
            }
            if let Some(plan) = self.mixed_bitfield_plan(type_name) {
                return plan
                    .slots
                    .iter()
                    .find(|s| s.field_name == field_name)
                    .map(|s| s.byte_offset);
            }
            return None;
        }
        if let Some(ul) = self.union_layout(type_name) {
            return ul
                .fields
                .iter()
                .find(|f| f.name == field_name)
                .map(|f| f.byte_offset);
        }
        None
    }
}
