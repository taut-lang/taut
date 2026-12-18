//! Canonical backend-agnostic type layouts, tags, and `>64`-field overflow RC bitmaps.
//!
//! Computed once from a [`PreparedProgram`] and consumed identically by Cranelift JIT
//! (`taut-codegen`), LLVM AOT (`taut-llvm`), and WASM32 (`taut-llvm::wasm_llvm`),
//! guaranteeing bit-identical tag assignments, field offsets, C struct layouts, POD eligibility,
//! and overflow RC bitmap words across every backend.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::{
    Expr, ExternFnDecl, Item, LayoutEngine, ScalarKind, StructByteLayout, TypeExpr,
    is_c_layout_attrs,
};

use crate::common::{is_rc_type_expr, resolve_alias_ty};
use crate::lower_interfaces::PreparedProgram;

/// Canonical runtime header tags (matching `taut_rt::perceus` & `taut_perceus_core.c`).
pub const TAG_ERR: i64 = 0;
pub const TAG_OK: i64 = 1;
pub const TAG_NONE: i64 = 2;
pub const TAG_SOME: i64 = 3;
pub const TAG_TUPLE: i64 = 9;
pub const TAG_CSTRUCT: i64 = 12;
pub const TAG_CSTRUCT_ALIGNED: i64 = 26;
pub const TAG_ENUM_BASE: i64 = 100;
pub const TAG_RECORD_BASE: i64 = 10_000;
/// Sentinel `rc_mask` meaning `fields[len]` stores a static `*const u64` bitmap pointer.
pub const RC_MASK_OVERFLOW: u64 = u64::MAX - 1;

/// Encoded Perceus RC bitmap for a record or stackless async frame.
///
/// - When all RC-managed slots sit in `0..64`, `inline_mask` holds the 64-bit bitmask directly
///   and `overflow_words` is empty (zero extra heap slot / zero pointer indirection).
/// - When any RC-managed slot sits at index `>= 64`, `inline_mask` is [`RC_MASK_OVERFLOW`]
///   and `overflow_words` holds `ceil(total_slots / 64)` 64-bit bitmap words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RcBitmap {
    pub inline_mask: i64,
    pub overflow_words: Vec<u64>,
}

impl RcBitmap {
    pub fn from_rc_indices(total_slots: usize, rc_indices: &[usize]) -> Self {
        let has_overflow = rc_indices.iter().any(|&idx| idx >= 64);
        if has_overflow {
            let num_words = total_slots.div_ceil(64).max(1);
            let mut words = vec![0u64; num_words];
            for &idx in rc_indices {
                let word = idx >> 6;
                if word < words.len() {
                    words[word] |= 1u64 << (idx & 63);
                }
            }
            Self {
                inline_mask: RC_MASK_OVERFLOW as i64,
                overflow_words: words,
            }
        } else {
            let mut mask = 0u64;
            for &idx in rc_indices {
                mask |= 1u64 << idx;
            }
            Self {
                inline_mask: mask as i64,
                overflow_words: Vec::new(),
            }
        }
    }

    #[inline]
    pub fn is_overflow(&self) -> bool {
        !self.overflow_words.is_empty()
    }

    #[inline]
    pub fn slot_is_rc(&self, idx: usize) -> bool {
        if self.is_overflow() {
            let word = idx >> 6;
            word < self.overflow_words.len()
                && ((self.overflow_words[word] >> (idx & 63)) & 1) != 0
        } else {
            idx < 64 && (((self.inline_mask as u64) >> idx) & 1) != 0
        }
    }
}

#[derive(Debug, Clone)]
pub struct FieldLayout {
    pub name: String,
    pub ty: TypeExpr,
    pub preds: Vec<Expr>,
    pub is_rc: bool,
}

#[derive(Debug, Clone)]
pub struct RecordLayout {
    pub tag: i64,
    pub fields: Vec<FieldLayout>,
    pub rc_mask: i64,
    pub rc_mask_words: Vec<u64>,
    pub where_clauses: Vec<Expr>,
    pub c_layout: Option<StructByteLayout>,
    pub has_drop: bool,
}

impl RecordLayout {
    /// True when the record is a flat scalar-only POD value (no RC fields, no `Drop`, no C-struct layout).
    #[inline]
    pub fn is_pod(&self) -> bool {
        self.c_layout.is_none()
            && !self.has_drop
            && self.rc_mask == 0
            && self.rc_mask_words.is_empty()
            && self.fields.iter().all(|f| !f.is_rc)
    }

    /// True when the record is a small POD value (`1..=8` scalar fields) eligible for flat unboxed
    /// `List[Rec]` storage and `sret`/stack-alloca scalar promotion.
    #[inline]
    pub fn is_small_pod(&self) -> bool {
        self.is_pod() && !self.fields.is_empty() && self.fields.len() <= 8
    }
}

#[derive(Debug, Clone)]
pub struct EnumVariantLayout {
    pub enum_name: String,
    pub payload_tys: Vec<TypeExpr>,
}

#[derive(Debug, Clone)]
pub struct FnMeta {
    pub params_inout: Vec<bool>,
    pub param_tys: Vec<TypeExpr>,
    pub ret_ty: Option<TypeExpr>,
    pub returns_rc: bool,
    /// `true` for Taut functions defined in this program (`sync_fns`, `async_fns`,
    /// synthesized `*__parse`), `false` for `CORE_SYSCALLS`, `__print_*`, and `extern "C"`.
    /// Prevents builtin name/prefix heuristics from overriding verified Taut signatures (`DEF-148`).
    pub is_defined_taut_fn: bool,
}

/// Unified ABI layout table computed once per [`PreparedProgram`] for all codegen backends.
#[derive(Debug, Clone)]
pub struct LayoutTable {
    pub layout_engine: LayoutEngine,
    pub alias_preds: BTreeMap<String, Expr>,
    pub alias_bases: BTreeMap<String, TypeExpr>,
    pub record_names: BTreeSet<String>,
    pub enum_names: BTreeSet<String>,
    pub records: BTreeMap<String, RecordLayout>,
    pub field_to_idx: BTreeMap<String, usize>,
    pub enum_tags: BTreeMap<String, i64>,
    pub enum_variants: BTreeMap<String, EnumVariantLayout>,
    pub extern_fns: BTreeMap<String, ExternFnDecl>,
}

impl LayoutTable {
    pub fn compute(prepared: &PreparedProgram) -> Self {
        let program = &prepared.program;
        let layout_engine = LayoutEngine::from_program(program);

        let mut alias_preds: BTreeMap<String, Expr> = BTreeMap::new();
        let mut alias_bases: BTreeMap<String, TypeExpr> = BTreeMap::new();
        for item in &program.items {
            if let Item::TypeAlias(ta) = item {
                alias_bases.insert(ta.name.clone(), ta.base.clone());
                if let Some(p) = &ta.predicate {
                    alias_preds.insert(ta.name.clone(), p.clone());
                }
            }
        }

        let record_names: BTreeSet<String> = program
            .items
            .iter()
            .filter_map(|i| match i {
                Item::Record(r) if r.type_params.is_empty() => Some(r.name.clone()),
                Item::Union(u) => Some(u.name.clone()),
                _ => None,
            })
            .collect();
        let mut enum_names: BTreeSet<String> = BTreeSet::new();
        for item in &program.items {
            if let Item::Enum(e) = item {
                if e.type_params.is_empty()
                    && let Some(repr_ty) = taut_syntax::layout::explicit_int_repr_attr(&e.attrs)
                {
                    alias_bases.insert(e.name.clone(), repr_ty);
                } else {
                    enum_names.insert(e.name.clone());
                }
            }
        }

        let mut records: BTreeMap<String, RecordLayout> = BTreeMap::new();
        let mut field_to_idx: BTreeMap<String, usize> = BTreeMap::new();
        let mut enum_tags: BTreeMap<String, i64> = BTreeMap::new();
        let mut enum_variants: BTreeMap<String, EnumVariantLayout> = BTreeMap::new();
        let mut extern_fns: BTreeMap<String, ExternFnDecl> = BTreeMap::new();
        enum_tags.insert("Err".into(), TAG_ERR);
        enum_tags.insert("Ok".into(), TAG_OK);
        enum_tags.insert("None".into(), TAG_NONE);
        enum_tags.insert("Some".into(), TAG_SOME);

        let drop_types: BTreeSet<String> = prepared
            .drop_impls
            .iter()
            .map(|d| d.target_type.clone())
            .collect();
        let mut next_rec_tag = TAG_RECORD_BASE;
        let mut next_enum_tag = TAG_ENUM_BASE;

        for item in &program.items {
            match item {
                Item::Record(r) if r.type_params.is_empty() => {
                    let mut c_layout = if is_c_layout_attrs(&r.attrs) {
                        layout_engine.struct_layout(&r.name)
                    } else {
                        None
                    };
                    if let Some(ref mut cl) = c_layout
                        && !layout_engine.niches.is_empty()
                    {
                        for cf in &mut cl.fields {
                            cf.ty = layout_engine.erase_niche_option_ty(&cf.ty);
                        }
                    }
                    let mut fields = Vec::with_capacity(r.fields.len());
                    let mut rc_indices: Vec<usize> = Vec::new();
                    for (idx, f) in r.fields.iter().enumerate() {
                        let tname = f.ty.display_name();
                        let mut preds = Vec::new();
                        if let Some(ap) = alias_preds.get(&tname) {
                            preds.push(ap.clone());
                        }
                        if let Some(fp) = &f.predicate {
                            preds.push(fp.clone());
                        }
                        let eff_ty = layout_engine.erase_niche_option_ty(&f.ty);
                        let is_rc = c_layout.is_none()
                            && is_rc_type_expr(&eff_ty, &alias_bases, &record_names, &enum_names);
                        if is_rc {
                            rc_indices.push(idx);
                        }
                        fields.push(FieldLayout {
                            name: f.name.clone(),
                            ty: eff_ty,
                            preds,
                            is_rc,
                        });
                        field_to_idx.entry(f.name.clone()).or_insert(idx);
                    }
                    let bitmap = RcBitmap::from_rc_indices(r.fields.len(), &rc_indices);
                    records.insert(
                        r.name.clone(),
                        RecordLayout {
                            tag: next_rec_tag,
                            fields,
                            rc_mask: bitmap.inline_mask,
                            rc_mask_words: bitmap.overflow_words,
                            where_clauses: r.where_clauses.clone(),
                            c_layout,
                            has_drop: taut_syntax::type_name_matches_drop_set(&r.name, &drop_types),
                        },
                    );
                    next_rec_tag += 1;
                }
                Item::Union(u) => {
                    let c_layout = layout_engine.union_layout(&u.name);
                    let mut fields = Vec::with_capacity(u.fields.len());
                    for (idx, f) in u.fields.iter().enumerate() {
                        fields.push(FieldLayout {
                            name: f.name.clone(),
                            ty: f.ty.clone(),
                            preds: Vec::new(),
                            is_rc: false,
                        });
                        field_to_idx.entry(f.name.clone()).or_insert(idx);
                    }
                    records.insert(
                        u.name.clone(),
                        RecordLayout {
                            tag: TAG_CSTRUCT,
                            fields,
                            rc_mask: 0,
                            rc_mask_words: Vec::new(),
                            where_clauses: Vec::new(),
                            c_layout,
                            has_drop: false,
                        },
                    );
                }
                Item::ExternFn(ef) => {
                    let mut ef_erased = ef.clone();
                    if !layout_engine.niches.is_empty() {
                        for p in &mut ef_erased.params {
                            p.ty = layout_engine.erase_niche_option_ty(&p.ty);
                        }
                        if let Some(rt) = &mut ef_erased.ret_ty {
                            *rt = layout_engine.erase_niche_option_ty(rt);
                        }
                    }
                    extern_fns.insert(ef.name.clone(), ef_erased);
                }
                Item::Enum(e) => {
                    if e.type_params.is_empty()
                        && taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some()
                    {
                        continue;
                    }
                    for v in &e.variants {
                        let payload_tys: Vec<TypeExpr> = v
                            .fields
                            .iter()
                            .map(|f| layout_engine.erase_niche_option_ty(&f.ty))
                            .collect();
                        let vl = EnumVariantLayout {
                            enum_name: e.name.clone(),
                            payload_tys,
                        };
                        enum_tags.entry(v.name.clone()).or_insert(next_enum_tag);
                        enum_tags.insert(format!("{}.{}", e.name, v.name), next_enum_tag);
                        enum_variants
                            .entry(v.name.clone())
                            .or_insert_with(|| vl.clone());
                        enum_variants.insert(format!("{}.{}", e.name, v.name), vl);
                        next_enum_tag += 1;
                    }
                }
                _ => {}
            }
        }

        Self {
            layout_engine,
            alias_preds,
            alias_bases,
            record_names,
            enum_names,
            records,
            field_to_idx,
            enum_tags,
            enum_variants,
            extern_fns,
        }
    }
}

/// Erases verified `@layout.niche` `Option[T]` types to their scalar machine types in top-level
/// item signatures (`Fn`, `ExternFn`, `Record`, `Union`, `Enum`, `Const`) AFTER `taut-mir` has
/// lowered function bodies to SSA MIR, so JIT and LLVM AOT ABI/RC classification sees exact
/// non-RC scalars without duplicating niche logic across backends.
pub fn erase_niche_option_sigs(program: &mut taut_syntax::Program, engine: &LayoutEngine) {
    if engine.niches.is_empty() {
        return;
    }
    for item in &mut program.items {
        match item {
            Item::Fn(f) => {
                for p in &mut f.params {
                    p.ty = engine.erase_niche_option_ty(&p.ty);
                }
                if let Some(rt) = &mut f.ret_ty {
                    *rt = engine.erase_niche_option_ty(rt);
                }
            }
            Item::ExternFn(ef) => {
                for p in &mut ef.params {
                    p.ty = engine.erase_niche_option_ty(&p.ty);
                }
                if let Some(rt) = &mut ef.ret_ty {
                    *rt = engine.erase_niche_option_ty(rt);
                }
            }
            Item::Record(r) => {
                for f in &mut r.fields {
                    f.ty = engine.erase_niche_option_ty(&f.ty);
                }
            }
            Item::Union(u) => {
                for f in &mut u.fields {
                    f.ty = engine.erase_niche_option_ty(&f.ty);
                }
            }
            Item::Enum(e) => {
                for v in &mut e.variants {
                    for f in &mut v.fields {
                        f.ty = engine.erase_niche_option_ty(&f.ty);
                    }
                }
            }
            Item::Const(c) => {
                c.ty = engine.erase_niche_option_ty(&c.ty);
            }
            Item::Impl(imp) => {
                for m in &mut imp.methods {
                    for p in &mut m.params {
                        p.ty = engine.erase_niche_option_ty(&p.ty);
                    }
                    if let Some(rt) = &mut m.ret_ty {
                        *rt = engine.erase_niche_option_ty(rt);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Target C-ABI architecture class shared across LLVM AOT and Cranelift JIT.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CAbiArch {
    Aarch64,
    X86_64SysV,
    X86_64Win64,
    X86_32,
}

impl CAbiArch {
    #[inline]
    pub fn host() -> Self {
        Self::from_triple(None)
    }

    pub fn from_triple(triple: Option<&str>) -> Self {
        if let Some(t) = triple {
            let tl = t.to_ascii_lowercase();
            let first = tl.split('-').next().unwrap_or(&tl);
            if matches!(first, "i386" | "i486" | "i586" | "i686" | "x86")
                || first.starts_with("riscv32")
                || first.starts_with("wasm32")
                || first.starts_with("xtensa")
                || (!tl.contains("aarch64")
                    && !tl.contains("arm64")
                    && ((first.starts_with("arm") && !first.starts_with("arm64"))
                        || first.starts_with("thumb")
                        || tl.contains("cortex-m")
                        || tl.contains("stm32")
                        || tl.contains("rp2040")
                        || tl.ends_with("-arm")
                        || tl.contains("-arm-")))
                || tl.contains("esp32c3")
                || tl.contains("esp32c6")
            {
                return Self::X86_32;
            }
            if tl.contains("aarch64") || tl.contains("arm64") {
                return Self::Aarch64;
            }
            if tl.contains("windows") || tl.contains("msvc") || tl.contains("mingw") {
                return Self::X86_64Win64;
            }
            if tl.contains("x86_64") || tl.contains("amd64") {
                return Self::X86_64SysV;
            }
        }
        if cfg!(target_pointer_width = "32") {
            Self::X86_32
        } else if cfg!(target_arch = "aarch64") {
            Self::Aarch64
        } else if cfg!(target_os = "windows") {
            Self::X86_64Win64
        } else {
            Self::X86_64SysV
        }
    }

    #[inline]
    pub fn pointer_bits(self) -> u32 {
        match self {
            Self::X86_32 => 32,
            _ => 64,
        }
    }

    #[inline]
    pub fn size_t_ty(self) -> &'static str {
        if self.pointer_bits() == 32 { "i32" } else { "i64" }
    }

    #[inline]
    pub fn memcpy_intrinsic(self) -> &'static str {
        if self.pointer_bits() == 32 {
            "llvm.memcpy.p0.p0.i32"
        } else {
            "llvm.memcpy.p0.p0.i64"
        }
    }
}

/// Flattened scalar field leaf kind for C-ABI HFA and eightbyte classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CAbiLeafKind {
    F32,
    F64,
    Int,
}

/// Backend-neutral register scalar class for passing/returning C-ABI structs directly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CAbiScalarClass {
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
    /// SysV x86_64 packed pair of two `float` values in one 8-byte SSE eightbyte
    /// (`<2 x float>` in LLVM IR, `F64` register in Cranelift JIT).
    F32x2,
}

impl CAbiScalarClass {
    #[inline]
    pub fn llvm_ty(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F32 => "float",
            Self::F64 => "double",
            Self::F32x2 => "<2 x float>",
        }
    }
}

/// Unified C-ABI struct pass/return classification shared across LLVM AOT and Cranelift JIT.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CAbiStructClass {
    /// Passed and returned directly in `count` homogeneous register(s) of type `elem`
    /// (e.g. `i64` x1, `[2 x i64]`, `[2 x double]`, `[4 x float]`, or SysV single eightbyte).
    Direct {
        elem: CAbiScalarClass,
        count: usize,
        slot_bytes: usize,
    },
    /// SysV x86_64 two-eightbyte register pair: passed as 2 scalar params `(eb0, eb1)`,
    /// returned as `{ eb0, eb1 }` (LLVM) / `(eb0, eb1)` at stack offsets `(0, 8)` (Cranelift).
    Pair {
        eb0: CAbiScalarClass,
        eb1: CAbiScalarClass,
    },
    /// Indirect memory pass: param via pointer (or `byval` on SysV x86_64);
    /// return via hidden first `sret` pointer parameter with `void` return.
    Indirect {
        size: usize,
        align: usize,
        use_byval: bool,
    },
}

impl CAbiStructClass {
    /// Formats the LLVM IR aggregate/scalar type for `CAbiStructClass::Direct`
    /// (e.g. `"i64"`, `"float"`, `"[4 x float]"`, `"[2 x i64]"`).
    pub fn direct_llvm_ty(elem: CAbiScalarClass, count: usize) -> String {
        if count <= 1 {
            elem.llvm_ty().to_string()
        } else {
            format!("[{} x {}]", count, elem.llvm_ty())
        }
    }
}

/// Resolves a `TypeExpr` (through aliases) to its C-ABI `StructByteLayout` if it names a
/// `@ffi.repr(C)`/`@ffi.packed`/`@ffi.align` record or `union`.
pub fn c_struct_layout_of_ty(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
) -> Option<StructByteLayout> {
    match resolve_alias_ty(ty, aliases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() => {
            records.get(&name).and_then(|r| r.c_layout.clone())
        }
        _ => None,
    }
}

/// Recursively collects `(byte_offset, byte_size, CAbiLeafKind)` scalar leaves of a C-ABI type.
/// `fallback_sz` supplies the exact field/element byte size from `StructByteLayout` for erased
/// narrow niche wrappers (e.g. `Option[ValidFd]` with `Int32` backing -> 4 bytes) so SysV AMD64
/// eightbyte merging never bleeds past the field's true width.
pub fn collect_c_abi_leaves(
    ty: &TypeExpr,
    base_off: usize,
    fallback_sz: usize,
    aliases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
    out: &mut Vec<(usize, usize, CAbiLeafKind)>,
) {
    let resolved = resolve_alias_ty(ty, aliases);
    let eff_fallback = fallback_sz.max(1);
    match resolved {
        TypeExpr::Named { name, args, .. } => {
            if let Some(sk) = ScalarKind::from_name(&name) {
                let kind = match sk {
                    ScalarKind::F32 => CAbiLeafKind::F32,
                    ScalarKind::F64 => CAbiLeafKind::F64,
                    _ => CAbiLeafKind::Int,
                };
                out.push((base_off, sk.byte_size(), kind));
            } else if name == "Bool" {
                out.push((base_off, 1, CAbiLeafKind::Int));
            } else if matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr") {
                out.push((base_off, 8, CAbiLeafKind::Int));
            } else if args.is_empty() {
                if let Some(cl) = records.get(&name).and_then(|r| r.c_layout.as_ref()) {
                    for f in &cl.fields {
                        collect_c_abi_leaves(
                            &f.ty,
                            base_off + f.byte_offset,
                            f.byte_size.max(1),
                            aliases,
                            records,
                            out,
                        );
                    }
                } else {
                    out.push((base_off, eff_fallback, CAbiLeafKind::Int));
                }
            } else {
                out.push((base_off, eff_fallback, CAbiLeafKind::Int));
            }
        }
        TypeExpr::Array { elem, len, .. } => {
            let mut one = Vec::new();
            let elem_fallback = if len > 0 && fallback_sz >= len {
                (fallback_sz / len).max(1)
            } else {
                8
            };
            collect_c_abi_leaves(&elem, 0, elem_fallback, aliases, records, &mut one);
            let elem_sz = c_struct_layout_of_ty(&elem, aliases, records)
                .map(|cl| cl.size.max(1))
                .unwrap_or_else(|| {
                    one.iter()
                        .map(|(o, s, _)| o + s)
                        .max()
                        .unwrap_or(elem_fallback)
                });
            for i in 0..len {
                for &(o, s, k) in &one {
                    out.push((base_off + i * elem_sz + o, s, k));
                }
            }
        }
        _ => out.push((base_off, eff_fallback, CAbiLeafKind::Int)),
    }
}

/// Classifies a C-ABI struct/union layout into exact target passing/returning registers across
/// AAPCS64 (HFA / <=16B GPR / indirect), SysV AMD64 (eightbyte merge / pairs / packed byval),
/// and Win64 / 32-bit targets (power-of-2 <=8B scalar / indirect).
pub fn classify_c_struct_abi(
    arch: CAbiArch,
    lay: &StructByteLayout,
    aliases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
) -> CAbiStructClass {
    let sz = lay.size.max(1);
    let align = lay.align.max(1);
    let mut leaves = Vec::new();
    for f in &lay.fields {
        collect_c_abi_leaves(
            &f.ty,
            f.byte_offset,
            f.byte_size.max(1),
            aliases,
            records,
            &mut leaves,
        );
    }
    match arch {
        CAbiArch::Aarch64 => {
            if !lay.is_packed && !lay.is_union && !leaves.is_empty() && leaves.len() <= 4 {
                if leaves.iter().all(|&(_, _, k)| k == CAbiLeafKind::F32) && sz == leaves.len() * 4 {
                    return CAbiStructClass::Direct {
                        elem: CAbiScalarClass::F32,
                        count: leaves.len(),
                        slot_bytes: sz,
                    };
                }
                if leaves.iter().all(|&(_, _, k)| k == CAbiLeafKind::F64) && sz == leaves.len() * 8 {
                    return CAbiStructClass::Direct {
                        elem: CAbiScalarClass::F64,
                        count: leaves.len(),
                        slot_bytes: sz,
                    };
                }
            }
            if sz <= 1 {
                CAbiStructClass::Direct { elem: CAbiScalarClass::I8, count: 1, slot_bytes: 1 }
            } else if sz <= 2 {
                CAbiStructClass::Direct { elem: CAbiScalarClass::I16, count: 1, slot_bytes: 2 }
            } else if sz <= 4 {
                CAbiStructClass::Direct { elem: CAbiScalarClass::I32, count: 1, slot_bytes: 4 }
            } else if sz <= 8 {
                CAbiStructClass::Direct { elem: CAbiScalarClass::I64, count: 1, slot_bytes: 8 }
            } else if sz <= 16 {
                CAbiStructClass::Direct { elem: CAbiScalarClass::I64, count: 2, slot_bytes: 16 }
            } else {
                CAbiStructClass::Indirect { size: sz, align, use_byval: false }
            }
        }
        CAbiArch::X86_64SysV => {
            if sz > 16 || lay.is_packed {
                return CAbiStructClass::Indirect { size: sz, align, use_byval: true };
            }
            let classify_eb = |eb_idx: usize| -> CAbiScalarClass {
                let start = eb_idx * 8;
                let end = sz.min(start + 8);
                let mut any_int = false;
                let mut f32_cnt = 0usize;
                let mut f64_cnt = 0usize;
                let mut max_end = start;
                for &(off, lsz, kind) in &leaves {
                    let lend = off + lsz;
                    if lend > start && off < end {
                        if lend.min(end) > max_end {
                            max_end = lend.min(end);
                        }
                        match kind {
                            CAbiLeafKind::Int => any_int = true,
                            CAbiLeafKind::F32 => f32_cnt += 1,
                            CAbiLeafKind::F64 => f64_cnt += 1,
                        }
                    }
                }
                if !any_int && (f32_cnt > 0 || f64_cnt > 0) {
                    if f64_cnt > 0 {
                        CAbiScalarClass::F64
                    } else if f32_cnt >= 2 {
                        CAbiScalarClass::F32x2
                    } else {
                        CAbiScalarClass::F32
                    }
                } else {
                    let span = max_end.saturating_sub(start).max(1);
                    if span <= 1 {
                        CAbiScalarClass::I8
                    } else if span <= 2 {
                        CAbiScalarClass::I16
                    } else if span <= 4 {
                        CAbiScalarClass::I32
                    } else {
                        CAbiScalarClass::I64
                    }
                }
            };
            let eb0 = classify_eb(0);
            if sz <= 8 {
                CAbiStructClass::Direct { elem: eb0, count: 1, slot_bytes: 8 }
            } else {
                let eb1 = classify_eb(1);
                CAbiStructClass::Pair { eb0, eb1 }
            }
        }
        CAbiArch::X86_64Win64 | CAbiArch::X86_32 => match sz {
            1 => CAbiStructClass::Direct { elem: CAbiScalarClass::I8, count: 1, slot_bytes: 1 },
            2 => CAbiStructClass::Direct { elem: CAbiScalarClass::I16, count: 1, slot_bytes: 2 },
            4 => CAbiStructClass::Direct { elem: CAbiScalarClass::I32, count: 1, slot_bytes: 4 },
            8 => CAbiStructClass::Direct { elem: CAbiScalarClass::I64, count: 1, slot_bytes: 8 },
            _ => CAbiStructClass::Indirect { size: sz, align, use_byval: false },
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_interfaces::prepare_program_for_codegen;
    use taut_syntax::parse;

    #[test]
    fn rc_bitmap_encodes_inline_and_overflow_slots_identically() {
        let small = RcBitmap::from_rc_indices(8, &[0, 3, 7]);
        assert!(!small.is_overflow());
        assert_eq!(small.inline_mask as u64, (1 << 0) | (1 << 3) | (1 << 7));
        assert!(small.slot_is_rc(0));
        assert!(!small.slot_is_rc(1));
        assert!(small.slot_is_rc(7));

        let big = RcBitmap::from_rc_indices(70, &[0, 63, 64, 69]);
        assert!(big.is_overflow());
        assert_eq!(big.inline_mask, RC_MASK_OVERFLOW as i64);
        assert_eq!(big.overflow_words.len(), 2);
        assert_eq!(big.overflow_words[0], (1u64 << 0) | (1u64 << 63));
        assert_eq!(big.overflow_words[1], (1u64 << 0) | (1u64 << 5));
        assert!(big.slot_is_rc(0));
        assert!(big.slot_is_rc(63));
        assert!(big.slot_is_rc(64));
        assert!(big.slot_is_rc(69));
        assert!(!big.slot_is_rc(1));
        assert!(!big.slot_is_rc(65));
    }

    #[test]
    fn layout_table_computes_pod_and_70_field_overflow_record_consistently() {
        let mut src = String::from(
            "pub record Vec2 { x Float, y Float }\n\
             pub record Wide {\n",
        );
        for i in 0..70 {
            if matches!(i, 0 | 63 | 64 | 69) {
                src.push_str(&format!("    f{i} Text\n"));
            } else {
                src.push_str(&format!("    f{i} Int\n"));
            }
        }
        src.push_str("}\npub fn main() Int { 0 }\n");

        let prog = parse(&src).unwrap();
        let prep = prepare_program_for_codegen(&prog).unwrap();
        let table = LayoutTable::compute(&prep);

        let v2 = table.records.get("Vec2").unwrap();
        assert!(v2.is_pod());
        assert!(v2.is_small_pod());
        assert_eq!(v2.rc_mask, 0);
        assert!(v2.rc_mask_words.is_empty());

        let wide = table.records.get("Wide").unwrap();
        assert!(!wide.is_pod());
        assert_eq!(wide.fields.len(), 70);
        assert_eq!(wide.rc_mask, RC_MASK_OVERFLOW as i64);
        assert_eq!(wide.rc_mask_words.len(), 2);
        assert_eq!(wide.rc_mask_words[0], (1u64 << 0) | (1u64 << 63));
        assert_eq!(wide.rc_mask_words[1], (1u64 << 0) | (1u64 << 5));
    }

    #[test]
    fn unified_c_abi_struct_classifier_covers_aapcs64_sysv_win64_and_niche() {
        let src = r#"
@layout.niche(-1)
pub type ValidFd = Int32 where self >= 0

@ffi.repr(C)
pub record Vec3f { x Float32, y Float32, z Float32 }

@ffi.repr(C)
pub record PairD { a Float64, b Float64 }

@ffi.repr(C)
pub record FiveF { a Float32, b Float32, c Float32, d Float32, e Float32 }

@ffi.repr(C)
pub record Mixed16 { a Int64, b Float64 }

@ffi.repr(C)
@ffi.packed
pub record Packed12 { a Int64, b Int32 }

@ffi.repr(C)
pub record Small3 { a UInt8, b UInt8, c UInt8 }

@ffi.repr(C)
pub record WithNicheFd { fd Option[ValidFd], flags Int32 }

@ffi.repr(C)
pub record PadNicheF64 { pad UInt8, fd Option[ValidFd], f Float64 }

pub fn main() Int { 0 }
"#;
        let prog = parse(src).unwrap();
        let prep = prepare_program_for_codegen(&prog).unwrap();
        let table = LayoutTable::compute(&prep);

        let classify = |arch: CAbiArch, name: &str| {
            let lay = table.records[name].c_layout.as_ref().unwrap();
            classify_c_struct_abi(arch, lay, &table.alias_bases, &table.records)
        };

        // AAPCS64 HFA max 4 floats; 5 floats is Indirect.
        assert_eq!(
            classify(CAbiArch::Aarch64, "Vec3f"),
            CAbiStructClass::Direct { elem: CAbiScalarClass::F32, count: 3, slot_bytes: 12 }
        );
        assert_eq!(CAbiStructClass::direct_llvm_ty(CAbiScalarClass::F32, 3), "[3 x float]");
        assert_eq!(
            classify(CAbiArch::Aarch64, "PairD"),
            CAbiStructClass::Direct { elem: CAbiScalarClass::F64, count: 2, slot_bytes: 16 }
        );
        assert!(matches!(
            classify(CAbiArch::Aarch64, "FiveF"),
            CAbiStructClass::Indirect { size: 20, use_byval: false, .. }
        ));
        assert_eq!(
            classify(CAbiArch::Aarch64, "Mixed16"),
            CAbiStructClass::Direct { elem: CAbiScalarClass::I64, count: 2, slot_bytes: 16 }
        );

        // SysV AMD64 eightbyte merge, F32x2 pair, packed byval.
        assert_eq!(
            classify(CAbiArch::X86_64SysV, "Vec3f"),
            CAbiStructClass::Pair { eb0: CAbiScalarClass::F32x2, eb1: CAbiScalarClass::F32 }
        );
        assert_eq!(CAbiScalarClass::F32x2.llvm_ty(), "<2 x float>");
        assert_eq!(
            classify(CAbiArch::X86_64SysV, "Mixed16"),
            CAbiStructClass::Pair { eb0: CAbiScalarClass::I64, eb1: CAbiScalarClass::F64 }
        );
        // Narrow `@layout.niche` `Option[ValidFd]` (4B at offset 4) must NOT bleed into eb1 (8..16).
        assert_eq!(
            classify(CAbiArch::X86_64SysV, "PadNicheF64"),
            CAbiStructClass::Pair { eb0: CAbiScalarClass::I64, eb1: CAbiScalarClass::F64 }
        );
        assert!(matches!(
            classify(CAbiArch::X86_64SysV, "Packed12"),
            CAbiStructClass::Indirect { size: 12, use_byval: true, .. }
        ));

        // Win64 / X86_32 power-of-2 <= 8B direct vs non-power-of-2 indirect.
        assert!(matches!(
            classify(CAbiArch::X86_64Win64, "Small3"),
            CAbiStructClass::Indirect { size: 3, use_byval: false, .. }
        ));
        assert_eq!(
            classify(CAbiArch::X86_64Win64, "WithNicheFd"),
            CAbiStructClass::Direct { elem: CAbiScalarClass::I64, count: 1, slot_bytes: 8 }
        );
        assert_eq!(
            classify(CAbiArch::Aarch64, "WithNicheFd"),
            CAbiStructClass::Direct { elem: CAbiScalarClass::I64, count: 1, slot_bytes: 8 }
        );
    }
}
