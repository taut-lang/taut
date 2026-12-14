//! Pure MIR Nominal Type & Layout Analysis for Single-Source `taut-mir` -> LLVM AOT Codegen.
//!
//! Zero AST (`ExprKind` / `Stmt`) dependencies: derives exact LLVM value layouts, flat-list
//! specializations, SIMD vector kinds, C-struct layouts, fixed-size stack arrays, and RC
//! classifications exclusively from `MirFunction` metadata (`params`, `ret_ty`, `local_types`,
//! `local_type_names`, `val_types`, `val_type_names`, `local_stack_arrays`, `val_stack_arrays`)
//! and `LayoutTable` (`records`, `enum_names`, `alias_bases`, `fn_metas`).

use super::super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirInst, MirStackArrayMeta, MirType, MirVal};
use taut_syntax::layout::SimdKind;

/// Flat-buffer list element specialization matching `taut_perceus_core.c` & `inline_helpers.ll`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ListFlatKind {
    /// 8-byte primitive scalar elements (`TAG_LIST_PRIM = 10`, zero child RC).
    Prim64,
    /// 8-byte RC-managed elements (`TAG_LIST = 6`, `rc_mask = RC_MASK_ALL`).
    RcPtr,
    /// Compact 2-byte flat scalar elements (`tag = 20`: `Int16`, `UInt16`, `Float16`, `BFloat16`).
    Scalar2 { is_signed: bool },
    /// Compact 4-byte flat scalar elements (`tag = 19`: `Int32`, `UInt32`, `Float32`).
    Scalar4 { is_signed: bool },
    /// Contiguous flat SIMD vector elements (`tag = 17` 16B or `tag = 18` 32B).
    Simd {
        llvm_vec_ty: &'static str,
        elem_bytes: usize,
        flat_tag: i64,
        kind: SimdKind,
    },
    /// Contiguous naturally-aligned POD record elements (`TAG_FLAT_POD_LIST = 21`, `taut_flat_pod_list_*`).
    Pod {
        record_name: String,
        layout: FlatPodLayout,
    },
}

/// High-level semantic/ABI classification of a MIR SSA value or local slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum MirValKind {
    Scalar(MirType),
    Text,
    Bytes,
    List {
        elem_ty_name: Option<String>,
        flat: ListFlatKind,
    },
    Record {
        name: String,
        is_c_struct: bool,
    },
    Enum {
        name: String,
    },
    Tuple {
        elem_is_rc: Vec<bool>,
    },
    FixedArray(MirStackArrayMeta),
    Simd {
        kind: SimdKind,
        llvm_vec_ty: &'static str,
        elem_bytes: usize,
        flat_tag: i64,
    },
    Closure {
        ret_ty: Option<String>,
    },
    DynBox {
        iface: String,
    },
    Future {
        inner_ty: Option<String>,
    },
    /// Mutable closure capture cell (`__cell_new` / `__cell_get` / `__cell_set`).
    Cell {
        elem_is_rc: bool,
    },
    /// Known opaque RC-managed runtime handle (`AtomicInt`, `Mutex`, `Channel`, `Weak`, etc.).
    OpaqueRc,
    /// Unknown heap/RC-managed handle (uniform `TautObj*` header handles drop safely).
    AnyRc,
}

impl MirValKind {
    #[inline]
    pub(super) fn is_rc(&self) -> bool {
        !matches!(self, MirValKind::Scalar(_) | MirValKind::FixedArray(_))
    }

    #[inline]
    pub(super) fn is_text(&self) -> bool {
        matches!(self, MirValKind::Text)
    }

    #[inline]
    pub(super) fn is_float(&self) -> bool {
        matches!(self, MirValKind::Scalar(MirType::Float))
    }

    #[inline]
    pub(super) fn is_f32(&self) -> bool {
        matches!(self, MirValKind::Scalar(MirType::Float32))
    }
}

/// Computes compact naturally-aligned byte layout for `List[PodRecord]` (`TAG_FLAT_POD_LIST = 21`).
pub(super) fn compute_flat_pod_layout(
    rec: &LlvmRecordLayout,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> FlatPodLayout {
    let mut fields = Vec::with_capacity(rec.fields.len());
    let mut off = 0usize;
    let mut max_align = 1usize;
    let mut sum_widths = 0usize;
    let mut all_wide64 = true;
    for f in &rec.fields {
        let (width, is_signed, llvm_ty) = match resolve_alias_ty(&f.ty, alias_bases) {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int8" => (1usize, true, "i8"),
                "UInt8" | "Byte" | "Bool" => (1usize, false, "i8"),
                "Int16" => (2usize, true, "i16"),
                "UInt16" | "Float16" | "BFloat16" => (2usize, false, "i16"),
                "Int32" => (4usize, true, "i32"),
                "UInt32" | "Float32" => (4usize, false, "i32"),
                _ => (8usize, false, "i64"),
            },
            _ => (8usize, false, "i64"),
        };
        if width < 8 {
            all_wide64 = false;
        }
        max_align = max_align.max(width);
        off = (off + width - 1) & !(width - 1);
        fields.push(FlatPodFieldLayout {
            offset: off,
            width,
            is_signed,
            llvm_ty,
        });
        off += width;
        sum_widths += width;
    }
    let elem_bytes = ((off + max_align - 1) & !(max_align - 1)).max(1);
    FlatPodLayout {
        fields,
        elem_bytes,
        has_padding: elem_bytes > sum_widths,
        all_wide64,
    }
}

pub(super) fn stack_array_layout(
    meta: &MirStackArrayMeta,
    records: &BTreeMap<String, LlvmRecordLayout>,
    layout_engine: &LayoutEngine,
) -> (usize, usize, usize, bool) {
    let eb = meta.elem_bytes as usize;
    let is_composite = records
        .get(&meta.elem_ty_name)
        .is_some_and(|r| r.c_layout.is_some())
        || meta.elem_ty_name.starts_with('[');
    let (stride, align) = if is_composite {
        if let Some(lay) = records
            .get(&meta.elem_ty_name)
            .and_then(|r| r.c_layout.as_ref())
        {
            (lay.size.max(eb), lay.align.max(1))
        } else {
            let ty = TypeExpr::Named {
                name: meta.elem_ty_name.clone(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            };
            let (sz, al) = layout_engine.size_and_align(&ty);
            let sz = if sz > 0 { sz } else { eb.max(1) };
            let al = if al > 0 { al } else { eb.clamp(1, 8) };
            (sz.max(eb), al.max(1))
        }
    } else {
        (eb.max(1), eb.clamp(1, 8))
    };
    let total_bytes = meta.len.saturating_mul(stride);
    (stride, total_bytes, align, is_composite)
}

pub(super) fn simd_info_by_name(name: &str) -> Option<(SimdKind, &'static str, usize, i64)> {
    match name {
        "Float64x4" | "F64x4" => Some((SimdKind::F64x4, "<4 x double>", 32, 18)),
        "Float32x8" | "F32x8" => Some((SimdKind::F32x8, "<8 x float>", 32, 18)),
        "Int64x4" | "I64x4" => Some((SimdKind::I64x4, "<4 x i64>", 32, 18)),
        "Float32x4" | "F32x4" => Some((SimdKind::F32x4, "<4 x float>", 16, 17)),
        "Float16x8" | "F16x8" => Some((SimdKind::F16x8, "<8 x half>", 16, 17)),
        "Int32x4" | "I32x4" => Some((SimdKind::I32x4, "<4 x i32>", 16, 17)),
        "UInt8x16" | "U8x16" => Some((SimdKind::U8x16, "<16 x i8>", 16, 17)),
        _ => None,
    }
}

/// Splits top-level comma-separated generic/tuple arguments respecting nested `[...]` and `(...)`.
pub(super) fn split_top_level_type_args(inner: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            ',' if depth == 0 => {
                let piece = inner[start..i].trim();
                if !piece.is_empty() {
                    out.push(piece.to_string());
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        out.push(tail.to_string());
    }
    out
}

/// Resolves a nominal type name string through transparent `alias_bases` (up to 16 hops).
pub(super) fn resolve_type_name_str(
    raw: &str,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> String {
    let mut cur = raw.trim().to_string();
    for _ in 0..16 {
        if let Some(base) = alias_bases.get(&cur) {
            let next = base.display_name();
            if next == cur {
                break;
            }
            cur = next;
        } else {
            break;
        }
    }
    cur
}

pub(super) fn is_pod_record_layout(lay: &LlvmRecordLayout) -> bool {
    lay.c_layout.is_none()
        && lay.rc_mask == 0
        && !lay.has_drop
        && !lay.fields.is_empty()
        && lay.fields.len() <= 8
}

/// Classifies a `List[E]` element type string into its exact `ListFlatKind`.
pub(super) fn classify_list_elem_str(
    elem_raw: &str,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> ListFlatKind {
    let elem = resolve_type_name_str(elem_raw, alias_bases);
    if let Some((kind, llvm_vec_ty, elem_bytes, flat_tag)) = simd_info_by_name(&elem) {
        return ListFlatKind::Simd {
            llvm_vec_ty,
            elem_bytes,
            flat_tag,
            kind,
        };
    }
    match elem.as_str() {
        "Int16" => return ListFlatKind::Scalar2 { is_signed: true },
        "UInt16" | "Float16" | "BFloat16" => return ListFlatKind::Scalar2 { is_signed: false },
        "Int32" => return ListFlatKind::Scalar4 { is_signed: true },
        "UInt32" | "Float32" => return ListFlatKind::Scalar4 { is_signed: false },
        "Int" | "Int64" | "ISize" | "UInt64" | "USize" | "Int8" | "UInt8" | "Byte" | "Bool"
        | "Float" | "Float64" | "CStr" | "CPtr" | "CCharPtr" | "RawPtr" | "Unit" => {
            return ListFlatKind::Prim64;
        }
        _ => {}
    }
    if elem.starts_with("Ptr[") || elem.starts_with("MutPtr[") {
        return ListFlatKind::Prim64;
    }
    if let Some(lay) = records.get(&elem)
        && is_pod_record_layout(lay)
    {
        return ListFlatKind::Pod {
            record_name: elem,
            layout: compute_flat_pod_layout(lay, alias_bases),
        };
    }
    if elem == "Any" || elem.is_empty() {
        return ListFlatKind::Prim64;
    }
    // Only classify as `RcPtr` when `elem` resolves to a known RC type; unresolved
    // associated types (e.g. `I.Item` in generic iterator helpers) stay `Prim64` until
    // narrowed by `f.ret_ty` or `push(out, elem)` so primitive lists never get `rc_mask = -1`.
    if classify_type_name_str(&elem, alias_bases, records, record_names, enum_names)
        .is_some_and(|k| k.is_rc())
    {
        return ListFlatKind::RcPtr;
    }
    ListFlatKind::Prim64
}

pub(super) fn parse_fn_ret_type_str(s: &str) -> Option<String> {
    let start = s.find('(')?;
    let mut depth = 0i32;
    let mut end = None;
    for (off, ch) in s[start..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(start + off);
                    break;
                }
            }
            _ => {}
        }
    }
    let after = s[end? + 1..].trim();
    if after.is_empty() {
        Some("Unit".to_string())
    } else {
        Some(after.to_string())
    }
}

/// Classifies any nominal type name string into a `MirValKind`.
pub(super) fn classify_type_name_str(
    raw: &str,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> Option<MirValKind> {
    let resolved = resolve_type_name_str(raw, alias_bases);
    let s = resolved.as_str();
    if s.is_empty() || s == "Any" {
        return None;
    }
    if let Some(rest) = s.strip_prefix("dyn ") {
        return Some(MirValKind::DynBox {
            iface: rest.trim().to_string(),
        });
    }
    if s.starts_with("Fn(") || s.starts_with("fn(") {
        return Some(MirValKind::Closure {
            ret_ty: parse_fn_ret_type_str(s),
        });
    }
    if s == "()" || s == "Unit" {
        return Some(MirValKind::Scalar(MirType::Unit));
    }
    if let Some(inner) = s.strip_prefix('(').and_then(|x| x.strip_suffix(')')) {
        let elems = split_top_level_type_args(inner);
        if elems.is_empty() {
            return Some(MirValKind::Scalar(MirType::Unit));
        }
        let elem_is_rc = elems
            .iter()
            .map(|et| {
                classify_type_name_str(et, alias_bases, records, record_names, enum_names)
                    .is_some_and(|k| k.is_rc())
            })
            .collect();
        return Some(MirValKind::Tuple { elem_is_rc });
    }
    let arr_parts: Option<(&str, &str)> = if let Some(inner) =
        s.strip_prefix('[').and_then(|x| x.strip_suffix(']'))
    {
        inner.rsplit_once(';')
    } else if let Some(inner) = s.strip_prefix("Array[").and_then(|x| x.strip_suffix(']')) {
        inner.rsplit_once(',')
    } else {
        None
    };
    if let Some((elem_part, len_part)) = arr_parts
        && let Ok(len) = len_part.trim().parse::<usize>()
    {
        let ename = resolve_type_name_str(elem_part.trim(), alias_bases);
        if let Some((elem_mir_ty, elem_bytes, elem_signed)) = match ename.as_str() {
            "Int8" => Some((MirType::Int8, 1u8, true)),
            "UInt8" | "Byte" => Some((MirType::UInt8, 1, false)),
            "Bool" => Some((MirType::Bool, 1, false)),
            "Int16" => Some((MirType::Int16, 2, true)),
            "UInt16" | "Float16" | "BFloat16" => Some((MirType::UInt16, 2, false)),
            "Int32" | "CInt" => Some((MirType::Int32, 4, true)),
            "UInt32" | "CUInt" => Some((MirType::UInt32, 4, false)),
            "Float32" => Some((MirType::Float32, 4, false)),
            "Int" | "Int64" | "ISize" => Some((MirType::Int, 8, true)),
            "UInt64" | "USize" | "CSize" => Some((MirType::UInt64, 8, false)),
            "Float" | "Float64" => Some((MirType::Float, 8, false)),
            other if other.starts_with("Ptr[") || other.starts_with("MutPtr[") || other == "CStr" => {
                Some((MirType::Int, 8, false))
            }
            other if records.get(other).is_some_and(|r| r.c_layout.is_some()) => {
                let sz = records[other]
                    .c_layout
                    .as_ref()
                    .map(|cl| cl.size.min(255) as u8)
                    .unwrap_or(8);
                Some((MirType::Any, sz, false))
            }
            _ => None,
        } {
            return Some(MirValKind::FixedArray(MirStackArrayMeta {
                elem_ty_name: ename,
                elem_mir_ty,
                elem_bytes,
                elem_signed,
                len,
            }));
        }
    }
    if let Some((kind, llvm_vec_ty, elem_bytes, flat_tag)) = simd_info_by_name(s) {
        return Some(MirValKind::Simd {
            kind,
            llvm_vec_ty,
            elem_bytes,
            flat_tag,
        });
    }
    match s {
        "Int" | "Int64" | "ISize" => return Some(MirValKind::Scalar(MirType::Int)),
        "UInt64" | "USize" | "CSize" => return Some(MirValKind::Scalar(MirType::UInt64)),
        "Int32" | "CInt" => return Some(MirValKind::Scalar(MirType::Int32)),
        "UInt32" | "CUInt" => return Some(MirValKind::Scalar(MirType::UInt32)),
        "Int16" => return Some(MirValKind::Scalar(MirType::Int16)),
        "UInt16" | "Float16" | "BFloat16" => return Some(MirValKind::Scalar(MirType::UInt16)),
        "Int8" => return Some(MirValKind::Scalar(MirType::Int8)),
        "UInt8" | "Byte" => return Some(MirValKind::Scalar(MirType::UInt8)),
        "Bool" => return Some(MirValKind::Scalar(MirType::Bool)),
        "Float" | "Float64" => return Some(MirValKind::Scalar(MirType::Float)),
        "Float32" => return Some(MirValKind::Scalar(MirType::Float32)),
        "CStr" | "CPtr" | "CCharPtr" | "RawPtr" | "CVoid" => {
            return Some(MirValKind::Scalar(MirType::Int));
        }
        "Text" => return Some(MirValKind::Text),
        "Bytes" => return Some(MirValKind::Bytes),
        "Future" => return Some(MirValKind::Future { inner_ty: None }),
        "Option" | "Result" => {
            return Some(MirValKind::Enum {
                name: s.to_string(),
            });
        }
        "List" => {
            return Some(MirValKind::List {
                elem_ty_name: None,
                flat: ListFlatKind::Prim64,
            });
        }
        _ => {}
    }
    if let Some((head, rest)) = s.split_once('[')
        && let Some(inner) = rest.strip_suffix(']')
    {
        match head {
            "Ptr" | "MutPtr" => return Some(MirValKind::Scalar(MirType::Int)),
            "Future" | "Task" => {
                return Some(MirValKind::Future {
                    inner_ty: Some(inner.trim().to_string()),
                });
            }
            "List" => {
                let elem_s = inner.trim();
                let elem_known = classify_type_name_str(
                    elem_s,
                    alias_bases,
                    records,
                    record_names,
                    enum_names,
                )
                .is_some();
                if elem_known {
                    let flat = classify_list_elem_str(
                        elem_s,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    );
                    return Some(MirValKind::List {
                        elem_ty_name: Some(elem_s.to_string()),
                        flat,
                    });
                }
                return Some(MirValKind::List {
                    elem_ty_name: None,
                    flat: ListFlatKind::Prim64,
                });
            }
            "Option" | "Result" => {
                return Some(MirValKind::Enum {
                    name: head.to_string(),
                });
            }
            "Cell" => {
                let elem_is_rc = classify_type_name_str(
                    inner.trim(),
                    alias_bases,
                    records,
                    record_names,
                    enum_names,
                )
                .is_some_and(|k| k.is_rc());
                return Some(MirValKind::Cell { elem_is_rc });
            }
            "Weak" | "Mutex" | "Channel" | "AtomicInt" | "RwLock" | "CondVar" | "Arena" => {
                return Some(MirValKind::OpaqueRc);
            }
            _ => {
                if let Some(lay) = records.get(s).or_else(|| records.get(head)) {
                    let rname = if records.contains_key(s) {
                        s.to_string()
                    } else {
                        head.to_string()
                    };
                    return Some(MirValKind::Record {
                        name: rname,
                        is_c_struct: lay.c_layout.is_some(),
                    });
                }
                if enum_names.contains(s) || enum_names.contains(head) {
                    return Some(MirValKind::Enum {
                        name: head.to_string(),
                    });
                }
                return Some(MirValKind::AnyRc);
            }
        }
    }
    if let Some(lay) = records.get(s) {
        return Some(MirValKind::Record {
            name: s.to_string(),
            is_c_struct: lay.c_layout.is_some(),
        });
    }
    if enum_names.contains(s) {
        return Some(MirValKind::Enum {
            name: s.to_string(),
        });
    }
    if record_names.contains(s) {
        return Some(MirValKind::Record {
            name: s.to_string(),
            is_c_struct: false,
        });
    }
    if s == "Cell" {
        return Some(MirValKind::Cell { elem_is_rc: false });
    }
    if matches!(
        s,
        "AtomicInt" | "Mutex" | "Channel" | "Weak" | "StringBuf" | "File" | "TcpStream"
            | "TcpListener" | "HttpStream" | "BytesSlice"
    ) {
        return Some(MirValKind::OpaqueRc);
    }
    None
}

/// Complete inferred per-value and per-slot type table for a `MirFunction`.
pub(super) struct MirFnTypeTable {
    pub(super) val_kinds: BTreeMap<MirVal, MirValKind>,
    pub(super) slot_kinds: BTreeMap<String, MirValKind>,
    pub(super) val_type_strs: BTreeMap<MirVal, String>,
    pub(super) slot_type_strs: BTreeMap<String, String>,
    pub(super) const_ints: BTreeMap<MirVal, i64>,
    pub(super) const_texts: BTreeMap<MirVal, String>,
    pub(super) const_floats: BTreeSet<MirVal>,
    pub(super) const_float_vals: BTreeMap<MirVal, f64>,
    pub(super) const_bools: BTreeMap<MirVal, bool>,
    pub(super) const_float_negs: BTreeMap<MirVal, MirVal>,
    pub(super) load_local_names: BTreeMap<MirVal, String>,
    pub(super) block_pred_counts: BTreeMap<u32, usize>,
    pub(super) addr_taken_locals: BTreeMap<String, (u8, bool, bool)>,
    /// Unused block params (e.g. discarded `if c { Text } else { Int }`) forced to `Unit` so
    /// each incoming branch drops its own `FreshOwned` RC temp without calling `rc_dec` on scalars.
    pub(super) mixed_discard_bps: BTreeSet<MirVal>,
}

impl MirFnTypeTable {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn analyze(
        f: &FnDecl,
        mfn: &MirFunction,
        reachable: &[usize],
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, LlvmRecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        enum_variants: &BTreeMap<String, LlvmEnumVariantLayout>,
        fn_metas: &BTreeMap<String, LlvmFnMeta>,
        extern_fns: &BTreeMap<String, ExternFnDecl>,
        dyn_interfaces: &BTreeMap<String, DynInterfaceLayout>,
        vtable_ifaces: &BTreeMap<String, String>,
    ) -> Self {
        let mut tbl = Self {
            val_kinds: BTreeMap::new(),
            slot_kinds: BTreeMap::new(),
            val_type_strs: mfn.val_type_names.clone(),
            slot_type_strs: mfn.local_type_names.clone(),
            const_ints: BTreeMap::new(),
            const_texts: BTreeMap::new(),
            const_floats: BTreeSet::new(),
            const_float_vals: BTreeMap::new(),
            const_bools: BTreeMap::new(),
            const_float_negs: BTreeMap::new(),
            load_local_names: BTreeMap::new(),
            block_pred_counts: BTreeMap::new(),
            addr_taken_locals: BTreeMap::new(),
            mixed_discard_bps: BTreeSet::new(),
        };

        // 1. Seed parameter & known local slot types from `FnDecl` + `MirFunction` metadata.
        for p in &f.params {
            let dn = p.ty.display_name();
            tbl.slot_type_strs.entry(p.name.clone()).or_insert_with(|| dn.clone());
            if let Some(k) = classify_type_name_str(&dn, alias_bases, records, record_names, enum_names) {
                tbl.slot_kinds.insert(p.name.clone(), k);
            }
        }
        for (sname, tname) in &mfn.local_type_names {
            if let Some(k) = classify_type_name_str(tname, alias_bases, records, record_names, enum_names) {
                tbl.slot_kinds.entry(sname.clone()).or_insert(k);
            }
        }
        for (sname, meta) in &mfn.local_stack_arrays {
            tbl.slot_kinds
                .insert(sname.clone(), MirValKind::FixedArray(meta.clone()));
        }
        for (sname, &mty) in &mfn.local_types {
            if mty != MirType::Any && !tbl.slot_kinds.contains_key(sname) {
                let k = if mty == MirType::Text {
                    MirValKind::Text
                } else {
                    MirValKind::Scalar(mty)
                };
                tbl.slot_kinds.insert(sname.clone(), k);
            }
        }

        // 2. Seed `MirVal` kinds from `mfn.val_type_names`, `mfn.val_stack_arrays`, `mfn.val_types`.
        for (&v, tname) in &mfn.val_type_names {
            if let Some(k) = classify_type_name_str(tname, alias_bases, records, record_names, enum_names) {
                tbl.val_kinds.insert(v, k);
            }
        }
        for (&v, meta) in &mfn.val_stack_arrays {
            tbl.val_kinds.insert(v, MirValKind::FixedArray(meta.clone()));
        }
        for (&v, &mty) in &mfn.val_types {
            if mty != MirType::Any && !tbl.val_kinds.contains_key(&v) {
                let k = if mty == MirType::Text {
                    MirValKind::Text
                } else {
                    MirValKind::Scalar(mty)
                };
                tbl.val_kinds.insert(v, k);
            }
        }

        // 3. Collect constants, load-local maps, enum-variant dominance, and block pred counts.
        let mut enum_tag_eq_defs: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, val } => {
                        tbl.const_ints.insert(*dst, *val);
                        tbl.val_kinds.entry(*dst).or_insert(MirValKind::Scalar(MirType::Int));
                    }
                    MirInst::ConstFloat { dst, val } => {
                        tbl.const_floats.insert(*dst);
                        tbl.const_float_vals.insert(*dst, *val);
                        tbl.val_kinds.entry(*dst).or_insert(MirValKind::Scalar(MirType::Float));
                    }
                    MirInst::UnaryOp { dst, op, operand, .. } if op == "Neg" => {
                        if let Some(&iv) = tbl.const_ints.get(operand)
                            && let Some(neg) = iv.checked_neg()
                        {
                            tbl.const_ints.insert(*dst, neg);
                        }
                        if let Some(&fv) = tbl.const_float_vals.get(operand) {
                            tbl.const_float_vals.insert(*dst, -fv);
                        }
                        if tbl.const_floats.contains(operand)
                            || tbl.const_float_negs.contains_key(operand)
                        {
                            tbl.const_float_negs.insert(*dst, *operand);
                        }
                    }
                    MirInst::ConstBool { dst, val } => {
                        tbl.const_bools.insert(*dst, *val);
                        tbl.val_kinds.entry(*dst).or_insert(MirValKind::Scalar(MirType::Bool));
                    }
                    MirInst::ConstText { dst, val } => {
                        tbl.const_texts.insert(*dst, val.clone());
                        tbl.val_kinds.insert(*dst, MirValKind::Text);
                    }
                    MirInst::ConstCStr { dst, .. } => {
                        tbl.val_kinds.insert(*dst, MirValKind::Scalar(MirType::Int));
                    }
                    MirInst::ConstUnit { dst } => {
                        tbl.val_kinds.insert(*dst, MirValKind::Scalar(MirType::Unit));
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        tbl.load_local_names.insert(*dst, name.clone());
                    }
                    MirInst::EnumTagEq {
                        dst,
                        target,
                        variant,
                    } => {
                        enum_tag_eq_defs.insert(*dst, (*target, variant.clone()));
                    }
                    _ => {}
                }
            }
            for (tgt, _) in taut_mir::verify::terminator_edges(&bb.term) {
                *tbl.block_pred_counts.entry(tgt.0).or_insert(0) += 1;
            }
        }

        // Map `(block_id, target_val)` and `(block_id, local_name)` to the narrowed enum variant
        // proved by `EnumTagEq` + `Branch { then_bb }`, propagating through single-pred chains.
        let mut block_enum_variant: BTreeMap<(u32, MirVal), String> = BTreeMap::new();
        let mut block_local_enum_variant: BTreeMap<(u32, String), String> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            if let taut_mir::MirTerminator::Branch { cond, then_bb, .. } = &bb.term
                && let Some((target, variant)) = enum_tag_eq_defs.get(cond)
            {
                block_enum_variant.insert((then_bb.0, *target), variant.clone());
                if let Some(ln) = tbl.load_local_names.get(target) {
                    block_local_enum_variant.insert((then_bb.0, ln.clone()), variant.clone());
                }
            }
        }
        for _ in 0..8 {
            let mut prop = false;
            for &bi in reachable {
                let bb = &mfn.blocks[bi];
                let bid = bb.id.0;
                let cur_vals: Vec<(MirVal, String)> = block_enum_variant
                    .iter()
                    .filter(|&(&(b, _), _)| b == bid)
                    .map(|(&(_, v), s)| (v, s.clone()))
                    .collect();
                let cur_locs: Vec<(String, String)> = block_local_enum_variant
                    .iter()
                    .filter(|&((b, _), _)| *b == bid)
                    .map(|((_, n), s)| (n.clone(), s.clone()))
                    .collect();
                if cur_vals.is_empty() && cur_locs.is_empty() {
                    continue;
                }
                for (tgt, _) in taut_mir::verify::terminator_edges(&bb.term) {
                    if tbl.block_pred_counts.get(&tgt.0).copied().unwrap_or(0) == 1 {
                        for (v, s) in &cur_vals {
                            if !block_enum_variant.contains_key(&(tgt.0, *v)) {
                                block_enum_variant.insert((tgt.0, *v), s.clone());
                                prop = true;
                            }
                        }
                        for (n, s) in &cur_locs {
                            if !block_local_enum_variant.contains_key(&(tgt.0, n.clone())) {
                                block_local_enum_variant.insert((tgt.0, n.clone()), s.clone());
                                prop = true;
                            }
                        }
                    }
                }
            }
            if !prop {
                break;
            }
        }

        // 4. Fixpoint propagation across all instructions, locals, and block parameters.
        let id_to_bb: BTreeMap<u32, usize> = mfn
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id.0, i))
            .collect();

        let fn_ret_dn = f.ret_ty.as_ref().map(|rt| rt.display_name());
        let fn_ret_kind = fn_ret_dn.as_deref().and_then(|dn| {
            classify_type_name_str(dn, alias_bases, records, record_names, enum_names)
        });
        let fn_ret_is_f32 = matches!(fn_ret_kind, Some(MirValKind::Scalar(MirType::Float32)));

        for _ in 0..12 {
            let mut changed = false;
            for &bi in reachable {
                let bb = &mfn.blocks[bi];
                for inst in &bb.insts {
                    changed |= tbl.propagate_inst(
                        bb.id.0,
                        inst,
                        &block_enum_variant,
                        &block_local_enum_variant,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                        enum_variants,
                        fn_metas,
                        extern_fns,
                        dyn_interfaces,
                        vtable_ifaces,
                    );
                }
                if let taut_mir::MirTerminator::Return(Some(rv)) = &bb.term {
                    if fn_ret_is_f32 {
                        changed |= tbl.coerce_const_float_to_f32(*rv);
                    }
                    if let Some(ref rk) = fn_ret_kind {
                        changed |= tbl.upgrade_val_kind(*rv, rk.clone());
                        if let Some(ln) = tbl.load_local_names.get(rv).cloned() {
                            changed |= tbl.upgrade_slot_kind(&ln, rk.clone());
                        }
                    }
                    if let Some(ref dn) = fn_ret_dn {
                        if !tbl.val_type_strs.contains_key(rv) {
                            tbl.val_type_strs.insert(*rv, dn.clone());
                            changed = true;
                        }
                        if let Some(ln) = tbl.load_local_names.get(rv).cloned()
                            && !tbl.slot_type_strs.contains_key(&ln)
                        {
                            tbl.slot_type_strs.insert(ln, dn.clone());
                            changed = true;
                        }
                    }
                }
                for (tgt, args) in taut_mir::verify::terminator_edges(&bb.term) {
                    if let Some(&tidx) = id_to_bb.get(&tgt.0) {
                        for (bp, arg) in mfn.blocks[tidx].params.iter().zip(args.iter()) {
                            if let Some(ak) = tbl.val_kinds.get(arg).cloned() {
                                if tbl.upgrade_val_kind(bp.val, ak) {
                                    changed = true;
                                }
                            }
                            if matches!(
                                tbl.val_kinds.get(&bp.val),
                                Some(MirValKind::Scalar(MirType::Float32))
                            ) {
                                changed |= tbl.coerce_const_float_to_f32(*arg);
                            }
                            if let Some(at) = tbl.val_type_strs.get(arg).cloned() {
                                if !tbl.val_type_strs.contains_key(&bp.val) {
                                    tbl.val_type_strs.insert(bp.val, at);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Identify unused `BlockParam`s (e.g., discarded `if`/`match` merges where branches may
        // mix RC `Text`/`List` with scalar `Int`/`Unit`): force them to `Unit` so each branch
        // drops its own `FreshOwned` temp instead of passing scalars through an RC phi.
        let mut used_vals: BTreeSet<MirVal> = BTreeSet::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                for u in taut_mir::verify::inst_uses(inst) {
                    used_vals.insert(u);
                }
            }
            match &bb.term {
                taut_mir::MirTerminator::Return(Some(v)) => {
                    used_vals.insert(*v);
                }
                taut_mir::MirTerminator::Jump { args, .. } => {
                    for a in args {
                        used_vals.insert(*a);
                    }
                }
                taut_mir::MirTerminator::Branch {
                    cond,
                    then_args,
                    else_args,
                    ..
                } => {
                    used_vals.insert(*cond);
                    for a in then_args.iter().chain(else_args.iter()) {
                        used_vals.insert(*a);
                    }
                }
                _ => {}
            }
        }
        for &bi in reachable {
            for bp in &mfn.blocks[bi].params {
                if !used_vals.contains(&bp.val) {
                    tbl.mixed_discard_bps.insert(bp.val);
                    tbl.val_kinds.insert(bp.val, MirValKind::Scalar(MirType::Unit));
                }
            }
        }

        tbl
    }

    pub(super) fn coerce_const_float_to_f32(&mut self, v: MirVal) -> bool {
        if self.const_floats.contains(&v) {
            if !matches!(
                self.val_kinds.get(&v),
                Some(MirValKind::Scalar(MirType::Float32))
            ) {
                self.val_kinds.insert(v, MirValKind::Scalar(MirType::Float32));
                return true;
            }
            return false;
        }
        if let Some(&inner) = self.const_float_negs.get(&v) {
            let mut ch = self.coerce_const_float_to_f32(inner);
            if !matches!(
                self.val_kinds.get(&v),
                Some(MirValKind::Scalar(MirType::Float32))
            ) {
                self.val_kinds.insert(v, MirValKind::Scalar(MirType::Float32));
                ch = true;
            }
            return ch;
        }
        false
    }

    fn kind_rank(k: &MirValKind) -> u8 {
        match k {
            MirValKind::Scalar(MirType::Any) => 0,
            MirValKind::Scalar(MirType::Int | MirType::Float | MirType::Unit) => 1,
            MirValKind::Scalar(_) => 2,
            MirValKind::AnyRc => 3,
            MirValKind::List {
                elem_ty_name: None,
                flat: ListFlatKind::Prim64,
            }
            | MirValKind::Closure { ret_ty: None }
            | MirValKind::Future { inner_ty: None }
            | MirValKind::Cell { elem_is_rc: false } => 4,
            MirValKind::List {
                elem_ty_name: None, ..
            } => 5,
            MirValKind::FixedArray(_) => 7,
            _ => 6,
        }
    }

    pub(super) fn upgrade_val_kind(&mut self, v: MirVal, cand: MirValKind) -> bool {
        match self.val_kinds.get(&v) {
            None => {
                self.val_kinds.insert(v, cand);
                true
            }
            Some(cur) if cur == &cand => false,
            Some(cur) if Self::kind_rank(&cand) > Self::kind_rank(cur) => {
                self.val_kinds.insert(v, cand);
                true
            }
            _ => false,
        }
    }

    pub(super) fn upgrade_slot_kind(&mut self, name: &str, cand: MirValKind) -> bool {
        match self.slot_kinds.get(name) {
            None => {
                self.slot_kinds.insert(name.to_string(), cand);
                true
            }
            Some(cur) if cur == &cand => false,
            Some(cur) if Self::kind_rank(&cand) > Self::kind_rank(cur) => {
                self.slot_kinds.insert(name.to_string(), cand);
                true
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn is_val_rc(&self, v: MirVal) -> bool {
        self.val_kinds.get(&v).is_some_and(MirValKind::is_rc)
    }

    /// Returns `Some(true)` if `v` is `Float16`, `Some(false)` if `v` is `BFloat16`, or `None`.
    pub(super) fn val_f16_or_bf16(
        &self,
        v: MirVal,
        alias_bases: &BTreeMap<String, TypeExpr>,
    ) -> Option<bool> {
        let ts = self.val_type_strs.get(&v)?;
        match resolve_type_name_str(ts, alias_bases).as_str() {
            "Float16" => Some(true),
            "BFloat16" => Some(false),
            _ => None,
        }
    }

    pub(super) fn is_slot_rc(&self, name: &str) -> bool {
        self.slot_kinds.get(name).is_some_and(MirValKind::is_rc)
    }

    /// Evaluates a MIR SSA value as a compile-time scalar word/bits for immortal `.rodata`
    /// `@.cobj.` list/array globals (`round6_const_rodata`).
    pub(super) fn try_const_scalar_bits(&self, v: MirVal, elem_ty_hint: Option<&str>) -> Option<i64> {
        if matches!(elem_ty_hint, Some("Float16" | "BFloat16")) {
            return None;
        }
        if let Some(&fv) = self.const_float_vals.get(&v) {
            let is_f32 = elem_ty_hint == Some("Float32")
                || matches!(self.val_kinds.get(&v), Some(MirValKind::Scalar(MirType::Float32)));
            if is_f32 {
                return Some((fv as f32).to_bits() as u32 as i64);
            }
            return Some(fv.to_bits() as i64);
        }
        if let Some(&iv) = self.const_ints.get(&v) {
            return Some(match elem_ty_hint {
                Some("Float" | "Float64") => (iv as f64).to_bits() as i64,
                Some("Float32") => (iv as f32).to_bits() as u32 as i64,
                _ => iv,
            });
        }
        if let Some(&bv) = self.const_bools.get(&v) {
            return Some(if bv { 1 } else { 0 });
        }
        None
    }

    /// True if `AllocList { dst, elems }` qualifies for zero-alloc immortal `.rodata` `@.cobj.`.
    pub(super) fn is_const_rodata_list(&self, dst: MirVal, elems: &[MirVal]) -> bool {
        if elems.is_empty() {
            return false;
        }
        match self.val_kinds.get(&dst) {
            Some(MirValKind::List { elem_ty_name, flat }) => {
                if !matches!(
                    flat,
                    ListFlatKind::Prim64 | ListFlatKind::Scalar4 { .. } | ListFlatKind::Scalar2 { .. }
                ) {
                    return false;
                }
                let hint = elem_ty_name.as_deref();
                elems
                    .iter()
                    .all(|&el| self.try_const_scalar_bits(el, hint).is_some())
            }
            _ => false,
        }
    }
}

