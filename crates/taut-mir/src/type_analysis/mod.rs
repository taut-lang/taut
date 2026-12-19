//! Shared Backend-Agnostic Nominal Type & Layout Analysis (`MirFnTypeTable`) over `taut-mir`.
//!
//! Zero AST (`ExprKind` / `Stmt`) and zero backend dependencies: derives exact per-value and
//! per-slot semantic/ABI classifications (`MirValKind`, `MirListFlatKind`), fixed-size stack
//! arrays, constant values, `Float32` literal coercions, and RC eligibility exclusively from
//! `MirFunction` metadata and a zero-allocation [`MirTypeEnv`] metadata hook.

mod calls;
mod prop;

use crate::{MirFunction, MirInst, MirStackArrayMeta, MirTerminator, MirType, MirVal};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::layout::{LayoutEngine, SimdKind};
use taut_syntax::{ParamDecl, Span, TypeExpr};

/// Flat-buffer list element specialization matching `taut_perceus_core.c`.
/// Backends with `MirTypeEnv::enable_flat_lists() == false` (Cranelift JIT) only emit `Prim64`/`RcPtr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirListFlatKind {
    Prim64,
    RcPtr,
    Scalar2 { is_signed: bool },
    Scalar4 { is_signed: bool },
    Simd(SimdKind),
    Pod { record_name: String },
}

impl MirListFlatKind {
    #[inline]
    pub fn is_rc_ptr(&self) -> bool {
        matches!(self, MirListFlatKind::RcPtr)
    }
}

/// High-level semantic/ABI classification of a MIR SSA value or local slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirValKind {
    Scalar(MirType),
    Text,
    Bytes,
    List { elem_ty_name: Option<String>, flat: MirListFlatKind },
    Record { name: String, is_c_struct: bool },
    Enum { name: String },
    Tuple { elem_is_rc: Vec<bool> },
    FixedArray(MirStackArrayMeta),
    Simd(SimdKind),
    Closure { ret_ty: Option<String> },
    DynBox { iface: String },
    Future { inner_ty: Option<String> },
    Cell { elem_is_rc: bool },
    OpaqueRc,
    AnyRc,
}

impl MirValKind {
    #[inline]
    pub fn is_rc(&self) -> bool {
        !matches!(self, MirValKind::Scalar(_) | MirValKind::FixedArray(_))
    }
    #[inline]
    pub fn is_text(&self) -> bool {
        matches!(self, MirValKind::Text)
    }
    #[inline]
    pub fn is_float(&self) -> bool {
        matches!(self, MirValKind::Scalar(MirType::Float))
    }
    #[inline]
    pub fn is_f32(&self) -> bool {
        matches!(self, MirValKind::Scalar(MirType::Float32))
    }
    #[inline]
    pub fn list_elem_is_rc(&self) -> bool {
        matches!(self, MirValKind::List { flat: MirListFlatKind::RcPtr, .. })
    }
}

/// Borrowed function signature metadata returned by [`MirTypeEnv::fn_sig_info`].
#[derive(Debug, Clone, Copy)]
pub struct MirFnSigInfo<'a> {
    pub param_tys: &'a [TypeExpr],
    pub ret_ty: Option<&'a TypeExpr>,
    pub returns_rc: bool,
    pub is_defined_taut_fn: bool,
}

/// Zero-allocation backend metadata interface for [`MirFnTypeTable::analyze`].
pub trait MirTypeEnv {
    fn enable_flat_lists(&self) -> bool;
    fn pointer_width(&self) -> u8 {
        64
    }
    fn alias_base(&self, name: &str) -> Option<&TypeExpr>;
    fn has_record(&self, name: &str) -> bool;
    fn has_enum(&self, name: &str) -> bool;
    fn c_record_size(&self, name: &str) -> Option<usize>;
    fn is_pod_record(&self, name: &str) -> bool;
    fn record_field_ty(&self, record: &str, field: &str) -> Option<&TypeExpr>;
    fn enum_variant_payload_ty(
        &self,
        enum_name: Option<&str>,
        variant: &str,
        index: usize,
    ) -> Option<&TypeExpr>;
    fn unique_enum_payload_ty_name(&self, enum_name: &str, index: usize) -> Option<String>;
    fn fn_sig_info(&self, callee: &str) -> Option<MirFnSigInfo<'_>>;
    fn extern_fn_sig_info(&self, callee: &str) -> Option<(&[ParamDecl], Option<&TypeExpr>)>;
    fn vtable_iface(&self, vtable_sym: &str) -> Option<&str>;
    fn dyn_method_ret(&self, iface: Option<&str>, method: &str) -> Option<(Option<&TypeExpr>, bool)>;
    fn core_syscall_ret(&self, callee: &str) -> Option<(&'static str, bool)>;
}

pub fn simd_kind_by_name(name: &str) -> Option<SimdKind> {
    match name {
        "Float64x4" | "F64x4" => Some(SimdKind::F64x4),
        "Float32x8" | "F32x8" => Some(SimdKind::F32x8),
        "Int64x4" | "I64x4" => Some(SimdKind::I64x4),
        "Float32x4" | "F32x4" => Some(SimdKind::F32x4),
        "Float16x8" | "F16x8" => Some(SimdKind::F16x8),
        "Int32x4" | "I32x4" => Some(SimdKind::I32x4),
        "UInt8x16" | "U8x16" => Some(SimdKind::U8x16),
        _ => None,
    }
}

/// Splits top-level comma-separated generic/tuple arguments respecting nested `[...]` and `(...)`.
pub fn split_top_level_type_args(inner: &str) -> Vec<String> {
    let (mut out, mut depth, mut start) = (Vec::new(), 0usize, 0usize);
    for (i, ch) in inner.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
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

pub fn extract_generic_arg(raw: &str, wrapper: &str, arg_idx: usize) -> Option<String> {
    let trimmed = raw.trim();
    let (open, close) = (trimmed.find('[')?, trimmed.rfind(']')?);
    let head = trimmed[..open].trim().rsplit('.').next().unwrap_or("");
    if head != wrapper || close <= open {
        return None;
    }
    split_top_level_type_args(&trimmed[open + 1..close])
        .into_iter()
        .nth(arg_idx)
        .filter(|s| !s.is_empty())
}

pub fn extract_tuple_elem(raw: &str, idx: usize) -> Option<String> {
    if let Some(s) = extract_generic_arg(raw, "Tuple", idx) {
        return Some(s);
    }
    let inner = raw.trim().strip_prefix('(')?.strip_suffix(')')?;
    if inner.is_empty() {
        return None;
    }
    split_top_level_type_args(inner)
        .into_iter()
        .nth(idx)
        .filter(|s| !s.is_empty())
}

pub fn extract_fn_sig_ty_names(tn: &str) -> Option<(Vec<String>, String)> {
    let t = tn.trim();
    if !(t.starts_with("fn(") || t.starts_with("Fn(")) {
        return None;
    }
    let open = t.find('(')?;
    let (mut depth, mut close_idx) = (0usize, None);
    for (off, ch) in t[open..].char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => {
                depth = depth.saturating_sub(1);
                if ch == ')' && depth == 0 {
                    close_idx = Some(open + off);
                    break;
                }
            }
            _ => {}
        }
    }
    let ci = close_idx?;
    let params = split_top_level_type_args(&t[open + 1..ci]);
    let after = t[ci + 1..].trim();
    let after = after.strip_prefix("->").map(str::trim).unwrap_or(after);
    let (mut eff_cut, mut bdepth) = (after.len(), 0usize);
    for (i, ch) in after.char_indices() {
        match ch {
            '[' | '(' => bdepth += 1,
            ']' | ')' => bdepth = bdepth.saturating_sub(1),
            '/' if bdepth == 0 => {
                eff_cut = i;
                break;
            }
            _ => {}
        }
    }
    let ret = after[..eff_cut].trim();
    let ret_str = if ret.is_empty() || ret == "()" { "Unit".to_string() } else { ret.to_string() };
    Some((params, ret_str))
}

pub fn parse_fn_ret_type_str(s: &str) -> Option<String> {
    extract_fn_sig_ty_names(s).map(|(_, ret)| ret)
}

fn resolve_alias_chain<'a>(raw: &str, lookup: impl Fn(&str) -> Option<&'a TypeExpr>) -> String {
    let mut cur = raw.trim().to_string();
    for _ in 0..16 {
        if let Some((head_raw, rest)) = cur.split_once('[')
            && let Some(inner) = rest.strip_suffix(']')
        {
            let head = head_raw.trim();
            let short = head.rsplit('.').next().unwrap_or(head);
            if matches!(
                short,
                "NonNegative" | "Positive" | "NonZero" | "Finite" | "UnitInterval"
            ) && !inner.trim().is_empty()
            {
                cur = inner.trim().to_string();
                continue;
            }
        }
        let Some(base) = lookup(&cur) else { break };
        let next = base.display_name();
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

pub fn resolve_type_name_str(raw: &str, alias_bases: &BTreeMap<String, TypeExpr>) -> String {
    resolve_alias_chain(raw, |k| alias_bases.get(k))
}

pub fn resolve_type_name_with_env(raw: &str, env: &dyn MirTypeEnv) -> String {
    resolve_alias_chain(raw, |k| env.alias_base(k))
}

pub fn parse_simple_type_expr(raw: &str) -> TypeExpr {
    let s = raw.trim();
    if let Some(inner) = s.strip_prefix('[').and_then(|x| x.strip_suffix(']'))
        && let Some((elem_s, len_s)) = inner.rsplit_once(';')
        && let Ok(len) = len_s.trim().parse::<usize>()
    {
        return TypeExpr::Array {
            elem: Box::new(parse_simple_type_expr(elem_s.trim())),
            len,
            span: Span::default(),
        };
    }
    if let Some((head, rest)) = s.split_once('[')
        && let Some(inner) = rest.strip_suffix(']')
    {
        let args = split_top_level_type_args(inner).into_iter().map(|a| parse_simple_type_expr(&a)).collect();
        return TypeExpr::Named { name: head.trim().to_string(), version: None, args, span: Span::default() };
    }
    TypeExpr::Named { name: s.to_string(), version: None, args: Vec::new(), span: Span::default() }
}

pub fn stack_array_layout<F: Fn(&str) -> Option<(usize, usize)>>(
    meta: &MirStackArrayMeta,
    c_layout_of: F,
    layout_engine: &LayoutEngine,
) -> (usize, usize, usize, bool) {
    let eb = meta.elem_bytes as usize;
    let c_lay = c_layout_of(&meta.elem_ty_name);
    let is_composite = c_lay.is_some() || meta.elem_ty_name.starts_with('[');
    let (stride, align) = if is_composite {
        if let Some((sz, al)) = c_lay {
            (sz.max(eb), al.max(1))
        } else {
            let (sz, al) = layout_engine.size_and_align(&parse_simple_type_expr(&meta.elem_ty_name));
            ((if sz > 0 { sz } else { eb.max(1) }).max(eb), (if al > 0 { al } else { eb.clamp(1, 8) }).max(1))
        }
    } else {
        (eb.max(1), eb.clamp(1, 8))
    };
    (stride, meta.len.saturating_mul(stride), align, is_composite)
}

pub fn parse_fixed_array_str(s: &str, env: &dyn MirTypeEnv) -> Option<MirStackArrayMeta> {
    let (elem_s, len_s) = if let Some(inner) = s.strip_prefix('[').and_then(|x| x.strip_suffix(']')) {
        inner.rsplit_once(';')?
    } else if let Some(inner) = s.strip_prefix("Array[").and_then(|x| x.strip_suffix(']')) {
        inner.rsplit_once(',')?
    } else {
        return None;
    };
    let len: usize = len_s.trim().parse().ok()?;
    if len == 0 && !env.enable_flat_lists() {
        return None;
    }
    let elem_ty_name = resolve_type_name_with_env(elem_s.trim(), env);
    let (elem_mir_ty, elem_bytes, elem_signed) = match elem_ty_name.as_str() {
        "Int8" => (MirType::Int8, 1u8, true),
        "UInt8" | "Byte" => (MirType::UInt8, 1, false),
        "Bool" => (MirType::Bool, 1, false),
        "Int16" => (MirType::Int16, 2, true),
        "UInt16" | "Float16" | "BFloat16" => (MirType::UInt16, 2, false),
        "Int32" | "CInt" => (MirType::Int32, 4, true),
        "UInt32" | "CUInt" => (MirType::UInt32, 4, false),
        "Float32" => (MirType::Float32, 4, false),
        "Int" | "Int64" => (MirType::Int, 8, true),
        "ISize" => if env.pointer_width() == 32 {
            (MirType::Int32, 4, true)
        } else {
            (MirType::Int, 8, true)
        },
        "UInt64" => (MirType::UInt64, 8, false),
        "USize" | "CSize" => if env.pointer_width() == 32 {
            (MirType::UInt32, 4, false)
        } else {
            (MirType::UInt64, 8, false)
        },
        "Float" | "Float64" => (MirType::Float, 8, false),
        o if o.starts_with("Ptr[") || o.starts_with("MutPtr[") || o == "CStr" => (MirType::Int, 8, false),
        o if env.c_record_size(o).is_some() || o.starts_with('[') => {
            let eb = env.c_record_size(o).map(|sz| sz.min(255) as u8).unwrap_or(8);
            (if env.enable_flat_lists() { MirType::Any } else { MirType::Int }, eb, false)
        }
        _ => return None,
    };
    Some(MirStackArrayMeta { elem_ty_name, elem_mir_ty, elem_bytes, elem_signed, len })
}

pub fn classify_list_elem_str(elem_raw: &str, env: &dyn MirTypeEnv) -> MirListFlatKind {
    let elem = resolve_type_name_with_env(elem_raw, env);
    if elem.is_empty() || elem == "Any" {
        return MirListFlatKind::Prim64;
    }
    if env.enable_flat_lists() {
        if let Some(kind) = simd_kind_by_name(&elem) {
            return MirListFlatKind::Simd(kind);
        }
        match elem.as_str() {
            "Int16" => return MirListFlatKind::Scalar2 { is_signed: true },
            "UInt16" | "Float16" | "BFloat16" => return MirListFlatKind::Scalar2 { is_signed: false },
            "Int32" => return MirListFlatKind::Scalar4 { is_signed: true },
            "UInt32" | "Float32" => return MirListFlatKind::Scalar4 { is_signed: false },
            "ISize" if env.pointer_width() == 32 => {
                return MirListFlatKind::Scalar4 { is_signed: true };
            }
            "USize" | "CSize" if env.pointer_width() == 32 => {
                return MirListFlatKind::Scalar4 { is_signed: false };
            }
            "Int" | "Int64" | "ISize" | "UInt64" | "USize" | "Int8" | "UInt8" | "Byte" | "Bool"
            | "Float" | "Float64" | "CStr" | "CPtr" | "CCharPtr" | "RawPtr" | "Unit" => {
                return MirListFlatKind::Prim64;
            }
            _ => {}
        }
        if elem.starts_with("Ptr[") || elem.starts_with("MutPtr[") || elem.starts_with("FnPtr[") {
            return MirListFlatKind::Prim64;
        }
        if env.is_pod_record(&elem) {
            return MirListFlatKind::Pod { record_name: elem };
        }
    }
    if classify_type_name_str(&elem, env).is_some_and(|k| k.is_rc()) {
        MirListFlatKind::RcPtr
    } else {
        MirListFlatKind::Prim64
    }
}

pub(crate) fn flat_kind_from_val_kind(kind: &MirValKind, env: &dyn MirTypeEnv) -> MirListFlatKind {
    if !env.enable_flat_lists() {
        return if kind.is_rc() { MirListFlatKind::RcPtr } else { MirListFlatKind::Prim64 };
    }
    match kind {
        MirValKind::Simd(sk) => MirListFlatKind::Simd(*sk),
        MirValKind::Scalar(MirType::Int16) => MirListFlatKind::Scalar2 { is_signed: true },
        MirValKind::Scalar(MirType::UInt16) => MirListFlatKind::Scalar2 { is_signed: false },
        MirValKind::Scalar(MirType::Int32) => MirListFlatKind::Scalar4 { is_signed: true },
        MirValKind::Scalar(MirType::UInt32 | MirType::Float32) => MirListFlatKind::Scalar4 { is_signed: false },
        MirValKind::Record { name, is_c_struct: false } if env.is_pod_record(name) => {
            MirListFlatKind::Pod { record_name: name.clone() }
        }
        k if k.is_rc() => MirListFlatKind::RcPtr,
        _ => MirListFlatKind::Prim64,
    }
}

pub fn classify_type_name_str(raw: &str, env: &dyn MirTypeEnv) -> Option<MirValKind> {
    let resolved = resolve_type_name_with_env(raw, env);
    let s = resolved.as_str();
    if s.is_empty() || s == "Any" || s == "_" {
        return None;
    }
    if let Some(rest) = s.strip_prefix("dyn ") {
        return Some(MirValKind::DynBox { iface: rest.trim().to_string() });
    }
    if s.starts_with("Fn(") || s.starts_with("fn(") {
        return Some(MirValKind::Closure { ret_ty: parse_fn_ret_type_str(s) });
    }
    if s == "()" || s == "Unit" {
        return Some(MirValKind::Scalar(MirType::Unit));
    }
    if let Some(inner) = s.strip_prefix('(').and_then(|x| x.strip_suffix(')')) {
        let elems = split_top_level_type_args(inner);
        if elems.is_empty() {
            return Some(MirValKind::Scalar(MirType::Unit));
        }
        let elem_is_rc = elems.iter().map(|et| classify_type_name_str(et, env).is_some_and(|k| k.is_rc())).collect();
        return Some(MirValKind::Tuple { elem_is_rc });
    }
    if let Some(meta) = parse_fixed_array_str(s, env) {
        return Some(MirValKind::FixedArray(meta));
    }
    if let Some(kind) = simd_kind_by_name(s) {
        return Some(if env.enable_flat_lists() { MirValKind::Simd(kind) } else { MirValKind::OpaqueRc });
    }
    match s {
        "Int" | "Int64" | "CStr" | "CPtr" | "CCharPtr" | "RawPtr" | "CVoid" => {
            return Some(MirValKind::Scalar(MirType::Int));
        }
        "ISize" => {
            return Some(MirValKind::Scalar(if env.pointer_width() == 32 {
                MirType::Int32
            } else {
                MirType::Int
            }));
        }
        "UInt64" => return Some(MirValKind::Scalar(MirType::UInt64)),
        "USize" | "CSize" => {
            return Some(MirValKind::Scalar(if env.pointer_width() == 32 {
                MirType::UInt32
            } else {
                MirType::UInt64
            }));
        }
        "Int32" | "CInt" => return Some(MirValKind::Scalar(MirType::Int32)),
        "UInt32" | "CUInt" => return Some(MirValKind::Scalar(MirType::UInt32)),
        "Int16" => return Some(MirValKind::Scalar(MirType::Int16)),
        "UInt16" | "Float16" | "BFloat16" => return Some(MirValKind::Scalar(MirType::UInt16)),
        "Int8" => return Some(MirValKind::Scalar(MirType::Int8)),
        "UInt8" | "Byte" => return Some(MirValKind::Scalar(MirType::UInt8)),
        "Bool" => return Some(MirValKind::Scalar(MirType::Bool)),
        "Float" | "Float64" => return Some(MirValKind::Scalar(MirType::Float)),
        "Float32" => return Some(MirValKind::Scalar(MirType::Float32)),
        "Text" => return Some(MirValKind::Text),
        "Bytes" => return Some(MirValKind::Bytes),
        "Future" => return Some(MirValKind::Future { inner_ty: None }),
        "Option" | "Result" => return Some(MirValKind::Enum { name: s.to_string() }),
        "List" => return Some(MirValKind::List { elem_ty_name: None, flat: MirListFlatKind::Prim64 }),
        "Cell" => return Some(MirValKind::Cell { elem_is_rc: false }),
        _ => {}
    }
    if let Some((head_raw, rest)) = s.split_once('[')
        && let Some(inner) = rest.strip_suffix(']')
    {
        let head = head_raw.trim();
        return match head {
            "Ptr" | "MutPtr" | "FnPtr" => Some(MirValKind::Scalar(MirType::Int)),
            "Future" | "Task" => {
                let is = inner.trim();
                Some(MirValKind::Future { inner_ty: (!is.is_empty()).then(|| is.to_string()) })
            }
            "List" => {
                let elem_s = inner.trim();
                if classify_type_name_str(elem_s, env).is_some() {
                    Some(MirValKind::List {
                        elem_ty_name: Some(elem_s.to_string()),
                        flat: classify_list_elem_str(elem_s, env),
                    })
                } else {
                    Some(MirValKind::List { elem_ty_name: None, flat: MirListFlatKind::Prim64 })
                }
            }
            "Option" | "Result" => Some(MirValKind::Enum { name: head.to_string() }),
            "Cell" => Some(MirValKind::Cell {
                elem_is_rc: classify_type_name_str(inner.trim(), env).is_some_and(|k| k.is_rc()),
            }),
            "Weak" | "Mutex" | "Channel" | "AtomicInt" | "RwLock" | "CondVar" | "Arena" => {
                Some(MirValKind::OpaqueRc)
            }
            _ => {
                if env.has_record(s) || env.has_record(head) {
                    let rn = if env.has_record(s) { s } else { head };
                    Some(MirValKind::Record { name: rn.to_string(), is_c_struct: env.c_record_size(rn).is_some() })
                } else if env.has_enum(s) || env.has_enum(head) {
                    let en = if env.has_enum(s) { s } else { head };
                    Some(MirValKind::Enum { name: en.to_string() })
                } else if env.alias_base(head).is_some() {
                    None
                } else {
                    Some(MirValKind::AnyRc)
                }
            }
        };
    }
    if env.has_record(s) {
        return Some(MirValKind::Record { name: s.to_string(), is_c_struct: env.c_record_size(s).is_some() });
    }
    if env.has_enum(s) {
        return Some(MirValKind::Enum { name: s.to_string() });
    }
    if matches!(
        s,
        "AtomicInt" | "Mutex" | "Channel" | "Weak" | "RwLock" | "CondVar" | "Arena" | "StringBuf"
        | "Buf" | "TextBuf" | "File" | "TcpStream" | "TcpListener" | "HttpStream" | "BytesSlice"
        | "ThreadHandle" | "TaskHandle" | "Reactor"
    ) {
        return Some(MirValKind::OpaqueRc);
    }
    None
}

/// Complete inferred per-value and per-slot type table for a [`MirFunction`].
pub struct MirFnTypeTable {
    pub val_kinds: BTreeMap<MirVal, MirValKind>,
    pub slot_kinds: BTreeMap<String, MirValKind>,
    pub val_type_strs: BTreeMap<MirVal, String>,
    pub slot_type_strs: BTreeMap<String, String>,
    pub const_ints: BTreeMap<MirVal, i64>,
    pub const_texts: BTreeMap<MirVal, String>,
    pub const_floats: BTreeSet<MirVal>,
    pub const_float_vals: BTreeMap<MirVal, f64>,
    pub const_bools: BTreeMap<MirVal, bool>,
    pub const_float_negs: BTreeMap<MirVal, MirVal>,
    pub load_local_names: BTreeMap<MirVal, String>,
    pub block_pred_counts: BTreeMap<u32, usize>,
    pub addr_taken_locals: BTreeMap<String, (u8, bool, bool)>,
    pub mixed_discard_bps: BTreeSet<MirVal>,
}

impl MirFnTypeTable {
    pub fn analyze(
        params: &[ParamDecl],
        ret_ty: Option<&TypeExpr>,
        mfn: &MirFunction,
        reachable: &[usize],
        env: &dyn MirTypeEnv,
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

        for p in params {
            let dn = p.ty.display_name();
            tbl.slot_type_strs.entry(p.name.clone()).or_insert_with(|| dn.clone());
            if let Some(k) = classify_type_name_str(&dn, env) {
                tbl.slot_kinds.insert(p.name.clone(), k);
            }
        }
        for (s, t) in &mfn.local_type_names {
            if let Some(k) = classify_type_name_str(t, env) {
                tbl.slot_kinds.entry(s.clone()).or_insert(k);
            }
        }
        for (s, meta) in &mfn.local_stack_arrays {
            tbl.slot_kinds.insert(s.clone(), MirValKind::FixedArray(meta.clone()));
        }
        for (s, &mty) in &mfn.local_types {
            if mty != MirType::Any && !tbl.slot_kinds.contains_key(s) {
                tbl.slot_kinds.insert(s.clone(), mir_type_to_kind(mty));
            }
        }
        for (&v, t) in &mfn.val_type_names {
            if let Some(k) = classify_type_name_str(t, env) {
                tbl.val_kinds.insert(v, k);
            }
        }
        for (&v, meta) in &mfn.val_stack_arrays {
            tbl.val_kinds.insert(v, MirValKind::FixedArray(meta.clone()));
        }
        for (&v, &mty) in &mfn.val_types {
            if mty != MirType::Any && !tbl.val_kinds.contains_key(&v) {
                tbl.val_kinds.insert(v, mir_type_to_kind(mty));
            }
        }

        let mut enum_tag_eq_defs: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for bp in &bb.params {
                if bp.ty != MirType::Any && !tbl.val_kinds.contains_key(&bp.val) {
                    tbl.val_kinds.insert(bp.val, mir_type_to_kind(bp.ty));
                }
            }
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
                        if let Some(&iv) = tbl.const_ints.get(operand) && let Some(neg) = iv.checked_neg() {
                            tbl.const_ints.insert(*dst, neg);
                        }
                        if let Some(&fv) = tbl.const_float_vals.get(operand) {
                            tbl.const_float_vals.insert(*dst, -fv);
                        }
                        if tbl.const_floats.contains(operand) || tbl.const_float_negs.contains_key(operand) {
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
                    MirInst::EnumTagEq { dst, target, variant } => {
                        enum_tag_eq_defs.insert(*dst, (*target, variant.clone()));
                    }
                    _ => {}
                }
            }
            for (tgt, _) in crate::verify::terminator_edges(&bb.term) {
                *tbl.block_pred_counts.entry(tgt.0).or_insert(0) += 1;
            }
        }

        let mut block_enum_variant: BTreeMap<(u32, MirVal), String> = BTreeMap::new();
        let mut block_local_enum_variant: BTreeMap<(u32, String), String> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            if let MirTerminator::Branch { cond, then_bb, .. } = &bb.term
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
                let cur_vals: Vec<_> = block_enum_variant.iter().filter(|&(&(b, _), _)| b == bid).map(|(&(_, v), s)| (v, s.clone())).collect();
                let cur_locs: Vec<_> = block_local_enum_variant.iter().filter(|&((b, _), _)| *b == bid).map(|((_, n), s)| (n.clone(), s.clone())).collect();
                if cur_vals.is_empty() && cur_locs.is_empty() {
                    continue;
                }
                for (tgt, _) in crate::verify::terminator_edges(&bb.term) {
                    if tbl.block_pred_counts.get(&tgt.0).copied().unwrap_or(0) == 1 {
                        for (v, s) in &cur_vals {
                            if block_enum_variant.entry((tgt.0, *v)).or_insert_with(|| { prop = true; s.clone() }).is_empty() {}
                        }
                        for (n, s) in &cur_locs {
                            if block_local_enum_variant.entry((tgt.0, n.clone())).or_insert_with(|| { prop = true; s.clone() }).is_empty() {}
                        }
                    }
                }
            }
            if !prop {
                break;
            }
        }

        let id_to_bb: BTreeMap<u32, usize> = mfn.blocks.iter().enumerate().map(|(i, b)| (b.id.0, i)).collect();
        let fn_ret_dn = ret_ty.map(|rt| rt.display_name());
        let fn_ret_kind = fn_ret_dn.as_deref().and_then(|dn| classify_type_name_str(dn, env));
        let fn_ret_is_f32 = matches!(fn_ret_kind, Some(MirValKind::Scalar(MirType::Float32)));

        for _ in 0..12 {
            let mut changed = false;
            for &bi in reachable {
                let bb = &mfn.blocks[bi];
                for inst in &bb.insts {
                    changed |= tbl.propagate_inst(bb.id.0, inst, &block_enum_variant, &block_local_enum_variant, env);
                }
                if let MirTerminator::Return(Some(rv)) = &bb.term {
                    if fn_ret_is_f32 {
                        changed |= tbl.coerce_const_float_to_f32(*rv);
                    }
                    if let Some(ref rk) = fn_ret_kind {
                        changed |= tbl.upgrade_val_and_slot(*rv, rk.clone());
                    }
                    if let Some(ref dn) = fn_ret_dn {
                        changed |= tbl.set_val_ty_str(*rv, dn.clone());
                        if let Some(ln) = tbl.load_local_names.get(rv).cloned() && !tbl.slot_type_strs.contains_key(&ln) {
                            tbl.slot_type_strs.insert(ln, dn.clone());
                            changed = true;
                        }
                    }
                }
                for (tgt, args) in crate::verify::terminator_edges(&bb.term) {
                    if let Some(&tidx) = id_to_bb.get(&tgt.0) {
                        for (bp, arg) in mfn.blocks[tidx].params.iter().zip(args.iter()) {
                            if let Some(ak) = tbl.val_kinds.get(arg).cloned() {
                                changed |= tbl.upgrade_val_kind(bp.val, ak);
                            }
                            if matches!(tbl.val_kinds.get(&bp.val), Some(MirValKind::Scalar(MirType::Float32))) {
                                changed |= tbl.coerce_const_float_to_f32(*arg);
                            }
                            if let Some(at) = tbl.val_type_strs.get(arg).cloned() {
                                changed |= tbl.set_val_ty_str(bp.val, at);
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut used_vals: BTreeSet<MirVal> = BTreeSet::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                crate::rc_analysis::visit_inst_uses(inst, |u| { used_vals.insert(u); });
            }
            crate::rc_analysis::visit_term_uses(&bb.term, |u| { used_vals.insert(u); });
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

    pub(super) fn set_val_ty_str(&mut self, v: MirVal, ts: String) -> bool {
        if self.val_type_strs.contains_key(&v) {
            false
        } else {
            self.val_type_strs.insert(v, ts);
            true
        }
    }

    pub(super) fn set_val_ty_and_kind(&mut self, v: MirVal, ts: String, env: &dyn MirTypeEnv) -> bool {
        let mut ch = self.set_val_ty_str(v, ts.clone());
        if let Some(k) = classify_type_name_str(&ts, env) {
            ch |= self.upgrade_val_kind(v, k);
        }
        ch
    }

    pub(super) fn upgrade_val_and_slot(&mut self, v: MirVal, cand: MirValKind) -> bool {
        let mut ch = self.upgrade_val_kind(v, cand.clone());
        if let Some(ln) = self.load_local_names.get(&v).cloned() {
            ch |= self.upgrade_slot_kind(&ln, cand);
        }
        ch
    }

    pub fn coerce_const_float_to_f32(&mut self, v: MirVal) -> bool {
        let mut ch = if let Some(&inner) = self.const_float_negs.get(&v) {
            self.coerce_const_float_to_f32(inner)
        } else if !self.const_floats.contains(&v) {
            return false;
        } else {
            false
        };
        if !matches!(self.val_kinds.get(&v), Some(MirValKind::Scalar(MirType::Float32))) {
            self.val_kinds.insert(v, MirValKind::Scalar(MirType::Float32));
            ch = true;
        }
        if self.val_type_strs.get(&v).map(String::as_str) == Some("Float") {
            self.val_type_strs.insert(v, "Float32".to_string());
            ch = true;
        }
        ch
    }

    fn kind_rank(k: &MirValKind) -> u8 {
        match k {
            MirValKind::Scalar(MirType::Any) => 0,
            MirValKind::Scalar(MirType::Int | MirType::Float | MirType::Unit) => 1,
            MirValKind::Scalar(_) => 2,
            MirValKind::AnyRc => 3,
            MirValKind::List { elem_ty_name: None, flat: MirListFlatKind::Prim64 }
            | MirValKind::Closure { ret_ty: None }
            | MirValKind::Future { inner_ty: None }
            | MirValKind::Cell { elem_is_rc: false } => 4,
            MirValKind::List { elem_ty_name: None, .. } => 5,
            MirValKind::FixedArray(_) => 7,
            _ => 6,
        }
    }

    fn upgrade_kind_in<K: Ord>(map: &mut BTreeMap<K, MirValKind>, key: K, cand: MirValKind) -> bool {
        match map.get(&key) {
            None => {
                map.insert(key, cand);
                true
            }
            Some(cur) if cur == &cand => false,
            Some(cur) if Self::kind_rank(&cand) > Self::kind_rank(cur) => {
                map.insert(key, cand);
                true
            }
            _ => false,
        }
    }

    pub fn upgrade_val_kind(&mut self, v: MirVal, cand: MirValKind) -> bool {
        Self::upgrade_kind_in(&mut self.val_kinds, v, cand)
    }

    pub fn upgrade_slot_kind(&mut self, name: &str, cand: MirValKind) -> bool {
        Self::upgrade_kind_in(&mut self.slot_kinds, name.to_string(), cand)
    }

    #[inline]
    pub fn is_val_rc(&self, v: MirVal) -> bool {
        self.val_kinds.get(&v).is_some_and(MirValKind::is_rc)
    }

    #[inline]
    pub fn is_slot_rc(&self, name: &str) -> bool {
        self.slot_kinds.get(name).is_some_and(MirValKind::is_rc)
    }

    fn f16_or_bf16_str(resolved: &str) -> Option<bool> {
        match resolved {
            "Float16" => Some(true),
            "BFloat16" => Some(false),
            _ => None,
        }
    }

    pub fn val_f16_or_bf16(&self, v: MirVal, alias_bases: &BTreeMap<String, TypeExpr>) -> Option<bool> {
        Self::f16_or_bf16_str(&resolve_type_name_str(self.val_type_strs.get(&v)?, alias_bases))
    }

    pub fn val_f16_or_bf16_env(&self, v: MirVal, env: &dyn MirTypeEnv) -> Option<bool> {
        Self::f16_or_bf16_str(&resolve_type_name_with_env(self.val_type_strs.get(&v)?, env))
    }

    pub fn try_const_scalar_bits(&self, v: MirVal, elem_ty_hint: Option<&str>) -> Option<i64> {
        if matches!(elem_ty_hint, Some("Float16" | "BFloat16")) {
            return None;
        }
        if let Some(&fv) = self.const_float_vals.get(&v) {
            let is_f32 = elem_ty_hint == Some("Float32")
                || matches!(self.val_kinds.get(&v), Some(MirValKind::Scalar(MirType::Float32)));
            return Some(if is_f32 { (fv as f32).to_bits() as u32 as i64 } else { fv.to_bits() as i64 });
        }
        if let Some(&iv) = self.const_ints.get(&v) {
            return Some(match elem_ty_hint {
                Some("Float" | "Float64") => (iv as f64).to_bits() as i64,
                Some("Float32") => (iv as f32).to_bits() as u32 as i64,
                _ => iv,
            });
        }
        self.const_bools.get(&v).map(|&bv| if bv { 1 } else { 0 })
    }

    pub fn is_const_rodata_list(&self, dst: MirVal, elems: &[MirVal]) -> bool {
        if elems.is_empty() {
            return false;
        }
        match self.val_kinds.get(&dst) {
            Some(MirValKind::List { elem_ty_name, flat })
                if matches!(
                    flat,
                    MirListFlatKind::Prim64 | MirListFlatKind::Scalar4 { .. } | MirListFlatKind::Scalar2 { .. }
                ) =>
            {
                let hint = elem_ty_name.as_deref();
                elems.iter().all(|&el| self.try_const_scalar_bits(el, hint).is_some())
            }
            _ => false,
        }
    }
}

#[inline]
pub(crate) fn mir_type_to_kind(mty: MirType) -> MirValKind {
    if mty == MirType::Text { MirValKind::Text } else { MirValKind::Scalar(mty) }
}
