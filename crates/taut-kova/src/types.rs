//! Pure-Rust `taut-mir` -> Kova KIR v0.1 Lowering Pass.
//!
//! Maps Taut's verified Block-Parameter SSA MIR directly to Kova's canonical `.kir` format:
//! - Preserves formal overflow proofs (`proved_no_overflow` -> `add.nsw.i64` vs `add.ovf.i64`)
//! - Supports `Int`, `Bool`, IEEE-754 `Float` (`f64`), static `.rodata` `Text`, arbitrary `>8` args
//! - Supports zero-heap stack-allocated POD `Record`, `Tuple`, `Enum` & `inout` parameters
//! - Automatically promotes directly-returned user calls with matching signatures to `tailcall`
//! - Lowers `__mir_assert` to conditional `br` -> `trap 1`
//! - Lowers scalar/float/text `print` intrinsics to universal Ring 1 `extern fn @kova_rt_*`
//! - Fails closed cleanly on constructs outside Kova's zero-GC stack/scalar core (e.g. heap `List`)

use super::prep::KovaProgramMeta;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};

#[derive(Debug, Clone)]
pub struct KirEmitOptions {
    pub module_name: String,
    pub checked_overflow: bool,
    /// When true, renames `fn main` to `@taut_main` so a host entry stub can invoke it.
    pub rename_main_for_c_entry: bool,
    /// Optional root functions for reachability pruning (e.g. `vec!["main"]`); `None` emits all.
    pub root_fns: Option<Vec<String>>,
    /// Optional AST metadata (per-record layouts, user `extern "C"` signatures).
    pub meta: Option<KovaProgramMeta>,
}

impl Default for KirEmitOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            checked_overflow: true,
            rename_main_for_c_entry: false,
            root_fns: None,
            meta: None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct KirModuleOutput {
    pub kir_text: String,
    pub entry_fn: Option<String>,
    pub entry_returns_unit: bool,
    pub entry_returns_bool: bool,
    pub entry_returns_float: bool,
    pub has_rodata: bool,
    pub uses_taut_rt: bool,
    pub emitted_fns: Vec<String>,
    pub extern_fns: Vec<String>,
    pub nsw_ops: usize,
    pub ovf_ops: usize,
    pub tailcalls: usize,
    pub switches: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum KirScalar {
    I64,
    I1,
    F64,
    Ptr,
}

impl KirScalar {
    pub(crate) fn kir_name(self) -> &'static str {
        match self {
            KirScalar::I64 => "i64",
            KirScalar::I1 => "i1",
            KirScalar::F64 => "f64",
            KirScalar::Ptr => "ptr<as0>",
        }
    }

    pub(crate) fn align(self) -> usize {
        match self {
            KirScalar::I64 | KirScalar::F64 | KirScalar::Ptr => 8,
            KirScalar::I1 => 1,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum KirRet {
    Void,
    Scalar(KirScalar),
}

pub(crate) fn sanitize_kir_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for (i, ch) in name.chars().enumerate() {
        let ok = ch.is_ascii_alphanumeric() || ch == '_' || (i > 0 && ch == '.');
        if ok {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("fn_{}", out)
    } else {
        out
    }
}

/// Canonical KIR/C-ABI symbol name for a Taut function (aligned with `llvm_aot`):
/// - `main` -> `taut_main` (when `rename_main_for_c_entry`) or `main`
/// - `@ffi.export` / `@ffi.export("sym")` -> exact unprefixed export symbol
/// - All other Taut functions -> `taut_fn_<sanitized>` (prevents colliding with libc `memcpy`/`free`!)
pub(crate) fn kir_fn_symbol_name(
    fn_name: &str,
    rename_main_for_c_entry: bool,
    meta: Option<&KovaProgramMeta>,
) -> String {
    if fn_name == "main" {
        if rename_main_for_c_entry {
            "taut_main".to_string()
        } else {
            "main".to_string()
        }
    } else if let Some(export_sym) = meta.and_then(|m| m.ffi_exports.get(fn_name)) {
        sanitize_kir_ident(export_sym)
    } else {
        format!("taut_fn_{}", sanitize_kir_ident(fn_name))
    }
}

/// Maps a nominal scalar/pointer type name (`Ptr[UInt8]`, `MutPtr[Int32]`, `Float32`, ...)
/// to the width suffix used by `kova_taut_ptr_read_*` / `kova_taut_ptr_write_*`.
pub(crate) fn ptr_pointee_read_suffix(ty_name: &str) -> Option<&'static str> {
    let trimmed = ty_name.trim();
    let inner = trimmed
        .strip_prefix("Ptr[")
        .or_else(|| trimmed.strip_prefix("MutPtr["))
        .and_then(|s| s.strip_suffix(']'))
        .map(str::trim)?;
    scalar_ty_name_to_read_suffix(inner)
}

pub(crate) fn scalar_ty_name_to_read_suffix(ty_name: &str) -> Option<&'static str> {
    let short = ty_name.trim().rsplit('.').next().unwrap_or(ty_name.trim());
    match short {
        "UInt8" | "CChar" | "CUChar" => Some("u8"),
        "Int8" | "CSChar" => Some("i8"),
        "UInt16" | "CUShort" => Some("u16"),
        "Int16" | "CShort" => Some("i16"),
        "UInt32" | "CUInt" => Some("u32"),
        "Int32" | "CInt" => Some("i32"),
        "Int" | "Int64" | "UInt64" | "ISize" | "USize" | "CLong" | "CULong" | "CLongLong"
        | "CULongLong" => Some("i64"),
        "Float32" => Some("f32"),
        "Float" | "Float64" => Some("f64"),
        "Bool" => Some("bool"),
        s if s.starts_with("Ptr[") || s.starts_with("MutPtr[") => Some("i64"),
        _ => None,
    }
}

pub(crate) fn read_suffix_to_write_suffix(read_suf: &str) -> &'static str {
    match read_suf {
        "u8" | "i8" | "bool" => "i8",
        "u16" | "i16" => "i16",
        "u32" | "i32" => "i32",
        "f32" => "f32",
        "f64" => "f64",
        _ => "i64",
    }
}

pub(crate) fn escape_kir_bytes(raw: &[u8]) -> String {
    let mut out = String::with_capacity(raw.len() + 16);
    for &b in raw {
        match b {
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x20..=0x7e => out.push(b as char),
            _ => {
                let _ = write!(out, "\\x{:02x}", b);
            }
        }
    }
    out
}

pub(crate) fn mir_ty_to_kir_scalar(ty: MirType) -> KirScalar {
    if ty.is_int_like() {
        return KirScalar::I64;
    }
    if ty.is_float_like() {
        return KirScalar::F64;
    }
    match ty {
        MirType::Unit => KirScalar::I64,
        MirType::Bool => KirScalar::I1,
        MirType::Text | MirType::Any => KirScalar::Ptr,
        _ => KirScalar::I64,
    }
}

pub(crate) fn mir_ty_to_kir_ret(ty: MirType) -> KirRet {
    match ty {
        MirType::Unit => KirRet::Void,
        other => KirRet::Scalar(mir_ty_to_kir_scalar(other)),
    }
}

pub(crate) fn strip_type_generics(raw: &str) -> String {
    let trimmed = raw.trim();
    let no_dyn = trimmed.strip_prefix("dyn ").unwrap_or(trimmed).trim();
    let base = no_dyn.split('[').next().unwrap_or(no_dyn).trim();
    base.rsplit('.').next().unwrap_or(base).to_string()
}

pub(crate) fn ty_name_to_kir_scalar(raw: &str) -> KirScalar {
    match strip_type_generics(raw).as_str() {
        "Bool" => KirScalar::I1,
        "Float" | "Float32" | "Float64" => KirScalar::F64,
        "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32" | "UInt64"
        | "NonNegative" | "NonZero" | "Positive" | "Unit" => KirScalar::I64,
        _ => KirScalar::Ptr,
    }
}

pub(crate) fn ty_name_to_kir_ret(raw: Option<&str>) -> KirRet {
    match raw {
        None => KirRet::Void,
        Some(s) if strip_type_generics(s) == "Unit" => KirRet::Void,
        Some(s) => KirRet::Scalar(ty_name_to_kir_scalar(s)),
    }
}

pub(crate) fn ty_specificity(s: &str) -> u8 {
    let t = s.trim();
    if t.is_empty() || t == "Any" {
        return 0;
    }
    if matches!(t, "List" | "Tuple" | "Option" | "Result") {
        return 1;
    }
    if t.contains('[') {
        if t.matches('[').count() >= 2 {
            4
        } else {
            3
        }
    } else {
        2
    }
}

pub(crate) fn merge_ty_name<K: Ord>(map: &mut BTreeMap<K, String>, key: K, candidate: &str) {
    let cand = candidate.trim();
    let cand_spec = ty_specificity(cand);
    if cand_spec == 0 {
        return;
    }
    let cur_spec = map.get(&key).map(|s| ty_specificity(s)).unwrap_or(0);
    if cand_spec > cur_spec {
        map.insert(key, cand.to_string());
    }
}

pub(crate) fn extract_generic_arg(raw: &str, wrapper: &str, arg_idx: usize) -> Option<String> {
    let trimmed = raw.trim();
    let open = trimmed.find('[')?;
    let close = trimmed.rfind(']')?;
    let head = trimmed[..open].trim().rsplit('.').next().unwrap_or("");
    if head != wrapper || close <= open {
        return None;
    }
    let inner = &trimmed[open + 1..close];
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(inner[start..i].trim().to_string());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(inner[start..].trim().to_string());
    parts.get(arg_idx).cloned().filter(|s| !s.is_empty())
}

pub(crate) fn extract_tuple_elem(raw: &str, idx: usize) -> Option<String> {
    if let Some(s) = extract_generic_arg(raw, "Tuple", idx) {
        return Some(s);
    }
    let trimmed = raw.trim();
    if trimmed.starts_with('(') && trimmed.ends_with(')') && trimmed.len() > 2 {
        let inner = &trimmed[1..trimmed.len() - 1];
        let mut parts = Vec::new();
        let mut depth = 0usize;
        let mut start = 0usize;
        for (i, ch) in inner.char_indices() {
            match ch {
                '[' | '(' => depth += 1,
                ']' | ')' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    parts.push(inner[start..i].trim().to_string());
                    start = i + 1;
                }
                _ => {}
            }
        }
        parts.push(inner[start..].trim().to_string());
        return parts.get(idx).cloned().filter(|s| !s.is_empty());
    }
    None
}

#[derive(Debug, Clone)]
pub(crate) struct FnSig {
    pub(crate) kir_name: String,
    pub(crate) params: Vec<KirScalar>,
    pub(crate) param_ty_names: Vec<String>,
    pub(crate) inout_indices: BTreeSet<usize>,
    pub(crate) ret: KirRet,
    pub(crate) ret_ty_name: String,
    pub(crate) is_pure_readonly: bool,
    /// Per-parameter bitmask: bit `i` is set iff non-`inout` pointer param `i` is provably
    /// never mutated, stored into any heap/inout slot, passed to an escaping arg, or returned.
    pub(crate) non_escaping_ro_param_mask: u64,
}

impl FnSig {
    #[inline]
    pub(crate) fn param_is_non_escaping_ro(&self, idx: usize) -> bool {
        idx < 64 && ((self.non_escaping_ro_param_mask >> idx) & 1) != 0
    }
}

/// Returns `Some(word_count)` if `ty_name` is `List[PodRec]` where `PodRec` is an all-scalar
/// non-FFI record eligible for contiguous unboxed `TAG_LIST_FLAT_POD` storage.
pub(crate) fn flat_pod_list_words(
    ty_name: Option<&str>,
    meta: Option<&KovaProgramMeta>,
) -> Option<usize> {
    let tn = ty_name?;
    let elem = extract_generic_arg(tn, "List", 0)?;
    let short = strip_type_generics(&elem);
    meta.and_then(|m| {
        m.flat_pod_records
            .get(&elem)
            .or_else(|| m.flat_pod_records.get(&short))
            .copied()
    })
}

/// Compact layout metadata for 1-, 2-, and 4-byte flat scalar lists (`TAG_BYTES=10`,
/// `TAG_LIST_FLAT_2=20`, `TAG_LIST_FLAT_4=19`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct FlatScalarSpec {
    pub(crate) elem_bytes: u8,
    pub(crate) shift: u8,
    pub(crate) cap_shift: u8,
    pub(crate) is_signed: bool,
    pub(crate) kir_ty: &'static str,
    pub(crate) align: u8,
    pub(crate) key: &'static str, // "u8", "i16", "i32"
}

impl FlatScalarSpec {
    pub(crate) fn rt_list_new(self) -> &'static str {
        match self.key {
            "u8" => "kova_taut_flat_u8_list_new",
            "i16" => "kova_taut_flat_i16_list_new",
            _ => "kova_taut_flat_i32_list_new",
        }
    }

    pub(crate) fn rt_filled(self) -> &'static str {
        match self.key {
            "u8" => "kova_taut_flat_u8_filled",
            "i16" => "kova_taut_flat_i16_filled",
            _ => "kova_taut_flat_i32_filled",
        }
    }

    pub(crate) fn mk_push(self, uniq: bool) -> &'static str {
        match (self.key, uniq) {
            ("u8", false) => "__kova_mk_flat_u8_push",
            ("u8", true) => "__kova_mk_flat_u8_push_uniq",
            ("i16", false) => "__kova_mk_flat_i16_push",
            ("i16", true) => "__kova_mk_flat_i16_push_uniq",
            (_, false) => "__kova_mk_flat_i32_push",
            (_, true) => "__kova_mk_flat_i32_push_uniq",
        }
    }

    pub(crate) fn cold_push(self) -> &'static str {
        match self.key {
            "u8" => "__kova_cold_flat_u8_push",
            "i16" => "__kova_cold_flat_i16_push",
            _ => "__kova_cold_flat_i32_push",
        }
    }

    pub(crate) fn cold_set(self) -> &'static str {
        match self.key {
            "u8" => "__kova_cold_flat_u8_set",
            "i16" => "__kova_cold_flat_i16_set",
            _ => "__kova_cold_flat_i32_set",
        }
    }
}

/// Returns `Some(FlatScalarSpec)` for `List[Int8|UInt8|Int16|UInt16|Int32|UInt32]` when that
/// compact packed scalar list representation passed module-wide fail-closed eligibility analysis.
pub(crate) fn flat_scalar_list_if_enabled(
    ty_name: Option<&str>,
    flat_scalar_enabled: &BTreeSet<String>,
) -> Option<FlatScalarSpec> {
    let tn = ty_name?;
    let elem = extract_generic_arg(tn, "List", 0)?;
    if !flat_scalar_enabled.contains(&elem) {
        return None;
    }
    match elem.as_str() {
        "Int8" => Some(FlatScalarSpec {
            elem_bytes: 1,
            shift: 0,
            cap_shift: 3,
            is_signed: true,
            kir_ty: "i8",
            align: 1,
            key: "u8",
        }),
        "UInt8" => Some(FlatScalarSpec {
            elem_bytes: 1,
            shift: 0,
            cap_shift: 3,
            is_signed: false,
            kir_ty: "i8",
            align: 1,
            key: "u8",
        }),
        "Int16" => Some(FlatScalarSpec {
            elem_bytes: 2,
            shift: 1,
            cap_shift: 2,
            is_signed: true,
            kir_ty: "i16",
            align: 2,
            key: "i16",
        }),
        "UInt16" => Some(FlatScalarSpec {
            elem_bytes: 2,
            shift: 1,
            cap_shift: 2,
            is_signed: false,
            kir_ty: "i16",
            align: 2,
            key: "i16",
        }),
        "Int32" => Some(FlatScalarSpec {
            elem_bytes: 4,
            shift: 2,
            cap_shift: 1,
            is_signed: true,
            kir_ty: "i32",
            align: 4,
            key: "i32",
        }),
        "UInt32" => Some(FlatScalarSpec {
            elem_bytes: 4,
            shift: 2,
            cap_shift: 1,
            is_signed: false,
            kir_ty: "i32",
            align: 4,
            key: "i32",
        }),
        _ => None,
    }
}

/// Returns `true` if `ty_name` is statically known to be a `List[...]` (tag 4 / tag 19 / tag 21, never `Bytes` or `Text`).
pub(crate) fn is_known_list_ty_name(ty_name: Option<&str>) -> bool {
    let Some(tn) = ty_name else {
        return false;
    };
    let head = strip_type_generics(tn);
    head == "List"
}

/// Returns `true` if `ty_name` is statically known to be `Bytes` or `Text` (1-byte element indexing at `+40 + idx`).
pub(crate) fn is_known_byte_seq_ty_name(ty_name: Option<&str>) -> bool {
    let Some(tn) = ty_name else {
        return false;
    };
    let head = strip_type_generics(tn);
    matches!(head.as_str(), "Bytes" | "Text" | "String")
}

#[derive(Debug, Default)]
pub(crate) struct LayoutTables {
    /// Per-record ordered field definitions (`record_name -> [(field_name, field_type_name)]`).
    pub(crate) record_fields: BTreeMap<String, Vec<(String, String)>>,
    /// Fallback field name -> deterministic 8-byte slot index (when receiver record type is unknown).
    pub(crate) field_index: BTreeMap<String, usize>,
    /// Variant name -> deterministic integer tag (0, 1, 2, ...).
    pub(crate) variant_tag: BTreeMap<String, i64>,
    /// `@ffi.repr(<IntTy>)` unit enums and integer scalar `type` aliases (lowered as `i64`).
    pub(crate) int_scalar_types: BTreeSet<String>,
}

impl LayoutTables {
    pub(crate) fn scalar_for_type_name(&self, raw: &str) -> KirScalar {
        let base = strip_type_generics(raw);
        if self.int_scalar_types.contains(&base) || self.int_scalar_types.contains(raw.trim()) {
            KirScalar::I64
        } else {
            ty_name_to_kir_scalar(raw)
        }
    }

    pub(crate) fn collect(funcs: &[&MirFunction], meta: Option<&KovaProgramMeta>) -> Self {
        let mut tables = Self::default();
        // Canonical built-in Option tags (`None` = 0, `Some` = 1) so C runtime bridges
        // (`kova_taut_chan_recv`, `kova_taut_chan_try_recv`) match Kova's enum box layout.
        tables.variant_tag.insert("None".to_string(), 0);
        tables.variant_tag.insert("Option.None".to_string(), 0);
        tables.variant_tag.insert("Some".to_string(), 1);
        tables.variant_tag.insert("Option.Some".to_string(), 1);
        if let Some(m) = meta {
            for (rname, fields) in &m.record_fields {
                tables.record_fields.insert(rname.clone(), fields.clone());
            }
            for tname in &m.int_scalar_types {
                tables.int_scalar_types.insert(tname.clone());
            }
        }
        for f in funcs {
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocRecord { record, fields, .. } => {
                            let entry = tables.record_fields.entry(record.clone()).or_default();
                            for (fname, _) in fields {
                                if !entry.iter().any(|(n, _)| n == fname) {
                                    entry.push((fname.clone(), String::new()));
                                }
                            }
                        }
                        MirInst::AllocEnum { variant, .. } | MirInst::EnumTagEq { variant, .. } => {
                            if !tables.variant_tag.contains_key(variant) {
                                let next = tables
                                    .variant_tag
                                    .values()
                                    .copied()
                                    .max()
                                    .map(|m| m + 1)
                                    .unwrap_or(0);
                                tables.variant_tag.insert(variant.clone(), next);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        // Populate fallback global field index map (used only when record type is unknown)
        for fields in tables.record_fields.values() {
            for (idx, (fname, _)) in fields.iter().enumerate() {
                tables.field_index.entry(fname.clone()).or_insert(idx);
            }
        }
        tables
    }

    pub(crate) fn field_slot_checked(
        &mut self,
        fn_name: &str,
        rec_name: Option<&str>,
        field: &str,
    ) -> Result<usize, String> {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                    return Ok(pos);
                }
            }
        }
        // Fail-closed gate: if multiple records define `field` at DIFFERENT offsets, refuse to guess!
        let mut candidates: Vec<(&str, usize)> = Vec::new();
        for (rname, fields) in &self.record_fields {
            if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                candidates.push((rname.as_str(), pos));
            }
        }
        if !candidates.is_empty() {
            let first_idx = candidates[0].1;
            if candidates.iter().all(|(_, idx)| *idx == first_idx) {
                return Ok(first_idx);
            }
            return Err(format!(
                "Kova backend: ambiguous field `.{}` in `{}` (inferred receiver `{:?}`, disagreeing records {:?})",
                field, fn_name, rec_name, candidates
            ));
        }
        Ok(self.field_slot(field))
    }

    pub(crate) fn field_slot_for(&mut self, rec_name: Option<&str>, field: &str) -> usize {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                    return pos;
                }
            }
        }
        let mut unique_idx: Option<usize> = None;
        let mut count = 0usize;
        for fields in self.record_fields.values() {
            if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                unique_idx = Some(pos);
                count += 1;
            }
        }
        if count == 1 {
            if let Some(idx) = unique_idx {
                return idx;
            }
        }
        self.field_slot(field)
    }

    pub(crate) fn record_word_count(&mut self, rec_name: &str, fields: &[(String, MirVal)]) -> usize {
        let clean = strip_type_generics(rec_name);
        let decl_len = self.record_fields.get(&clean).map(|v| v.len()).unwrap_or(0);
        let max_slot = fields
            .iter()
            .map(|(fname, _)| self.field_slot_for(Some(&clean), fname) + 1)
            .max()
            .unwrap_or(1);
        decl_len.max(max_slot).max(1)
    }

    pub(crate) fn field_type_name(&self, rec_name: Option<&str>, field: &str) -> Option<String> {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some((_, ty)) = fields.iter().find(|(n, _)| n == field) {
                    if !ty.is_empty() {
                        return Some(ty.clone());
                    }
                }
            }
        }
        None
    }

    /// Returns `true` when `ty_name` is a known heap-allocated record (not an unboxed scalar
    /// record and not a built-in container/scalar type).
    pub(crate) fn is_known_heap_record(
        &self,
        ty_name: Option<&str>,
        unboxed_scalar_records: &BTreeSet<String>,
    ) -> bool {
        let Some(rn) = ty_name else {
            return false;
        };
        let clean = strip_type_generics(rn);
        if matches!(
            clean.as_str(),
            "" | "Any"
                | "Int"
                | "Int8"
                | "Int16"
                | "Int32"
                | "Int64"
                | "UInt8"
                | "UInt16"
                | "UInt32"
                | "UInt64"
                | "ISize"
                | "USize"
                | "Byte"
                | "Bool"
                | "Float"
                | "Float32"
                | "Float64"
                | "Text"
                | "String"
                | "Unit"
                | "Bytes"
                | "List"
                | "Array"
                | "Tuple"
                | "Option"
                | "Result"
        ) {
            return false;
        }
        if unboxed_scalar_records.contains(&clean) || unboxed_scalar_records.contains(rn.trim()) {
            return false;
        }
        self.record_fields.contains_key(&clean)
    }

    /// Returns `(nwords, field_type_names_by_slot)` for MVS cloning of a heap record.
    /// Resolves by exact `rec_name` first; falls back to `hint_field` ONLY when unambiguous.
    pub(crate) fn record_layout_for_clone(
        &self,
        rec_name: Option<&str>,
        hint_field: Option<&str>,
    ) -> Option<(usize, Vec<String>)> {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                let nwords = fields.len().max(1);
                let tys = fields.iter().map(|(_, ty)| ty.clone()).collect();
                return Some((nwords, tys));
            }
        }
        if let Some(hf) = hint_field {
            let mut matches: Vec<&Vec<(String, String)>> = Vec::new();
            for fields in self.record_fields.values() {
                if fields.iter().any(|(n, _)| n == hf) {
                    matches.push(fields);
                }
            }
            if matches.len() == 1 {
                let fields = matches[0];
                return Some((
                    fields.len().max(1),
                    fields.iter().map(|(_, ty)| ty.clone()).collect(),
                ));
            }
            if matches.len() > 1 {
                let first = matches[0];
                if matches.iter().all(|m| {
                    m.len() == first.len()
                        && m.iter()
                            .zip(first.iter())
                            .all(|((_, t1), (_, t2))| t1 == t2)
                }) {
                    return Some((
                        first.len().max(1),
                        first.iter().map(|(_, ty)| ty.clone()).collect(),
                    ));
                }
            }
        }
        None
    }

    pub(crate) fn field_slot(&mut self, field: &str) -> usize {
        if let Some(&idx) = self.field_index.get(field) {
            return idx;
        }
        let next = self.field_index.len();
        self.field_index.insert(field.to_string(), next);
        next
    }

    pub(crate) fn tag_for(&mut self, variant: &str) -> i64 {
        if let Some(&t) = self.variant_tag.get(variant) {
            return t;
        }
        let next = self.variant_tag.len() as i64;
        self.variant_tag.insert(variant.to_string(), next);
        next
    }
}

pub(crate) fn resolve_method_sig<'a>(
    sigs: &'a BTreeMap<String, FnSig>,
    recv_ty: Option<&str>,
    method: &str,
) -> Option<&'a FnSig> {
    if let Some(rt) = recv_ty {
        let clean = strip_type_generics(rt);
        let exact = format!("__m__{}__{}", clean, method);
        if let Some(s) = sigs.get(&exact) {
            return Some(s);
        }
        let exact2 = format!("{}__{}", clean, method);
        if let Some(s) = sigs.get(&exact2) {
            return Some(s);
        }
    }
    let suffix = format!("__{}", method);
    sigs.get(method)
        .or_else(|| sigs.iter().find(|(k, _)| k.ends_with(&suffix)).map(|(_, s)| s))
}

pub(crate) fn select_reachable_functions<'a>(
    mir: &'a MirProgram,
    root_fns: Option<&[String]>,
) -> Vec<&'a MirFunction> {
    let Some(roots) = root_fns else {
        return mir.functions.iter().collect();
    };
    let fn_map: BTreeMap<&str, &MirFunction> = mir
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut queue: VecDeque<&str> = VecDeque::new();
    for r in roots {
        if fn_map.contains_key(r.as_str()) && visited.insert(r.as_str()) {
            queue.push_back(r.as_str());
        }
    }
    while let Some(name) = queue.pop_front() {
        let Some(mf) = fn_map.get(name) else {
            continue;
        };
        let mut const_texts: BTreeMap<MirVal, &str> = BTreeMap::new();
        for bb in &mf.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstText { dst, val } => {
                        const_texts.insert(*dst, val.as_str());
                    }
                    MirInst::Call { callee, args, .. } => {
                        if (callee == "__kova_fn_ptr" || callee == "__make_closure")
                            && !args.is_empty()
                        {
                            if let Some(&target_fn) = const_texts.get(&args[0]) {
                                if fn_map.contains_key(target_fn) && visited.insert(target_fn) {
                                    queue.push_back(target_fn);
                                }
                            }
                        } else if fn_map.contains_key(callee.as_str()) && visited.insert(callee.as_str()) {
                            queue.push_back(callee.as_str());
                        }
                    }
                    MirInst::MethodCall { method, .. } => {
                        if fn_map.contains_key(method.as_str()) && visited.insert(method.as_str()) {
                            queue.push_back(method.as_str());
                        }
                        let suffix = format!("__{}", method);
                        for &fname in fn_map.keys() {
                            if fname.ends_with(&suffix) && visited.insert(fname) {
                                queue.push_back(fname);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    mir.functions
        .iter()
        .filter(|f| visited.contains(f.name.as_str()))
        .collect()
}

/// Infer concrete `KirScalar` AND nominal type names (for per-record layouts & exact method dispatch)
/// for every `MirVal` and local variable slot in `f`.
pub(crate) fn infer_func_types(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    meta: Option<&KovaProgramMeta>,
) -> (
    BTreeMap<MirVal, KirScalar>,
    BTreeMap<String, KirScalar>,
    BTreeMap<MirVal, String>,
    BTreeMap<String, String>,
) {
    let mut local_tys: BTreeMap<String, KirScalar> = BTreeMap::new();
    let mut local_ty_names: BTreeMap<String, String> = BTreeMap::new();
    // Seed exact per-slot alpha-renamed MIR types FIRST (`ev` vs `ev$0` never collide).
    for (lname, tname) in &f.local_type_names {
        merge_ty_name(&mut local_ty_names, lname.clone(), tname);
    }
    if let Some(m_locals) = meta.and_then(|m| m.fn_local_tys.get(&f.name)) {
        for (lname, tname) in m_locals {
            merge_ty_name(&mut local_ty_names, lname.clone(), tname);
        }
    }
    for ((pname, pty_name), pty) in f.params.iter().zip(f.param_types.iter()) {
        let clean = pty_name.trim().to_string();
        let init_scalar = if *pty == MirType::Any && !clean.is_empty() {
            layouts.scalar_for_type_name(&clean)
        } else {
            mir_ty_to_kir_scalar(*pty)
        };
        local_tys.insert(pname.clone(), init_scalar);
        if !clean.is_empty() {
            merge_ty_name(&mut local_ty_names, pname.clone(), &clean);
        }
    }
    for (lname, lty) in &f.local_types {
        if *lty != MirType::Any {
            local_tys.entry(lname.clone()).or_insert(mir_ty_to_kir_scalar(*lty));
        }
    }

    // Track per-block enum variant narrowing (`EnumTagEq { dst: cond, target, variant }` + `Branch`)
    let mut bb_variant: BTreeMap<(BlockId, MirVal), String> = BTreeMap::new();
    let mut tag_eq_map: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::EnumTagEq { dst, target, variant } = inst {
                tag_eq_map.insert(*dst, (*target, variant.clone()));
            }
        }
    }
    for bb in &f.blocks {
        if let MirTerminator::Branch { cond, then_bb, .. } = &bb.term {
            if let Some((target, variant)) = tag_eq_map.get(cond) {
                bb_variant.insert((*then_bb, *target), variant.clone());
            }
        }
    }

    let mut val_tys: BTreeMap<MirVal, KirScalar> = BTreeMap::new();
    let mut val_ty_names: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut const_texts: BTreeMap<MirVal, String> = BTreeMap::new();
    for (v, ty) in &f.val_types {
        if *ty != MirType::Any {
            val_tys.insert(*v, mir_ty_to_kir_scalar(*ty));
        }
    }

    for _ in 0..10 {
        for bb in &f.blocks {
            for bp in &bb.params {
                if bp.ty != MirType::Any {
                    val_tys.insert(bp.val, mir_ty_to_kir_scalar(bp.ty));
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, .. } | MirInst::ConstUnit { dst } => {
                        val_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::ConstFloat { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::F64);
                    }
                    MirInst::ConstBool { dst, .. } | MirInst::EnumTagEq { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::I1);
                    }
                    MirInst::ConstText { dst, val } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, "Text");
                        const_texts.insert(*dst, val.clone());
                    }
                    MirInst::AllocRecord { dst, record, fields, .. } => {
                        let rclean = record.trim();
                        val_tys.insert(*dst, layouts.scalar_for_type_name(rclean));
                        merge_ty_name(&mut val_ty_names, *dst, rclean);
                        for (fname, fv) in fields {
                            if let Some(ftn) = layouts.field_type_name(Some(rclean), fname) {
                                if !ftn.is_empty() {
                                    merge_ty_name(&mut val_ty_names, *fv, &ftn);
                                }
                            }
                        }
                    }
                    MirInst::AllocEnum { dst, enum_name, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, enum_name.trim());
                    }
                    MirInst::AllocList { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        let mut inferred = false;
                        for ev in elems {
                            if let Some(etn) = val_ty_names.get(ev).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("List[{}]", etn));
                                    inferred = true;
                                    break;
                                }
                            }
                        }
                        if !inferred {
                            merge_ty_name(&mut val_ty_names, *dst, "List");
                        }
                    }
                    MirInst::AllocTuple { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        if !elems.is_empty() {
                            let parts: Vec<String> = elems
                                .iter()
                                .map(|ev| {
                                    if let Some(etn) = val_ty_names.get(ev) {
                                        etn.clone()
                                    } else {
                                        match val_tys.get(ev).copied() {
                                            Some(KirScalar::I1) => "Bool".to_string(),
                                            Some(KirScalar::F64) => "Float".to_string(),
                                            Some(KirScalar::I64) => "Int".to_string(),
                                            _ => "Any".to_string(),
                                        }
                                    }
                                })
                                .collect();
                            merge_ty_name(&mut val_ty_names, *dst, &format!("Tuple[{}]", parts.join(", ")));
                        } else {
                            merge_ty_name(&mut val_ty_names, *dst, "Tuple");
                        }
                    }
                    MirInst::FieldStore { dst, target, field, val } => {
                        let rec_tn_owned = val_ty_names.get(target).cloned();
                        let rec_sc = rec_tn_owned
                            .as_deref()
                            .map(|tn| layouts.scalar_for_type_name(tn))
                            .unwrap_or(KirScalar::Ptr);
                        val_tys.insert(*dst, rec_sc);
                        val_tys.entry(*target).or_insert(rec_sc);
                        if let Some(tn) = rec_tn_owned {
                            if let Some(ftn) = layouts.field_type_name(Some(tn.as_str()), field) {
                                if !ftn.is_empty() {
                                    merge_ty_name(&mut val_ty_names, *val, &ftn);
                                }
                            }
                            merge_ty_name(&mut val_ty_names, *dst, &tn);
                        }
                    }
                    MirInst::LoadIndex { dst, target, index, .. } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        val_tys.entry(*index).or_insert(KirScalar::I64);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            if strip_type_generics(&tn) == "Bytes" || strip_type_generics(&tn) == "Text" {
                                val_tys.insert(*dst, KirScalar::I64);
                            } else if let Some(elem_tn) = extract_generic_arg(&tn, "List", 0) {
                                merge_ty_name(&mut val_ty_names, *dst, &elem_tn);
                                val_tys.insert(*dst, layouts.scalar_for_type_name(&elem_tn));
                            }
                        }
                    }
                    MirInst::StoreIndex { target, index, val, .. } => {
                        local_tys.entry(target.clone()).or_insert(KirScalar::Ptr);
                        val_tys.entry(*index).or_insert(KirScalar::I64);
                        if let Some(etn) = val_ty_names.get(val).cloned() {
                            if ty_specificity(&etn) >= 2 {
                                merge_ty_name(&mut local_ty_names, target.clone(), &format!("List[{}]", etn));
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        args,
                        ty,
                        ..
                    } => {
                        if method == "push" && args.len() == 1 {
                            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    merge_ty_name(&mut val_ty_names, *receiver, &format!("List[{}]", etn));
                                }
                            }
                        }
                        let recv_tn = val_ty_names.get(receiver).cloned();
                        if !matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits") {
                            let recv_sc = recv_tn
                                .as_deref()
                                .map(|tn| layouts.scalar_for_type_name(tn))
                                .unwrap_or(KirScalar::Ptr);
                            val_tys.entry(*receiver).or_insert(recv_sc);
                        }
                        let kt = match method.as_str() {
                            "len" | "byte_at" | "read_u16_le" | "read_u32_le" | "read_u64_le"
                            | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits" => {
                                KirScalar::I64
                            }
                            "is_empty" | "is_ok" | "is_some" | "is_null" | "starts_with"
                            | "ends_with" => KirScalar::I1,
                            "to_bytes" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Bytes");
                                KirScalar::Ptr
                            }
                            "to_text" | "display" | "trim" | "finish" | "message" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                                KirScalar::Ptr
                            }
                            "get" | "pop" | "last" => {
                                if let Some(etn) = recv_tn
                                    .as_deref()
                                    .and_then(|t| extract_generic_arg(t, "List", 0))
                                {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("Option[{}]", etn));
                                }
                                KirScalar::Ptr
                            }
                            _ => {
                                if let Some(sig) = resolve_method_sig(sigs, recv_tn.as_deref(), method) {
                                    if !sig.ret_ty_name.is_empty() {
                                        merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                                    }
                                    match sig.ret {
                                        KirRet::Void => KirScalar::I64,
                                        KirRet::Scalar(s) => s,
                                    }
                                } else {
                                    mir_ty_to_kir_scalar(*ty)
                                }
                            }
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::CastInt { dst, bits, signed, .. } => {
                        val_tys.insert(*dst, KirScalar::I64);
                        let tn = match (*bits, *signed) {
                            (8, true) => Some("Int8"),
                            (8, false) => Some("UInt8"),
                            (16, true) => Some("Int16"),
                            (16, false) => Some("UInt16"),
                            (32, true) => Some("Int32"),
                            (32, false) => Some("UInt32"),
                            _ => None,
                        };
                        if let Some(t) = tn {
                            merge_ty_name(&mut val_ty_names, *dst, t);
                        }
                    }
                    MirInst::AddrOfLocal { dst, name, is_float, width_bytes, signed, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        let slot_scalar = if *is_float { KirScalar::F64 } else { KirScalar::I64 };
                        local_tys.entry(name.clone()).or_insert(slot_scalar);
                        let pty = match (*is_float, *width_bytes, *signed) {
                            (true, 4, _) => "Ptr[Float32]",
                            (true, _, _) => "Ptr[Float64]",
                            (false, 1, true) => "Ptr[Int8]",
                            (false, 1, false) => "Ptr[UInt8]",
                            (false, 2, true) => "Ptr[Int16]",
                            (false, 2, false) => "Ptr[UInt16]",
                            (false, 4, true) => "Ptr[Int32]",
                            (false, 4, false) => "Ptr[UInt32]",
                            _ => "Ptr[Int64]",
                        };
                        merge_ty_name(&mut val_ty_names, *dst, pty);
                    }
                    MirInst::MemLoad { dst, ptr, is_float, is_bool, .. } => {
                        val_tys.entry(*ptr).or_insert(KirScalar::Ptr);
                        let kt = if *is_float {
                            KirScalar::F64
                        } else if *is_bool {
                            KirScalar::I1
                        } else {
                            KirScalar::I64
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::MemStore { ptr, val, is_float, .. } => {
                        val_tys.entry(*ptr).or_insert(KirScalar::Ptr);
                        val_tys
                            .entry(*val)
                            .or_insert(if *is_float { KirScalar::F64 } else { KirScalar::I64 });
                    }
                    MirInst::FieldLoad { dst, target, field, ty, .. } => {
                        let target_tn = val_ty_names.get(target).map(|s| s.as_str());
                        let rec_sc = target_tn
                            .map(|tn| layouts.scalar_for_type_name(tn))
                            .unwrap_or(KirScalar::Ptr);
                        val_tys.entry(*target).or_insert(rec_sc);
                        if let Some(ftn) = layouts.field_type_name(target_tn, field) {
                            if !ftn.is_empty() {
                                merge_ty_name(&mut val_ty_names, *dst, &ftn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(layouts.scalar_for_type_name(&ftn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::TupleLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            if let Some(etn) = extract_tuple_elem(&tn, *index) {
                                merge_ty_name(&mut val_ty_names, *dst, &etn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(layouts.scalar_for_type_name(&etn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::EnumFieldLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            let base = strip_type_generics(&tn);
                            let vname = bb_variant.get(&(bb.id, *target)).map(|s| s.as_str());
                            let inferred = if base == "Option" {
                                extract_generic_arg(&tn, "Option", 0)
                            } else if base == "Result" {
                                match vname {
                                    Some("Err") => extract_generic_arg(&tn, "Result", 1),
                                    _ => extract_generic_arg(&tn, "Result", 0),
                                }
                            } else if let Some(vn) = vname {
                                meta.and_then(|m| {
                                    m.enum_variant_fields
                                        .get(&(base.clone(), vn.to_string()))
                                        .and_then(|fs| fs.get(*index))
                                        .map(|s| s.clone())
                                })
                            } else {
                                None
                            };
                            if let Some(ftn) = inferred {
                                merge_ty_name(&mut val_ty_names, *dst, &ftn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(layouts.scalar_for_type_name(&ftn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::UnaryOp { dst, op, operand, ty } => {
                        let kt = if op == "Not" {
                            KirScalar::I1
                        } else if ty.is_float_like()
                            || val_tys.get(operand) == Some(&KirScalar::F64)
                        {
                            KirScalar::F64
                        } else {
                            KirScalar::I64
                        };
                        val_tys.insert(*dst, kt);
                        if op == "Neg" && val_ty_names.get(operand).is_some_and(|t| t == "Float32") {
                            merge_ty_name(&mut val_ty_names, *dst, "Float32");
                        }
                    }
                    MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                        if op == "Concat" {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            val_tys.entry(*lhs).or_insert(KirScalar::Ptr);
                            val_tys.entry(*rhs).or_insert(KirScalar::Ptr);
                            if let Some(ltn) = val_ty_names.get(lhs).cloned().filter(|t| t.starts_with("List[")) {
                                merge_ty_name(&mut val_ty_names, *dst, &ltn);
                            } else if let Some(rtn) = val_ty_names.get(rhs).cloned().filter(|t| t.starts_with("List[")) {
                                merge_ty_name(&mut val_ty_names, *dst, &rtn);
                            } else {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            }
                        } else {
                            let is_fp = ty.is_float_like()
                                || val_tys.get(lhs) == Some(&KirScalar::F64)
                                || val_tys.get(rhs) == Some(&KirScalar::F64);
                            let is_logic = matches!(op.as_str(), "And" | "Or" | "Implies");
                            let kt = match op.as_str() {
                                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                                | "UGe" | "And" | "Or" | "Implies" => KirScalar::I1,
                                _ if is_fp => KirScalar::F64,
                                _ => KirScalar::I64,
                            };
                            val_tys.insert(*dst, kt);
                            if is_logic {
                                val_tys.entry(*lhs).or_insert(KirScalar::I1);
                                val_tys.entry(*rhs).or_insert(KirScalar::I1);
                            } else if is_fp {
                                val_tys.entry(*lhs).or_insert(KirScalar::F64);
                                val_tys.entry(*rhs).or_insert(KirScalar::F64);
                                if kt == KirScalar::F64 {
                                    let l_f32 = val_ty_names.get(lhs).is_some_and(|t| t == "Float32");
                                    let r_f32 = val_ty_names.get(rhs).is_some_and(|t| t == "Float32");
                                    let l_f64 = val_ty_names
                                        .get(lhs)
                                        .is_some_and(|t| matches!(t.as_str(), "Float" | "Float64"));
                                    let r_f64 = val_ty_names
                                        .get(rhs)
                                        .is_some_and(|t| matches!(t.as_str(), "Float" | "Float64"));
                                    if (l_f32 && !r_f64) || (r_f32 && !l_f64) {
                                        merge_ty_name(&mut val_ty_names, *dst, "Float32");
                                    }
                                }
                            } else if !matches!(op.as_str(), "Eq" | "Ne") {
                                val_tys.entry(*lhs).or_insert(KirScalar::I64);
                                val_tys.entry(*rhs).or_insert(KirScalar::I64);
                            } else if let Some(&lt) = val_tys.get(lhs) {
                                val_tys.entry(*rhs).or_insert(lt);
                            } else if let Some(&rt) = val_tys.get(rhs) {
                                val_tys.entry(*lhs).or_insert(rt);
                            }
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(&vt) = val_tys.get(val) {
                            local_tys.entry(name.clone()).or_insert(vt);
                        } else if let Some(&lt) = local_tys.get(name) {
                            val_tys.entry(*val).or_insert(lt);
                        }
                        if let Some(tn) = val_ty_names.get(val).cloned() {
                            merge_ty_name(&mut local_ty_names, name.clone(), &tn);
                        }
                        if let Some(tn) = local_ty_names.get(name).cloned() {
                            merge_ty_name(&mut val_ty_names, *val, &tn);
                        }
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        if let Some(&lt) = local_tys.get(name) {
                            val_tys.insert(*dst, lt);
                        } else if let Some(&dt) = val_tys.get(dst) {
                            local_tys.insert(name.clone(), dt);
                        } else if *ty != MirType::Any {
                            let kt = mir_ty_to_kir_scalar(*ty);
                            local_tys.insert(name.clone(), kt);
                            val_tys.insert(*dst, kt);
                        }
                        if let Some(tn) = local_ty_names.get(name).cloned() {
                            merge_ty_name(&mut val_ty_names, *dst, &tn);
                        }
                        if let Some(tn) = val_ty_names.get(dst).cloned() {
                            merge_ty_name(&mut local_ty_names, name.clone(), &tn);
                        }
                    }
                    MirInst::Call { dst, callee, args, ty } => {
                        if matches!(callee.as_str(), "push" | "__tn_bi_List_push") && args.len() == 2 {
                            if let Some(ltn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &ltn);
                            }
                            if let Some(etn) = val_ty_names.get(&args[1]).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    let lt = format!("List[{}]", etn);
                                    merge_ty_name(&mut val_ty_names, args[0], &lt);
                                    merge_ty_name(&mut val_ty_names, *dst, &lt);
                                }
                            } else if !val_ty_names.get(&args[0]).is_some_and(|t| is_known_byte_seq_ty_name(Some(t))) {
                                if let Some(&et) = val_tys.get(&args[1]) {
                                    let lt = match et {
                                        KirScalar::F64 => "List[Float]",
                                        KirScalar::I1 => "List[Bool]",
                                        KirScalar::Ptr => "List[Any]",
                                        KirScalar::I64 => "List[Int]",
                                    };
                                    merge_ty_name(&mut val_ty_names, args[0], lt);
                                    merge_ty_name(&mut val_ty_names, *dst, lt);
                                }
                            }
                        } else if matches!(callee.as_str(), "list_filled" | "List.filled") && args.len() == 2 {
                            if let Some(etn) = val_ty_names.get(&args[1]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &format!("List[{}]", etn));
                            } else if let Some(&et) = val_tys.get(&args[1]) {
                                let lt = match et {
                                    KirScalar::F64 => "List[Float]",
                                    KirScalar::I1 => "List[Bool]",
                                    KirScalar::Ptr => "List[Any]",
                                    KirScalar::I64 => "List[Int]",
                                };
                                merge_ty_name(&mut val_ty_names, *dst, lt);
                            } else {
                                merge_ty_name(&mut val_ty_names, *dst, "List[Int]");
                            }
                        } else if matches!(callee.as_str(), "list_pop_shrink" | "__mir_slice") && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &tn);
                            }
                        } else if callee == "mutex_get" && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                if let Some(inner) = extract_generic_arg(&tn, "Mutex", 0) {
                                    merge_ty_name(&mut val_ty_names, *dst, &inner);
                                }
                            }
                        } else if callee == "__make_closure" && !args.is_empty() {
                            if let Some(csym) = const_texts.get(&args[0]) {
                                merge_ty_name(&mut val_ty_names, *dst, &format!("Closure[{}]", csym));
                            }
                        } else if callee == "__call_closure" && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned()
                                && let Some(csym) = extract_generic_arg(&tn, "Closure", 0)
                                && let Some(sig) = sigs.get(&csym)
                            {
                                if let KirRet::Scalar(rs) = sig.ret {
                                    val_tys.insert(*dst, rs);
                                }
                                if !sig.ret_ty_name.is_empty() {
                                    merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                                }
                            }
                        } else if callee == "__cell_new" && !args.is_empty() {
                            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &format!("Cell[{}]", etn));
                            } else if let Some(&et) = val_tys.get(&args[0]) {
                                let ct = match et {
                                    KirScalar::F64 => "Cell[Float]",
                                    KirScalar::I1 => "Cell[Bool]",
                                    KirScalar::Ptr => "Cell[Any]",
                                    KirScalar::I64 => "Cell[Int]",
                                };
                                merge_ty_name(&mut val_ty_names, *dst, ct);
                            }
                        } else if matches!(callee.as_str(), "cell_get" | "__cell_get") && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                if let Some(inner) = extract_generic_arg(&tn, "Cell", 0) {
                                    merge_ty_name(&mut val_ty_names, *dst, &inner);
                                    if inner != "Any" {
                                        val_tys.insert(*dst, ty_name_to_kir_scalar(&inner));
                                    }
                                }
                            }
                        } else if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of") && args.len() == 1 {
                            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                                let pfx = if callee == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                                merge_ty_name(&mut val_ty_names, *dst, &format!("{}[{}]", pfx, etn));
                            }
                        } else if matches!(callee.as_str(), "__ptr_add" | "ptr_add") && !args.is_empty() {
                            if let Some(ptn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &ptn);
                            }
                        } else if callee == "chan_recv" && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                if let Some(inner) = extract_generic_arg(&tn, "Channel", 0) {
                                    merge_ty_name(&mut val_ty_names, *dst, &inner);
                                }
                            }
                        }
                        if let Some(sig) = sigs.get(callee) {
                            for (ai, a) in args.iter().enumerate() {
                                if !sig.inout_indices.contains(&ai) {
                                    if let Some(&pt) = sig.params.get(ai) {
                                        val_tys.entry(*a).or_insert(pt);
                                    }
                                    if let Some(ptn) = sig.param_ty_names.get(ai) {
                                        if !ptn.is_empty() {
                                            merge_ty_name(&mut val_ty_names, *a, ptn);
                                        }
                                    }
                                }
                            }
                            if !sig.ret_ty_name.is_empty() {
                                merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                            }
                            let kt = match sig.ret {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if let Some((_, ret_opt)) =
                            meta.and_then(|m| m.extern_fns.get(callee))
                        {
                            if let Some(rtn) = ret_opt {
                                merge_ty_name(&mut val_ty_names, *dst, rtn);
                            }
                            let kt = match ty_name_to_kir_ret(ret_opt.as_deref()) {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if callee == "c_call_ptr_pair" {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            merge_ty_name(&mut val_ty_names, *dst, "Tuple[Int, Int]");
                        } else if callee == "c_call_ptr" {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(
                            callee.as_str(),
                            "__kova_ptr_read_f32"
                                | "__kova_ptr_read_f64"
                                | "__kova_volatile_read_f32"
                                | "__kova_volatile_read_f64"
                        ) {
                            val_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(
                            callee.as_str(),
                            "__kova_ptr_read_bool" | "__kova_volatile_read_bool"
                        ) {
                            val_tys.insert(*dst, KirScalar::I1);
                        } else if callee.starts_with("__kova_ptr_read_")
                            || callee.starts_with("__kova_volatile_read_")
                            || callee.starts_with("__kova_ptr_write_")
                            || callee.starts_with("__kova_volatile_write_")
                        {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "ptr_read" | "volatile_read") && args.len() == 1 {
                            let suf = val_ty_names
                                .get(&args[0])
                                .and_then(|tn| ptr_pointee_read_suffix(tn));
                            match suf {
                                Some("f32" | "f64") => {
                                    val_tys.insert(*dst, KirScalar::F64);
                                }
                                Some("bool") => {
                                    val_tys.insert(*dst, KirScalar::I1);
                                }
                                _ => {
                                    val_tys.insert(*dst, KirScalar::I64);
                                }
                            }
                        } else if matches!(
                            callee.as_str(),
                            "__mir_to_float"
                                | "int_to_float"
                                | "int_to_f32"
                                | "__mir_to_f32"
                                | "u64_to_f32"
                                | "u64_to_f64"
                                | "__mir_f16_to_f64"
                                | "__mir_bf16_to_f64"
                                | "float_to_f32"
                                | "f32_to_f64"
                                | "Float.from_bits"
                                | "f64_from_bits"
                                | "Float32.from_bits"
                                | "f32_from_bits"
                                | "parse_float"
                                | "parse_f32"
                        ) {
                            val_tys.insert(*dst, KirScalar::F64);
                            if matches!(
                                callee.as_str(),
                                "int_to_f32"
                                    | "__mir_to_f32"
                                    | "u64_to_f32"
                                    | "float_to_f32"
                                    | "Float32.from_bits"
                                    | "f32_from_bits"
                                    | "parse_f32"
                            ) {
                                merge_ty_name(&mut val_ty_names, *dst, "Float32");
                            } else if matches!(
                                callee.as_str(),
                                "int_to_float"
                                    | "u64_to_f64"
                                    | "f32_to_f64"
                                    | "Float.from_bits"
                                    | "f64_from_bits"
                                    | "parse_float"
                            ) {
                                merge_ty_name(&mut val_ty_names, *dst, "Float");
                            }
                        } else if matches!(callee.as_str(), "float_is_nan" | "is_finite" | "ptr_is_null" | "future_poll") {
                            val_tys.insert(*dst, KirScalar::I1);
                        } else if matches!(
                            callee.as_str(),
                            "push"
                                | "list_filled"
                                | "List.filled"
                                | "list_pop_shrink"
                                | "Bytes.new"
                                | "Bytes.filled"
                                | "bytes_new"
                                | "bytes_filled"
                                | "bytes_set"
                                | "bytes_push"
                                | "bytes_append"
                                | "bytes_ptr"
                                | "text_cstr_ptr"
                                | "list_data_ptr"
                                | "bytes_push_u32_be"
                                | "bytes_push_u64_be"
                                | "text_to_bytes"
                                | "bytes_to_text"
                                | "Text.from_int"
                                | "Text.from_float"
                                | "Text.from_byte"
                                | "Text.from_cstr"
                                | "int_to_text"
                                | "float_to_text"
                                | "f32_to_text"
                                | "float_fmt_fixed"
                                | "byte_to_text"
                                | "int_fmt_radix"
                                | "__mir_slice"
                                | "__kova_bytes_data_ptr"
                                | "__kova_text_cstr_ptr"
                                | "__kova_list_data_ptr"
                                | "__kova_fn_ptr"
                                | "__make_closure"
                                | "__kova_box_dyn"
                                | "__cell_new"
                        ) {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            if matches!(callee.as_str(), "Bytes.new" | "Bytes.filled" | "bytes_new" | "text_to_bytes") {
                                merge_ty_name(&mut val_ty_names, *dst, "Bytes");
                            } else if matches!(callee.as_str(), "bytes_to_text" | "Text.from_int" | "Text.from_float" | "Text.from_byte" | "Text.from_cstr" | "int_to_text" | "float_to_text" | "f32_to_text" | "float_fmt_fixed" | "byte_to_text" | "int_fmt_radix") {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            }
                        } else if matches!(
                            callee.as_str(),
                            "__mir_assert"
                                | "__print_int"
                                | "__print_bool"
                                | "__print_float"
                                | "__print_text"
                                | "__print_int_part"
                                | "__print_bool_part"
                                | "__print_text_part"
                                | "print"
                                | "println"
                                | "Console.print"
                                | "Console.println"
                                | "Console.eprint"
                                | "Console.eprintln"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "saturating_add"
                                | "saturating_sub"
                                | "null_ptr"
                                | "ptr_read"
                                | "volatile_read"
                                | "ptr_write"
                                | "volatile_write"
                                | "__ptr_add"
                                | "ptr_of"
                                | "mut_ptr_of"
                                | "c_fn_ptr"
                                | "__kova_dyn_data"
                                | "__kova_dyn_vtid"
                                | "__kova_dyn_set_data"
                                | "yield_val"
                                | "block_on"
                                | "async_task"
                                | "future_result"
                                | "__mir_to_int"
                                | "float_to_int"
                                | "float_to_uint"
                                | "f32_to_bits"
                                | "f64_to_bits"
                                | "float_bits"
                                | "ctz"
                                | "popcnt"
                                | "len"
                                | "list_elem_stride"
                                | "byte_at"
                                | "bytes_get"
                                | "bytes_read_u32_be"
                                | "__cell_set"
                        ) {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(
                            callee.as_str(),
                            "__cell_get" | "cell_get" | "__closure_get" | "__call_closure"
                        ) {
                            if let Some(tn) = val_ty_names.get(dst)
                                && tn != "Any"
                            {
                                val_tys.insert(*dst, ty_name_to_kir_scalar(tn));
                            } else if *ty != MirType::Any {
                                val_tys.entry(*dst).or_insert(mir_ty_to_kir_scalar(*ty));
                            }
                        } else if let Some(spec) = taut_lower::common::CORE_SYSCALLS
                            .iter()
                            .find(|s| s.taut_name == callee.as_str() && !s.c_symbol.is_empty())
                        {
                            let kt = if spec.returns_rc || spec.returns_text {
                                KirScalar::Ptr
                            } else if spec.returns_float {
                                KirScalar::F64
                            } else if spec.ret_ty == "Bool" {
                                KirScalar::I1
                            } else {
                                KirScalar::I64
                            };
                            val_tys.insert(*dst, kt);
                            if spec.returns_text {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            }
                        } else {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    _ => {}
                }
            }
            // Propagate argument types & nominal type names BOTH forward & backward across CFG edges!
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                        for (a, p) in args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
                }
                MirTerminator::Branch {
                    cond,
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                } => {
                    val_tys.entry(*cond).or_insert(KirScalar::I1);
                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == *then_bb) {
                        for (a, p) in then_args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
                    if let Some(ebb) = f.blocks.iter().find(|b| b.id == *else_bb) {
                        for (a, p) in else_args.iter().zip(ebb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
                }
                MirTerminator::Return(Some(rv)) => {
                    if let Some(fsig) = sigs.get(&f.name) {
                        if let KirRet::Scalar(rs) = fsig.ret {
                            val_tys.entry(*rv).or_insert(rs);
                        }
                        if !fsig.ret_ty_name.is_empty() {
                            merge_ty_name(&mut val_ty_names, *rv, &fsig.ret_ty_name);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Guarantee every referenced local slot has a concrete KIR type
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. } => {
                    local_tys.entry(name.clone()).or_insert(KirScalar::I64);
                }
                _ => {}
            }
        }
    }

    (val_tys, local_tys, val_ty_names, local_ty_names)
}

pub(crate) fn reachable_block_ids(f: &MirFunction) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    let Some(entry) = f.blocks.first() else {
        return visited;
    };
    let mut queue = VecDeque::new();
    visited.insert(entry.id);
    queue.push_back(entry.id);
    let blk_map: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    while let Some(bid) = queue.pop_front() {
        let Some(bb) = blk_map.get(&bid) else {
            continue;
        };
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if visited.insert(*target) {
                    queue.push_back(*target);
                }
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                if visited.insert(*then_bb) {
                    queue.push_back(*then_bb);
                }
                if visited.insert(*else_bb) {
                    queue.push_back(*else_bb);
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    visited
}

pub(crate) fn is_kir_tailcall_chain(
    bb: &BasicBlock,
    call_idx: usize,
    dst: MirVal,
    caller_ret: KirRet,
    blk_by_id: &BTreeMap<BlockId, &BasicBlock>,
) -> bool {
    if bb.insts[call_idx + 1..]
        .iter()
        .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
    {
        return false;
    }
    let mut tracked = Some(dst);
    let mut cur_term = &bb.term;
    for _ in 0..8 {
        match cur_term {
            MirTerminator::Return(Some(rv)) => {
                return match caller_ret {
                    KirRet::Void => true,
                    KirRet::Scalar(_) => tracked == Some(*rv),
                };
            }
            MirTerminator::Return(None) => return caller_ret == KirRet::Void,
            MirTerminator::Jump { target, args } => {
                let Some(next_bb) = blk_by_id.get(target) else {
                    return false;
                };
                if next_bb
                    .insts
                    .iter()
                    .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
                {
                    return false;
                }
                if args.len() != next_bb.params.len() {
                    return false;
                }
                if let Some(tv) = tracked {
                    if let Some(pos) = args.iter().position(|a| *a == tv) {
                        tracked = Some(next_bb.params[pos].val);
                    } else {
                        tracked = None;
                    }
                }
                cur_term = &next_bb.term;
            }
            _ => return false,
        }
    }
    false
}

pub(crate) fn reg_name(v: MirVal) -> String {
    format!("%m{}", v.0)
}

pub(crate) fn coerce_reg<F: FnMut(&str) -> String + ?Sized>(
    out: &mut String,
    fresh: &mut F,
    used_bcast: &mut bool,
    reg: String,
    have: KirScalar,
    want: KirScalar,
) -> String {
    if have == want {
        return reg;
    }
    match (have, want) {
        (KirScalar::I1, KirScalar::I64) => {
            let t = fresh("cz");
            let _ = writeln!(out, "    {} = zext.i64 {}", t, reg);
            t
        }
        (KirScalar::I64, KirScalar::I1) => {
            let z = fresh("cz0");
            let t = fresh("cb");
            let _ = writeln!(out, "    {} = const.i64 0", z);
            let _ = writeln!(out, "    {} = icmp.ne.i1 {}, {}", t, reg, z);
            t
        }
        (KirScalar::I1, KirScalar::Ptr | KirScalar::F64) => {
            *used_bcast = true;
            let z = fresh("cz");
            let t = fresh("cbc");
            let _ = writeln!(out, "    {} = zext.i64 {}", z, reg);
            let _ = writeln!(out, "    store %bcast, {}, align 8", z);
            let _ = writeln!(
                out,
                "    {} = load.{} %bcast, align {}",
                t,
                want.kir_name(),
                want.align()
            );
            t
        }
        (KirScalar::Ptr | KirScalar::F64, KirScalar::I1) => {
            *used_bcast = true;
            let iv = fresh("ci");
            let z = fresh("cz0");
            let t = fresh("cb");
            let _ = writeln!(out, "    store %bcast, {}, align 8", reg);
            let _ = writeln!(out, "    {} = load.i64 %bcast, align 8", iv);
            let _ = writeln!(out, "    {} = const.i64 0", z);
            let _ = writeln!(out, "    {} = icmp.ne.i1 {}, {}", t, iv, z);
            t
        }
        _ => {
            *used_bcast = true;
            let t = fresh("cbc");
            let _ = writeln!(out, "    store %bcast, {}, align 8", reg);
            let _ = writeln!(
                out,
                "    {} = load.{} %bcast, align {}",
                t,
                want.kir_name(),
                want.align()
            );
            t
        }
    }
}

pub(crate) fn is_readonly_rt_sym(sym: &str) -> bool {
    matches!(
        sym,
        "kova_taut_len"
            | "kova_taut_index_get_i64"
            | "kova_taut_index_get_ptr"
            | "kova_taut_index_get_f64"
            | "kova_taut_bytes_read_u16_le"
            | "kova_taut_bytes_read_u32_le"
            | "kova_taut_bytes_read_u64_le"
            | "taut_bytes_len"
            | "taut_bytes_get"
            | "taut_bytes_read_u16_le"
            | "taut_bytes_read_u16_be"
            | "taut_bytes_read_u32_le"
            | "taut_bytes_read_u32_be"
            | "taut_bytes_read_u64_le"
            | "taut_bytes_read_u64_be"
            | "taut_bytes_eq_range"
            | "taut_bytes_eq_text_range"
            | "taut_bytes_ptr"
            | "taut_slice_len"
            | "taut_slice_get"
            | "taut_list_elem_stride"
            | "taut_list_data_ptr"
            | "taut_text_len"
            | "taut_text_byte_at"
            | "taut_text_eq"
            | "taut_text_cmp"
            | "taut_text_starts_with"
            | "taut_text_ends_with"
            | "taut_text_contains"
            | "taut_text_index_of"
            | "taut_text_last_index_of"
            | "taut_text_hash"
            | "taut_text_parse_int"
            | "taut_text_parse_float"
            | "kova_taut_ptr_eq"
            | "kova_taut_f32_to_bits"
            | "kova_taut_f64_to_bits"
            | "kova_taut_f32_from_bits"
            | "kova_taut_f64_from_bits"
            | "kova_taut_f32_round"
            | "kova_taut_u64_to_f32"
            | "kova_taut_u64_to_f64"
            | "kova_taut_f64_to_u64"
            | "taut_simd_bytes_cmpeq_mask16"
            | "taut_simd_bytes_cmplt_mask16"
            | "taut_simd_bytes_cmpgt_mask16"
            | "taut_ctz"
            | "taut_clz"
            | "taut_popcount"
            | "kova_taut_f64_to_f16"
            | "kova_taut_f64_to_bf16"
            | "kova_taut_f16_to_f64"
            | "kova_taut_bf16_to_f64"
            | "kova_taut_saturating_add_i64"
            | "kova_taut_saturating_sub_i64"
    )
}

/// True iff `callee` is a pure read-only, non-escaping Taut builtin or runtime intrinsic
/// (zero heap mutation, zero pointer escape). Used by purity analysis and MVS RC elision.
pub(crate) fn is_readonly_builtin_name(callee: &str) -> bool {
    is_readonly_rt_sym(callee)
        || matches!(
            callee,
            "len"
                | "is_empty"
                | "byte_at"
                | "list_len"
                | "list_elem_stride"
                | "bytes_len"
                | "bytes_get"
                | "bytes_read_u16_le"
                | "bytes_read_u16_be"
                | "bytes_read_u32_le"
                | "bytes_read_u32_be"
                | "bytes_read_u64_le"
                | "bytes_read_u64_be"
                | "bytes_eq_range"
                | "bytes_eq_text_range"
                | "slice_len"
                | "slice_get"
                | "text_len"
                | "text_byte_at"
                | "text_eq"
                | "text_cmp"
                | "text_starts_with"
                | "text_ends_with"
                | "text_contains"
                | "text_index_of"
                | "text_last_index_of"
                | "text_hash"
                | "text_parse_int"
                | "text_parse_float"
                | "simd_bytes_cmpeq_mask16"
                | "simd_bytes_cmplt_mask16"
                | "simd_bytes_cmpgt_mask16"
                | "ctz"
                | "clz"
                | "popcnt"
                | "__mir_assert"
                | "wrapping_add"
                | "wrapping_sub"
                | "wrapping_mul"
                | "saturating_add"
                | "saturating_sub"
                | "__mir_to_float"
                | "int_to_float"
                | "int_to_f32"
                | "__mir_to_f32"
                | "u64_to_f32"
                | "u64_to_f64"
                | "float_to_f32"
                | "f32_to_f64"
                | "__mir_to_int"
                | "float_to_int"
                | "float_to_uint"
                | "f32_to_bits"
                | "f32_from_bits"
                | "f64_to_bits"
                | "f64_from_bits"
                | "f32_round"
                | "f64_to_f16"
                | "f64_to_bf16"
                | "f16_to_f64"
                | "bf16_to_f64"
        )
}

/// True iff `method` is a pure read-only, non-escaping builtin/container method.
pub(crate) fn is_readonly_method_name(method: &str) -> bool {
    matches!(
        method,
        "len"
            | "is_empty"
            | "byte_at"
            | "equals"
            | "read_u16_le"
            | "read_u16_be"
            | "read_u32_le"
            | "read_u32_be"
            | "read_u64_le"
            | "read_u64_be"
            | "starts_with"
            | "ends_with"
            | "contains"
            | "index_of"
            | "wrapping_add"
            | "wrapping_sub"
            | "wrapping_mul"
    )
}

pub(crate) fn emit_ext_call<F: FnMut(&str) -> String>(
    out: &mut String,
    fresh: &mut F,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    sym: &str,
    param_tys: &[KirScalar],
    ret_ty: KirRet,
    args: &[MirVal],
) {
    let p_str: Vec<&str> = param_tys.iter().map(|t| t.kir_name()).collect();
    let r_str = match ret_ty {
        KirRet::Void => String::new(),
        KirRet::Scalar(s) => s.kir_name().to_string(),
    };
    extern_decls.entry(sym.to_string()).or_insert_with(|| {
        format!("extern fn @{}({}) -> ({}) cc(c)", sym, p_str.join(", "), r_str)
    });
    let mut cargs = Vec::with_capacity(args.len());
    for (ai, a) in args.iter().enumerate() {
        let want = param_tys.get(ai).copied().unwrap_or(KirScalar::I64);
        let have = emitted_tys.get(a).copied().unwrap_or(want);
        cargs.push(coerce_reg(out, fresh, used_bcast, reg_name(*a), have, want));
    }
    match ret_ty {
        KirRet::Void => {
            let _ = writeln!(out, "    call.void @{}({})", sym, cargs.join(", "));
            let _ = writeln!(out, "    {} = const.i64 0", reg_name(dst));
            emitted_tys.insert(dst, KirScalar::I64);
        }
        KirRet::Scalar(s) => {
            let ro = if is_readonly_rt_sym(sym) { ".readonly" } else { "" };
            let _ = writeln!(out, "    {} = call{}.{} @{}({})", reg_name(dst), ro, s.kir_name(), sym, cargs.join(", "));
            emitted_tys.insert(dst, s);
        }
    }
}

pub(crate) fn blk_label(id: BlockId) -> String {
    format!("bb{}", id.0)
}

pub(crate) fn detect_uses_taut_rt(funcs: &[&MirFunction]) -> bool {
    for f in funcs {
        let returns_ptr = mir_ty_to_kir_ret(f.ret_mir_ty) == KirRet::Scalar(KirScalar::Ptr);
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::AllocList { .. }
                    | MirInst::LoadIndex { .. }
                    | MirInst::StoreIndex { .. }
                    | MirInst::MethodCall { .. } => return true,
                    MirInst::BinOp { op, .. } if op == "Concat" => return true,
                    MirInst::Call { callee, .. }
                        if matches!(
                            callee.as_str(),
                            "push"
                                | "list_filled"
                                | "List.filled"
                                | "list_pop_shrink"
                                | "Bytes.new"
                                | "Bytes.filled"
                                | "bytes_new"
                                | "bytes_filled"
                                | "bytes_set"
                                | "bytes_get"
                                | "bytes_push"
                                | "bytes_append"
                                | "bytes_ptr"
                                | "text_cstr_ptr"
                                | "list_data_ptr"
                                | "bytes_to_text"
                                | "text_to_bytes"
                                | "byte_at"
                                | "bytes_push_u32_be"
                                | "bytes_push_u64_be"
                                | "bytes_read_u32_be"
                                | "__make_closure"
                                | "__call_closure"
                                | "__closure_get"
                                | "__cell_new"
                                | "__cell_get"
                                | "__cell_set"
                                | "Text.from_int"
                                | "Text.from_float"
                                | "Text.from_byte"
                                | "Text.from_cstr"
                                | "int_to_text"
                                | "float_to_text"
                                | "f32_to_text"
                                | "float_fmt_fixed"
                                | "byte_to_text"
                                | "int_fmt_radix"
                                | "parse_float"
                                | "parse_f32"
                                | "f32_to_bits"
                                | "f64_to_bits"
                                | "float_bits"
                                | "Float.from_bits"
                                | "f64_from_bits"
                                | "Float32.from_bits"
                                | "f32_from_bits"
                                | "float_to_f32"
                                | "u64_to_f32"
                                | "u64_to_f64"
                                | "float_to_uint"
                                | "ctz"
                                | "popcnt"
                                | "__mir_slice"
                                | "__kova_bytes_data_ptr"
                                | "__kova_text_cstr_ptr"
                                | "__kova_list_data_ptr"
                                | "Console.print"
                                | "Console.println"
                                | "Console.eprint"
                                | "Console.eprintln"
                                | "ptr_read"
                                | "volatile_read"
                                | "ptr_write"
                                | "volatile_write"
                                | "c_call_ptr_pair"
                        ) || callee.starts_with("__kova_ptr_")
                            || callee.starts_with("__kova_volatile_")
                            || (!matches!(callee.as_str(), "int_to_float" | "float_to_int")
                            && taut_lower::common::CORE_SYSCALLS
                                .iter()
                                .any(|s| s.taut_name == callee.as_str() && !s.c_symbol.is_empty())) =>
                    {
                        return true;
                    }
                    MirInst::CastInt {
                        operand,
                        bits: 64,
                        signed: false,
                        ..
                    } if f.val_types.get(operand).copied().is_some_and(MirType::is_float_like) => return true,
                    MirInst::AllocRecord { .. }
                    | MirInst::AllocTuple { .. }
                    | MirInst::AllocEnum { .. }
                        if returns_ptr =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

/// Detect `>= 3`-way integer equality `Branch` chains (`if x == C0 -> t0 else if x == C1 -> t1 ...`)
/// so Kova lowers them to O(1) PC-relative jump tables (`OP_SWITCH`)!
pub(crate) struct SwitchPlan {
    pub(crate) scrut: MirVal,
    pub(crate) default_bb: BlockId,
    pub(crate) cases: Vec<(i64, BlockId)>,
    pub(crate) absorbed_blocks: BTreeSet<BlockId>,
}

pub(crate) fn detect_switch_plans(
    f: &MirFunction,
    reachable: &BTreeSet<BlockId>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
) -> BTreeMap<BlockId, SwitchPlan> {
    let blk_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    // Count incoming edges per block so we ONLY absorb intermediate chain blocks with pred_count == 1
    let mut pred_count: BTreeMap<BlockId, usize> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                *pred_count.entry(*target).or_insert(0) += 1;
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                *pred_count.entry(*then_bb).or_insert(0) += 1;
                *pred_count.entry(*else_bb).or_insert(0) += 1;
            }
            _ => {}
        }
    }

    // Helper: check if `bb` ends with `Branch { cond, then_bb, then_args: [], else_bb, else_args: [] }`
    // where `cond` is `BinOp { op: "Eq", lhs, rhs }` comparing an `i64` scrutinee against an `i64` constant!
    let extract_eq_branch = |bb: &BasicBlock, allow_other_insts: bool| -> Option<(MirVal, i64, BlockId, BlockId)> {
        let MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } = &bb.term
        else {
            return None;
        };
        if !then_args.is_empty() || !else_args.is_empty() {
            return None;
        }
        let mut const_ints: BTreeMap<MirVal, i64> = BTreeMap::new();
        let mut eq_pair: Option<(MirVal, MirVal)> = None;
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    const_ints.insert(*dst, *val);
                }
                MirInst::BinOp { dst, op, lhs, rhs, .. } if dst == cond && op == "Eq" => {
                    eq_pair = Some((*lhs, *rhs));
                }
                MirInst::RcMove { .. } => {}
                _ if !allow_other_insts => return None,
                _ => {}
            }
        }
        let (lhs, rhs) = eq_pair?;
        let (scrut, cval) = if let Some(&c) = const_ints.get(&rhs) {
            (lhs, c)
        } else if let Some(&c) = const_ints.get(&lhs) {
            (rhs, c)
        } else {
            return None;
        };
        if val_tys.get(&scrut).copied().unwrap_or(KirScalar::I64) != KirScalar::I64 {
            return None;
        }
        if cval < i32::MIN as i64 || cval > i32::MAX as i64 {
            return None;
        }
        Some((scrut, cval, *then_bb, *else_bb))
    };

    let mut plans: BTreeMap<BlockId, SwitchPlan> = BTreeMap::new();
    let mut globally_absorbed: BTreeSet<BlockId> = BTreeSet::new();

    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || globally_absorbed.contains(&bb.id) {
            continue;
        }
        let Some((scrut, c0, t0, mut next_else)) = extract_eq_branch(bb, true) else {
            continue;
        };
        let mut cases = vec![(c0, t0)];
        let mut seen_vals = BTreeSet::new();
        seen_vals.insert(c0);
        let mut absorbed = BTreeSet::new();

        while cases.len() < 256 {
            if globally_absorbed.contains(&next_else) || absorbed.contains(&next_else) {
                break;
            }
            if pred_count.get(&next_else).copied().unwrap_or(0) != 1 {
                break;
            }
            let Some(ebb) = blk_by_id.get(&next_else) else {
                break;
            };
            if !ebb.params.is_empty() {
                break;
            }
            let Some((escrut, ck, tk, nelse)) = extract_eq_branch(ebb, false) else {
                break;
            };
            if escrut != scrut || !seen_vals.insert(ck) {
                break;
            }
            absorbed.insert(next_else);
            cases.push((ck, tk));
            next_else = nelse;
        }

        // Only emit OP_SWITCH when >= 3 cases and default target has 0 block params!
        let default_ok = blk_by_id
            .get(&next_else)
            .is_some_and(|db| db.params.is_empty());
        if cases.len() >= 3 && default_ok {
            for &ab in &absorbed {
                globally_absorbed.insert(ab);
            }
            plans.insert(
                bb.id,
                SwitchPlan {
                    scrut,
                    default_bb: next_else,
                    cases,
                    absorbed_blocks: absorbed,
                },
            );
        }
    }

    plans
}

