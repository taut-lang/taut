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
    /// Maximum argument count eligible for `tailcall` on the target ABI
    /// (Win64 = 4, SysV x86_64 = 6, AArch64/RISC-V = 8).
    pub max_tailcall_args: usize,
    /// Emit DWARF v5 `dbg.var` parameter/local metadata directives (for `--backend kova -g`).
    pub debug: bool,
    /// True when targeting variable-width x86_64 (fails closed on fixed-width `intrin.asm_word`).
    pub target_is_x86_64: bool,
    /// True when targeting Wasm32 (uses portable bitwise bswap where Wasm lacks `intrin.bswap`).
    pub target_is_wasm32: bool,
    /// Omit hosted C runtime guard hooks (`--no-runtime`, e.g. freestanding kernels).
    pub no_runtime: bool,
    /// True when emitting external-linkage library artifacts (`--lib static/shared/obj`),
    /// disabling entry contract assumptions on `pub fn` boundaries.
    pub lib_export_mode: bool,
}

impl Default for KirEmitOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            checked_overflow: true,
            rename_main_for_c_entry: false,
            root_fns: None,
            meta: None,
            max_tailcall_args: 8,
            debug: false,
            target_is_x86_64: false,
            target_is_wasm32: false,
            no_runtime: false,
            lib_export_mode: false,
        }
    }
}

/// Target ABI GPR argument register ceiling for Kova `tailcall` emission.
pub fn max_tailcall_args_for_kova_target(target_name: &str) -> usize {
    let t = target_name.to_ascii_lowercase();
    if t.contains("x86_64-windows")
        || t.contains("win64")
        || t.contains("windows-x86_64")
        || t.contains("windows-x64")
        || t.contains("x86_64-pc-windows")
        || t.contains("arm32")
        || t.contains("thumb")
    {
        4
    } else if t.contains("x86_64") || t.contains("amd64") || t.contains("x64") || t.contains("xtensa") {
        6
    } else {
        8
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
    pub precond_assumes: usize,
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
        | "Byte" | "ISize" | "USize" | "CSize" | "CChar" | "CSChar" | "CUChar" | "CShort"
        | "CUShort" | "CInt" | "CUInt" | "CLong" | "CULong" | "CLongLong" | "CULongLong"
        | "NonNegative" | "NonZero" | "Positive" | "Unit" => KirScalar::I64,
        _ => KirScalar::Ptr,
    }
}

pub(crate) fn ty_name_to_kir_ret(raw: Option<&str>) -> KirRet {
    match raw {
        None => KirRet::Void,
        Some(s) if matches!(strip_type_generics(s).as_str(), "Unit" | "CVoid") => KirRet::Void,
        Some(s) => KirRet::Scalar(ty_name_to_kir_scalar(s)),
    }
}

/// Sub-64-bit C-ABI return-value normalization spec (`DEF-28`).
///
/// Under Win64, SysV x86_64, AAPCS64, and RV64 C ABIs, a callee returning a sub-64-bit integer
/// (`int8_t`/`uint8_t`/`int16_t`/`uint16_t`/`int32_t`/`uint32_t`/`_Bool`) is only required to
/// define the low 8/16/32 bits of `rax`/`x0`/`a0`; the upper bits are unspecified.
/// Taut represents all integers in 64-bit `i64` registers, so every narrow `extern "C"` call
/// MUST emit an explicit `trunc` + `sext.i64`/`zext.i64` (or `trunc.i8` + `zext.i64` + `icmp.ne.i1`
/// for `Bool`) immediately on the raw `call.i64` result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NarrowCRet {
    Int { bits: u8, signed: bool },
    Bool,
}

pub(crate) fn narrow_c_abi_ret_spec(raw: Option<&str>) -> Option<NarrowCRet> {
    let s = raw?;
    match strip_type_generics(s).as_str() {
        "Int8" | "CChar" | "CSChar" => Some(NarrowCRet::Int { bits: 8, signed: true }),
        "UInt8" | "Byte" | "CUChar" => Some(NarrowCRet::Int { bits: 8, signed: false }),
        "Int16" | "CShort" => Some(NarrowCRet::Int { bits: 16, signed: true }),
        "UInt16" | "CUShort" => Some(NarrowCRet::Int { bits: 16, signed: false }),
        "Int32" | "CInt" => Some(NarrowCRet::Int { bits: 32, signed: true }),
        "UInt32" | "CUInt" => Some(NarrowCRet::Int { bits: 32, signed: false }),
        "Bool" => Some(NarrowCRet::Bool),
        _ => None,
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
    /// Per-parameter bitmask: bit `i` is set iff non-`inout` pointer param `i`'s own shell
    /// handle never escapes or mutates, even if its loaded sub-fields escape (sub-fields are
    /// independently `rc_inc`'d / `mark_rec_shared`'d by `val_borrowed_extract` on escape).
    pub(crate) shell_non_escaping_ro_mask: u64,
    /// True iff this function uses the borrowed calling convention for all non-`inout`
    /// `CowContainer` parameters (external/indirect/trait/closure/FFI/loop-entry functions):
    /// callee emits internal `rc_inc` on escape/return and never drops params, while callers
    /// keep ownership (no caller `rc_inc`, no `dead_move_zero`, caller reclaims fresh temps).
    pub(crate) uses_borrowed_cow_params: bool,
    /// Per-parameter bitmask: bit `i` is set iff this function may return a raw interior/data
    /// pointer derived from parameter `i` (e.g. `Bytes.as_ptr`, `fn raw(b Bytes) Int { bytes_ptr(b) }`).
    /// Callers propagate borrowed parent provenance from `args[i]` into the call result.
    pub(crate) raw_ptr_return_param_mask: u64,
    /// Subset of `raw_ptr_return_param_mask`: bit `i` is set iff the function returns a raw
    /// pointer derived from parameter `i` without otherwise mutating or escaping parameter `i`.
    pub(crate) pure_raw_ptr_return_mask: u64,
    /// Per-parameter bitmask: bit `i` is set iff a raw pointer derived from parameter `i` (or
    /// raw-pointer parameter `i` itself) may escape to raw memory / a non-RO callee / heap store.
    pub(crate) raw_ptr_escape_param_mask: u64,
}

impl FnSig {
    #[inline]
    pub(crate) fn param_is_non_escaping_ro(&self, idx: usize) -> bool {
        idx < 64 && ((self.non_escaping_ro_param_mask >> idx) & 1) != 0
    }

    #[inline]
    pub(crate) fn param_is_shell_non_escaping_ro(&self, idx: usize) -> bool {
        idx < 64 && ((self.shell_non_escaping_ro_mask >> idx) & 1) != 0
    }

    #[inline]
    pub(crate) fn param_returns_raw_ptr(&self, idx: usize) -> bool {
        idx < 64 && ((self.raw_ptr_return_param_mask >> idx) & 1) != 0
    }

    #[inline]
    pub(crate) fn param_pure_returns_raw_ptr(&self, idx: usize) -> bool {
        idx < 64 && ((self.pure_raw_ptr_return_mask >> idx) & 1) != 0
    }

    #[inline]
    pub(crate) fn param_escapes_raw_ptr(&self, idx: usize) -> bool {
        idx < 64 && ((self.raw_ptr_escape_param_mask >> idx) & 1) != 0
    }

    /// True iff `idx` must NOT be treated as non-escaping RO because it escapes a raw pointer
    /// or non-purely returns a raw pointer derived from `idx`.
    #[inline]
    pub(crate) fn param_unsafe_raw_ptr(&self, idx: usize) -> bool {
        self.param_escapes_raw_ptr(idx)
            || (self.param_returns_raw_ptr(idx) && !self.param_pure_returns_raw_ptr(idx))
    }

    /// Single source of truth for whether the callee takes ownership of (and drops on
    /// overwrite/exit) non-`inout` `CowContainer` parameter `idx`. Must agree strictly
    /// between callee (`drop_ir.rs` / `validate.rs` / `rc_cleanup.rs`) and callers
    /// (`drop_ir.rs` / `calls.rs` / `calls_method.rs` / `lower.rs`).
    #[inline]
    pub(crate) fn callee_owns_cow_param(&self, idx: usize) -> bool {
        !self.uses_borrowed_cow_params
            && !super::validate::is_non_escaping_readonly_sig(self)
            && !self.inout_indices.contains(&idx)
            && self.params.get(idx) == Some(&KirScalar::Ptr)
            && !self.param_is_non_escaping_ro(idx)
            && !self.param_returns_raw_ptr(idx)
            && !self.param_escapes_raw_ptr(idx)
    }
}

/// True iff `tn` denotes a Perceus-refcounted Taut closure (`TautObj*` with `TAG_CLOSURE = 11`).
#[inline]
pub(crate) fn is_closure_ty_name(tn: &str) -> bool {
    tn == "Fn" || tn.starts_with("fn(") || tn.starts_with("Closure[")
}

/// Parse `(param_ty_names, ret_ty_name)` from a `fn(P0, P1, ...) Ret` nominal type (handling
/// nested parentheses/brackets). Returns `ret_ty_name = "Unit"` for void `fn(...)`, or `None`
/// if `tn` is not a well-formed `fn(...)` type.
pub(crate) fn extract_fn_sig_ty_names(tn: &str) -> Option<(Vec<String>, String)> {
    let t = tn.trim();
    if !t.starts_with("fn(") {
        return None;
    }
    let mut depth = 0usize;
    let mut close_idx = None;
    let mut params = Vec::new();
    let mut pstart = 3usize;
    for (i, ch) in t.char_indices().skip(2) {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => {
                depth = depth.saturating_sub(1);
                if ch == ')' && depth == 0 {
                    let tail = t[pstart..i].trim();
                    if !tail.is_empty() {
                        params.push(tail.to_string());
                    }
                    close_idx = Some(i);
                    break;
                }
            }
            ',' if depth == 1 => {
                let p = t[pstart..i].trim();
                if !p.is_empty() {
                    params.push(p.to_string());
                }
                pstart = i + 1;
            }
            _ => {}
        }
    }
    let ci = close_idx?;
    let mut rest = t[ci + 1..].trim();
    if let Some(after) = rest.strip_prefix("->") {
        rest = after.trim();
    }
    let ret = if rest.is_empty() || rest == "()" {
        "Unit".to_string()
    } else {
        rest.to_string()
    };
    Some((params, ret))
}

/// True iff `raw` is a plain non-pointer primitive scalar (or `@ffi.repr`/integer `type` alias).
pub(crate) fn is_plain_primitive_scalar_ty(raw: &str, meta: Option<&KovaProgramMeta>) -> bool {
    let t = raw.trim();
    if t.is_empty() {
        return false;
    }
    let short = strip_type_generics(t);
    matches!(
        short.as_str(),
        "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32" | "UInt64"
            | "ISize" | "USize" | "Byte" | "Bool" | "Float" | "Float32" | "Float64" | "Char"
            | "Unit" | "()" | "CSize" | "CChar" | "CSChar" | "CUChar" | "CShort" | "CUShort"
            | "CInt" | "CUInt" | "CLong" | "CULong" | "CLongLong" | "CULongLong" | "NonNegative"
            | "NonZero" | "Positive"
    ) || meta.is_some_and(|m| m.int_scalar_types.contains(t) || m.int_scalar_types.contains(&short))
}

/// Fail-closed check (`DEF-175` P0-1 / P0-3 / P1-1): returns `true` if values of type `raw`
/// could carry a raw pointer (`Ptr`/`MutPtr`/`CStr`) or mutable/indirect handle (`Cell`/`Mutex`/
/// `Channel`/`Fn`/`Closure`/unknown type) capable of returning or stashing a borrowed raw pointer.
pub(crate) fn ty_may_contain_raw_ptr(raw: &str, meta: Option<&KovaProgramMeta>) -> bool {
    fn rec(raw: &str, meta: Option<&KovaProgramMeta>, depth: usize) -> bool {
        if depth > 6 {
            return true;
        }
        let t = raw.trim();
        if t.is_empty() || is_closure_ty_name(t) {
            return true;
        }
        if is_plain_primitive_scalar_ty(t, meta) {
            return false;
        }
        let short = strip_type_generics(t);
        if matches!(short.as_str(), "Text" | "Bytes") {
            return false;
        }
        if short == "List" {
            return extract_generic_arg(t, "List", 0).is_none_or(|e| rec(&e, meta, depth + 1));
        }
        if short == "Option" {
            return extract_generic_arg(t, "Option", 0).is_none_or(|e| rec(&e, meta, depth + 1));
        }
        if short == "Result" {
            return extract_generic_arg(t, "Result", 0).is_none_or(|a| rec(&a, meta, depth + 1))
                || extract_generic_arg(t, "Result", 1).is_none_or(|b| rec(&b, meta, depth + 1));
        }
        if let Some(elems) = super::drop_ir::extract_tuple_elem_types(t) {
            return elems.is_empty() || elems.iter().any(|e| rec(e, meta, depth + 1));
        }
        if let Some(m) = meta {
            if let Some(flds) = m.record_fields.get(t).or_else(|| m.record_fields.get(&short)) {
                return flds.iter().any(|(_, ft)| rec(ft, meta, depth + 1));
            }
            let mut found_enum = false;
            for ((ename, _), vflds) in &m.enum_variant_fields {
                if ename == t || strip_type_generics(ename) == short {
                    found_enum = true;
                    if vflds.iter().any(|ft| rec(ft, meta, depth + 1)) {
                        return true;
                    }
                }
            }
            if found_enum {
                return false;
            }
        }
        true
    }
    rec(raw, meta, 0)
}

/// True iff `name` is a verified `std/ffi/ffi.taut` lexical-scoped zero-copy slice view helper
/// (`D-19` / `E0808`), where `taut-verify` statically forbids escaping the raw slice pointer
/// from the callback AND the monomorphized return type cannot carry a raw pointer (`DEF-175` P0-3).
pub(crate) fn is_std_ffi_scoped_view_fn(
    name: &str,
    sig: Option<&FnSig>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    if !meta.is_some_and(|m| m.std_ffi_scoped_view_fns.contains(name)) {
        return false;
    }
    match sig {
        Some(s) if s.ret == KirRet::Void => true,
        Some(s) if !s.ret_ty_name.is_empty() => !ty_may_contain_raw_ptr(&s.ret_ty_name, meta),
        Some(s) if matches!(s.ret, KirRet::Scalar(KirScalar::I1 | KirScalar::F64)) => true,
        _ => false,
    }
}

/// Fail-closed check (`DEF-175` P1-1): returns `true` iff calling `extern "C"` function with
/// `(eparams, eret)` could stash a tainted raw pointer into a `MutPtr`/struct out-parameter or
/// return it inside a pointer-bearing aggregate (direct `Ptr`/`MutPtr`/`CStr` returns are tracked
/// separately via `tainted_raw_ptrs`).
pub(crate) fn extern_c_call_escapes_raw_ptr(
    eparams: &[String],
    eret: Option<&str>,
    args: &[MirVal],
    val_ty_names: &BTreeMap<MirVal, String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    let any_mut_out = eparams.iter().any(|pt| {
        let s = strip_type_generics(pt);
        s == "MutPtr" || (!matches!(s.as_str(), "Ptr" | "CStr") && ty_may_contain_raw_ptr(pt, meta))
    }) || args.iter().any(|av| {
        val_ty_names
            .get(av)
            .is_some_and(|t| strip_type_generics(t) == "MutPtr")
    });
    if any_mut_out {
        return true;
    }
    match eret {
        None => false,
        Some(r) => {
            let s = strip_type_generics(r);
            let direct_raw = matches!(s.as_str(), "Ptr" | "MutPtr" | "CStr");
            !direct_raw && !is_plain_primitive_scalar_ty(r, meta)
        }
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
    /// Boxed (non-`@ffi.repr` scalar) enum base names (`Option`, `Result`, user ADT enums).
    pub(crate) boxed_enum_names: BTreeSet<String>,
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
        tables.boxed_enum_names.insert("Option".to_string());
        tables.boxed_enum_names.insert("Result".to_string());
        if let Some(m) = meta {
            for (rname, fields) in &m.record_fields {
                tables.record_fields.insert(rname.clone(), fields.clone());
            }
            for tname in &m.int_scalar_types {
                tables.int_scalar_types.insert(tname.clone());
            }
            for (ename, _) in m.enum_variant_fields.keys() {
                if !tables.int_scalar_types.contains(ename) {
                    tables.boxed_enum_names.insert(ename.clone());
                    if let Some(short) = ename.rsplit('.').next() {
                        if !tables.int_scalar_types.contains(short) {
                            tables.boxed_enum_names.insert(short.to_string());
                        }
                    }
                }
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

    /// True iff `ty_name` is a known heap-allocated record OR boxed ADT enum (`ptr[-8]` pre-header).
    pub(crate) fn is_known_heap_record_or_enum(
        &self,
        ty_name: Option<&str>,
        unboxed_scalar_records: &BTreeSet<String>,
    ) -> bool {
        if self.is_known_heap_record(ty_name, unboxed_scalar_records) {
            return true;
        }
        let Some(tn) = ty_name.map(str::trim) else {
            return false;
        };
        if tn.is_empty() {
            return false;
        }
        if tn.starts_with("Tuple[")
            || (tn.starts_with('(') && tn.ends_with(')') && tn.contains(','))
        {
            return true;
        }
        let base = strip_type_generics(tn);
        let short = base.rsplit('.').next().unwrap_or(&base);
        !self.int_scalar_types.contains(&base)
            && !self.int_scalar_types.contains(short)
            && (self.boxed_enum_names.contains(&base) || self.boxed_enum_names.contains(short))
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
        let exact3 = format!("{}.{}", clean, method);
        if let Some(s) = sigs.get(&exact3) {
            return Some(s);
        }
    }
    let suffix = format!("__{}", method);
    sigs.get(method)
        .or_else(|| sigs.iter().find(|(k, _)| k.ends_with(&suffix)).map(|(_, s)| s))
}

/// Visits every local slot name passed as an extra (`pidx >= 1`) `inout` argument on a
/// `MirInst::MethodCall` — checking both `f.call_inout_writebacks[dst]` and resolved
/// `msig.inout_indices` via `val_local_origin` (covering `dyn Interface` and direct MIR calls).
#[allow(clippy::too_many_arguments)]
pub(crate) fn for_each_method_extra_inout_local(
    f: &MirFunction,
    dst: MirVal,
    receiver: MirVal,
    method: &str,
    args: &[MirVal],
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    mut visit: impl FnMut(usize, &str),
) {
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    if let Some(pairs) = f.call_inout_writebacks.get(&dst) {
        for (pidx, sn) in pairs {
            seen.insert(*pidx);
            visit(*pidx, sn.as_str());
        }
    }
    if let Some(msig) =
        resolve_method_sig(sigs, val_ty_names.get(&receiver).map(String::as_str), method)
    {
        for (ai, a) in args.iter().enumerate() {
            let pidx = 1 + ai;
            if msig.inout_indices.contains(&pidx)
                && !seen.contains(&pidx)
                && let Some(ln) = val_local_origin.get(a)
            {
                seen.insert(pidx);
                visit(pidx, ln.as_str());
            }
        }
    }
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

pub(crate) use super::types_infer::infer_func_types;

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
        .any(|inst| !matches!(inst, MirInst::RcMove { .. } | MirInst::DropLocal { .. }))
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
                    .any(|inst| !matches!(inst, MirInst::RcMove { .. } | MirInst::DropLocal { .. }))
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
            | "taut_parse_float"
            | "taut_parse_f32"
            | "kova_taut_parse_float"
            | "kova_taut_parse_f32"
            | "kova_taut_ptr_eq"
            | "kova_taut_text_cmp"
            | "kova_taut_ptr_cmp"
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
            | "taut_rc_is_immortal"
            | "kova_taut_rc_is_immortal"
            | "kova_taut_rec_is_immortal"
    )
}

/// True iff `callee` is a pure read-only, non-escaping Taut builtin or runtime intrinsic
/// (zero heap mutation, zero pointer escape). Used by purity analysis and MVS RC elision.
pub(crate) fn is_readonly_builtin_name(callee: &str) -> bool {
    is_readonly_rt_sym(callee)
        || callee.starts_with("__m__List__len__mono__")
        || callee.starts_with("__m__List__is_empty__mono__")
        || callee.starts_with("__tn_bi_List_len__")
        || callee.starts_with("__tn_bi_List_is_empty__")
        || matches!(
            callee,
            "len"
                | "is_empty"
                | "rc_is_immortal"
                | "__m__Bytes__len"
                | "__m__Bytes__is_empty"
                | "__m__Bytes__read_u16_le"
                | "__m__Bytes__read_u32_le"
                | "__m__Bytes__read_u64_le"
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
                | "parse_int"
                | "parse_float"
                | "parse_f32"
                | "simd_bytes_cmpeq_mask16"
                | "simd_bytes_cmplt_mask16"
                | "simd_bytes_cmpgt_mask16"
                | "ctz"
                | "clz"
                | "popcnt"
                | "bswap16"
                | "bswap32"
                | "bswap64"
                | "rotl64"
                | "rotr64"
                | "__mir_assert"
                | "wrapping_add"
                | "wrapping_sub"
                | "wrapping_mul"
                | "saturating_add"
                | "saturating_sub"
                | "saturating_mul"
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
                | "atomic_load_raw"
        ) || taut_mir::parse_rodata_load_callee(callee).is_some()
            || taut_mir::parse_static_load_callee(callee).is_some()
            || taut_mir::parse_static_addr_callee(callee).is_some()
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

/// Emits a direct `extern "C"` call, explicitly truncating and sign/zero-extending sub-64-bit
/// integer and `Bool` return values so undefined upper bits in `rax`/`x0`/`a0` can never corrupt
/// 64-bit Taut comparisons or arithmetic (`DEF-28`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_extern_c_call<F: FnMut(&str) -> String>(
    out: &mut String,
    fresh: &mut F,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    sym: &str,
    param_tys: &[KirScalar],
    ret_ty: KirRet,
    narrow_ret: Option<NarrowCRet>,
    args: &[MirVal],
) {
    let Some(nr) = narrow_ret else {
        emit_ext_call(
            out,
            fresh,
            used_bcast,
            extern_decls,
            emitted_tys,
            dst,
            sym,
            param_tys,
            ret_ty,
            args,
        );
        return;
    };
    let p_str: Vec<&str> = param_tys.iter().map(|t| t.kir_name()).collect();
    extern_decls.entry(sym.to_string()).or_insert_with(|| {
        format!("extern fn @{}({}) -> (i64) cc(c)", sym, p_str.join(", "))
    });
    let mut cargs = Vec::with_capacity(args.len());
    for (ai, a) in args.iter().enumerate() {
        let want = param_tys.get(ai).copied().unwrap_or(KirScalar::I64);
        let have = emitted_tys.get(a).copied().unwrap_or(want);
        cargs.push(coerce_reg(out, fresh, used_bcast, reg_name(*a), have, want));
    }
    let ro = if is_readonly_rt_sym(sym) { ".readonly" } else { "" };
    let raw_reg = fresh("cabi_raw");
    let _ = writeln!(
        out,
        "    {} = call{}.i64 @{}({})",
        raw_reg,
        ro,
        sym,
        cargs.join(", ")
    );
    match nr {
        NarrowCRet::Int { bits, signed } => {
            let tr_reg = fresh("cabi_tr");
            let ext_op = if signed { "sext.i64" } else { "zext.i64" };
            let _ = writeln!(out, "    {} = trunc.i{} {}", tr_reg, bits, raw_reg);
            let _ = writeln!(out, "    {} = {} {}", reg_name(dst), ext_op, tr_reg);
            emitted_tys.insert(dst, KirScalar::I64);
        }
        NarrowCRet::Bool => {
            let tr_reg = fresh("cabi_tr");
            let u8_reg = fresh("cabi_u8");
            let z_reg = fresh("cabi_z");
            let _ = writeln!(out, "    {} = trunc.i8 {}", tr_reg, raw_reg);
            let _ = writeln!(out, "    {} = zext.i64 {}", u8_reg, tr_reg);
            let _ = writeln!(out, "    {} = const.i64 0", z_reg);
            let _ = writeln!(out, "    {} = icmp.ne.i1 {}, {}", reg_name(dst), u8_reg, z_reg);
            emitted_tys.insert(dst, KirScalar::I1);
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
                    | MirInst::StoreIndex { .. } => return true,
                    MirInst::MethodCall { method, .. }
                        if !matches!(
                            method.as_str(),
                            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits"
                        ) =>
                    {
                        return true;
                    }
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
                MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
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

/// Map a Taut nominal type name + lowered `KirScalar` to the exact KIR type name for `dbg.var`.
pub(crate) fn kir_dbg_type_name(nominal_ty: Option<&str>, scalar: KirScalar) -> &'static str {
    if let Some(tn) = nominal_ty {
        let base = strip_type_generics(tn.trim());
        match base.as_str() {
            "Bool" => return "i1",
            "Int8" | "UInt8" | "Byte" => return "i8",
            "Int16" | "UInt16" => return "i16",
            "Int32" | "UInt32" | "CInt" | "CUInt" => return "i32",
            "Int" | "Int64" | "UInt64" | "ISize" | "USize" | "CSize" => return "i64",
            "Float32" => return "f32",
            "Float" | "Float64" => return "f64",
            _ => {}
        }
    }
    scalar.kir_name()
}

/// Return a clean user-facing DWARF variable name for a MIR param/local, or `None` for
/// compiler-synthesized temporaries (`__*`). Strips alpha-renaming `$N` suffixes cleanly.
pub(crate) fn user_debug_var_display_name(name: &str) -> Option<&str> {
    let trimmed = name.trim();
    if trimmed.is_empty() || trimmed.starts_with("__") {
        return None;
    }
    let base = trimmed.split('$').next().unwrap_or(trimmed);
    if base.is_empty() || base.starts_with("__") {
        None
    } else {
        Some(base)
    }
}

/// Best-effort 1-based source declaration line for a `MirFunction` (fallback `1`).
pub(crate) fn fn_decl_source_line(f: &MirFunction) -> u32 {
    f.val_lines
        .values()
        .copied()
        .filter(|&l| l > 0)
        .min()
        .unwrap_or(1)
}

/// Best-effort 1-based source definition line for local `lname` in `f` (fallback `default_line`).
pub(crate) fn local_def_source_line(f: &MirFunction, lname: &str, default_line: u32) -> u32 {
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst
                && name == lname
                && let Some(&ln) = f.val_lines.get(val)
                && ln > 0
            {
                return ln;
            }
        }
    }
    default_line.max(1)
}

/// Parse a constant 32-bit machine-word directive inside `raw_asm("...")`:
/// accepts `.inst <imm>`, `.word <imm>`, or `.4byte <imm>` (hex `0x...` or decimal `0..=u32::MAX`).
pub(crate) fn parse_raw_asm_word_directive(raw: &str) -> Option<u32> {
    let mut parts = raw.trim().split_whitespace();
    let dir = parts.next()?;
    let imm_raw = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    if !matches!(dir, ".inst" | ".word" | ".4byte") {
        return None;
    }
    let imm = imm_raw.trim_end_matches(';');
    if let Some(hex) = imm.strip_prefix("0x").or_else(|| imm.strip_prefix("0X")) {
        u32::from_str_radix(hex, 16).ok()
    } else {
        imm.parse::<u32>().ok()
    }
}

/// Collect `ConstText` SSA values used EXCLUSIVELY as compile-time metadata arguments
/// (`raw_asm` template string or `__make_closure` symbol name). Skipping runtime emission
/// for these avoids dead `sym_addr`/`kova_taut_text_new` instructions (crucial in `@codegen.naked`!).
pub(crate) fn collect_const_str_only_meta_vals(f: &MirFunction) -> BTreeSet<MirVal> {
    let mut const_strs: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::ConstText { dst, .. } = inst {
                const_strs.insert(*dst);
            }
        }
    }
    if const_strs.is_empty() {
        return const_strs;
    }
    let mut meta_used: BTreeSet<MirVal> = BTreeSet::new();
    let mut non_meta_used: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { callee, args, .. }
                    if matches!(callee.as_str(), "raw_asm" | "__make_closure") && !args.is_empty() =>
                {
                    if const_strs.contains(&args[0]) {
                        meta_used.insert(args[0]);
                    }
                    for a in &args[1..] {
                        if const_strs.contains(a) {
                            non_meta_used.insert(*a);
                        }
                    }
                }
                _ => {
                    super::ssa_opt::visit_inst_uses(inst, |v| {
                        if const_strs.contains(&v) {
                            non_meta_used.insert(v);
                        }
                    });
                }
            }
        }
        super::ssa_opt::visit_term_uses(&bb.term, |v| {
            if const_strs.contains(&v) {
                non_meta_used.insert(v);
            }
        });
    }
    meta_used.retain(|v| !non_meta_used.contains(v));
    meta_used
}

/// Fail-closed check for `@ffi.repr(C)` / `@ffi.packed` / `@ffi.align` structs crossing reachable
/// `extern "C"` boundaries:
/// - By-value `@ffi.repr(C)` structs ALWAYS fail closed (require LLVM's C ABI struct passing).
/// - Pointer boundaries `Ptr[R]` / `MutPtr[R]` are allowed when `R` is strictly opaque in Taut
///   (zero `AllocRecord`/`FieldLoad`/`FieldStore`/`ptr_of`/`mut_ptr_of` on `R`, matching
///   `taut-bindgen import-c` opaque handle patterns), and fail closed whenever Taut constructs
///   or accesses `R`'s layout (since Kova lays out Taut records in 8-byte word slots).
pub(crate) fn validate_c_repr_extern_boundaries(
    funcs: &[&MirFunction],
    meta: &KovaProgramMeta,
) -> Result<(), String> {
    if meta.c_repr_records.is_empty() || meta.extern_fns.is_empty() {
        return Ok(());
    }
    let mut referenced_externs: BTreeSet<&str> = BTreeSet::new();
    let mut materialized_c_recs: BTreeSet<String> = BTreeSet::new();
    let is_c_rec = |tn: &str| -> Option<String> {
        let t = tn.trim();
        let short = strip_type_generics(t);
        if meta.c_repr_records.contains(t) {
            Some(t.to_string())
        } else if meta.c_repr_records.contains(&short) {
            Some(short)
        } else {
            None
        }
    };
    for f in funcs {
        let mut val_rec_ty: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut local_rec_ty: BTreeMap<String, String> = BTreeMap::new();
        for (pname, pty) in &f.params {
            if let Some(r) = is_c_rec(pty) {
                local_rec_ty.insert(pname.clone(), r);
            }
        }
        for (lname, lty) in &f.local_type_names {
            if let Some(r) = is_c_rec(lty) {
                local_rec_ty.insert(lname.clone(), r);
            }
        }
        if let Some(fl) = meta.fn_local_tys.get(&f.name) {
            for (lname, lty) in fl {
                if let Some(r) = is_c_rec(lty) {
                    local_rec_ty.insert(lname.clone(), r);
                }
            }
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::AllocRecord { dst, record, .. } => {
                        if let Some(r) = is_c_rec(record) {
                            materialized_c_recs.insert(r.clone());
                            val_rec_ty.insert(*dst, r);
                        }
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        if let Some(r) = local_rec_ty.get(name) {
                            val_rec_ty.insert(*dst, r.clone());
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(r) = val_rec_ty.get(val) {
                            local_rec_ty.insert(name.clone(), r.clone());
                        }
                    }
                    MirInst::FieldLoad { target, .. } | MirInst::FieldStore { target, .. } => {
                        if let Some(r) = val_rec_ty.get(target) {
                            materialized_c_recs.insert(r.clone());
                        }
                    }
                    MirInst::Call { callee, args, .. } => {
                        if meta.extern_fns.contains_key(callee) {
                            referenced_externs.insert(callee.as_str());
                        }
                        if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                            && let Some(a0) = args.first()
                            && let Some(r) = val_rec_ty.get(a0)
                        {
                            materialized_c_recs.insert(r.clone());
                        }
                    }
                    MirInst::ConstText { val, .. } => {
                        if meta.extern_fns.contains_key(val) {
                            referenced_externs.insert(val.as_str());
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let classify_c_rec_boundary = |ty_name: &str| -> Option<(String, bool)> {
        let t = ty_name.trim();
        if let Some(inner) = t
            .strip_prefix("Ptr[")
            .or_else(|| t.strip_prefix("MutPtr["))
            .and_then(|s| s.strip_suffix(']'))
            .map(str::trim)
        {
            is_c_rec(inner).map(|r| (r, true))
        } else {
            is_c_rec(t).map(|r| (r, false))
        }
    };

    for (ename, (eparams, eret)) in &meta.extern_fns {
        if !referenced_externs.contains(ename.as_str()) {
            continue;
        }
        for ty_name in eparams
            .iter()
            .map(String::as_str)
            .chain(eret.as_deref())
        {
            if let Some((rec_name, is_ptr)) = classify_c_rec_boundary(ty_name) {
                if !is_ptr {
                    return Err(format!(
                        "Kova backend: `extern \"C\" fn {}` crosses a byte-packed `@ffi.repr(C)/@ffi.packed/@ffi.align` struct boundary by value (`{}`) (requires LLVM backend)",
                        ename, rec_name
                    ));
                }
                if materialized_c_recs.contains(&rec_name) {
                    return Err(format!(
                        "Kova backend: `extern \"C\" fn {}` crosses a byte-packed `@ffi.repr(C)/@ffi.packed/@ffi.align` struct pointer boundary (`{}`) with Taut-side struct layout access (requires LLVM backend)",
                        ename, ty_name.trim()
                    ));
                }
            }
        }
    }
    Ok(())
}

