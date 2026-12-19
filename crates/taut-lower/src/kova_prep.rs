//! Kova Backend AST Preprocessing & Program Metadata Extraction.
//!
//! Runs *after* `taut-verify` and `prepare_program_for_codegen_with_hir` (zero impact on
//! verifier soundness):
//! 1. Extracts per-record ordered field layouts (`RecordDecl`), `extern "C"` signatures,
//!    and `@ffi.c_src(...)` / `@ffi.link(...)` metadata.
//! 2. Unwraps verified `unsafe { ... }` blocks into plain `Block`s for SSA MIR lowering.
//! 3. Inline-expands H10 lexical FFI slice/CStr scopes (`with_bytes_slice`, `with_text_cstr`,
//!    `with_list_*_slice`) into zero-copy direct pointer helpers.
//! 4. Lifts non-capturing `ExprKind::Lambda` closures into synthetic top-level `Item::Fn`s
//!    referenced via `__kova_fn_ptr(...)` -> Kova `OP_SYM_ADDR` + `OP_CALL_INDIRECT`!

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use crate::lower_interfaces::{DynInterfaceLayout, VtableSpec};
use crate::mir_prep::{
    collect_user_non_std_ffi_fns, is_std_ffi_source_file, synthesize_record_parser_fn_decl,
    try_rewrite_scoped_ffi_view,
};
use taut_syntax::ast_visit::{
    AstMutVisitor, AstVisitor, collect_pattern_bound_vars, walk_expr, walk_expr_mut, walk_stmt,
    walk_stmt_mut,
};
use taut_syntax::*;

#[derive(Debug, Clone, Default)]
pub struct KovaProgramMeta {
    /// Record name -> ordered `(field_name, base_type_name)` list.
    pub record_fields: BTreeMap<String, Vec<(String, String)>>,
    /// `(enum_name, variant_name)` -> ordered payload field type names.
    pub enum_variant_fields: BTreeMap<(String, String), Vec<String>>,
    /// Function/method name -> exact generic return type string (e.g. `Tuple[A, B]`, `Result[M, Text]`).
    pub fn_ret_tys: BTreeMap<String, String>,
    /// Function/method name -> local variable name -> explicit AST type annotation.
    pub fn_local_tys: BTreeMap<String, BTreeMap<String, String>>,
    /// User `extern "C"` functions -> `(param_type_names, ret_type_name)`.
    pub extern_fns: BTreeMap<String, (Vec<String>, Option<String>)>,
    /// User `extern "C"` functions -> actual C ABI link symbol name (preserves unmangled C symbol when isolated across packages).
    pub extern_fn_link_symbols: BTreeMap<String, String>,
    /// Resolved companion `@ffi.c_src(...)` C/ObjC source files.
    pub c_sources: Vec<PathBuf>,
    /// `@ffi.link("lib")` libraries.
    pub link_libs: Vec<String>,
    /// `@ffi.link(framework = "...")` macOS frameworks.
    pub link_frameworks: Vec<String>,
    /// Functions marked `async fn` (require stackless coroutine frame lowering).
    pub async_fns: BTreeSet<String>,
    /// `@ffi.repr(<IntTy>)` unit enums and integer scalar `type` aliases (represented as `i64`, never `TautObj*`).
    pub int_scalar_types: BTreeSet<String>,
    /// `@ffi.export` / `@ffi.export("custom_sym")` functions -> unprefixed C export symbol name.
    pub ffi_exports: BTreeMap<String, String>,
    /// Pure functions with zero `inout` params (safe to annotate `call.readonly` in KIR).
    pub pure_fns: BTreeSet<String>,
    /// All-scalar non-FFI POD records eligible for contiguous unboxed `TAG_LIST_FLAT_POD` storage
    /// (`record_name` -> 8-byte word count `1..=12`).
    pub flat_pod_records: BTreeMap<String, usize>,
    /// Records with explicit C-ABI byte layout attributes (`@ffi.repr(C)`, `@ffi.packed`, `@ffi.align`).
    pub c_repr_records: BTreeSet<String>,
    /// Subset of `c_repr_records` annotated with `@ffi.packed` or `@ffi.align` (custom byte packing
    /// or alignment that never matches Kova's natural 8-byte word-slot record layout).
    pub packed_or_aligned_c_records: BTreeSet<String>,
    /// Function/method name -> local variable name -> `(elem_base_type_name, fixed_len)` for `[T; N]` stack arrays.
    pub local_fixed_arrays: BTreeMap<String, BTreeMap<String, (String, usize)>>,
    /// `pub` top-level functions (excluded from entry contract `assume.precond` in `--lib` export mode).
    pub pub_fns: BTreeSet<String>,
    /// Verified entry parameter signed range contracts `(param_idx, lo, hi)` from `FnDecl.requires`
    /// and refinement type aliases (`type T = Int where ...`), DEF-145 trust-boundary & `UInt64`-guarded.
    pub fn_entry_param_ranges: BTreeMap<String, Vec<(usize, i64, i64)>>,
    /// Verified entry parameter `!= 0` preconditions (`param_idx`) from `FnDecl.requires` / `where` aliases.
    pub fn_entry_param_nonzero: BTreeMap<String, Vec<usize>>,
    /// Verified `std/ffi/ffi.taut` lexical-scoped slice view functions (`D-19` / `E0808`),
    /// where `taut-verify` statically guarantees callbacks cannot escape the raw slice pointer.
    pub std_ffi_scoped_view_fns: BTreeSet<String>,
    /// Record/enum type names (full, short, and monomorphized base) with custom user `impl Drop`
    /// destructors. Moving-match payload slot-zeroing, POD/unboxed scalar optimizations, and raw
    /// shell-free MUST skip these types.
    pub drop_types: BTreeSet<String>,
    /// Authoritative resolved `ops.Drop` specs propagated from `VerifiedHir` / `PreparedProgram`
    /// keyed by canonical target type name (and unambiguous short / mono names).
    pub drop_impls: BTreeMap<String, taut_syntax::ResolvedDropImpl>,
}

fn is_std_ffi_scoped_view_base_name(name: &str) -> bool {
    let base = name.split("__mono__").next().unwrap_or(name);
    let base = base.rsplit("__").next().unwrap_or(base);
    matches!(
        base,
        "with_bytes_slice"
            | "with_text_cstr"
            | "with_list_i32_slice"
            | "with_list_u32_slice"
            | "with_list_f32_slice"
            | "with_list_i64_slice"
            | "with_list_u64_slice"
            | "with_list_f64_slice"
            | "with_list_int_slice"
            | "with_list_raw_slice"
    )
}

pub fn type_expr_base_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                name.clone()
            } else {
                let inner: Vec<String> = args.iter().map(type_expr_base_name).collect();
                format!("{}[{}]", name, inner.join(", "))
            }
        }
        TypeExpr::Dyn { interface, .. } => interface.clone(),
        TypeExpr::Tuple(elems, _) => {
            if elems.is_empty() {
                "Tuple".to_string()
            } else {
                let inner: Vec<String> = elems.iter().map(type_expr_base_name).collect();
                format!("Tuple[{}]", inner.join(", "))
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            let ps: Vec<String> = params.iter().map(type_expr_base_name).collect();
            match ret {
                Some(r) => format!("fn({}) {}", ps.join(", "), type_expr_base_name(r)),
                None => format!("fn({})", ps.join(", ")),
            }
        }
        TypeExpr::Array { elem, .. } => format!("List[{}]", type_expr_base_name(elem)),
    }
}

pub fn current_target_os_tag(target_spec: Option<&str>) -> &'static str {
    if let Some(t) = target_spec {
        let low = t.to_ascii_lowercase();
        if low.contains("win") {
            return "windows";
        }
        if low.contains("linux") {
            return "linux";
        }
        if low.contains("macos") || low.contains("darwin") {
            return "macos";
        }
    }
    if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    }
}

/// Extract per-record field layouts, `extern "C"` declarations, and `@ffi.c_src`/`@ffi.link`
/// attributes from a verified `Program` (legacy entrypoint with empty pre-resolved `drop_impls`).
pub fn extract_program_meta(prog: &Program, target_os: &str) -> KovaProgramMeta {
    extract_program_meta_with_drops(prog, target_os, &[])
}

/// Extract per-record field layouts, `extern "C"` declarations, `@ffi.c_src`/`@ffi.link`
/// attributes, and canonical resolved `ops.Drop` metadata from a prepared `Program`.
///
/// Pre-populates `meta.drop_types` and `meta.drop_impls` BEFORE classifying `flat_pod_records`
/// so custom-`Drop` scalar records are never flattened into POD layouts (`Phase 4.2b`).
pub fn extract_program_meta_with_drops(
    prog: &Program,
    target_os: &str,
    drop_impls: &[taut_syntax::ResolvedDropImpl],
) -> KovaProgramMeta {
    let mut meta = KovaProgramMeta::default();
    for ds in drop_impls {
        let target_base = &ds.target_type;
        let target_short = target_base
            .split('[')
            .next()
            .unwrap_or(target_base.as_str())
            .rsplit('.')
            .next()
            .unwrap_or(target_base.as_str())
            .to_string();
        meta.drop_types.insert(target_base.clone());
        meta.drop_types.insert(target_short.clone());
        if let Some(mono_base) = target_short.split("__mono__").next() {
            meta.drop_types.insert(mono_base.to_string());
        }
        meta.drop_impls.insert(target_base.clone(), ds.clone());
        meta.drop_impls
            .entry(target_short)
            .or_insert_with(|| ds.clone());
    }
    // Unverified raw-AST fallback (when called directly on an unlowered `Program` without
    // `PreparedProgram::drop_impls`): seed `drop_types` before `Item::Record` classification.
    if drop_impls.is_empty() {
        for item in &prog.items {
            if let Item::Impl(imp) = item
                && imp.interface.as_ref().is_some_and(|iface| {
                    let iname = type_expr_base_name(iface);
                    let ibase = iname.split('[').next().unwrap_or(&iname);
                    taut_syntax::is_drop_trait_name(ibase)
                })
            {
                let target_base = type_expr_base_name(&imp.target_ty);
                let target_short = target_base
                    .split('[')
                    .next()
                    .unwrap_or(&target_base)
                    .rsplit('.')
                    .next()
                    .unwrap_or(&target_base)
                    .to_string();
                meta.drop_types.insert(target_base);
                meta.drop_types.insert(target_short.clone());
                if let Some(mono_base) = target_short.split("__mono__").next() {
                    meta.drop_types.insert(mono_base.to_string());
                }
            }
        }
    }
    let layout_eng = taut_syntax::layout::LayoutEngine::from_program(prog);
    let ty_kova_name = |ty: &TypeExpr| -> String {
        type_expr_base_name(&layout_eng.erase_niche_option_ty(ty))
    };
    // Pre-collect `type` aliases so `extern "C"` signatures (e.g. `type MyI32 = Int32`) and
    // scalar alias sets resolve through multi-hop alias chains before backend lowering (`DEF-28`).
    let mut type_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut alias_preds: BTreeMap<String, Expr> = BTreeMap::new();
    let mut short_alias_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &prog.items {
        if let Item::TypeAlias(ta) = item {
            let target = ty_kova_name(&ta.base);
            type_aliases.insert(ta.name.clone(), target);
            if let Some(pred) = &ta.predicate {
                alias_preds.insert(ta.name.clone(), pred.clone());
            }
            let short = ta.name.rsplit('.').next().unwrap_or(&ta.name).to_string();
            *short_alias_counts.entry(short).or_insert(0) += 1;
        }
    }
    for item in &prog.items {
        if let Item::TypeAlias(ta) = item {
            let short = ta.name.rsplit('.').next().unwrap_or(&ta.name).to_string();
            if short_alias_counts.get(&short).copied().unwrap_or(0) == 1 {
                type_aliases
                    .entry(short.clone())
                    .or_insert_with(|| ty_kova_name(&ta.base));
                if let Some(pred) = &ta.predicate {
                    alias_preds.entry(short).or_insert_with(|| pred.clone());
                }
            }
        }
    }
    let resolve_alias = |raw: String| -> String {
        let mut cur = raw;
        for _ in 0..8 {
            if let Some(next) = type_aliases.get(cur.trim()) {
                if next == &cur {
                    break;
                }
                cur = next.clone();
                continue;
            }
            break;
        }
        cur
    };
    for item in &prog.items {
        match item {
            Item::Record(r) => {
                let fields: Vec<(String, String)> = r
                    .fields
                    .iter()
                    .map(|fd| (fd.name.clone(), ty_kova_name(&fd.ty)))
                    .collect();
                let is_packed_or_aligned = r
                    .attrs
                    .iter()
                    .any(|a| matches!(a.name.as_str(), "ffi.packed" | "ffi.align"));
                let is_ffi_layout = is_packed_or_aligned
                    || r.attrs.iter().any(|a| a.name == "ffi.repr");
                if is_ffi_layout {
                    let short = r.name.rsplit('.').next().unwrap_or(&r.name).to_string();
                    meta.c_repr_records.insert(r.name.clone());
                    meta.c_repr_records.insert(short.clone());
                    if is_packed_or_aligned {
                        meta.packed_or_aligned_c_records.insert(r.name.clone());
                        meta.packed_or_aligned_c_records.insert(short);
                    }
                }
                let all_scalar = !is_ffi_layout
                    && r.type_params.is_empty()
                    && !fields.is_empty()
                    && fields.len() <= 12
                    && !taut_syntax::type_name_matches_drop_set(&r.name, &meta.drop_types)
                    && fields.iter().all(|(_, tn)| {
                        let s = tn.rsplit('.').next().unwrap_or(tn.as_str());
                        matches!(
                            s,
                            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16"
                                | "UInt32" | "UInt64" | "ISize" | "USize" | "Bool" | "Float"
                                | "Float32" | "Float64"
                        )
                    });
                if all_scalar {
                    let short = r.name.rsplit('.').next().unwrap_or(&r.name).to_string();
                    meta.flat_pod_records.insert(r.name.clone(), fields.len());
                    meta.flat_pod_records.entry(short).or_insert(fields.len());
                }
                meta.record_fields.insert(r.name.clone(), fields);
            }
            Item::Enum(e) => {
                if taut_syntax::layout::enum_repr_int_scalar(e).is_some() {
                    let short = e.name.rsplit('.').next().unwrap_or(&e.name).to_string();
                    meta.int_scalar_types.insert(e.name.clone());
                    meta.int_scalar_types.insert(short);
                }
                for v in &e.variants {
                    let vfields: Vec<String> = v
                        .fields
                        .iter()
                        .map(|fd| ty_kova_name(&fd.ty))
                        .collect();
                    meta.enum_variant_fields
                        .insert((e.name.clone(), v.name.clone()), vfields);
                }
            }
            Item::TypeAlias(ta) => {
                let target = resolve_alias(type_expr_base_name(&ta.base));
                let target_short = target
                    .split('[')
                    .next()
                    .unwrap_or(&target)
                    .rsplit('.')
                    .next()
                    .unwrap_or(&target);
                if matches!(
                    target_short,
                    "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32"
                        | "UInt64" | "Byte" | "ISize" | "USize" | "CSize" | "CChar" | "CSChar"
                        | "CUChar" | "CShort" | "CUShort" | "CInt" | "CUInt" | "CLong" | "CULong"
                        | "CLongLong" | "CULongLong" | "NonNegative" | "NonZero" | "Positive"
                ) {
                    let short = ta.name.rsplit('.').next().unwrap_or(&ta.name).to_string();
                    meta.int_scalar_types.insert(ta.name.clone());
                    meta.int_scalar_types.insert(short);
                }
            }
            Item::ExternFn(ef) => {
                let params: Vec<String> = ef
                    .params
                    .iter()
                    .map(|p| resolve_alias(ty_kova_name(&p.ty)))
                    .collect();
                let ret = ef.ret_ty.as_ref().map(|rt| resolve_alias(ty_kova_name(rt)));
                meta.extern_fns.insert(ef.name.clone(), (params, ret));
                meta.extern_fn_link_symbols
                    .insert(ef.name.clone(), ef.link_symbol().to_string());
                collect_ffi_attrs(&ef.attrs, ef.span.file_id, prog, target_os, &mut meta);
            }
            Item::Fn(f) => {
                if f.is_pub {
                    meta.pub_fns.insert(f.name.clone());
                }
                if f.is_async {
                    meta.async_fns.insert(f.name.clone());
                }
                if f.is_pure && f.params.iter().all(|p| !p.is_inout) {
                    meta.pure_fns.insert(f.name.clone());
                }
                if is_std_ffi_scoped_view_base_name(&f.name)
                    && is_std_ffi_source_file(prog, f.span.file_id)
                {
                    meta.std_ffi_scoped_view_fns.insert(f.name.clone());
                }
                if let Some(export_sym) = taut_syntax::layout::extract_export_name(&f.attrs, &f.name) {
                    meta.ffi_exports.insert(f.name.clone(), export_sym);
                }
                extract_fn_entry_contracts(
                    f,
                    &f.name,
                    &type_aliases,
                    &alias_preds,
                    prog.target_cfg.pointer_width,
                    &mut meta,
                );
                collect_ffi_attrs(&f.attrs, f.span.file_id, prog, target_os, &mut meta);
                if let Some(rt) = &f.ret_ty {
                    meta.fn_ret_tys
                        .insert(f.name.clone(), ty_kova_name(rt));
                }
                let mut locals = BTreeMap::new();
                let mut fixed_arrs = BTreeMap::new();
                collect_block_local_tys(&f.body, &layout_eng, &mut locals);
                collect_block_local_fixed_arrays(&f.body, &layout_eng, &locals, &mut fixed_arrs);
                if !locals.is_empty() {
                    meta.fn_local_tys.insert(f.name.clone(), locals);
                }
                if !fixed_arrs.is_empty() {
                    meta.local_fixed_arrays.insert(f.name.clone(), fixed_arrs);
                }
            }
            Item::Impl(imp) => {
                let target_base = type_expr_base_name(&imp.target_ty);
                let target_short = target_base
                    .split('[')
                    .next()
                    .unwrap_or(&target_base)
                    .rsplit('.')
                    .next()
                    .unwrap_or(&target_base)
                    .to_string();
                for m in &imp.methods {
                    collect_ffi_attrs(&m.attrs, m.span.file_id, prog, target_os, &mut meta);
                    let mangled = format!("__m__{}__{}", target_short, m.name);
                    if m.is_pub {
                        meta.pub_fns.insert(mangled.clone());
                    }
                    if m.is_async {
                        meta.async_fns.insert(mangled.clone());
                    }
                    if m.is_pure && m.params.iter().all(|p| !p.is_inout) {
                        meta.pure_fns.insert(mangled.clone());
                    }
                    extract_fn_entry_contracts(
                        m,
                        &mangled,
                        &type_aliases,
                        &alias_preds,
                        prog.target_cfg.pointer_width,
                        &mut meta,
                    );
                    if let Some(rt) = &m.ret_ty {
                        let rts = ty_kova_name(rt);
                        meta.fn_ret_tys.insert(mangled.clone(), rts.clone());
                        meta.fn_ret_tys.entry(m.name.clone()).or_insert(rts);
                    }
                    let mut locals = BTreeMap::new();
                    let mut fixed_arrs = BTreeMap::new();
                    collect_block_local_tys(&m.body, &layout_eng, &mut locals);
                    collect_block_local_fixed_arrays(&m.body, &layout_eng, &locals, &mut fixed_arrs);
                    if !locals.is_empty() {
                        meta.fn_local_tys.insert(mangled.clone(), locals);
                    }
                    if !fixed_arrs.is_empty() {
                        meta.local_fixed_arrays.insert(mangled, fixed_arrs);
                    }
                }
            }
            _ => {}
        }
    }
    meta
}

fn expr_implies_var_nonzero(expr: &Expr, var: &str) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => expr_implies_var_nonzero(left, var) || expr_implies_var_nonzero(right, var),
        ExprKind::Binary {
            op: BinOp::Ne,
            left,
            right,
        } => {
            (matches!(&left.kind, ExprKind::Ident(s) if s == var)
                && matches!(&right.kind, ExprKind::Int(0)))
                || (matches!(&right.kind, ExprKind::Ident(s) if s == var)
                    && matches!(&left.kind, ExprKind::Int(0)))
        }
        _ => false,
    }
}

fn extract_fn_entry_contracts(
    f: &FnDecl,
    key_name: &str,
    type_aliases: &BTreeMap<String, String>,
    alias_preds: &BTreeMap<String, Expr>,
    pointer_width: usize,
    meta: &mut KovaProgramMeta,
) {
    let has_ffi_export = f.attrs.iter().any(|a| a.name == "ffi.export");
    let has_naked = taut_syntax::has_codegen_naked_attr(&f.attrs);
    let has_used_attr = taut_syntax::has_codegen_used_attr(&f.attrs);
    // DEF-145 trust-boundary guard: never trust contracts across external/FFI/unsafe/entry boundaries.
    if has_naked
        || f.is_unsafe
        || f.is_test
        || f.is_async
        || f.name == "main"
        || f.name.starts_with("__")
        || has_ffi_export
        || has_used_attr
    {
        return;
    }

    let mut ranges: Vec<(usize, i64, i64)> = Vec::new();
    let mut nonzeros: Vec<usize> = Vec::new();

    for (idx, p) in f.params.iter().enumerate() {
        if p.is_inout {
            continue;
        }
        let mut cur_ty = type_expr_base_name(&p.ty);
        let mut req_bounds = taut_syntax::ast_helpers::IntRangeBounds::default();
        let mut is_nz = false;
        for _ in 0..8 {
            let trimmed = cur_ty.trim();
            if let Some(pred) = alias_preds.get(trimmed) {
                taut_syntax::ast_helpers::extract_int_bounds_for_var(pred, "self", &mut req_bounds);
                if expr_implies_var_nonzero(pred, "self") {
                    is_nz = true;
                }
            }
            if let Some(next) = type_aliases.get(trimmed)
                && next != trimmed
            {
                cur_ty = next.clone();
                continue;
            }
            break;
        }
        if !matches!(
            cur_ty.as_str(),
            "Int"
                | "Int64"
                | "ISize"
                | "UInt64"
                | "USize"
                | "Int8"
                | "UInt8"
                | "Byte"
                | "Int16"
                | "UInt16"
                | "Int32"
                | "UInt32"
                | "Bool"
        ) {
            continue;
        }
        for req in &f.requires {
            taut_syntax::ast_helpers::extract_int_bounds_for_var(req, &p.name, &mut req_bounds);
            if expr_implies_var_nonzero(req, &p.name) {
                is_nz = true;
            }
        }
        let is_u64 = cur_ty == "UInt64" || (cur_ty == "USize" && pointer_width != 32);
        // DEF-145: For `UInt64`/`USize`, values >= 2^63 have sign bit 1 and compare negative
        // under signed `icmp.sge`/`sle`. Only emit signed range assumptions when an explicit
        // upper bound `0 <= hi <= i64::MAX` proves the bit pattern is non-negative!
        let mut emitted_range: Option<(i64, i64)> = None;
        if is_u64 {
            if let Some(rhi) = req_bounds.max
                && rhi >= 0
            {
                let lo = req_bounds.min.unwrap_or(0).max(0);
                if lo <= rhi {
                    emitted_range = Some((lo, rhi));
                }
            }
        } else {
            let lo = req_bounds.min.unwrap_or(i64::MIN);
            let hi = req_bounds.max.unwrap_or(i64::MAX);
            if lo <= hi && (lo > i64::MIN || hi < i64::MAX) {
                emitted_range = Some((lo, hi));
            }
        }
        if let Some((lo, hi)) = emitted_range {
            ranges.push((idx, lo, hi));
            if is_nz && lo <= 0 && hi >= 0 {
                nonzeros.push(idx);
            }
        } else if is_nz {
            nonzeros.push(idx);
        }
    }

    if !ranges.is_empty() {
        meta.fn_entry_param_ranges.insert(key_name.to_string(), ranges);
    }
    if !nonzeros.is_empty() {
        meta.fn_entry_param_nonzero
            .insert(key_name.to_string(), nonzeros);
    }
}

fn collect_block_local_tys(
    block: &Block,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    out: &mut BTreeMap<String, String>,
) {
    struct LocalTyCollector<'a> {
        layout_eng: &'a taut_syntax::layout::LayoutEngine,
        out: &'a mut BTreeMap<String, String>,
        seen: BTreeSet<String>,
        ambiguous: BTreeSet<String>,
    }
    impl LocalTyCollector<'_> {
        fn note(&mut self, name: &str, ty: Option<&TypeExpr>) {
            if name == "_" {
                return;
            }
            if !self.seen.insert(name.to_string()) {
                // Bound in multiple lexical scopes (e.g. `Some(ev)` and `let (ek, ev) = ...`):
                // MIR alpha-renames them (`ev` vs `ev$0`), so never emit an un-disambiguated slot type.
                self.ambiguous.insert(name.to_string());
                self.out.remove(name);
                return;
            }
            if let Some(t) = ty {
                self.out.insert(
                    name.to_string(),
                    type_expr_base_name(&self.layout_eng.erase_niche_option_ty(t)),
                );
            }
        }
    }
    impl<'ast> AstVisitor<'ast> for LocalTyCollector<'_> {
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::Ghost { .. } => return,
                Stmt::Let { name, ty, .. } => self.note(name, ty.as_ref()),
                Stmt::LetTuple { names, ty, .. } => {
                    let resolved_ty =
                        ty.as_ref().map(|t| self.layout_eng.resolve_transparent_alias(t));
                    let elem_tys: Option<&[TypeExpr]> = match resolved_ty.as_ref() {
                        Some(TypeExpr::Tuple(ts, _)) => Some(ts.as_slice()),
                        _ => None,
                    };
                    for (idx, n) in names.iter().enumerate() {
                        self.note(n, elem_tys.and_then(|ts| ts.get(idx)));
                    }
                }
                Stmt::LetRecord { fields, .. } => {
                    for (_, bname, _) in fields {
                        self.note(bname, None);
                    }
                }
                Stmt::For { binding, .. } => match binding {
                    ForBinding::Ident(n) => self.note(n, None),
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            self.note(n, None);
                        }
                    }
                },
                _ => {}
            }
            walk_stmt(self, stmt);
        }

        fn visit_expr(&mut self, expr: &'ast Expr) {
            if let ExprKind::Match { scrutinee, arms } = &expr.kind {
                self.visit_expr(scrutinee);
                for arm in arms {
                    let mut pvars = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut pvars);
                    }
                    for v in pvars {
                        self.note(&v, None);
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                }
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut c = LocalTyCollector {
        layout_eng,
        out,
        seen: BTreeSet::new(),
        ambiguous: BTreeSet::new(),
    };
    c.visit_block(block);
    for dup in c.ambiguous {
        c.out.remove(&dup);
    }
}

fn infer_array_repeat_elem_ty(
    expr: &Expr,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    local_tys: &BTreeMap<String, String>,
) -> Option<String> {
    match &expr.kind {
        ExprKind::Int(_) => Some("Int".to_string()),
        ExprKind::Bool(_) => Some("Bool".to_string()),
        ExprKind::Float(_) => Some("Float64".to_string()),
        ExprKind::Cast { ty, .. } => {
            Some(type_expr_base_name(&layout_eng.erase_niche_option_ty(ty)))
        }
        ExprKind::Unary { expr: inner, .. } => {
            infer_array_repeat_elem_ty(inner, layout_eng, local_tys)
        }
        ExprKind::Ident(id) => local_tys.get(id).cloned(),
        _ => None,
    }
}

fn collect_block_local_fixed_arrays(
    block: &Block,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    local_tys: &BTreeMap<String, String>,
    out: &mut BTreeMap<String, (String, usize)>,
) {
    struct FixedArrayCollector<'a> {
        layout_eng: &'a taut_syntax::layout::LayoutEngine,
        local_tys: &'a BTreeMap<String, String>,
        out: &'a mut BTreeMap<String, (String, usize)>,
        seen: BTreeSet<String>,
        ambiguous: BTreeSet<String>,
    }
    impl<'ast> AstVisitor<'ast> for FixedArrayCollector<'_> {
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::Ghost { .. } => return,
                Stmt::Let { name, ty, value, .. } => {
                    if name != "_" {
                        if !self.seen.insert(name.clone()) {
                            self.ambiguous.insert(name.clone());
                            self.out.remove(name);
                        } else if let Some(TypeExpr::Array { elem, len, .. }) = ty {
                            self.out.insert(
                                name.clone(),
                                (
                                    type_expr_base_name(&self.layout_eng.erase_niche_option_ty(elem)),
                                    *len,
                                ),
                            );
                        } else if let ExprKind::ArrayRepeat { value: elem_v, len } = &value.kind {
                            if let Some(et) =
                                infer_array_repeat_elem_ty(elem_v, self.layout_eng, self.local_tys)
                            {
                                self.out.insert(name.clone(), (et, *len));
                            }
                        } else if let ExprKind::Ident(src) = &value.kind
                            && !self.ambiguous.contains(src)
                            && let Some(spec) = self.out.get(src).cloned()
                        {
                            self.out.insert(name.clone(), spec);
                        }
                    }
                    self.visit_expr(value);
                    return;
                }
                _ => {}
            }
            walk_stmt(self, stmt);
        }

        fn visit_expr(&mut self, expr: &'ast Expr) {
            if matches!(expr.kind, ExprKind::Lambda { .. }) {
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut c = FixedArrayCollector {
        layout_eng,
        local_tys,
        out,
        seen: BTreeSet::new(),
        ambiguous: BTreeSet::new(),
    };
    c.visit_block(block);
    for dup in c.ambiguous {
        c.out.remove(&dup);
    }
}

fn collect_ffi_attrs(
    attrs: &[Attr],
    span_fid: u32,
    prog: &Program,
    target_os: &str,
    meta: &mut KovaProgramMeta,
) {
    for lib in taut_syntax::layout::extract_link_libs_for_os(attrs, target_os) {
        if !meta.link_libs.contains(&lib) {
            meta.link_libs.push(lib);
        }
    }
    for fw in taut_syntax::layout::extract_link_frameworks_for_os(attrs, target_os) {
        if !meta.link_frameworks.contains(&fw) {
            meta.link_frameworks.push(fw);
        }
    }
    let src_dir = prog
        .source_files
        .get(span_fid as usize)
        .and_then(|sf| Path::new(sf).parent().map(|p| p.to_path_buf()));
    for rel in taut_syntax::layout::extract_c_sources_for_os(attrs, target_os) {
        let candidate = if let Some(dir) = &src_dir {
            let p = dir.join(&rel);
            if p.exists() { p } else { PathBuf::from(&rel) }
        } else {
            PathBuf::from(&rel)
        };
        let canon = fs::canonicalize(&candidate).unwrap_or(candidate);
        if !meta.c_sources.contains(&canon) {
            meta.c_sources.push(canon);
        }
    }
}

struct KovaAstPrep {
    counter: usize,
    lifted_fns: Vec<Item>,
    vtable_ids: BTreeMap<String, i64>,
    records: BTreeMap<String, RecordDecl>,
    alias_preds: BTreeMap<String, Expr>,
    generated_parsers: BTreeSet<String>,
    user_non_std_ffi_fns: BTreeSet<String>,
}

impl KovaAstPrep {
    fn new(
        vtable_ids: BTreeMap<String, i64>,
        records: BTreeMap<String, RecordDecl>,
        alias_preds: BTreeMap<String, Expr>,
        user_non_std_ffi_fns: BTreeSet<String>,
    ) -> Self {
        Self {
            counter: 0,
            lifted_fns: Vec::new(),
            vtable_ids,
            records,
            alias_preds,
            generated_parsers: BTreeSet::new(),
            user_non_std_ffi_fns,
        }
    }

    fn ensure_record_parser(&mut self, rname: &str, span: Span) -> Option<String> {
        let rec = self.records.get(rname)?.clone();
        let pname = format!("__kova_parse__{}", rname);
        if !self.generated_parsers.insert(rname.to_string()) {
            return Some(pname);
        }
        let fields: Vec<(String, TypeExpr, Vec<Expr>)> = rec
            .fields
            .iter()
            .map(|fd| {
                let mut preds = Vec::new();
                if let TypeExpr::Named { name: tname, .. } = &fd.ty
                    && let Some(ap) = self.alias_preds.get(tname)
                {
                    preds.push(ap.clone());
                }
                if let Some(fp) = &fd.predicate {
                    preds.push(fp.clone());
                }
                (fd.name.clone(), fd.ty.clone(), preds)
            })
            .collect();
        self.lifted_fns.push(Item::Fn(synthesize_record_parser_fn_decl(
            pname.clone(),
            rname,
            &fields,
            &rec.where_clauses,
            span,
        )));
        Some(pname)
    }

    fn fresh_id(&mut self) -> usize {
        let n = self.counter;
        self.counter += 1;
        n
    }
}

impl AstMutVisitor for KovaAstPrep {
    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        if matches!(stmt, Stmt::Ghost { .. }) {
            return;
        }
        walk_stmt_mut(self, stmt);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        let span = expr.span;

        // 1. Intercept `__box_dyn`, `c_fn_ptr`, and auto-derived `Record.parse(...)`.
        if let ExprKind::Call { callee, args } = &mut expr.kind {
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "__box_dyn")
                && args.len() == 3
                && let ExprKind::Str(vsym) = &args[1].value.kind
                && let Some(&vtid) = self.vtable_ids.get(vsym)
            {
                self.visit_expr_mut(&mut args[0].value);
                self.visit_expr_mut(&mut args[2].value);
                callee.kind = ExprKind::Ident("__kova_box_dyn".to_string());
                args[1].value = Expr::new(ExprKind::Int(vtid), span);
                return;
            }
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "c_fn_ptr")
                && args.len() == 1
                && let ExprKind::Ident(target_fn) = &args[0].value.kind
            {
                let tname = target_fn.clone();
                callee.kind = ExprKind::Ident("__kova_fn_ptr".to_string());
                args[0].value = Expr::new(ExprKind::Str(tname), span);
                return;
            }
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "parse"
                && let ExprKind::Ident(rname) = &target.kind
                && let Some(rec) = self.records.get(rname)
                && rec.fields.len() == args.len()
            {
                let rname_owned = rname.clone();
                for a in args.iter_mut() {
                    self.visit_expr_mut(&mut a.value);
                }
                if let Some(pname) = self.ensure_record_parser(&rname_owned, span) {
                    callee.kind = ExprKind::Ident(pname);
                    return;
                }
            }
        }

        // 2. Intercept H10 scoped FFI views BEFORE lifting their lambda argument,
        //    honoring the `DEF-175` `user_non_std_ffi_fns` guard.
        let mut next_id = self.counter;
        let user_fns = std::mem::take(&mut self.user_non_std_ffi_fns);
        let rewrote_ffi =
            try_rewrite_scoped_ffi_view(expr, &user_fns, "__kova", false, &mut next_id, |e| {
                self.visit_expr_mut(e);
            });
        self.user_non_std_ffi_fns = user_fns;
        if rewrote_ffi {
            self.counter = next_id;
            return;
        }

        // 3. Unwrap verified `unsafe { ... }` blocks and lift non-capturing lambdas.
        //    `ExprKind::Wrapping` is preserved (`DEF-180`) via `walk_expr_mut`.
        match &mut expr.kind {
            ExprKind::Unsafe(b) => {
                let mut inner_b = b.clone();
                self.visit_block_mut(&mut inner_b);
                expr.kind = ExprKind::Block(inner_b);
            }
            ExprKind::Lambda {
                params,
                ret_ty,
                body,
            } => {
                let mut body_expr = (**body).clone();
                self.visit_expr_mut(&mut body_expr);
                let lid = self.fresh_id();
                let lname = format!("__kova_lambda_{}", lid);
                let fn_params: Vec<ParamDecl> = params
                    .iter()
                    .map(|p| ParamDecl {
                        is_inout: false,
                        is_comptime: false,
                        is_variadic: false,
                        name: p.name.clone(),
                        ty: p.ty.clone().unwrap_or(TypeExpr::Named {
                            name: "Int".to_string(),
                            version: None,
                            args: vec![],
                            span: p.span,
                        }),
                        predicate: None,
                        default: None,
                        span: p.span,
                    })
                    .collect();
                let ret_t = ret_ty.clone().or(Some(TypeExpr::Named {
                    name: "Int".to_string(),
                    version: None,
                    args: vec![],
                    span,
                }));
                let body_blk = match body_expr.kind {
                    ExprKind::Block(b) => b,
                    _ => Block {
                        stmts: vec![],
                        tail: Some(Box::new(body_expr)),
                        span,
                    },
                };
                self.lifted_fns.push(Item::Fn(FnDecl {
                    attrs: vec![],
                    is_pub: false,
                    is_pub_pkg: false,
                    is_pure: false,
                    is_async: false,
                    is_test: false,
                    is_unsafe: false,
                    is_comptime: false,
                    is_ghost: false,
                    name: lname.clone(),
                    type_params: vec![],
                    type_param_bounds: BTreeMap::new(),
                    type_param_where: BTreeMap::new(),
                    params: fn_params,
                    ret_ty: ret_t,
                    effects: vec![],
                    requires: vec![],
                    ensures: vec![],
                    decreases: vec![],
                    body: body_blk,
                    span,
                }));
                expr.kind = ExprKind::Call {
                    callee: Box::new(Expr::new(
                        ExprKind::Ident("__kova_fn_ptr".to_string()),
                        span,
                    )),
                    args: vec![CallArg {
                        name: None,
                        value: Expr::new(ExprKind::Str(lname), span),
                    }],
                };
            }
            _ => walk_expr_mut(self, expr),
        }
    }
}

fn synthesize_dyn_dispatch_fns(
    vtables: &[VtableSpec],
    dyn_interfaces: &BTreeMap<String, DynInterfaceLayout>,
) -> Vec<Item> {
    let mut out = Vec::new();
    let span = Span::default();
    let int_ty = TypeExpr::Named {
        name: "Int".to_string(),
        version: None,
        args: vec![],
        span,
    };
    for (iname, layout) in dyn_interfaces {
        let impls: Vec<(i64, &VtableSpec)> = vtables
            .iter()
            .enumerate()
            .filter(|(_, vt)| vt.interface == *iname)
            .map(|(i, vt)| (i as i64, vt))
            .collect();
        if impls.is_empty() {
            continue;
        }
        for dm in &layout.methods {
            let fn_name = format!("__m__{}__{}", iname, dm.name);
            let mut params = Vec::with_capacity(1 + dm.param_tys.len());
            params.push(ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: "__dyn_self".to_string(),
                ty: int_ty.clone(),
                predicate: None,
                default: None,
                span,
            });
            for (pi, pty) in dm.param_tys.iter().enumerate() {
                params.push(ParamDecl {
                    is_inout: dm.params_inout.get(pi).copied().unwrap_or(false),
                    is_comptime: false,
                    is_variadic: false,
                    name: format!("__a{}", pi),
                    ty: pty.clone(),
                    predicate: None,
                    default: None,
                    span,
                });
            }
            let stmts = vec![
                Stmt::Let {
                    is_mut: dm.is_inout_self,
                    name: "__data".to_string(),
                    ty: None,
                    value: Expr::new(
                        ExprKind::Call {
                            callee: Box::new(Expr::new(
                                ExprKind::Ident("__kova_dyn_data".to_string()),
                                span,
                            )),
                            args: vec![CallArg {
                                name: None,
                                value: Expr::new(ExprKind::Ident("__dyn_self".to_string()), span),
                            }],
                        },
                        span,
                    ),
                    span,
                },
                Stmt::Let {
                    is_mut: false,
                    name: "__vtid".to_string(),
                    ty: None,
                    value: Expr::new(
                        ExprKind::Call {
                            callee: Box::new(Expr::new(
                                ExprKind::Ident("__kova_dyn_vtid".to_string()),
                                span,
                            )),
                            args: vec![CallArg {
                                name: None,
                                value: Expr::new(ExprKind::Ident("__dyn_self".to_string()), span),
                            }],
                        },
                        span,
                    ),
                    span,
                },
            ];

            let mut chain: Option<Expr> = None;
            for (vtid, vt) in impls.iter().rev() {
                let Some(concrete_fn) = vt.fn_names.get(dm.slot_idx) else {
                    continue;
                };
                let mut call_args = Vec::with_capacity(1 + dm.param_tys.len());
                call_args.push(CallArg {
                    name: None,
                    value: Expr::new(ExprKind::Ident("__data".to_string()), span),
                });
                for pi in 0..dm.param_tys.len() {
                    call_args.push(CallArg {
                        name: None,
                        value: Expr::new(ExprKind::Ident(format!("__a{}", pi)), span),
                    });
                }
                let call_expr = Expr::new(
                    ExprKind::Call {
                        callee: Box::new(Expr::new(ExprKind::Ident(concrete_fn.clone()), span)),
                        args: call_args,
                    },
                    span,
                );
                let then_block = if dm.is_inout_self {
                    let mut bs = Vec::new();
                    let ret_var = "__dyn_ret".to_string();
                    bs.push(Stmt::Let {
                        is_mut: false,
                        name: ret_var.clone(),
                        ty: None,
                        value: call_expr,
                        span,
                    });
                    bs.push(Stmt::Expr {
                        is_discard: false,
                        expr: Expr::new(
                            ExprKind::Call {
                                callee: Box::new(Expr::new(
                                    ExprKind::Ident("__kova_dyn_set_data".to_string()),
                                    span,
                                )),
                                args: vec![
                                    CallArg {
                                        name: None,
                                        value: Expr::new(
                                            ExprKind::Ident("__dyn_self".to_string()),
                                            span,
                                        ),
                                    },
                                    CallArg {
                                        name: None,
                                        value: Expr::new(ExprKind::Ident("__data".to_string()), span),
                                    },
                                ],
                            },
                            span,
                        ),
                        span,
                    });
                    Block {
                        stmts: bs,
                        tail: Some(Box::new(Expr::new(ExprKind::Ident(ret_var), span))),
                        span,
                    }
                } else {
                    Block {
                        stmts: vec![],
                        tail: Some(Box::new(call_expr)),
                        span,
                    }
                };
                let cond = Expr::new(
                    ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr::new(ExprKind::Ident("__vtid".to_string()), span)),
                        right: Box::new(Expr::new(ExprKind::Int(*vtid), span)),
                    },
                    span,
                );
                let else_branch = chain.map(Box::new).or_else(|| {
                    Some(Box::new(Expr::new(
                        ExprKind::Block(Block {
                            stmts: vec![],
                            tail: Some(Box::new(Expr::new(ExprKind::Int(0), span))),
                            span,
                        }),
                        span,
                    )))
                });
                chain = Some(Expr::new(
                    ExprKind::If {
                        cond: Box::new(cond),
                        then_block,
                        else_branch,
                    },
                    span,
                ));
            }

            out.push(Item::Fn(FnDecl {
                attrs: vec![],
                is_pub: false,
                is_pub_pkg: false,
                is_pure: false,
                is_async: false,
                is_test: false,
                is_unsafe: false,
                is_comptime: false,
                is_ghost: false,
                name: fn_name,
                type_params: vec![],
                type_param_bounds: BTreeMap::new(),
                type_param_where: BTreeMap::new(),
                params,
                ret_ty: dm.ret_ty.clone(),
                effects: vec![],
                requires: vec![],
                ensures: vec![],
                decreases: vec![],
                body: Block {
                    stmts,
                    tail: chain.map(Box::new),
                    span,
                },
                span,
            }));
        }
    }
    out
}

/// Post-verification AST preprocessing for the Kova backend:
/// unwraps `unsafe` blocks, inline-expands H10 lexical FFI scopes, lowers `__box_dyn` +
/// `dyn` vtable dispatchers, auto-derived `Record.parse`, and lifts lambdas.
pub fn preprocess_program_for_kova(
    prog: &mut Program,
    vtables: &[VtableSpec],
    dyn_interfaces: &BTreeMap<String, DynInterfaceLayout>,
) {
    let mut vtable_ids = BTreeMap::new();
    for (idx, vt) in vtables.iter().enumerate() {
        vtable_ids.insert(vt.sym_name.clone(), idx as i64);
    }
    let mut records = BTreeMap::new();
    let mut alias_preds = BTreeMap::new();
    for item in &prog.items {
        match item {
            Item::Record(r) => {
                records.insert(r.name.clone(), r.clone());
            }
            Item::TypeAlias(ta) => {
                if let Some(p) = &ta.predicate {
                    alias_preds.insert(ta.name.clone(), p.clone());
                }
            }
            _ => {}
        }
    }
    let user_non_std_ffi_fns = collect_user_non_std_ffi_fns(prog);
    let mut prep = KovaAstPrep::new(vtable_ids, records, alias_preds, user_non_std_ffi_fns);
    for item in &mut prog.items {
        if let Item::Fn(f) = item {
            prep.visit_block_mut(&mut f.body);
        }
    }
    prog.items.extend(prep.lifted_fns);
    prog.items.extend(synthesize_dyn_dispatch_fns(vtables, dyn_interfaces));
}
