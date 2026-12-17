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
}

fn is_std_ffi_source_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| p.ends_with("std/ffi/ffi.taut") || p.ends_with("std\\ffi\\ffi.taut"))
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
/// attributes from a verified `Program`.
pub fn extract_program_meta(prog: &Program, target_os: &str) -> KovaProgramMeta {
    let mut meta = KovaProgramMeta::default();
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
                let is_ffi_layout = r.attrs.iter().any(|a| {
                    matches!(a.name.as_str(), "ffi.repr" | "ffi.packed" | "ffi.align")
                });
                if is_ffi_layout {
                    let short = r.name.rsplit('.').next().unwrap_or(&r.name).to_string();
                    meta.c_repr_records.insert(r.name.clone());
                    meta.c_repr_records.insert(short);
                }
                let all_scalar = !is_ffi_layout
                    && r.type_params.is_empty()
                    && !fields.is_empty()
                    && fields.len() <= 12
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
    meta: &mut KovaProgramMeta,
) {
    let has_ffi_export = f.attrs.iter().any(|a| a.name == "ffi.export");
    let has_naked = f.attrs.iter().any(|a| a.name == "ffi.naked");
    let has_unverified_attr = f.attrs.iter().any(|a| {
        matches!(
            a.name.as_str(),
            "verify.skip" | "verify.trusted" | "verify.assume"
        )
    });
    let has_used_attr = taut_syntax::has_codegen_used_attr(&f.attrs);
    // DEF-145 trust-boundary guard: never trust contracts across external/FFI/unsafe/entry boundaries.
    if has_naked
        || f.is_unsafe
        || f.is_test
        || f.is_async
        || f.name == "main"
        || f.name.starts_with("__")
        || has_ffi_export
        || has_unverified_attr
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
        let is_u64 = matches!(cur_ty.as_str(), "UInt64" | "USize");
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
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut ambiguous: BTreeSet<String> = BTreeSet::new();
    collect_block_local_tys_scoped(block, layout_eng, out, &mut seen, &mut ambiguous);
    for dup in ambiguous {
        out.remove(&dup);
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
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut ambiguous: BTreeSet<String> = BTreeSet::new();
    collect_block_fixed_arrays_scoped(block, layout_eng, local_tys, out, &mut seen, &mut ambiguous);
    for dup in ambiguous {
        out.remove(&dup);
    }
}

fn collect_block_fixed_arrays_scoped(
    block: &Block,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    local_tys: &BTreeMap<String, String>,
    out: &mut BTreeMap<String, (String, usize)>,
    seen: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                if name != "_" {
                    if !seen.insert(name.clone()) {
                        ambiguous.insert(name.clone());
                        out.remove(name);
                    } else if let Some(TypeExpr::Array { elem, len, .. }) = ty {
                        out.insert(
                            name.clone(),
                            (type_expr_base_name(&layout_eng.erase_niche_option_ty(elem)), *len),
                        );
                    } else if let ExprKind::ArrayRepeat { value: elem_v, len } = &value.kind {
                        if let Some(et) = infer_array_repeat_elem_ty(elem_v, layout_eng, local_tys)
                        {
                            out.insert(name.clone(), (et, *len));
                        }
                    } else if let ExprKind::Ident(src) = &value.kind {
                        if !ambiguous.contains(src) {
                            if let Some(spec) = out.get(src).cloned() {
                                out.insert(name.clone(), spec);
                            }
                        }
                    }
                }
                collect_expr_fixed_arrays(value, layout_eng, local_tys, out, seen, ambiguous);
            }
            Stmt::While { body, .. }
            | Stmt::For { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => {
                collect_block_fixed_arrays_scoped(
                    body,
                    layout_eng,
                    local_tys,
                    out,
                    seen,
                    ambiguous,
                );
            }
            Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => {
                collect_expr_fixed_arrays(expr, layout_eng, local_tys, out, seen, ambiguous);
            }
            Stmt::Assign { target, value, .. } => {
                collect_expr_fixed_arrays(target, layout_eng, local_tys, out, seen, ambiguous);
                collect_expr_fixed_arrays(value, layout_eng, local_tys, out, seen, ambiguous);
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_expr_fixed_arrays(v, layout_eng, local_tys, out, seen, ambiguous);
            }
            Stmt::Break { value: Some(v), .. } => {
                collect_expr_fixed_arrays(v, layout_eng, local_tys, out, seen, ambiguous);
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_expr_fixed_arrays(tail, layout_eng, local_tys, out, seen, ambiguous);
    }
}

fn collect_expr_fixed_arrays(
    expr: &Expr,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    local_tys: &BTreeMap<String, String>,
    out: &mut BTreeMap<String, (String, usize)>,
    seen: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            collect_block_fixed_arrays_scoped(b, layout_eng, local_tys, out, seen, ambiguous);
        }
        ExprKind::If { then_block, else_branch, .. } => {
            collect_block_fixed_arrays_scoped(
                then_block,
                layout_eng,
                local_tys,
                out,
                seen,
                ambiguous,
            );
            if let Some(eb) = else_branch {
                collect_expr_fixed_arrays(eb, layout_eng, local_tys, out, seen, ambiguous);
            }
        }
        ExprKind::Match { arms, .. } => {
            for arm in arms {
                collect_expr_fixed_arrays(&arm.body, layout_eng, local_tys, out, seen, ambiguous);
            }
        }
        _ => {}
    }
}

fn note_local_binding_name(
    name: &str,
    ty: Option<&TypeExpr>,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    out: &mut BTreeMap<String, String>,
    seen: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    if name == "_" {
        return;
    }
    if !seen.insert(name.to_string()) {
        // Bound in multiple lexical scopes (e.g. `Some(ev)` and `let (ek, ev) = ...`):
        // MIR alpha-renames them (`ev` vs `ev$0`), so never emit an un-disambiguated slot type.
        ambiguous.insert(name.to_string());
        out.remove(name);
        return;
    }
    if let Some(t) = ty {
        out.insert(
            name.to_string(),
            type_expr_base_name(&layout_eng.erase_niche_option_ty(t)),
        );
    }
}

fn note_pattern_binding_names(
    pat: &Pattern,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    out: &mut BTreeMap<String, String>,
    seen: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    match pat {
        Pattern::Ident(n, _) => note_local_binding_name(n, None, layout_eng, out, seen, ambiguous),
        Pattern::Variant { binding: Some(b), .. } => {
            note_local_binding_name(b, None, layout_eng, out, seen, ambiguous);
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                note_pattern_binding_names(p, layout_eng, out, seen, ambiguous);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                note_pattern_binding_names(p, layout_eng, out, seen, ambiguous);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            note_local_binding_name(name, None, layout_eng, out, seen, ambiguous);
            note_pattern_binding_names(pat, layout_eng, out, seen, ambiguous);
        }
        _ => {}
    }
}

fn collect_block_local_tys_scoped(
    block: &Block,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    out: &mut BTreeMap<String, String>,
    seen: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        collect_stmt_local_tys(stmt, layout_eng, out, seen, ambiguous);
    }
    if let Some(tail) = &block.tail {
        collect_expr_local_tys(tail, layout_eng, out, seen, ambiguous);
    }
}

fn collect_stmt_local_tys(
    stmt: &Stmt,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    out: &mut BTreeMap<String, String>,
    seen: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    match stmt {
        Stmt::Let { name, ty, value, .. } => {
            note_local_binding_name(name, ty.as_ref(), layout_eng, out, seen, ambiguous);
            collect_expr_local_tys(value, layout_eng, out, seen, ambiguous);
        }
        Stmt::LetTuple { names, ty, value, .. } => {
            let resolved_ty = ty.as_ref().map(|t| layout_eng.resolve_transparent_alias(t));
            let elem_tys: Option<&[TypeExpr]> = match resolved_ty.as_ref() {
                Some(TypeExpr::Tuple(ts, _)) => Some(ts.as_slice()),
                _ => None,
            };
            for (idx, n) in names.iter().enumerate() {
                note_local_binding_name(
                    n,
                    elem_tys.and_then(|ts| ts.get(idx)),
                    layout_eng,
                    out,
                    seen,
                    ambiguous,
                );
            }
            collect_expr_local_tys(value, layout_eng, out, seen, ambiguous);
        }
        Stmt::LetRecord { fields, value, .. } => {
            for (_, bname, _) in fields {
                if bname != "_" {
                    note_local_binding_name(bname, None, layout_eng, out, seen, ambiguous);
                }
            }
            collect_expr_local_tys(value, layout_eng, out, seen, ambiguous);
        }
        Stmt::Assign { target, value, .. } => {
            collect_expr_local_tys(target, layout_eng, out, seen, ambiguous);
            collect_expr_local_tys(value, layout_eng, out, seen, ambiguous);
        }
        Stmt::Return { value: Some(v), .. } => {
            collect_expr_local_tys(v, layout_eng, out, seen, ambiguous);
        }
        Stmt::Break { value: Some(v), .. } => {
            collect_expr_local_tys(v, layout_eng, out, seen, ambiguous);
        }
        Stmt::Assert { cond, .. } => collect_expr_local_tys(cond, layout_eng, out, seen, ambiguous),
        Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
            collect_block_local_tys_scoped(body, layout_eng, out, seen, ambiguous);
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_local_tys(cond, layout_eng, out, seen, ambiguous);
            collect_block_local_tys_scoped(body, layout_eng, out, seen, ambiguous);
        }
        Stmt::For { binding, iter, body, .. } => {
            match binding {
                ForBinding::Ident(n) => {
                    note_local_binding_name(n, None, layout_eng, out, seen, ambiguous)
                }
                ForBinding::Tuple(ns) => {
                    for n in ns {
                        note_local_binding_name(n, None, layout_eng, out, seen, ambiguous);
                    }
                }
            }
            collect_expr_local_tys(iter, layout_eng, out, seen, ambiguous);
            collect_block_local_tys_scoped(body, layout_eng, out, seen, ambiguous);
        }
        Stmt::Expr { expr, .. } => collect_expr_local_tys(expr, layout_eng, out, seen, ambiguous),
        _ => {}
    }
}

fn collect_expr_local_tys(
    expr: &Expr,
    layout_eng: &taut_syntax::layout::LayoutEngine,
    out: &mut BTreeMap<String, String>,
    seen: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            collect_block_local_tys_scoped(b, layout_eng, out, seen, ambiguous);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_local_tys(cond, layout_eng, out, seen, ambiguous);
            collect_block_local_tys_scoped(then_block, layout_eng, out, seen, ambiguous);
            if let Some(eb) = else_branch {
                collect_expr_local_tys(eb, layout_eng, out, seen, ambiguous);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_local_tys(scrutinee, layout_eng, out, seen, ambiguous);
            for arm in arms {
                for p in &arm.patterns {
                    note_pattern_binding_names(p, layout_eng, out, seen, ambiguous);
                }
                if let Some(g) = &arm.guard {
                    collect_expr_local_tys(g, layout_eng, out, seen, ambiguous);
                }
                collect_expr_local_tys(&arm.body, layout_eng, out, seen, ambiguous);
            }
        }
        ExprKind::Call { callee, args } => {
            collect_expr_local_tys(callee, layout_eng, out, seen, ambiguous);
            for a in args {
                collect_expr_local_tys(&a.value, layout_eng, out, seen, ambiguous);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_expr_local_tys(left, layout_eng, out, seen, ambiguous);
            collect_expr_local_tys(right, layout_eng, out, seen, ambiguous);
        }
        ExprKind::Unary { expr: inner, .. } => {
            collect_expr_local_tys(inner, layout_eng, out, seen, ambiguous)
        }
        ExprKind::List(xs) | ExprKind::Tuple(xs) => {
            for x in xs {
                collect_expr_local_tys(x, layout_eng, out, seen, ambiguous);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_local_tys(v, layout_eng, out, seen, ambiguous);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_expr_local_tys(base, layout_eng, out, seen, ambiguous);
            for (_, v) in fields {
                collect_expr_local_tys(v, layout_eng, out, seen, ambiguous);
            }
        }
        ExprKind::Index { target, index } => {
            collect_expr_local_tys(target, layout_eng, out, seen, ambiguous);
            collect_expr_local_tys(index, layout_eng, out, seen, ambiguous);
        }
        ExprKind::Field { target, .. } => {
            collect_expr_local_tys(target, layout_eng, out, seen, ambiguous)
        }
        ExprKind::Lambda { body, .. } => {
            collect_expr_local_tys(body, layout_eng, out, seen, ambiguous)
        }
        _ => {}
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
    type_aliases: BTreeMap<String, String>,
    fn_ret_tys: BTreeMap<String, String>,
    cur_var_tys: BTreeMap<String, String>,
    generated_parsers: BTreeSet<String>,
    user_non_std_ffi_fns: BTreeSet<String>,
}

impl KovaAstPrep {
    fn new(
        vtable_ids: BTreeMap<String, i64>,
        records: BTreeMap<String, RecordDecl>,
        alias_preds: BTreeMap<String, Expr>,
        type_aliases: BTreeMap<String, String>,
        fn_ret_tys: BTreeMap<String, String>,
        user_non_std_ffi_fns: BTreeSet<String>,
    ) -> Self {
        Self {
            counter: 0,
            lifted_fns: Vec::new(),
            vtable_ids,
            records,
            alias_preds,
            type_aliases,
            fn_ret_tys,
            cur_var_tys: BTreeMap::new(),
            generated_parsers: BTreeSet::new(),
            user_non_std_ffi_fns,
        }
    }

    fn resolve_alias_name(&self, ty_name: &str) -> String {
        let mut cur = ty_name.trim().to_string();
        for _ in 0..8 {
            let short = cur.rsplit('.').next().unwrap_or(&cur);
            if let Some(next) = self.type_aliases.get(&cur).or_else(|| self.type_aliases.get(short)) {
                cur = next.clone();
            } else {
                break;
            }
        }
        cur
    }

    fn extract_ptr_pointee<'a>(&self, ty_name: &'a str) -> Option<String> {
        let resolved = self.resolve_alias_name(ty_name);
        for prefix in ["Ptr[", "MutPtr["] {
            if let Some(rest) = resolved.strip_prefix(prefix)
                && let Some(inner) = rest.strip_suffix(']')
            {
                return Some(self.resolve_alias_name(inner.trim()));
            }
        }
        None
    }

    fn infer_ast_ty_name(&self, expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Int(_) => Some("Int".to_string()),
            ExprKind::Float(_) => Some("Float64".to_string()),
            ExprKind::Bool(_) => Some("Bool".to_string()),
            ExprKind::Str(_) => Some("Text".to_string()),
            ExprKind::Ident(name) => self.cur_var_tys.get(name).cloned(),
            ExprKind::Cast { ty, .. } | ExprKind::TryCast { ty, .. } => {
                Some(type_expr_base_name(ty))
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                b.tail.as_deref().and_then(|t| self.infer_ast_ty_name(t))
            }
            ExprKind::If { then_block, else_branch, .. } => then_block
                .tail
                .as_deref()
                .and_then(|t| self.infer_ast_ty_name(t))
                .or_else(|| else_branch.as_deref().and_then(|e| self.infer_ast_ty_name(e))),
            ExprKind::Field { target, field } => {
                let tname = self.infer_ast_ty_name(target)?;
                let base = tname.split('[').next().unwrap_or(&tname);
                let rec = self.records.get(base)?;
                rec.fields
                    .iter()
                    .find(|fd| fd.name == *field)
                    .map(|fd| type_expr_base_name(&fd.ty))
            }
            ExprKind::Call { callee, args } => {
                let cname = Self::callee_base_name(callee)?;
                match cname {
                    "ptr_of" | "mut_ptr_of" if args.len() == 1 => {
                        let inner = self
                            .infer_ast_ty_name(&args[0].value)
                            .unwrap_or_else(|| "Int64".to_string());
                        let wrap = if cname == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                        Some(format!("{}[{}]", wrap, inner))
                    }
                    "__ptr_add" | "ptr_add" if !args.is_empty() => {
                        self.infer_ast_ty_name(&args[0].value)
                    }
                    "bytes_ptr" | "__kova_bytes_data_ptr" | "text_cstr_ptr"
                    | "__kova_text_cstr_ptr" => Some("Ptr[UInt8]".to_string()),
                    "raw_alloc" | "raw_memcpy" | "raw_memset" => Some("MutPtr[UInt8]".to_string()),
                    "null_ptr" => Some("MutPtr[CVoid]".to_string()),
                    "ptr_read" | "volatile_read" if args.len() == 1 => {
                        let pty = self.infer_ast_ty_name(&args[0].value)?;
                        self.extract_ptr_pointee(&pty)
                    }
                    _ => self.fn_ret_tys.get(cname).cloned(),
                }
            }
            _ => None,
        }
    }

    fn ensure_record_parser(&mut self, rname: &str, span: Span) -> Option<String> {
        let rec = self.records.get(rname)?.clone();
        let pname = format!("__kova_parse__{}", rname);
        if !self.generated_parsers.insert(rname.to_string()) {
            return Some(pname);
        }
        let mut params = Vec::with_capacity(rec.fields.len());
        let mut stmts = Vec::new();
        let mut rec_fields = Vec::with_capacity(rec.fields.len());

        for (idx, fd) in rec.fields.iter().enumerate() {
            let err_code = (idx as i64) + 1;
            params.push(ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: fd.name.clone(),
                ty: fd.ty.clone(),
                predicate: None,
                default: None,
                span,
            });
            let mut checks: Vec<Expr> = Vec::new();
            if let TypeExpr::Named { name: tname, .. } = &fd.ty {
                if let Some(ap) = self.alias_preds.get(tname) {
                    checks.push(subst_ident_in_expr(ap, "self", &fd.name));
                }
            }
            if let Some(fp) = &fd.predicate {
                checks.push(subst_ident_in_expr(fp, "self", &fd.name));
            }
            for chk in checks {
                let not_chk = Expr::new(
                    ExprKind::Unary {
                        op: UnOp::Not,
                        expr: Box::new(chk),
                    },
                    span,
                );
                let ret_err = Stmt::Return {
                    value: Some(Expr::new(
                        ExprKind::Call {
                            callee: Box::new(Expr::new(ExprKind::Ident("Err".to_string()), span)),
                            args: vec![CallArg {
                                name: None,
                                value: Expr::new(ExprKind::Int(err_code), span),
                            }],
                        },
                        span,
                    )),
                    span,
                };
                stmts.push(Stmt::Expr {
                    is_discard: false,
                    expr: Expr::new(
                        ExprKind::If {
                            cond: Box::new(not_chk),
                            then_block: Block {
                                stmts: vec![ret_err],
                                tail: None,
                                span,
                            },
                            else_branch: None,
                        },
                        span,
                    ),
                    span,
                });
            }
            rec_fields.push((
                fd.name.clone(),
                Expr::new(ExprKind::Ident(fd.name.clone()), span),
            ));
        }

        let ok_rec = Expr::new(
            ExprKind::Call {
                callee: Box::new(Expr::new(ExprKind::Ident("Ok".to_string()), span)),
                args: vec![CallArg {
                    name: None,
                    value: Expr::new(
                        ExprKind::RecordLit {
                            name: rname.to_string(),
                            version: None,
                            fields: rec_fields,
                        },
                        span,
                    ),
                }],
            },
            span,
        );
        let ret_ty = Some(TypeExpr::Named {
            name: "Result".to_string(),
            version: None,
            args: vec![
                TypeExpr::Named {
                    name: rname.to_string(),
                    version: None,
                    args: vec![],
                    span,
                },
                TypeExpr::Named {
                    name: "Int".to_string(),
                    version: None,
                    args: vec![],
                    span,
                },
            ],
            span,
        });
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
            name: pname.clone(),
            type_params: vec![],
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params,
            ret_ty,
            effects: vec![],
            requires: vec![],
            ensures: vec![],
            decreases: vec![],
            body: Block {
                stmts,
                tail: Some(Box::new(ok_rec)),
                span,
            },
            span,
        }));
        Some(pname)
    }

    fn fresh_id(&mut self) -> usize {
        let n = self.counter;
        self.counter += 1;
        n
    }

    fn rewrite_block(&mut self, block: &mut Block) {
        for stmt in &mut block.stmts {
            self.rewrite_stmt(stmt);
        }
        if let Some(tail) = &mut block.tail {
            self.rewrite_expr(tail);
        }
    }

    fn rewrite_stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let inferred = ty
                    .as_ref()
                    .map(type_expr_base_name)
                    .or_else(|| self.infer_ast_ty_name(value));
                self.rewrite_expr(value);
                if let Some(tn) = inferred {
                    self.cur_var_tys.insert(name.clone(), tn);
                }
            }
            Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => self.rewrite_expr(value),
            Stmt::Assign { target, value, .. } => {
                self.rewrite_expr(target);
                self.rewrite_expr(value);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.rewrite_expr(v);
                }
            }
            Stmt::Assert { cond, .. } => self.rewrite_expr(cond),
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                self.rewrite_block(body);
            }
            Stmt::While { cond, body, .. } => {
                self.rewrite_expr(cond);
                self.rewrite_block(body);
            }
            Stmt::For {
                iter, step, body, ..
            } => {
                self.rewrite_expr(iter);
                if let Some(s) = step {
                    self.rewrite_expr(s);
                }
                self.rewrite_block(body);
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    self.rewrite_expr(v);
                }
            }
            Stmt::Continue { .. } | Stmt::Ghost { .. } => {}
            Stmt::Expr { expr, .. } => self.rewrite_expr(expr),
        }
    }

    fn callee_base_name(callee: &Expr) -> Option<&str> {
        match &callee.kind {
            ExprKind::Ident(s) => Some(s.as_str()),
            ExprKind::Field { field, .. } => Some(field.as_str()),
            _ => None,
        }
    }

    fn rewrite_expr(&mut self, expr: &mut Expr) {
        let span = expr.span;

        // 1. Intercept `__box_dyn(data, "__vtable__...", is_rc)` -> `__kova_box_dyn(data, vt_id, is_rc)`
        if let ExprKind::Call { callee, args } = &mut expr.kind {
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "__box_dyn") && args.len() == 3 {
                if let ExprKind::Str(vsym) = &args[1].value.kind {
                    if let Some(&vtid) = self.vtable_ids.get(vsym) {
                        self.rewrite_expr(&mut args[0].value);
                        self.rewrite_expr(&mut args[2].value);
                        callee.kind = ExprKind::Ident("__kova_box_dyn".to_string());
                        args[1].value = Expr::new(ExprKind::Int(vtid), span);
                        return;
                    }
                }
            }
            // Rewrite `c_fn_ptr(fn_ident)` -> `__kova_fn_ptr("fn_ident")` so MIR lowering does not
            // try to load `fn_ident` as a local variable.
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "c_fn_ptr") && args.len() == 1 {
                if let ExprKind::Ident(target_fn) = &args[0].value.kind {
                    let tname = target_fn.clone();
                    callee.kind = ExprKind::Ident("__kova_fn_ptr".to_string());
                    args[0].value = Expr::new(ExprKind::Str(tname), span);
                    return;
                }
            }
            // Note: D-37 width-typed `ptr_of`/`mut_ptr_of`/`ptr_read`/`volatile_read`/
            // `ptr_write`/`volatile_write` now lower directly through single-source `taut-mir`
            // `MirInst::{AddrOfLocal, MemLoad, MemStore}` into native KIR `load`/`store`!
            let _ = &callee.kind;
            // Intercept auto-derived `Record.parse(...)` -> synthesized `__kova_parse__Record(...)`
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "parse" {
                    if let ExprKind::Ident(rname) = &target.kind {
                        if let Some(rec) = self.records.get(rname) {
                            if rec.fields.len() == args.len() {
                                let rname_owned = rname.clone();
                                for a in args.iter_mut() {
                                    self.rewrite_expr(&mut a.value);
                                }
                                if let Some(pname) = self.ensure_record_parser(&rname_owned, span) {
                                    callee.kind = ExprKind::Ident(pname);
                                    return;
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Intercept H10 scoped FFI views BEFORE lifting their lambda argument!
        //    Skip if the callee resolves to a user-defined function outside `std/ffi/ffi.taut`
        //    (`DEF-175` P0-3: never hijack user functions named `with_bytes_slice` etc.).
        if let ExprKind::Call { callee, args } = &mut expr.kind {
            if args.len() == 2
                && !matches!(&callee.kind, ExprKind::Ident(s) if self.user_non_std_ffi_fns.contains(s))
            {
                let slice_spec = match Self::callee_base_name(callee) {
                    Some("with_bytes_slice") => Some(("__kova_bytes_data_ptr", "Ptr[UInt8]")),
                    Some("with_text_cstr") => Some(("__kova_text_cstr_ptr", "Ptr[UInt8]")),
                    Some("with_list_i32_slice") => Some(("__kova_list_data_ptr", "Ptr[Int32]")),
                    Some("with_list_u32_slice") => Some(("__kova_list_data_ptr", "Ptr[UInt32]")),
                    Some("with_list_f32_slice") => Some(("__kova_list_data_ptr", "Ptr[Float32]")),
                    Some("with_list_i64_slice") => Some(("__kova_list_data_ptr", "Ptr[Int64]")),
                    Some("with_list_u64_slice") => Some(("__kova_list_data_ptr", "Ptr[UInt64]")),
                    Some("with_list_f64_slice") => Some(("__kova_list_data_ptr", "Ptr[Float64]")),
                    Some("with_list_int_slice") => Some(("__kova_list_data_ptr", "Ptr[Int]")),
                    Some(n) if n.starts_with("with_list_") && n.ends_with("_slice") => {
                        Some(("__kova_list_data_ptr", "Ptr[UInt8]"))
                    }
                    _ => None,
                };
                if let Some((ptr_helper, ptr_ty_name)) = slice_spec {
                    if matches!(args[1].value.kind, ExprKind::Lambda { .. }) {
                        let mut target_arg = args[0].value.clone();
                        self.rewrite_expr(&mut target_arg);
                        let lambda_arg = args[1].value.clone();
                        if let ExprKind::Lambda { params, body, .. } = lambda_arg.kind {
                            let cid = self.fresh_id();
                            let tmp_var = format!("__kova_scope_obj_{}", cid);
                            let ptr_param = params
                                .first()
                                .map(|p| p.name.clone())
                                .unwrap_or_else(|| format!("__kova_p_{}", cid));
                            let len_param = params
                                .get(1)
                                .map(|p| p.name.clone())
                                .unwrap_or_else(|| format!("__kova_n_{}", cid));
                            let prev_p = self.cur_var_tys.insert(ptr_param.clone(), ptr_ty_name.to_string());
                            let prev_n = self.cur_var_tys.insert(len_param.clone(), "Int".to_string());
                            let mut body_expr = *body;
                            self.rewrite_expr(&mut body_expr);
                            match prev_p {
                                Some(v) => { self.cur_var_tys.insert(ptr_param.clone(), v); }
                                None => { self.cur_var_tys.remove(&ptr_param); }
                            }
                            match prev_n {
                                Some(v) => { self.cur_var_tys.insert(len_param.clone(), v); }
                                None => { self.cur_var_tys.remove(&len_param); }
                            }

                            let stmts = vec![
                                Stmt::Let {
                                    name: tmp_var.clone(),
                                    ty: None,
                                    value: target_arg,
                                    is_mut: false,
                                    span,
                                },
                                Stmt::Let {
                                    name: ptr_param,
                                    ty: None,
                                    value: Expr::new(
                                        ExprKind::Call {
                                            callee: Box::new(Expr::new(
                                                ExprKind::Ident(ptr_helper.to_string()),
                                                span,
                                            )),
                                            args: vec![CallArg {
                                                name: None,
                                                value: Expr::new(
                                                    ExprKind::Ident(tmp_var.clone()),
                                                    span,
                                                ),
                                            }],
                                        },
                                        span,
                                    ),
                                    is_mut: false,
                                    span,
                                },
                                Stmt::Let {
                                    name: len_param,
                                    ty: None,
                                    value: Expr::new(
                                        ExprKind::Call {
                                            callee: Box::new(Expr::new(
                                                ExprKind::Ident("len".to_string()),
                                                span,
                                            )),
                                            args: vec![CallArg {
                                                name: None,
                                                value: Expr::new(ExprKind::Ident(tmp_var), span),
                                            }],
                                        },
                                        span,
                                    ),
                                    is_mut: false,
                                    span,
                                },
                            ];
                            expr.kind = ExprKind::Block(Block {
                                stmts,
                                tail: Some(Box::new(body_expr)),
                                span,
                            });
                            return;
                        }
                    }
                }
            }
        }

        // 2. Recursively rewrite children
        match &mut expr.kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_)
            | ExprKind::Ident(_) | ExprKind::UnitValue { .. } | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
            ExprKind::Binary { left, right, .. } => {
                self.rewrite_expr(left);
                self.rewrite_expr(right);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::MatchPred { scrutinee: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner) => self.rewrite_expr(inner),
            ExprKind::Call { callee, args } => {
                self.rewrite_expr(callee);
                for a in args {
                    self.rewrite_expr(&mut a.value);
                }
            }
            ExprKind::Index { target, index } => {
                self.rewrite_expr(target);
                self.rewrite_expr(index);
            }
            ExprKind::Range { start, end } => {
                self.rewrite_expr(start);
                self.rewrite_expr(end);
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    self.rewrite_expr(fe);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.rewrite_expr(base);
                for (_, fe) in fields {
                    self.rewrite_expr(fe);
                }
            }
            ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
                for e in es {
                    self.rewrite_expr(e);
                }
            }
            ExprKind::ArrayRepeat { value, .. } => self.rewrite_expr(value),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.rewrite_expr(cond);
                self.rewrite_block(then_block);
                if let Some(eb) = else_branch {
                    self.rewrite_expr(eb);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.rewrite_expr(scrutinee);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        self.rewrite_expr(g);
                    }
                    self.rewrite_expr(&mut arm.body);
                }
            }
            ExprKind::Block(b) => self.rewrite_block(b),
            ExprKind::Unsafe(b) => {
                let mut inner_b = b.clone();
                self.rewrite_block(&mut inner_b);
                expr.kind = ExprKind::Block(inner_b);
            }
            // DEF-180: Preserve `ExprKind::Wrapping` through Kova pre-MIR lowering (matching
            // `mir_prep.rs`) so inlined `const` RHS `wrapping { ... }` blocks and synthesized
            // wrapping casts retain `in_wrapping = true` in `taut-mir` without trapping.
            ExprKind::Wrapping(b) => self.rewrite_block(b),
            ExprKind::Comptime(b) => self.rewrite_block(b),
            ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            } => {
                self.rewrite_expr(cond);
                self.rewrite_block(then_block);
                if let Some(eb) = else_branch {
                    self.rewrite_expr(eb);
                }
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                self.rewrite_expr(iter);
                self.rewrite_block(body);
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.rewrite_expr(lo);
                self.rewrite_expr(hi);
                self.rewrite_expr(body);
            }
            ExprKind::Lambda {
                params,
                ret_ty,
                body,
            } => {
                // Lift non-capturing lambda into a synthetic top-level function + `__kova_fn_ptr`!
                let mut body_expr = (**body).clone();
                self.rewrite_expr(&mut body_expr);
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
    let mut type_aliases = BTreeMap::new();
    let mut fn_ret_tys = BTreeMap::new();
    let mut user_non_std_ffi_fns = BTreeSet::new();
    for item in &prog.items {
        match item {
            Item::Record(r) => {
                records.insert(r.name.clone(), r.clone());
            }
            Item::TypeAlias(ta) => {
                let base_name = type_expr_base_name(&ta.base);
                type_aliases.insert(ta.name.clone(), base_name.clone());
                let short = ta.name.rsplit('.').next().unwrap_or(&ta.name).to_string();
                type_aliases.entry(short).or_insert(base_name);
                if let Some(p) = &ta.predicate {
                    alias_preds.insert(ta.name.clone(), p.clone());
                }
            }
            Item::Fn(f) => {
                if let Some(rt) = &f.ret_ty {
                    fn_ret_tys.insert(f.name.clone(), type_expr_base_name(rt));
                }
                if !is_std_ffi_source_file(prog, f.span.file_id) {
                    user_non_std_ffi_fns.insert(f.name.clone());
                }
            }
            Item::ExternFn(ef) => {
                if let Some(rt) = &ef.ret_ty {
                    fn_ret_tys.insert(ef.name.clone(), type_expr_base_name(rt));
                }
            }
            _ => {}
        }
    }
    let mut prep = KovaAstPrep::new(
        vtable_ids,
        records,
        alias_preds,
        type_aliases,
        fn_ret_tys,
        user_non_std_ffi_fns,
    );
    for item in &mut prog.items {
        if let Item::Fn(f) = item {
            prep.cur_var_tys.clear();
            for p in &f.params {
                prep.cur_var_tys
                    .insert(p.name.clone(), type_expr_base_name(&p.ty));
            }
            prep.rewrite_block(&mut f.body);
        }
    }
    prog.items.extend(prep.lifted_fns);
    prog.items.extend(synthesize_dyn_dispatch_fns(vtables, dyn_interfaces));
}
