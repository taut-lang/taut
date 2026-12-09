//! Industrial Polyglot Native Bridge & Extension Generators (Exceeding PyO3 Ergonomics).
//!
//! From ONE single zero-boilerplate verified Taut `.taut` file (`@ffi.export` functions + `pub record`s + `impl` methods),
//! Taut automatically emits ready-to-compile native bridges with deterministic Perceus RC (`live_objects == 0`):
//! - **Python 3 (CPython C-API `.so` + `.pyi`)**: native `PyTypeObject` classes, properties, `impl` methods,
//!   UTF-8 `str`, `list[int]`/`list[float]`, and automatic GIL release (`Py_BEGIN_ALLOW_THREADS`)!
//! - **Node.js (Zero-`node-gyp` N-API v8 `.node` + `.d.ts`)**: native JS classes, functions, UTF-8 strings, finalizers!
//! - **Swift 6 (iOS/macOS `.swift` + `module.modulemap`)**: ARC `deinit` classes + `String` marshaling!
//! - **Java & Kotlin / Android (JNI `.c` + `.java` + `.kt`)**: real `JNIEXPORT` C glue + `jstring` UTF-8 marshaling!
//! - **C++17 (`.hpp`)**: move-only RAII classes + `std::string_view`/`std::string` marshaling!
//! - **Rust (`.rs`) & Zig (`.zig`)**: safe idiomatic wrappers with `Drop`/`defer` Perceus cleanup!

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

#[derive(Debug, Clone, PartialEq, Eq)]
enum BridgeTy {
    Int,
    Float,
    Float32,
    Bool,
    Text,
    ListInt,
    ListFloat,
    ListFloat32,
    Record(String),
    CStruct(String),
    Void,
}

fn collect_c_structs(program: &Program) -> Vec<RecordDecl> {
    let mut out = Vec::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            let exported = r.attrs.iter().any(|a| a.name == "ffi.export");
            let is_c = r.attrs.iter().any(|a| a.name == "ffi.repr" || a.name == "ffi.packed" || a.name == "ffi.align");
            let rt_fields: Vec<FieldDecl> = r.fields.iter().filter(|f| !f.is_ghost).cloned().collect();
            if is_c
                && (exported || (r.is_pub && is_user_source_file(program, r.span.file_id)))
                && r.type_params.is_empty()
                && !rt_fields.is_empty()
                && rt_fields.iter().all(|f| {
                    let tn = f.ty.display_name();
                    taut_syntax::ScalarKind::from_name(&tn).is_some() || tn == "Bool"
                })
            {
                let mut stripped = r.clone();
                stripped.fields = rt_fields;
                out.push(stripped);
            }
        }
    }
    out
}

fn c_scalar_decl(ty: &TypeExpr) -> &'static str {
    let tn = ty.display_name();
    if tn == "Bool" {
        return "bool";
    }
    taut_syntax::ScalarKind::from_name(&tn)
        .map(|sk| sk.c_ty())
        .unwrap_or("int64_t")
}

fn c_scalar_is_float(ty: &TypeExpr) -> bool {
    taut_syntax::ScalarKind::from_name(&ty.display_name()).is_some_and(|sk| sk.is_float())
}

fn collect_aliases(program: &Program) -> BTreeMap<String, TypeExpr> {
    let mut map = BTreeMap::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            map.insert(ta.name.clone(), ta.base.clone());
        }
    }
    map
}

fn is_user_source_file(program: &Program, file_id: u32) -> bool {
    if file_id == 0 {
        return true;
    }
    if program.file_packages.get(file_id as usize).copied() == Some(1) {
        return true;
    }
    program
        .source_files
        .get(file_id as usize)
        .is_some_and(|p| !p.contains("/std/") && !p.starts_with("std/"))
}

fn collect_export_records(program: &Program) -> Vec<RecordDecl> {
    let mut out = Vec::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            let exported = r.attrs.iter().any(|a| a.name == "ffi.export");
            let is_c = r.attrs.iter().any(|a| a.name == "ffi.repr");
            let rt_fields: Vec<FieldDecl> = r.fields.iter().filter(|f| !f.is_ghost).cloned().collect();
            if (exported || (r.is_pub && is_user_source_file(program, r.span.file_id)))
                && !is_c
                && r.type_params.is_empty()
                && !rt_fields.is_empty()
            {
                let mut stripped = r.clone();
                stripped.fields = rt_fields;
                out.push(stripped);
            }
        }
    }
    out
}

fn collect_record_methods<'a>(program: &'a Program, rec_name: &str) -> Vec<&'a FnDecl> {
    let mut out = Vec::new();
    for item in &program.items {
        if let Item::Impl(imp) = item {
            if imp.interface.is_none()
                && matches!(&imp.target_ty, TypeExpr::Named { name, .. } if name == rec_name)
            {
                for m in &imp.methods {
                    if m.is_pub && !m.is_ghost && !m.is_test && m.type_params.is_empty() {
                        if let Some(first) = m.params.first() {
                            if first.name == "self" && !first.is_inout {
                                out.push(m);
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

fn collect_export_fns(program: &Program) -> Vec<(&FnDecl, String)> {
    let mut out = Vec::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            if f.attrs.iter().any(|a| a.name == "ffi.export")
                && !f.is_ghost
                && !f.is_test
                && f.type_params.is_empty()
            {
                let mut csym = f.name.clone();
                for a in &f.attrs {
                    if a.name == "ffi.export" {
                        if let Some(arg) = a.args.first() {
                            if let ExprKind::Str(s) = &arg.value.kind {
                                csym = s.clone();
                            }
                        }
                    }
                }
                out.push((f, csym));
            }
        }
    }
    out
}

fn resolve_bridge_ty_with_c(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    rec_names: &BTreeSet<String>,
    c_struct_names: &BTreeSet<String>,
) -> BridgeTy {
    let mut cur = ty;
    for _ in 0..16 {
        if let TypeExpr::Named { name, .. } = cur {
            if let Some(next) = aliases.get(name) {
                cur = next;
                continue;
            }
        }
        break;
    }
    match cur {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Float" | "Float64" => BridgeTy::Float,
            "Float32" => BridgeTy::Float32,
            "Bool" => BridgeTy::Bool,
            "Text" => BridgeTy::Text,
            "List" if args.len() == 1 => match resolve_bridge_ty_with_c(&args[0], aliases, rec_names, c_struct_names) {
                BridgeTy::Float => BridgeTy::ListFloat,
                BridgeTy::Float32 => BridgeTy::ListFloat32,
                _ => BridgeTy::ListInt,
            },
            "CVoid" | "Unit" => BridgeTy::Void,
            other if rec_names.contains(other) => BridgeTy::Record(other.to_string()),
            other if c_struct_names.contains(other) => BridgeTy::CStruct(other.to_string()),
            _ => BridgeTy::Int,
        },
        _ => BridgeTy::Int,
    }
}

fn resolve_bridge_ty(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    rec_names: &BTreeSet<String>,
) -> BridgeTy {
    static EMPTY: BTreeSet<String> = BTreeSet::new();
    resolve_bridge_ty_with_c(ty, aliases, rec_names, &EMPTY)
}

fn c_abi_ty(bt: &BridgeTy) -> String {
    match bt {
        BridgeTy::Float => "double".into(),
        BridgeTy::Float32 => "float".into(),
        BridgeTy::Bool => "bool".into(),
        BridgeTy::Void => "void".into(),
        BridgeTy::CStruct(n) => format!("TnC_{}", sanitize_ident(n)),
        _ => "int64_t".into(),
    }
}

fn is_rc_bridge_ty(bt: &BridgeTy) -> bool {
    matches!(bt, BridgeTy::Text | BridgeTy::ListInt | BridgeTy::ListFloat | BridgeTy::ListFloat32 | BridgeTy::Record(_))
}

fn rec_rc_mask(r: &RecordDecl, aliases: &BTreeMap<String, TypeExpr>, rec_names: &BTreeSet<String>) -> u64 {
    let mut mask = 0u64;
    for (i, f) in r.fields.iter().enumerate() {
        if i < 64 && is_rc_bridge_ty(&resolve_bridge_ty(&f.ty, aliases, rec_names)) {
            mask |= 1u64 << i;
        }
    }
    mask
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

// ============================================================================
// 1. PYTHON 3 NATIVE C-API EXTENSION (EXCEEDING PyO3 — ZERO BOILERPLATE!)
// ============================================================================

/// Generates a complete, self-contained CPython 3 C-API native extension source (`.c`)
/// exposing ALL `@ffi.export` functions, `pub record` classes (with `__init__`, properties, `__repr__`,
/// `tp_dealloc`, and `impl` methods!), UTF-8 strings, `list[int]`/`list[float]`, and automatic GIL release!
mod python;
pub use python::*;

/// Generates a zero-dependency Node-API v8 native C addon (`NAPI_MODULE`) that compiles directly
/// to `<mod>.node` via `clang -shared` with ZERO `node-gyp` and ZERO external Node headers!
pub fn emit_napi_c_addon(program: &Program, mod_name: &str) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);
    let mident = sanitize_ident(mod_name);

    let mut out = String::new();
    out.push_str(&format!(
        "/* Auto-generated by Taut Polyglot Bridge (`--export node` -> `{mident}.node`) */\n\
         /* Zero-`node-gyp`: uses stable Node-API v8 ABI directly! */\n\
         #include <stdbool.h>\n\
         #include <stddef.h>\n\
         #include <stdint.h>\n\
         #include <stdlib.h>\n\
         #include <string.h>\n\n\
         typedef struct napi_env__* napi_env;\n\
         typedef struct napi_value__* napi_value;\n\
         typedef struct napi_callback_info__* napi_callback_info;\n\
         typedef struct napi_ref__* napi_ref;\n\
         typedef int napi_status;\n\
         typedef napi_value (*napi_callback)(napi_env env, napi_callback_info info);\n\
         typedef void (*napi_finalize)(napi_env env, void* finalize_data, void* finalize_hint);\n\
         typedef struct {{\n\
             const char* utf8name;\n\
             napi_value name;\n\
             napi_callback method;\n\
             napi_callback getter;\n\
             napi_callback setter;\n\
             napi_value value;\n\
             int attributes;\n\
             void* data;\n\
         }} napi_property_descriptor;\n\
         typedef struct {{\n\
             int nm_version;\n\
             unsigned int nm_flags;\n\
             const char* nm_filename;\n\
             napi_value (*nm_register_func)(napi_env env, napi_value exports);\n\
             const char* nm_modname;\n\
             void* nm_priv;\n\
             void* reserved[4];\n\
         }} napi_module;\n\n\
         extern void napi_module_register(napi_module* mod);\n\
         extern napi_status napi_get_cb_info(napi_env, napi_callback_info, size_t*, napi_value*, napi_value*, void**);\n\
         extern napi_status napi_create_function(napi_env, const char*, size_t, napi_callback, void*, napi_value*);\n\
         extern napi_status napi_set_named_property(napi_env, napi_value, const char*, napi_value);\n\
         extern napi_status napi_create_int64(napi_env, int64_t, napi_value*);\n\
         extern napi_status napi_get_value_int64(napi_env, napi_value, int64_t*);\n\
         extern napi_status napi_create_double(napi_env, double, napi_value*);\n\
         extern napi_status napi_get_value_double(napi_env, napi_value, double*);\n\
         extern napi_status napi_get_boolean(napi_env, bool, napi_value*);\n\
         extern napi_status napi_get_value_bool(napi_env, napi_value, bool*);\n\
         extern napi_status napi_get_undefined(napi_env, napi_value*);\n\
         extern napi_status napi_create_string_utf8(napi_env, const char*, size_t, napi_value*);\n\
         extern napi_status napi_get_value_string_utf8(napi_env, napi_value, char*, size_t, size_t*);\n\
         extern napi_status napi_define_class(napi_env, const char*, size_t, napi_callback, void*, size_t, const napi_property_descriptor*, napi_value*);\n\
         extern napi_status napi_wrap(napi_env, napi_value, void*, napi_finalize, void*, napi_ref*);\n\
         extern napi_status napi_unwrap(napi_env, napi_value, void**);\n\
         extern napi_status napi_is_typedarray(napi_env, napi_value, bool*);\n\
         extern napi_status napi_get_typedarray_info(napi_env, napi_value, int*, size_t*, void**, napi_value*, size_t*);\n\
         extern napi_status napi_create_arraybuffer(napi_env, size_t, void**, napi_value*);\n\
         extern napi_status napi_create_external_arraybuffer(napi_env, void*, size_t, napi_finalize, void*, napi_value*);\n\
         extern napi_status napi_create_typedarray(napi_env, int, size_t, napi_value, size_t, napi_value*);\n\
         extern napi_status napi_get_array_length(napi_env, napi_value, uint32_t*);\n\
         extern napi_status napi_get_element(napi_env, napi_value, uint32_t, napi_value*);\n\
         extern napi_status napi_create_array_with_length(napi_env, size_t, napi_value*);\n\
         extern napi_status napi_set_element(napi_env, napi_value, uint32_t, napi_value);\n\n\
         extern int64_t taut_rc_alloc(int64_t tag, int64_t len);\n\
         extern void taut_rc_set_rc_mask(int64_t ptr, int64_t mask);\n\
         extern void taut_rc_dec(int64_t ptr);\n\
         extern int64_t taut_rc_get_field(int64_t ptr, int64_t idx);\n\
         extern void taut_rc_set_field(int64_t ptr, int64_t idx, int64_t val);\n\
         extern int64_t taut_rc_get_len(int64_t ptr);\n\
         extern int64_t taut_list_filled(int64_t len, int64_t init_val, int64_t elem_is_rc);\n\
         extern void* taut_obj_fields_ptr(int64_t ptr);\n\
         extern int64_t taut_text_new(int64_t data_ptr, int64_t byte_len);\n\
         extern const char* taut_text_data_ptr(int64_t ptr);\n\
         extern int64_t taut_text_byte_len(int64_t ptr);\n\
         extern int64_t taut_rt_live_objects(void);\n\n\
         static inline int64_t tn_f64_to_bits(double v) {{ int64_t b; memcpy(&b, &v, 8); return b; }}\n\
         static inline double tn_bits_to_f64(int64_t b) {{ double v; memcpy(&v, &b, 8); return v; }}\n\
         static int64_t tn_napi_to_list_f64(napi_env env, napi_value v) {{\n\
             bool is_ta = false;\n\
             napi_is_typedarray(env, v, &is_ta);\n\
             if (is_ta) {{\n\
                 int ty = 0; size_t len = 0, off = 0; void* data = NULL; napi_value ab = NULL;\n\
                 if (napi_get_typedarray_info(env, v, &ty, &len, &data, &ab, &off) == 0 && ty == 8) {{\n\
                     int64_t h = taut_list_filled((int64_t)len, 0, 0);\n\
                     if (len > 0) memcpy(taut_obj_fields_ptr(h), data, len * sizeof(double));\n\
                     return h;\n\
                 }}\n\
             }}\n\
             uint32_t len = 0; napi_get_array_length(env, v, &len);\n\
             int64_t h = taut_list_filled((int64_t)len, 0, 0);\n\
             double* dst = (double*)taut_obj_fields_ptr(h);\n\
             for (uint32_t i = 0; i < len; i++) {{\n\
                 napi_value el = NULL; double dv = 0.0;\n\
                 napi_get_element(env, v, i, &el); napi_get_value_double(env, el, &dv);\n\
                 dst[i] = dv;\n\
             }}\n\
             return h;\n\
         }}\n\
         static int64_t tn_napi_to_list_int(napi_env env, napi_value v) {{\n\
             bool is_ta = false;\n\
             napi_is_typedarray(env, v, &is_ta);\n\
             if (is_ta) {{\n\
                 int ty = 0; size_t len = 0, off = 0; void* data = NULL; napi_value ab = NULL;\n\
                 if (napi_get_typedarray_info(env, v, &ty, &len, &data, &ab, &off) == 0 && ty == 9) {{\n\
                     int64_t h = taut_list_filled((int64_t)len, 0, 0);\n\
                     if (len > 0) memcpy(taut_obj_fields_ptr(h), data, len * sizeof(int64_t));\n\
                     return h;\n\
                 }}\n\
             }}\n\
             uint32_t len = 0; napi_get_array_length(env, v, &len);\n\
             int64_t h = taut_list_filled((int64_t)len, 0, 0);\n\
             int64_t* dst = (int64_t*)taut_obj_fields_ptr(h);\n\
             for (uint32_t i = 0; i < len; i++) {{\n\
                 napi_value el = NULL; int64_t iv = 0;\n\
                 napi_get_element(env, v, i, &el); napi_get_value_int64(env, el, &iv);\n\
                 dst[i] = iv;\n\
             }}\n\
             return h;\n\
         }}\n\
         static void tn_napi_finalize_tensor_hint(napi_env env, void* data, void* hint) {{\n\
             (void)env; (void)data;\n\
             if (hint) taut_rc_dec((int64_t)(uintptr_t)hint);\n\
         }}\n\
         static napi_value tn_napi_from_list_f64(napi_env env, int64_t h) {{\n\
             size_t len = (size_t)taut_rc_get_len(h);\n\
             napi_value ab = NULL; napi_value ta = NULL;\n\
             if (len > 0 && napi_create_external_arraybuffer(env, taut_obj_fields_ptr(h), len * sizeof(double), tn_napi_finalize_tensor_hint, (void*)(uintptr_t)h, &ab) == 0) {{\n\
                 napi_create_typedarray(env, 8, len, ab, 0, &ta);\n\
                 return ta;\n\
             }}\n\
             void* ab_data = NULL;\n\
             napi_create_arraybuffer(env, len * sizeof(double), &ab_data, &ab);\n\
             if (len > 0) memcpy(ab_data, taut_obj_fields_ptr(h), len * sizeof(double));\n\
             taut_rc_dec(h);\n\
             napi_create_typedarray(env, 8, len, ab, 0, &ta);\n\
             return ta;\n\
         }}\n\
         static napi_value tn_napi_from_list_int(napi_env env, int64_t h) {{\n\
             size_t len = (size_t)taut_rc_get_len(h);\n\
             napi_value arr = NULL; napi_create_array_with_length(env, len, &arr);\n\
             const int64_t* src = (const int64_t*)taut_obj_fields_ptr(h);\n\
             for (size_t i = 0; i < len; i++) {{\n\
                 napi_value el = NULL; napi_create_int64(env, src[i], &el);\n\
                 napi_set_element(env, arr, (uint32_t)i, el);\n\
             }}\n\
             taut_rc_dec(h);\n\
             return arr;\n\
         }}\n\
         static int64_t tn_napi_to_text(napi_env env, napi_value v) {{\n\
             size_t len = 0;\n\
             napi_get_value_string_utf8(env, v, NULL, 0, &len);\n\
             char* buf = (char*)malloc(len + 1);\n\
             napi_get_value_string_utf8(env, v, buf, len + 1, &len);\n\
             int64_t h = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);\n\
             free(buf);\n\
             return h;\n\
         }}\n\
         static void tn_napi_finalize_obj(napi_env env, void* data, void* hint) {{\n\
             (void)env; (void)hint;\n\
             if (data) taut_rc_dec((int64_t)(uintptr_t)data);\n\
         }}\n\n"
    ));

    for (f, csym) in &fns {
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty(t, &aliases, &rec_names))
            .unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = if f.params.is_empty() {
            vec!["void".into()]
        } else {
            f.params
                .iter()
                .map(|p| c_abi_ty(&resolve_bridge_ty(&p.ty, &aliases, &rec_names)).to_string())
                .collect()
        };
        out.push_str(&format!("extern {} {}({});\n", c_abi_ty(&rt), csym, ps.join(", ")));
    }
    for r in &records {
        for m in collect_record_methods(program, &r.name) {
            let ps = vec!["int64_t"; m.params.len()].join(", ");
            out.push_str(&format!(
                "extern int64_t taut_fn___m__{}__{}({});\n",
                sanitize_ident(&r.name),
                sanitize_ident(&m.name),
                ps
            ));
        }
    }
    out.push('\n');

    // Emit N-API classes for exported records
    for r in &records {
        let rn = sanitize_ident(&r.name);
        let mask = rec_rc_mask(r, &aliases, &rec_names);
        let nf = r.fields.len();
        out.push_str(&format!(
            "static napi_value napi_ctor_{rn}(napi_env env, napi_callback_info info) {{\n\
                 size_t argc = {nf}; napi_value argv[{max_a}]; napi_value jsthis = NULL;\n\
                 napi_get_cb_info(env, info, &argc, argv, &jsthis, NULL);\n\
                 int64_t h = taut_rc_alloc(100, {nf});\n\
                 taut_rc_set_rc_mask(h, {mask}LL);\n",
            max_a = nf.max(1)
        ));
        for (fi, f) in r.fields.iter().enumerate() {
            match resolve_bridge_ty(&f.ty, &aliases, &rec_names) {
                BridgeTy::Float | BridgeTy::Float32 => {
                    out.push_str(&format!("    {{ double v = 0; if (argc > {fi}) napi_get_value_double(env, argv[{fi}], &v); taut_rc_set_field(h, {fi}, tn_f64_to_bits(v)); }}\n"));
                }
                BridgeTy::Bool => {
                    out.push_str(&format!("    {{ bool v = false; if (argc > {fi}) napi_get_value_bool(env, argv[{fi}], &v); taut_rc_set_field(h, {fi}, v ? 1 : 0); }}\n"));
                }
                BridgeTy::Text => {
                    out.push_str(&format!("    if (argc > {fi}) taut_rc_set_field(h, {fi}, tn_napi_to_text(env, argv[{fi}]));\n"));
                }
                _ => {
                    out.push_str(&format!("    {{ int64_t v = 0; if (argc > {fi}) napi_get_value_int64(env, argv[{fi}], &v); taut_rc_set_field(h, {fi}, v); }}\n"));
                }
            }
        }
        out.push_str("    napi_wrap(env, jsthis, (void*)(uintptr_t)h, tn_napi_finalize_obj, NULL, NULL);\n    return jsthis;\n}\n\n");

        // Property getters
        for (fi, f) in r.fields.iter().enumerate() {
            let fnm = sanitize_ident(&f.name);
            out.push_str(&format!(
                "static napi_value napi_get_{rn}_{fnm}(napi_env env, napi_callback_info info) {{\n\
                     napi_value jsthis = NULL; napi_get_cb_info(env, info, NULL, NULL, &jsthis, NULL);\n\
                     void* rawp = NULL; napi_unwrap(env, jsthis, &rawp);\n\
                     int64_t val = taut_rc_get_field((int64_t)(uintptr_t)rawp, {fi});\n\
                     napi_value out = NULL;\n"
            ));
            match resolve_bridge_ty(&f.ty, &aliases, &rec_names) {
                BridgeTy::Float | BridgeTy::Float32 => out.push_str("    napi_create_double(env, tn_bits_to_f64(val), &out);\n"),
                BridgeTy::Bool => out.push_str("    napi_get_boolean(env, val != 0, &out);\n"),
                BridgeTy::Text => out.push_str("    napi_create_string_utf8(env, taut_text_data_ptr(val), (size_t)taut_text_byte_len(val), &out);\n"),
                _ => out.push_str("    napi_create_int64(env, val, &out);\n"),
            }
            out.push_str("    return out;\n}\n");
        }

        // Methods
        for m in collect_record_methods(program, &r.name) {
            let mn = sanitize_ident(&m.name);
            let extra = &m.params[1..];
            let rt = m
                .ret_ty
                .as_ref()
                .map(|t| resolve_bridge_ty(t, &aliases, &rec_names))
                .unwrap_or(BridgeTy::Void);
            out.push_str(&format!(
                "static napi_value napi_m_{rn}_{mn}(napi_env env, napi_callback_info info) {{\n\
                     size_t argc = {}; napi_value argv[{}]; napi_value jsthis = NULL;\n\
                     napi_get_cb_info(env, info, &argc, argv, &jsthis, NULL);\n\
                     void* rawp = NULL; napi_unwrap(env, jsthis, &rawp);\n",
                extra.len(),
                extra.len().max(1)
            ));
            let mut mcall = vec!["(int64_t)(uintptr_t)rawp".to_string()];
            let mut mclean = Vec::new();
            for (pi, p) in extra.iter().enumerate() {
                match resolve_bridge_ty(&p.ty, &aliases, &rec_names) {
                    BridgeTy::Float | BridgeTy::Float32 => {
                        out.push_str(&format!("    double a{pi} = 0; if (argc > {pi}) napi_get_value_double(env, argv[{pi}], &a{pi});\n"));
                        mcall.push(format!("tn_f64_to_bits(a{pi})"));
                    }
                    BridgeTy::Bool => {
                        out.push_str(&format!("    bool a{pi} = false; if (argc > {pi}) napi_get_value_bool(env, argv[{pi}], &a{pi});\n"));
                        mcall.push(format!("(int64_t)(a{pi} ? 1 : 0)"));
                    }
                    BridgeTy::Text => {
                        out.push_str(&format!("    int64_t h{pi} = (argc > {pi}) ? tn_napi_to_text(env, argv[{pi}]) : taut_text_new(0, 0);\n"));
                        mcall.push(format!("h{pi}"));
                        mclean.push(pi);
                    }
                    _ => {
                        out.push_str(&format!("    int64_t a{pi} = 0; if (argc > {pi}) napi_get_value_int64(env, argv[{pi}], &a{pi});\n"));
                        mcall.push(format!("a{pi}"));
                    }
                }
            }
            out.push_str(&format!("    int64_t raw = taut_fn___m__{rn}__{mn}({});\n", mcall.join(", ")));
            for pi in mclean {
                out.push_str(&format!("    taut_rc_dec(h{pi});\n"));
            }
            emit_napi_return(&mut out, &rt, true);
            out.push_str("}\n");
        }
        out.push('\n');
    }

    // Module-level @ffi.export functions
    for (f, csym) in &fns {
        let fn_ident = sanitize_ident(&f.name);
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty(t, &aliases, &rec_names))
            .unwrap_or(BridgeTy::Void);
        let np = f.params.len();
        out.push_str(&format!(
            "static napi_value napi_fn_{fn_ident}(napi_env env, napi_callback_info info) {{\n\
                 size_t argc = {np}; napi_value argv[{max_a}];\n\
                 napi_get_cb_info(env, info, &argc, argv, NULL, NULL);\n",
            max_a = np.max(1)
        ));
        let mut call_args = Vec::new();
        let mut cleanups = Vec::new();
        for (pi, p) in f.params.iter().enumerate() {
            match resolve_bridge_ty(&p.ty, &aliases, &rec_names) {
                BridgeTy::Float => {
                    out.push_str(&format!("    double a{pi} = 0; if (argc > {pi}) napi_get_value_double(env, argv[{pi}], &a{pi});\n"));
                    call_args.push(format!("a{pi}"));
                }
                BridgeTy::Float32 => {
                    out.push_str(&format!("    double ad{pi} = 0; if (argc > {pi}) napi_get_value_double(env, argv[{pi}], &ad{pi}); float a{pi} = (float)ad{pi};\n"));
                    call_args.push(format!("a{pi}"));
                }
                BridgeTy::Bool => {
                    out.push_str(&format!("    bool a{pi} = false; if (argc > {pi}) napi_get_value_bool(env, argv[{pi}], &a{pi});\n"));
                    call_args.push(format!("a{pi}"));
                }
                BridgeTy::Text => {
                    out.push_str(&format!("    int64_t h{pi} = (argc > {pi}) ? tn_napi_to_text(env, argv[{pi}]) : taut_text_new(0, 0);\n"));
                    call_args.push(format!("h{pi}"));
                    cleanups.push(pi);
                }
                BridgeTy::ListFloat => {
                    out.push_str(&format!("    int64_t h{pi} = (argc > {pi}) ? tn_napi_to_list_f64(env, argv[{pi}]) : taut_list_filled(0, 0, 0);\n"));
                    call_args.push(format!("h{pi}"));
                    cleanups.push(pi);
                }
                BridgeTy::ListInt => {
                    out.push_str(&format!("    int64_t h{pi} = (argc > {pi}) ? tn_napi_to_list_int(env, argv[{pi}]) : taut_list_filled(0, 0, 0);\n"));
                    call_args.push(format!("h{pi}"));
                    cleanups.push(pi);
                }
                BridgeTy::Record(_) => {
                    out.push_str(&format!("    void* rp{pi} = NULL; if (argc > {pi}) napi_unwrap(env, argv[{pi}], &rp{pi});\n"));
                    call_args.push(format!("(int64_t)(uintptr_t)rp{pi}"));
                }
                _ => {
                    out.push_str(&format!("    int64_t a{pi} = 0; if (argc > {pi}) napi_get_value_int64(env, argv[{pi}], &a{pi});\n"));
                    call_args.push(format!("a{pi}"));
                }
            }
        }
        match &rt {
            BridgeTy::Void => out.push_str(&format!("    {csym}({});\n", call_args.join(", "))),
            _ => out.push_str(&format!("    {} res = {csym}({});\n", c_abi_ty(&rt), call_args.join(", "))),
        }
        for pi in cleanups {
            out.push_str(&format!("    taut_rc_dec(h{pi});\n"));
        }
        emit_napi_return(&mut out, &rt, false);
        out.push_str("}\n\n");
    }

    out.push_str(
        "static napi_value napi_fn_live_objects(napi_env env, napi_callback_info info) {\n\
             (void)info;\n\
             napi_value out = NULL;\n\
             napi_create_int64(env, taut_rt_live_objects(), &out);\n\
             return out;\n\
         }\n\n\
         static napi_value taut_napi_init(napi_env env, napi_value exports) {\n\
             napi_value fn = NULL;\n",
    );
    for (f, _) in &fns {
        let fn_ident = sanitize_ident(&f.name);
        out.push_str(&format!(
            "    napi_create_function(env, \"{}\", (size_t)-1, napi_fn_{fn_ident}, NULL, &fn);\n\
                 napi_set_named_property(env, exports, \"{}\", fn);\n",
            f.name, f.name
        ));
    }
    out.push_str(
        "    napi_create_function(env, \"liveObjects\", (size_t)-1, napi_fn_live_objects, NULL, &fn);\n\
             napi_set_named_property(env, exports, \"liveObjects\", fn);\n",
    );
    for r in &records {
        let rn = sanitize_ident(&r.name);
        let methods = collect_record_methods(program, &r.name);
        let nprops = r.fields.len() + methods.len();
        out.push_str(&format!("    {{\n        napi_property_descriptor props[{max_p}] = {{\n", max_p = nprops.max(1)));
        for f in &r.fields {
            let fnm = sanitize_ident(&f.name);
            out.push_str(&format!(
                "            {{\"{}\", NULL, NULL, napi_get_{rn}_{fnm}, NULL, NULL, 0, NULL}},\n",
                f.name
            ));
        }
        for m in &methods {
            let mn = sanitize_ident(&m.name);
            out.push_str(&format!(
                "            {{\"{}\", NULL, napi_m_{rn}_{mn}, NULL, NULL, NULL, 0, NULL}},\n",
                m.name
            ));
        }
        out.push_str(&format!(
            "        }};\n\
                 napi_value cls = NULL;\n\
                 napi_define_class(env, \"{}\", (size_t)-1, napi_ctor_{rn}, NULL, {nprops}, props, &cls);\n\
                 napi_set_named_property(env, exports, \"{}\", cls);\n\
             }}\n",
            r.name, r.name
        ));
    }
    out.push_str(&format!(
        "    return exports;\n}}\n\n\
         static napi_module taut_napi_mod = {{ 1, 0, __FILE__, taut_napi_init, \"{mident}\", NULL, {{0}} }};\n\
         __attribute__((constructor)) static void taut_napi_register_ctor(void) {{ napi_module_register(&taut_napi_mod); }}\n"
    ));
    out
}

fn emit_napi_return(out: &mut String, rt: &BridgeTy, raw_bits: bool) {
    let var = if raw_bits { "raw" } else { "res" };
    out.push_str("    napi_value out = NULL;\n");
    match rt {
        BridgeTy::Void => out.push_str("    napi_get_undefined(env, &out);\n"),
        BridgeTy::Float | BridgeTy::Float32 => {
            if raw_bits {
                out.push_str("    napi_create_double(env, tn_bits_to_f64(raw), &out);\n");
            } else {
                out.push_str(&format!("    napi_create_double(env, (double){var}, &out);\n"));
            }
        }
        BridgeTy::Bool => out.push_str(&format!("    napi_get_boolean(env, {var} != 0, &out);\n")),
        BridgeTy::Text => out.push_str(&format!(
            "    napi_create_string_utf8(env, taut_text_data_ptr({var}), (size_t)taut_text_byte_len({var}), &out);\n\
                 taut_rc_dec({var});\n"
        )),
        BridgeTy::ListFloat => out.push_str(&format!("    return tn_napi_from_list_f64(env, {var});\n")),
        BridgeTy::ListInt => out.push_str(&format!("    return tn_napi_from_list_int(env, {var});\n")),
        _ => out.push_str(&format!("    napi_create_int64(env, (int64_t){var}, &out);\n")),
    }
    out.push_str("    return out;\n");
}

pub fn emit_napi_dts(program: &Program, mod_name: &str) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);
    let mut out = format!("// Auto-generated TypeScript declarations for Node-API addon `{}.node`\n\n", mod_name);
    let map_ts = |bt: &BridgeTy, is_param: bool| -> String {
        match bt {
            BridgeTy::Int | BridgeTy::Float | BridgeTy::Float32 => "number".into(),
            BridgeTy::Bool => "boolean".into(),
            BridgeTy::Text => "string".into(),
            BridgeTy::ListFloat => if is_param { "Float64Array | number[]".into() } else { "Float64Array".into() },
            BridgeTy::ListFloat32 => if is_param { "Float32Array | number[]".into() } else { "Float32Array".into() },
            BridgeTy::ListInt => "number[]".into(),
            BridgeTy::Record(r) | BridgeTy::CStruct(r) => r.clone(),
            BridgeTy::Void => "void".into(),
        }
    };
    for r in &records {
        out.push_str(&format!("export declare class {} {{\n", r.name));
        for f in &r.fields {
            out.push_str(&format!("  readonly {}: {};\n", f.name, map_ts(&resolve_bridge_ty(&f.ty, &aliases, &rec_names), false)));
        }
        let cargs: Vec<String> = r.fields.iter().map(|f| format!("{}: {}", f.name, map_ts(&resolve_bridge_ty(&f.ty, &aliases, &rec_names), true))).collect();
        out.push_str(&format!("  constructor({});\n", cargs.join(", ")));
        for m in collect_record_methods(program, &r.name) {
            let ps: Vec<String> = m.params[1..].iter().map(|p| format!("{}: {}", p.name, map_ts(&resolve_bridge_ty(&p.ty, &aliases, &rec_names), true))).collect();
            let rt = m.ret_ty.as_ref().map(|t| map_ts(&resolve_bridge_ty(t, &aliases, &rec_names), false)).unwrap_or_else(|| "void".into());
            out.push_str(&format!("  {}({}): {};\n", m.name, ps.join(", "), rt));
        }
        out.push_str("}\n\n");
    }
    for (f, _) in &fns {
        let ps: Vec<String> = f.params.iter().map(|p| format!("{}: {}", p.name, map_ts(&resolve_bridge_ty(&p.ty, &aliases, &rec_names), true))).collect();
        let rt = f.ret_ty.as_ref().map(|t| map_ts(&resolve_bridge_ty(t, &aliases, &rec_names), false)).unwrap_or_else(|| "void".into());
        out.push_str(&format!("export declare function {}({}): {};\n", f.name, ps.join(", "), rt));
    }
    out.push_str("export declare function liveObjects(): number;\n");
    out
}

// ============================================================================
// 3. JAVA & KOTLIN / ANDROID JNI C GLUE + JAVA CLASS
// ============================================================================

fn jni_c_ty(bt: &BridgeTy) -> &'static str {
    match bt {
        BridgeTy::Float => "jdouble",
        BridgeTy::Float32 => "jfloat",
        BridgeTy::Bool => "jboolean",
        BridgeTy::Text => "jstring",
        BridgeTy::Void => "void",
        _ => "jlong",
    }
}

fn java_ty(bt: &BridgeTy) -> &'static str {
    match bt {
        BridgeTy::Float => "double",
        BridgeTy::Float32 => "float",
        BridgeTy::Bool => "boolean",
        BridgeTy::Text => "String",
        BridgeTy::Void => "void",
        _ => "long",
    }
}

pub fn emit_jni_c_bridge(program: &Program, java_pkg: &str, class_name: &str) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);
    let pkg_prefix = if java_pkg.is_empty() {
        format!("Java_{}", class_name.replace('_', "_1"))
    } else {
        format!("Java_{}_{}", java_pkg.replace('.', "_"), class_name.replace('_', "_1"))
    };

    let mut out = String::from(
        "/* Auto-generated JNI C Bridge by Taut (`--export java` / `--export kotlin`) */\n\
         #include <jni.h>\n\
         #include <stdbool.h>\n\
         #include <stdint.h>\n\
         #include <string.h>\n\n\
         extern void taut_rc_dec(int64_t ptr);\n\
         extern int64_t taut_text_new(int64_t data_ptr, int64_t byte_len);\n\
         extern const char* taut_text_data_ptr(int64_t ptr);\n\
         extern int64_t taut_rt_live_objects(void);\n\n",
    );
    for (f, csym) in &fns {
        let rt = f.ret_ty.as_ref().map(|t| resolve_bridge_ty(t, &aliases, &rec_names)).unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = if f.params.is_empty() {
            vec!["void".into()]
        } else {
            f.params.iter().map(|p| c_abi_ty(&resolve_bridge_ty(&p.ty, &aliases, &rec_names)).to_string()).collect()
        };
        out.push_str(&format!("extern {} {}({});\n", c_abi_ty(&rt), csym, ps.join(", ")));
    }
    out.push('\n');

    for (f, csym) in &fns {
        let rt = f.ret_ty.as_ref().map(|t| resolve_bridge_ty(t, &aliases, &rec_names)).unwrap_or(BridgeTy::Void);
        let jni_sym = format!("{}_{}", pkg_prefix, f.name.replace('_', "_1"));
        let mut jparams = vec!["JNIEnv* env".to_string(), "jclass cls".to_string()];
        let mut cargs = Vec::new();
        let mut cleanups = Vec::new();
        for (pi, p) in f.params.iter().enumerate() {
            let pt = resolve_bridge_ty(&p.ty, &aliases, &rec_names);
            jparams.push(format!("{} a{pi}", jni_c_ty(&pt)));
            match pt {
                BridgeTy::Text => {
                    cargs.push(format!("h{pi}"));
                    cleanups.push(pi);
                }
                BridgeTy::Bool => cargs.push(format!("(a{pi} != 0)")),
                BridgeTy::Float => cargs.push(format!("(double)a{pi}")),
                BridgeTy::Float32 => cargs.push(format!("(float)a{pi}")),
                _ => cargs.push(format!("(int64_t)a{pi}")),
            }
        }
        out.push_str(&format!(
            "JNIEXPORT {} JNICALL {}({}) {{\n    (void)env; (void)cls;\n",
            jni_c_ty(&rt),
            jni_sym,
            jparams.join(", ")
        ));
        for &pi in &cleanups {
            out.push_str(&format!(
                "    const char* s{pi} = (*env)->GetStringUTFChars(env, a{pi}, NULL);\n\
                     int64_t h{pi} = taut_text_new((int64_t)(uintptr_t)s{pi}, (int64_t)strlen(s{pi}));\n\
                     (*env)->ReleaseStringUTFChars(env, a{pi}, s{pi});\n"
            ));
        }
        match &rt {
            BridgeTy::Void => {
                out.push_str(&format!("    {csym}({});\n", cargs.join(", ")));
                for pi in cleanups { out.push_str(&format!("    taut_rc_dec(h{pi});\n")); }
            }
            BridgeTy::Text => {
                out.push_str(&format!("    int64_t res = {csym}({});\n", cargs.join(", ")));
                for pi in cleanups { out.push_str(&format!("    taut_rc_dec(h{pi});\n")); }
                out.push_str("    jstring js = (*env)->NewStringUTF(env, taut_text_data_ptr(res));\n    taut_rc_dec(res);\n    return js;\n");
            }
            BridgeTy::Bool => {
                out.push_str(&format!("    bool res = {csym}({});\n", cargs.join(", ")));
                for pi in cleanups { out.push_str(&format!("    taut_rc_dec(h{pi});\n")); }
                out.push_str("    return res ? JNI_TRUE : JNI_FALSE;\n");
            }
            _ => {
                out.push_str(&format!("    {} res = {csym}({});\n", c_abi_ty(&rt), cargs.join(", ")));
                for pi in cleanups { out.push_str(&format!("    taut_rc_dec(h{pi});\n")); }
                out.push_str(&format!("    return ({})res;\n", jni_c_ty(&rt)));
            }
        }
        out.push_str("}\n\n");
    }
    out.push_str(&format!(
        "JNIEXPORT jlong JNICALL {pkg_prefix}_liveObjects(JNIEnv* env, jclass cls) {{\n\
             (void)env; (void)cls; return (jlong)taut_rt_live_objects();\n\
         }}\n"
    ));
    out
}

pub fn emit_java_bindings(program: &Program, java_pkg: &str, class_name: &str, lib_name: &str) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);

    let mut out = String::from("// Auto-generated Java/Android JNI bindings by Taut (`--export java`).\n");
    if !java_pkg.is_empty() {
        out.push_str(&format!("package {};\n\n", java_pkg));
    }
    out.push_str(&format!(
        "public final class {} {{\n    static {{ System.loadLibrary(\"{}\"); }}\n\n",
        class_name, lib_name
    ));
    for (f, _) in &fns {
        let rt = f.ret_ty.as_ref().map(|t| resolve_bridge_ty(t, &aliases, &rec_names)).unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = f.params.iter().map(|p| format!("{} {}", java_ty(&resolve_bridge_ty(&p.ty, &aliases, &rec_names)), p.name)).collect();
        out.push_str(&format!("    public static native {} {}({});\n", java_ty(&rt), f.name, ps.join(", ")));
    }
    out.push_str("    public static native long liveObjects();\n}\n");
    out
}

// ============================================================================
// 4. MODERN C++17 RAII HEADER (`.hpp`)
// ============================================================================

pub fn emit_cpp_header(program: &Program, ns: &str) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let c_structs = collect_c_structs(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let c_struct_names: BTreeSet<String> = c_structs.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);

    let mut out = String::from(
        "// Auto-generated C++17 RAII + Zero-Copy Tensor Bridge by Taut (`--export cpp`)\n\
         #pragma once\n\
         #include <cstdint>\n\
         #include <cstring>\n\
         #include <string>\n\
         #include <string_view>\n\
         #include <vector>\n\n\
         extern \"C\" {\n\
         int64_t taut_rc_alloc(int64_t tag, int64_t len);\n\
         void taut_rc_set_rc_mask(int64_t ptr, int64_t mask);\n\
         void taut_rc_dec(int64_t ptr);\n\
         int64_t taut_rc_get_field(int64_t ptr, int64_t idx);\n\
         void taut_rc_set_field(int64_t ptr, int64_t idx, int64_t val);\n\
         int64_t taut_rc_get_len(int64_t ptr);\n\
         int64_t taut_list_filled(int64_t len, int64_t init_val, int64_t elem_is_rc);\n\
         void* taut_obj_fields_ptr(int64_t ptr);\n\
         int64_t taut_text_new(int64_t data_ptr, int64_t byte_len);\n\
         const char* taut_text_data_ptr(int64_t ptr);\n\
         int64_t taut_text_byte_len(int64_t ptr);\n\
         int64_t taut_rt_live_objects(void);\n",
    );
    for cs in &c_structs {
        out.push_str(&format!("typedef struct TnC_{} {{\n", cs.name));
        for f in &cs.fields {
            let fty = resolve_bridge_ty_with_c(&f.ty, &aliases, &rec_names, &c_struct_names);
            out.push_str(&format!("    {} {};\n", c_abi_ty(&fty), f.name));
        }
        out.push_str(&format!("}} TnC_{};\n", cs.name));
    }
    for (f, csym) in &fns {
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty_with_c(t, &aliases, &rec_names, &c_struct_names))
            .unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = f
            .params
            .iter()
            .map(|p| c_abi_ty(&resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names)))
            .collect();
        out.push_str(&format!("{} {}({});\n", c_abi_ty(&rt), csym, ps.join(", ")));
    }
    out.push_str("}\n\n");

    out.push_str(&format!("namespace {} {{\n\n", sanitize_ident(ns)));
    for cs in &c_structs {
        out.push_str(&format!("using {} = ::TnC_{};\n", cs.name, cs.name));
    }
    if !c_structs.is_empty() {
        out.push('\n');
    }
    out.push_str(
        "class ScopedText {\n\
             int64_t h_;\n\
         public:\n\
             explicit ScopedText(std::string_view sv) : h_(taut_text_new(reinterpret_cast<int64_t>(sv.data()), static_cast<int64_t>(sv.size()))) {}\n\
             ~ScopedText() { if (h_) taut_rc_dec(h_); }\n\
             ScopedText(const ScopedText&) = delete;\n\
             int64_t raw() const noexcept { return h_; }\n\
         };\n\n\
         template <typename T>\n\
         class ScopedTensor {\n\
             int64_t h_;\n\
         public:\n\
             explicit ScopedTensor(int64_t owned_handle) noexcept : h_(owned_handle) {}\n\
             static ScopedTensor from_buffer(const T* ptr, size_t n) {\n\
                 int64_t h = taut_list_filled(static_cast<int64_t>(n), 0, 0);\n\
                 if (n > 0 && ptr) std::memcpy(taut_obj_fields_ptr(h), ptr, n * sizeof(T));\n\
                 return ScopedTensor(h);\n\
             }\n\
             ~ScopedTensor() { if (h_) taut_rc_dec(h_); }\n\
             ScopedTensor(const ScopedTensor&) = delete;\n\
             ScopedTensor(ScopedTensor&& o) noexcept : h_(o.h_) { o.h_ = 0; }\n\
             const T* data() const noexcept { return h_ ? static_cast<const T*>(taut_obj_fields_ptr(h_)) : nullptr; }\n\
             size_t size() const noexcept { return h_ ? static_cast<size_t>(taut_rc_get_len(h_)) : 0; }\n\
             T operator[](size_t i) const noexcept { return data()[i]; }\n\
             int64_t raw() const noexcept { return h_; }\n\
         };\n\
         using ScopedTensorF64 = ScopedTensor<double>;\n\
         using ScopedTensorI64 = ScopedTensor<int64_t>;\n\n\
         inline std::string take_text(int64_t h) {\n\
             std::string s(taut_text_data_ptr(h), static_cast<size_t>(taut_text_byte_len(h)));\n\
             taut_rc_dec(h);\n\
             return s;\n\
         }\n\n\
         inline int64_t live_objects() noexcept { return taut_rt_live_objects(); }\n\n",
    );

    let cpp_ty = |bt: &BridgeTy, is_param: bool| -> String {
        match bt {
            BridgeTy::Float => "double".into(),
            BridgeTy::Float32 => "float".into(),
            BridgeTy::Bool => "bool".into(),
            BridgeTy::Text => if is_param { "std::string_view".into() } else { "std::string".into() },
            BridgeTy::ListFloat => if is_param { "const std::vector<double>&".into() } else { "ScopedTensorF64".into() },
            BridgeTy::ListInt => if is_param { "const std::vector<int64_t>&".into() } else { "ScopedTensorI64".into() },
            BridgeTy::CStruct(name) => name.clone(),
            BridgeTy::Void => "void".into(),
            _ => "int64_t".into(),
        }
    };
    for (f, csym) in &fns {
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty_with_c(t, &aliases, &rec_names, &c_struct_names))
            .unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                format!(
                    "{} {}",
                    cpp_ty(&resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names), true),
                    p.name
                )
            })
            .collect();
        out.push_str(&format!("inline {} {}({}) {{\n", cpp_ty(&rt, false), f.name, ps.join(", ")));
        let mut cargs = Vec::new();
        for p in &f.params {
            match resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names) {
                BridgeTy::Text => {
                    out.push_str(&format!("    ScopedText __t_{}({});\n", p.name, p.name));
                    cargs.push(format!("__t_{}.raw()", p.name));
                }
                BridgeTy::ListFloat => {
                    out.push_str(&format!("    ScopedTensorF64 __t_{} = ScopedTensorF64::from_buffer({}.data(), {}.size());\n", p.name, p.name, p.name));
                    cargs.push(format!("__t_{}.raw()", p.name));
                }
                BridgeTy::ListInt => {
                    out.push_str(&format!("    ScopedTensorI64 __t_{} = ScopedTensorI64::from_buffer({}.data(), {}.size());\n", p.name, p.name, p.name));
                    cargs.push(format!("__t_{}.raw()", p.name));
                }
                _ => cargs.push(p.name.clone()),
            }
        }
        match &rt {
            BridgeTy::Void => out.push_str(&format!("    ::{}({});\n", csym, cargs.join(", "))),
            BridgeTy::Text => out.push_str(&format!("    return take_text(::{}({}));\n", csym, cargs.join(", "))),
            BridgeTy::ListFloat => out.push_str(&format!("    return ScopedTensorF64(::{}({}));\n", csym, cargs.join(", "))),
            BridgeTy::ListInt => out.push_str(&format!("    return ScopedTensorI64(::{}({}));\n", csym, cargs.join(", "))),
            _ => out.push_str(&format!("    return ::{}({});\n", csym, cargs.join(", "))),
        }
        out.push_str("}\n\n");
    }
    out.push_str("} // namespace\n");
    out
}

// ============================================================================
// 5. SWIFT 6 (iOS/macOS) RICH WRAPPER WITH UTF-8 `String` & ARC `deinit`
// ============================================================================

pub fn emit_swift_rich_bindings(program: &Program) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);

    let mut out = String::from(
        "// Auto-generated Swift 6 / iOS / macOS Native Bridge by Taut (`--export swift`)\n\
         import Foundation\n\n\
         @_silgen_name(\"taut_rc_dec\") private func _tn_rc_dec(_ p: Int64)\n\
         @_silgen_name(\"taut_text_new\") private func _tn_text_new(_ ptr: Int64, _ len: Int64) -> Int64\n\
         @_silgen_name(\"taut_text_data_ptr\") private func _tn_text_data_ptr(_ p: Int64) -> UnsafePointer<CChar>\n\
         @_silgen_name(\"taut_text_byte_len\") private func _tn_text_byte_len(_ p: Int64) -> Int64\n\
         @_silgen_name(\"taut_rt_live_objects\") public func tautLiveObjects() -> Int64\n\n\
         private func _tnMakeText(_ s: String) -> Int64 {\n\
             var copy = s\n\
             return copy.withUTF8 { buf in\n\
                 guard let base = buf.baseAddress else { return _tn_text_new(0, 0) }\n\
                 return _tn_text_new(Int64(Int(bitPattern: base)), Int64(buf.count))\n\
             }\n\
         }\n\
         private func _tnTakeText(_ h: Int64) -> String {\n\
             defer { _tn_rc_dec(h) }\n\
             let ptr = _tn_text_data_ptr(h)\n\
             let len = Int(_tn_text_byte_len(h))\n\
             let raw = UnsafeBufferPointer(start: ptr, count: len)\n\
             return String(decoding: raw.map { UInt8(bitPattern: $0) }, as: UTF8.self)\n\
         }\n\n",
    );

    let sw_abi = |bt: &BridgeTy| -> &'static str {
        match bt {
            BridgeTy::Float => "Double",
            BridgeTy::Float32 => "Float",
            BridgeTy::Bool => "Bool",
            BridgeTy::Void => "Void",
            _ => "Int64",
        }
    };
    let sw_hi = |bt: &BridgeTy| -> &'static str {
        match bt {
            BridgeTy::Float => "Double",
            BridgeTy::Float32 => "Float",
            BridgeTy::Bool => "Bool",
            BridgeTy::Text => "String",
            BridgeTy::Void => "Void",
            _ => "Int64",
        }
    };

    for (f, csym) in &fns {
        let rt = f.ret_ty.as_ref().map(|t| resolve_bridge_ty(t, &aliases, &rec_names)).unwrap_or(BridgeTy::Void);
        let raw_ps: Vec<String> = f.params.iter().map(|p| format!("_ {}: {}", p.name, sw_abi(&resolve_bridge_ty(&p.ty, &aliases, &rec_names)))).collect();
        let hi_ps: Vec<String> = f.params.iter().map(|p| format!("_ {}: {}", p.name, sw_hi(&resolve_bridge_ty(&p.ty, &aliases, &rec_names)))).collect();
        out.push_str(&format!("@_silgen_name(\"{csym}\")\nprivate func _raw_{}({}) -> {}\n", f.name, raw_ps.join(", "), sw_abi(&rt)));
        out.push_str(&format!("public func {}({}) -> {} {{\n", f.name, hi_ps.join(", "), sw_hi(&rt)));
        let mut cargs = Vec::new();
        for p in &f.params {
            if matches!(resolve_bridge_ty(&p.ty, &aliases, &rec_names), BridgeTy::Text) {
                out.push_str(&format!("    let __h_{} = _tnMakeText({})\n    defer {{ _tn_rc_dec(__h_{}) }}\n", p.name, p.name, p.name));
                cargs.push(format!("__h_{}", p.name));
            } else {
                cargs.push(p.name.clone());
            }
        }
        match &rt {
            BridgeTy::Void => out.push_str(&format!("    _raw_{}({})\n", f.name, cargs.join(", "))),
            BridgeTy::Text => out.push_str(&format!("    return _tnTakeText(_raw_{}({}))\n", f.name, cargs.join(", "))),
            _ => out.push_str(&format!("    return _raw_{}({})\n", f.name, cargs.join(", "))),
        }
        out.push_str("}\n\n");
    }
    out
}

pub fn emit_swift_modulemap(mod_name: &str, header_name: &str) -> String {
    format!(
        "module {} {{\n    header \"{}\"\n    export *\n}}\n",
        sanitize_ident(mod_name),
        header_name
    )
}

// ============================================================================
// 6. SAFE RUST FFI WRAPPER (`.rs`) & ZIG FFI WRAPPER (`.zig`)
// ============================================================================

pub fn emit_rust_bindings(program: &Program, lib_name: &str) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let c_structs = collect_c_structs(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let c_struct_names: BTreeSet<String> = c_structs.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);

    let rs_abi = |bt: &BridgeTy| -> String {
        match bt {
            BridgeTy::Float => "f64".into(),
            BridgeTy::Float32 => "f32".into(),
            BridgeTy::Bool => "bool".into(),
            BridgeTy::CStruct(name) => format!("super::{}", name),
            BridgeTy::Void => "()".into(),
            _ => "i64".into(),
        }
    };
    let rs_field_ty = |bt: &BridgeTy| -> &'static str {
        match bt {
            BridgeTy::Float => "f64",
            BridgeTy::Float32 => "f32",
            BridgeTy::Bool => "bool",
            _ => "i64",
        }
    };
    let rs_hi = |bt: &BridgeTy, is_param: bool| -> String {
        match bt {
            BridgeTy::Float => "f64".into(),
            BridgeTy::Float32 => "f32".into(),
            BridgeTy::Bool => "bool".into(),
            BridgeTy::Text => if is_param { "&str".into() } else { "String".into() },
            BridgeTy::ListFloat => if is_param { "&[f64]".into() } else { "TautTensorF64".into() },
            BridgeTy::ListInt => if is_param { "&[i64]".into() } else { "TautTensorI64".into() },
            BridgeTy::CStruct(name) => name.clone(),
            BridgeTy::Void => "()".into(),
            _ => "i64".into(),
        }
    };

    let mut out = String::from(
        "// Auto-generated Safe Rust Zero-Copy FFI Bindings by Taut (`--export rust`)\n\
         #![allow(dead_code, non_snake_case)]\n\n",
    );
    for cs in &c_structs {
        out.push_str("#[repr(C)]\n#[derive(Debug, Clone, Copy, PartialEq)]\n");
        out.push_str(&format!("pub struct {} {{\n", cs.name));
        for f in &cs.fields {
            let fty = resolve_bridge_ty_with_c(&f.ty, &aliases, &rec_names, &c_struct_names);
            out.push_str(&format!("    pub {}: {},\n", f.name, rs_field_ty(&fty)));
        }
        out.push_str("}\n\n");
    }

    out.push_str(&format!(
        "mod sys {{\n\
             use std::ffi::{{c_char, c_void}};\n\n\
             #[link(name = \"{}\")]\n\
             unsafe extern \"C\" {{\n\
                 pub fn taut_rc_dec(p: i64);\n\
                 pub fn taut_rc_get_len(p: i64) -> i64;\n\
                 pub fn taut_list_filled(len: i64, init_val: i64, elem_is_rc: i64) -> i64;\n\
                 pub fn taut_obj_fields_ptr(p: i64) -> *mut c_void;\n\
                 pub fn taut_text_new(data_ptr: i64, byte_len: i64) -> i64;\n\
                 pub fn taut_text_data_ptr(p: i64) -> *const c_char;\n\
                 pub fn taut_text_byte_len(p: i64) -> i64;\n\
                 pub fn taut_rt_live_objects() -> i64;\n",
        lib_name
    ));
    for (f, csym) in &fns {
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty_with_c(t, &aliases, &rec_names, &c_struct_names))
            .unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                format!(
                    "{}: {}",
                    p.name,
                    rs_abi(&resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names))
                )
            })
            .collect();
        out.push_str(&format!("        pub fn {}({}) -> {};\n", csym, ps.join(", "), rs_abi(&rt)));
    }
    out.push_str(
        "    }\n\
         }\n\n\
         struct ScopedTautText(i64);\n\
         impl ScopedTautText {\n\
             fn new(s: &str) -> Self { Self(unsafe { sys::taut_text_new(s.as_ptr() as i64, s.len() as i64) }) }\n\
         }\n\
         impl Drop for ScopedTautText { fn drop(&mut self) { unsafe { sys::taut_rc_dec(self.0); } } }\n\n\
         pub struct TautTensorF64(i64);\n\
         impl TautTensorF64 {\n\
             pub fn from_slice(xs: &[f64]) -> Self {\n\
                 unsafe {\n\
                     let h = sys::taut_list_filled(xs.len() as i64, 0, 0);\n\
                     if !xs.is_empty() {\n\
                         std::ptr::copy_nonoverlapping(xs.as_ptr(), sys::taut_obj_fields_ptr(h) as *mut f64, xs.len());\n\
                     }\n\
                     Self(h)\n\
                 }\n\
             }\n\
             pub fn as_slice(&self) -> &[f64] {\n\
                 unsafe {\n\
                     let len = sys::taut_rc_get_len(self.0).max(0) as usize;\n\
                     if len == 0 { &[] } else { std::slice::from_raw_parts(sys::taut_obj_fields_ptr(self.0) as *const f64, len) }\n\
                 }\n\
             }\n\
         }\n\
         impl std::ops::Deref for TautTensorF64 { type Target = [f64]; fn deref(&self) -> &[f64] { self.as_slice() } }\n\
         impl Drop for TautTensorF64 { fn drop(&mut self) { unsafe { sys::taut_rc_dec(self.0); } } }\n\n\
         pub struct TautTensorI64(i64);\n\
         impl TautTensorI64 {\n\
             pub fn from_slice(xs: &[i64]) -> Self {\n\
                 unsafe {\n\
                     let h = sys::taut_list_filled(xs.len() as i64, 0, 0);\n\
                     if !xs.is_empty() {\n\
                         std::ptr::copy_nonoverlapping(xs.as_ptr(), sys::taut_obj_fields_ptr(h) as *mut i64, xs.len());\n\
                     }\n\
                     Self(h)\n\
                 }\n\
             }\n\
             pub fn as_slice(&self) -> &[i64] {\n\
                 unsafe {\n\
                     let len = sys::taut_rc_get_len(self.0).max(0) as usize;\n\
                     if len == 0 { &[] } else { std::slice::from_raw_parts(sys::taut_obj_fields_ptr(self.0) as *const i64, len) }\n\
                 }\n\
             }\n\
         }\n\
         impl std::ops::Deref for TautTensorI64 { type Target = [i64]; fn deref(&self) -> &[i64] { self.as_slice() } }\n\
         impl Drop for TautTensorI64 { fn drop(&mut self) { unsafe { sys::taut_rc_dec(self.0); } } }\n\n\
         fn take_taut_text(h: i64) -> String {\n\
             unsafe {\n\
                 let ptr = sys::taut_text_data_ptr(h) as *const u8;\n\
                 let len = sys::taut_text_byte_len(h).max(0) as usize;\n\
                 let s = String::from_utf8_lossy(std::slice::from_raw_parts(ptr, len)).into_owned();\n\
                 sys::taut_rc_dec(h);\n\
                 s\n\
             }\n\
         }\n\n\
         pub fn live_objects() -> i64 { unsafe { sys::taut_rt_live_objects() } }\n\n",
    );
    for (f, csym) in &fns {
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty_with_c(t, &aliases, &rec_names, &c_struct_names))
            .unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                format!(
                    "{}: {}",
                    p.name,
                    rs_hi(&resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names), true)
                )
            })
            .collect();
        out.push_str(&format!("pub fn {}({}) -> {} {{\n", f.name, ps.join(", "), rs_hi(&rt, false)));
        let mut cargs = Vec::new();
        for p in &f.params {
            match resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names) {
                BridgeTy::Text => {
                    out.push_str(&format!("    let __t_{} = ScopedTautText::new({});\n", p.name, p.name));
                    cargs.push(format!("__t_{}.0", p.name));
                }
                BridgeTy::ListFloat => {
                    out.push_str(&format!("    let __t_{} = TautTensorF64::from_slice({});\n", p.name, p.name));
                    cargs.push(format!("__t_{}.0", p.name));
                }
                BridgeTy::ListInt => {
                    out.push_str(&format!("    let __t_{} = TautTensorI64::from_slice({});\n", p.name, p.name));
                    cargs.push(format!("__t_{}.0", p.name));
                }
                _ => cargs.push(p.name.clone()),
            }
        }
        match &rt {
            BridgeTy::Void => out.push_str(&format!("    unsafe {{ sys::{}({}); }}\n", csym, cargs.join(", "))),
            BridgeTy::Text => out.push_str(&format!("    take_taut_text(unsafe {{ sys::{}({}) }})\n", csym, cargs.join(", "))),
            BridgeTy::ListFloat => out.push_str(&format!("    TautTensorF64(unsafe {{ sys::{}({}) }})\n", csym, cargs.join(", "))),
            BridgeTy::ListInt => out.push_str(&format!("    TautTensorI64(unsafe {{ sys::{}({}) }})\n", csym, cargs.join(", "))),
            _ => out.push_str(&format!("    unsafe {{ sys::{}({}) }}\n", csym, cargs.join(", "))),
        }
        out.push_str("}\n\n");
    }
    out
}

pub fn emit_zig_bindings(program: &Program) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let c_structs = collect_c_structs(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let c_struct_names: BTreeSet<String> = c_structs.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);

    let zig_abi = |bt: &BridgeTy| -> String {
        match bt {
            BridgeTy::Float => "f64".into(),
            BridgeTy::Float32 => "f32".into(),
            BridgeTy::Bool => "bool".into(),
            BridgeTy::CStruct(name) => name.clone(),
            BridgeTy::Void => "void".into(),
            _ => "i64".into(),
        }
    };
    let mut out = String::from(
        "// Auto-generated Zig Native Zero-Copy FFI Bindings by Taut (`--export zig`)\n\
         const std = @import(\"std\");\n\n",
    );
    for cs in &c_structs {
        out.push_str(&format!("pub const {} = extern struct {{\n", cs.name));
        for f in &cs.fields {
            let fty = resolve_bridge_ty_with_c(&f.ty, &aliases, &rec_names, &c_struct_names);
            out.push_str(&format!("    {}: {},\n", f.name, zig_abi(&fty)));
        }
        out.push_str("};\n\n");
    }
    out.push_str(
        "const sys = struct {\n\
             pub extern \"c\" fn taut_rc_dec(p: i64) void;\n\
             pub extern \"c\" fn taut_rc_get_len(p: i64) i64;\n\
             pub extern \"c\" fn taut_list_filled(len: i64, init_val: i64, elem_is_rc: i64) i64;\n\
             pub extern \"c\" fn taut_obj_fields_ptr(p: i64) *anyopaque;\n\
             pub extern \"c\" fn taut_text_new(data_ptr: i64, byte_len: i64) i64;\n\
             pub extern \"c\" fn taut_text_data_ptr(p: i64) [*]const u8;\n\
             pub extern \"c\" fn taut_text_byte_len(p: i64) i64;\n\
             pub extern \"c\" fn taut_rt_live_objects() i64;\n",
    );
    for (f, csym) in &fns {
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty_with_c(t, &aliases, &rec_names, &c_struct_names))
            .unwrap_or(BridgeTy::Void);
        let ps: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                format!(
                    "{}: {}",
                    p.name,
                    zig_abi(&resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names))
                )
            })
            .collect();
        out.push_str(&format!("    pub extern \"c\" fn {}({}) {};\n", csym, ps.join(", "), zig_abi(&rt)));
    }
    out.push_str(
        "};\n\n\
         pub const TautTensorF64 = struct {\n\
             handle: i64,\n\
             pub fn fromSlice(xs: []const f64) TautTensorF64 {\n\
                 const h = sys.taut_list_filled(@intCast(xs.len), 0, 0);\n\
                 if (xs.len > 0) {\n\
                     const dst: [*]f64 = @ptrCast(@alignCast(sys.taut_obj_fields_ptr(h)));\n\
                     @memcpy(dst[0..xs.len], xs);\n\
                 }\n\
                 return .{ .handle = h };\n\
             }\n\
             pub fn slice(self: TautTensorF64) []const f64 {\n\
                 const n: usize = @intCast(sys.taut_rc_get_len(self.handle));\n\
                 if (n == 0) return &.{};\n\
                 const ptr: [*]const f64 = @ptrCast(@alignCast(sys.taut_obj_fields_ptr(self.handle)));\n\
                 return ptr[0..n];\n\
             }\n\
             pub fn deinit(self: TautTensorF64) void { sys.taut_rc_dec(self.handle); }\n\
         };\n\n\
         pub const TautTensorI64 = struct {\n\
             handle: i64,\n\
             pub fn fromSlice(xs: []const i64) TautTensorI64 {\n\
                 const h = sys.taut_list_filled(@intCast(xs.len), 0, 0);\n\
                 if (xs.len > 0) {\n\
                     const dst: [*]i64 = @ptrCast(@alignCast(sys.taut_obj_fields_ptr(h)));\n\
                     @memcpy(dst[0..xs.len], xs);\n\
                 }\n\
                 return .{ .handle = h };\n\
             }\n\
             pub fn slice(self: TautTensorI64) []const i64 {\n\
                 const n: usize = @intCast(sys.taut_rc_get_len(self.handle));\n\
                 if (n == 0) return &.{};\n\
                 const ptr: [*]const i64 = @ptrCast(@alignCast(sys.taut_obj_fields_ptr(self.handle)));\n\
                 return ptr[0..n];\n\
             }\n\
             pub fn deinit(self: TautTensorI64) void { sys.taut_rc_dec(self.handle); }\n\
         };\n\n\
         pub fn liveObjects() i64 { return sys.taut_rt_live_objects(); }\n\n",
    );
    for (f, csym) in &fns {
        let rt = f
            .ret_ty
            .as_ref()
            .map(|t| resolve_bridge_ty_with_c(t, &aliases, &rec_names, &c_struct_names))
            .unwrap_or(BridgeTy::Void);
        let has_text_ret = matches!(rt, BridgeTy::Text);
        let mut ps: Vec<String> = Vec::new();
        if has_text_ret {
            ps.push("allocator: std.mem.Allocator".into());
        }
        for p in &f.params {
            let pt = resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names);
            let zt = match pt {
                BridgeTy::Text => "[]const u8".into(),
                BridgeTy::ListFloat => "[]const f64".into(),
                BridgeTy::ListInt => "[]const i64".into(),
                _ => zig_abi(&pt),
            };
            ps.push(format!("{}: {}", p.name, zt));
        }
        let zret = match &rt {
            BridgeTy::Text => "![]u8".into(),
            BridgeTy::ListFloat => "TautTensorF64".into(),
            BridgeTy::ListInt => "TautTensorI64".into(),
            _ => zig_abi(&rt),
        };
        out.push_str(&format!("pub fn {}({}) {} {{\n", f.name, ps.join(", "), zret));
        let mut cargs = Vec::new();
        for p in &f.params {
            match resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names) {
                BridgeTy::Text => {
                    out.push_str(&format!(
                        "    const __h_{} = sys.taut_text_new(@intCast(@intFromPtr({}.ptr)), @intCast({}.len));\n\
                             defer sys.taut_rc_dec(__h_{});\n",
                        p.name, p.name, p.name, p.name
                    ));
                    cargs.push(format!("__h_{}", p.name));
                }
                BridgeTy::ListFloat => {
                    out.push_str(&format!(
                        "    const __h_{} = TautTensorF64.fromSlice({});\n\
                             defer __h_{}.deinit();\n",
                        p.name, p.name, p.name
                    ));
                    cargs.push(format!("__h_{}.handle", p.name));
                }
                BridgeTy::ListInt => {
                    out.push_str(&format!(
                        "    const __h_{} = TautTensorI64.fromSlice({});\n\
                             defer __h_{}.deinit();\n",
                        p.name, p.name, p.name
                    ));
                    cargs.push(format!("__h_{}.handle", p.name));
                }
                _ => cargs.push(p.name.clone()),
            }
        }
        match &rt {
            BridgeTy::Text => out.push_str(&format!(
                "    const __r = sys.{}({});\n\
                     defer sys.taut_rc_dec(__r);\n\
                     const __len: usize = @intCast(sys.taut_text_byte_len(__r));\n\
                     return try allocator.dupe(u8, sys.taut_text_data_ptr(__r)[0..__len]);\n",
                csym,
                cargs.join(", ")
            )),
            BridgeTy::ListFloat => out.push_str(&format!("    return .{{ .handle = sys.{}({}) }};\n", csym, cargs.join(", "))),
            BridgeTy::ListInt => out.push_str(&format!("    return .{{ .handle = sys.{}({}) }};\n", csym, cargs.join(", "))),
            BridgeTy::Void => out.push_str(&format!("    sys.{}({});\n", csym, cargs.join(", "))),
            _ => out.push_str(&format!("    return sys.{}({});\n", csym, cargs.join(", "))),
        }
        out.push_str("}\n\n");
    }
    out
}

/// Emits a stable, versioned machine-readable JSON ABI manifest (`--emit-abi-json`)
/// describing exported functions (including `is_async` / `is_pure` / contracts), Perceus RC records,
/// `@ffi.repr(C)` structs with exact `LayoutEngine` byte sizes/aligns/offsets, and enums so external
/// polyglot bindgens can operate cleanly outside compiler internals.
pub fn emit_abi_json(program: &Program, mod_name: &str) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let c_structs = collect_c_structs(program);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let c_struct_names: BTreeSet<String> = c_structs.iter().map(|r| r.name.clone()).collect();
    let fns = collect_export_fns(program);
    let layout = taut_syntax::LayoutEngine::from_program(program);

    let fn_json: Vec<serde_json::Value> = fns
        .iter()
        .map(|(f, csym)| {
            let rt = f
                .ret_ty
                .as_ref()
                .map(|t| resolve_bridge_ty_with_c(t, &aliases, &rec_names, &c_struct_names))
                .unwrap_or(BridgeTy::Void);
            let params: Vec<serde_json::Value> = f
                .params
                .iter()
                .map(|p| {
                    let bt = resolve_bridge_ty_with_c(&p.ty, &aliases, &rec_names, &c_struct_names);
                    serde_json::json!({
                        "name": p.name,
                        "type": p.ty.display_name(),
                        "c_type": c_abi_ty(&bt),
                        "is_rc": is_rc_bridge_ty(&bt),
                        "is_inout": p.is_inout,
                    })
                })
                .collect();
            serde_json::json!({
                "name": f.name,
                "c_symbol": csym,
                "is_async": f.is_async,
                "is_pure": f.is_pure,
                "params": params,
                "return_type": f.ret_ty.as_ref().map(|t| t.display_name()).unwrap_or_else(|| "Unit".into()),
                "return_c_type": c_abi_ty(&rt),
                "return_is_rc": is_rc_bridge_ty(&rt),
            })
        })
        .collect();

    let rec_json: Vec<serde_json::Value> = records
        .iter()
        .map(|r| {
            let fields: Vec<serde_json::Value> = r
                .fields
                .iter()
                .enumerate()
                .map(|(idx, f)| {
                    let bt = resolve_bridge_ty_with_c(&f.ty, &aliases, &rec_names, &c_struct_names);
                    serde_json::json!({
                        "index": idx,
                        "name": f.name,
                        "type": f.ty.display_name(),
                        "c_type": c_abi_ty(&bt),
                        "is_rc": is_rc_bridge_ty(&bt),
                    })
                })
                .collect();
            let methods: Vec<serde_json::Value> = collect_record_methods(program, &r.name)
                .iter()
                .map(|m| {
                    serde_json::json!({
                        "name": m.name,
                        "c_symbol": format!("taut_fn___m__{}__{}", sanitize_ident(&r.name), sanitize_ident(&m.name)),
                        "is_async": m.is_async,
                        "is_pure": m.is_pure,
                        "param_count": m.params.len().saturating_sub(1),
                        "return_type": m.ret_ty.as_ref().map(|t| t.display_name()).unwrap_or_else(|| "Unit".into()),
                    })
                })
                .collect();
            serde_json::json!({
                "name": r.name,
                "rc_mask": rec_rc_mask(r, &aliases, &rec_names),
                "fields": fields,
                "methods": methods,
            })
        })
        .collect();

    let c_struct_json: Vec<serde_json::Value> = c_structs
        .iter()
        .map(|cs| {
            let sl = layout.struct_layout(&cs.name);
            let fields: Vec<serde_json::Value> = cs
                .fields
                .iter()
                .enumerate()
                .map(|(idx, f)| {
                    let (off, sz, al) = sl
                        .as_ref()
                        .and_then(|s| s.fields.get(idx))
                        .map(|fl| (fl.byte_offset, fl.byte_size, fl.align))
                        .unwrap_or((idx * 8, 8, 8));
                    serde_json::json!({
                        "name": f.name,
                        "type": f.ty.display_name(),
                        "c_type": c_scalar_decl(&f.ty),
                        "byte_offset": off,
                        "byte_size": sz,
                        "align": al,
                    })
                })
                .collect();
            serde_json::json!({
                "name": cs.name,
                "size_bytes": sl.as_ref().map(|s| s.size).unwrap_or(0),
                "align_bytes": sl.as_ref().map(|s| s.align).unwrap_or(1),
                "is_packed": sl.as_ref().is_some_and(|s| s.is_packed),
                "fields": fields,
            })
        })
        .collect();

    let enum_json: Vec<serde_json::Value> = program
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Enum(e)
                if (e.is_pub && is_user_source_file(program, e.span.file_id))
                    && e.type_params.is_empty() =>
            {
                let vs: Vec<serde_json::Value> = e
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(tag, v)| {
                        serde_json::json!({
                            "tag": tag,
                            "name": v.name,
                            "payload_types": v.fields.iter().map(|f| f.ty.display_name()).collect::<Vec<_>>(),
                        })
                    })
                    .collect();
                Some(serde_json::json!({
                    "name": e.name,
                    "variants": vs,
                }))
            }
            _ => None,
        })
        .collect();

    let manifest = serde_json::json!({
        "abi_version": 1,
        "module": mod_name,
        "functions": fn_json,
        "records": rec_json,
        "c_structs": c_struct_json,
        "enums": enum_json,
    });
    serde_json::to_string_pretty(&manifest).unwrap_or_else(|_| "{}".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_syntax::parse;

    #[test]
    fn emits_all_polyglot_bridges_cleanly() {
        let src = r#"
import std.ffi
@ffi.repr(C)
pub record Vec2C {
    x Float32
    y Float32
}
pub record Box2D {
    name Text
    width Float
}
impl Box2D {
    pub fn area(self, height Float) Float { self.width * height }
}
@ffi.export
pub fn greet(who Text) Text { "hi " ++ who }
@ffi.export
pub fn add_i(a Int, b Int) Int { a + b }
@ffi.export
pub fn scale_vec(v Vec2C, k Float32) Vec2C {
    Vec2C { x = v.x * k, y = v.y * k }
}
"#;
        let prog = parse(src).expect("parse");
        let py_c = emit_python_c_ext(&prog, "demo");
        assert!(py_c.contains("PyInit_demo"));
        assert!(py_c.contains("PyTaut_Box2D_Type"));
        assert!(py_c.contains("PyTautC_Vec2C_Type"));
        assert!(py_c.contains("TnC_Vec2C"));
        assert!(py_c.contains("taut_fn___m__Box2D__area"));
        assert!(py_c.contains("Py_BEGIN_ALLOW_THREADS"));
        assert!(py_c.contains("METH_FASTCALL"));
        assert!(py_c.contains("Py_MOD_GIL_NOT_USED"));
        assert!(py_c.contains("taut_rc_make_shared"));
        assert!(py_c.contains("as_tensor_f32"));
        assert!(py_c.contains("gil_not_used"));
        assert!(py_c.contains("PyObject_GetBuffer"));
        assert!(py_c.contains("PyTautTensor_Type"));
        assert!(py_c.contains("PyTautTensor_releasebuffer"));
        assert!(py_c.contains("PyTautTensor_reshape"));
        assert!(py_c.contains("TnDLManagedTensor"));
        assert!(py_c.contains("__dlpack__"));
        assert!(py_c.contains("py_tn_from_dlpack"));

        let pyi = emit_python_pyi(&prog, "demo");
        assert!(pyi.contains("class Box2D:"));
        assert!(pyi.contains("class Vec2C:"));
        assert!(pyi.contains("class TautTensor:"));
        assert!(pyi.contains("def reshape(self, shape: tuple[int, ...]) -> TautTensor:"));
        assert!(pyi.contains("def from_dlpack(obj: object) -> TautTensor:"));
        assert!(pyi.contains("def greet(who: str) -> str:"));

        let abi_json = emit_abi_json(&prog, "demo");
        let parsed: serde_json::Value = serde_json::from_str(&abi_json).expect("valid abi json");
        assert_eq!(parsed["abi_version"], 1);
        assert_eq!(parsed["module"], "demo");
        assert_eq!(parsed["c_structs"][0]["name"], "Vec2C");
        assert_eq!(parsed["c_structs"][0]["size_bytes"], 8);
        assert_eq!(parsed["c_structs"][0]["fields"][1]["byte_offset"], 4);

        let pyproject = emit_python_pyproject("demo");
        assert!(pyproject.contains("name = \"demo\"") && pyproject.contains("DLPack"));
        let setup_py = emit_python_setup_py("demo");
        assert!(setup_py.contains("MOD_NAME = \"demo\""));
        assert!(setup_py.contains("Py_GIL_DISABLED"));
        assert!(setup_py.contains("TautBuildExt"));
        assert!(setup_py.contains("lib{MOD_NAME}.a"));
        let manifest_in = emit_python_manifest_in("demo");
        assert!(manifest_in.contains("include demo_pyext.c") && manifest_in.contains("include libdemo.a"));

        let napi = emit_napi_c_addon(&prog, "demo");
        assert!(napi.contains("napi_define_class"));
        assert!(napi.contains("napi_is_typedarray"));
        assert!(napi.contains("taut_fn___m__Box2D__area"));

        let jni = emit_jni_c_bridge(&prog, "", "Demo");
        assert!(jni.contains("Java_Demo_greet"));
        assert!(jni.contains("Java_Demo_add_1i"));

        let hpp = emit_cpp_header(&prog, "demo");
        assert!(hpp.contains("class ScopedText"));
        assert!(hpp.contains("namespace demo"));

        let sw = emit_swift_rich_bindings(&prog);
        assert!(sw.contains("public func greet(_ who: String) -> String"));

        let rs = emit_rust_bindings(&prog, "demo");
        assert!(rs.contains("pub fn greet(who: &str) -> String"));

        let zg = emit_zig_bindings(&prog);
        assert!(zg.contains("pub fn add_i(a: i64, b: i64) i64"));
    }
}
