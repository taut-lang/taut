//! Cross-Platform Multi-Target Binding Generators (ADR-0001 D08: Single-Source -> Multi-End).
//! Emits rich, idiomatic bindings directly from verified Taut AST signatures:
//! - TypeScript (`.d.ts` + runtime Wasm linear-memory UTF-8/Record/Enum/Result loader)
//! - Swift (`.swift` structs, `TautError`, `@_silgen_name` C-ABI wrappers)
//! - Kotlin (`.kt` `data class`es + JNI/FFI `TautNative`)
//! - Go (`cgo` `.go` wrapper calling static/shared C-ABI Taut libraries!)

use std::collections::BTreeMap;
use taut_syntax::*;

fn resolve_base<'a>(ty: &'a TypeExpr, aliases: &'a BTreeMap<String, TypeExpr>) -> &'a TypeExpr {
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
    cur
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

fn export_symbol_name(f: &FnDecl) -> String {
    for a in &f.attrs {
        if a.name == "ffi.export" {
            if let Some(arg) = a.args.first() {
                if let ExprKind::Str(s) = &arg.value.kind {
                    return s.clone();
                }
            }
        }
    }
    f.name.clone()
}

fn ts_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> String {
    match resolve_base(ty, aliases) {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Float" | "Float64" | "Float32" => "number".into(),
            "Bool" => "boolean".into(),
            "Text" => "string".into(),
            "Option" if args.len() == 1 => format!("{} | null", ts_type(&args[0], aliases)),
            "Result" if args.len() == 2 => {
                format!("TautResult<{}, {}>", ts_type(&args[0], aliases), ts_type(&args[1], aliases))
            }
            "List" if args.len() == 1 => format!("Array<{}>", ts_type(&args[0], aliases)),
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32"
            | "UInt64" | "Byte" | "CInt" | "CUInt" | "CSize" => "bigint".into(),
            other => other.to_string(),
        },
        _ => "bigint".into(),
    }
}

fn ts_wasm_abi_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> &'static str {
    match resolve_base(ty, aliases) {
        TypeExpr::Named { name, .. } => match name.as_str() {
            "Float" | "Float64" | "Float32" => "number",
            "Bool" => "boolean",
            _ => "bigint",
        },
        _ => "bigint",
    }
}

fn swift_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> String {
    match resolve_base(ty, aliases) {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Int8" => "Int8".into(),
            "Int16" => "Int16".into(),
            "Int32" | "CInt" => "Int32".into(),
            "UInt8" | "Byte" => "UInt8".into(),
            "UInt16" => "UInt16".into(),
            "UInt32" | "CUInt" => "UInt32".into(),
            "UInt64" | "USize" | "CSize" => "UInt64".into(),
            "Float32" => "Float".into(),
            "Float" | "Float64" => "Double".into(),
            "Bool" => "Bool".into(),
            "Text" => "String".into(),
            "Option" if args.len() == 1 => format!("{}?", swift_type(&args[0], aliases)),
            "List" if args.len() == 1 => format!("[{}]", swift_type(&args[0], aliases)),
            "Int" | "Int64" => "Int64".into(),
            other => other.to_string(),
        },
        _ => "Int64".into(),
    }
}

fn kotlin_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> String {
    match resolve_base(ty, aliases) {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Int8" | "UInt8" | "Byte" => "Byte".into(),
            "Int16" | "UInt16" => "Short".into(),
            "Int32" | "UInt32" | "CInt" | "CUInt" => "Int".into(),
            "Float32" => "Float".into(),
            "Float" | "Float64" => "Double".into(),
            "Bool" => "Boolean".into(),
            "Text" => "String".into(),
            "Option" if args.len() == 1 => format!("{}?", kotlin_type(&args[0], aliases)),
            "List" if args.len() == 1 => format!("List<{}>", kotlin_type(&args[0], aliases)),
            "Int" | "Int64" | "UInt64" | "USize" | "CSize" => "Long".into(),
            other => other.to_string(),
        },
        _ => "Long".into(),
    }
}

fn go_cgo_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> (&'static str, &'static str) {
    match resolve_base(ty, aliases) {
        TypeExpr::Named { name, .. } => match name.as_str() {
            "Int32" | "CInt" => ("int32", "C.int32_t"),
            "UInt32" | "CUInt" => ("uint32", "C.uint32_t"),
            "UInt64" | "USize" | "CSize" => ("uint64", "C.uint64_t"),
            "Float32" => ("float32", "C.float"),
            "Float" | "Float64" => ("float64", "C.double"),
            "Bool" => ("bool", "C.bool"),
            _ => ("int64", "C.int64_t"),
        },
        _ => ("int64", "C.int64_t"),
    }
}

/// Emits rich TypeScript declarations (Record interfaces, Enum tagged unions, `TautResult`,
/// and Wasm32 linear-memory UTF-8 runtime bridge) for all exported `pub fn`s.
pub fn emit_typescript_bindings(program: &Program) -> String {
    let aliases = collect_aliases(program);
    let mut out = String::from("// Auto-generated by Taut (`--emit-ts`). Do not edit manually.\n\n");
    out.push_str("export type TautResult<T, E> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly error: E };\n\n");

    for item in &program.items {
        match item {
            Item::Record(r) if r.is_pub && r.type_params.is_empty() => {
                out.push_str(&format!("export interface {} {{\n", r.name));
                for f in r.fields.iter().filter(|f| !f.is_ghost) {
                    out.push_str(&format!("  readonly {}: {};\n", f.name, ts_type(&f.ty, &aliases)));
                }
                out.push_str("}\n\n");
            }
            Item::Enum(e) if e.is_pub && e.type_params.is_empty() => {
                let mut vars = Vec::new();
                for v in &e.variants {
                    if v.fields.is_empty() {
                        vars.push(format!("{{ readonly tag: '{}' }}", v.name));
                    } else {
                        let fs: Vec<String> = v
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(i, fl)| format!("readonly f{}: {}", i, ts_type(&fl.ty, &aliases)))
                            .collect();
                        vars.push(format!("{{ readonly tag: '{}'; {} }}", v.name, fs.join("; ")));
                    }
                }
                if !vars.is_empty() {
                    out.push_str(&format!("export type {} = {};\n\n", e.name, vars.join(" | ")));
                }
            }
            _ => {}
        }
    }

    out.push_str("export interface TautWasmExports extends WebAssembly.Exports {\n");
    out.push_str("  readonly memory: WebAssembly.Memory;\n");
    out.push_str("  taut_wasm_live_objects?(): bigint;\n");
    out.push_str("  taut_wasm_alloc_bytes?(n: number): number;\n");
    out.push_str("  taut_wasm_text_from_mem?(ptr: number, len: number): bigint;\n");
    out.push_str("  taut_wasm_text_ptr?(handle: bigint): number;\n");
    out.push_str("  taut_wasm_text_len?(handle: bigint): number;\n");
    out.push_str("  taut_wasm_rc_dec?(handle: bigint): void;\n");
    for item in &program.items {
        if let Item::Fn(f) = item {
            if (f.is_pub || f.name == "main") && !f.is_ghost && !f.is_test && f.type_params.is_empty() {
                let ps: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, ts_wasm_abi_type(&p.ty, &aliases)))
                    .collect();
                let rt = f
                    .ret_ty
                    .as_ref()
                    .map(|t| ts_wasm_abi_type(t, &aliases))
                    .unwrap_or("void");
                out.push_str(&format!("  {}({}): {};\n", export_symbol_name(f), ps.join(", "), rt));
            }
        }
    }
    out.push_str("}\n\n");
    out.push_str("export interface TautWasmModule {\n");
    out.push_str("  readonly exports: TautWasmExports;\n");
    out.push_str("  writeText(s: string): bigint;\n");
    out.push_str("  readText(handle: bigint): string;\n");
    out.push_str("  writeBytes(u8: Uint8Array): bigint;\n");
    out.push_str("  readBytes(handle: bigint): Uint8Array;\n");
    out.push_str("  writeF32List(arr: Float32Array | number[]): bigint;\n");
    out.push_str("  readF32List(handle: bigint): Float32Array;\n");
    out.push_str("  writeI32List(arr: Int32Array | number[]): bigint;\n");
    out.push_str("  readI32List(handle: bigint): Int32Array;\n");
    out.push_str("  writeU32List(arr: Uint32Array | number[]): bigint;\n");
    out.push_str("  readU32List(handle: bigint): Uint32Array;\n");
    out.push_str("  freeHandle(handle: bigint): void;\n");
    out.push_str("  liveObjects(): number;\n");
    for item in &program.items {
        if let Item::Fn(f) = item {
            if (f.is_pub || f.name == "main") && !f.is_ghost && !f.is_test && f.type_params.is_empty() {
                let ps: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, ts_high_level_type(&p.ty, &aliases)))
                    .collect();
                let rt = f
                    .ret_ty
                    .as_ref()
                    .map(|t| ts_high_level_type(t, &aliases))
                    .unwrap_or_else(|| "void".into());
                out.push_str(&format!("  {}({}): {};\n", export_symbol_name(f), ps.join(", "), rt));
            }
        }
    }
    out.push_str("}\n\n");
    out.push_str("export declare function loadTautWasm(bytes: BufferSource): Promise<TautWasmModule>;\n");
    out
}

fn ts_high_level_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> String {
    if is_f32_list_ty(ty, aliases) {
        return "Float32Array".into();
    }
    if is_i32_list_ty(ty, aliases) {
        return "Int32Array".into();
    }
    if is_u32_list_ty(ty, aliases) {
        return "Uint32Array".into();
    }
    match resolve_base(ty, aliases) {
        TypeExpr::Named { name, .. } => match name.as_str() {
            "Text" => "string".into(),
            "Bytes" => "Uint8Array".into(),
            "Bool" => "boolean".into(),
            "Float" | "Float64" | "Float32" => "number".into(),
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32"
            | "UInt64" | "Byte" | "CInt" | "CUInt" | "CSize" => "number | bigint".into(),
            _ => "bigint".into(),
        },
        _ => "bigint".into(),
    }
}

fn is_text_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(resolve_base(ty, aliases), TypeExpr::Named { name, .. } if name == "Text")
}

fn is_bytes_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(resolve_base(ty, aliases), TypeExpr::Named { name, .. } if name == "Bytes")
}

fn is_float64_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(resolve_base(ty, aliases), TypeExpr::Named { name, .. } if name == "Float" || name == "Float64")
}

fn is_float32_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(resolve_base(ty, aliases), TypeExpr::Named { name, .. } if name == "Float32")
}

fn is_f32_list_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_base(ty, aliases),
        TypeExpr::Named { name, args, .. }
            if name == "List" && args.len() == 1 && matches!(resolve_base(&args[0], aliases), TypeExpr::Named { name: en, .. } if en == "Float32")
    )
}

fn is_i32_list_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_base(ty, aliases),
        TypeExpr::Named { name, args, .. }
            if name == "List" && args.len() == 1 && matches!(resolve_base(&args[0], aliases), TypeExpr::Named { name: en, .. } if en == "Int32")
    )
}

fn is_u32_list_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_base(ty, aliases),
        TypeExpr::Named { name, args, .. }
            if name == "List" && args.len() == 1 && matches!(resolve_base(&args[0], aliases), TypeExpr::Named { name: en, .. } if en == "UInt32")
    )
}

fn is_bool_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(resolve_base(ty, aliases), TypeExpr::Named { name, .. } if name == "Bool")
}

fn is_int_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_base(ty, aliases),
        TypeExpr::Named { name, .. }
            if matches!(
                name.as_str(),
                "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                | "CInt" | "CUInt" | "CSize"
            )
    )
}

/// Emits a zero-dependency ES Module (`.mjs`) Wasm32 Auto-Object Bridge (`--emit-mjs`):
/// automatically marshals JS `string`, `Uint8Array`, `Float32Array`, `boolean`, and `number | bigint`
/// across Wasm linear memory and deterministically releases all temporary Perceus RC handles in
/// `finally` blocks (`liveObjects() === 0`).
pub fn emit_wasm_mjs_loader(program: &Program) -> String {
    let aliases = collect_aliases(program);
    let mut out = String::from(
        "// Auto-generated by Taut Wasm32 Auto-Object Bridge (`--emit-mjs`). Do not edit manually.\n\n\
const _enc = new TextEncoder();\n\
const _dec = new TextDecoder('utf-8');\n\
const _f64Buf = new ArrayBuffer(8);\n\
const _f64View = new Float64Array(_f64Buf);\n\
const _i64View = new BigInt64Array(_f64Buf);\n\
const _f32View = new Float32Array(_f64Buf);\n\
const _u32View = new Uint32Array(_f64Buf);\n\
function _f64ToBits(v) { _f64View[0] = Number(v); return _i64View[0]; }\n\
function _bitsToF64(b) { _i64View[0] = BigInt(b); return _f64View[0]; }\n\
function _f32ToBits(v) { _f32View[0] = Number(v); return BigInt(_u32View[0]); }\n\
function _bitsToF32(b) { _u32View[0] = Number(BigInt(b) & 0xFFFFFFFFn); return _f32View[0]; }\n\n\
export async function loadTautWasm(bytes, imports = {}) {\n\
  const { instance } = await WebAssembly.instantiate(bytes, imports);\n\
  const ex = instance.exports;\n\
  function writeText(s) {\n\
    const raw = _enc.encode(String(s));\n\
    if (ex.taut_wasm_alloc_text_obj) {\n\
      const h = ex.taut_wasm_alloc_text_obj(raw.length);\n\
      const ptr = ex.taut_wasm_text_ptr(h);\n\
      new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);\n\
      return h;\n\
    }\n\
    const ptr = ex.taut_wasm_alloc_bytes(raw.length);\n\
    new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);\n\
    return ex.taut_wasm_text_from_mem(ptr, raw.length);\n\
  }\n\
  function readText(handle) {\n\
    const ptr = ex.taut_wasm_text_ptr(handle);\n\
    const len = ex.taut_wasm_text_len(handle);\n\
    return _dec.decode(new Uint8Array(ex.memory.buffer, ptr, len));\n\
  }\n\
  function writeBytes(u8) {\n\
    const src = u8 instanceof Uint8Array ? u8 : new Uint8Array(u8);\n\
    const h = ex.taut_wasm_alloc_bytes_obj(src.length);\n\
    const ptr = ex.taut_wasm_text_ptr(h);\n\
    new Uint8Array(ex.memory.buffer, ptr, src.length).set(src);\n\
    return h;\n\
  }\n\
  function readBytes(handle) {\n\
    const ptr = ex.taut_wasm_text_ptr(handle);\n\
    const len = ex.taut_wasm_text_len(handle);\n\
    return new Uint8Array(ex.memory.buffer, ptr, len).slice();\n\
  }\n\
  function writeF32List(arr) {\n\
    const src = arr instanceof Float32Array ? arr : new Float32Array(arr);\n\
    const h = ex.taut_wasm_alloc_f32_list(src.length);\n\
    const ptr = ex.taut_wasm_text_ptr(h);\n\
    new Float32Array(ex.memory.buffer, ptr, src.length).set(src);\n\
    return h;\n\
  }\n\
  function readF32List(handle) {\n\
    const ptr = ex.taut_wasm_text_ptr(handle);\n\
    const len = ex.taut_wasm_text_len(handle);\n\
    return new Float32Array(ex.memory.buffer, ptr, len).slice();\n\
  }\n\
  function writeI32List(arr) {\n\
    const src = arr instanceof Int32Array ? arr : new Int32Array(arr);\n\
    const alloc = ex.taut_wasm_alloc_i32_list || ex.taut_wasm_alloc_f32_list;\n\
    const h = alloc(src.length);\n\
    const ptr = ex.taut_wasm_text_ptr(h);\n\
    new Int32Array(ex.memory.buffer, ptr, src.length).set(src);\n\
    return h;\n\
  }\n\
  function readI32List(handle) {\n\
    const ptr = ex.taut_wasm_text_ptr(handle);\n\
    const len = ex.taut_wasm_text_len(handle);\n\
    return new Int32Array(ex.memory.buffer, ptr, len).slice();\n\
  }\n\
  function writeU32List(arr) {\n\
    const src = arr instanceof Uint32Array ? arr : new Uint32Array(arr);\n\
    const alloc = ex.taut_wasm_alloc_i32_list || ex.taut_wasm_alloc_f32_list;\n\
    const h = alloc(src.length);\n\
    const ptr = ex.taut_wasm_text_ptr(h);\n\
    new Uint32Array(ex.memory.buffer, ptr, src.length).set(src);\n\
    return h;\n\
  }\n\
  function readU32List(handle) {\n\
    const ptr = ex.taut_wasm_text_ptr(handle);\n\
    const len = ex.taut_wasm_text_len(handle);\n\
    return new Uint32Array(ex.memory.buffer, ptr, len).slice();\n\
  }\n\
  function freeHandle(handle) {\n\
    if (handle && ex.taut_wasm_rc_dec) ex.taut_wasm_rc_dec(handle);\n\
  }\n\
  function boxHandle(handle) {\n\
    return ex.taut_wasm_box_handle ? ex.taut_wasm_box_handle(handle) : handle;\n\
  }\n\
  function liveObjects() {\n\
    return ex.taut_wasm_live_objects ? Number(ex.taut_wasm_live_objects()) : 0;\n\
  }\n\
  function heapBytes() {\n\
    return ex.taut_wasm_heap_bytes ? Number(ex.taut_wasm_heap_bytes()) : ex.memory.buffer.byteLength;\n\
  }\n\
  function readStdout() {\n\
    if (!ex.taut_wasm_stdout_ptr || !ex.taut_wasm_stdout_len) return '';\n\
    const len = ex.taut_wasm_stdout_len();\n\
    if (len <= 0) return '';\n\
    const ptr = ex.taut_wasm_stdout_ptr();\n\
    return _dec.decode(new Uint8Array(ex.memory.buffer, ptr, len));\n\
  }\n\
  function clearStdout() {\n\
    if (ex.taut_wasm_stdout_clear) ex.taut_wasm_stdout_clear();\n\
  }\n\
  return {\n\
    exports: ex,\n\
    writeText,\n\
    readText,\n\
    writeBytes,\n\
    readBytes,\n\
    writeF32List,\n\
    readF32List,\n\
    writeI32List,\n\
    readI32List,\n\
    writeU32List,\n\
    readU32List,\n\
    freeHandle,\n\
    boxHandle,\n\
    liveObjects,\n\
    heapBytes,\n\
    readStdout,\n\
    clearStdout,\n",
    );

    let root_pkg = program.file_packages.get(1).copied();
    let mut seen_mjs_exports = std::collections::HashSet::<String>::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            let has_ffi_export = f.attrs.iter().any(|a| a.name == "ffi.export");
            let in_root_pkg = match root_pkg {
                Some(rp) => program.file_packages.get(f.span.file_id as usize).copied().unwrap_or(rp) == rp,
                None => true,
            };
            if ((f.is_pub && in_root_pkg) || has_ffi_export || f.name == "main")
                && !f.is_ghost
                && !f.is_test
                && f.type_params.is_empty()
            {
                let sym = export_symbol_name(f);
                if !seen_mjs_exports.insert(sym.clone()) {
                    continue;
                }
                let pnames: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
                out.push_str(&format!("    {}({}) {{\n", sym, pnames.join(", ")));
                let mut cleanup_vars = Vec::new();
                let mut call_args = Vec::new();
                for p in &f.params {
                    if p.is_inout {
                        call_args.push(format!("ex.taut_wasm_box_slot({})", p.name));
                    } else if is_text_ty(&p.ty, &aliases) {
                        let hv = format!("__h_{}", p.name);
                        out.push_str(&format!("      const {} = writeText({});\n", hv, p.name));
                        cleanup_vars.push(hv.clone());
                        call_args.push(hv);
                    } else if is_bytes_ty(&p.ty, &aliases) {
                        let hv = format!("__h_{}", p.name);
                        out.push_str(&format!(
                            "      const {} = (typeof {} === 'bigint') ? {} : writeBytes({});\n",
                            hv, p.name, p.name, p.name
                        ));
                        out.push_str(&format!("      const __own_{} = (typeof {} !== 'bigint');\n", p.name, p.name));
                        cleanup_vars.push(format!("__own_{} ? {} : 0n", p.name, hv));
                        call_args.push(hv);
                    } else if is_f32_list_ty(&p.ty, &aliases) {
                        let hv = format!("__h_{}", p.name);
                        out.push_str(&format!(
                            "      const {} = (typeof {} === 'bigint') ? {} : writeF32List({});\n",
                            hv, p.name, p.name, p.name
                        ));
                        out.push_str(&format!("      const __own_{} = (typeof {} !== 'bigint');\n", p.name, p.name));
                        cleanup_vars.push(format!("__own_{} ? {} : 0n", p.name, hv));
                        call_args.push(hv);
                    } else if is_i32_list_ty(&p.ty, &aliases) {
                        let hv = format!("__h_{}", p.name);
                        out.push_str(&format!(
                            "      const {} = (typeof {} === 'bigint') ? {} : writeI32List({});\n",
                            hv, p.name, p.name, p.name
                        ));
                        out.push_str(&format!("      const __own_{} = (typeof {} !== 'bigint');\n", p.name, p.name));
                        cleanup_vars.push(format!("__own_{} ? {} : 0n", p.name, hv));
                        call_args.push(hv);
                    } else if is_u32_list_ty(&p.ty, &aliases) {
                        let hv = format!("__h_{}", p.name);
                        out.push_str(&format!(
                            "      const {} = (typeof {} === 'bigint') ? {} : writeU32List({});\n",
                            hv, p.name, p.name, p.name
                        ));
                        out.push_str(&format!("      const __own_{} = (typeof {} !== 'bigint');\n", p.name, p.name));
                        cleanup_vars.push(format!("__own_{} ? {} : 0n", p.name, hv));
                        call_args.push(hv);
                    } else if is_float64_ty(&p.ty, &aliases) {
                        call_args.push(format!("_f64ToBits({})", p.name));
                    } else if is_float32_ty(&p.ty, &aliases) {
                        call_args.push(format!("_f32ToBits({})", p.name));
                    } else if is_bool_ty(&p.ty, &aliases) {
                        call_args.push(format!("({} ? 1n : 0n)", p.name));
                    } else if is_int_ty(&p.ty, &aliases) {
                        call_args.push(format!("BigInt({})", p.name));
                    } else {
                        call_args.push(p.name.clone());
                    }
                }
                out.push_str("      try {\n");
                let call_expr = format!("ex.{}({})", sym, call_args.join(", "));
                match &f.ret_ty {
                    Some(rt) if is_text_ty(rt, &aliases) => {
                        out.push_str(&format!("        const __ret = {};\n", call_expr));
                        out.push_str("        try { return readText(__ret); } finally { freeHandle(__ret); }\n");
                    }
                    Some(rt) if is_bytes_ty(rt, &aliases) => {
                        out.push_str(&format!("        const __ret = {};\n", call_expr));
                        out.push_str("        try { return readBytes(__ret); } finally { freeHandle(__ret); }\n");
                    }
                    Some(rt) if is_f32_list_ty(rt, &aliases) => {
                        out.push_str(&format!("        const __ret = {};\n", call_expr));
                        out.push_str("        try { return readF32List(__ret); } finally { freeHandle(__ret); }\n");
                    }
                    Some(rt) if is_i32_list_ty(rt, &aliases) => {
                        out.push_str(&format!("        const __ret = {};\n", call_expr));
                        out.push_str("        try { return readI32List(__ret); } finally { freeHandle(__ret); }\n");
                    }
                    Some(rt) if is_u32_list_ty(rt, &aliases) => {
                        out.push_str(&format!("        const __ret = {};\n", call_expr));
                        out.push_str("        try { return readU32List(__ret); } finally { freeHandle(__ret); }\n");
                    }
                    Some(rt) if is_float64_ty(rt, &aliases) => {
                        out.push_str(&format!("        return _bitsToF64({});\n", call_expr));
                    }
                    Some(rt) if is_float32_ty(rt, &aliases) => {
                        out.push_str(&format!("        return _bitsToF32({});\n", call_expr));
                    }
                    Some(rt) if is_bool_ty(rt, &aliases) => {
                        out.push_str(&format!("        return ({}) !== 0n;\n", call_expr));
                    }
                    Some(rt) if is_int_ty(rt, &aliases) => {
                        out.push_str(&format!("        const __r = {};\n", call_expr));
                        out.push_str("        return (__r >= -9007199254740991n && __r <= 9007199254740991n) ? Number(__r) : __r;\n");
                    }
                    Some(_) => {
                        out.push_str(&format!("        return {};\n", call_expr));
                    }
                    None => {
                        out.push_str(&format!("        {};\n", call_expr));
                    }
                }
                if !cleanup_vars.is_empty() {
                    out.push_str("      } finally {\n");
                    for cv in cleanup_vars {
                        out.push_str(&format!("        freeHandle({});\n", cv));
                    }
                    out.push_str("      }\n");
                } else {
                    out.push_str("      } finally {}\n");
                }
                out.push_str("    },\n");
            }
        }
    }
    out.push_str("  };\n}\n");
    out
}

/// Emits idiomatic Swift C-ABI bindings (`.swift`) including `struct`s, `TautError`, and `@_silgen_name`.
pub fn emit_swift_bindings(program: &Program) -> String {
    let aliases = collect_aliases(program);
    let mut out = String::from("// Auto-generated by Taut (`--emit-swift`). Do not edit manually.\nimport Foundation\n\n");
    out.push_str("public enum TautError: Error {\n    case contractViolation(String)\n}\n\n");
    for item in &program.items {
        if let Item::Record(r) = item {
            if r.is_pub && r.type_params.is_empty() {
                out.push_str(&format!("public struct {}: Codable, Equatable {{\n", r.name));
                for f in r.fields.iter().filter(|f| !f.is_ghost) {
                    out.push_str(&format!("    public let {}: {}\n", f.name, swift_type(&f.ty, &aliases)));
                }
                out.push_str("}\n\n");
            }
        }
    }
    for item in &program.items {
        if let Item::Fn(f) = item {
            if (f.is_pub || f.attrs.iter().any(|a| a.name == "ffi.export"))
                && !f.is_ghost
                && !f.is_test
                && f.type_params.is_empty()
            {
                let csym = export_symbol_name(f);
                let ps: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("_ {}: {}", p.name, swift_type(&p.ty, &aliases)))
                    .collect();
                let rt = f
                    .ret_ty
                    .as_ref()
                    .map(|t| format!(" -> {}", swift_type(t, &aliases)))
                    .unwrap_or_default();
                out.push_str(&format!("@_silgen_name(\"{}\")\n", csym));
                out.push_str(&format!("public func {}({}){}\n\n", f.name, ps.join(", "), rt));
            }
        }
    }
    out
}

/// Emits Kotlin native/JNI wrapper bindings (`.kt`) including `data class`es & `TautNative`.
pub fn emit_kotlin_bindings(program: &Program, package_name: &str) -> String {
    let aliases = collect_aliases(program);
    let mut out = format!(
        "// Auto-generated by Taut (`--emit-kotlin`). Do not edit manually.\npackage {}\n\n",
        package_name
    );
    for item in &program.items {
        if let Item::Record(r) = item {
            if r.is_pub && r.type_params.is_empty() && r.fields.iter().any(|f| !f.is_ghost) {
                let fs: Vec<String> = r
                    .fields
                    .iter()
                    .filter(|f| !f.is_ghost)
                    .map(|f| format!("val {}: {}", f.name, kotlin_type(&f.ty, &aliases)))
                    .collect();
                out.push_str(&format!("data class {}({})\n\n", r.name, fs.join(", ")));
            }
        }
    }
    out.push_str("object TautNative {\n    init { System.loadLibrary(\"taut_native\") }\n\n");
    for item in &program.items {
        if let Item::Fn(f) = item {
            if (f.is_pub || f.attrs.iter().any(|a| a.name == "ffi.export"))
                && !f.is_ghost
                && !f.is_test
                && f.type_params.is_empty()
            {
                let ps: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, kotlin_type(&p.ty, &aliases)))
                    .collect();
                let rt = f
                    .ret_ty
                    .as_ref()
                    .map(|t| format!(": {}", kotlin_type(t, &aliases)))
                    .unwrap_or_else(|| ": Unit".into());
                out.push_str(&format!(
                    "    @JvmStatic external fun {}({}){}\n",
                    export_symbol_name(f),
                    ps.join(", "),
                    rt
                ));
            }
        }
    }
    out.push_str("}\n");
    out
}

/// Emits a ready-to-compile Go `cgo` wrapper (`.go`) linking against a Taut C-ABI static library & header.
pub fn emit_go_cgo_bindings(program: &Program, package_name: &str, header_name: &str, lib_name: &str) -> String {
    let aliases = collect_aliases(program);
    let mut out = format!(
        "// Auto-generated by Taut (`--emit-go`). Do not edit manually.\npackage {}\n\n/*\n#cgo LDFLAGS: -L. -l{} -lm\n#include \"{}\"\n*/\nimport \"C\"\n\n",
        package_name, lib_name, header_name
    );
    for item in &program.items {
        if let Item::Fn(f) = item {
            if f.attrs.iter().any(|a| a.name == "ffi.export")
                && !f.is_ghost
                && !f.is_test
                && f.type_params.is_empty()
            {
                let csym = export_symbol_name(f);
                let go_name: String = {
                    let mut chars = f.name.chars();
                    match chars.next() {
                        Some(first) => first.to_ascii_uppercase().to_string() + chars.as_str(),
                        None => "Fn".into(),
                    }
                };
                let mut go_params = Vec::new();
                let mut c_args = Vec::new();
                for p in &f.params {
                    let (gt, ct) = go_cgo_type(&p.ty, &aliases);
                    go_params.push(format!("{} {}", p.name, gt));
                    c_args.push(format!("{}({})", ct, p.name));
                }
                if let Some(rt) = &f.ret_ty {
                    let (grt, _) = go_cgo_type(rt, &aliases);
                    out.push_str(&format!(
                        "func {}({}) {} {{\n\treturn {}(C.{}({}))\n}}\n\n",
                        go_name,
                        go_params.join(", "),
                        grt,
                        grt,
                        csym,
                        c_args.join(", ")
                    ));
                } else {
                    out.push_str(&format!(
                        "func {}({}) {{\n\tC.{}({})\n}}\n\n",
                        go_name,
                        go_params.join(", "),
                        csym,
                        c_args.join(", ")
                    ));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_valid_typescript_swift_and_kotlin_bindings() {
        let prog = taut_syntax::parse(r#"
import std.ffi
pub type Price = Int where self > 0

pub record Tick {
    price Price
    qty   Int
}

@ffi.export("taut_calc_fee")
pub pure fn calc_fee(px Price, bps Int) Int {
    (px * bps) / 10000
}
"#)
        .unwrap();
        let ts = emit_typescript_bindings(&prog);
        let sw = emit_swift_bindings(&prog);
        let kt = emit_kotlin_bindings(&prog, "com.taut.generated");
        let go = emit_go_cgo_bindings(&prog, "tautbind", "quant.h", "quant");
        assert!(ts.contains("export interface Tick"));
        assert!(ts.contains("taut_calc_fee(px: bigint, bps: bigint): bigint;"));
        assert!(sw.contains("public struct Tick: Codable, Equatable"));
        assert!(sw.contains("@_silgen_name(\"taut_calc_fee\")"));
        assert!(sw.contains("public func calc_fee(_ px: Int64, _ bps: Int64) -> Int64"));
        assert!(kt.contains("data class Tick(val price: Long, val qty: Long)"));
        assert!(kt.contains("external fun taut_calc_fee(px: Long, bps: Long): Long"));
        assert!(go.contains("func Calc_fee(px int64, bps int64) int64"));
        assert!(go.contains("C.taut_calc_fee(C.int64_t(px), C.int64_t(bps))"));
        let mjs = emit_wasm_mjs_loader(&prog);
        assert!(mjs.contains("export async function loadTautWasm("));
        assert!(mjs.contains("taut_calc_fee(px, bps)"));
        assert!(mjs.contains("freeHandle"));
    }
}
