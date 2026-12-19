//! Full-Featured Taut -> Standalone Binary WebAssembly (`wasm32-unknown-unknown`) Compiler
//! backed by LLVM 22 + `wasm-ld` + Freestanding Zero-Libc Perceus Linear-Memory C Runtime.
//!
//! Compiles 100% of Taut (`Record`, `Enum`, `List`, `Map`, `Text`, `Bytes`, `Json`, `Date`,
//! closures, `dyn` interfaces, `while`, `match`, refinements) directly into a self-contained
//! `.wasm` binary with Perceus `live_objects == 0` tracking and JS/TS linear-memory string bridge.

use crate::llvm_aot::{BuildArtifact, BuildOptions, emit_llvm_ir_and_prepared};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use taut_syntax::*;

static WASM_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

const TAUT_WASM32_RUNTIME_EXT_C: &str = include_str!("../runtime/c/taut_wasm32_rt.c");

/// Composes the standalone Wasm32 zero-libc runtime from the single canonical Perceus core
/// (`taut_rt_src::PERCEUS_CORE_C_SRC`) + unified portable core (`taut_rt_src::PORTABLE_CORE_C_SRC`)
/// + the thin Wasm32 platform shell (`taut_wasm32_rt.c`).
fn taut_wasm32_runtime_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let rt_core_h = taut_rt_src::RT_CORE_GEN_H_SRC;
        let core = taut_rt_src::PERCEUS_CORE_C_SRC;
        let portable = taut_rt_src::PORTABLE_CORE_C_SRC;
        let mut s = String::with_capacity(
            rt_core_h.len() + core.len() + portable.len() + TAUT_WASM32_RUNTIME_EXT_C.len() + 176,
        );
        s.push_str("#define TAUT_TARGET_WASM32 1\n#define TAUT_PERCEUS_CORE_INCLUDED 1\n#define TAUT_PORTABLE_CORE_INCLUDED 1\n");
        s.push_str(rt_core_h);
        s.push('\n');
        s.push_str(core);
        s.push('\n');
        s.push_str(portable);
        s.push('\n');
        s.push_str(TAUT_WASM32_RUNTIME_EXT_C);
        s
    })
}

fn sanitize_wasm_sym(name: &str) -> String {
    name.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

/// Scans emitted LLVM IR reachable from `exported_roots` for object tags actually
/// allocated outside `@__taut_init_drops` and strips `taut_rc_register_drop` entries
/// whose tags are never constructed in reachable IR. Combined with `-Wl,--gc-sections`
/// (without `-Wl,--export-dynamic`), this lets `wasm-ld` dead-strip unreachable
/// `Drop` glue (e.g. `std.os.fs.File::drop` / `DirRoot::drop` pulled in transitively
/// by an imported package's unexported CLI `main()`) along with all unused host `env` imports.
fn prune_dead_wasm_drop_registrations(ir: &str, exported_roots: &[String]) -> String {
    let Some(def_start) = [
        "define internal void @__taut_init_drops()",
        "define hidden void @__taut_init_drops()",
        "define void @__taut_init_drops()",
    ]
    .iter()
    .filter_map(|needle| ir.find(needle))
    .min() else {
        return ir.to_string();
    };
    let Some(body_rel_end) = ir[def_start..].find("\n}\n") else {
        return ir.to_string();
    };
    let fn_end = def_start + body_rel_end + 3;
    let init_fn = &ir[def_start..fn_end];

    let collect_tags_in = |slice: &str, out: &mut std::collections::HashSet<i64>| {
        for needle in [
            "@taut_rc_alloc(i64 ",
            "@taut_rc_alloc_overflow(i64 ",
            "@__tn_unit_enum_",
        ] {
            let mut rest = slice;
            while let Some(pos) = rest.find(needle) {
                rest = &rest[pos + needle.len()..];
                let num_len = rest
                    .bytes()
                    .take_while(|b| b.is_ascii_digit() || *b == b'-')
                    .count();
                if num_len > 0 {
                    if let Ok(tag) = rest[..num_len].parse::<i64>() {
                        out.insert(tag);
                    }
                }
            }
        }
    };

    let collect_at_syms = |slice: &str, out: &mut Vec<String>| {
        let bytes = slice.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'@' {
                let start = i + 1;
                let mut end = start;
                while end < bytes.len()
                    && (bytes[end].is_ascii_alphanumeric()
                        || bytes[end] == b'_'
                        || bytes[end] == b'.'
                        || bytes[end] == b'$')
                {
                    end += 1;
                }
                if end > start {
                    out.push(slice[start..end].to_string());
                }
                i = end;
            } else {
                i += 1;
            }
        }
    };

    // Parse all `define ... @<name>(...) { ... }` function bodies and top-level `@<global> = ...` lines
    let mut fn_bodies = std::collections::HashMap::<&str, &str>::new();
    let mut global_defs = std::collections::HashMap::<&str, &str>::new();
    {
        let mut cur = 0usize;
        while cur < ir.len() {
            if let Some(rel) = ir[cur..].find("\ndefine ") {
                let dstart = cur + rel + 1;
                if let Some(at_rel) = ir[dstart..].find('@') {
                    let name_start = dstart + at_rel + 1;
                    let name_len = ir[name_start..]
                        .bytes()
                        .take_while(|b| {
                            b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.' || *b == b'$'
                        })
                        .count();
                    let fname = &ir[name_start..name_start + name_len];
                    if let Some(end_rel) = ir[dstart..].find("\n}\n") {
                        let dend = dstart + end_rel + 3;
                        if fname != "__taut_init_drops" {
                            fn_bodies.insert(fname, &ir[dstart..dend]);
                        }
                        cur = dend;
                        continue;
                    }
                }
                cur = dstart + 7;
            } else {
                break;
            }
        }
        if ir.starts_with("define ") {
            if let Some(at_rel) = ir.find('@') {
                let name_start = at_rel + 1;
                let name_len = ir[name_start..]
                    .bytes()
                    .take_while(|b| {
                        b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.' || *b == b'$'
                    })
                    .count();
                let fname = &ir[name_start..name_start + name_len];
                if let Some(end_rel) = ir.find("\n}\n") {
                    if fname != "__taut_init_drops" {
                        fn_bodies.insert(fname, &ir[..end_rel + 3]);
                    }
                }
            }
        }
        for line in ir.lines() {
            if let Some(rest) = line.strip_prefix('@') {
                let name_len = rest
                    .bytes()
                    .take_while(|b| {
                        b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.' || *b == b'$'
                    })
                    .count();
                if name_len > 0 && rest[name_len..].contains('=') {
                    global_defs.insert(&rest[..name_len], line);
                }
            }
        }
    }

    // Parse all `(tag, drop_fn_name)` registrations in `@__taut_init_drops`
    let lines: Vec<&str> = init_fn.lines().collect();
    let mut drop_regs: Vec<(i64, String)> = Vec::new();
    {
        let mut i = 0;
        while i + 1 < lines.len() {
            if lines[i].contains("= ptrtoint ptr @taut_fn_")
                && lines[i + 1].contains("call void @taut_rc_register_drop(i64 ")
            {
                let drop_fn = lines[i]
                    .split("ptrtoint ptr @")
                    .nth(1)
                    .and_then(|s| s.split_whitespace().next())
                    .unwrap_or("")
                    .to_string();
                if let Some(tag) = lines[i + 1]
                    .split("call void @taut_rc_register_drop(i64 ")
                    .nth(1)
                    .and_then(|s| s.split(',').next())
                    .and_then(|s| s.trim().parse::<i64>().ok())
                {
                    drop_regs.push((tag, drop_fn));
                }
                i += 2;
            } else {
                i += 1;
            }
        }
    }

    let mut live_tags = std::collections::HashSet::<i64>::new();
    if exported_roots.is_empty() {
        collect_tags_in(&ir[..def_start], &mut live_tags);
        collect_tags_in(&ir[fn_end..], &mut live_tags);
    } else {
        // Call-graph reachability fixpoint starting strictly from exported Wasm roots
        let mut visited_fns = std::collections::HashSet::<String>::new();
        let mut visited_globals = std::collections::HashSet::<String>::new();
        let mut queue = std::collections::VecDeque::<String>::new();
        for root in exported_roots {
            if visited_fns.insert(root.clone()) {
                queue.push_back(root.clone());
            }
        }
        for fname in fn_bodies.keys() {
            if fname.starts_with("__taut_init_") && *fname != "__taut_init_drops" {
                let s = (*fname).to_string();
                if visited_fns.insert(s.clone()) {
                    queue.push_back(s);
                }
            }
        }
        let mut syms = Vec::new();
        while let Some(cur_fn) = queue.pop_front() {
            if let Some(body) = fn_bodies.get(cur_fn.as_str()) {
                collect_tags_in(body, &mut live_tags);
                syms.clear();
                collect_at_syms(body, &mut syms);
                for s in &syms {
                    if fn_bodies.contains_key(s.as_str()) && visited_fns.insert(s.clone()) {
                        queue.push_back(s.clone());
                    } else if let Some(gline) = global_defs.get(s.as_str()) {
                        if visited_globals.insert(s.clone()) {
                            let mut gsyms = Vec::new();
                            collect_at_syms(gline, &mut gsyms);
                            for gs in gsyms {
                                if fn_bodies.contains_key(gs.as_str())
                                    && visited_fns.insert(gs.clone())
                                {
                                    queue.push_back(gs);
                                }
                            }
                        }
                    }
                }
            }
            for (tag, drop_fn) in &drop_regs {
                if live_tags.contains(tag)
                    && !drop_fn.is_empty()
                    && fn_bodies.contains_key(drop_fn.as_str())
                    && visited_fns.insert(drop_fn.clone())
                {
                    queue.push_back(drop_fn.clone());
                }
            }
        }
    }

    let mut kept = Vec::with_capacity(lines.len());
    let mut i = 0;
    while i < lines.len() {
        if i + 1 < lines.len()
            && lines[i].contains("= ptrtoint ptr @taut_fn_")
            && lines[i + 1].contains("call void @taut_rc_register_drop(i64 ")
        {
            let reg_line = lines[i + 1];
            let keep = reg_line
                .split("call void @taut_rc_register_drop(i64 ")
                .nth(1)
                .and_then(|s| s.split(',').next())
                .and_then(|s| s.trim().parse::<i64>().ok())
                .map_or(true, |tag| live_tags.contains(&tag));
            if keep {
                kept.push(lines[i]);
                kept.push(lines[i + 1]);
            }
            i += 2;
        } else {
            kept.push(lines[i]);
            i += 1;
        }
    }
    let mut out = String::with_capacity(ir.len());
    out.push_str(&ir[..def_start]);
    out.push_str(&kept.join("\n"));
    out.push('\n');
    out.push_str(&ir[fn_end..]);
    out
}

/// Resolves a `clang` executable that supports WebAssembly (`wasm32`/`wasm64`) targets.
/// On macOS, Apple's `/usr/bin/clang` lacks WebAssembly backends, so prefer Homebrew LLVM
/// when installed before falling back to `clang` on `PATH`.
pub(crate) fn resolve_wasm_clang() -> String {
    #[cfg(target_os = "macos")]
    {
        for cand in [
            "/opt/homebrew/opt/llvm/bin/clang",
            "/usr/local/opt/llvm/bin/clang",
        ] {
            if Path::new(cand).is_file() {
                return cand.to_string();
            }
        }
    }
    "clang".to_string()
}

/// Checks if LLVM `clang` + `wasm-ld` support compiling full `wasm32-unknown-unknown` binaries.
pub fn has_llvm_wasm32_toolchain() -> bool {
    let has_ld = Command::new("wasm-ld")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
        || Path::new("/opt/homebrew/opt/lld/bin/wasm-ld").is_file()
        || Path::new("/usr/local/opt/lld/bin/wasm-ld").is_file();
    if !has_ld {
        return false;
    }
    Command::new(resolve_wasm_clang())
        .args([
            "--target=wasm32-unknown-unknown",
            "-x",
            "c",
            "-fsyntax-only",
            "-",
        ])
        .stdin(std::process::Stdio::null())
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Compiles ANY full-featured Taut program (Records, Enums, Lists, Text, Dates, closures,
/// `dyn` interfaces, refinements) to a standalone `.wasm` binary using LLVM 22 `wasm32-unknown-unknown`
/// + `wasm-ld` + freestanding Perceus linear-memory runtime.
pub fn compile_program_to_wasm32_llvm(
    program: &Program,
    output_wasm: &Path,
    opts: &BuildOptions,
) -> Result<BuildArtifact, String> {
    let is_wasm64 = opts.resolved_target.as_ref().is_some_and(|t| t.is_wasm64());
    let wasm_triple = if is_wasm64 {
        "wasm64-unknown-unknown"
    } else {
        "wasm32-unknown-unknown"
    };
    let mut wopts = opts.clone();
    wopts.target_triple = Some(wasm_triple.into());
    wopts.debug_info = false;
    let t_ir = std::time::Instant::now();
    let (mut ir, prepared) = emit_llvm_ir_and_prepared(program, &wopts)?;
    let ir_emit_ms = t_ir.elapsed().as_secs_f64() * 1000.0;
    // On wasm32, `ir_module.rs` now emits native 32-bit `declare i32 @memcmp(ptr, ptr, i32)` directly;
    // keep the `i64 -> taut_memcmp_i64` safeguard for any remaining 64-bit `memcmp` references.
    if !is_wasm64 {
        ir = ir
            .replace("declare i32 @memcmp(ptr, ptr, i64)", "declare i32 @taut_memcmp_i64(ptr, ptr, i64)")
            .replace("call i32 @memcmp(ptr %ba, ptr %bb, i64 %la)", "call i32 @taut_memcmp_i64(ptr %ba, ptr %bb, i64 %la)");
    }

    // Collect exported `pub fn`s from the root package (and `main` / explicit `@ffi.export`)
    // so imported stdlib helpers stay internal and can be dead-stripped by `wasm-ld --gc-sections`.
    let root_pkg = program.file_packages.get(1).copied();
    let drop_hook_fns: std::collections::HashSet<&str> = prepared
        .drop_impls
        .iter()
        .map(|d| d.fn_name.as_str())
        .collect();
    let wasm_alias_bases: std::collections::BTreeMap<String, taut_syntax::TypeExpr> = prepared
        .program
        .items
        .iter()
        .filter_map(|it| match it {
            Item::TypeAlias(ta) if ta.type_params.is_empty() => {
                Some((ta.name.clone(), ta.base.clone()))
            }
            _ => None,
        })
        .collect();
    let wasm32_narrow_c_cast = |ty: &taut_syntax::TypeExpr| -> Option<&'static str> {
        let mut cur = ty;
        for _ in 0..16 {
            match cur {
                taut_syntax::TypeExpr::Named { name, args, .. } if args.is_empty() => {
                    match name.as_str() {
                        "Int8" | "CChar" | "CSChar" => return Some("(int64_t)(int8_t)"),
                        "UInt8" | "Byte" | "CUChar" => return Some("(int64_t)(uint8_t)"),
                        "Int16" | "CShort" => return Some("(int64_t)(int16_t)"),
                        "UInt16" | "CUShort" => return Some("(int64_t)(uint16_t)"),
                        "Int32" | "CInt" | "ISize" => return Some("(int64_t)(int32_t)"),
                        "UInt32" | "CUInt" | "USize" | "CSize" => {
                            return Some("(int64_t)(uint32_t)");
                        }
                        other => {
                            if let Some(base) = wasm_alias_bases.get(other) {
                                cur = base;
                            } else {
                                return None;
                            }
                        }
                    }
                }
                _ => return None,
            }
        }
        None
    };
    let mut seen_exports = std::collections::HashSet::<String>::new();
    let mut exported_roots = Vec::<String>::new();
    let mut exports_c = String::new();
    for item in &prepared.program.items {
        if let Item::Fn(f) = item {
            let has_ffi_export = f.attrs.iter().any(|a| a.name == "ffi.export");
            let in_root_pkg = match root_pkg {
                Some(rp) => program.file_packages.get(f.span.file_id as usize).copied().unwrap_or(rp) == rp,
                None => true,
            };
            let is_drop_hook = drop_hook_fns.contains(f.name.as_str()) && !has_ffi_export;
            if ((f.is_pub && in_root_pkg && !is_drop_hook) || has_ffi_export || f.name == "main")
                && !f.is_ghost
                && !f.is_async
                && !f.is_test
                && f.type_params.is_empty()
            {
                let sym = sanitize_wasm_sym(&f.name);
                let export_name = f
                    .attrs
                    .iter()
                    .find(|a| a.name == "ffi.export")
                    .and_then(|a| a.args.first())
                    .and_then(|a| {
                        taut_syntax::ast_helpers::expr_as_str_lit(&a.value).map(str::to_string)
                    })
                    .filter(|s| !s.trim().is_empty())
                    .unwrap_or_else(|| f.name.clone());
                if !seen_exports.insert(export_name.clone()) {
                    continue;
                }
                let internal_sig = format!("define internal i64 @taut_fn_{}(", sym);
                let external_sig = format!("define i64 @taut_fn_{}(", sym);
                if !ir.contains(&internal_sig) && !ir.contains(&external_sig) {
                    continue;
                }
                ir = ir.replace(&internal_sig, &external_sig);
                exported_roots.push(format!("taut_fn_{}", sym));
                let c_params: Vec<String> = (0..f.params.len())
                    .map(|i| format!("int64_t a{}", i))
                    .collect();
                let c_args: Vec<String> = f
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| match wasm32_narrow_c_cast(&p.ty) {
                        Some(cast) => format!("{}a{}", cast, i),
                        None => format!("a{}", i),
                    })
                    .collect();
                let decl_params = if c_params.is_empty() {
                    "void".into()
                } else {
                    c_params.join(", ")
                };
                exports_c.push_str(&format!(
                    "extern int64_t taut_fn_{}({});\n__attribute__((export_name(\"{}\")))\nint64_t __wasm_export_{}({}) {{ return taut_fn_{}({}); }}\n",
                    sym,
                    decl_params,
                    export_name,
                    sym,
                    decl_params,
                    sym,
                    c_args.join(", ")
                ));
            }
        }
    }

    // Prune `Drop` registrations for types never allocated in IR reachable from exported Wasm roots
    // so `wasm-ld --gc-sections` drops dead `Drop` glue (e.g. `std.os.fs.File::drop` from an imported
    // CLI package's unexported `main()`) along with every unused host `env` import.
    ir = prune_dead_wasm_drop_registrations(&ir, &exported_roots);

    let is_wasi = opts
        .target_triple
        .as_deref()
        .is_some_and(|t| t.contains("wasi"));
    let has_main = program
        .items
        .iter()
        .any(|it| matches!(it, Item::Fn(f) if f.name == "main"));
    if is_wasi && has_main {
        exports_c.push_str(
            "__attribute__((export_name(\"_start\")))\nvoid _start(void) { (void)taut_fn_main(); }\n",
        );
    }

    let seq = WASM_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!("taut_wasm_llvm_{}_{}", std::process::id(), seq));
    fs::create_dir_all(&tmp_dir).map_err(|e| format!("failed to create wasm tmp dir: {}", e))?;
    let ll_path = tmp_dir.join("module.ll");
    let exports_c_path = tmp_dir.join("exports.c");
    fs::write(&ll_path, &ir).map_err(|e| format!("failed to write wasm IR: {}", e))?;
    fs::write(
        &exports_c_path,
        format!("#include <stdint.h>\n{}\n", exports_c),
    )
    .map_err(|e| format!("failed to write wasm exports C: {}", e))?;

    if let Some(parent) = output_wasm.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    let opt_flag = format!("-{}", opts.opt_level.trim_start_matches('-'));

    // Content-addressed cache for the freestanding Wasm32 Perceus runtime object (`runtime.o`)!
    let wasm_rt_c = taut_wasm32_runtime_c();
    let mut rt_hash: u64 = 0xcbf29ce484222325;
    for &b in wasm_rt_c.as_bytes() {
        rt_hash ^= b as u64;
        rt_hash = rt_hash.wrapping_mul(0x100000001b3);
    }
    let wasm_rt_cache = std::env::temp_dir().join(format!(
        "taut_wasm_rt_cache_{}_{:016x}_{}_simd128.o",
        if is_wasm64 { "wasm64" } else { "wasm32" },
        rt_hash,
        opts.opt_level.trim_start_matches('-')
    ));
    let t_clang = std::time::Instant::now();
    let rt_obj_arg = if !wasm_rt_cache.exists() {
        let rt_c_path = tmp_dir.join("runtime.c");
        let rt_tmp_o = tmp_dir.join("runtime.o");
        fs::write(&rt_c_path, wasm_rt_c)
            .map_err(|e| format!("failed to write wasm runtime C: {}", e))?;
        let wasm_clang = resolve_wasm_clang();
        let built = Command::new(&wasm_clang)
            .arg(format!("--target={}", wasm_triple))
            .arg("-msimd128")
            .arg(&opt_flag)
            .arg("-fno-math-errno")
            .arg("-c")
            .arg(&rt_c_path)
            .arg("-o")
            .arg(&rt_tmp_o)
            .output()
            .is_ok_and(|o| o.status.success());
        if built {
            let _ = fs::rename(&rt_tmp_o, &wasm_rt_cache);
        }
        if wasm_rt_cache.exists() {
            wasm_rt_cache.clone()
        } else {
            rt_c_path
        }
    } else {
        wasm_rt_cache.clone()
    };

    // Standalone wasm32/wasm64-unknown-unknown with built-in freestanding math (zero libc / WASI_SYSROOT needed).
    let mut clang = Command::new(resolve_wasm_clang());
    #[cfg(target_os = "macos")]
    {
        if let Some(orig_path) = std::env::var_os("PATH") {
            let mut dirs: Vec<std::path::PathBuf> = Vec::new();
            for p in [
                "/opt/homebrew/opt/lld/bin",
                "/opt/homebrew/opt/llvm/bin",
                "/usr/local/opt/lld/bin",
                "/usr/local/opt/llvm/bin",
            ] {
                if Path::new(p).is_dir() {
                    dirs.push(std::path::PathBuf::from(p));
                }
            }
            dirs.extend(std::env::split_paths(&orig_path));
            if let Ok(joined) = std::env::join_paths(dirs) {
                clang.env("PATH", joined);
            }
        }
    }
    // DEF-142: Do NOT pass `-Wl,--export-dynamic` here. Every intended Wasm32 export is
    // already explicitly marked with `__attribute__((export_name(...)))` in `exports.c`
    // and `taut_wasm32_rt.c` (plus default exported `memory`). Omitting `--export-dynamic`
    // prevents `wasm-ld` from re-exporting `@ffi.export` LLVM C-ABI wrappers alongside
    // `exports.c` (which produced duplicate Wasm export names rejected by `wasm-tools validate`
    // and V8) and allows `-Wl,--gc-sections` to strip unused C-ABI wrappers and dead `Drop` glue.
    clang
        .arg(format!("--target={}", wasm_triple))
        .arg(&opt_flag)
        .arg("-msimd128")
        .arg("-fno-math-errno")
        .arg("-nostdlib")
        .arg("-Wl,--no-entry")
        .arg("-Wl,--allow-undefined")
        .arg("-Wl,--gc-sections")
        .arg("-Wno-override-module")
        .arg(&ll_path)
        .arg(&rt_obj_arg)
        .arg(&exports_c_path);
    let clang_out = clang.arg("-o")
        .arg(output_wasm)
        .output()
        .map_err(|e| format!("failed to invoke clang wasm32: {}", e))?;

    let _ = fs::remove_dir_all(&tmp_dir);
    if !clang_out.status.success() {
        return Err(format!(
            "clang wasm32 link failed:\n{}",
            String::from_utf8_lossy(&clang_out.stderr)
        ));
    }

    let binary_bytes = fs::metadata(output_wasm).map(|m| m.len()).unwrap_or(0);
    let clang_link_ms = t_clang.elapsed().as_secs_f64() * 1000.0;
    Ok(BuildArtifact {
        output_path: output_wasm.display().to_string(),
        llvm_ir_bytes: ir.len(),
        binary_bytes,
        opt_level: opts.opt_level.clone(),
        cached_objects: 0,
        compiled_objects: 1,
        ir_emit_ms,
        tv_ms: 0.0,
        clang_link_ms,
        whole_build_cache_hit: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_llvm_wasm32_compiles_records_enums_lists_text_and_runs_zero_leaks_in_v8() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let src = r#"
pub record Order {
    id    Int where self > 0
    price Int where self >= 1 && self <= 100000
    qty   Int where self > 0
}

pub enum Side {
    Buy(Int)
    Sell(Int)
}

pub pure fn notional(o Order) Int {
    o.price * o.qty
}

pub fn eval_batch() Int {
    let o1 = Order { id = 1, price = 250, qty = 4 }
    let o2 = Order { id = 2, price = 100, qty = 3 }
    let xs = [notional(o1), notional(o2)]
    let s Side = Buy(xs[0] + xs[1])
    let tag = "taut" ++ "-wasm32"
    let base = match s {
        Buy(v) => v
        Sell(v) => -v
    }
    base + len(tag)
}

pub fn greet(name Text) Text {
    "Hello, " ++ name ++ "!"
}

pub fn main() Int {
    eval_batch()
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let out_wasm = std::env::temp_dir().join(format!("taut_full_wasm32_{}.wasm", std::process::id()));
        let mut opts = BuildOptions::default();
        opts.apply_verified_mir(&rep.mir);
        let art = compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).unwrap();
        assert!(art.binary_bytes > 100);

        if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
            let js = format!(
                r#"
const fs = require('fs');
const bytes = fs.readFileSync({});
(async () => {{
  const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});
  const ex = instance.exports;
  const r1 = ex.main();
  const r2 = ex.eval_batch();
  // Roundtrip UTF-8 Text through Wasm32 linear memory bridge!
  const msg = Buffer.from("Taut", "utf8");
  const ptr = ex.taut_wasm_alloc_bytes(msg.length);
  new Uint8Array(ex.memory.buffer, ptr, msg.length).set(msg);
  const hIn = ex.taut_wasm_text_from_mem(ptr, msg.length);
  const hOut = ex.greet(hIn);
  const outPtr = ex.taut_wasm_text_ptr(hOut);
  const outLen = ex.taut_wasm_text_len(hOut);
  const greeted = Buffer.from(ex.memory.buffer, outPtr, outLen).toString("utf8");
  ex.taut_wasm_rc_dec(hIn);
  ex.taut_wasm_rc_dec(hOut);
  const live = ex.taut_wasm_live_objects();
  console.log(JSON.stringify({{ r1: Number(r1), r2: Number(r2), greeted, live: Number(live) }}));
}})();
"#,
                format!("{:?}", out_wasm.to_string_lossy())
            );
            let run = Command::new("node").args(["-e", &js]).output().unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success()
                    && stdout.contains("\"r1\":1311")
                    && stdout.contains("\"r2\":1311")
                    && stdout.contains("\"greeted\":\"Hello, Taut!\"")
                    && stdout.contains("\"live\":0"),
                "full LLVM Wasm32 V8 test failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_file(&out_wasm);
    }

    #[test]
    fn full_llvm_wasm32_simd_v128_executes_in_v8_zero_leaks() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let src = r#"
pub fn simd_wasm_eval() Int {
    let a = simd_f32x4_new(1.0.as(Float32), 2.0.as(Float32), 3.0.as(Float32), 4.0.as(Float32))
    let b = simd_f32x4_new(5.0.as(Float32), 6.0.as(Float32), 7.0.as(Float32), 8.0.as(Float32))
    let c = (a + b) * simd_f32x4_splat(2.0.as(Float32)) - a
    let s4 = simd_f32x4_reduce_sum(c).as!(Int)

    let v8 = simd_f32x8_from_halves(a, b)
    let w8 = simd_f32x8_splat(2.0.as(Float32))
    let d8 = simd_f32x8_dot(v8, w8).as!(Int)

    let txt = "012345\"789\\bcdef"
    let mq = simd_bytes_cmpeq_mask16(txt, 0, 34)
    let mb = simd_bytes_cmpeq_mask16(txt, 0, 92)
    let u = simd_u8x16_load_bytes(txt, 0)
    let mu = simd_u8x16_cmpeq_mask(u, 34)
    // s4=62, d8=72, ctz(mq)=6, ctz(mb)=10, (mu==mq)=1 => 151
    s4 + d8 + ctz(mq) + ctz(mb) + (if mu == mq { 1 } else { 0 })
}

pub fn main() Int {
    simd_wasm_eval()
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let out_wasm = std::env::temp_dir().join(format!("taut_wasm32_simd128_{}.wasm", std::process::id()));
        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".into();
        opts.apply_verified_mir(&rep.mir);
        let art = compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).unwrap();
        assert!(art.binary_bytes > 100);
        // Verify WebAssembly v128 SIMD opcode prefix (0xFD) is emitted in the compiled .wasm binary!
        let wasm_bytes = fs::read(&out_wasm).unwrap();
        assert!(
            wasm_bytes.contains(&0xFDu8),
            "expected native WebAssembly v128 SIMD instructions (0xFD prefix) in compiled .wasm"
        );

        if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
            let js = format!(
                r#"
const fs = require('fs');
const bytes = fs.readFileSync({});
(async () => {{
  const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});
  const ex = instance.exports;
  const r = Number(ex.main());
  const live = Number(ex.taut_wasm_live_objects());
  console.log(JSON.stringify({{ r, live }}));
}})();
"#,
                format!("{:?}", out_wasm.to_string_lossy())
            );
            let run = Command::new("node").args(["-e", &js]).output().unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success()
                    && stdout.contains("\"r\":151")
                    && stdout.contains("\"live\":0"),
                "Wasm32 v128 SIMD V8 test failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_file(&out_wasm);
    }

    #[test]
    fn typed_numeric_suffixes_bidirectional_literals_and_for_range_in_v8() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let src = r#"
pub pure fn add_f32(a Float32, b Float32) Float32 {
    return a + b
}

pub pure fn eval_ergonomics(n Int) Int {
    var acc Float32 = 0.0
    var xs List[Float32] = list_filled(n, 1.5)
    xs[0] = 2.5
    for i in 0..n {
        acc = acc + xs[i]
    }
    let s1 = add_f32(1.25, 2.75)
    let neg Float32 = -0.5
    let picked = if n > 2 { 1.0 } else { s1 }
    let silu_den = 1.0 + gpu_exp(-0.0f32)
    let mask = 0xFFFFu32
    let sh = (mask >> 8u32).as!(Int)
    // n=4 => xs=[2.5, 1.5, 1.5, 1.5] => acc=7.0; s1=4.0; neg=-0.5; picked=1.0; silu_den=2.0
    // (7.0 + 4.0 + (-0.5) + 1.0 + 2.0) * 2.0 = 27.0; sh = 255 => 282
    let total = (acc + s1 + neg + picked + silu_den) * 2.0f32
    (total.as!(Int)) + sh
}

pub fn main() Int {
    eval_ergonomics(4)
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let out_wasm = std::env::temp_dir().join(format!("taut_wasm32_m1_{}.wasm", std::process::id()));
        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".into();
        opts.apply_verified_mir(&rep.mir);
        compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).unwrap();

        if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
            let js = format!(
                r#"
const fs = require('fs');
const bytes = fs.readFileSync({});
(async () => {{
  const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});
  const ex = instance.exports;
  const r = Number(ex.main());
  const live = Number(ex.taut_wasm_live_objects());
  console.log(JSON.stringify({{ r, live }}));
}})();
"#,
                format!("{:?}", out_wasm.to_string_lossy())
            );
            let run = Command::new("node").args(["-e", &js]).output().unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success() && stdout.contains("\"r\":282") && stdout.contains("\"live\":0"),
                "M1 V8 test failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_file(&out_wasm);
    }

    #[test]
    fn wasm32_decimal_float_to_text_and_zero_copy_bytes_range_in_v8() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let src = r#"
pub pure fn test_m3_runtime() Text {
    let f1 = float_to_text(3.14159)
    let f2 = float_to_text(-0.25)
    let f3 = float_to_text(0.0)
    let f4 = float_to_text(0.00001)
    let f5 = float_to_text(10000.0)

    let src = text_to_bytes("hello_world_gguf")
    var pool = bytes_filled(16, 0)
    pool = bytes_copy_range(pool, 0, src, 6, 5)   // "world"
    pool = bytes_copy_range(pool, 5, src, 12, 4)  // "gguf"
    let eq_ok = bytes_eq_range(pool, 0, src, 6, 5) && bytes_eq_text_range(pool, 5, 4, "gguf")
    let sub = bytes_slice_to_text(pool, 0, 9)

    let hb = buf_new()
    discard buf_push_str(hb, f1)
    discard buf_push_byte(hb, 124)
    discard buf_push_str(hb, f2)
    discard buf_push_byte(hb, 124)
    discard buf_push_str(hb, f3)
    discard buf_push_byte(hb, 124)
    discard buf_push_str(hb, f4)
    discard buf_push_byte(hb, 124)
    discard buf_push_str(hb, f5)
    discard buf_push_byte(hb, 124)
    discard buf_push_str(hb, if eq_ok { sub } else { "FAIL" })
    discard buf_push_byte(hb, 124)
    discard buf_push_bytes_range(hb, pool, 5, 9)
    buf_finish(hb)
}

pub fn main() Int { 0 }
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let out_wasm = std::env::temp_dir().join(format!("taut_wasm32_m3_{}.wasm", std::process::id()));
        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".into();
        opts.apply_verified_mir(&rep.mir);
        compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).unwrap();

        if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
            let js = format!(
                r#"
const fs = require('fs');
const bytes = fs.readFileSync({});
(async () => {{
  const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});
  const ex = instance.exports;
  const h = ex.test_m3_runtime();
  const ptr = ex.taut_wasm_text_ptr(h);
  const len = ex.taut_wasm_text_len(h);
  const txt = new TextDecoder().decode(new Uint8Array(ex.memory.buffer, ptr, len));
  ex.taut_wasm_rc_dec(h);
  const live = Number(ex.taut_wasm_live_objects());
  console.log(JSON.stringify({{ txt, live }}));
}})();
"#,
                format!("{:?}", out_wasm.to_string_lossy())
            );
            let run = Command::new("node").args(["-e", &js]).output().unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success()
                    && stdout.contains("\"txt\":\"3.14159|-0.25|0|1e-05|10000|worldgguf|gguf\"")
                    && stdout.contains("\"live\":0"),
                "M3 V8 test failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_file(&out_wasm);
    }

    #[test]
    fn derive_default_eq_json_and_inout_box_handle_zero_cow_in_v8() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let tmp_dir = repo_root.join(format!("target/tmp_m4_v8_{}", std::process::id()));
        let _ = fs::create_dir_all(&tmp_dir);
        let src_path = tmp_dir.join("m4_test.taut");
        let out_wasm = tmp_dir.join("m4_test.wasm");
        let out_mjs = tmp_dir.join("m4_test.mjs");

        let src = r#"
import std.core as ops
import std.encoding.json

@derive(Default, PartialEq, Json)
pub record CounterState {
    label Text
    steps Int = 10
    score Float32 = 1.5f32
    vals  List[Float32]
}

pub pure fn state_create(n Int) CounterState {
    var s = CounterState.default()
    s.label = "taut"
    s.vals = List.filled(n, 0.0f32)
    s
}

pub pure fn state_bump(inout s CounterState, idx Int, v Float32) Int {
    s.steps += 1
    s.score = s.score + v
    if idx >= 0 && idx < len(s.vals) {
        s.vals[idx] = v
    }
    s.steps
}

pub pure fn state_snapshot_json(inout s CounterState) Text {
    let d0 = CounterState.default()
    let d1 = CounterState.default()
    let eq_def = d0 == d1
    let neq_cur = !(s == d0)
    if !eq_def || !neq_cur { return "EQ_FAIL" }
    s.to_json().stringify()
}

pub fn main() Int { 0 }
"#;
        fs::write(&src_path, src).unwrap();
        let prog = taut_pkg::load_package(
            &src_path,
            taut_pkg::LoadMode::Production,
        )
        .expect("load_package failed");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".into();
        opts.apply_verified_mir(&rep.mir);
        compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).unwrap();
        let mjs_src = emit_wasm_mjs_via_pure_polyglot(&prog);
        fs::write(&out_mjs, mjs_src).unwrap();

        if Command::new("node")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            let js = format!(
                r#"
import fs from 'node:fs';
import {{ pathToFileURL }} from 'node:url';
const {{ loadTautWasm }} = await import(pathToFileURL({:?}).href);
const eng = await loadTautWasm(fs.readFileSync({:?}));
const box = eng.boxHandle(eng.state_create(1024));
const h0 = eng.heapBytes();
const l0 = eng.liveObjects();
const s1 = eng.state_bump(box, 0, 2.25);
const s2 = eng.state_bump(box, 1023, 0.25);
const h1 = eng.heapBytes();
const l1 = eng.liveObjects();
const snap = eng.state_snapshot_json(box);
eng.freeHandle(box);
const liveFinal = eng.liveObjects();
console.log(JSON.stringify({{ s1, s2, heapDelta: h1 - h0, liveDelta: l1 - l0, liveFinal, snapOk: snap.includes('"label":"taut"') && snap.includes('"steps":12') && snap.includes('"score":4') }}));
"#,
                out_mjs.to_string_lossy(),
                out_wasm.to_string_lossy()
            );
            let run = Command::new("node")
                .args(["--input-type=module", "-e", &js])
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success()
                    && stdout.contains("\"s1\":11")
                    && stdout.contains("\"s2\":12")
                    && stdout.contains("\"heapDelta\":0")
                    && stdout.contains("\"liveDelta\":0")
                    && stdout.contains("\"liveFinal\":0")
                    && stdout.contains("\"snapOk\":true"),
                "M4 V8 test failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn fstring_multiline_bitcasts_strided_for_and_wasm_parse_float_stdout_in_v8() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let tmp_dir = repo_root.join(format!("target/tmp_p1_v8_{}", std::process::id()));
        let _ = fs::create_dir_all(&tmp_dir);
        let src_path = tmp_dir.join("p1_test.taut");
        let out_wasm = tmp_dir.join("p1_test.wasm");
        let out_mjs = tmp_dir.join("p1_test.mjs");

        let src = r#"
import std.encoding.json

comptime fn ct_banner(name Text, n Int) Text {
    var acc = 0
    for i in 0..=n step 2 {
        acc += i
    }
    f"{name}:{acc}"
}

pub pure fn test_p1() Text {
    let ct = comptime { ct_banner("ct", 6) }
    var sum = 0
    for i in 1..=9 step 2 {
        sum += i
    }
    let f32v = Float32.from_bits(0x3FC00000)
    let f32b = f32v.to_bits()
    let f32s = Text.from_f32(f32v)
    let pf32 = Float32.parse_lossy("2.25")
    let pf32_ok = pf32.to_bits() == 0x40100000
    let bad_nan = Float.parse_lossy("not-a-float").is_nan()
    let bs32 = (0x12345678.as(UInt32)).bswap()
    var bb = Bytes.filled(4, 0)
    bb.write_u32_le(0, 0x04030201)
    let sl = bb[1..3]
    let sl_ok = sl.len() == 2 && sl[0] == 2 && sl[1] == 3
    let f64v = Float.from_bits(0x400921FB54442D18)
    let f64b = f64v.to_bits()
    let parsed = Float.parse_lossy("  -12.375e2 ")
    let jv = match json.parse("{\"pi\":3.125,\"neg\":-0.5}") {
        Ok(v) => v.stringify()
        Err(e) => e
    }
    let ok = true
    let tag = if ok { "YES" } else { "NO" }
    let ml = f"""
      ct={ct}
      sum={sum}
      f32={f32v}({f32b},{f32s},pf32={pf32_ok},nan={bad_nan},bs32={bs32},sl={sl_ok})
      f64ok={f64b == 0x400921FB54442D18}
      pf={parsed}
      tag={tag}
      json={jv}
    """
    ml
}

pub fn test_print(x Int) Int {
    print(f"val={x},ok={true}")
    x + 1
}

pub fn main() Int { 0 }
"#;
        fs::write(&src_path, src).unwrap();
        let prog = taut_pkg::load_package(
            &src_path,
            taut_pkg::LoadMode::Production,
        )
        .expect("load_package failed");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".into();
        opts.apply_verified_mir(&rep.mir);
        compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).unwrap();
        let mjs_src = emit_wasm_mjs_via_pure_polyglot(&prog);
        fs::write(&out_mjs, mjs_src).unwrap();

        if Command::new("node")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            let js = format!(
                r#"
import fs from 'node:fs';
import {{ pathToFileURL }} from 'node:url';
const {{ loadTautWasm }} = await import(pathToFileURL({:?}).href);
const eng = await loadTautWasm(fs.readFileSync({:?}));
const txt = eng.test_p1();
eng.clearStdout();
const r = eng.test_print(41);
const out = eng.readStdout();
const live = eng.liveObjects();
console.log(JSON.stringify({{ txt, r, out, live }}));
"#,
                out_mjs.to_string_lossy(),
                out_wasm.to_string_lossy()
            );
            let run = Command::new("node")
                .args(["--input-type=module", "-e", &js])
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success()
                    && stdout.contains("ct=ct:12")
                    && stdout.contains("sum=25")
                    && stdout.contains("f32=1.5(1069547520,1.5,pf32=true,nan=true,bs32=2018915346,sl=true)")
                    && stdout.contains("f64ok=true")
                    && stdout.contains("pf=-1237.5")
                    && stdout.contains("tag=YES")
                    && stdout.contains("3.125")
                    && stdout.contains("-0.5")
                    && stdout.contains("\"r\":42")
                    && stdout.contains("\"out\":\"val=41,ok=true\\n\"")
                    && stdout.contains("\"live\":0"),
                "P1 V8 test failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn wasm32_i32_and_u32_list_esm_auto_bridge_in_v8() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let tmp_dir = repo_root.join(format!("target/tmp_r4a_i32_v8_{}", std::process::id()));
        let _ = fs::create_dir_all(&tmp_dir);
        let out_wasm = tmp_dir.join("i32_bridge.wasm");
        let out_mjs = tmp_dir.join("i32_bridge.mjs");

        let src = r#"
pub pure fn double_i32s(xs List[Int32]) List[Int32] {
    var out List[Int32] = []
    for x in xs {
        out.push(x * (2.as(Int32)))
    }
    out
}

pub pure fn bump_u32s(xs List[UInt32]) List[UInt32] {
    var out List[UInt32] = []
    for x in xs {
        out.push(x + (1.as(UInt32)))
    }
    out
}

pub pure fn fmt_check(v Float, n Int) Text {
    f"{v:.2f}|0x{n:04x}"
}

pub fn main() Int { 0 }
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".into();
        opts.apply_verified_mir(&rep.mir);
        let art = compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).expect("compile wasm32");
        assert!(art.binary_bytes > 100);
        let mjs = emit_wasm_mjs_via_pure_polyglot(&prog);
        fs::write(&out_mjs, &mjs).unwrap();

        if Command::new("node")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            let js = format!(
                r#"
import fs from 'node:fs';
import {{ pathToFileURL }} from 'node:url';
const {{ loadTautWasm }} = await import(pathToFileURL({:?}).href);
const bytes = fs.readFileSync({:?});
const eng = await loadTautWasm(bytes);
const d = eng.double_i32s(new Int32Array([-3, 0, 7, 1024]));
const u = eng.bump_u32s(new Uint32Array([0, 41, 65535]));
const s = eng.fmt_check(3.14159, 255);
const live = eng.liveObjects();
console.log(JSON.stringify({{
  isI32: d instanceof Int32Array,
  d: Array.from(d),
  isU32: u instanceof Uint32Array,
  u: Array.from(u),
  s,
  live
}}));
"#,
                out_mjs.to_string_lossy(),
                out_wasm.to_string_lossy()
            );
            let run = Command::new("node")
                .args(["--input-type=module", "-e", &js])
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success()
                    && stdout.contains("\"isI32\":true")
                    && stdout.contains("\"d\":[-6,0,14,2048]")
                    && stdout.contains("\"isU32\":true")
                    && stdout.contains("\"u\":[1,42,65536]")
                    && stdout.contains("\"s\":\"3.14|0x00ff\"")
                    && stdout.contains("\"live\":0"),
                "Wasm32 List[Int32]/List[UInt32] auto-bridge V8 test failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    fn emit_wasm_mjs_via_pure_polyglot(prog: &Program) -> String {
        use sha2::{Digest, Sha256};
        use std::collections::HashSet;
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let poly_dir = repo_root.join("packages/taut-polyglot");
        let entry = poly_dir.join("main.taut");
        let mut files: Vec<_> = fs::read_dir(&poly_dir)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.extension().and_then(|s| s.to_str()) == Some("taut")
                    && !p.file_name().and_then(|s| s.to_str()).unwrap_or("").ends_with("_test.taut")
            })
            .collect();
        files.sort();
        let mut hasher = Sha256::new();
        hasher.update(env!("CARGO_PKG_VERSION").as_bytes());
        hasher.update(std::env::consts::OS.as_bytes());
        hasher.update(std::env::consts::ARCH.as_bytes());
        for f in &files {
            hasher.update(f.file_name().unwrap().to_string_lossy().as_bytes());
            hasher.update(fs::read(f).unwrap());
        }
        let digest = format!("{:x}", hasher.finalize());
        let ext = if cfg!(windows) { ".exe" } else { "" };
        let cache_dir = taut_syntax::cache::cache_root().join("pure_tools");
        let _ = fs::create_dir_all(&cache_dir);
        let tool_bin = cache_dir.join(format!("taut-polyglot_test_{}{}", &digest[..16], ext));
        if !tool_bin.is_file() {
            let p = taut_pkg::load_package(&entry, taut_pkg::LoadMode::Production)
                .expect("load packages/taut-polyglot/main.taut");
            let rep = taut_verify::check_program(&p);
            assert!(rep.ok, "verify packages/taut-polyglot failed: {:?}", rep.diagnostics);
            let tmp_bin = cache_dir.join(format!(
                "taut-polyglot_test_{}_tmp_{}{}",
                &digest[..16],
                std::process::id(),
                ext
            ));
            let mut opts = BuildOptions::default();
            opts.opt_level = "O1".into();
            opts.apply_verified_mir(&rep.mir);
            crate::llvm_aot::compile_with_options(&p, &tmp_bin, &opts)
                .expect("compile packages/taut-polyglot");
            if fs::rename(&tmp_bin, &tool_bin).is_err() {
                let _ = fs::remove_file(&tmp_bin);
            }
        }
        let root_pkg = prog.file_packages.get(1).copied();
        let mut seen = HashSet::new();
        let mut fn_json = Vec::new();
        for item in &prog.items {
            let Item::Fn(f) = item else { continue };
            if f.is_ghost || f.is_test || !f.type_params.is_empty() {
                continue;
            }
            let has_ffi_export = f.attrs.iter().any(|a| a.name == "ffi.export");
            let in_root_pkg = match root_pkg {
                Some(rp) => prog.file_packages.get(f.span.file_id as usize).copied().unwrap_or(rp) == rp,
                None => true,
            };
            if !((f.is_pub && in_root_pkg) || has_ffi_export || f.name == "main") {
                continue;
            }
            let csym = f
                .attrs
                .iter()
                .find(|a| a.name == "ffi.export")
                .and_then(|a| a.args.first())
                .and_then(|a| taut_syntax::ast_helpers::attr_str_lit(&a.value))
                .filter(|s| !s.trim().is_empty())
                .map(str::to_string)
                .unwrap_or_else(|| f.name.clone());
            if !seen.insert(csym.clone()) {
                continue;
            }
            let params: Vec<serde_json::Value> = f
                .params
                .iter()
                .map(|p| {
                    serde_json::json!({
                        "name": p.name,
                        "type": p.ty.display_name(),
                        "is_inout": p.is_inout,
                    })
                })
                .collect();
            fn_json.push(serde_json::json!({
                "name": f.name,
                "c_symbol": csym,
                "is_async": f.is_async,
                "is_pure": f.is_pure,
                "params": params,
                "return_type": f.ret_ty.as_ref().map(|t| t.display_name()).unwrap_or_else(|| "Unit".into()),
            }));
        }
        let run_dir = std::env::temp_dir().join(format!(
            "taut_llvm_mjs_gen_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir_all(&run_dir).unwrap();
        let abi_p = run_dir.join("abi.json");
        let out_d = run_dir.join("out");
        let manifest = serde_json::json!({
            "abi_version": 1,
            "module": "wasm_test",
            "functions": fn_json,
            "records": [],
            "c_structs": [],
            "enums": [],
        });
        fs::write(&abi_p, serde_json::to_string_pretty(&manifest).unwrap()).unwrap();
        let out = Command::new(&tool_bin)
            .args([
                "--abi",
                abi_p.to_str().unwrap(),
                "--target",
                "wasm-mjs",
                "--out",
                out_d.to_str().unwrap(),
            ])
            .output()
            .expect("run Pure-Taut taut-polyglot");
        assert!(
            out.status.success(),
            "taut-polyglot failed: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let mjs = fs::read_to_string(out_d.join("wasm_test.mjs")).unwrap();
        let _ = fs::remove_dir_all(&run_dir);
        mjs
    }

    /// Minimal spec-compliant Wasm binary reader for Export (id=7) and Import (id=2) sections.
    fn parse_wasm_imports_and_exports(bytes: &[u8]) -> (Vec<(String, String)>, Vec<String>) {
        fn read_uleb(b: &[u8], pos: &mut usize) -> u32 {
            let mut res: u32 = 0;
            let mut shift = 0;
            loop {
                let byte = b[*pos];
                *pos += 1;
                res |= ((byte & 0x7f) as u32) << shift;
                if byte & 0x80 == 0 {
                    return res;
                }
                shift += 7;
            }
        }
        fn read_str(b: &[u8], pos: &mut usize) -> String {
            let len = read_uleb(b, pos) as usize;
            let s = String::from_utf8_lossy(&b[*pos..*pos + len]).to_string();
            *pos += len;
            s
        }
        assert!(bytes.len() >= 8 && &bytes[..4] == b"\0asm", "invalid wasm header");
        let mut imports = Vec::new();
        let mut exports = Vec::new();
        let mut pos = 8;
        while pos < bytes.len() {
            let sec_id = bytes[pos];
            pos += 1;
            let sec_len = read_uleb(bytes, &mut pos) as usize;
            let sec_end = pos + sec_len;
            if sec_id == 2 {
                let mut p = pos;
                let count = read_uleb(bytes, &mut p);
                for _ in 0..count {
                    let m = read_str(bytes, &mut p);
                    let f = read_str(bytes, &mut p);
                    let kind = bytes[p];
                    p += 1;
                    match kind {
                        0x00 => { let _ = read_uleb(bytes, &mut p); }
                        0x01 => {
                            p += 1;
                            let flags = bytes[p];
                            p += 1;
                            let _ = read_uleb(bytes, &mut p);
                            if flags & 1 != 0 { let _ = read_uleb(bytes, &mut p); }
                        }
                        0x02 => {
                            let flags = bytes[p];
                            p += 1;
                            let _ = read_uleb(bytes, &mut p);
                            if flags & 1 != 0 { let _ = read_uleb(bytes, &mut p); }
                        }
                        0x03 => { p += 2; }
                        0x04 => { p += 1; let _ = read_uleb(bytes, &mut p); }
                        _ => break,
                    }
                    imports.push((m, f));
                }
            } else if sec_id == 7 {
                let mut p = pos;
                let count = read_uleb(bytes, &mut p);
                for _ in 0..count {
                    let name = read_str(bytes, &mut p);
                    let _kind = bytes[p];
                    p += 1;
                    let _idx = read_uleb(bytes, &mut p);
                    exports.push(name);
                }
            }
            pos = sec_end;
        }
        (imports, exports)
    }

    #[test]
    fn prune_dead_wasm_drop_registrations_keeps_only_allocated_tags() {
        let ir = "\
define internal i64 @taut_fn_main() {\n\
entry:\n\
  call void @__taut_init_drops()\n\
  %mv_0 = call i64 @taut_rc_alloc(i64 101, i64 1)\n\
  ret i64 0\n\
}\n\
define internal i64 @taut_fn_dead_cli_helper() {\n\
entry:\n\
  %mv_dead = call i64 @taut_rc_alloc(i64 102, i64 1)\n\
  ret i64 0\n\
}\n\
define internal void @__taut_init_drops() {\n\
entry:\n\
  %dp0 = ptrtoint ptr @taut_fn___m__Live__drop to i64\n\
  call void @taut_rc_register_drop(i64 101, i64 %dp0, i64 1)\n\
  %dp1 = ptrtoint ptr @taut_fn___m__DeadFile__drop to i64\n\
  call void @taut_rc_register_drop(i64 102, i64 %dp1, i64 1)\n\
  ret void\n\
}\n";
        let pruned = prune_dead_wasm_drop_registrations(ir, &["taut_fn_main".to_string()]);
        assert!(pruned.contains("@taut_fn___m__Live__drop"), "live Drop must be kept:\n{}", pruned);
        assert!(pruned.contains("taut_rc_register_drop(i64 101,"), "live tag 101 must be kept:\n{}", pruned);
        assert!(!pruned.contains("@taut_fn___m__DeadFile__drop"), "dead Drop allocated only in unreachable fn must be pruned:\n{}", pruned);
        assert!(!pruned.contains("taut_rc_register_drop(i64 102,"), "dead tag 102 must be pruned:\n{}", pruned);
    }

    #[test]
    fn def142_ffi_export_no_duplicate_exports_and_dead_drop_pruned_in_v8() {
        if !has_llvm_wasm32_toolchain() {
            return;
        }
        let src = r#"
import std.ffi

trait Drop {
    fn drop(inout self)
}

extern "C" fn nonexistent_wasm_host_close(fd Int) Int

pub record UnusedHostHandle {
    fd Int
}

impl Drop for UnusedHostHandle {
    pub fn drop(inout self) {
        discard unsafe { nonexistent_wasm_host_close(self.fd) }
    }
}

pub record LiveGuard {
    id Int
}

impl Drop for LiveGuard {
    pub fn drop(inout self) {
        print("dropped:" ++ self.id.to_text())
    }
}

@ffi.export
pub pure fn add_export(a Int, b Int) Int {
    a + b
}

@ffi.export("custom_mul")
pub pure fn mul_inner(a Int, b Int) Int {
    a * b
}

@ffi.export
pub pure fn greet_export(name Text) Text {
    "hi:" ++ name
}

pub fn run_live_drop() Int {
    let g = LiveGuard { id = 77 }
    g.id
}

pub fn main() Int {
    add_export(20, 22) + mul_inner(2, 3) + run_live_drop()
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let out_wasm = std::env::temp_dir().join(format!(
            "taut_def142_wasm32_{}.wasm",
            std::process::id()
        ));
        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".into();
        opts.apply_verified_mir(&rep.mir);
        let art = compile_program_to_wasm32_llvm(&prog, &out_wasm, &opts).expect("compile wasm32");
        assert!(art.binary_bytes > 100);

        let bytes = fs::read(&out_wasm).expect("read wasm");
        let (imports, exports) = parse_wasm_imports_and_exports(&bytes);

        // 1. DEF-142: Strictly zero duplicate export names!
        let mut unique = std::collections::HashSet::new();
        for name in &exports {
            assert!(
                unique.insert(name.clone()),
                "DEF-142 regression: duplicate Wasm32 export `{}` in {:?}",
                name,
                exports
            );
        }
        assert!(exports.iter().any(|e| e == "add_export"), "missing add_export: {:?}", exports);
        assert!(exports.iter().any(|e| e == "custom_mul"), "missing custom_mul: {:?}", exports);
        assert!(!exports.iter().any(|e| e == "mul_inner"), "custom @ffi.export must not double-export raw name: {:?}", exports);
        assert!(exports.iter().any(|e| e == "greet_export"), "missing greet_export: {:?}", exports);
        assert!(!exports.iter().any(|e| e.starts_with("taut_fn_")), "internal taut_fn_* should not leak into exports: {:?}", exports);

        // 2. Dead `UnusedHostHandle::drop` and its `nonexistent_wasm_host_close` import must be pruned!
        assert!(
            imports.is_empty(),
            "dead Drop host `env` imports should be stripped by --gc-sections, found: {:?}",
            imports
        );

        // 3. Validate with `wasm-tools validate` if installed on the host.
        if Command::new("wasm-tools")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            let val = Command::new("wasm-tools")
                .args(["validate", out_wasm.to_str().unwrap()])
                .output()
                .expect("run wasm-tools validate");
            assert!(
                val.status.success(),
                "wasm-tools validate failed:\n{}",
                String::from_utf8_lossy(&val.stderr)
            );
        }

        // 4. Execute live in Node.js V8 with empty `{}` imports and assert `live_objects == 0`!
        if Command::new("node")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            let js = format!(
                r#"
const fs = require('fs');
const bytes = fs.readFileSync({:?});
(async () => {{
  const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});
  const ex = instance.exports;
  const sum = Number(ex.add_export(20n, 22n));
  const prod = Number(ex.custom_mul(6n, 7n));
  const m = Number(ex.main());
  const outPtr = ex.taut_wasm_stdout_ptr();
  const outLen = ex.taut_wasm_stdout_len();
  const droppedLog = Buffer.from(ex.memory.buffer, outPtr, outLen).toString('utf8');
  const msg = Buffer.from('wasm', 'utf8');
  const ptr = ex.taut_wasm_alloc_bytes(msg.length);
  new Uint8Array(ex.memory.buffer, ptr, msg.length).set(msg);
  const hIn = ex.taut_wasm_text_from_mem(ptr, msg.length);
  const hOut = ex.greet_export(hIn);
  const gp = ex.taut_wasm_text_ptr(hOut);
  const gl = ex.taut_wasm_text_len(hOut);
  const greeted = Buffer.from(ex.memory.buffer, gp, gl).toString('utf8');
  ex.taut_wasm_rc_dec(hIn);
  ex.taut_wasm_rc_dec(hOut);
  const live = Number(ex.taut_wasm_live_objects());
  console.log(JSON.stringify({{ sum, prod, m, droppedLog, greeted, live }}));
}})();
"#,
                out_wasm.to_string_lossy()
            );
            let run = Command::new("node").args(["-e", &js]).output().unwrap();
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success()
                    && stdout.contains("\"sum\":42")
                    && stdout.contains("\"prod\":42")
                    && stdout.contains("\"m\":125")
                    && stdout.contains("dropped:77")
                    && stdout.contains("\"greeted\":\"hi:wasm\"")
                    && stdout.contains("\"live\":0"),
                "DEF-142 V8 execution failed: stdout={} stderr={}",
                stdout,
                String::from_utf8_lossy(&run.stderr)
            );
        }
        let _ = fs::remove_file(&out_wasm);
    }
}
