//! Kova C11/Pure-Taut Runtime Bridge, Entry Stubs & Test Harness Builder.
//! Split from `driver.rs` (`H15`) to keep compilation orchestration and runtime shims modular.

use super::driver::{
    KovaBuildArtifact, KovaBuildOptions, find_kova_binary, host_c_compiler, kova_opt_flag,
    map_target_to_kova, unique_temp_path,
};
use super::ffi_bridge::try_compile_file_ex_in_process;
use super::kbc::encode_kir_text_to_kbc;
use super::lower::{KirEmitOptions, emit_kir_from_mir};
use sha2::{Digest, Sha256};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use taut_mir::MirProgram;

pub(crate) const KOVA_TAUT_RT_BRIDGE_EXT_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Minimal C11 runtime shims for operations requiring libc (`calloc`, `memcpy`/`memmove`,
// `strlen`, `printf`/`fprintf`/`exit`) or native 2-register C struct return ABI.
// All pure record-header state machines, bitcasts, saturating ops, raw/volatile pointer
// accesses, and thin `taut_*` thunks are emitted on-demand as pure KIR (`kir_bridge.rs`).
extern int64_t taut_bytes_new(int64_t cap);
extern int64_t taut_bytes_append(int64_t a, int64_t b);
extern int64_t taut_str_slice(int64_t s, int64_t start, int64_t end);

void* kova_taut_alloc_words(int64_t nwords) {
    if (nwords < 1) nwords = 1;
    int64_t* raw = (int64_t*)calloc((size_t)(nwords + 1), sizeof(int64_t));
    if (!raw) return NULL;
    raw[0] = 1; // MVS record uniqueness header: 1 = uniquely owned, 2 = shared/aliased
    return (void*)(raw + 1);
}

// Prefixed libc `free` shim (`DEF-75`) so `kir_bridge.rs` never emits unprefixed
// `extern fn @free(ptr<as0>)` that can collide with user `extern "C" fn free(ptr UInt64)`.
void kova_taut_libc_free(void* p) {
    free(p);
}

// Channel receive bridges unpacking `TautObj` Option into Kova's raw-word Option layout.
static void* kova_taut_unwrap_taut_option(int64_t raw_opt) {
    int64_t* box = (int64_t*)kova_taut_alloc_words(2);
    if (!box) return NULL;
    if (raw_opt != 0) {
        TautObj* o = (TautObj*)(uintptr_t)raw_opt;
        if (o->tag == 3) {
            box[0] = 1; // Option.Some
            box[1] = o->fields[0];
        } else {
            box[0] = 0; // Option.None
        }
        taut_rc_dec(raw_opt);
    }
    return (void*)box;
}

void* kova_taut_chan_recv(int64_t ch_ptr) {
    return kova_taut_unwrap_taut_option(taut_chan_recv(ch_ptr));
}

void* kova_taut_chan_try_recv(int64_t ch_ptr) {
    return kova_taut_unwrap_taut_option(taut_chan_try_recv(ch_ptr));
}

// Variable-width flat POD/enum memcpy helpers
void* kova_taut_flat_pod_set(void* obj_ptr, int64_t idx, int64_t elem_bytes, const void* val_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT POD STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    if (val_ptr && elem_bytes > 0) {
        memcpy((uint8_t*)(u->fields + 3) + (size_t)(idx * elem_bytes), val_ptr, (size_t)elem_bytes);
    }
    return (void*)u;
}

void* kova_taut_flat_enum_push(void* obj_ptr, int64_t nwords, const void* enum_ptr, const uint8_t* tag_words, int64_t tbl_len) {
    int64_t tmp[4] = {0, 0, 0, 0};
    int64_t nw_max = (nwords < 1 ? 1 : (nwords > 4 ? 4 : nwords));
    if (enum_ptr) {
        int64_t tag = ((const int64_t*)enum_ptr)[0];
        int64_t nw = (tag_words && tag >= 0 && tag < tbl_len) ? (int64_t)tag_words[tag] : 1;
        if (nw < 1) nw = 1;
        if (nw > nw_max) nw = nw_max;
        memcpy(tmp, enum_ptr, (size_t)nw * sizeof(int64_t));
    }
    return (void*)(uintptr_t)taut_flat_pod_list_push((int64_t)(uintptr_t)obj_ptr, nw_max * 8, tmp);
}

void* kova_taut_flat_enum_set(void* obj_ptr, int64_t idx, int64_t nwords, const void* enum_ptr, const uint8_t* tag_words, int64_t tbl_len) {
    int64_t tmp[4] = {0, 0, 0, 0};
    int64_t nw_max = (nwords < 1 ? 1 : (nwords > 4 ? 4 : nwords));
    if (enum_ptr) {
        int64_t tag = ((const int64_t*)enum_ptr)[0];
        int64_t nw = (tag_words && tag >= 0 && tag < tbl_len) ? (int64_t)tag_words[tag] : 1;
        if (nw < 1) nw = 1;
        if (nw > nw_max) nw = nw_max;
        memcpy(tmp, enum_ptr, (size_t)nw * sizeof(int64_t));
    }
    return kova_taut_flat_pod_set(obj_ptr, idx, nw_max * 8, tmp);
}

void* kova_taut_flat_enum_load(const void* elem_ptr, const uint8_t* tag_words, int64_t tbl_len, void* unit_pool) {
    if (!elem_ptr) return NULL;
    int64_t tag = ((const int64_t*)elem_ptr)[0];
    int64_t nw = (tag_words && tag >= 0 && tag < tbl_len) ? (int64_t)tag_words[tag] : 1;
    if (nw <= 1 && unit_pool && tag >= 0 && tag < tbl_len) {
        return (void*)((uint8_t*)unit_pool + (size_t)tag * 16 + 8);
    }
    if (nw < 1) nw = 1;
    if (nw > 4) nw = 4;
    void* box = kova_taut_alloc_words(nw);
    memcpy(box, elem_ptr, (size_t)nw * sizeof(int64_t));
    return box;
}

// Bulk memcpy/memmove `Bytes` & `Text` paths
extern int64_t taut_bytes_append_range(int64_t dst, int64_t src, int64_t start, int64_t count);

void* kova_taut_bytes_append(void* a, void* b) {
    TautObj* oa = (TautObj*)a;
    TautObj* ob = (TautObj*)b;
    if (oa && ob) {
        int64_t add_len = ob->len;
        if (add_len <= 0) return a;
        int64_t old_len = oa->len;
        int64_t new_len = old_len + add_len;
        if (oa->rc > 0 && ((uint32_t)oa->rc) == 1u && new_len <= oa->cap * 8) {
            uint8_t* dst = (uint8_t*)oa->fields;
            const uint8_t* src = (const uint8_t*)ob->fields;
            if (oa != ob) {
                memcpy(dst + old_len, src, (size_t)add_len);
            } else {
                memmove(dst + old_len, src, (size_t)add_len);
            }
            oa->len = new_len;
            return a;
        }
    }
    return (void*)(uintptr_t)taut_bytes_append((int64_t)(uintptr_t)a, (int64_t)(uintptr_t)b);
}

void* kova_taut_bytes_append_range(void* dst_p, void* src_p, int64_t start, int64_t count) {
    TautObj* od = (TautObj*)dst_p;
    TautObj* os = (TautObj*)src_p;
    if (od && os && start >= 0 && count > 0 && start <= os->len) {
        int64_t rem = os->len - start;
        int64_t add_len = count < rem ? count : rem;
        if (add_len <= 0) return dst_p;
        int64_t old_len = od->len;
        int64_t new_len = old_len + add_len;
        if (od->rc > 0 && ((uint32_t)od->rc) == 1u && new_len <= od->cap * 8) {
            uint8_t* dst = (uint8_t*)od->fields;
            const uint8_t* src = (const uint8_t*)os->fields + start;
            if (od != os) {
                memcpy(dst + old_len, src, (size_t)add_len);
            } else {
                memmove(dst + old_len, src, (size_t)add_len);
            }
            od->len = new_len;
            return dst_p;
        }
    }
    return (void*)(uintptr_t)taut_bytes_append_range(
        (int64_t)(uintptr_t)dst_p, (int64_t)(uintptr_t)src_p, start, count
    );
}

void* kova_taut_text_to_bytes(void* s) {
    TautObj* o = (TautObj*)s;
    if (!o) return (void*)(uintptr_t)taut_bytes_new(0);
    int64_t n = o->len;
    int64_t h = taut_bytes_new(n);
    TautObj* dst = (TautObj*)(uintptr_t)h;
    if (n > 0) {
        memcpy((uint8_t*)dst->fields, (const uint8_t*)o->fields, (size_t)n);
        dst->len = n;
    }
    return (void*)dst;
}

void* kova_taut_text_from_cstr(const void* cstr) {
    if (!cstr) return (void*)(uintptr_t)taut_text_new(0, 0);
    const char* p = (const char*)cstr;
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)p, (int64_t)strlen(p));
}

void* kova_taut_text_cstr_ptr(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return (void*)"";
    char* buf = (char*)malloc((size_t)o->len + 1);
    if (!buf) return (void*)"";
    if (o->len > 0) memcpy(buf, (const void*)o->fields, (size_t)o->len);
    buf[o->len] = '\0';
    return (void*)buf;
}

void* kova_taut_slice(void* obj_ptr, int64_t start, int64_t end) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    if (o->tag == 5) {
        return (void*)(uintptr_t)taut_str_slice((int64_t)(uintptr_t)obj_ptr, start, end);
    }
    if (o->tag == 10) {
        int64_t s = start < 0 ? 0 : start;
        int64_t e = end > o->len ? o->len : end;
        if (e < s) e = s;
        int64_t n = e - s;
        int64_t nb = taut_bytes_new(n);
        TautObj* dst = (TautObj*)(uintptr_t)nb;
        if (n > 0) {
            memcpy((uint8_t*)dst->fields, ((const uint8_t*)o->fields) + s, (size_t)n);
            dst->len = n;
        }
        return (void*)(uintptr_t)nb;
    }
    return (void*)(uintptr_t)taut_list_slice((int64_t)(uintptr_t)obj_ptr, start, end);
}

// Stdio / panic shims
void kova_taut_println_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) printf("%.*s\n", (int)o->len, (const char*)o->fields);
    else printf("\n");
}
void kova_taut_print_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) printf("%.*s", (int)o->len, (const char*)o->fields);
}
void kova_taut_eprintln_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) fprintf(stderr, "%.*s\n", (int)o->len, (const char*)o->fields);
    else fprintf(stderr, "\n");
}
void kova_taut_eprint_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) fprintf(stderr, "%.*s", (int)o->len, (const char*)o->fields);
}
void kova_taut_panic(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) fprintf(stderr, "TAUT PANIC: %.*s\n", (int)o->len, (const char*)o->fields);
    else fprintf(stderr, "TAUT PANIC\n");
    fflush(stderr);
    exit(101);
}
void kova_taut_println_i64(int64_t v) { printf("%lld\n", (long long)v); }
void kova_taut_print_i64(int64_t v) { printf("%lld", (long long)v); }
void kova_taut_println_f64(double v) { printf("%.6f\n", v); }
void kova_taut_println_bool(int8_t v) { printf("%s\n", v ? "true" : "false"); }
void kova_taut_print_bool(int8_t v) { printf("%s", v ? "true" : "false"); }

// Native C-ABI 2-register pair return (`c_call_ptr_pair`) returning Taut Tuple (Int, Int)
typedef struct { int64_t r0; int64_t r1; } kova_taut_pair_i64_t;
static void* kova_taut_pack_pair_tuple(kova_taut_pair_i64_t p) {
    int64_t* words = (int64_t*)kova_taut_alloc_words(2);
    words[0] = p.r0;
    words[1] = p.r1;
    return (void*)words;
}
void* kova_taut_c_call_ptr_pair_0(int64_t fp) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(void))(uintptr_t)fp)()); }
void* kova_taut_c_call_ptr_pair_1(int64_t fp, int64_t a0) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t))(uintptr_t)fp)(a0)); }
void* kova_taut_c_call_ptr_pair_2(int64_t fp, int64_t a0, int64_t a1) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t))(uintptr_t)fp)(a0, a1)); }
void* kova_taut_c_call_ptr_pair_3(int64_t fp, int64_t a0, int64_t a1, int64_t a2) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2)); }
void* kova_taut_c_call_ptr_pair_4(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3)); }
void* kova_taut_c_call_ptr_pair_5(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4)); }
void* kova_taut_c_call_ptr_pair_6(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5)); }
void* kova_taut_c_call_ptr_pair_7(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5, a6)); }
void* kova_taut_c_call_ptr_pair_8(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7) { return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5, a6, a7)); }
"#;

pub(crate) fn build_c_entry_stub(
    returns_unit: bool,
    returns_bool: bool,
    returns_float: bool,
    print_ret: bool,
    cli_mode: bool,
) -> String {
    if returns_unit {
        format!(
            "#include <stdio.h>\nextern void taut_rt_set_args(int, char**);\nextern void taut_main(void);\nint main(int argc, char** argv) {{ taut_rt_set_args(argc, argv); taut_main(); {} return 0; }}\n",
            if print_ret { "printf(\"main() => 0\\n\");" } else { "" }
        )
    } else if returns_float {
        format!(
            "#include <stdio.h>\nextern void taut_rt_set_args(int, char**);\nextern double taut_main(void);\nint main(int argc, char** argv) {{ taut_rt_set_args(argc, argv); double r = taut_main(); {} return 0; }}\n",
            if print_ret { "printf(\"main() => %.6f\\n\", r);" } else { "(void)r;" }
        )
    } else if returns_bool {
        format!(
            "#include <stdio.h>\n#include <stdint.h>\nextern void taut_rt_set_args(int, char**);\nextern int8_t taut_main(void);\nint main(int argc, char** argv) {{ taut_rt_set_args(argc, argv); int8_t r = taut_main(); {} return {}; }}\n",
            if print_ret { "printf(\"main() => %s\\n\", r ? \"true\" : \"false\");" } else { "(void)r;" },
            if cli_mode { "(int)r" } else { "0" }
        )
    } else {
        format!(
            "#include <stdio.h>\n#include <stdint.h>\nextern void taut_rt_set_args(int, char**);\nextern int64_t taut_main(void);\nint main(int argc, char** argv) {{ taut_rt_set_args(argc, argv); int64_t r = taut_main(); {} return {}; }}\n",
            if print_ret { "printf(\"main() => %lld\\n\", (long long)r);" } else { "(void)r;" },
            if cli_mode { "(int)r" } else { "0" }
        )
    }
}

fn build_c_test_harness(test_syms: &[String]) -> String {
    let mut s = String::from(
        "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n\
         #ifdef _WIN32\n#include <windows.h>\n\
         static int64_t kova_now_us(void){ LARGE_INTEGER f,c; QueryPerformanceFrequency(&f); QueryPerformanceCounter(&c); return (int64_t)(c.QuadPart*1000000LL/f.QuadPart); }\n\
         #else\n#include <time.h>\n\
         static int64_t kova_now_us(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (int64_t)ts.tv_sec*1000000LL + (int64_t)(ts.tv_nsec/1000LL); }\n\
         #endif\n",
    );
    for sym in test_syms {
        s.push_str(&format!("extern void {}(void);\n", sym));
    }
    s.push_str(
        "extern void taut_rt_set_args(int, char**);\n\
         int main(int argc, char** argv) {\n\
         \x20   taut_rt_set_args(argc, argv);\n\
         \x20   int from_idx = 0;\n\
         \x20   if (argc >= 3 && strcmp(argv[1], \"--from\") == 0) from_idx = atoi(argv[2]);\n",
    );
    for (i, sym) in test_syms.iter().enumerate() {
        s.push_str(&format!(
            "    if (from_idx <= {i}) {{\n\
             \x20       int64_t t0 = kova_now_us();\n\
             \x20       {sym}();\n\
             \x20       int64_t dt = kova_now_us() - t0;\n\
             \x20       printf(\"@@TAUT_TEST_OK {i} %lld 0 0\\n\", (long long)dt);\n\
             \x20       fflush(stdout);\n\
             \x20   }}\n"
        ));
    }
    s.push_str("    return 0;\n}\n");
    s
}

/// Compile a native AOT test-runner executable for `test_fns` via statically-linked `libkova`
/// (with full `taut_rt`, SIMD, HTTP, and `@ffi.c_src` support + crash-isolated `--from N` runner).
pub fn build_test_harness_with_kova(
    mir: &MirProgram,
    out_path: &Path,
    test_fns: &[String],
    opts: &KovaBuildOptions,
) -> Result<KovaBuildArtifact, String> {
    build_owned_test_harness_with_kova(mir.clone(), out_path, test_fns, opts.clone())
}

/// Owned variant of `build_test_harness_with_kova`: drops `MirProgram` right after KIR emission,
/// drops `kir_text` right after compact `.kbc` encoding, and uses ABI 710 `kova_compile_kbc_mem`
/// (zero temp `.kbc` file) when available so workspace/recursive `taut test --backend kova` runs
/// stay low-RSS across packages.
pub fn build_owned_test_harness_with_kova(
    mir: MirProgram,
    out_path: &Path,
    test_fns: &[String],
    mut opts: KovaBuildOptions,
) -> Result<KovaBuildArtifact, String> {
    let kova_bin = find_kova_binary().ok();
    let target = map_target_to_kova(opts.target_spec.as_deref(), out_path)?;
    let pkg_map = opts.pkg_map.take();
    let mut kir_fn_to_pkg: std::collections::BTreeMap<String, u32> = std::collections::BTreeMap::new();
    let pkg_buckets: std::collections::BTreeMap<u32, String> = if let Some(pm) = pkg_map {
        for f in &mir.functions {
            let ksym = super::types::kir_fn_symbol_name(&f.name, true, opts.meta.as_ref());
            let pid = pm.fn_packages.get(&f.name).copied().unwrap_or(0);
            kir_fn_to_pkg.insert(ksym, pid);
        }
        pm.pkg_buckets
    } else {
        std::collections::BTreeMap::new()
    };
    let t_kir = Instant::now();
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: opts.module_name.clone(),
            checked_overflow: opts.checked_overflow,
            rename_main_for_c_entry: true,
            root_fns: Some(test_fns.to_vec()),
            meta: opts.meta.clone(),
            max_tailcall_args: super::types::max_tailcall_args_for_kova_target(target.kova_name),
            debug: opts.debug_info,
            target_is_x86_64: target.kova_name.starts_with("x86_64"),
            no_runtime: opts.no_runtime,
        },
    )?;
    drop(mir);
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;
    let uses_http = kir.kir_text.contains("taut_sys_http");
    let kir_bytes = kir.kir_text.len();
    let emitted_fns_len = kir.emitted_fns.len();
    let nsw_ops = kir.nsw_ops;
    let ovf_ops = kir.ovf_ops;
    let tailcalls = kir.tailcalls;
    let test_syms: Vec<String> = test_fns
        .iter()
        .map(|n| super::types::kir_fn_symbol_name(n, false, opts.meta.as_ref()))
        .collect();
    let (meta_c_sources, meta_link_libs, meta_link_frameworks) = match opts.meta.take() {
        Some(m) => (m.c_sources, m.link_libs, m.link_frameworks),
        None => (Vec::new(), Vec::new(), Vec::new()),
    };

    let distinct_user_pkgs: usize = if kir_fn_to_pkg.is_empty() {
        1
    } else {
        kir.emitted_fns
            .iter()
            .map(|ksym| kir_fn_to_pkg.get(ksym).copied().unwrap_or(0))
            .collect::<std::collections::BTreeSet<u32>>()
            .len()
    };
    let no_split = std::env::var("TAUT_KOVA_NO_SPLIT").as_deref() == Ok("1");
    let no_cache = std::env::var("TAUT_NO_CACHE").as_deref() == Ok("1");
    let sanitize_env = std::env::var("TAUT_SANITIZE").unwrap_or_default();
    let can_split = distinct_user_pkgs >= 2 && !target.is_wasm && !no_split;
    let kir_text = kir.kir_text;
    drop(kir.emitted_fns);
    drop(kir.extern_fns);

    let t_kova = Instant::now();
    let mut cache_hits = 0usize;
    let mut cache_total = 1usize;
    let compiled_objs: Vec<(PathBuf, bool)> = if can_split {
        let kova_fp = super::driver::kova_bin_fingerprint(kova_bin.as_deref());
        match super::driver::compile_split_kir_units_to_objs(
            kir_text,
            &opts.module_name,
            &kir_fn_to_pkg,
            &pkg_buckets,
            0,
            kova_bin.as_deref(),
            &target,
            &opts.opt_level,
            false,
            opts.build_cache_dir.as_deref(),
            no_cache,
            &kova_fp,
            &sanitize_env,
        )? {
            super::driver::SplitCompileOutcome::Compiled { objs, hits, total } => {
                cache_hits = hits;
                cache_total = total;
                objs
            }
            super::driver::SplitCompileOutcome::FallbackSingle(kir_text) => {
                vec![(
                    compile_single_test_kir_to_obj(
                        kir_text,
                        &opts.module_name,
                        &opts.opt_level,
                        kova_bin.as_deref(),
                        &target,
                    )?,
                    true,
                )]
            }
        }
    } else {
        vec![(
            compile_single_test_kir_to_obj(
                kir_text,
                &opts.module_name,
                &opts.opt_level,
                kova_bin.as_deref(),
                &target,
            )?,
            true,
        )]
    };
    drop(kir_fn_to_pkg);
    drop(pkg_buckets);
    let kova_compile_ms = t_kova.elapsed().as_secs_f64() * 1000.0;

    let t_link = Instant::now();
    let (rt_objs, use_pure_taut_pal) = ensure_kova_taut_rt_bridge_objs()?;
    let http_obj = if uses_http && !use_pure_taut_pal {
        Some(ensure_kova_taut_http_bridge_obj()?)
    } else {
        None
    };
    let harness_c = unique_temp_path(&opts.module_name, "test_harness.c");
    fs::write(&harness_c, build_c_test_harness(&test_syms))
        .map_err(|e| format!("failed to write Kova test harness C: {e}"))?;

    let mut cc_cmd = Command::new(host_c_compiler());
    cc_cmd.arg("-O2");
    for (obj, _) in &compiled_objs {
        cc_cmd.arg(obj);
    }
    for robj in &rt_objs {
        cc_cmd.arg(robj);
    }
    if let Some(hobj) = &http_obj {
        cc_cmd.arg(hobj);
    }
    cc_cmd.arg(&harness_c);
    for csrc in &meta_c_sources {
        cc_cmd.arg(csrc);
    }
    for lib in &meta_link_libs {
        cc_cmd.arg(format!("-l{}", lib));
    }
    if cfg!(target_os = "macos") {
        for fw in &meta_link_frameworks {
            cc_cmd.arg("-framework").arg(fw);
        }
    }
    if uses_http && !use_pure_taut_pal && !cfg!(windows) {
        cc_cmd.arg("-lcurl");
    }
    if !cfg!(windows) {
        cc_cmd.arg("-lpthread");
        cc_cmd.arg("-lm");
        if cfg!(target_os = "linux") {
            cc_cmd.arg("-ldl");
        }
    } else {
        cc_cmd.args(["-lws2_32", "-lbcrypt"]);
    }
    if cfg!(target_os = "macos") {
        cc_cmd.arg("-Wl,-dead_strip");
    } else if !cfg!(windows) {
        cc_cmd.arg("-Wl,--gc-sections");
    }
    let status = cc_cmd
        .arg("-o")
        .arg(out_path)
        .output()
        .map_err(|e| format!("failed to invoke `{}` for Kova test harness: {e}", host_c_compiler()))?;
    let link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
    for (obj, is_tmp) in &compiled_objs {
        if *is_tmp {
            let _ = fs::remove_file(obj);
        }
    }
    let _ = fs::remove_file(&harness_c);
    if !status.status.success() {
        return Err(format!(
            "Kova test harness link failed:\n{}",
            String::from_utf8_lossy(&status.stderr)
        ));
    }

    let binary_bytes = fs::metadata(out_path).map(|m| m.len()).unwrap_or(0);
    Ok(KovaBuildArtifact {
        output_path: out_path.display().to_string(),
        target_name: target.display_name.to_string(),
        binary_bytes,
        kir_bytes,
        emitted_fns: emitted_fns_len,
        nsw_ops,
        ovf_ops,
        tailcalls,
        kir_emit_ms,
        tv_ms: 0.0,
        tv_proved: 0,
        tv_skipped: 0,
        kova_compile_ms,
        link_ms,
        cache_hit: false,
        cache_hits,
        cache_total,
    })
}

fn compile_single_test_kir_to_obj(
    kir_text: String,
    module_name: &str,
    opt_level: &str,
    kova_bin: Option<&Path>,
    target: &super::driver::KovaTarget,
) -> Result<PathBuf, String> {
    let tmp_obj = unique_temp_path(module_name, target.obj_ext);
    let comp_res: Result<(), String> = match encode_kir_text_to_kbc(&kir_text) {
        Ok(kbc_bytes) => {
            drop(kir_text);
            let mem_res = super::ffi_bridge::try_compile_kbc_mem_in_process(
                kova_bin,
                &kbc_bytes,
                target.kova_name,
                opt_level,
                false,
                None,
            );
            match mem_res {
                Some(Ok(obj_bytes)) => {
                    drop(kbc_bytes);
                    let wr = fs::write(&tmp_obj, &obj_bytes)
                        .map_err(|e| format!("failed to write in-memory test object: {e}"));
                    drop(obj_bytes);
                    wr
                }
                Some(Err(e)) => {
                    drop(kbc_bytes);
                    Err(e)
                }
                None => {
                    let wire_path = unique_temp_path(module_name, "test.kbc");
                    fs::write(&wire_path, &kbc_bytes)
                        .map_err(|e| format!("failed to write temp test KBC: {e}"))?;
                    drop(kbc_bytes);
                    let r = match try_compile_file_ex_in_process(
                        kova_bin,
                        &wire_path,
                        target.kova_name,
                        opt_level,
                        false,
                        None,
                        &tmp_obj,
                    ) {
                        Some(Ok(_)) => Ok(()),
                        Some(Err(e)) => Err(e),
                        None => {
                            let bin = match kova_bin {
                                Some(b) => b.to_path_buf(),
                                None => find_kova_binary()?,
                            };
                            let mut cmd = Command::new(&bin);
                            cmd.arg("compile")
                                .arg(&wire_path)
                                .arg(target.kova_name)
                                .arg(&tmp_obj);
                            if let Some(flag) = kova_opt_flag(opt_level) {
                                cmd.arg(flag);
                            }
                            let out = cmd
                                .output()
                                .map_err(|e| format!("failed to execute `{}`: {e}", bin.display()))?;
                            if out.status.success() {
                                Ok(())
                            } else {
                                Err(format!(
                                    "`kova compile` failed:\n{}\n{}",
                                    String::from_utf8_lossy(&out.stdout),
                                    String::from_utf8_lossy(&out.stderr)
                                ))
                            }
                        }
                    };
                    let _ = fs::remove_file(&wire_path);
                    r
                }
            }
        }
        Err(_) => {
            let wire_path = unique_temp_path(module_name, "test.kir");
            fs::write(&wire_path, &kir_text)
                .map_err(|e| format!("failed to write temp test KIR: {e}"))?;
            drop(kir_text);
            let r = match try_compile_file_ex_in_process(
                kova_bin,
                &wire_path,
                target.kova_name,
                opt_level,
                false,
                None,
                &tmp_obj,
            ) {
                Some(Ok(_)) => Ok(()),
                Some(Err(e)) => Err(e),
                None => {
                    let bin = match kova_bin {
                        Some(b) => b.to_path_buf(),
                        None => find_kova_binary()?,
                    };
                    let mut cmd = Command::new(&bin);
                    cmd.arg("compile")
                        .arg(&wire_path)
                        .arg(target.kova_name)
                        .arg(&tmp_obj);
                    if let Some(flag) = kova_opt_flag(opt_level) {
                        cmd.arg(flag);
                    }
                    let out = cmd
                        .output()
                        .map_err(|e| format!("failed to execute `{}`: {e}", bin.display()))?;
                    if out.status.success() {
                        Ok(())
                    } else {
                        Err(format!(
                            "`kova compile` failed:\n{}\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        ))
                    }
                }
            };
            let _ = fs::remove_file(&wire_path);
            r
        }
    };
    if let Err(e) = comp_res {
        let _ = fs::remove_file(&tmp_obj);
        return Err(e);
    }
    Ok(tmp_obj)
}

fn compile_cached_pure_taut_ir_obj(tag: &str, ir_src: &str) -> Result<Option<PathBuf>, String> {
    let mut h = Sha256::new();
    h.update(b"kova_pure_taut_rt_v1\0");
    h.update(tag.as_bytes());
    h.update(b"\0");
    h.update(ir_src.as_bytes());
    let dig = h.finalize();
    let hex: String = dig[..8].iter().map(|b| format!("{:02x}", b)).collect();
    let cache_obj = env::temp_dir().join(format!("kova_pure_taut_{}_{}.o", tag, hex));
    if cache_obj.is_file() {
        return Ok(Some(cache_obj));
    }
    let tmp_ll = unique_temp_path(&format!("kova_pure_{}", tag), "ll");
    let tmp_o = unique_temp_path(&format!("kova_pure_{}", tag), "o");
    fs::write(&tmp_ll, ir_src)
        .map_err(|e| format!("failed to write Pure-Taut RT IR ({}): {e}", tag))?;
    let mut cmd = Command::new("clang");
    cmd.args(["-O2", "-c", "-Wno-override-module"]);
    if !cfg!(windows) {
        cmd.args(["-fPIC", "-ffunction-sections", "-fdata-sections"]);
    }
    let out = match cmd.arg(&tmp_ll).arg("-o").arg(&tmp_o).output() {
        Ok(o) => o,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let _ = fs::remove_file(&tmp_ll);
            return Ok(None);
        }
        Err(e) => {
            let _ = fs::remove_file(&tmp_ll);
            return Err(format!("failed to invoke `clang` for Pure-Taut RT ({}): {e}", tag));
        }
    };
    let _ = fs::remove_file(&tmp_ll);
    if !out.status.success() {
        let _ = fs::remove_file(&tmp_o);
        return Err(format!(
            "compiling Pure-Taut RT IR ({}) for Kova failed:\n{}",
            tag,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let _ = fs::rename(&tmp_o, &cache_obj);
    if cache_obj.is_file() {
        Ok(Some(cache_obj))
    } else {
        Ok(Some(tmp_o))
    }
}

pub(crate) fn ensure_kova_taut_rt_bridge_objs() -> Result<(Vec<PathBuf>, bool), String> {
    let want_pure_taut = env::var("TAUT_RT_LEGACY_C_PAL").as_deref() != Ok("1");
    let mut pure_objs: Vec<PathBuf> = Vec::new();
    let mut use_pure_taut = false;
    if want_pure_taut {
        let pal_pair: (&str, &str) = if cfg!(target_os = "macos") {
            ("pal_darwin", taut_rt_src::RT_PAL_DARWIN_LLVM_IR_SRC)
        } else if cfg!(windows) {
            ("pal_windows", taut_rt_src::RT_PAL_WINDOWS_LLVM_IR_SRC)
        } else {
            ("pal_linux", taut_rt_src::RT_PAL_LINUX_LLVM_IR_SRC)
        };
        if let Some(core_o) =
            compile_cached_pure_taut_ir_obj("core_abi", taut_rt_src::RT_CORE_ABI_LLVM_IR_SRC)?
        {
            if let Some(sync_o) =
                compile_cached_pure_taut_ir_obj("sync_abi", taut_rt_src::RT_SYNC_ABI_LLVM_IR_SRC)?
            {
                if let Some(pal_o) = compile_cached_pure_taut_ir_obj(pal_pair.0, pal_pair.1)? {
                    pure_objs.push(core_o);
                    pure_objs.push(sync_o);
                    pure_objs.push(pal_o);
                    use_pure_taut = true;
                }
            }
        }
    }

    let base_rt = taut_rt_src::taut_aot_runtime_c();
    let sys_core = taut_rt_src::taut_aot_systems_core_c();
    let sync_c = taut_rt_src::SYNC_C_SRC;
    let net_c = taut_rt_src::NET_C_SRC;
    let os_c = taut_rt_src::OS_C_SRC;
    let simd_c = taut_rt_src::SIMD_RT_C_SRC;
    let cov_c = taut_rt_src::COV_C_SRC;

    let mut bh = Sha256::new();
    bh.update(b"kova_taut_perceus_bridge_v15\0");
    bh.update(if use_pure_taut { b"pure\0" } else { b"legc\0" });
    bh.update(base_rt.as_bytes());
    bh.update(sys_core.as_bytes());
    bh.update(sync_c.as_bytes());
    bh.update(net_c.as_bytes());
    bh.update(os_c.as_bytes());
    bh.update(simd_c.as_bytes());
    bh.update(cov_c.as_bytes());
    bh.update(KOVA_TAUT_RT_BRIDGE_EXT_C.as_bytes());
    let bdig = bh.finalize();
    let btag: String = bdig[..8].iter().map(|b| format!("{:02x}", b)).collect();
    let cache_obj = env::temp_dir().join(format!("kova_taut_perceus_bridge_v15_{}.o", btag));
    if !cache_obj.is_file() {
        let tmp_c = unique_temp_path("kova_rt_bridge", "c");
        let tmp_o = unique_temp_path("kova_rt_bridge", "o");
        let mut full_c = String::with_capacity(
            base_rt.len()
                + sys_core.len()
                + sync_c.len()
                + net_c.len()
                + os_c.len()
                + simd_c.len()
                + cov_c.len()
                + KOVA_TAUT_RT_BRIDGE_EXT_C.len()
                + 512,
        );
        if use_pure_taut {
            full_c.push_str(
                "#define TAUT_RT_PURE_TAUT_CORE 1\n#define TAUT_RT_PURE_TAUT_SYNC 1\n#define TAUT_RT_PURE_TAUT_PAL 1\n",
            );
        }
        full_c.push_str("#define TAUT_THREAD_SAFE 1\n#define TAUT_USE_SYNC 1\n");
        full_c.push_str(base_rt);
        full_c.push_str("\n#undef TAUT_PORTABLE_CORE_INCLUDED\n");
        full_c.push_str(sys_core);
        full_c.push_str(sync_c);
        full_c.push_str(net_c);
        full_c.push_str(os_c);
        full_c.push_str(simd_c);
        full_c.push_str(cov_c);
        full_c.push_str(KOVA_TAUT_RT_BRIDGE_EXT_C);
        fs::write(&tmp_c, full_c).map_err(|e| format!("failed to write Kova RT bridge C: {e}"))?;
        let mut cc_cmd = Command::new(host_c_compiler());
        cc_cmd.args(["-O2", "-c", "-Wno-unused-function", "-Wno-unused-parameter"]);
        if !cfg!(windows) {
            cc_cmd.args(["-fPIC", "-ffunction-sections", "-fdata-sections"]);
        }
        let out = cc_cmd
            .arg(&tmp_c)
            .arg("-o")
            .arg(&tmp_o)
            .output()
            .map_err(|e| format!("failed to compile Kova Perceus RT bridge: {e}"))?;
        let _ = fs::remove_file(&tmp_c);
        if !out.status.success() {
            let _ = fs::remove_file(&tmp_o);
            return Err(format!(
                "compiling Kova Perceus RT bridge failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        let _ = fs::rename(&tmp_o, &cache_obj);
        if !cache_obj.is_file() {
            let mut objs = vec![tmp_o];
            objs.extend(pure_objs);
            return Ok((objs, use_pure_taut));
        }
    }
    let mut objs = vec![cache_obj];
    objs.extend(pure_objs);
    Ok((objs, use_pure_taut))
}

pub(crate) fn ensure_kova_taut_http_bridge_obj() -> Result<PathBuf, String> {
    let cache_obj = env::temp_dir().join("kova_taut_http_bridge_v9.o");
    if cache_obj.is_file() {
        return Ok(cache_obj);
    }
    let tmp_c = unique_temp_path("kova_http_bridge", "c");
    let tmp_o = unique_temp_path("kova_http_bridge", "o");
    let mut full_c = String::with_capacity(taut_rt_src::HTTP_C_SRC.len() + 1024);
    full_c.push_str(
        "#ifdef _WIN32\n#ifndef _CRT_SECURE_NO_WARNINGS\n#define _CRT_SECURE_NO_WARNINGS\n#endif\n#include <windows.h>\n#endif\n\
         #ifndef _POSIX_C_SOURCE\n#define _POSIX_C_SOURCE 200809L\n#endif\n\
         #include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\
         typedef struct { int64_t rc; int64_t tag; int64_t len; int64_t cap; uint64_t rc_mask; int64_t fields[]; } TautObj;\n\
         extern int64_t taut_text_new(int64_t ptr, int64_t len);\n\
         extern int64_t taut_bytes_new(int64_t cap);\n\
         extern int64_t taut_bytes_push(int64_t h, int64_t b);\n\
         extern void taut_rc_dec(int64_t h);\n\
         extern void taut_sched_enter_blocking(void);\n\
         extern void taut_sched_exit_blocking(void);\n\
         #define TAUT_ENTER_BLOCKING() taut_sched_enter_blocking()\n\
         #define TAUT_EXIT_BLOCKING() taut_sched_exit_blocking()\n",
    );
    full_c.push_str(taut_rt_src::HTTP_C_SRC);
    fs::write(&tmp_c, full_c).map_err(|e| format!("failed to write Kova HTTP bridge C: {e}"))?;
    let mut cc_cmd = Command::new(host_c_compiler());
    cc_cmd.args(["-O2", "-c", "-Wno-unused-function", "-Wno-unused-parameter"]);
    if !cfg!(windows) {
        cc_cmd.args(["-fPIC", "-ffunction-sections", "-fdata-sections"]);
    }
    let out = cc_cmd
        .arg(&tmp_c)
        .arg("-o")
        .arg(&tmp_o)
        .output()
        .map_err(|e| format!("failed to compile Kova HTTP RT bridge: {e}"))?;
    let _ = fs::remove_file(&tmp_c);
    if !out.status.success() {
        let _ = fs::remove_file(&tmp_o);
        return Err(format!(
            "compiling Kova HTTP RT bridge failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let _ = fs::rename(&tmp_o, &cache_obj);
    if cache_obj.is_file() {
        Ok(cache_obj)
    } else {
        Ok(tmp_o)
    }
}
