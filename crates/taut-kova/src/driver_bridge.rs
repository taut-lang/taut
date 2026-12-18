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
use std::collections::{BTreeSet, HashMap};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, OnceLock};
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
    size_t bytes = (size_t)(nwords + 1) * sizeof(int64_t);
    int64_t* raw = (int64_t*)taut_slab_calloc(bytes);
    if (!raw) return NULL;
    raw[0] = 1; // MVS record uniqueness header: 1 = uniquely owned, 2 = shared/aliased
    return (void*)(raw + 1);
}

// Prefixed libc/slab `free` shim (`DEF-75`) so `kir_bridge.rs` never emits unprefixed
// `extern fn @free(ptr<as0>)` that can collide with user `extern "C" fn free(ptr UInt64)`.
void kova_taut_libc_free(void* p) {
    taut_slab_free(p);
}

int64_t kova_taut_rt_total_allocs(void) {
    return taut_total_allocs();
}

int64_t kova_taut_rt_live_objects(void) {
    return taut_total_live();
}

#ifdef TAUT_USE_SYNC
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
#endif

// Decrement a `TautObj` RC unless the caller exclusively holds the final reference
// (`rc32 <= 1`). Returns 1 iff caller exclusively owns the final ref (with acquire fence on
// shared MT objects so caller can safely drain custom elements before calling `taut_rc_dec`);
// returns 0 otherwise. Uses biased-RC fast path in MT mode and pure non-atomic ops in ST mode.
int64_t kova_taut_rc_dec_unless_last(void* p) {
    if (!p) return 0;
    TautObj* obj = (TautObj*)p;
#ifdef TAUT_THREAD_SAFE
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (TAUT_LIKELY(r > 0 && ((uint32_t)((uint64_t)r >> 32)) == taut_tls_owner_tid)) {
        if (((uint32_t)r) <= 1u) return 1;
        TAUT_ATOMIC_STORE64_RLX(&obj->rc, r - 1);
        return 0;
    }
    r = TAUT_ATOMIC_LOAD64(&obj->rc);
    for (;;) {
        if (r <= 0) return 0;
        if (((uint32_t)r) <= 1u) {
#ifndef _MSC_VER
            __atomic_thread_fence(__ATOMIC_ACQUIRE);
#endif
            return 1;
        }
        int64_t next = r - 1;
        if (TAUT_ATOMIC_CAS64_REL(&obj->rc, &r, next)) return 0;
    }
#else
    int64_t r = obj->rc;
    if (r <= 0) return 0;
    if (((uint32_t)r) <= 1u) return 1;
    obj->rc = r - 1;
    return 0;
#endif
}

#ifdef TAUT_USE_SYNC
// Pop one unread raw message payload from a channel during last-ref teardown without allocating
// a Kova Option wrapper. Returns 1 and writes `*out_val` if an item was popped, or 0 if empty.
int64_t kova_taut_chan_drain_next(void* ch_ptr, int64_t* out_val) {
    if (!ch_ptr) return 0;
    int64_t raw_opt = taut_chan_try_recv((int64_t)(uintptr_t)ch_ptr);
    if (raw_opt == 0) return 0;
    TautObj* o = (TautObj*)(uintptr_t)raw_opt;
    int has = (o->tag == 3);
    if (has && out_val) *out_val = o->fields[0];
    taut_rc_dec(raw_opt);
    return has ? 1 : 0;
}
#endif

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
         extern int64_t kova_taut_rt_total_allocs(void);\n\
         extern int64_t kova_taut_rt_live_objects(void);\n\
         int main(int argc, char** argv) {\n\
         \x20   taut_rt_set_args(argc, argv);\n\
         \x20   int from_idx = 0;\n\
         \x20   if (argc >= 3 && strcmp(argv[1], \"--from\") == 0) from_idx = atoi(argv[2]);\n",
    );
    for (i, sym) in test_syms.iter().enumerate() {
        s.push_str(&format!(
            "    if (from_idx <= {i}) {{\n\
             \x20       int64_t live0 = kova_taut_rt_live_objects();\n\
             \x20       int64_t alloc0 = kova_taut_rt_total_allocs();\n\
             \x20       int64_t t0 = kova_now_us();\n\
             \x20       {sym}();\n\
             \x20       int64_t dt = kova_now_us() - t0;\n\
             \x20       if (dt < 0) dt = 0;\n\
             \x20       int64_t alloc_delta = kova_taut_rt_total_allocs() - alloc0;\n\
             \x20       int64_t live_delta = kova_taut_rt_live_objects() - live0;\n\
             \x20       printf(\"@@TAUT_TEST_OK {i} %lld %lld %lld\\n\", (long long)dt, (long long)alloc_delta, (long long)live_delta);\n\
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
    let (kir_fn_to_pkg, pkg_buckets) = if let Some(pm) = pkg_map {
        super::split::populate_kir_fn_to_pkg_from_mir(&mir, pm, true, opts.meta.as_ref())
    } else {
        (std::collections::BTreeMap::new(), std::collections::BTreeMap::new())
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
            target_is_wasm32: target.kova_name == "wasm32",
            no_runtime: opts.no_runtime,
            lib_export_mode: false,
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
        tv_recognized: 0,
        tv_proved: 0,
        tv_skipped: 0,
        tv_skip_breakdown: Default::default(),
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

/// Fail-closed runtime link profile for Kova native builds (`M5.3e`).
///
/// Only verified single-threaded standalone executables with strictly allowlisted external
/// symbols opt into `CoreSingleThread` or `PalSingleThread` (eliminating `SyncAbi` cold
/// compiles, TLS `_tlv_get_addr` lookups, and atomic RMWs in `taut_rc_inc`/`taut_rc_dec`).
/// Any concurrency primitive, C source, library target, HTTP usage, or unrecognized `extern "C"`
/// symbol fails closed to `FullMultiThread`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum KovaRtProfile {
    CoreSingleThread,
    PalSingleThread,
    FullMultiThread,
}

impl KovaRtProfile {
    pub(crate) fn is_thread_safe(self) -> bool {
        matches!(self, Self::FullMultiThread)
    }

    pub(crate) fn pure_rt_units(self) -> &'static [crate::rt_compile::KovaPureRtUnit] {
        use crate::rt_compile::KovaPureRtUnit;
        match self {
            Self::CoreSingleThread => &[KovaPureRtUnit::CoreAbi],
            Self::PalSingleThread => &[KovaPureRtUnit::CoreAbi, KovaPureRtUnit::PalHost],
            Self::FullMultiThread => &[
                KovaPureRtUnit::CoreAbi,
                KovaPureRtUnit::SyncAbi,
                KovaPureRtUnit::PalHost,
            ],
        }
    }

    /// Cache bucket tag for the C bridge object. In Pure-Taut mode, `CoreSingleThread` and
    /// `PalSingleThread` compile the exact same C bridge source and share one cached `.o`!
    fn bridge_bucket_tag(self, use_pure_taut: bool) -> &'static str {
        if use_pure_taut {
            match self {
                Self::CoreSingleThread | Self::PalSingleThread => "st_pure",
                Self::FullMultiThread => "mt_pure",
            }
        } else {
            match self {
                Self::CoreSingleThread => "core_st_legc",
                Self::PalSingleThread => "pal_st_legc",
                Self::FullMultiThread => "full_mt_legc",
            }
        }
    }
}

fn is_concurrency_or_hazard_symbol(sym: &str) -> bool {
    const HAZARD_PREFIXES: &[&str] = &[
        "taut_thread_",
        "taut_sched_",
        "taut_chan_",
        "taut_mutex_",
        "taut_condvar_",
        "taut_atomic_",
        "taut_raw_atomic_",
        "taut_os_mu_",
        "taut_os_cv_",
        "taut_os_spawn_",
        "taut_os_thread_",
        "taut_os_yield_",
        "taut_os_sleep_",
        "taut_os_deadline_",
        "taut_async_",
        "taut_blocking_",
        "taut_net_dns_async_",
        "taut_reactor_",
        "taut_sys_http_",
        "kova_taut_chan_",
        "kova_taut_c_call_",
        "pthread_",
    ];
    if HAZARD_PREFIXES.iter().any(|p| sym.starts_with(p)) {
        return true;
    }
    taut_rt_src::RT_SYNC_ABI_EXPORTS.contains(&sym)
}

fn is_core_bridge_c_symbol(sym: &str) -> bool {
    matches!(
        sym,
        "taut_rc_inc"
            | "taut_rc_dec"
            | "taut_rc_alloc_raw_abi"
            | "taut_rc_is_unique_abi"
            | "taut_slab_is_slab_ptr_abi"
            | "taut_slab_os_pages_live_abi"
            | "taut_rt_live_sub_abi"
            | "taut_arena_state_ptr_abi"
            | "taut_alloc_aligned64_abi"
            | "taut_drops_lock_abi"
            | "taut_drops_unlock_abi"
            | "taut_weak_lock_abi"
            | "taut_weak_unlock_abi"
            | "taut_rt_stderr_abi"
            | "taut_rt_trace_buf_abi"
            | "taut_float_fmt_large_abi"
            | "taut_ct_barrier_int"
            | "taut_cov_hit"
            | "taut_cov_reset"
            | "taut_cov_max_site"
            | "taut_cov_get"
            | "kova_taut_alloc_words"
            | "kova_taut_libc_free"
            | "kova_taut_rt_total_allocs"
            | "kova_taut_rt_live_objects"
            | "kova_taut_rc_dec_unless_last"
            | "kova_taut_flat_pod_set"
            | "kova_taut_flat_enum_push"
            | "kova_taut_flat_enum_set"
            | "kova_taut_flat_enum_load"
            | "kova_taut_bytes_append"
            | "kova_taut_bytes_append_range"
            | "kova_taut_text_to_bytes"
            | "kova_taut_text_from_cstr"
            | "kova_taut_text_cstr_ptr"
            | "kova_taut_slice"
            | "kova_taut_println_text"
            | "kova_taut_print_text"
            | "kova_taut_eprintln_text"
            | "kova_taut_eprint_text"
            | "kova_taut_panic"
            | "kova_taut_println_i64"
            | "kova_taut_print_i64"
            | "kova_taut_println_f64"
            | "kova_taut_println_bool"
            | "kova_taut_print_bool"
    )
}

fn is_pure_libc_or_libm_symbol(sym: &str) -> bool {
    matches!(
        sym,
        "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "strlen"
            | "strcmp"
            | "strncmp"
            | "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "abort"
            | "exit"
            | "puts"
            | "printf"
            | "fprintf"
            | "fflush"
            | "snprintf"
            | "strtod"
            | "strtof"
            | "strtoll"
            | "sin"
            | "cos"
            | "tan"
            | "asin"
            | "acos"
            | "atan"
            | "atan2"
            | "sinh"
            | "cosh"
            | "tanh"
            | "exp"
            | "exp2"
            | "log"
            | "log2"
            | "log10"
            | "pow"
            | "sqrt"
            | "cbrt"
            | "hypot"
            | "floor"
            | "ceil"
            | "round"
            | "trunc"
            | "fabs"
            | "fmod"
            | "fma"
            | "sinf"
            | "cosf"
            | "tanf"
            | "expf"
            | "logf"
            | "powf"
            | "sqrtf"
            | "floorf"
            | "ceilf"
            | "roundf"
            | "truncf"
            | "fabsf"
            | "fmodf"
            | "fmaf"
    )
}

/// Fail-closed runtime profile selector using an explicit symbol allowlist.
pub(crate) fn select_kova_rt_profile(
    wants_exec: bool,
    has_c_sources: bool,
    uses_http: bool,
    module_uses_concurrency: bool,
    debug_info: bool,
    extern_fns: &BTreeSet<String>,
) -> KovaRtProfile {
    let force_mt = env::var("TAUT_RT_FORCE_MT").as_deref() == Ok("1");
    select_kova_rt_profile_with_force(
        wants_exec,
        has_c_sources,
        uses_http,
        module_uses_concurrency,
        debug_info,
        force_mt,
        extern_fns,
    )
}

pub(crate) fn select_kova_rt_profile_with_force(
    wants_exec: bool,
    has_c_sources: bool,
    uses_http: bool,
    module_uses_concurrency: bool,
    debug_info: bool,
    force_mt: bool,
    extern_fns: &BTreeSet<String>,
) -> KovaRtProfile {
    if force_mt
        || !wants_exec
        || has_c_sources
        || uses_http
        || module_uses_concurrency
        || debug_info
    {
        return KovaRtProfile::FullMultiThread;
    }

    let mut needs_pal = false;
    for sym in extern_fns {
        let s = sym.as_str();
        if is_concurrency_or_hazard_symbol(s) {
            return KovaRtProfile::FullMultiThread;
        }
        if s.starts_with("kova_rt_")
            || is_core_bridge_c_symbol(s)
            || is_pure_libc_or_libm_symbol(s)
            || taut_rt_src::RT_CORE_ABI_EXPORTS.contains(&s)
        {
            continue;
        }
        if taut_rt_src::RT_PAL_EXPORTS.contains(&s) {
            needs_pal = true;
            continue;
        }
        // Any unrecognized `extern "C"` symbol fails closed to `FullMultiThread`.
        return KovaRtProfile::FullMultiThread;
    }

    if needs_pal {
        KovaRtProfile::PalSingleThread
    } else {
        KovaRtProfile::CoreSingleThread
    }
}

fn host_cc_fingerprint() -> String {
    static CACHED: OnceLock<String> = OnceLock::new();
    CACHED
        .get_or_init(|| {
            let cc = host_c_compiler();
            let resolved = if let Ok(path_var) = env::var("PATH") {
                let exe_name = if cfg!(windows) && !cc.ends_with(".exe") {
                    format!("{cc}.exe")
                } else {
                    cc.to_string()
                };
                env::split_paths(&path_var)
                    .map(|d| d.join(&exe_name))
                    .find(|p| p.is_file())
            } else {
                None
            };
            if let Some(p) = resolved {
                let canon = fs::canonicalize(&p).unwrap_or(p);
                if let Ok(m) = fs::metadata(&canon) {
                    let (secs, nanos) = m
                        .modified()
                        .ok()
                        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                        .map(|d| (d.as_secs(), d.subsec_nanos()))
                        .unwrap_or((0, 0));
                    return format!("{}:{}:{}.{}", canon.display(), m.len(), secs, nanos);
                }
            }
            format!("cc:{cc}")
        })
        .clone()
}

fn bridge_cc_flags() -> &'static [&'static str] {
    if cfg!(target_os = "macos") {
        // `-O3 -mno-outline` eliminates Apple Clang's machine-outliner trampoline overhead
        // (`bl _OUTLINED_FUNCTION_*`) in hot Perceus RC paths (`taut_rc_inc`/`taut_rc_dec`).
        &[
            "-O3",
            "-mno-outline",
            "-c",
            "-Wno-unused-function",
            "-Wno-unused-parameter",
            "-fPIC",
            "-ffunction-sections",
            "-fdata-sections",
        ]
    } else if cfg!(windows) {
        &["-O3", "-c", "-Wno-unused-function", "-Wno-unused-parameter"]
    } else {
        &[
            "-O3",
            "-c",
            "-Wno-unused-function",
            "-Wno-unused-parameter",
            "-fPIC",
            "-ffunction-sections",
            "-fdata-sections",
        ]
    }
}

fn assemble_rt_bridge_c_source(profile: KovaRtProfile, use_pure_taut: bool) -> String {
    let base_rt = taut_rt_src::taut_aot_runtime_c();
    let sys_core = taut_rt_src::taut_aot_systems_core_c();
    let sync_c = taut_rt_src::SYNC_C_SRC;
    let net_c = taut_rt_src::NET_C_SRC;
    let os_c = taut_rt_src::OS_C_SRC;
    let simd_c = taut_rt_src::SIMD_RT_C_SRC;
    let cov_c = taut_rt_src::COV_C_SRC;

    let include_pal_c = !use_pure_taut && !matches!(profile, KovaRtProfile::CoreSingleThread);
    let include_sync_c = profile.is_thread_safe();
    let mut full_c = String::with_capacity(
        base_rt.len()
            + simd_c.len()
            + cov_c.len()
            + KOVA_TAUT_RT_BRIDGE_EXT_C.len()
            + if include_pal_c {
                sys_core.len() + net_c.len() + os_c.len()
            } else {
                0
            }
            + if include_sync_c { sync_c.len() } else { 0 }
            + 512,
    );
    if use_pure_taut {
        full_c.push_str("#define TAUT_RT_PURE_TAUT_CORE 1\n#define TAUT_RT_PURE_TAUT_PAL 1\n");
        if include_sync_c {
            full_c.push_str("#define TAUT_RT_PURE_TAUT_SYNC 1\n");
        }
    }
    if include_sync_c {
        full_c.push_str("#define TAUT_THREAD_SAFE 1\n#define TAUT_USE_SYNC 1\n");
    } else {
        // Match Kova's inline `rc == 0x00000001_00000001` (`4294967297`) fast-path uniqueness
        // check with zero TLS/atomics in single-threaded executables.
        full_c.push_str("#define TAUT_ST_RC_INIT 0x0000000100000001LL\n");
    }
    full_c.push_str(base_rt);
    if include_pal_c || include_sync_c {
        full_c.push_str("\n#undef TAUT_PORTABLE_CORE_INCLUDED\n");
    }
    if include_pal_c {
        full_c.push_str(sys_core);
    }
    if include_sync_c {
        full_c.push_str(sync_c);
    }
    if include_pal_c {
        full_c.push_str(net_c);
        full_c.push_str(os_c);
    }
    full_c.push_str(simd_c);
    full_c.push_str(cov_c);
    full_c.push_str(KOVA_TAUT_RT_BRIDGE_EXT_C);
    full_c
}

pub(crate) fn kova_rt_sources_digest() -> &'static str {
    static DIGEST: OnceLock<String> = OnceLock::new();
    DIGEST
        .get_or_init(|| {
            let mut h = Sha256::new();
            h.update(b"kova-rt-sources-v1-l1-slab\0");
            h.update(taut_rt_src::taut_aot_runtime_c().as_bytes());
            h.update(b"\0");
            h.update(KOVA_TAUT_RT_BRIDGE_EXT_C.as_bytes());
            h.update(b"\0");
            h.update(taut_rt_src::SYNC_C_SRC.as_bytes());
            h.update(b"\0");
            for b in taut_rt_src::pure_taut_rt_all_source_bytes() {
                h.update(b);
                h.update(b"\0");
            }
            let dig = h.finalize();
            dig.iter().take(16).map(|b| format!("{:02x}", b)).collect()
        })
        .as_str()
}

fn compute_rt_bridge_cache_digest(
    bucket_tag: &str,
    target_arch: &str,
    target_os: &str,
    cc_fp: &str,
    cc_flags: &[&str],
    c_source: &str,
) -> String {
    let mut bh = Sha256::new();
    bh.update(b"kova_taut_perceus_bridge_v20_l1_slab\0");
    bh.update(bucket_tag.as_bytes());
    bh.update(b"\0");
    bh.update(target_arch.as_bytes());
    bh.update(b"\0");
    bh.update(target_os.as_bytes());
    bh.update(b"\0");
    bh.update(cc_fp.as_bytes());
    bh.update(b"\0");
    for f in cc_flags {
        bh.update(f.as_bytes());
        bh.update(b"\0");
    }
    bh.update(c_source.as_bytes());
    let dig = bh.finalize();
    dig.iter().map(|b| format!("{:02x}", b)).collect()
}

fn compute_http_bridge_cache_digest(
    target_arch: &str,
    target_os: &str,
    cc_fp: &str,
    cc_flags: &[&str],
    c_source: &str,
) -> String {
    let mut bh = Sha256::new();
    bh.update(b"kova_taut_http_bridge_v10_m53e\0");
    bh.update(target_arch.as_bytes());
    bh.update(b"\0");
    bh.update(target_os.as_bytes());
    bh.update(b"\0");
    bh.update(cc_fp.as_bytes());
    bh.update(b"\0");
    for f in cc_flags {
        bh.update(f.as_bytes());
        bh.update(b"\0");
    }
    bh.update(c_source.as_bytes());
    let dig = bh.finalize();
    dig.iter().map(|b| format!("{:02x}", b)).collect()
}

fn unique_cache_tmp_obj(cache_dir: &Path, stem: &str) -> PathBuf {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    cache_dir.join(format!(".tmp_{}_{}_{}.o", stem, std::process::id(), n))
}

pub(crate) fn ensure_kova_taut_rt_bridge_objs() -> Result<(Vec<PathBuf>, bool), String> {
    ensure_kova_taut_rt_bridge_objs_for_profile(KovaRtProfile::FullMultiThread)
}

pub(crate) fn ensure_kova_taut_rt_bridge_objs_for_profile(
    profile: KovaRtProfile,
) -> Result<(Vec<PathBuf>, bool), String> {
    let want_pure_taut = env::var("TAUT_RT_LEGACY_C_PAL").as_deref() != Ok("1");
    let mut pure_objs: Vec<PathBuf> = Vec::new();
    let mut use_pure_taut = false;
    if want_pure_taut {
        if let Some(objs) =
            crate::rt_compile::ensure_kova_pure_taut_rt_objs_for_units(profile.pure_rt_units())?
        {
            pure_objs = objs;
            use_pure_taut = true;
        }
    }

    let bucket_tag = profile.bridge_bucket_tag(use_pure_taut);
    let cache_dir = crate::rt_compile::kova_rt_cache_dir();
    let cc_fp = host_cc_fingerprint();
    let cc_flags = bridge_cc_flags();

    static INPROC_BRIDGE_CACHE: OnceLock<Mutex<HashMap<(PathBuf, &'static str, String), PathBuf>>> =
        OnceLock::new();
    let mem_cache = INPROC_BRIDGE_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let mem_key = (cache_dir.clone(), bucket_tag, cc_fp.clone());
    if let Some(hit) = mem_cache
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&mem_key)
        .cloned()
        && hit.is_file()
    {
        let mut objs = vec![hit];
        objs.extend(pure_objs);
        return Ok((objs, use_pure_taut));
    }

    let full_c = assemble_rt_bridge_c_source(profile, use_pure_taut);
    let digest = compute_rt_bridge_cache_digest(
        bucket_tag,
        env::consts::ARCH,
        env::consts::OS,
        &cc_fp,
        cc_flags,
        &full_c,
    );
    let cache_obj = cache_dir.join(format!(
        "kova_bridge_{}_{}_{}__{}.o",
        bucket_tag,
        env::consts::ARCH,
        env::consts::OS,
        &digest[..20]
    ));

    if cache_obj.is_file() {
        taut_syntax::cache::touch_if_stale(&cache_obj);
        mem_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(mem_key, cache_obj.clone());
        let mut objs = vec![cache_obj];
        objs.extend(pure_objs);
        return Ok((objs, use_pure_taut));
    }

    let tmp_c = unique_temp_path("kova_rt_bridge", "c");
    let tmp_o = unique_cache_tmp_obj(&cache_dir, "kova_rt_bridge");
    fs::write(&tmp_c, &full_c).map_err(|e| format!("failed to write Kova RT bridge C: {e}"))?;
    let mut cc_cmd = Command::new(host_c_compiler());
    cc_cmd.args(cc_flags);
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
    let final_obj = if fs::rename(&tmp_o, &cache_obj).is_ok() || cache_obj.is_file() {
        let _ = fs::remove_file(&tmp_o);
        cache_obj
    } else {
        tmp_o
    };
    mem_cache
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(mem_key, final_obj.clone());
    let mut objs = vec![final_obj];
    objs.extend(pure_objs);
    Ok((objs, use_pure_taut))
}

fn assemble_http_bridge_c_source() -> String {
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
    full_c
}

pub(crate) fn ensure_kova_taut_http_bridge_obj() -> Result<PathBuf, String> {
    let cache_dir = crate::rt_compile::kova_rt_cache_dir();
    let cc_fp = host_cc_fingerprint();
    let cc_flags = bridge_cc_flags();
    let full_c = assemble_http_bridge_c_source();
    let digest = compute_http_bridge_cache_digest(
        env::consts::ARCH,
        env::consts::OS,
        &cc_fp,
        cc_flags,
        &full_c,
    );
    let cache_obj = cache_dir.join(format!(
        "kova_http_bridge_{}_{}__{}.o",
        env::consts::ARCH,
        env::consts::OS,
        &digest[..20]
    ));
    if cache_obj.is_file() {
        taut_syntax::cache::touch_if_stale(&cache_obj);
        return Ok(cache_obj);
    }
    let tmp_c = unique_temp_path("kova_http_bridge", "c");
    let tmp_o = unique_cache_tmp_obj(&cache_dir, "kova_http_bridge");
    fs::write(&tmp_c, &full_c).map_err(|e| format!("failed to write Kova HTTP bridge C: {e}"))?;
    let mut cc_cmd = Command::new(host_c_compiler());
    cc_cmd.args(cc_flags);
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
    if fs::rename(&tmp_o, &cache_obj).is_ok() || cache_obj.is_file() {
        let _ = fs::remove_file(&tmp_o);
        Ok(cache_obj)
    } else {
        Ok(tmp_o)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn syms(list: &[&str]) -> BTreeSet<String> {
        list.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn m53e_rt_profile_selects_core_st_and_pal_st_for_allowlisted_st_programs() {
        let core_syms = syms(&[
            "taut_rc_alloc",
            "taut_rc_inc",
            "taut_rc_dec",
            "taut_list_push",
            "taut_text_new",
            "kova_taut_println_i64",
            "kova_taut_rc_dec_unless_last",
            "memcpy",
            "malloc",
        ]);
        assert_eq!(
            select_kova_rt_profile_with_force(true, false, false, false, false, false, &core_syms),
            KovaRtProfile::CoreSingleThread
        );

        let mut pal_syms = core_syms.clone();
        pal_syms.insert("taut_sys_read_file".to_string());
        pal_syms.insert("taut_sys_args".to_string());
        pal_syms.insert("taut_time_now_ns".to_string());
        assert_eq!(
            select_kova_rt_profile_with_force(true, false, false, false, false, false, &pal_syms),
            KovaRtProfile::PalSingleThread
        );
    }

    #[test]
    fn m53e_rt_profile_fails_closed_to_full_mt_on_concurrency_ffi_or_overrides() {
        let core_syms = syms(&["taut_rc_alloc", "taut_rc_dec"]);
        // Global fail-closed overrides
        assert_eq!(
            select_kova_rt_profile_with_force(false, false, false, false, false, false, &core_syms),
            KovaRtProfile::FullMultiThread,
            "non-executable targets (static/shared lib) must fail closed to FullMultiThread"
        );
        assert_eq!(
            select_kova_rt_profile_with_force(true, true, false, false, false, false, &core_syms),
            KovaRtProfile::FullMultiThread,
            "extra C sources must fail closed to FullMultiThread"
        );
        assert_eq!(
            select_kova_rt_profile_with_force(true, false, true, false, false, false, &core_syms),
            KovaRtProfile::FullMultiThread,
            "HTTP usage must fail closed to FullMultiThread"
        );
        assert_eq!(
            select_kova_rt_profile_with_force(true, false, false, true, false, false, &core_syms),
            KovaRtProfile::FullMultiThread,
            "module_uses_concurrency must fail closed to FullMultiThread"
        );
        assert_eq!(
            select_kova_rt_profile_with_force(true, false, false, false, true, false, &core_syms),
            KovaRtProfile::FullMultiThread,
            "debug_info must fail closed to FullMultiThread"
        );
        assert_eq!(
            select_kova_rt_profile_with_force(true, false, false, false, false, true, &core_syms),
            KovaRtProfile::FullMultiThread,
            "TAUT_RT_FORCE_MT=1 must fail closed to FullMultiThread"
        );

        // Symbol-level fail-closed negative controls
        for hazard in [
            "taut_thread_spawn",
            "taut_chan_new",
            "taut_mutex_new",
            "taut_atomic_new",
            "taut_raw_atomic_load",
            "taut_async_block_on",
            "taut_reactor_new",
            "taut_os_mu_alloc",
            "taut_sys_http_open",
            "kova_taut_chan_recv",
            "kova_taut_c_call_ptr_pair_2",
            "pthread_create",
            "unknown_third_party_c_fn",
        ] {
            let mut s = core_syms.clone();
            s.insert(hazard.to_string());
            assert_eq!(
                select_kova_rt_profile_with_force(true, false, false, false, false, false, &s),
                KovaRtProfile::FullMultiThread,
                "hazard/unknown extern `{hazard}` MUST fail closed to FullMultiThread"
            );
        }
    }

    #[test]
    fn m53e_bridge_cache_digests_invalidate_fail_closed_on_any_input_change() {
        let src_st = assemble_rt_bridge_c_source(KovaRtProfile::CoreSingleThread, true);
        let src_pal = assemble_rt_bridge_c_source(KovaRtProfile::PalSingleThread, true);
        let src_mt = assemble_rt_bridge_c_source(KovaRtProfile::FullMultiThread, true);
        // CoreST and PalST share identical pure-Taut C bridge source (zero redundant compile!).
        assert_eq!(src_st, src_pal);
        assert_ne!(src_st, src_mt);
        assert!(!src_st.contains("#define TAUT_THREAD_SAFE 1"));
        assert!(src_mt.contains("#define TAUT_THREAD_SAFE 1"));

        let flags = bridge_cc_flags();
        let d0 = compute_rt_bridge_cache_digest("st_pure", "aarch64", "macos", "cc1", flags, &src_st);
        let d_same = compute_rt_bridge_cache_digest("st_pure", "aarch64", "macos", "cc1", flags, &src_st);
        assert_eq!(d0, d_same);
        // Changing profile tag, arch, os, compiler fingerprint, opt flags, or C source MUST invalidate!
        assert_ne!(d0, compute_rt_bridge_cache_digest("mt_pure", "aarch64", "macos", "cc1", flags, &src_st));
        assert_ne!(d0, compute_rt_bridge_cache_digest("st_pure", "x86_64", "macos", "cc1", flags, &src_st));
        assert_ne!(d0, compute_rt_bridge_cache_digest("st_pure", "aarch64", "linux", "cc1", flags, &src_st));
        assert_ne!(d0, compute_rt_bridge_cache_digest("st_pure", "aarch64", "macos", "cc2", flags, &src_st));
        assert_ne!(d0, compute_rt_bridge_cache_digest("st_pure", "aarch64", "macos", "cc1", &["-O2"], &src_st));
        assert_ne!(
            d0,
            compute_rt_bridge_cache_digest(
                "st_pure",
                "aarch64",
                "macos",
                "cc1",
                flags,
                &format!("{src_st}\n/* changed */")
            )
        );

        let http_src = assemble_http_bridge_c_source();
        let h0 = compute_http_bridge_cache_digest("aarch64", "macos", "cc1", flags, &http_src);
        assert_ne!(
            h0,
            compute_http_bridge_cache_digest(
                "aarch64",
                "macos",
                "cc1",
                flags,
                &format!("{http_src}\n/* changed */")
            )
        );
    }
}
