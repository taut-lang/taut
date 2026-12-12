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

const KOVA_TAUT_RT_BRIDGE_EXT_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void* kova_taut_alloc_words(int64_t nwords) {
    if (nwords < 1) nwords = 1;
    int64_t* raw = (int64_t*)calloc((size_t)(nwords + 1), sizeof(int64_t));
    if (!raw) return NULL;
    raw[0] = 1; // MVS record uniqueness header: 1 = uniquely owned, 2 = shared/aliased
    return (void*)(raw + 1);
}

void kova_taut_free_words(void* p) {
    if (!p) return;
    int64_t* base = ((int64_t*)p) - 1;
    if (*base == 1) { *base = 0; free(base); }
}

// Genuine TautObj (TAG_CLOSURE = 11) closure helpers so `taut_thread_spawn` / `LinearTaskScope`
// invoke Kova-compiled worker closures natively without ABI mismatch!
void* kova_taut_closure_alloc(int64_t nwords) {
    if (nwords < 1) nwords = 1;
    return (void*)(uintptr_t)taut_rc_alloc(11, nwords);
}

void kova_taut_closure_set(void* clo_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)clo_ptr;
    if (o && idx >= 0 && idx < o->len) o->fields[idx] = val;
}

int64_t kova_taut_closure_get(void* clo_ptr, int64_t idx) {
    TautObj* o = (TautObj*)clo_ptr;
    if (!o || idx < 0 || idx >= o->len) return 0;
    return o->fields[idx];
}

// Channel bridge helpers matching Kova's raw-word record/enum layout (`Option`: None=0, Some=1).
void* kova_taut_chan_bounded(int64_t cap, int64_t _elem_is_rc) {
    (void)_elem_is_rc;
    return (void*)(uintptr_t)taut_chan_bounded(cap, 0);
}

void* kova_taut_chan_new(int64_t _elem_is_rc) {
    (void)_elem_is_rc;
    return (void*)(uintptr_t)taut_chan_new(0);
}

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

void* kova_taut_list_new(int64_t cap) {
    (void)cap;
    return (void*)(uintptr_t)taut_rc_alloc(4, 0);
}

void* kova_taut_ensure_unique(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o || o->rc == 4294967297LL || o->rc == 1) return obj_ptr;
    return (void*)(uintptr_t)taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
}

void* kova_taut_flat_i32_list_new(int64_t cap) {
    (void)cap;
    return (void*)(uintptr_t)taut_flat_list_filled(0, 4, NULL);
}

void* kova_taut_flat_i32_filled(int64_t len, int64_t val) {
    int32_t v = (int32_t)val;
    return (void*)(uintptr_t)taut_flat_list_filled(len, 4, &v);
}

void* kova_taut_flat_i32_push(void* obj_ptr, int64_t val) {
    int32_t v = (int32_t)val;
    return (void*)(uintptr_t)taut_flat_list_push((int64_t)(uintptr_t)obj_ptr, 4, &v);
}

void* kova_taut_flat_i32_set(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT I32 STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    ((int32_t*)u->fields)[idx] = (int32_t)val;
    return (void*)u;
}

void* kova_taut_flat_i16_list_new(int64_t cap) {
    (void)cap;
    return (void*)(uintptr_t)taut_flat_list_filled(0, 2, NULL);
}

void* kova_taut_flat_i16_filled(int64_t len, int64_t val) {
    int16_t v = (int16_t)val;
    return (void*)(uintptr_t)taut_flat_list_filled(len, 2, &v);
}

void* kova_taut_flat_i16_push(void* obj_ptr, int64_t val) {
    int16_t v = (int16_t)val;
    return (void*)(uintptr_t)taut_flat_list_push((int64_t)(uintptr_t)obj_ptr, 2, &v);
}

void* kova_taut_flat_i16_set(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT I16 STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    ((int16_t*)u->fields)[idx] = (int16_t)val;
    return (void*)u;
}

void* kova_taut_flat_u8_list_new(int64_t cap) {
    return (void*)(uintptr_t)taut_bytes_new(cap);
}

void* kova_taut_flat_u8_filled(int64_t len, int64_t val) {
    return (void*)(uintptr_t)taut_bytes_filled(len, val & 0xff);
}

void* kova_taut_flat_u8_push(void* obj_ptr, int64_t val) {
    return (void*)(uintptr_t)taut_bytes_push((int64_t)(uintptr_t)obj_ptr, val & 0xff);
}

void* kova_taut_flat_u8_set(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT U8 STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    ((uint8_t*)u->fields)[idx] = (uint8_t)val;
    return (void*)u;
}

void* kova_taut_flat_pod_list_new(int64_t nwords) {
    int64_t eb = (nwords < 1 ? 1 : nwords) * 8;
    return (void*)(uintptr_t)taut_flat_pod_list_filled(0, eb, NULL);
}

void* kova_taut_flat_pod_push(void* obj_ptr, int64_t elem_bytes, const void* val_ptr) {
    return (void*)(uintptr_t)taut_flat_pod_list_push((int64_t)(uintptr_t)obj_ptr, elem_bytes, val_ptr);
}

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

void* kova_taut_list_filled_i64(int64_t len, int64_t val) {
    return (void*)(uintptr_t)taut_list_filled(len, val, 0);
}

void* kova_taut_list_filled_ptr(int64_t len, void* val) {
    return (void*)(uintptr_t)taut_list_filled(len, (int64_t)(uintptr_t)val, 0);
}

void* kova_taut_push_i64(void* obj_ptr, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (o && o->tag == 10) {
        return (void*)(uintptr_t)taut_bytes_push((int64_t)(uintptr_t)obj_ptr, val);
    }
    return (void*)(uintptr_t)taut_list_push((int64_t)(uintptr_t)obj_ptr, val);
}

void* kova_taut_push_ptr(void* obj_ptr, void* val) {
    return (void*)(uintptr_t)taut_list_push((int64_t)(uintptr_t)obj_ptr, (int64_t)(uintptr_t)val);
}

void* kova_taut_push_f64(void* obj_ptr, double val) {
    int64_t bits = 0;
    memcpy(&bits, &val, sizeof(bits));
    return (void*)(uintptr_t)taut_list_push((int64_t)(uintptr_t)obj_ptr, bits);
}

int64_t kova_taut_len(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    return o ? o->len : 0;
}

int64_t kova_taut_index_get_i64(void* obj_ptr, int64_t idx) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return 0;
    if (o->tag == 10) return taut_bytes_get((int64_t)(uintptr_t)obj_ptr, idx);
    if (o->tag == 5) return taut_byte_at((int64_t)(uintptr_t)obj_ptr, idx);
    if (idx < 0 || idx >= o->len) {
        fprintf(stderr, "KOVA INDEX OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)o->len);
        exit(1);
    }
    return o->fields[idx];
}

void* kova_taut_index_get_ptr(void* obj_ptr, int64_t idx) {
    return (void*)(uintptr_t)kova_taut_index_get_i64(obj_ptr, idx);
}

double kova_taut_index_get_f64(void* obj_ptr, int64_t idx) {
    int64_t bits = kova_taut_index_get_i64(obj_ptr, idx);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

void* kova_taut_index_set_i64(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    if (o->tag == 10) return (void*)(uintptr_t)taut_bytes_set((int64_t)(uintptr_t)obj_ptr, idx, val);
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA STORE INDEX OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    u->fields[idx] = val;
    return (void*)u;
}

void* kova_taut_index_set_ptr(void* obj_ptr, int64_t idx, void* val) {
    return kova_taut_index_set_i64(obj_ptr, idx, (int64_t)(uintptr_t)val);
}

void* kova_taut_index_set_f64(void* obj_ptr, int64_t idx, double val) {
    int64_t bits = 0;
    memcpy(&bits, &val, sizeof(bits));
    return kova_taut_index_set_i64(obj_ptr, idx, bits);
}

void* kova_taut_bytes_new(void) {
    return (void*)(uintptr_t)taut_bytes_new(0);
}

void* kova_taut_bytes_new_cap(int64_t cap) {
    return (void*)(uintptr_t)taut_bytes_new(cap);
}

void* kova_taut_bytes_filled(int64_t n, int64_t b) {
    return (void*)(uintptr_t)taut_bytes_filled(n, b);
}

extern int64_t taut_bytes_clear(int64_t b);
extern int64_t taut_bytes_append_range(int64_t dst, int64_t src, int64_t start, int64_t count);

void* kova_taut_bytes_clear(void* b) {
    TautObj* o = (TautObj*)b;
    if (o && o->rc > 0 && ((uint32_t)o->rc) == 1u) {
        o->len = 0;
        return b;
    }
    return (void*)(uintptr_t)taut_bytes_clear((int64_t)(uintptr_t)b);
}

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

void* kova_taut_bytes_push_u32_le(void* b, int64_t v) {
    int64_t h = (int64_t)(uintptr_t)b;
    h = taut_bytes_push(h, v & 0xFF);
    h = taut_bytes_push(h, (v >> 8) & 0xFF);
    h = taut_bytes_push(h, (v >> 16) & 0xFF);
    h = taut_bytes_push(h, (v >> 24) & 0xFF);
    return (void*)(uintptr_t)h;
}

int64_t kova_taut_bytes_read_u32_le(void* b, int64_t off) {
    TautObj* o = (TautObj*)b;
    if (!o || off < 0 || off + 4 > o->len) return 0;
    const uint8_t* p = (const uint8_t*)o->fields + off;
    uint32_t u = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
    return (int64_t)u;
}

void* kova_taut_text_new(const void* data, int64_t len) {
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)data, len);
}

void* kova_taut_text_concat(void* a, void* b) {
    return (void*)(uintptr_t)taut_str_concat((int64_t)(uintptr_t)a, (int64_t)(uintptr_t)b);
}

int64_t kova_taut_ptr_eq(void* a, void* b) {
    if (a == b) return 1;
    uintptr_t ua = (uintptr_t)a;
    uintptr_t ub = (uintptr_t)b;
    if (ua < 0x10000u || ub < 0x10000u || ((ua | ub) & 7u) != 0) return 0;
    TautObj* oa = (TautObj*)a;
    TautObj* ob = (TautObj*)b;
    if (oa->tag == 5 && ob->tag == 5) {
        return taut_text_eq((int64_t)ua, (int64_t)ub);
    }
    return 0;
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

void* kova_taut_bytes_to_text(void* b) {
    TautObj* o = (TautObj*)b;
    if (!o) return (void*)(uintptr_t)taut_text_new(0, 0);
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)o->fields, o->len);
}

void* kova_taut_int_to_text(int64_t v) {
    return (void*)(uintptr_t)taut_int_to_text(v);
}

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

// IEEE-754 Float32 / Float64 bitcast & formatting shims bridging Kova's native C-ABI FP registers
// (`d0`/`xmm0`) to `taut_portable_core.c`'s `int64_t`-bit helpers!
int64_t kova_taut_f32_to_bits(double v) {
    float f = (float)v;
    uint32_t u = 0;
    memcpy(&u, &f, sizeof(u));
    return (int64_t)u;
}

double kova_taut_f32_from_bits(int64_t bits) {
    uint32_t u = (uint32_t)(uint64_t)bits;
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return (double)f;
}

int64_t kova_taut_f64_to_bits(double v) {
    int64_t b = 0;
    memcpy(&b, &v, sizeof(b));
    return b;
}

double kova_taut_f64_from_bits(int64_t bits) {
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

double kova_taut_f32_round(double v) {
    float f = (float)v;
    return (double)f;
}

double kova_taut_u64_to_f32(uint64_t x) {
    float f = (float)x;
    return (double)f;
}

double kova_taut_u64_to_f64(uint64_t x) {
    return (double)x;
}

int64_t kova_taut_f64_to_u64(double x) {
    return (int64_t)(uint64_t)x;
}

void* kova_taut_float_fmt_fixed(double v, int64_t prec) {
    int64_t b = kova_taut_f64_to_bits(v);
    return (void*)(uintptr_t)taut_float_fmt_fixed(b, prec);
}

void* kova_taut_float_to_text(double v) {
    int64_t b = kova_taut_f64_to_bits(v);
    return (void*)(uintptr_t)taut_float_to_text(b);
}

void* kova_taut_f32_to_text(double v) {
    int64_t b = kova_taut_f32_to_bits(v);
    return (void*)(uintptr_t)taut_f32_to_text(b);
}

double kova_taut_parse_float(void* s) {
    int64_t b = taut_parse_float((int64_t)(uintptr_t)s);
    return kova_taut_f64_from_bits(b);
}

double kova_taut_parse_f32(void* s) {
    int64_t b = taut_parse_float((int64_t)(uintptr_t)s);
    double d = kova_taut_f64_from_bits(b);
    return (double)(float)d;
}

void* kova_taut_byte_to_text(int64_t b) {
    uint8_t ch = (uint8_t)(b & 0xFF);
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)&ch, 1);
}

void* kova_taut_text_from_cstr(const void* cstr) {
    if (!cstr) return (void*)(uintptr_t)taut_text_new(0, 0);
    const char* p = (const char*)cstr;
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)p, (int64_t)strlen(p));
}

// Unified slice dispatcher (`Text`, `Bytes`, `List`)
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

// H10 Lexical Scoped FFI zero-copy data pointer views
void* kova_taut_bytes_data_ptr(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    return o ? (void*)o->fields : NULL;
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

void* kova_taut_list_data_ptr(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    return o ? (void*)o->fields : NULL;
}

// Bytes multi-width LE/BE helpers & List pop/clear
void* kova_taut_bytes_push_u16_le(void* b, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_push_u16_le((int64_t)(uintptr_t)b, v);
}
void* kova_taut_bytes_push_u64_le(void* b, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_push_u64_le((int64_t)(uintptr_t)b, v);
}
void* kova_taut_bytes_write_u16_le(void* b, int64_t off, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_write_u16_le((int64_t)(uintptr_t)b, off, v);
}
void* kova_taut_bytes_write_u32_le(void* b, int64_t off, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_write_u32_le((int64_t)(uintptr_t)b, off, v);
}
void* kova_taut_bytes_write_u64_le(void* b, int64_t off, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_write_u64_le((int64_t)(uintptr_t)b, off, v);
}
int64_t kova_taut_bytes_read_u16_le(void* b, int64_t off) {
    return taut_bytes_read_u16_le((int64_t)(uintptr_t)b, off);
}
int64_t kova_taut_bytes_read_u64_le(void* b, int64_t off) {
    return taut_bytes_read_u64_le((int64_t)(uintptr_t)b, off);
}

void* kova_taut_list_pop_shrink(void* obj_ptr) {
    if (!obj_ptr) return NULL;
    TautObj* o = (TautObj*)obj_ptr;
    if (o->tag == 10) {
        int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
        TautObj* hdr = (TautObj*)(uintptr_t)uniq;
        if (hdr->len > 0) hdr->len -= 1;
        return (void*)hdr;
    }
    return (void*)(uintptr_t)taut_list_pop_shrink((int64_t)(uintptr_t)obj_ptr);
}

int64_t kova_taut_list_last_i64(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o || o->len <= 0) return 0;
    return o->fields[o->len - 1];
}

void* kova_taut_list_clear(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    if (o->tag == 10) {
        return kova_taut_bytes_clear(obj_ptr);
    }
    return (void*)(uintptr_t)taut_list_clear((int64_t)(uintptr_t)obj_ptr);
}

// Perceus RC explicit inc/dec bridge hooks
void kova_taut_rc_inc(void* obj_ptr) {
    if (obj_ptr) taut_rc_inc((int64_t)(uintptr_t)obj_ptr);
}

void kova_taut_rc_dec(void* obj_ptr) {
    if (obj_ptr) taut_rc_dec((int64_t)(uintptr_t)obj_ptr);
}

void kova_taut_rc_inc_if_rec_shared(void* rec, void* cow_val) {
    if (!rec || !cow_val) return;
    if ((((int64_t*)rec)[-1] & 1) == 0) taut_rc_inc((int64_t)(uintptr_t)cow_val);
}

void kova_taut_mark_list_records_shared(void* p);

void kova_taut_rc_inc_and_share_list_if_rec_shared(void* rec, void* list_obj) {
    if (!rec || !list_obj) return;
    if ((((int64_t*)rec)[-1] & 1) == 0) {
        taut_rc_inc((int64_t)(uintptr_t)list_obj);
        kova_taut_mark_list_records_shared(list_obj);
    }
}

void kova_taut_rc_inc_if_any_rec_shared(int64_t any_shared, void* cow_val, int64_t is_lrec) {
    if (!any_shared || !cow_val) return;
    taut_rc_inc((int64_t)(uintptr_t)cow_val);
    if (is_lrec) kova_taut_mark_list_records_shared(cow_val);
}

int64_t kova_taut_rc_is_unique(void* obj_ptr) {
    if (!obj_ptr) return 0;
    TautObj* o = (TautObj*)obj_ptr;
    return (o->rc > 0 && ((uint32_t)o->rc) == 1u) ? 1 : 0;
}

void* kova_taut_take_list_slot(void* list_ptr, int64_t idx, int64_t anc_uniq, int64_t elem_is_cow, int64_t elem_is_rec) {
    if (!list_ptr) return NULL;
    TautObj* o = (TautObj*)list_ptr;
    if (idx < 0 || idx >= o->len) {
        fprintf(stderr, "KOVA TAKE LIST SLOT OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)o->len);
        exit(1);
    }
    void* val = (void*)(uintptr_t)o->fields[idx];
    int rec_take_ok = (!elem_is_rec || elem_is_cow || !val || ((int64_t*)val)[-1] == 3);
    if (anc_uniq != 0 && o->rc > 0 && ((uint32_t)o->rc) == 1u && rec_take_ok) {
        o->fields[idx] = 0;
        if (elem_is_rec && !elem_is_cow && val) {
            int64_t* eh = &((int64_t*)val)[-1];
            if (*eh == 3) *eh = 1;
        }
        return val;
    }
    if (val) {
        if (elem_is_cow) {
            taut_rc_inc((int64_t)(uintptr_t)val);
            if (elem_is_rec) kova_taut_mark_list_records_shared(val);
        } else if (elem_is_rec) {
            int64_t* eh = &((int64_t*)val)[-1];
            if (*eh != 0 && *eh != 2 && *eh != -4LL) *eh = 2;
        }
    }
    return val;
}

void* kova_taut_rc_freeze_immortal(void* p) {
    if (!p) return NULL;
    return (void*)(uintptr_t)taut_rc_freeze_immortal((int64_t)(uintptr_t)p);
}

int64_t kova_taut_rc_is_immortal(void* p) {
    if (!p) return 0;
    return taut_rc_is_immortal((int64_t)(uintptr_t)p);
}

int64_t kova_taut_rec_is_immortal(void* p) {
    if (!p) return 0;
    return (((int64_t*)p)[-1] == -4LL) ? 1 : 0;
}

void kova_taut_no_cow_enter(const void* fn_name_cstr) {
    taut_no_cow_enter((int64_t)(uintptr_t)fn_name_cstr);
}

void kova_taut_no_cow_exit(void) {
    taut_no_cow_exit();
}

int64_t kova_taut_arena_enter(void) {
    return taut_arena_enter();
}

void kova_taut_arena_exit(int64_t mark) {
    taut_arena_exit(mark);
}

void kova_taut_mark_rec_shared(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    int64_t h = *hdr;
    if (h != 2 && h != -4LL && h != 0) *hdr = 2;
}

void kova_taut_mark_rec_shared_if_slot_owned(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    if (*hdr == 3) *hdr = 2;
}

void* kova_taut_list_pop_rec(void** list_slot) {
    if (!list_slot || !*list_slot) return NULL;
    TautObj* o = (TautObj*)(*list_slot);
    if (o->tag != 4 || o->len <= 0) return NULL;
    void* elem = (void*)(uintptr_t)o->fields[o->len - 1];
    if (o->rc > 0 && ((uint32_t)o->rc) == 1u) {
        o->fields[o->len - 1] = 0;
        o->len -= 1;
        if (elem) {
            int64_t* eh = &((int64_t*)elem)[-1];
            int64_t h = *eh;
            if (h == 3) {
                *eh = 1;
            } else if (h != 0 && (h & 7) == 2 && (h >> 3) > 0) {
                *eh = 2;
            }
        }
        return elem;
    }
    if (elem) {
        int64_t h = ((int64_t*)elem)[-1];
        if (h != 0 && h != 2 && h != -4LL) ((int64_t*)elem)[-1] = 2;
    }
    *list_slot = (void*)(uintptr_t)taut_list_pop_shrink((int64_t)(uintptr_t)o);
    return elem;
}

void* kova_taut_list_pop_rec_discard(void** list_slot) {
    if (!list_slot || !*list_slot) return NULL;
    TautObj* o = (TautObj*)(*list_slot);
    if (o->tag != 4 || o->len <= 0) return NULL;
    void* elem = (void*)(uintptr_t)o->fields[o->len - 1];
    if (o->rc > 0 && ((uint32_t)o->rc) == 1u) {
        o->fields[o->len - 1] = 0;
        o->len -= 1;
        /* Leave `elem[-1]` intact so `@__kova_drop_rec_*(elem, NULL, 1)` performs exact
         * child drop / sole tracked-borrow handoff (`(1<<3)|2 -> 1`) without poisoning! */
        return elem;
    }
    if (elem) {
        int64_t h = ((int64_t*)elem)[-1];
        if (h != 0 && h != 2 && h != -4LL) ((int64_t*)elem)[-1] = 2;
    }
    *list_slot = (void*)(uintptr_t)taut_list_pop_shrink((int64_t)(uintptr_t)o);
    return elem;
}

void kova_taut_rc_dec_if_rec_unique(void* rec, void* old_p, void* new_p) {
    if (rec && ((((int64_t*)rec)[-1] & 1) == 0)) return;
    if (old_p && old_p != new_p) taut_rc_dec((int64_t)(uintptr_t)old_p);
}

void kova_taut_drop_exclusive_rec_cows(void* old_rec, void* new_rec, int64_t cow_slot_mask) {
    if (!old_rec || old_rec == new_rec) return;
    int64_t* hdr = &((int64_t*)old_rec)[-1];
    int64_t h = *hdr;
    if (h == 3) {
        *hdr = 0;
        uint64_t mask = (uint64_t)cow_slot_mask;
        void** fields = (void**)old_rec;
        for (int slot = 0; mask != 0; slot++, mask >>= 1) {
            if ((mask & 1u) && fields[slot]) {
                taut_rc_dec((int64_t)(uintptr_t)fields[slot]);
            }
        }
        free(hdr);
    } else if ((h & 7LL) == 2LL && (h >> 3) > 0) {
        // Container slot is releasing `old_rec` while `k = h >> 3` tracked local(s) hold it:
        // k == 1 -> sole remaining local now owns `old_rec` exclusively (`1` = LOCAL_UNIQUE);
        // k >= 2 -> multiple locals still alias `old_rec` -> fail closed (`2` = SHARED_FOREVER).
        *hdr = ((h >> 3) == 1LL) ? 1LL : 2LL;
    }
}

void kova_taut_borrow_slot_rec(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    int64_t h = *hdr;
    if (h == 3) {
        *hdr = (1LL << 3) | 2LL; // SLOT_OWNED + 1 tracked local borrow (even => shared on CoW check)
    } else if ((h & 7LL) == 2LL && (h >> 3) > 0 && (h >> 3) < 0x10000000LL) {
        *hdr = (((h >> 3) + 1LL) << 3) | 2LL;
    } else if (h != 0 && h != 2 && h != -4LL) {
        *hdr = 2;
    }
}

void kova_taut_release_rec_borrow(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    int64_t h = *hdr;
    if ((h & 7LL) == 2LL && (h >> 3) > 0) {
        int64_t k = (h >> 3) - 1LL;
        *hdr = (k == 0) ? 3LL : ((k << 3) | 2LL);
    }
}

void kova_taut_drop_parent_rec_cows(void* parent_rec, void* old_rec, void* new_rec, int64_t cow_slot_mask) {
    if (parent_rec && ((((int64_t*)parent_rec)[-1] & 1) == 0)) return;
    kova_taut_drop_exclusive_rec_cows(old_rec, new_rec, cow_slot_mask);
}

void kova_taut_mark_list_records_shared(void* p) {
    if (!p || *(int64_t*)((char*)p + 8) != 4) return;
    int64_t len = *(int64_t*)((char*)p + 16);
    void** data = (void**)((char*)p + 40);
    for (int64_t i = 0; i < len; i++) {
        void* elem = data[i];
        if (elem) {
            int64_t h = ((int64_t*)elem)[-1];
            if (h != 0 && h != 2 && h != -4LL) ((int64_t*)elem)[-1] = 2;
        }
    }
}

void kova_taut_mark_rec_slot_owned(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    int64_t h = *hdr;
    if (h == -4LL || h == 2) return;
    *hdr = (h == 1) ? 3 : 2;
}

void kova_taut_mark_rec_slot_owned_rmw(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    if (*hdr == 1) *hdr = 3;
}

void kova_taut_mark_rec_slot_owned_field(void* orig_parent, void* new_parent, void* old_slot_val, void* new_val) {
    if (!new_val) return;
    int64_t* hdr = &((int64_t*)new_val)[-1];
    int64_t h = *hdr;
    if (h == -4LL) return;
    if (orig_parent == new_parent && old_slot_val == new_val) {
        if (h == 1) *hdr = 3;
        return;
    }
    if (h == 2) return;
    *hdr = (h == 1) ? 3 : 2;
}

void kova_taut_mark_rec_shared_if_container_shared(void* parent_rec, void* list_obj, void* elem) {
    if (!elem) return;
    int parent_shared = parent_rec && ((((int64_t*)parent_rec)[-1] & 1) == 0);
    int list_shared = list_obj && ((((TautObj*)list_obj)->rc & 0xFFFFFFFFULL) > 1ULL);
    if (parent_shared || list_shared) {
        int64_t* eh = &((int64_t*)elem)[-1];
        if (*eh != 0 && *eh != 2 && *eh != -4LL) *eh = 2;
    }
}

void kova_taut_promote_rec_to_local(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    if (*hdr == 3) *hdr = 1;
}

// Dynamic interface boxing (`TAG_DYN = 7`) + saturating arithmetic + raw pointer bridges
void* kova_taut_box_dyn(int64_t data, int64_t vt_id, int64_t data_is_rc) {
    int64_t h = taut_rc_alloc(7, 2);
    TautObj* o = (TautObj*)(uintptr_t)h;
    if (data_is_rc != 0) o->rc_mask = 1ULL;
    o->fields[0] = data;
    o->fields[1] = vt_id;
    return (void*)o;
}
int64_t kova_taut_saturating_add_i64(int64_t a, int64_t b) {
    int64_t r = 0;
    if (__builtin_add_overflow(a, b, &r)) {
        return (b >= 0) ? INT64_MAX : INT64_MIN;
    }
    return r;
}
int64_t kova_taut_saturating_sub_i64(int64_t a, int64_t b) {
    int64_t r = 0;
    if (__builtin_sub_overflow(a, b, &r)) {
        return (b < 0) ? INT64_MAX : INT64_MIN;
    }
    return r;
}
int64_t kova_taut_ptr_read_u8(int64_t addr) {
    if (addr == 0) return 0;
    uint8_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i8(int64_t addr) {
    if (addr == 0) return 0;
    int8_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_u16(int64_t addr) {
    if (addr == 0) return 0;
    uint16_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i16(int64_t addr) {
    if (addr == 0) return 0;
    int16_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_u32(int64_t addr) {
    if (addr == 0) return 0;
    uint32_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i32(int64_t addr) {
    if (addr == 0) return 0;
    int32_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i64(int64_t addr) {
    if (addr == 0) return 0;
    int64_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return v;
}
double kova_taut_ptr_read_f32(int64_t addr) {
    if (addr == 0) return 0.0;
    float v = 0.0f;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (double)v;
}
double kova_taut_ptr_read_f64(int64_t addr) {
    if (addr == 0) return 0.0;
    double v = 0.0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return v;
}
void kova_taut_ptr_write_i8(int64_t addr, int64_t v) {
    if (addr == 0) return;
    uint8_t b = (uint8_t)v;
    memcpy((void*)(uintptr_t)addr, &b, sizeof(b));
}
void kova_taut_ptr_write_i16(int64_t addr, int64_t v) {
    if (addr == 0) return;
    uint16_t b = (uint16_t)v;
    memcpy((void*)(uintptr_t)addr, &b, sizeof(b));
}
void kova_taut_ptr_write_i32(int64_t addr, int64_t v) {
    if (addr == 0) return;
    uint32_t b = (uint32_t)v;
    memcpy((void*)(uintptr_t)addr, &b, sizeof(b));
}
void kova_taut_ptr_write_i64(int64_t addr, int64_t v) {
    if (addr == 0) return;
    memcpy((void*)(uintptr_t)addr, &v, sizeof(v));
}
void kova_taut_ptr_write_f32(int64_t addr, double v) {
    if (addr == 0) return;
    float f = (float)v;
    memcpy((void*)(uintptr_t)addr, &f, sizeof(f));
}
void kova_taut_ptr_write_f64(int64_t addr, double v) {
    if (addr == 0) return;
    memcpy((void*)(uintptr_t)addr, &v, sizeof(v));
}
int64_t kova_taut_volatile_read_u8(int64_t addr) { return addr ? (int64_t)(*(const volatile uint8_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i8(int64_t addr) { return addr ? (int64_t)(*(const volatile int8_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_u16(int64_t addr) { return addr ? (int64_t)(*(const volatile uint16_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i16(int64_t addr) { return addr ? (int64_t)(*(const volatile int16_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_u32(int64_t addr) { return addr ? (int64_t)(*(const volatile uint32_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i32(int64_t addr) { return addr ? (int64_t)(*(const volatile int32_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i64(int64_t addr) { return addr ? (*(const volatile int64_t*)(uintptr_t)addr) : 0; }
double kova_taut_volatile_read_f32(int64_t addr) { return addr ? (double)(*(const volatile float*)(uintptr_t)addr) : 0.0; }
double kova_taut_volatile_read_f64(int64_t addr) { return addr ? (*(const volatile double*)(uintptr_t)addr) : 0.0; }
void kova_taut_volatile_write_i8(int64_t addr, int64_t v) { if (addr) *(volatile uint8_t*)(uintptr_t)addr = (uint8_t)v; }
void kova_taut_volatile_write_i16(int64_t addr, int64_t v) { if (addr) *(volatile uint16_t*)(uintptr_t)addr = (uint16_t)v; }
void kova_taut_volatile_write_i32(int64_t addr, int64_t v) { if (addr) *(volatile uint32_t*)(uintptr_t)addr = (uint32_t)v; }
void kova_taut_volatile_write_i64(int64_t addr, int64_t v) { if (addr) *(volatile int64_t*)(uintptr_t)addr = v; }
void kova_taut_volatile_write_f32(int64_t addr, double v) { if (addr) *(volatile float*)(uintptr_t)addr = (float)v; }
void kova_taut_volatile_write_f64(int64_t addr, double v) { if (addr) *(volatile double*)(uintptr_t)addr = v; }

// Native C-ABI 2-register pair return (`c_call_ptr_pair`) returning Taut Tuple (Int, Int)
typedef struct { int64_t r0; int64_t r1; } kova_taut_pair_i64_t;
static void* kova_taut_pack_pair_tuple(kova_taut_pair_i64_t p) {
    int64_t* words = (int64_t*)kova_taut_alloc_words(2);
    words[0] = p.r0;
    words[1] = p.r1;
    return (void*)words;
}
void* kova_taut_c_call_ptr_pair_0(int64_t fp) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(void))(uintptr_t)fp)());
}
void* kova_taut_c_call_ptr_pair_1(int64_t fp, int64_t a0) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t))(uintptr_t)fp)(a0));
}
void* kova_taut_c_call_ptr_pair_2(int64_t fp, int64_t a0, int64_t a1) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t))(uintptr_t)fp)(a0, a1));
}
void* kova_taut_c_call_ptr_pair_3(int64_t fp, int64_t a0, int64_t a1, int64_t a2) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2));
}
void* kova_taut_c_call_ptr_pair_4(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3));
}
void* kova_taut_c_call_ptr_pair_5(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4));
}
void* kova_taut_c_call_ptr_pair_6(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5));
}
void* kova_taut_c_call_ptr_pair_7(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5, a6));
}
void* kova_taut_c_call_ptr_pair_8(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5, a6, a7));
}

// IEEE-754 Float16 / BFloat16 f64-ABI bridges (wrapping `taut_simd_rt.c` bit-helpers)
int64_t kova_taut_f64_to_f16(double x) {
    int64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return taut_f64_to_f16(bits);
}
int64_t kova_taut_f64_to_bf16(double x) {
    int64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return taut_f64_to_bf16(bits);
}
double kova_taut_f16_to_f64(int64_t h) {
    int64_t bits = taut_f16_to_f64(h);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}
double kova_taut_bf16_to_f64(int64_t h) {
    int64_t bits = taut_bf16_to_f64(h);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}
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
            "#include <stdio.h>\nextern void taut_main(void);\nint main(void) {{ taut_main(); {} return 0; }}\n",
            if print_ret { "printf(\"main() => 0\\n\");" } else { "" }
        )
    } else if returns_float {
        format!(
            "#include <stdio.h>\nextern double taut_main(void);\nint main(void) {{ double r = taut_main(); {} return 0; }}\n",
            if print_ret { "printf(\"main() => %.6f\\n\", r);" } else { "(void)r;" }
        )
    } else if returns_bool {
        format!(
            "#include <stdio.h>\n#include <stdint.h>\nextern int8_t taut_main(void);\nint main(void) {{ int8_t r = taut_main(); {} return {}; }}\n",
            if print_ret { "printf(\"main() => %s\\n\", r ? \"true\" : \"false\");" } else { "(void)r;" },
            if cli_mode { "(int)r" } else { "0" }
        )
    } else {
        format!(
            "#include <stdio.h>\n#include <stdint.h>\nextern int64_t taut_main(void);\nint main(void) {{ int64_t r = taut_main(); {} return {}; }}\n",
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
        "int main(int argc, char** argv) {\n\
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
    let kova_bin = find_kova_binary().ok();
    let target = map_target_to_kova(opts.target_spec.as_deref(), out_path)?;
    let t_kir = Instant::now();
    let kir = emit_kir_from_mir(
        mir,
        &KirEmitOptions {
            module_name: opts.module_name.clone(),
            checked_overflow: opts.checked_overflow,
            rename_main_for_c_entry: true,
            root_fns: Some(test_fns.to_vec()),
            meta: opts.meta.clone(),
        },
    )?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;

    let wire_path = match encode_kir_text_to_kbc(&kir.kir_text) {
        Ok(b) => {
            let p = unique_temp_path(&opts.module_name, "test.kbc");
            fs::write(&p, &b).map_err(|e| format!("failed to write temp test KBC: {e}"))?;
            p
        }
        Err(_) => {
            let p = unique_temp_path(&opts.module_name, "test.kir");
            fs::write(&p, &kir.kir_text)
                .map_err(|e| format!("failed to write temp test KIR: {e}"))?;
            p
        }
    };

    let tmp_obj = unique_temp_path(&opts.module_name, target.obj_ext);
    let t_kova = Instant::now();
    let in_proc = try_compile_file_ex_in_process(
        kova_bin.as_deref(),
        &wire_path,
        target.kova_name,
        &opts.opt_level,
        false,
        None,
        &tmp_obj,
    );
    let comp_res: Result<(), String> = match in_proc {
        Some(Ok(_)) => Ok(()),
        Some(Err(e)) => Err(e),
        None => {
            let bin = match &kova_bin {
                Some(b) => b.clone(),
                None => find_kova_binary()?,
            };
            let mut cmd = Command::new(&bin);
            cmd.arg("compile")
                .arg(&wire_path)
                .arg(target.kova_name)
                .arg(&tmp_obj);
            if let Some(flag) = kova_opt_flag(&opts.opt_level) {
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
    let kova_compile_ms = t_kova.elapsed().as_secs_f64() * 1000.0;
    let _ = fs::remove_file(&wire_path);
    if let Err(e) = comp_res {
        let _ = fs::remove_file(&tmp_obj);
        return Err(e);
    }

    let t_link = Instant::now();
    let rt_objs = ensure_kova_taut_rt_bridge_objs()?;
    let uses_http = kir.kir_text.contains("taut_sys_http");
    let http_obj = if uses_http {
        Some(ensure_kova_taut_http_bridge_obj()?)
    } else {
        None
    };
    let test_syms: Vec<String> = test_fns
        .iter()
        .map(|n| super::types::kir_fn_symbol_name(n, false, opts.meta.as_ref()))
        .collect();
    let harness_c = unique_temp_path(&opts.module_name, "test_harness.c");
    fs::write(&harness_c, build_c_test_harness(&test_syms))
        .map_err(|e| format!("failed to write Kova test harness C: {e}"))?;

    let mut cc_cmd = Command::new(host_c_compiler());
    cc_cmd.arg("-O2").arg(&tmp_obj);
    for robj in &rt_objs {
        cc_cmd.arg(robj);
    }
    if let Some(hobj) = &http_obj {
        cc_cmd.arg(hobj);
    }
    cc_cmd.arg(&harness_c);
    if let Some(meta) = &opts.meta {
        for csrc in &meta.c_sources {
            cc_cmd.arg(csrc);
        }
        for lib in &meta.link_libs {
            cc_cmd.arg(format!("-l{}", lib));
        }
        if cfg!(target_os = "macos") {
            for fw in &meta.link_frameworks {
                cc_cmd.arg("-framework").arg(fw);
            }
        }
    }
    if uses_http && !cfg!(windows) {
        cc_cmd.arg("-lcurl");
    }
    if !cfg!(windows) {
        cc_cmd.arg("-lpthread");
        cc_cmd.arg("-lm");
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
    let _ = fs::remove_file(&tmp_obj);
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
        kir_bytes: kir.kir_text.len(),
        emitted_fns: kir.emitted_fns.len(),
        nsw_ops: kir.nsw_ops,
        ovf_ops: kir.ovf_ops,
        tailcalls: kir.tailcalls,
        kir_emit_ms,
        tv_ms: 0.0,
        tv_proved: 0,
        tv_skipped: 0,
        kova_compile_ms,
        link_ms,
        cache_hit: false,
        cache_hits: 0,
        cache_total: 1,
    })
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

pub(crate) fn ensure_kova_taut_rt_bridge_objs() -> Result<Vec<PathBuf>, String> {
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

    let mut bh = Sha256::new();
    bh.update(b"kova_taut_perceus_bridge_v13\0");
    bh.update(if use_pure_taut { b"pure\0" } else { b"legc\0" });
    bh.update(base_rt.as_bytes());
    bh.update(sys_core.as_bytes());
    bh.update(sync_c.as_bytes());
    bh.update(net_c.as_bytes());
    bh.update(os_c.as_bytes());
    bh.update(simd_c.as_bytes());
    bh.update(KOVA_TAUT_RT_BRIDGE_EXT_C.as_bytes());
    let bdig = bh.finalize();
    let btag: String = bdig[..8].iter().map(|b| format!("{:02x}", b)).collect();
    let cache_obj = env::temp_dir().join(format!("kova_taut_perceus_bridge_v13_{}.o", btag));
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
            return Ok(objs);
        }
    }
    let mut objs = vec![cache_obj];
    objs.extend(pure_objs);
    Ok(objs)
}

pub(crate) fn ensure_kova_taut_http_bridge_obj() -> Result<PathBuf, String> {
    let cache_obj = env::temp_dir().join("kova_taut_http_bridge_v7.o");
    if cache_obj.is_file() {
        return Ok(cache_obj);
    }
    let tmp_c = unique_temp_path("kova_http_bridge", "c");
    let tmp_o = unique_temp_path("kova_http_bridge", "o");
    let mut full_c = String::with_capacity(taut_rt_src::HTTP_C_SRC.len() + 1024);
    full_c.push_str(
        "#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include <string.h>\n\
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
