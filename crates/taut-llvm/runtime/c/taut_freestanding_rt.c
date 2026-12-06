/* ===== Taut Freestanding Bare-Metal Runtime Shell (Zero libc / Zero OS!) =====
 * Composed on top of the single unified Perceus RC core (`crates/taut-rt/c/taut_perceus_core.c`)
 * with `-DTAUT_TARGET_FREESTANDING` so bare-metal MCUs share bit-identical TautObj header ABI,
 * `TAUT_RC_MASK_OVERFLOW`, COW, Text, List, and Flat SIMD/POD List semantics with JIT/AOT/Wasm32.
 */

#ifndef TAUT_PERCEUS_CORE_INCLUDED
#  define TAUT_TARGET_FREESTANDING 1
#  include "../../../taut-rt/c/taut_perceus_core.c"
#endif

void taut_rt_assert_fail(int64_t line) { (void)line; for (;;) {} }
void taut_trace_push(int64_t f, int64_t fi, int64_t l) { (void)f; (void)fi; (void)l; }
void taut_trace_pop(void) {}
int64_t taut_rt_panic(int64_t m, int64_t fi, int64_t l) { (void)m; (void)fi; (void)l; for (;;) {} }
void taut_rt_overflow_trap(int64_t line) { (void)line; for (;;) {} }
int64_t taut_tg_host_unsupported(int64_t op_name) { (void)op_name; for (;;) {} }
int64_t taut_rt_print_int(int64_t v) { return v; }
int64_t taut_rt_print_float(int64_t bits) { (void)bits; return 0; }
int64_t taut_rt_print_bool(int64_t v) { (void)v; return 0; }
int64_t taut_rt_print_text(int64_t s) { (void)s; return 0; }
int64_t taut_rt_print_int_part(int64_t v) { return v; }
int64_t taut_rt_print_float_part(int64_t bits) { (void)bits; return 0; }
int64_t taut_rt_print_bool_part(int64_t v) { (void)v; return 0; }
int64_t taut_rt_print_text_part(int64_t s) { (void)s; return 0; }

/* Minimal bump-allocated byte buffer for fused multi-part string interpolation on freestanding. */
typedef struct { uint8_t* data; uint64_t len; uint64_t cap; } TautFsBuf;
int64_t taut_buf_new(void) {
    TautFsBuf* b = (TautFsBuf*)tn_fs_alloc(sizeof(TautFsBuf));
    b->cap = 128; b->len = 0; b->data = (uint8_t*)tn_fs_alloc(128);
    return (int64_t)(uintptr_t)b;
}
int64_t taut_buf_push_str(int64_t h, int64_t s) {
    if (h == 0 || s == 0) return 0;
    TautFsBuf* b = (TautFsBuf*)(uintptr_t)h;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    uint64_t n = (uint64_t)hdr->len;
    if (b->len + n > b->cap) {
        uint64_t nc = b->cap * 2;
        while (nc < b->len + n) nc *= 2;
        uint8_t* nd = (uint8_t*)tn_fs_alloc((size_t)nc);
        if (b->len > 0) taut_fs_memcpy(nd, b->data, (size_t)b->len);
        b->data = nd; b->cap = nc;
    }
    if (n > 0) taut_fs_memcpy(b->data + b->len, hdr->fields, (size_t)n);
    b->len += n;
    return (int64_t)b->len;
}
int64_t taut_buf_finish(int64_t h) {
    if (h == 0) return taut_text_new(0, 0);
    TautFsBuf* b = (TautFsBuf*)(uintptr_t)h;
    return taut_text_new((int64_t)(uintptr_t)b->data, (int64_t)b->len);
}
