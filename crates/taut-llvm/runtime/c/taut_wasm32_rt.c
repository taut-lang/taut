/* ===== Taut Standalone Wasm32 Runtime Shell (Zero libc / `-msimd128`) =====
 * Composed on top of TWO shared single-source C11 cores with `-DTAUT_TARGET_WASM32`:
 *   1. `crates/taut-rt/c/taut_perceus_core.c` (TautObj ABI, Perceus RC, COW, Drop, Weak, Text, List, Cell, AsyncFrame)
 *   2. `crates/taut-rt/c/taut_portable_core.c` (Text helpers, IEEE-754 parse/format, bitops, Bytes, BytesSlice, GPU stubs)
 *
 * Only Wasm32-specific platform primitives live in this shell:
 *   - Trap & zero-import stdout capture buffer (`readStdout`/`clearStdout`)
 *   - Wasm32 linear-memory `TautBuf` (backed by `wasm_big_alloc`/`wasm_big_free`)
 *   - Freestanding zero-libc transcendentals (`exp`, `log`, `pow`, `sin`, `cos`, `tanh`, `sqrt`)
 *   - JS/TS <-> Wasm32 linear-memory bridge exports
 */

#ifndef TAUT_PERCEUS_CORE_INCLUDED
#  define TAUT_TARGET_WASM32 1
#  include "../../../taut-rt/c/taut_perceus_core.c"
#endif

#ifndef TAUT_PORTABLE_CORE_INCLUDED
#  include "../../../taut-rt/c/taut_portable_core.c"
#endif

void taut_rt_assert_fail(int64_t line) { (void)line; __builtin_trap(); }
void taut_trace_push(int64_t f, int64_t fi, int64_t l) { (void)f; (void)fi; (void)l; }
void taut_trace_pop(void) {}
int64_t taut_rt_panic(int64_t m, int64_t fi, int64_t l) { (void)m; (void)fi; (void)l; __builtin_trap(); }
void taut_rt_overflow_trap(int64_t line) { (void)line; __builtin_trap(); }
int64_t taut_tg_host_unsupported(int64_t op_name) { (void)op_name; __builtin_trap(); return 0; }

/* Zero-import Wasm32 stdout capture buffer (outside Perceus g_live tracking). */
static uint8_t* g_wasm_stdout = NULL;
static uint32_t g_wasm_stdout_len = 0;
static uint32_t g_wasm_stdout_cap = 0;

static void wasm_stdout_append(const void* data, size_t n) {
    if (n == 0) return;
    if ((uint64_t)g_wasm_stdout_len + (uint64_t)n > (uint64_t)g_wasm_stdout_cap) {
        uint32_t nc = g_wasm_stdout_cap ? g_wasm_stdout_cap * 2 : 256;
        while ((uint64_t)nc < (uint64_t)g_wasm_stdout_len + (uint64_t)n) nc *= 2;
        uint8_t* nb = (uint8_t*)wasm_big_alloc((size_t)nc);
        if (g_wasm_stdout && g_wasm_stdout_len > 0) {
            memcpy(nb, g_wasm_stdout, (size_t)g_wasm_stdout_len);
        }
        if (g_wasm_stdout) wasm_big_free(g_wasm_stdout, (size_t)g_wasm_stdout_cap);
        g_wasm_stdout = nb;
        g_wasm_stdout_cap = nc;
    }
    memcpy(g_wasm_stdout + g_wasm_stdout_len, data, n);
    g_wasm_stdout_len += (uint32_t)n;
}

static void wasm_stdout_append_i64(int64_t v) {
    char tmp[32];
    int n = 0;
    uint64_t uv;
    if (v < 0) {
        wasm_stdout_append("-", 1);
        uv = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        uv = (uint64_t)v;
    }
    if (uv == 0) {
        tmp[n++] = '0';
    } else {
        while (uv > 0) {
            tmp[n++] = (char)('0' + (uv % 10));
            uv /= 10;
        }
        for (int a = 0, b = n - 1; a < b; a++, b--) {
            char c = tmp[a]; tmp[a] = tmp[b]; tmp[b] = c;
        }
    }
    wasm_stdout_append(tmp, (size_t)n);
}

int64_t taut_rt_print_int_part(int64_t v) { wasm_stdout_append_i64(v); return v; }
int64_t taut_rt_print_int(int64_t v) { wasm_stdout_append_i64(v); wasm_stdout_append("\n", 1); return v; }
int64_t taut_rt_print_float_part(int64_t bits) {
    int64_t t = taut_float_to_text(bits);
    if (t) { TautObj* h = (TautObj*)(uintptr_t)t; wasm_stdout_append(h->fields, (size_t)h->len); taut_rc_dec(t); }
    return 0;
}
int64_t taut_rt_print_float(int64_t bits) { taut_rt_print_float_part(bits); wasm_stdout_append("\n", 1); return 0; }
int64_t taut_rt_print_bool_part(int64_t v) {
    if (v) wasm_stdout_append("true", 4); else wasm_stdout_append("false", 5);
    return 0;
}
int64_t taut_rt_print_bool(int64_t v) { taut_rt_print_bool_part(v); wasm_stdout_append("\n", 1); return 0; }
int64_t taut_rt_print_text_part(int64_t s) {
    if (s) { TautObj* h = (TautObj*)(uintptr_t)s; wasm_stdout_append(h->fields, (size_t)h->len); }
    return 0;
}
int64_t taut_rt_print_text(int64_t s) { taut_rt_print_text_part(s); wasm_stdout_append("\n", 1); return 0; }

/* Wasm32 linear-memory `TautBuf` (free-list recycled via `wasm_big_alloc`/`wasm_big_free`). */
typedef struct { uint8_t* data; uint32_t _pad0; uint64_t len; uint64_t cap; } TautBuf;
static TautBuf* g_buf_fl = NULL;

int64_t taut_buf_new(void) {
    TautBuf* b;
    if (g_buf_fl) {
        b = g_buf_fl;
        g_buf_fl = *(TautBuf**)b;
    } else {
        b = (TautBuf*)wasm_alloc(sizeof(TautBuf));
    }
    b->_pad0 = 0; b->cap = 128; b->len = 0; b->data = (uint8_t*)wasm_big_alloc(128);
    return (int64_t)(uintptr_t)b;
}

static void wasm_buf_grow(TautBuf* b, uint64_t need) {
    uint64_t old_cap = b->cap;
    uint64_t nc = old_cap * 2;
    while (nc < need) nc *= 2;
    uint8_t* nd = (uint8_t*)wasm_big_alloc((size_t)nc);
    if (b->len > 0) memcpy(nd, b->data, (size_t)b->len);
    wasm_big_free(b->data, (size_t)old_cap);
    b->data = nd; b->cap = nc;
}

int64_t taut_buf_push_str(int64_t h, int64_t s) {
    if (h == 0 || s == 0) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    size_t n = (size_t)hdr->len;
    if (b->len + n > b->cap) wasm_buf_grow(b, b->len + n);
    if (n > 0) memcpy(b->data + b->len, hdr->fields, n);
    b->len += n;
    return (int64_t)b->len;
}

int64_t taut_buf_push_slice(int64_t h, int64_t s, int64_t start, int64_t end) {
    if (h == 0 || s == 0) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    int64_t slen = hdr->len;
    int64_t st = start < 0 ? 0 : (start > slen ? slen : start);
    int64_t en = end < 0 ? 0 : (end > slen ? slen : end);
    if (en > st) {
        size_t n = (size_t)(en - st);
        if (b->len + n > b->cap) wasm_buf_grow(b, b->len + n);
        memcpy(b->data + b->len, (const uint8_t*)hdr->fields + st, n);
        b->len += n;
    }
    return (int64_t)b->len;
}

int64_t taut_buf_push_bytes_range(int64_t h, int64_t bytes_obj, int64_t start, int64_t end) {
    return taut_buf_push_slice(h, bytes_obj, start, end);
}

int64_t taut_buf_push_byte(int64_t h, int64_t bv) {
    if (h == 0) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    if (b->len + 1 > b->cap) wasm_buf_grow(b, b->len + 1);
    b->data[b->len++] = (uint8_t)(bv & 0xFF);
    return (int64_t)b->len;
}

int64_t taut_buf_finish(int64_t h) {
    if (h == 0) return taut_text_new(0, 0);
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    int64_t res = taut_text_new((int64_t)(uintptr_t)b->data, (int64_t)b->len);
    wasm_big_free(b->data, (size_t)b->cap);
    *(TautBuf**)b = g_buf_fl;
    g_buf_fl = b;
    return res;
}

/* Freestanding zero-libc math for standalone wasm32-unknown-unknown (no WASI_SYSROOT required). */
static inline float tn_f32_arg(int64_t bits) {
    union { uint32_t bits; float value; } u = { .bits = (uint32_t)bits };
    return u.value;
}
static inline int64_t tn_f32_result(float value) {
    union { uint32_t bits; float value; } u = { .value = value };
    return u.bits;
}
static double tn_wasm_expd(double x) {
    if (x != x) return x;
    if (x < -709.0) return 0.0;
    if (x > 709.78) { union { uint64_t u; double d; } inf = { .u = 0x7FF0000000000000ULL }; return inf.d; }
    double kd = x * 1.44269504088896340736;
    int64_t k = (int64_t)(kd >= 0.0 ? (kd + 0.5) : (kd - 0.5));
    double r = x - (double)k * 0.69314718055994530942;
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (0.16666666666666666 + r * (0.041666666666666664
        + r * (0.008333333333333333 + r * (0.001388888888888889 + r * 0.0001984126984126984))))));
    int64_t ek = k + 1023;
    if (ek <= 0) return 0.0;
    if (ek >= 2047) { union { uint64_t u; double d; } inf = { .u = 0x7FF0000000000000ULL }; return inf.d; }
    union { uint64_t u; double d; } sc = { .u = ((uint64_t)ek) << 52 };
    return p * sc.d;
}
static double tn_wasm_logd(double x) {
    if (x != x || x < 0.0) { union { uint64_t u; double d; } qnan = { .u = 0x7FF8000000000000ULL }; return qnan.d; }
    if (x == 0.0) { union { uint64_t u; double d; } ninf = { .u = 0xFFF0000000000000ULL }; return ninf.d; }
    union { uint64_t u; double d; } ux = { .d = x };
    int64_t e = (int64_t)((ux.u >> 52) & 0x7FFULL) - 1023;
    ux.u = (ux.u & 0x000FFFFFFFFFFFFFULL) | 0x3FF0000000000000ULL;
    double m = ux.d;
    if (m >= 1.4142135623730950488) { m *= 0.5; e += 1; }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double ln_m = 2.0 * t * (1.0 + t2 * (0.3333333333333333 + t2 * (0.2 + t2 * (0.14285714285714285
        + t2 * (0.1111111111111111 + t2 * (0.09090909090909091 + t2 * 0.07692307692307693))))));
    return ln_m + (double)e * 0.69314718055994530942;
}
static float tn_wasm_expf(float x) { return (float)tn_wasm_expd((double)x); }
static float tn_wasm_powf(float a, float b) {
    if (a != a || b != b) { union { uint32_t u; float f; } qnan = { .u = 0x7FC00000u }; return qnan.f; }
    if (b == 0.0f || a == 1.0f) return 1.0f;
    if (a == 0.0f) {
        if (b > 0.0f) return 0.0f;
        union { uint32_t u; float f; } inf = { .u = 0x7F800000u };
        return inf.f;
    }
    if (a < 0.0f) {
        double bd = (double)b;
        double tr = (double)(int64_t)bd;
        if (bd != tr) { union { uint32_t u; float f; } qnan = { .u = 0x7FC00000u }; return qnan.f; }
        double mag = tn_wasm_expd(bd * tn_wasm_logd(-(double)a));
        return (((int64_t)bd) & 1) ? (float)(-mag) : (float)mag;
    }
    return (float)tn_wasm_expd((double)b * tn_wasm_logd((double)a));
}
static float tn_wasm_sincosf(float x, int is_cos) {
    double xd = (double)x;
    const double two_pi = 6.2831853071795864769;
    const double inv_two_pi = 0.15915494309189533577;
    const double pi = 3.14159265358979323846;
    const double half_pi = 1.57079632679489661923;
    double kd = xd * inv_two_pi;
    int64_t k = (int64_t)(kd >= 0.0 ? (kd + 0.5) : (kd - 0.5));
    double r = xd - (double)k * two_pi;
    if (is_cos) r += half_pi;
    if (r > pi) r -= two_pi;
    if (r < -pi) r += two_pi;
    if (r > half_pi) { r = pi - r; }
    else if (r < -half_pi) { r = -pi - r; }
    double r2 = r * r;
    double s = r * (1.0 + r2 * (-0.16666666666666666 + r2 * (0.008333333333333333 + r2 * (-0.0001984126984126984 + r2 * 2.7557319223985893e-6))));
    return (float)s;
}
static float tn_wasm_tanhf(float x) {
    if (x != x) return x;
    if (x > 10.0f) return 1.0f;
    if (x < -10.0f) return -1.0f;
    double e2 = tn_wasm_expd(2.0 * (double)x);
    return (float)((e2 - 1.0) / (e2 + 1.0));
}
int64_t taut_gpu_exp(int64_t x) { return tn_f32_result(tn_wasm_expf(tn_f32_arg(x))); }
int64_t taut_gpu_sqrt(int64_t x) { return tn_f32_result(__builtin_sqrtf(tn_f32_arg(x))); }
int64_t taut_gpu_rsqrt(int64_t x) { return tn_f32_result(1.0f / __builtin_sqrtf(tn_f32_arg(x))); }
int64_t taut_gpu_cos(int64_t x) { return tn_f32_result(tn_wasm_sincosf(tn_f32_arg(x), 1)); }
int64_t taut_gpu_sin(int64_t x) { return tn_f32_result(tn_wasm_sincosf(tn_f32_arg(x), 0)); }
int64_t taut_gpu_pow(int64_t a, int64_t b) { return tn_f32_result(tn_wasm_powf(tn_f32_arg(a), tn_f32_arg(b))); }
int64_t taut_gpu_tanh(int64_t x) { return tn_f32_result(tn_wasm_tanhf(tn_f32_arg(x))); }
static inline double tn_f64_arg(int64_t bits) {
    union { uint64_t u; double d; } v = { .u = (uint64_t)bits };
    return v.d;
}
static inline int64_t tn_f64_result(double value) {
    union { uint64_t u; double d; } v = { .d = value };
    return (int64_t)v.u;
}
static double tn_wasm_sincosd(double xd, int is_cos) {
    const double two_pi = 6.2831853071795864769;
    const double inv_two_pi = 0.15915494309189533577;
    const double pi = 3.14159265358979323846;
    const double half_pi = 1.57079632679489661923;
    double kd = xd * inv_two_pi;
    int64_t k = (int64_t)(kd >= 0.0 ? (kd + 0.5) : (kd - 0.5));
    double r = xd - (double)k * two_pi;
    if (is_cos) r += half_pi;
    if (r > pi) r -= two_pi;
    if (r < -pi) r += two_pi;
    if (r > half_pi) { r = pi - r; }
    else if (r < -half_pi) { r = -pi - r; }
    double r2 = r * r;
    return r * (1.0 + r2 * (-0.16666666666666666 + r2 * (0.008333333333333333 + r2 * (-0.0001984126984126984 + r2 * 2.7557319223985893e-6))));
}
static double tn_wasm_powd(double a, double b) {
    if (a != a || b != b) { union { uint64_t u; double d; } qnan = { .u = 0x7FF8000000000000ULL }; return qnan.d; }
    if (b == 0.0 || a == 1.0) return 1.0;
    if (a == 0.0) {
        if (b > 0.0) return 0.0;
        union { uint64_t u; double d; } inf = { .u = 0x7FF0000000000000ULL };
        return inf.d;
    }
    if (a < 0.0) {
        double tr = (double)(int64_t)b;
        if (b != tr) { union { uint64_t u; double d; } qnan = { .u = 0x7FF8000000000000ULL }; return qnan.d; }
        double mag = tn_wasm_expd(b * tn_wasm_logd(-a));
        return (((int64_t)b) & 1) ? -mag : mag;
    }
    return tn_wasm_expd(b * tn_wasm_logd(a));
}
static double tn_wasm_tanhd(double x) {
    if (x != x) return x;
    if (x > 20.0) return 1.0;
    if (x < -20.0) return -1.0;
    double e2 = tn_wasm_expd(2.0 * x);
    return (e2 - 1.0) / (e2 + 1.0);
}
int64_t taut_math_sqrt(int64_t x) { return tn_f64_result(__builtin_sqrt(tn_f64_arg(x))); }
int64_t taut_math_exp(int64_t x) { return tn_f64_result(tn_wasm_expd(tn_f64_arg(x))); }
int64_t taut_math_log(int64_t x) { return tn_f64_result(tn_wasm_logd(tn_f64_arg(x))); }
int64_t taut_math_sin(int64_t x) { return tn_f64_result(tn_wasm_sincosd(tn_f64_arg(x), 0)); }
int64_t taut_math_cos(int64_t x) { return tn_f64_result(tn_wasm_sincosd(tn_f64_arg(x), 1)); }
int64_t taut_math_tanh(int64_t x) { return tn_f64_result(tn_wasm_tanhd(tn_f64_arg(x))); }
int64_t taut_math_pow(int64_t a, int64_t b) { return tn_f64_result(tn_wasm_powd(tn_f64_arg(a), tn_f64_arg(b))); }
int64_t taut_math_fma(int64_t a, int64_t b, int64_t c) { return tn_f64_result(tn_f64_arg(a) * tn_f64_arg(b) + tn_f64_arg(c)); }
int32_t taut_memcmp_i64(const void* a, const void* b, int64_t n) {
    return (int32_t)memcmp(a, b, (size_t)n);
}

/* ===== JS/TS <-> Wasm32 Linear Memory Bridge Exports ===== */
__attribute__((export_name("taut_wasm_live_objects")))
int64_t taut_wasm_live_objects(void) { return g_live; }

__attribute__((export_name("taut_wasm_allocs")))
int64_t taut_wasm_allocs(void) { return g_allocs; }

__attribute__((export_name("taut_wasm_alloc_bytes")))
int32_t taut_wasm_alloc_bytes(int32_t n) { return (int32_t)(uintptr_t)wasm_alloc((size_t)(n < 1 ? 1 : n)); }

__attribute__((export_name("taut_wasm_text_from_mem")))
int64_t taut_wasm_text_from_mem(int32_t ptr, int32_t len) { return taut_text_new((int64_t)(uint32_t)ptr, (int64_t)len); }

__attribute__((export_name("taut_wasm_bytes_from_mem")))
int64_t taut_wasm_bytes_from_mem(int32_t ptr, int32_t len) {
    if (len < 0) len = 0;
    int64_t words = ((int64_t)len + 7) / 8; if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(10, (int64_t)len, words);
    if (len > 0 && ptr != 0) memcpy(obj->fields, (const void*)(uintptr_t)(uint32_t)ptr, (size_t)len);
    return (int64_t)(uintptr_t)obj;
}

__attribute__((export_name("taut_wasm_text_ptr")))
int32_t taut_wasm_text_ptr(int64_t handle) {
    return handle == 0 ? 0 : (int32_t)(uintptr_t)((TautObj*)(uintptr_t)handle)->fields;
}

__attribute__((export_name("taut_wasm_text_len")))
int32_t taut_wasm_text_len(int64_t handle) {
    return handle == 0 ? 0 : (int32_t)((TautObj*)(uintptr_t)handle)->len;
}

__attribute__((export_name("taut_wasm_alloc_text_obj")))
int64_t taut_wasm_alloc_text_obj(int32_t len) {
    if (len < 0) len = 0;
    int64_t words = ((int64_t)len + 8) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(5, (int64_t)len, words);
    ((uint8_t*)obj->fields)[len] = 0;
    return (int64_t)(uintptr_t)obj;
}

__attribute__((export_name("taut_wasm_alloc_bytes_obj")))
int64_t taut_wasm_alloc_bytes_obj(int32_t len) {
    if (len < 0) len = 0;
    int64_t words = ((int64_t)len + 7) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(10, (int64_t)len, words);
    return (int64_t)(uintptr_t)obj;
}

__attribute__((export_name("taut_wasm_alloc_f32_list")))
int64_t taut_wasm_alloc_f32_list(int32_t len) {
    return taut_flat_list_filled((int64_t)(len < 0 ? 0 : len), 4, 0);
}

__attribute__((export_name("taut_wasm_alloc_i32_list")))
int64_t taut_wasm_alloc_i32_list(int32_t len) {
    return taut_flat_list_filled((int64_t)(len < 0 ? 0 : len), 4, 0);
}

__attribute__((export_name("taut_wasm_heap_bytes")))
int32_t taut_wasm_heap_bytes(void) {
    wasm_heap_init();
    return (int32_t)(g_heap_ptr - (uintptr_t)&__heap_base);
}

__attribute__((export_name("taut_wasm_rc_dec")))
void taut_wasm_rc_dec(int64_t handle) { taut_rc_dec(handle); }

/* Mutable 1-slot Perceus RC box for zero-COW `inout` handle parameters across JS <-> Wasm32.
 * Takes ownership of `handle` (rc stays 1 = unique!) and frees it automatically on `taut_wasm_rc_dec(box)`. */
__attribute__((export_name("taut_wasm_box_handle")))
int64_t taut_wasm_box_handle(int64_t handle) {
    int64_t box = taut_rc_alloc(24, 1);
    TautObj* hdr = (TautObj*)(uintptr_t)box;
    hdr->rc_mask = 1ULL;
    hdr->fields[0] = handle;
    return box;
}

__attribute__((export_name("taut_wasm_box_slot")))
int64_t taut_wasm_box_slot(int64_t box) {
    if (box == 0) return 0;
    return (int64_t)(uintptr_t)&((TautObj*)(uintptr_t)box)->fields[0];
}

__attribute__((export_name("taut_wasm_stdout_ptr")))
int32_t taut_wasm_stdout_ptr(void) {
    return g_wasm_stdout ? (int32_t)(uintptr_t)g_wasm_stdout : 0;
}

__attribute__((export_name("taut_wasm_stdout_len")))
int32_t taut_wasm_stdout_len(void) {
    return (int32_t)g_wasm_stdout_len;
}

__attribute__((export_name("taut_wasm_stdout_clear")))
void taut_wasm_stdout_clear(void) {
    g_wasm_stdout_len = 0;
}
