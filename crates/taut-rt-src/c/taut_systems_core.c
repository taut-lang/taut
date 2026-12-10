/* ===== Taut Unified Native Host Systems Core (C11) =====
 * Single source of truth shared between:
 *   1. Cranelift JIT (`crates/taut-rt/build.rs`, -DTAUT_INCLUDE_SYSTEMS_CORE)
 *   2. Native LLVM AOT (`crates/taut-llvm`, embedded via `taut_rt::SYSTEMS_CORE_C_SRC`)
 *   3. ASan/UBSan & TSan C harnesses (`test_rt_asan.c`, `test_rt_tsan.c`)
 *
 * Composed after `crates/taut-rt/c/taut_portable_core.c` (with `TAUT_PORTABLE_SYSTEMS`),
 * which provides all bitops, F32 parse/format, Bytes, BytesSlice, and GPU scalar stubs.
 *
 * Host-libc / libm-backed primitives:
 *   - Raw heap memory ops (`taut_raw_alloc`, `taut_raw_free`, `taut_raw_memcpy/memset/memcmp`)
 *   - C-string import (`taut_cstr_to_text`)
 *   - Host libm math & GPU math fallbacks (`taut_gpu_*`, `taut_math_*`)
 */

#ifndef TAUT_SYSTEMS_CORE_INCLUDED
#define TAUT_SYSTEMS_CORE_INCLUDED 1

int64_t taut_raw_alloc(int64_t byte_size) {
    size_t bs = (size_t)taut_rt_core_raw_alloc_size(byte_size);
    void* p = calloc(1, bs);
    return (int64_t)(uintptr_t)p;
}

int64_t taut_raw_free(int64_t ptr, int64_t byte_size) {
    (void)byte_size;
    if (ptr != 0) free((void*)(uintptr_t)ptr);
    return 0;
}

int64_t taut_raw_memcpy(int64_t dst, int64_t src, int64_t n) {
    if (dst != 0 && src != 0 && n > 0) {
        memcpy((void*)(uintptr_t)dst, (const void*)(uintptr_t)src, (size_t)n);
    }
    return dst;
}

int64_t taut_raw_memset(int64_t dst, int64_t val, int64_t n) {
    if (dst != 0 && n > 0) {
        memset((void*)(uintptr_t)dst, (int)(val & 0xFF), (size_t)n);
    }
    return dst;
}

int64_t taut_raw_memcmp(int64_t a, int64_t b, int64_t n) {
    if (a == b || n <= 0) return 0;
    if (a == 0) return -1;
    if (b == 0) return 1;
    int c = memcmp((const void*)(uintptr_t)a, (const void*)(uintptr_t)b, (size_t)n);
    return c < 0 ? -1 : (c > 0 ? 1 : 0);
}

static inline float tn_u32_to_f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static inline int64_t tn_f32_to_i64(float f) { uint32_t u; memcpy(&u, &f, 4); return (int64_t)u; }
int64_t taut_gpu_exp(int64_t x) { return tn_f32_to_i64(expf(tn_u32_to_f32((uint32_t)x))); }
int64_t taut_gpu_sqrt(int64_t x) { return tn_f32_to_i64(sqrtf(tn_u32_to_f32((uint32_t)x))); }
int64_t taut_gpu_rsqrt(int64_t x) { return tn_f32_to_i64(1.0f / sqrtf(tn_u32_to_f32((uint32_t)x))); }
int64_t taut_gpu_cos(int64_t x) { return tn_f32_to_i64(cosf(tn_u32_to_f32((uint32_t)x))); }
int64_t taut_gpu_sin(int64_t x) { return tn_f32_to_i64(sinf(tn_u32_to_f32((uint32_t)x))); }
int64_t taut_gpu_pow(int64_t a, int64_t b) { return tn_f32_to_i64(powf(tn_u32_to_f32((uint32_t)a), tn_u32_to_f32((uint32_t)b))); }
int64_t taut_gpu_tanh(int64_t x) { return tn_f32_to_i64(tanhf(tn_u32_to_f32((uint32_t)x))); }

static inline double tn_i64_to_f64(int64_t bits) { double d; memcpy(&d, &bits, 8); return d; }
static inline int64_t tn_f64_to_i64(double d) { int64_t bits; memcpy(&bits, &d, 8); return bits; }
int64_t taut_math_sqrt(int64_t x) { return tn_f64_to_i64(sqrt(tn_i64_to_f64(x))); }
int64_t taut_math_exp(int64_t x) { return tn_f64_to_i64(exp(tn_i64_to_f64(x))); }
int64_t taut_math_log(int64_t x) { return tn_f64_to_i64(log(tn_i64_to_f64(x))); }
int64_t taut_math_sin(int64_t x) { return tn_f64_to_i64(sin(tn_i64_to_f64(x))); }
int64_t taut_math_cos(int64_t x) { return tn_f64_to_i64(cos(tn_i64_to_f64(x))); }
int64_t taut_math_tanh(int64_t x) { return tn_f64_to_i64(tanh(tn_i64_to_f64(x))); }
int64_t taut_math_pow(int64_t a, int64_t b) { return tn_f64_to_i64(pow(tn_i64_to_f64(a), tn_i64_to_f64(b))); }
int64_t taut_math_fma(int64_t a, int64_t b, int64_t c) { return tn_f64_to_i64(fma(tn_i64_to_f64(a), tn_i64_to_f64(b), tn_i64_to_f64(c))); }

int64_t taut_cstr_to_text(int64_t ptr) {
    if (ptr == 0) return taut_text_new(0, 0);
    const char* cs = (const char*)(uintptr_t)ptr;
    return taut_text_new(ptr, (int64_t)strlen(cs));
}

#endif /* TAUT_SYSTEMS_CORE_INCLUDED */
