/* ===== Taut Unified C11 SIMD, IEEE-754 Float16/BFloat16 & Volatile Memory Runtime =====
 * Single source of truth shared between Cranelift JIT (`crates/taut-rt`) and non-Pure-Taut
 * fallback targets (`TAUT_RT_LEGACY_C_PAL=1`, 32-bit hosted AOT). Hosted 64-bit AOT/Kova
 * uses Pure-Taut `packages/taut-rt/core/simd_core.taut` (`TAUT_RT_PURE_TAUT_CORE`).
 */

#ifndef TAUT_SIMD_RT_INCLUDED
#define TAUT_SIMD_RT_INCLUDED 1

/* 1. Volatile MMIO Load/Store Primitives (always compiled for hosted AOT & JIT) */
int64_t taut_volatile_read(int64_t ptr, int64_t width_signed) {
    if (ptr == 0) return 0;
    uintptr_t p = (uintptr_t)ptr;
    switch (width_signed) {
        case 1:  return (int64_t)(*(const volatile uint8_t*)p);
        case -1: return (int64_t)(*(const volatile int8_t*)p);
        case 2:  return (int64_t)(*(const volatile uint16_t*)p);
        case -2: return (int64_t)(*(const volatile int16_t*)p);
        case 4:  return (int64_t)(*(const volatile uint32_t*)p);
        case -4: return (int64_t)(*(const volatile int32_t*)p);
        default: return *(const volatile int64_t*)p;
    }
}

int64_t taut_volatile_write(int64_t addr, int64_t val, int64_t width) {
    if (addr == 0) return 0;
    uintptr_t a = (uintptr_t)addr;
    switch (width) {
        case 1: *(volatile uint8_t*)a = (uint8_t)val; break;
        case 2: *(volatile uint16_t*)a = (uint16_t)val; break;
        case 4: *(volatile uint32_t*)a = (uint32_t)val; break;
        default: *(volatile int64_t*)a = val; break;
    }
    return 0;
}

#ifndef TAUT_RT_PURE_TAUT_CORE

static inline uint32_t taut_f32_to_bits(float f) { uint32_t u; TAUT_MEMCPY(&u, &f, 4); return u; }
static inline float taut_bits_to_f32(uint32_t u) { float f; TAUT_MEMCPY(&f, &u, 4); return f; }
static inline uint64_t taut_f64_to_bits(double d) { uint64_t u; TAUT_MEMCPY(&u, &d, 8); return u; }
static inline double taut_bits_to_f64(uint64_t u) { double d; TAUT_MEMCPY(&d, &u, 8); return d; }

/* 2. IEEE-754 Float16 / BFloat16 Conversions (delegated to verified `taut_rt_core_gen.h`) */
int64_t taut_f64_to_f16(int64_t bits) {
    float f = (float)taut_bits_to_f64((uint64_t)bits);
    return (int64_t)taut_rt_core_f32_bits_to_f16((int64_t)taut_f32_to_bits(f));
}
int64_t taut_f16_to_f64(int64_t bits) {
    float f = taut_bits_to_f32((uint32_t)taut_rt_core_f16_bits_to_f32((int64_t)((uint64_t)bits & 0xFFFFu)));
    return (int64_t)taut_f64_to_bits((double)f);
}
int64_t taut_f64_to_bf16(int64_t bits) {
    float f = (float)taut_bits_to_f64((uint64_t)bits);
    return (int64_t)taut_rt_core_f32_bits_to_bf16((int64_t)taut_f32_to_bits(f));
}
int64_t taut_bf16_to_f64(int64_t bits) {
    float f = taut_bits_to_f32((uint32_t)taut_rt_core_bf16_bits_to_f32((int64_t)((uint64_t)bits & 0xFFFFu)));
    return (int64_t)taut_f64_to_bits((double)f);
}

/* 3. SIMD Vector Runtime Primitives (50 Functions, TAG_SIMD = 16) */
static inline TautObj* taut_simd_alloc(size_t byte_size) {
    int64_t words = (int64_t)((byte_size + 7u) / 8u);
    return taut_rc_alloc_raw(16, (int64_t)byte_size, words < 1 ? 1 : words);
}

#define TAUT_DEF_SIMD_FLOAT_OPS(pfx, T, B, N, TO_BITS, FMIN, FMAX, FMA) \
    int64_t taut_simd_##pfx##_lane(int64_t vec, int64_t idx) { \
        if (vec == 0 || idx < 0 || idx >= (N)) return 0; \
        B vals[N]; TAUT_MEMCPY(vals, ((TautObj*)(uintptr_t)vec)->fields, sizeof(vals)); \
        return (int64_t)vals[idx]; \
    } \
    int64_t taut_simd_##pfx##_binop(int64_t a, int64_t b, int64_t op) { \
        TautObj* out = taut_simd_alloc(sizeof(T) * (N)); \
        T fa[N], fb[N], fo[N]; \
        TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, sizeof(fa)); \
        TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, sizeof(fb)); \
        for (int i = 0; i < (N); i++) { \
            T x = fa[i], y = fb[i]; \
            fo[i] = op == 0 ? x + y : op == 1 ? x - y : op == 2 ? x * y : op == 3 ? x / y : op == 4 ? FMIN(x, y) : FMAX(x, y); \
        } \
        TAUT_MEMCPY(out->fields, fo, sizeof(fo)); \
        return (int64_t)(uintptr_t)out; \
    } \
    int64_t taut_simd_##pfx##_fma(int64_t a, int64_t b, int64_t c) { \
        TautObj* out = taut_simd_alloc(sizeof(T) * (N)); \
        T fa[N], fb[N], fc[N], fo[N]; \
        TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, sizeof(fa)); \
        TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, sizeof(fb)); \
        TAUT_MEMCPY(fc, ((TautObj*)(uintptr_t)c)->fields, sizeof(fc)); \
        for (int i = 0; i < (N); i++) fo[i] = FMA(fa[i], fb[i], fc[i]); \
        TAUT_MEMCPY(out->fields, fo, sizeof(fo)); \
        return (int64_t)(uintptr_t)out; \
    } \
    int64_t taut_simd_##pfx##_reduce_sum(int64_t v) { \
        if (v == 0) return 0; \
        T f[N]; TAUT_MEMCPY(f, ((TautObj*)(uintptr_t)v)->fields, sizeof(f)); \
        T s = 0; for (int i = 0; i < (N); i++) s += f[i]; \
        return (int64_t)TO_BITS(s); \
    } \
    int64_t taut_simd_##pfx##_dot(int64_t a, int64_t b) { \
        T fa[N], fb[N]; \
        TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, sizeof(fa)); \
        TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, sizeof(fb)); \
        T s = 0; for (int i = 0; i < (N); i++) s += fa[i] * fb[i]; \
        return (int64_t)TO_BITS(s); \
    } \
    int64_t taut_simd_##pfx##_select(int64_t mask, int64_t a, int64_t b) { \
        TautObj* out = taut_simd_alloc(sizeof(B) * (N)); \
        B ua[N], ub[N], uo[N]; \
        TAUT_MEMCPY(ua, ((TautObj*)(uintptr_t)a)->fields, sizeof(ua)); \
        TAUT_MEMCPY(ub, ((TautObj*)(uintptr_t)b)->fields, sizeof(ub)); \
        for (int i = 0; i < (N); i++) uo[i] = (((uint64_t)mask >> i) & 1u) ? ua[i] : ub[i]; \
        TAUT_MEMCPY(out->fields, uo, sizeof(uo)); \
        return (int64_t)(uintptr_t)out; \
    }

TAUT_DEF_SIMD_FLOAT_OPS(f32x4, float, uint32_t, 4, taut_f32_to_bits, fminf, fmaxf, fmaf)
TAUT_DEF_SIMD_FLOAT_OPS(f32x8, float, uint32_t, 8, taut_f32_to_bits, fminf, fmaxf, fmaf)
TAUT_DEF_SIMD_FLOAT_OPS(f64x4, double, uint64_t, 4, taut_f64_to_bits, fmin, fmax, fma)

int64_t taut_simd_f32x4_new(int64_t a, int64_t b, int64_t c, int64_t d) {
    TautObj* obj = taut_simd_alloc(16);
    uint32_t vals[4] = { (uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d };
    TAUT_MEMCPY(obj->fields, vals, 16);
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_simd_f32x4_splat(int64_t v) { return taut_simd_f32x4_new(v, v, v, v); }

int64_t taut_simd_f32x8_splat(int64_t v) {
    TautObj* out = taut_simd_alloc(32);
    uint32_t u = (uint32_t)v, uo[8] = { u, u, u, u, u, u, u, u };
    TAUT_MEMCPY(out->fields, uo, 32);
    return (int64_t)(uintptr_t)out;
}
int64_t taut_simd_f32x8_from_halves(int64_t lo, int64_t hi) {
    TautObj* out = taut_simd_alloc(32);
    uint8_t* po = (uint8_t*)(out->fields);
    TAUT_MEMCPY(po, ((TautObj*)(uintptr_t)lo)->fields, 16);
    TAUT_MEMCPY(po + 16, ((TautObj*)(uintptr_t)hi)->fields, 16);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f64x4_new(int64_t a, int64_t b, int64_t c, int64_t d) {
    TautObj* obj = taut_simd_alloc(32);
    obj->fields[0] = a; obj->fields[1] = b; obj->fields[2] = c; obj->fields[3] = d;
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_simd_f64x4_splat(int64_t v) { return taut_simd_f64x4_new(v, v, v, v); }

#define TAUT_DEF_SIMD_F32_LOAD(N) \
    int64_t taut_simd_f32x##N##_load(int64_t xs, int64_t off) { \
        TautObj* out = taut_simd_alloc((N) * 4u); \
        float fo[N] = { 0 }; \
        if (xs != 0 && off >= 0) { \
            TautObj* hdr = (TautObj*)(uintptr_t)xs; \
            int64_t len = hdr->len > 0 ? hdr->len : 0; \
            if (off < len) { \
                int64_t avail = len - off; if (avail > (N)) avail = (N); \
                if (hdr->tag == 19) TAUT_MEMCPY(fo, ((const uint8_t*)hdr->fields) + (size_t)off * 4u, (size_t)avail * 4u); \
                else for (int64_t i = 0; i < avail; i++) fo[i] = taut_bits_to_f32((uint32_t)hdr->fields[off + i]); \
            } \
        } \
        TAUT_MEMCPY(out->fields, fo, sizeof(fo)); \
        return (int64_t)(uintptr_t)out; \
    }
TAUT_DEF_SIMD_F32_LOAD(4)
TAUT_DEF_SIMD_F32_LOAD(8)

int64_t taut_simd_f64x4_load(int64_t xs, int64_t off) {
    TautObj* out = taut_simd_alloc(32);
    double dout[4] = { 0 };
    if (xs != 0 && off >= 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)xs;
        int64_t len = hdr->len > 0 ? hdr->len : 0;
        if (off < len) {
            int64_t avail = len - off; if (avail > 4) avail = 4;
            TAUT_MEMCPY(dout, &hdr->fields[off], (size_t)avail * sizeof(double));
        }
    }
    TAUT_MEMCPY(out->fields, dout, 32);
    return (int64_t)(uintptr_t)out;
}

#define TAUT_DEF_SIMD_INT4(pfx, S, U) \
    int64_t taut_simd_##pfx##_new(int64_t a, int64_t b, int64_t c, int64_t d) { \
        TautObj* obj = taut_simd_alloc(sizeof(S) * 4u); \
        S vals[4] = { (S)a, (S)b, (S)c, (S)d }; \
        TAUT_MEMCPY(obj->fields, vals, sizeof(vals)); \
        return (int64_t)(uintptr_t)obj; \
    } \
    int64_t taut_simd_##pfx##_splat(int64_t v) { return taut_simd_##pfx##_new(v, v, v, v); } \
    int64_t taut_simd_##pfx##_lane(int64_t vec, int64_t idx) { \
        if (vec == 0 || idx < 0 || idx >= 4) return 0; \
        S vals[4]; TAUT_MEMCPY(vals, ((TautObj*)(uintptr_t)vec)->fields, sizeof(vals)); \
        return (int64_t)vals[idx]; \
    } \
    int64_t taut_simd_##pfx##_binop(int64_t a, int64_t b, int64_t op) { \
        TautObj* out = taut_simd_alloc(sizeof(U) * 4u); \
        U ua[4], ub[4], uo[4]; \
        TAUT_MEMCPY(ua, ((TautObj*)(uintptr_t)a)->fields, sizeof(ua)); \
        TAUT_MEMCPY(ub, ((TautObj*)(uintptr_t)b)->fields, sizeof(ub)); \
        for (int i = 0; i < 4; i++) uo[i] = op == 0 ? (ua[i] + ub[i]) : op == 1 ? (ua[i] - ub[i]) : (ua[i] * ub[i]); \
        TAUT_MEMCPY(out->fields, uo, sizeof(uo)); \
        return (int64_t)(uintptr_t)out; \
    } \
    int64_t taut_simd_##pfx##_reduce_sum(int64_t v) { \
        if (v == 0) return 0; \
        U u[4]; TAUT_MEMCPY(u, ((TautObj*)(uintptr_t)v)->fields, sizeof(u)); \
        return (int64_t)(S)(u[0] + u[1] + u[2] + u[3]); \
    }
TAUT_DEF_SIMD_INT4(i32x4, int32_t, uint32_t)
TAUT_DEF_SIMD_INT4(i64x4, int64_t, uint64_t)

int64_t taut_simd_u8x16_splat(int64_t v) {
    TautObj* obj = taut_simd_alloc(16);
    TAUT_MEMSET(obj->fields, (int)((uint64_t)v & 0xFFu), 16);
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_simd_u8x16_lane(int64_t vec, int64_t idx) {
    return (vec == 0 || idx < 0 || idx >= 16) ? 0 : (int64_t)((const uint8_t*)(((TautObj*)(uintptr_t)vec)->fields))[idx];
}
int64_t taut_simd_u8x16_set_lane(int64_t vec, int64_t idx, int64_t val) {
    int64_t uniq = taut_rc_ensure_unique(vec);
    if (uniq != 0 && idx >= 0 && idx < 16) ((uint8_t*)(((TautObj*)(uintptr_t)uniq)->fields))[idx] = (uint8_t)val;
    return uniq;
}
int64_t taut_simd_u8x16_binop(int64_t a, int64_t b, int64_t op) {
    TautObj* out = taut_simd_alloc(16);
    const uint8_t* pa = (const uint8_t*)(((TautObj*)(uintptr_t)a)->fields);
    const uint8_t* pb = (const uint8_t*)(((TautObj*)(uintptr_t)b)->fields);
    uint8_t* po = (uint8_t*)(out->fields);
    for (int i = 0; i < 16; i++) po[i] = (uint8_t)(op == 0 ? (pa[i] + pb[i]) : op == 1 ? (pa[i] - pb[i]) : (pa[i] ^ pb[i]));
    return (int64_t)(uintptr_t)out;
}
int64_t taut_simd_u8x16_reduce_sum(int64_t v) {
    if (v == 0) return 0;
    const uint8_t* p = (const uint8_t*)(((TautObj*)(uintptr_t)v)->fields);
    int64_t s = 0; for (int i = 0; i < 16; i++) s += (int64_t)p[i];
    return s;
}

static inline int64_t taut_simd_bytes_cmp_mask16_impl(int64_t buf, int64_t off, int64_t target, int mode) {
    if (buf == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)buf;
    int64_t len = hdr->len > 0 ? hdr->len : 0;
    if (off > len || (len - off) < 16) return 0;
    const uint8_t* p = ((const uint8_t*)hdr->fields) + (size_t)off;
    uint8_t t = (uint8_t)((uint64_t)target & 0xFFu);
    int64_t mask = 0;
    for (int i = 0; i < 16; i++) {
        if ((mode == 0 && p[i] == t) || (mode == 1 && p[i] < t) || (mode == 2 && p[i] > t)) mask |= (1LL << i);
    }
    return mask;
}
int64_t taut_simd_bytes_cmpeq_mask16(int64_t buf, int64_t off, int64_t target) { return taut_simd_bytes_cmp_mask16_impl(buf, off, target, 0); }
int64_t taut_simd_bytes_cmplt_mask16(int64_t buf, int64_t off, int64_t bound)  { return taut_simd_bytes_cmp_mask16_impl(buf, off, bound, 1); }
int64_t taut_simd_bytes_cmpgt_mask16(int64_t buf, int64_t off, int64_t bound)  { return taut_simd_bytes_cmp_mask16_impl(buf, off, bound, 2); }

int64_t taut_simd_u8x16_load_bytes(int64_t buf, int64_t off) {
    TautObj* out = taut_simd_alloc(16);
    uint8_t* po = (uint8_t*)(out->fields);
    TAUT_MEMSET(po, 0, 16);
    if (buf != 0 && off >= 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)buf;
        int64_t len = hdr->len > 0 ? hdr->len : 0;
        if (off < len) {
            int64_t avail = len - off; if (avail > 16) avail = 16;
            TAUT_MEMCPY(po, ((const uint8_t*)hdr->fields) + (size_t)off, (size_t)avail);
        }
    }
    return (int64_t)(uintptr_t)out;
}
int64_t taut_simd_u8x16_cmpeq_mask(int64_t v, int64_t target) {
    if (v == 0) return 0;
    const uint8_t* p = (const uint8_t*)(((TautObj*)(uintptr_t)v)->fields);
    uint8_t t = (uint8_t)target; int64_t m = 0;
    for (int i = 0; i < 16; i++) if (p[i] == t) m |= (1LL << i);
    return m;
}
int64_t taut_simd_u8x16_cmpeq_vec_mask(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    const uint8_t* pa = (const uint8_t*)(((TautObj*)(uintptr_t)a)->fields);
    const uint8_t* pb = (const uint8_t*)(((TautObj*)(uintptr_t)b)->fields);
    int64_t m = 0; for (int i = 0; i < 16; i++) if (pa[i] == pb[i]) m |= (1LL << i);
    return m;
}
int64_t taut_simd_u8x16_cmplt_mask(int64_t v, int64_t bound) {
    if (v == 0) return 0;
    const uint8_t* p = (const uint8_t*)(((TautObj*)(uintptr_t)v)->fields);
    uint8_t b = (uint8_t)bound; int64_t m = 0;
    for (int i = 0; i < 16; i++) if (p[i] < b) m |= (1LL << i);
    return m;
}
int64_t taut_simd_u8x16_shuffle(int64_t table, int64_t indices) {
    TautObj* out = taut_simd_alloc(16);
    uint8_t* po = (uint8_t*)(out->fields);
    TAUT_MEMSET(po, 0, 16);
    if (table != 0 && indices != 0) {
        const uint8_t* pt = (const uint8_t*)(((TautObj*)(uintptr_t)table)->fields);
        const uint8_t* pi = (const uint8_t*)(((TautObj*)(uintptr_t)indices)->fields);
        for (int i = 0; i < 16; i++) po[i] = pi[i] < 16u ? pt[pi[i]] : 0u;
    }
    return (int64_t)(uintptr_t)out;
}
#else
extern int64_t taut_f64_to_f16(int64_t bits);
extern int64_t taut_f16_to_f64(int64_t bits);
extern int64_t taut_f64_to_bf16(int64_t bits);
extern int64_t taut_bf16_to_f64(int64_t bits);
#endif /* !TAUT_RT_PURE_TAUT_CORE */
#endif /* TAUT_SIMD_RT_INCLUDED */
