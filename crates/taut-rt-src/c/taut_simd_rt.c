/* ===== Taut Unified C11 SIMD, IEEE-754 Float16/BFloat16 & Volatile Memory Runtime =====
 * Single source of truth for Cranelift JIT (`crates/taut-rt/build.rs`, -DTAUT_INCLUDE_SIMD)
 * and any target that calls the C runtime helpers instead of lowering SIMD/f16/volatile inline.
 * Compiled as part of `taut_perceus_core.c` so `TautObj` layout and Perceus RC are bit-identical.
 */

/* =========================================================================
 * 1. Volatile Memory Primitives
 * ========================================================================= */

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

int64_t taut_volatile_write(int64_t ptr, int64_t val, int64_t width) {
    if (ptr == 0) return 0;
    uintptr_t p = (uintptr_t)ptr;
    switch (width) {
        case 1:  *(volatile uint8_t*)p = (uint8_t)val; break;
        case 2:  *(volatile uint16_t*)p = (uint16_t)val; break;
        case 4:  *(volatile uint32_t*)p = (uint32_t)val; break;
        default: *(volatile int64_t*)p = val; break;
    }
    return 0;
}

/* =========================================================================
 * 2. Exact IEEE-754 Float16 (binary16) & BFloat16 Conversions
 * ========================================================================= */

static inline uint32_t taut_f32_to_bits(float x) {
    uint32_t u = 0;
    TAUT_MEMCPY(&u, &x, sizeof(u));
    return u;
}

static inline float taut_bits_to_f32(uint32_t u) {
    float x = 0.0f;
    TAUT_MEMCPY(&x, &u, sizeof(x));
    return x;
}

static inline uint64_t taut_f64_to_bits(double x) {
    uint64_t u = 0;
    TAUT_MEMCPY(&u, &x, sizeof(u));
    return u;
}

static inline double taut_bits_to_f64(uint64_t u) {
    double x = 0.0;
    TAUT_MEMCPY(&x, &u, sizeof(x));
    return x;
}

static inline uint16_t taut_f32_to_f16_bits(float x) {
    uint32_t bits = taut_f32_to_bits(x);
    uint16_t sign = (uint16_t)((bits >> 16) & 0x8000u);
    int32_t exp = (int32_t)((bits >> 23) & 0xFFu);
    uint32_t frac = bits & 0x007FFFFFu;
    if (exp == 255) {
        if (frac == 0) return (uint16_t)(sign | 0x7C00u);
        return (uint16_t)(sign | 0x7E00u | (uint16_t)(frac >> 13));
    }
    int32_t new_exp = exp - 127 + 15;
    if (new_exp >= 31) {
        return (uint16_t)(sign | 0x7C00u);
    }
    if (new_exp <= 0) {
        if (new_exp < -10) return sign;
        uint32_t mant = (frac | 0x00800000u) >> (1 - new_exp);
        uint32_t round_bit = 1u << 12;
        uint32_t half = mant >> 13;
        uint32_t rem = mant & 0x1FFFu;
        uint32_t rounded = (rem > round_bit || (rem == round_bit && (half & 1u) != 0))
            ? (half + 1u) : half;
        return (uint16_t)(sign | (uint16_t)rounded);
    }
    uint32_t round_bit = 1u << 12;
    uint32_t rem = frac & 0x1FFFu;
    uint32_t h_mant = frac >> 13;
    uint32_t h_exp = (uint32_t)new_exp;
    if (rem > round_bit || (rem == round_bit && (h_mant & 1u) != 0)) {
        h_mant += 1u;
        if (h_mant == 0x400u) {
            h_mant = 0;
            h_exp += 1u;
            if (h_exp >= 31u) return (uint16_t)(sign | 0x7C00u);
        }
    }
    return (uint16_t)(sign | (uint16_t)(h_exp << 10) | (uint16_t)h_mant);
}

static inline float taut_f16_bits_to_f32(uint16_t h) {
    uint32_t sign = ((uint32_t)h & 0x8000u) << 16;
    uint32_t exp = ((uint32_t)h >> 10) & 0x1Fu;
    uint32_t frac = (uint32_t)h & 0x03FFu;
    if (exp == 0) {
        if (frac == 0) return taut_bits_to_f32(sign);
        uint32_t f = frac;
        int32_t e = -14;
        while ((f & 0x0400u) == 0) {
            f <<= 1;
            e -= 1;
        }
        f &= 0x03FFu;
        uint32_t f32_exp = ((uint32_t)(e + 127)) << 23;
        return taut_bits_to_f32(sign | f32_exp | (f << 13));
    }
    if (exp == 31u) {
        if (frac == 0) return taut_bits_to_f32(sign | 0x7F800000u);
        return taut_bits_to_f32(sign | 0x7FC00000u | (frac << 13));
    }
    uint32_t f32_exp = (exp + 127u - 15u) << 23;
    return taut_bits_to_f32(sign | f32_exp | (frac << 13));
}

static inline uint16_t taut_f32_to_bf16_bits(float x) {
    uint32_t bits = taut_f32_to_bits(x);
    if ((bits & 0x7FFFFFFFu) > 0x7F800000u) {
        return (uint16_t)((bits >> 16) | 0x0040u);
    }
    uint32_t lsb = (bits >> 16) & 1u;
    uint32_t rounding_bias = 0x7FFFu + lsb;
    return (uint16_t)((bits + rounding_bias) >> 16);
}

static inline float taut_bf16_bits_to_f32(uint16_t h) {
    return taut_bits_to_f32((uint32_t)h << 16);
}

int64_t taut_f64_to_f16(int64_t bits) {
    float v = (float)taut_bits_to_f64((uint64_t)bits);
    return (int64_t)taut_f32_to_f16_bits(v);
}

int64_t taut_f16_to_f64(int64_t bits) {
    double v = (double)taut_f16_bits_to_f32((uint16_t)((uint64_t)bits & 0xFFFFu));
    return (int64_t)taut_f64_to_bits(v);
}

int64_t taut_f64_to_bf16(int64_t bits) {
    float v = (float)taut_bits_to_f64((uint64_t)bits);
    return (int64_t)taut_f32_to_bf16_bits(v);
}

int64_t taut_bf16_to_f64(int64_t bits) {
    double v = (double)taut_bf16_bits_to_f32((uint16_t)((uint64_t)bits & 0xFFFFu));
    return (int64_t)taut_f64_to_bits(v);
}

/* =========================================================================
 * 3. SIMD Vector Runtime Primitives (50 Functions, TAG_SIMD = 16)
 * ========================================================================= */

static inline TautObj* taut_simd_alloc(size_t byte_size) {
    int64_t words = (int64_t)((byte_size + 7u) / 8u);
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(16, (int64_t)byte_size, words);
    return obj;
}

int64_t taut_simd_f32x4_new(int64_t a, int64_t b, int64_t c, int64_t d) {
    TautObj* obj = taut_simd_alloc(16);
    uint32_t vals[4] = { (uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d };
    TAUT_MEMCPY(obj->fields, vals, 16);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_simd_f32x4_splat(int64_t v) {
    return taut_simd_f32x4_new(v, v, v, v);
}

int64_t taut_simd_f32x4_lane(int64_t vec, int64_t idx) {
    if (vec == 0 || idx < 0 || idx >= 4) return 0;
    uint32_t vals[4];
    TAUT_MEMCPY(vals, ((TautObj*)(uintptr_t)vec)->fields, 16);
    return (int64_t)vals[idx];
}

int64_t taut_simd_f32x4_binop(int64_t a, int64_t b, int64_t op) {
    TautObj* out = taut_simd_alloc(16);
    float fa[4], fb[4], fo[4];
    TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, 16);
    TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, 16);
    for (int i = 0; i < 4; i++) {
        float x = fa[i], y = fb[i];
        switch (op) {
            case 0: fo[i] = x + y; break;
            case 1: fo[i] = x - y; break;
            case 2: fo[i] = x * y; break;
            case 3: fo[i] = x / y; break;
            case 4: fo[i] = fminf(x, y); break;
            default: fo[i] = fmaxf(x, y); break;
        }
    }
    TAUT_MEMCPY(out->fields, fo, 16);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x4_fma(int64_t a, int64_t b, int64_t c) {
    TautObj* out = taut_simd_alloc(16);
    float fa[4], fb[4], fc[4], fo[4];
    TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, 16);
    TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, 16);
    TAUT_MEMCPY(fc, ((TautObj*)(uintptr_t)c)->fields, 16);
    for (int i = 0; i < 4; i++) {
        fo[i] = fmaf(fa[i], fb[i], fc[i]);
    }
    TAUT_MEMCPY(out->fields, fo, 16);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x4_reduce_sum(int64_t v) {
    if (v == 0) return 0;
    float f[4];
    TAUT_MEMCPY(f, ((TautObj*)(uintptr_t)v)->fields, 16);
    float s = f[0] + f[1] + f[2] + f[3];
    return (int64_t)taut_f32_to_bits(s);
}

int64_t taut_simd_f32x4_dot(int64_t a, int64_t b) {
    float fa[4], fb[4];
    TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, 16);
    TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, 16);
    float s = 0.0f;
    for (int i = 0; i < 4; i++) {
        s += fa[i] * fb[i];
    }
    return (int64_t)taut_f32_to_bits(s);
}

int64_t taut_simd_f64x4_new(int64_t a, int64_t b, int64_t c, int64_t d) {
    TautObj* obj = taut_simd_alloc(32);
    obj->fields[0] = a;
    obj->fields[1] = b;
    obj->fields[2] = c;
    obj->fields[3] = d;
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_simd_f64x4_splat(int64_t v) {
    return taut_simd_f64x4_new(v, v, v, v);
}

int64_t taut_simd_f64x4_lane(int64_t vec, int64_t idx) {
    if (vec == 0 || idx < 0 || idx >= 4) return 0;
    return ((TautObj*)(uintptr_t)vec)->fields[idx];
}

int64_t taut_simd_f64x4_binop(int64_t a, int64_t b, int64_t op) {
    TautObj* out = taut_simd_alloc(32);
    double da[4], db[4], dout[4];
    TAUT_MEMCPY(da, ((TautObj*)(uintptr_t)a)->fields, 32);
    TAUT_MEMCPY(db, ((TautObj*)(uintptr_t)b)->fields, 32);
    for (int i = 0; i < 4; i++) {
        double x = da[i], y = db[i];
        switch (op) {
            case 0: dout[i] = x + y; break;
            case 1: dout[i] = x - y; break;
            case 2: dout[i] = x * y; break;
            case 3: dout[i] = x / y; break;
            case 4: dout[i] = fmin(x, y); break;
            default: dout[i] = fmax(x, y); break;
        }
    }
    TAUT_MEMCPY(out->fields, dout, 32);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f64x4_fma(int64_t a, int64_t b, int64_t c) {
    TautObj* out = taut_simd_alloc(32);
    double da[4], db[4], dc[4], dout[4];
    TAUT_MEMCPY(da, ((TautObj*)(uintptr_t)a)->fields, 32);
    TAUT_MEMCPY(db, ((TautObj*)(uintptr_t)b)->fields, 32);
    TAUT_MEMCPY(dc, ((TautObj*)(uintptr_t)c)->fields, 32);
    for (int i = 0; i < 4; i++) {
        dout[i] = fma(da[i], db[i], dc[i]);
    }
    TAUT_MEMCPY(out->fields, dout, 32);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f64x4_reduce_sum(int64_t v) {
    if (v == 0) return 0;
    double d[4];
    TAUT_MEMCPY(d, ((TautObj*)(uintptr_t)v)->fields, 32);
    double s = d[0] + d[1] + d[2] + d[3];
    return (int64_t)taut_f64_to_bits(s);
}

int64_t taut_simd_f64x4_dot(int64_t a, int64_t b) {
    double da[4], db[4];
    TAUT_MEMCPY(da, ((TautObj*)(uintptr_t)a)->fields, 32);
    TAUT_MEMCPY(db, ((TautObj*)(uintptr_t)b)->fields, 32);
    double s0 = fma(da[2], db[2], da[0] * db[0]);
    double s1 = fma(da[3], db[3], da[1] * db[1]);
    return (int64_t)taut_f64_to_bits(s0 + s1);
}

int64_t taut_simd_i32x4_new(int64_t a, int64_t b, int64_t c, int64_t d) {
    TautObj* obj = taut_simd_alloc(16);
    int32_t vals[4] = { (int32_t)a, (int32_t)b, (int32_t)c, (int32_t)d };
    TAUT_MEMCPY(obj->fields, vals, 16);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_simd_i32x4_splat(int64_t v) {
    return taut_simd_i32x4_new(v, v, v, v);
}

int64_t taut_simd_i32x4_lane(int64_t vec, int64_t idx) {
    if (vec == 0 || idx < 0 || idx >= 4) return 0;
    int32_t vals[4];
    TAUT_MEMCPY(vals, ((TautObj*)(uintptr_t)vec)->fields, 16);
    return (int64_t)vals[idx];
}

int64_t taut_simd_i32x4_binop(int64_t a, int64_t b, int64_t op) {
    TautObj* out = taut_simd_alloc(16);
    uint32_t ua[4], ub[4], uo[4];
    TAUT_MEMCPY(ua, ((TautObj*)(uintptr_t)a)->fields, 16);
    TAUT_MEMCPY(ub, ((TautObj*)(uintptr_t)b)->fields, 16);
    for (int i = 0; i < 4; i++) {
        switch (op) {
            case 0: uo[i] = ua[i] + ub[i]; break;
            case 1: uo[i] = ua[i] - ub[i]; break;
            default: uo[i] = ua[i] * ub[i]; break;
        }
    }
    TAUT_MEMCPY(out->fields, uo, 16);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_i32x4_reduce_sum(int64_t v) {
    if (v == 0) return 0;
    uint32_t u[4];
    TAUT_MEMCPY(u, ((TautObj*)(uintptr_t)v)->fields, 16);
    int32_t s = (int32_t)(u[0] + u[1] + u[2] + u[3]);
    return (int64_t)s;
}

int64_t taut_simd_i64x4_new(int64_t a, int64_t b, int64_t c, int64_t d) {
    TautObj* obj = taut_simd_alloc(32);
    obj->fields[0] = a;
    obj->fields[1] = b;
    obj->fields[2] = c;
    obj->fields[3] = d;
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_simd_i64x4_splat(int64_t v) {
    return taut_simd_i64x4_new(v, v, v, v);
}

int64_t taut_simd_i64x4_lane(int64_t vec, int64_t idx) {
    if (vec == 0 || idx < 0 || idx >= 4) return 0;
    return ((TautObj*)(uintptr_t)vec)->fields[idx];
}

int64_t taut_simd_i64x4_binop(int64_t a, int64_t b, int64_t op) {
    TautObj* out = taut_simd_alloc(32);
    const int64_t* pa = ((TautObj*)(uintptr_t)a)->fields;
    const int64_t* pb = ((TautObj*)(uintptr_t)b)->fields;
    for (int i = 0; i < 4; i++) {
        uint64_t x = (uint64_t)pa[i];
        uint64_t y = (uint64_t)pb[i];
        uint64_t r;
        switch (op) {
            case 0: r = x + y; break;
            case 1: r = x - y; break;
            default: r = x * y; break;
        }
        out->fields[i] = (int64_t)r;
    }
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_i64x4_reduce_sum(int64_t v) {
    if (v == 0) return 0;
    const int64_t* p = ((TautObj*)(uintptr_t)v)->fields;
    uint64_t s = (uint64_t)p[0] + (uint64_t)p[1] + (uint64_t)p[2] + (uint64_t)p[3];
    return (int64_t)s;
}

int64_t taut_simd_u8x16_splat(int64_t v) {
    TautObj* obj = taut_simd_alloc(16);
    TAUT_MEMSET(obj->fields, (int)((uint64_t)v & 0xFFu), 16);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_simd_u8x16_lane(int64_t vec, int64_t idx) {
    if (vec == 0 || idx < 0 || idx >= 16) return 0;
    const uint8_t* p = (const uint8_t*)(((TautObj*)(uintptr_t)vec)->fields);
    return (int64_t)p[idx];
}

int64_t taut_simd_u8x16_set_lane(int64_t vec, int64_t idx, int64_t val) {
    int64_t uniq = taut_rc_ensure_unique(vec);
    if (uniq != 0 && idx >= 0 && idx < 16) {
        uint8_t* p = (uint8_t*)(((TautObj*)(uintptr_t)uniq)->fields);
        p[idx] = (uint8_t)((uint64_t)val & 0xFFu);
    }
    return uniq;
}

int64_t taut_simd_u8x16_binop(int64_t a, int64_t b, int64_t op) {
    TautObj* out = taut_simd_alloc(16);
    const uint8_t* pa = (const uint8_t*)(((TautObj*)(uintptr_t)a)->fields);
    const uint8_t* pb = (const uint8_t*)(((TautObj*)(uintptr_t)b)->fields);
    uint8_t* po = (uint8_t*)(out->fields);
    for (int i = 0; i < 16; i++) {
        uint8_t x = pa[i], y = pb[i];
        switch (op) {
            case 0: po[i] = (uint8_t)(x + y); break;
            case 1: po[i] = (uint8_t)(x - y); break;
            default: po[i] = (uint8_t)(x ^ y); break;
        }
    }
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_u8x16_reduce_sum(int64_t v) {
    if (v == 0) return 0;
    const uint8_t* p = (const uint8_t*)(((TautObj*)(uintptr_t)v)->fields);
    int64_t s = 0;
    for (int i = 0; i < 16; i++) s += (int64_t)p[i];
    return s;
}

int64_t taut_simd_bytes_cmpeq_mask16(int64_t buf, int64_t off, int64_t target) {
    if (buf == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)buf;
    int64_t len = hdr->len > 0 ? hdr->len : 0;
    if (off > len || (len - off) < 16) return 0;
    const uint8_t* p = ((const uint8_t*)hdr->fields) + (size_t)off;
    uint8_t t = (uint8_t)((uint64_t)target & 0xFFu);
    int64_t mask = 0;
    for (int i = 0; i < 16; i++) {
        if (p[i] == t) mask |= (1LL << i);
    }
    return mask;
}

int64_t taut_simd_bytes_cmplt_mask16(int64_t buf, int64_t off, int64_t bound) {
    if (buf == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)buf;
    int64_t len = hdr->len > 0 ? hdr->len : 0;
    if (off > len || (len - off) < 16) return 0;
    const uint8_t* p = ((const uint8_t*)hdr->fields) + (size_t)off;
    uint8_t b = (uint8_t)((uint64_t)bound & 0xFFu);
    int64_t mask = 0;
    for (int i = 0; i < 16; i++) {
        if (p[i] < b) mask |= (1LL << i);
    }
    return mask;
}

int64_t taut_simd_bytes_cmpgt_mask16(int64_t buf, int64_t off, int64_t bound) {
    if (buf == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)buf;
    int64_t len = hdr->len > 0 ? hdr->len : 0;
    if (off > len || (len - off) < 16) return 0;
    const uint8_t* p = ((const uint8_t*)hdr->fields) + (size_t)off;
    uint8_t b = (uint8_t)((uint64_t)bound & 0xFFu);
    int64_t mask = 0;
    for (int i = 0; i < 16; i++) {
        if (p[i] > b) mask |= (1LL << i);
    }
    return mask;
}

int64_t taut_simd_u8x16_load_bytes(int64_t buf, int64_t off) {
    TautObj* out = taut_simd_alloc(16);
    uint8_t* po = (uint8_t*)(out->fields);
    TAUT_MEMSET(po, 0, 16);
    if (buf != 0 && off >= 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)buf;
        int64_t len = hdr->len > 0 ? hdr->len : 0;
        if (off < len) {
            int64_t avail = len - off;
            if (avail > 16) avail = 16;
            const uint8_t* src = ((const uint8_t*)hdr->fields) + (size_t)off;
            TAUT_MEMCPY(po, src, (size_t)avail);
        }
    }
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_u8x16_cmpeq_mask(int64_t v, int64_t target) {
    if (v == 0) return 0;
    const uint8_t* p = (const uint8_t*)(((TautObj*)(uintptr_t)v)->fields);
    uint8_t t = (uint8_t)((uint64_t)target & 0xFFu);
    int64_t mask = 0;
    for (int i = 0; i < 16; i++) {
        if (p[i] == t) mask |= (1LL << i);
    }
    return mask;
}

int64_t taut_simd_u8x16_cmpeq_vec_mask(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    const uint8_t* pa = (const uint8_t*)(((TautObj*)(uintptr_t)a)->fields);
    const uint8_t* pb = (const uint8_t*)(((TautObj*)(uintptr_t)b)->fields);
    int64_t mask = 0;
    for (int i = 0; i < 16; i++) {
        if (pa[i] == pb[i]) mask |= (1LL << i);
    }
    return mask;
}

int64_t taut_simd_u8x16_cmplt_mask(int64_t v, int64_t bound) {
    if (v == 0) return 0;
    const uint8_t* p = (const uint8_t*)(((TautObj*)(uintptr_t)v)->fields);
    uint8_t b = (uint8_t)((uint64_t)bound & 0xFFu);
    int64_t mask = 0;
    for (int i = 0; i < 16; i++) {
        if (p[i] < b) mask |= (1LL << i);
    }
    return mask;
}

int64_t taut_simd_u8x16_shuffle(int64_t table, int64_t indices) {
    TautObj* out = taut_simd_alloc(16);
    uint8_t* po = (uint8_t*)(out->fields);
    TAUT_MEMSET(po, 0, 16);
    if (table != 0 && indices != 0) {
        const uint8_t* pt = (const uint8_t*)(((TautObj*)(uintptr_t)table)->fields);
        const uint8_t* pi = (const uint8_t*)(((TautObj*)(uintptr_t)indices)->fields);
        for (int i = 0; i < 16; i++) {
            uint8_t idx = pi[i];
            po[i] = idx < 16u ? pt[idx] : 0u;
        }
    }
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x4_load(int64_t xs, int64_t off) {
    TautObj* out = taut_simd_alloc(16);
    float fo[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
    if (xs != 0 && off >= 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)xs;
        int64_t len = hdr->len > 0 ? hdr->len : 0;
        if (off < len) {
            int64_t avail = len - off;
            if (avail > 4) avail = 4;
            if (hdr->tag == 19) {
                const uint8_t* src = ((const uint8_t*)hdr->fields) + (size_t)off * sizeof(float);
                TAUT_MEMCPY(fo, src, (size_t)avail * sizeof(float));
            } else {
                for (int64_t i = 0; i < avail; i++) {
                    fo[i] = taut_bits_to_f32((uint32_t)hdr->fields[off + i]);
                }
            }
        }
    }
    TAUT_MEMCPY(out->fields, fo, 16);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f64x4_load(int64_t xs, int64_t off) {
    TautObj* out = taut_simd_alloc(32);
    double dout[4] = { 0.0, 0.0, 0.0, 0.0 };
    if (xs != 0 && off >= 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)xs;
        int64_t len = hdr->len > 0 ? hdr->len : 0;
        if (off < len) {
            int64_t avail = len - off;
            if (avail > 4) avail = 4;
            TAUT_MEMCPY(dout, &hdr->fields[off], (size_t)avail * sizeof(double));
        }
    }
    TAUT_MEMCPY(out->fields, dout, 32);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x4_select(int64_t mask, int64_t a, int64_t b) {
    TautObj* out = taut_simd_alloc(16);
    uint32_t ua[4], ub[4], uo[4];
    TAUT_MEMCPY(ua, ((TautObj*)(uintptr_t)a)->fields, 16);
    TAUT_MEMCPY(ub, ((TautObj*)(uintptr_t)b)->fields, 16);
    for (int i = 0; i < 4; i++) {
        uo[i] = (((uint64_t)mask >> i) & 1u) ? ua[i] : ub[i];
    }
    TAUT_MEMCPY(out->fields, uo, 16);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f64x4_select(int64_t mask, int64_t a, int64_t b) {
    TautObj* out = taut_simd_alloc(32);
    const int64_t* pa = ((TautObj*)(uintptr_t)a)->fields;
    const int64_t* pb = ((TautObj*)(uintptr_t)b)->fields;
    for (int i = 0; i < 4; i++) {
        out->fields[i] = (((uint64_t)mask >> i) & 1u) ? pa[i] : pb[i];
    }
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x8_splat(int64_t v) {
    TautObj* out = taut_simd_alloc(32);
    uint32_t u = (uint32_t)v;
    uint32_t uo[8] = { u, u, u, u, u, u, u, u };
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

int64_t taut_simd_f32x8_load(int64_t xs, int64_t off) {
    TautObj* out = taut_simd_alloc(32);
    float fo[8] = { 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f };
    if (xs != 0 && off >= 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)xs;
        int64_t len = hdr->len > 0 ? hdr->len : 0;
        if (off < len) {
            int64_t avail = len - off;
            if (avail > 8) avail = 8;
            if (hdr->tag == 19) {
                const uint8_t* src = ((const uint8_t*)hdr->fields) + (size_t)off * sizeof(float);
                TAUT_MEMCPY(fo, src, (size_t)avail * sizeof(float));
            } else {
                for (int64_t i = 0; i < avail; i++) {
                    fo[i] = taut_bits_to_f32((uint32_t)hdr->fields[off + i]);
                }
            }
        }
    }
    TAUT_MEMCPY(out->fields, fo, 32);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x8_lane(int64_t vec, int64_t idx) {
    if (vec == 0 || idx < 0 || idx >= 8) return 0;
    uint32_t vals[8];
    TAUT_MEMCPY(vals, ((TautObj*)(uintptr_t)vec)->fields, 32);
    return (int64_t)vals[idx];
}

int64_t taut_simd_f32x8_binop(int64_t a, int64_t b, int64_t op) {
    TautObj* out = taut_simd_alloc(32);
    float fa[8], fb[8], fo[8];
    TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, 32);
    TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, 32);
    for (int i = 0; i < 8; i++) {
        float x = fa[i], y = fb[i];
        switch (op) {
            case 0: fo[i] = x + y; break;
            case 1: fo[i] = x - y; break;
            case 2: fo[i] = x * y; break;
            case 3: fo[i] = x / y; break;
            case 4: fo[i] = fminf(x, y); break;
            default: fo[i] = fmaxf(x, y); break;
        }
    }
    TAUT_MEMCPY(out->fields, fo, 32);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x8_fma(int64_t a, int64_t b, int64_t c) {
    TautObj* out = taut_simd_alloc(32);
    float fa[8], fb[8], fc[8], fo[8];
    TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, 32);
    TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, 32);
    TAUT_MEMCPY(fc, ((TautObj*)(uintptr_t)c)->fields, 32);
    for (int i = 0; i < 8; i++) {
        fo[i] = fmaf(fa[i], fb[i], fc[i]);
    }
    TAUT_MEMCPY(out->fields, fo, 32);
    return (int64_t)(uintptr_t)out;
}

int64_t taut_simd_f32x8_reduce_sum(int64_t v) {
    if (v == 0) return 0;
    float f[8];
    TAUT_MEMCPY(f, ((TautObj*)(uintptr_t)v)->fields, 32);
    float s = 0.0f;
    for (int i = 0; i < 8; i++) s += f[i];
    return (int64_t)taut_f32_to_bits(s);
}

int64_t taut_simd_f32x8_dot(int64_t a, int64_t b) {
    float fa[8], fb[8];
    TAUT_MEMCPY(fa, ((TautObj*)(uintptr_t)a)->fields, 32);
    TAUT_MEMCPY(fb, ((TautObj*)(uintptr_t)b)->fields, 32);
    float s = 0.0f;
    for (int i = 0; i < 8; i++) s += fa[i] * fb[i];
    return (int64_t)taut_f32_to_bits(s);
}

int64_t taut_simd_f32x8_select(int64_t mask, int64_t a, int64_t b) {
    TautObj* out = taut_simd_alloc(32);
    uint32_t ua[8], ub[8], uo[8];
    TAUT_MEMCPY(ua, ((TautObj*)(uintptr_t)a)->fields, 32);
    TAUT_MEMCPY(ub, ((TautObj*)(uintptr_t)b)->fields, 32);
    for (int i = 0; i < 8; i++) {
        uo[i] = (((uint64_t)mask >> i) & 1u) ? ua[i] : ub[i];
    }
    TAUT_MEMCPY(out->fields, uo, 32);
    return (int64_t)(uintptr_t)out;
}
