/* ===== Taut Unified Portable Core Runtime (C11, Zero-Libc Capable) =====
 * Single source of truth shared across ALL Taut execution targets:
 *   1. Cranelift JIT (`crates/taut-rt/build.rs`, compiled with `taut_perceus_core.c`)
 *   2. Native LLVM AOT (`crates/taut-llvm`, split via TAUT_PORTABLE_TEXT / TAUT_PORTABLE_SYSTEMS)
 *   3. Standalone Wasm32 (`crates/taut-llvm/runtime/c/taut_wasm32_rt.c`, -DTAUT_TARGET_WASM32)
 *   4. Bare-Metal Freestanding (`crates/taut-llvm/runtime/c/taut_freestanding_rt.c`, TAUT_PORTABLE_BUF)
 *   5. ASan/UBSan & TSan C harnesses (`test_rt_asan.c`, `test_rt_tsan.c`)
 *
 * Eliminates cross-target duplication across Native AOT, Wasm32, Freestanding, and JIT while keeping
 * minimal AOT/MCU binaries compact (TAUT_PORTABLE_BUF / TAUT_PORTABLE_TEXT alone when systems ops are unused).
 */

#ifndef TAUT_PORTABLE_CORE_INCLUDED
#  define TAUT_PORTABLE_CORE_INCLUDED 1
#endif

#if !(defined(TAUT_RT_PURE_TAUT_CORE) && defined(TAUT_RT_PURE_TAUT_PAL) && !defined(TAUT_TARGET_FREESTANDING) && !defined(TAUT_TARGET_WASM32))

#if defined(_MSC_VER)
#  include <intrin.h>
#endif

/* =========================================================================
 * Section 1: Portable Text & IEEE-754 Float64 Core
 * ========================================================================= */
#if (defined(TAUT_PORTABLE_TEXT) || (!defined(TAUT_PORTABLE_TEXT) && !defined(TAUT_PORTABLE_SYSTEMS) && !defined(TAUT_PORTABLE_BUF))) \
    && !defined(TAUT_PORTABLE_TEXT_DEFINED)
#define TAUT_PORTABLE_TEXT_DEFINED 1

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_byte_at(int64_t s, int64_t idx) {
    if (s == 0 || idx < 0) return -1;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    if (idx >= hdr->len) return -1;
    return (int64_t)((const uint8_t*)hdr->fields)[idx];
}

int64_t taut_str_slice(int64_t s, int64_t start, int64_t end) {
    if (s == 0) return taut_text_new(0, 0);
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    int64_t len = hdr->len;
    int64_t st = taut_rt_core_clamp_slice_start(len, start);
    int64_t en = taut_rt_core_clamp_slice_end(len, st, end);
    if (st >= en) return taut_text_new(0, 0);
    const uint8_t* base = (const uint8_t*)hdr->fields;
    return taut_text_new((int64_t)(uintptr_t)(base + st), en - st);
}

int64_t taut_byte_to_text(int64_t b) {
    uint8_t ch = (uint8_t)(b & 0xFF);
    return taut_text_new((int64_t)(uintptr_t)&ch, 1);
}

int64_t taut_str_concat(int64_t a, int64_t b) {
    int64_t la = a ? ((TautObj*)(uintptr_t)a)->len : 0;
    int64_t lb = b ? ((TautObj*)(uintptr_t)b)->len : 0;
    int64_t total = la + lb;
    int64_t words = taut_rt_core_bytes_words(total, 1);
    TautObj* obj = taut_rc_alloc_raw(5, total, words);
    uint8_t* dst = (uint8_t*)obj->fields;
    if (la > 0) TAUT_MEMCPY(dst, (const void*)((TautObj*)(uintptr_t)a)->fields, (size_t)la);
    if (lb > 0) TAUT_MEMCPY(dst + la, (const void*)((TautObj*)(uintptr_t)b)->fields, (size_t)lb);
    dst[total] = 0;
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_text_cstr_ptr(int64_t s) {
    if (s == 0) return (int64_t)(uintptr_t)"";
    return (int64_t)(uintptr_t)((TautObj*)(uintptr_t)s)->fields;
}
#else
extern int64_t taut_byte_at(int64_t s, int64_t idx);
extern int64_t taut_str_slice(int64_t s, int64_t start, int64_t end);
extern int64_t taut_byte_to_text(int64_t b);
extern int64_t taut_str_concat(int64_t a, int64_t b);
extern int64_t taut_text_cstr_ptr(int64_t s);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_int_to_float(int64_t v) {
    union { double d; int64_t i; } u;
    u.d = (double)v;
    return u.i;
}

int64_t taut_float_to_int(int64_t bits) {
    union { double d; int64_t i; } u;
    u.i = bits;
    return (int64_t)u.d;
}

int64_t taut_float_is_nan(int64_t bits) {
    return taut_rt_core_f64_is_nan(bits);
}

int64_t taut_float_is_finite(int64_t bits) {
    return taut_rt_core_f64_is_finite(bits);
}

int64_t taut_float_bits(int64_t bits) {
    union { double d; int64_t i; } u;
    u.i = bits;
    if (u.d == 0.0) { u.d = 0.0; return u.i; }
    return bits;
}
#else
extern int64_t taut_int_to_float(int64_t v);
extern int64_t taut_float_to_int(int64_t bits);
extern int64_t taut_float_is_nan(int64_t bits);
extern int64_t taut_float_is_finite(int64_t bits);
extern int64_t taut_float_bits(int64_t bits);
#endif

#ifdef TAUT_NO_LIBC
/* Zero-libc decimal float formatter matching `snprintf("%.<prec>g")` semantics (prec in 1..15). */
static int64_t tn_format_double_prec(int64_t bits, int prec) {
    union { double d; uint64_t u; } u;
    u.u = (uint64_t)bits;
    uint64_t exp_bits = (u.u >> 52) & 0x7FFULL;
    uint64_t frac_bits = u.u & 0x000FFFFFFFFFFFFFULL;
    if (exp_bits == 0x7FFULL) {
        if (frac_bits != 0) return taut_text_new((int64_t)(uintptr_t)"nan", 3);
        if (u.u >> 63) return taut_text_new((int64_t)(uintptr_t)"-inf", 4);
        return taut_text_new((int64_t)(uintptr_t)"inf", 3);
    }
    double d = u.d;
    if (d == 0.0) return taut_text_new((int64_t)(uintptr_t)"0", 1);

    char out[64];
    int pos = 0;
    if (d < 0.0) {
        out[pos++] = '-';
        d = -d;
    }

    int exp10 = 0;
    static const double pow_pos[9] = { 1e256, 1e128, 1e64, 1e32, 1e16, 1e8, 1e4, 1e2, 1e1 };
    static const double pow_neg[9] = { 1e-256, 1e-128, 1e-64, 1e-32, 1e-16, 1e-8, 1e-4, 1e-2, 1e-1 };
    static const int pow_exp[9] = { 256, 128, 64, 32, 16, 8, 4, 2, 1 };
    if (d >= 10.0) {
        for (int i = 0; i < 9; i++) {
            if (d >= pow_pos[i]) { d *= pow_neg[i]; exp10 += pow_exp[i]; }
        }
    } else if (d < 1.0) {
        for (int i = 0; i < 9; i++) {
            if (d < pow_neg[i]) { d *= pow_pos[i]; exp10 -= pow_exp[i]; }
        }
        if (d < 1.0) { d *= 10.0; exp10 -= 1; }
    }

    double scale = 1.0;
    uint64_t limit = 10ULL;
    for (int i = 1; i < prec; i++) {
        scale *= 10.0;
        limit *= 10ULL;
    }
    uint64_t sig = (uint64_t)(d * scale + 0.5);
    if (sig >= limit) {
        sig /= 10;
        exp10 += 1;
    }
    char digs[16];
    for (int i = prec - 1; i >= 0; i--) {
        digs[i] = (char)('0' + (sig % 10));
        sig /= 10;
    }
    int ndig = prec;
    while (ndig > 1 && digs[ndig - 1] == '0') ndig--;

    if (exp10 >= -4 && exp10 < prec) {
        if (exp10 < 0) {
            out[pos++] = '0';
            out[pos++] = '.';
            for (int z = 0; z < -exp10 - 1; z++) out[pos++] = '0';
            for (int i = 0; i < ndig; i++) out[pos++] = digs[i];
        } else if (exp10 + 1 >= ndig) {
            for (int i = 0; i < ndig; i++) out[pos++] = digs[i];
            for (int z = ndig; z < exp10 + 1; z++) out[pos++] = '0';
        } else {
            for (int i = 0; i <= exp10; i++) out[pos++] = digs[i];
            out[pos++] = '.';
            for (int i = exp10 + 1; i < ndig; i++) out[pos++] = digs[i];
        }
    } else {
        out[pos++] = digs[0];
        if (ndig > 1) {
            out[pos++] = '.';
            for (int i = 1; i < ndig; i++) out[pos++] = digs[i];
        }
        out[pos++] = 'e';
        int ae = exp10;
        if (ae < 0) { out[pos++] = '-'; ae = -ae; } else { out[pos++] = '+'; }
        if (ae >= 100) { out[pos++] = (char)('0' + (ae / 100)); ae %= 100; }
        out[pos++] = (char)('0' + (ae / 10));
        out[pos++] = (char)('0' + (ae % 10));
    }
    return taut_text_new((int64_t)(uintptr_t)out, (int64_t)pos);
}

int64_t taut_float_to_text(int64_t bits) {
    return tn_format_double_prec(bits, 15);
}

/* Zero-libc IEEE-754 decimal float parser matching `strtod` semantics (returns qNaN on invalid input). */
int64_t taut_parse_float(int64_t s) {
    const uint64_t k_qnan = 0x7FF8000000000000ULL;
    if (s == 0) return (int64_t)k_qnan;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    const uint8_t* p = (const uint8_t*)hdr->fields;
    int64_t n = hdr->len;
    int64_t i = 0;
    while (i < n && (p[i] == ' ' || p[i] == '\t' || p[i] == '\n' || p[i] == '\r')) i++;
    if (i >= n) return (int64_t)k_qnan;

    int neg = 0;
    if (p[i] == '-') { neg = 1; i++; }
    else if (p[i] == '+') { i++; }
    if (i >= n) return (int64_t)k_qnan;

    uint8_t c0 = (uint8_t)(p[i] | 32);
    if (c0 == 'n' && i + 2 < n && (p[i + 1] | 32) == 'a' && (p[i + 2] | 32) == 'n') {
        i += 3;
        while (i < n && (p[i] == ' ' || p[i] == '\t' || p[i] == '\n' || p[i] == '\r')) i++;
        if (i != n) return (int64_t)k_qnan;
        return (int64_t)(k_qnan | (neg ? (1ULL << 63) : 0ULL));
    }
    if (c0 == 'i' && i + 2 < n && (p[i + 1] | 32) == 'n' && (p[i + 2] | 32) == 'f') {
        i += 3;
        if (i + 4 < n && (p[i] | 32) == 'i' && (p[i + 1] | 32) == 'n' && (p[i + 2] | 32) == 'i'
            && (p[i + 3] | 32) == 't' && (p[i + 4] | 32) == 'y') {
            i += 5;
        }
        while (i < n && (p[i] == ' ' || p[i] == '\t' || p[i] == '\n' || p[i] == '\r')) i++;
        if (i != n) return (int64_t)k_qnan;
        return (int64_t)(0x7FF0000000000000ULL | (neg ? (1ULL << 63) : 0ULL));
    }

    uint64_t mant = 0;
    int sig_digits = 0;
    int exp10 = 0;
    int saw_digit = 0;
    while (i < n && p[i] >= '0' && p[i] <= '9') {
        saw_digit = 1;
        uint64_t d = (uint64_t)(p[i] - '0');
        if (sig_digits < 19) {
            if (mant != 0 || d != 0) {
                mant = mant * 10ULL + d;
                sig_digits++;
            }
        } else {
            exp10++;
        }
        i++;
    }
    if (i < n && p[i] == '.') {
        i++;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            saw_digit = 1;
            uint64_t d = (uint64_t)(p[i] - '0');
            if (sig_digits < 19) {
                if (mant != 0 || d != 0) {
                    mant = mant * 10ULL + d;
                    sig_digits++;
                }
                exp10--;
            }
            i++;
        }
    }
    if (!saw_digit) return (int64_t)k_qnan;
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        i++;
        int eneg = 0;
        if (i < n && p[i] == '-') { eneg = 1; i++; }
        else if (i < n && p[i] == '+') { i++; }
        int saw_exp_dig = 0;
        int ev = 0;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            saw_exp_dig = 1;
            if (ev < 10000) ev = ev * 10 + (int)(p[i] - '0');
            i++;
        }
        if (!saw_exp_dig) return (int64_t)k_qnan;
        exp10 += eneg ? -ev : ev;
    }
    while (i < n && (p[i] == ' ' || p[i] == '\t' || p[i] == '\n' || p[i] == '\r')) i++;
    if (i != n) return (int64_t)k_qnan;

    double val = (double)mant;
    if (mant != 0 && exp10 != 0) {
        static const double pow_pos[9] = { 1e1, 1e2, 1e4, 1e8, 1e16, 1e32, 1e64, 1e128, 1e256 };
        static const double pow_neg[9] = { 1e-1, 1e-2, 1e-4, 1e-8, 1e-16, 1e-32, 1e-64, 1e-128, 1e-256 };
        int ae = exp10 < 0 ? -exp10 : exp10;
        if (ae > 350) {
            union { uint64_t u; double d; } inf = { .u = 0x7FF0000000000000ULL };
            val = exp10 > 0 ? inf.d : 0.0;
        } else {
            const double* tbl = exp10 > 0 ? pow_pos : pow_neg;
            for (int bit = 0; bit < 9 && ae > 0; bit++) {
                if (ae & (1 << bit)) {
                    val *= tbl[bit];
                    ae &= ~(1 << bit);
                }
            }
        }
    }
    if (neg) val = -val;
    union { double d; int64_t i; } u;
    u.d = val;
    return u.i;
}
#else
#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_float_to_text(int64_t bits) {
    union { double d; int64_t i; } u;
    u.i = bits;
    double d = (u.d == 0.0) ? 0.0 : u.d;
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.15g", d);
    if (n < 0) n = 0;
    if (n >= (int)sizeof(buf)) n = (int)sizeof(buf) - 1;
    return taut_text_new((int64_t)(uintptr_t)buf, (int64_t)n);
}
#else
extern int64_t taut_float_to_text(int64_t bits);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_parse_float(int64_t s) {
    union { uint64_t u; double d; } qnan = { .u = 0x7FF8000000000000ULL };
    union { double d; int64_t i; } u;
    if (s == 0) { u.d = qnan.d; return u.i; }
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    size_t n = (size_t)hdr->len;
    char tmp[128];
    char* buf = n < sizeof(tmp) ? tmp : (char*)malloc(n + 1);
    if (n > 0) memcpy(buf, (const void*)hdr->fields, n);
    buf[n] = '\0';
    char* end = NULL;
    double v = strtod(buf, &end);
    while (end && (*end == ' ' || *end == '\t' || *end == '\n' || *end == '\r')) end++;
    int ok = (end != buf && end && *end == '\0');
    if (buf != tmp) free(buf);
    u.d = ok ? v : qnan.d;
    return u.i;
}
#else
extern int64_t taut_parse_float(int64_t s);
#endif
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_int_to_text(int64_t n) {
    char tmp[32];
    int pos = 0;
    uint64_t v;
    int neg = 0;
    if (n < 0) {
        neg = 1;
        v = (uint64_t)(-(n + 1)) + 1u;
    } else {
        v = (uint64_t)n;
    }
    do {
        tmp[pos++] = (char)('0' + (v % 10u));
        v /= 10u;
    } while (v > 0);
    if (neg) tmp[pos++] = '-';
    char out[32];
    for (int i = 0; i < pos; i++) out[i] = tmp[pos - 1 - i];
    return taut_text_new((int64_t)(uintptr_t)out, (int64_t)pos);
}

/* Zero-libc fixed-point float formatter (`f"{v:.2f}"` / `f"{v:.2}"`). */
int64_t taut_float_fmt_fixed(int64_t bits, int64_t prec) {
    union { double d; uint64_t u; } u;
    u.u = (uint64_t)bits;
    uint64_t exp_bits = (u.u >> 52) & 0x7FFULL;
    uint64_t frac_bits = u.u & 0x000FFFFFFFFFFFFFULL;
    if (exp_bits == 0x7FFULL) {
        if (frac_bits != 0) return taut_text_new((int64_t)(uintptr_t)"nan", 3);
        if (u.u >> 63) return taut_text_new((int64_t)(uintptr_t)"-inf", 4);
        return taut_text_new((int64_t)(uintptr_t)"inf", 3);
    }
    int p = (int)(prec < 0 ? 0 : (prec > 12 ? 12 : prec));
    double d = u.d;
    int neg = 0;
    if (d < 0.0) {
        neg = 1;
        d = -d;
    }
    if (d >= 1e18) {
#ifdef TAUT_NO_LIBC
        return tn_format_double_prec(bits, 15);
#else
        char buf[64];
        int n = snprintf(buf, sizeof(buf), "%.*f", p, u.d);
        if (n < 0) n = 0;
        if (n >= (int)sizeof(buf)) n = (int)sizeof(buf) - 1;
        return taut_text_new((int64_t)(uintptr_t)buf, (int64_t)n);
#endif
    }
    uint64_t int_part = (uint64_t)d;
    double frac = d - (double)int_part;
    uint64_t scale = 1ULL;
    for (int i = 0; i < p; i++) scale *= 10ULL;
    uint64_t frac_scaled = (uint64_t)(frac * (double)scale + 0.5);
    if (frac_scaled >= scale) {
        int_part += 1ULL;
        frac_scaled -= scale;
    }
    if (int_part == 0 && frac_scaled == 0) neg = 0;

    char out[64];
    int pos = 0;
    if (neg) out[pos++] = '-';
    char idigs[24];
    int ipos = 0;
    uint64_t iv = int_part;
    do {
        idigs[ipos++] = (char)('0' + (iv % 10ULL));
        iv /= 10ULL;
    } while (iv > 0);
    for (int i = ipos - 1; i >= 0; i--) out[pos++] = idigs[i];
    if (p > 0) {
        out[pos++] = '.';
        char fdigs[16];
        uint64_t fv = frac_scaled;
        for (int i = p - 1; i >= 0; i--) {
            fdigs[i] = (char)('0' + (fv % 10ULL));
            fv /= 10ULL;
        }
        for (int i = 0; i < p; i++) out[pos++] = fdigs[i];
    }
    return taut_text_new((int64_t)(uintptr_t)out, (int64_t)pos);
}

/* Zero-libc radix integer formatter (`f"{n:04x}"`, `f"{n:X}"`, `f"{n:b}"`, `f"{n:o}"`, `f"{n:04d}"`). */
int64_t taut_int_fmt_radix(int64_t n, int64_t radix, int64_t uppercase, int64_t min_width) {
    uint64_t base = (radix == 2 || radix == 8 || radix == 10 || radix == 16) ? (uint64_t)radix : 10ULL;
    int mw = (int)(min_width < 0 ? 0 : (min_width > 64 ? 64 : min_width));
    const char* alphabet = uppercase ? "0123456789ABCDEF" : "0123456789abcdef";
    int neg = 0;
    uint64_t v;
    if (n < 0) {
        neg = 1;
        v = (uint64_t)(-(n + 1)) + 1ULL;
    } else {
        v = (uint64_t)n;
    }
    char digs[68];
    int dpos = 0;
    do {
        digs[dpos++] = alphabet[v % base];
        v /= base;
    } while (v > 0);

    char out[80];
    int pos = 0;
    if (neg) out[pos++] = '-';
    int pad_zeros = mw - (dpos + (neg ? 1 : 0));
    while (pad_zeros-- > 0 && pos < 76) out[pos++] = '0';
    for (int i = dpos - 1; i >= 0 && pos < 79; i--) out[pos++] = digs[i];
    return taut_text_new((int64_t)(uintptr_t)out, (int64_t)pos);
}
#else
extern int64_t taut_int_to_text(int64_t n);
extern int64_t taut_float_fmt_fixed(int64_t bits, int64_t prec);
extern int64_t taut_int_fmt_radix(int64_t n, int64_t radix, int64_t uppercase, int64_t min_width);
#endif

#endif /* TAUT_PORTABLE_TEXT */

/* =========================================================================
 * Section 1b: Unified O(n) Byte Buffer (`TautBuf`) across ALL 4 Targets
 * ========================================================================= */
#if (defined(TAUT_PORTABLE_BUF) || defined(TAUT_PORTABLE_TEXT) || (!defined(TAUT_PORTABLE_TEXT) && !defined(TAUT_PORTABLE_SYSTEMS) && !defined(TAUT_PORTABLE_BUF))) \
    && !defined(TAUT_PORTABLE_BUF_DEFINED)
#define TAUT_PORTABLE_BUF_DEFINED 1

#if defined(TAUT_RT_PURE_TAUT_CORE) && !defined(TAUT_TARGET_FREESTANDING) && !defined(TAUT_TARGET_WASM32)
extern int64_t taut_buf_new(void);
extern int64_t taut_buf_finish(int64_t h);
extern int64_t taut_buf_push_str(int64_t h, int64_t s);
extern int64_t taut_buf_push_slice(int64_t h, int64_t s, int64_t start, int64_t end);
extern int64_t taut_buf_push_bytes_range(int64_t h, int64_t bytes_obj, int64_t start, int64_t end);
extern int64_t taut_buf_push_byte(int64_t h, int64_t byte_val);
extern int64_t taut_buf_push_int(int64_t h, int64_t v);
#else
#if defined(TAUT_TARGET_FREESTANDING)
typedef struct {
    uint8_t* data;
#if UINTPTR_MAX <= 0xFFFFFFFFU
    uint32_t _pad0;
#endif
    uint64_t len;
    uint64_t cap;
} TautBuf;

int64_t taut_buf_new(void) {
    TautBuf* b = (TautBuf*)tn_fs_alloc(sizeof(TautBuf));
    b->cap = 128;
    b->len = 0;
    b->data = (uint8_t*)tn_fs_alloc(128);
    return (int64_t)(uintptr_t)b;
}

static void taut_buf_grow(TautBuf* b, size_t need) {
    uint64_t nc = (uint64_t)taut_rt_core_next_bytes_cap((int64_t)b->cap, (int64_t)(need < 1 ? 1 : need));
    uint8_t* nd = (uint8_t*)tn_fs_alloc((size_t)nc);
    if (b->len > 0) TAUT_MEMCPY(nd, b->data, (size_t)b->len);
    b->data = nd;
    b->cap = nc;
}

int64_t taut_buf_finish(int64_t h) {
    if (h == 0) return taut_text_new(0, 0);
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    return taut_text_new((int64_t)(uintptr_t)b->data, (int64_t)b->len);
}
#elif defined(TAUT_TARGET_WASM32)
typedef struct {
    uint8_t* data;
    uint32_t _pad0;
    uint64_t len;
    uint64_t cap;
} TautBuf;

static TautBuf* g_buf_fl = NULL;

int64_t taut_buf_new(void) {
    TautBuf* b;
    if (g_buf_fl) {
        b = g_buf_fl;
        g_buf_fl = *(TautBuf**)b;
    } else {
        b = (TautBuf*)wasm_alloc(sizeof(TautBuf));
    }
    b->_pad0 = 0;
    b->cap = 128;
    b->len = 0;
    b->data = (uint8_t*)wasm_big_alloc(128);
    return (int64_t)(uintptr_t)b;
}

static void taut_buf_grow(TautBuf* b, size_t need) {
    uint64_t old_cap = b->cap;
    uint64_t nc = (uint64_t)taut_rt_core_next_bytes_cap((int64_t)old_cap, (int64_t)(need < 1 ? 1 : need));
    uint8_t* nd = (uint8_t*)wasm_big_alloc((size_t)nc);
    if (b->len > 0) TAUT_MEMCPY(nd, b->data, (size_t)b->len);
    wasm_big_free(b->data, (size_t)old_cap);
    b->data = nd;
    b->cap = nc;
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
#else
typedef struct {
    uint8_t* data;
#if UINTPTR_MAX <= 0xFFFFFFFFU
    uint32_t _pad0;
#endif
    uint64_t len;
    uint64_t cap;
    uint8_t inline_buf[256];
} TautBuf;

#if defined(TAUT_THREAD_SAFE) && !defined(TAUT_LLI_MODE)
static TAUT_TLS TautBuf* g_buf_cache = NULL;
#else
static TautBuf* g_buf_cache = NULL;
#endif

int64_t taut_buf_new(void) {
    TautBuf* b;
#if defined(TAUT_THREAD_SAFE) && defined(TAUT_LLI_MODE)
    b = __atomic_exchange_n(&g_buf_cache, NULL, __ATOMIC_ACQ_REL);
    if (!b) b = (TautBuf*)malloc(sizeof(TautBuf));
#else
    if (g_buf_cache) {
        b = g_buf_cache;
        g_buf_cache = NULL;
    } else {
        b = (TautBuf*)malloc(sizeof(TautBuf));
    }
#endif
    b->data = b->inline_buf;
    b->cap = sizeof(b->inline_buf);
    b->len = 0;
    return (int64_t)(uintptr_t)b;
}

TAUT_NOINLINE
static void taut_buf_grow(TautBuf* b, size_t need) {
    size_t nc = (size_t)taut_rt_core_next_bytes_cap((int64_t)b->cap, (int64_t)(need < 1 ? 1 : need));
    if (b->data == b->inline_buf) {
        uint8_t* heap = (uint8_t*)malloc(nc);
        if (b->len > 0) TAUT_MEMCPY(heap, b->inline_buf, b->len);
        b->data = heap;
    } else {
        b->data = (uint8_t*)realloc(b->data, nc);
    }
    b->cap = nc;
}

int64_t taut_buf_finish(int64_t h) {
    if (TAUT_UNLIKELY(h == 0)) return taut_text_new(0, 0);
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    int64_t res = taut_text_new((int64_t)(uintptr_t)b->data, (int64_t)b->len);
    if (b->data != b->inline_buf) free(b->data);
#if defined(TAUT_THREAD_SAFE) && defined(TAUT_LLI_MODE)
    TautBuf* prev = __atomic_exchange_n(&g_buf_cache, b, __ATOMIC_ACQ_REL);
    if (prev) free(prev);
#else
    if (!g_buf_cache) {
        g_buf_cache = b;
    } else {
        free(b);
    }
#endif
    return res;
}
#endif

int64_t taut_buf_push_str(int64_t h, int64_t s) {
    if (TAUT_UNLIKELY(h == 0 || s == 0)) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    size_t n = (size_t)hdr->len;
    if (n > 0) {
        if (TAUT_UNLIKELY(b->len + n > b->cap)) taut_buf_grow(b, (size_t)(b->len + n));
        TAUT_MEMCPY(b->data + b->len, (const void*)hdr->fields, n);
        b->len += n;
    }
    return (int64_t)b->len;
}

int64_t taut_buf_push_slice(int64_t h, int64_t s, int64_t start, int64_t end) {
    if (TAUT_UNLIKELY(h == 0 || s == 0)) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    int64_t slen = hdr->len;
    int64_t st = start < 0 ? 0 : (start > slen ? slen : start);
    int64_t en = end < 0 ? 0 : (end > slen ? slen : end);
    if (en > st) {
        size_t n = (size_t)(en - st);
        if (TAUT_UNLIKELY(b->len + n > b->cap)) taut_buf_grow(b, (size_t)(b->len + n));
        TAUT_MEMCPY(b->data + b->len, (const uint8_t*)hdr->fields + st, n);
        b->len += n;
    }
    return (int64_t)b->len;
}

int64_t taut_buf_push_bytes_range(int64_t h, int64_t bytes_obj, int64_t start, int64_t end) {
    return taut_buf_push_slice(h, bytes_obj, start, end);
}

int64_t taut_buf_push_byte(int64_t h, int64_t byte_val) {
    if (TAUT_UNLIKELY(h == 0)) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    if (TAUT_UNLIKELY(b->len + 1 > b->cap)) taut_buf_grow(b, (size_t)(b->len + 1));
    b->data[b->len++] = (uint8_t)(byte_val & 0xFF);
    return (int64_t)b->len;
}

int64_t taut_buf_push_int(int64_t h, int64_t v) {
    if (TAUT_UNLIKELY(h == 0)) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    char tmp[24];
    int pos = 24;
    uint64_t uv;
    int neg = 0;
    if (v < 0) {
        neg = 1;
        uv = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        uv = (uint64_t)v;
    }
    do {
        tmp[--pos] = (char)('0' + (uv % 10ULL));
        uv /= 10ULL;
    } while (uv != 0ULL);
    if (neg) tmp[--pos] = '-';
    size_t n = (size_t)(24 - pos);
    if (TAUT_UNLIKELY(b->len + n > b->cap)) taut_buf_grow(b, (size_t)(b->len + n));
    TAUT_MEMCPY(b->data + b->len, tmp + pos, n);
    b->len += n;
    return (int64_t)b->len;
}
#endif /* !TAUT_RT_PURE_TAUT_CORE */

#endif /* TAUT_PORTABLE_BUF */

/* =========================================================================
 * Section 2: Portable Bitops, Float32, Bytes, BytesSlice & GPU Scalar Stubs
 * ========================================================================= */
#if (defined(TAUT_PORTABLE_SYSTEMS) || (!defined(TAUT_PORTABLE_TEXT) && !defined(TAUT_PORTABLE_SYSTEMS) && !defined(TAUT_PORTABLE_BUF))) \
    && !defined(TAUT_PORTABLE_SYSTEMS_DEFINED)
#define TAUT_PORTABLE_SYSTEMS_DEFINED 1

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_clz(int64_t x) {
    uint64_t u = (uint64_t)x;
    if (u == 0) return 64;
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64))
    unsigned long idx = 0;
    _BitScanReverse64(&idx, u);
    return (int64_t)(63u - idx);
#elif defined(_MSC_VER)
    unsigned long idx = 0;
    uint32_t hi = (uint32_t)(u >> 32);
    if (hi != 0) {
        _BitScanReverse(&idx, hi);
        return (int64_t)(31u - idx);
    }
    _BitScanReverse(&idx, (uint32_t)u);
    return (int64_t)(63u - idx);
#else
    return (int64_t)__builtin_clzll(u);
#endif
}

int64_t taut_ctz(int64_t x) {
    uint64_t u = (uint64_t)x;
    if (u == 0) return 64;
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64))
    unsigned long idx = 0;
    _BitScanForward64(&idx, u);
    return (int64_t)idx;
#elif defined(_MSC_VER)
    unsigned long idx = 0;
    uint32_t lo = (uint32_t)u;
    if (lo != 0) {
        _BitScanForward(&idx, lo);
        return (int64_t)idx;
    }
    _BitScanForward(&idx, (uint32_t)(u >> 32));
    return (int64_t)(32u + idx);
#else
    return (int64_t)__builtin_ctzll(u);
#endif
}

int64_t taut_popcnt(int64_t x) {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64))
    return (int64_t)__popcnt64((uint64_t)x);
#elif defined(_MSC_VER)
    uint64_t u = (uint64_t)x;
    u = u - ((u >> 1) & 0x5555555555555555ULL);
    u = (u & 0x3333333333333333ULL) + ((u >> 2) & 0x3333333333333333ULL);
    return (int64_t)((((u + (u >> 4)) & 0x0F0F0F0F0F0F0F0FULL) * 0x0101010101010101ULL) >> 56);
#else
    return (int64_t)__builtin_popcountll((uint64_t)x);
#endif
}

int64_t taut_bswap16(int64_t x) {
#if defined(_MSC_VER)
    return (int64_t)_byteswap_ushort((uint16_t)x);
#else
    return (int64_t)__builtin_bswap16((uint16_t)x);
#endif
}

int64_t taut_bswap32(int64_t x) {
#if defined(_MSC_VER)
    return (int64_t)_byteswap_ulong((uint32_t)x);
#else
    return (int64_t)__builtin_bswap32((uint32_t)x);
#endif
}

int64_t taut_bswap64(int64_t x) {
#if defined(_MSC_VER)
    return (int64_t)_byteswap_uint64((uint64_t)x);
#else
    return (int64_t)__builtin_bswap64((uint64_t)x);
#endif
}

int64_t taut_rotl64(int64_t x, int64_t n) {
    uint64_t u = (uint64_t)x;
    unsigned k = (unsigned)n & 63u;
    return k == 0 ? x : (int64_t)((u << k) | (u >> (64u - k)));
}

int64_t taut_rotr64(int64_t x, int64_t n) {
    uint64_t u = (uint64_t)x;
    unsigned k = (unsigned)n & 63u;
    return k == 0 ? x : (int64_t)((u >> k) | (u << (64u - k)));
}
#else
extern int64_t taut_clz(int64_t x);
extern int64_t taut_ctz(int64_t x);
extern int64_t taut_popcnt(int64_t x);
extern int64_t taut_bswap16(int64_t x);
extern int64_t taut_bswap32(int64_t x);
extern int64_t taut_bswap64(int64_t x);
extern int64_t taut_rotl64(int64_t x, int64_t n);
extern int64_t taut_rotr64(int64_t x, int64_t n);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_f32_to_text(int64_t bits) {
    union { float f; uint32_t u; } u;
    u.u = (uint32_t)bits;
    float v = (u.f == 0.0f) ? 0.0f : u.f;
#ifdef TAUT_NO_LIBC
    union { double d; int64_t i; } ud;
    ud.d = (double)v;
    return tn_format_double_prec(ud.i, 7);
#else
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.7g", (double)v);
    if (n < 0) n = 0;
    if (n >= (int)sizeof(buf)) n = (int)sizeof(buf) - 1;
    return taut_text_new((int64_t)(uintptr_t)buf, (int64_t)n);
#endif
}
#else
extern int64_t taut_f32_to_text(int64_t bits);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_parse_f32(int64_t s) {
#ifdef TAUT_NO_LIBC
    union { double d; int64_t i; } ud;
    ud.i = taut_parse_float(s);
    union { float f; uint32_t u; } uf;
    uf.f = (float)ud.d;
    return (int64_t)uf.u;
#else
    union { uint32_t u; float f; } qnan = { .u = 0x7FC00000u };
    union { float f; uint32_t u; } u;
    if (s == 0) { u.f = qnan.f; return (int64_t)u.u; }
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    size_t n = (size_t)hdr->len;
    char tmp[128];
    char* buf = n < sizeof(tmp) ? tmp : (char*)malloc(n + 1);
    if (n > 0) memcpy(buf, (const void*)hdr->fields, n);
    buf[n] = '\0';
    char* end = NULL;
    float v = strtof(buf, &end);
    while (end && (*end == ' ' || *end == '\t' || *end == '\n' || *end == '\r')) end++;
    int ok = (end != buf && end && *end == '\0');
    if (buf != tmp) free(buf);
    u.f = ok ? v : qnan.f;
    return (int64_t)u.u;
#endif
}
#else
extern int64_t taut_parse_f32(int64_t s);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_bytes_new(int64_t cap_bytes) {
    int64_t cb = cap_bytes < 0 ? 0 : cap_bytes;
    int64_t words = taut_rt_core_bytes_words(cb, 0);
    TautObj* obj = taut_rc_alloc_raw(10, 0, words);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_bytes_filled(int64_t len_bytes, int64_t fill_byte) {
    int64_t lb = len_bytes < 0 ? 0 : len_bytes;
    int64_t words = taut_rt_core_bytes_words(lb, 0);
    TautObj* obj = taut_rc_alloc_raw(10, lb, words);
    if (lb > 0) TAUT_MEMSET(obj->fields, (int)(fill_byte & 0xFF), (size_t)lb);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_bytes_len(int64_t b) {
    return b == 0 ? 0 : ((TautObj*)(uintptr_t)b)->len;
}

int64_t taut_bytes_get(int64_t b, int64_t idx) {
    if (b == 0 || idx < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (idx >= hdr->len) return 0;
    return (int64_t)((const uint8_t*)hdr->fields)[idx];
}

int64_t taut_bytes_set(int64_t b, int64_t idx, int64_t byte_val) {
    if (b == 0 || idx < 0) return b;
    int64_t uniq = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (idx < hdr->len) {
        ((uint8_t*)hdr->fields)[idx] = (uint8_t)(byte_val & 0xFF);
    }
    return uniq;
}

int64_t taut_bytes_push(int64_t b, int64_t byte_val) {
    uint8_t bv = (uint8_t)(byte_val & 0xFF);
    if (b == 0) return taut_bytes_filled(1, (int64_t)bv);
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    int64_t old_len = hdr->len;
    int64_t cap_bytes = hdr->cap * 8;
#ifdef TAUT_THREAD_SAFE
    int is_uniq = taut_rc_is_unique_mt(hdr);
#else
    int is_uniq = hdr->rc == 1;
#endif
    if (is_uniq && old_len < cap_bytes) {
        ((uint8_t*)hdr->fields)[old_len] = bv;
        hdr->len = old_len + 1;
        return b;
    }
    if (!is_uniq) {
        taut_cow_record_abi(10, old_len, old_len);
    }
    int64_t new_cap = (old_len >= cap_bytes)
        ? taut_rt_core_next_bytes_cap(cap_bytes, old_len + 1)
        : taut_rt_core_next_bytes_cap(0, old_len + 16);
    int64_t new_words = taut_rt_core_bytes_words(new_cap, 0);
    TautObj* fresh = taut_rc_alloc_raw(10, old_len + 1, new_words);
    uint8_t* dst = (uint8_t*)fresh->fields;
    if (old_len > 0) TAUT_MEMCPY(dst, (const void*)hdr->fields, (size_t)old_len);
    dst[old_len] = bv;
    taut_rc_dec(b);
    return (int64_t)(uintptr_t)fresh;
}

static int64_t taut_bytes_append_raw(int64_t b, const uint8_t* src, int64_t add_len) {
    if (add_len <= 0) return b == 0 ? taut_bytes_new(0) : b;
    if (b == 0) {
        int64_t words = taut_rt_core_bytes_words(add_len, 0);
        TautObj* obj = taut_rc_alloc_raw(10, add_len, words);
        TAUT_MEMCPY((uint8_t*)obj->fields, src, (size_t)add_len);
        return (int64_t)(uintptr_t)obj;
    }
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    int64_t old_len = hdr->len;
    int64_t new_len = old_len + add_len;
    int64_t cap_bytes = hdr->cap * 8;
#ifdef TAUT_THREAD_SAFE
    int is_uniq = taut_rc_is_unique_mt(hdr);
#else
    int is_uniq = hdr->rc == 1;
#endif
    if (is_uniq && new_len <= cap_bytes) {
        uint8_t* dst = (uint8_t*)hdr->fields;
        if (src >= dst && src < dst + old_len) {
            for (int64_t i = 0; i < add_len; i++) dst[old_len + i] = src[i];
        } else {
            TAUT_MEMCPY(dst + old_len, src, (size_t)add_len);
        }
        hdr->len = new_len;
        return b;
    }
    if (!is_uniq) {
        taut_cow_record_abi(10, old_len, old_len);
    }
    int64_t new_cap = taut_rt_core_next_bytes_cap(cap_bytes, new_len);
    int64_t new_words = taut_rt_core_bytes_words(new_cap, 0);
    TautObj* fresh = taut_rc_alloc_raw(10, new_len, new_words);
    uint8_t* dst = (uint8_t*)fresh->fields;
    if (old_len > 0) TAUT_MEMCPY(dst, (const void*)hdr->fields, (size_t)old_len);
    TAUT_MEMCPY(dst + old_len, src, (size_t)add_len);
    taut_rc_dec(b);
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_bytes_append(int64_t b, int64_t other) {
    if (other == 0) return b == 0 ? taut_bytes_new(0) : b;
    TautObj* ho = (TautObj*)(uintptr_t)other;
    return taut_bytes_append_raw(b, (const uint8_t*)ho->fields, ho->len);
}

int64_t taut_bytes_push_text(int64_t b, int64_t s) {
    if (s == 0) return b == 0 ? taut_bytes_new(0) : b;
    TautObj* hs = (TautObj*)(uintptr_t)s;
    return taut_bytes_append_raw(b, (const uint8_t*)hs->fields, hs->len);
}

int64_t taut_bytes_append_range(int64_t dst, int64_t src, int64_t start, int64_t count) {
    if (src == 0 || count <= 0) return dst == 0 ? taut_bytes_new(0) : dst;
    if (start < 0) {
        count += start;
        start = 0;
        if (count <= 0) return dst == 0 ? taut_bytes_new(0) : dst;
    }
    TautObj* hs = (TautObj*)(uintptr_t)src;
    if (start >= hs->len) return dst == 0 ? taut_bytes_new(0) : dst;
    if (count > hs->len - start) count = hs->len - start;
    return taut_bytes_append_raw(dst, (const uint8_t*)hs->fields + start, count);
}

int64_t taut_bytes_clear(int64_t b) {
    if (b == 0) return taut_bytes_new(0);
    TautObj* hdr = (TautObj*)(uintptr_t)b;
#ifdef TAUT_THREAD_SAFE
    int is_uniq = taut_rc_is_unique_mt(hdr);
#else
    int is_uniq = hdr->rc == 1;
#endif
    if (is_uniq) {
        hdr->len = 0;
        return b;
    }
    taut_cow_record_abi(10, hdr->len, 0);
    int64_t cap_bytes = hdr->cap * 8;
    taut_rc_dec(b);
    return taut_bytes_new(cap_bytes);
}

int64_t taut_bytes_read_u16_le(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 2 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    return (int64_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

int64_t taut_bytes_read_u16_be(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 2 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    return (int64_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

int64_t taut_bytes_read_u32_le(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 4 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    uint32_t v = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
    return (int64_t)(uint64_t)v;
}

int64_t taut_bytes_read_u32_be(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 4 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    uint32_t v = ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
    return (int64_t)(uint64_t)v;
}

int64_t taut_bytes_read_u64_le(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 8 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i] << (i * 8));
    return (int64_t)v;
}

int64_t taut_bytes_read_u64_be(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 8 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v = (v << 8) | (uint64_t)p[i];
    return (int64_t)v;
}

int64_t taut_bytes_write_u16_le(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t u = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)u;
    if (off + 2 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint16_t v = (uint16_t)val;
        p[0] = (uint8_t)(v & 0xFF);
        p[1] = (uint8_t)((v >> 8) & 0xFF);
    }
    return u;
}

int64_t taut_bytes_write_u16_be(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t u = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)u;
    if (off + 2 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint16_t v = (uint16_t)val;
        p[0] = (uint8_t)((v >> 8) & 0xFF);
        p[1] = (uint8_t)(v & 0xFF);
    }
    return u;
}

int64_t taut_bytes_write_u32_le(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t u = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)u;
    if (off + 4 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint32_t v = (uint32_t)val;
        p[0] = (uint8_t)(v & 0xFF);
        p[1] = (uint8_t)((v >> 8) & 0xFF);
        p[2] = (uint8_t)((v >> 16) & 0xFF);
        p[3] = (uint8_t)((v >> 24) & 0xFF);
    }
    return u;
}

int64_t taut_bytes_write_u32_be(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t u = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)u;
    if (off + 4 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint32_t v = (uint32_t)val;
        p[0] = (uint8_t)((v >> 24) & 0xFF);
        p[1] = (uint8_t)((v >> 16) & 0xFF);
        p[2] = (uint8_t)((v >> 8) & 0xFF);
        p[3] = (uint8_t)(v & 0xFF);
    }
    return u;
}

int64_t taut_bytes_write_u64_le(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t u = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)u;
    if (off + 8 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint64_t v = (uint64_t)val;
        for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (i * 8)) & 0xFF);
    }
    return u;
}

int64_t taut_bytes_write_u64_be(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t u = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)u;
    if (off + 8 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint64_t v = (uint64_t)val;
        for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> ((7 - i) * 8)) & 0xFF);
    }
    return u;
}

int64_t taut_bytes_push_u16_le(int64_t b, int64_t val) {
    uint16_t v = (uint16_t)val;
    uint8_t tmp[2];
    tmp[0] = (uint8_t)(v & 0xFF);
    tmp[1] = (uint8_t)((v >> 8) & 0xFF);
    return taut_bytes_append_raw(b, tmp, 2);
}

int64_t taut_bytes_push_u16_be(int64_t b, int64_t val) {
    uint16_t v = (uint16_t)val;
    uint8_t tmp[2];
    tmp[0] = (uint8_t)((v >> 8) & 0xFF);
    tmp[1] = (uint8_t)(v & 0xFF);
    return taut_bytes_append_raw(b, tmp, 2);
}

int64_t taut_bytes_push_u32_le(int64_t b, int64_t val) {
    uint32_t v = (uint32_t)val;
    uint8_t tmp[4];
    tmp[0] = (uint8_t)(v & 0xFF);
    tmp[1] = (uint8_t)((v >> 8) & 0xFF);
    tmp[2] = (uint8_t)((v >> 16) & 0xFF);
    tmp[3] = (uint8_t)((v >> 24) & 0xFF);
    return taut_bytes_append_raw(b, tmp, 4);
}

int64_t taut_bytes_push_u32_be(int64_t b, int64_t val) {
    uint32_t v = (uint32_t)val;
    uint8_t tmp[4];
    tmp[0] = (uint8_t)((v >> 24) & 0xFF);
    tmp[1] = (uint8_t)((v >> 16) & 0xFF);
    tmp[2] = (uint8_t)((v >> 8) & 0xFF);
    tmp[3] = (uint8_t)(v & 0xFF);
    return taut_bytes_append_raw(b, tmp, 4);
}

int64_t taut_bytes_push_u64_le(int64_t b, int64_t val) {
    uint64_t v = (uint64_t)val;
    uint8_t tmp[8];
    for (int i = 0; i < 8; i++) tmp[i] = (uint8_t)((v >> (i * 8)) & 0xFF);
    return taut_bytes_append_raw(b, tmp, 8);
}

int64_t taut_bytes_push_u64_be(int64_t b, int64_t val) {
    uint64_t v = (uint64_t)val;
    uint8_t tmp[8];
    for (int i = 0; i < 8; i++) tmp[i] = (uint8_t)((v >> ((7 - i) * 8)) & 0xFF);
    return taut_bytes_append_raw(b, tmp, 8);
}

int64_t taut_bytes_slice(int64_t owner, int64_t start, int64_t end) {
    int64_t olen = owner == 0 ? 0 : ((TautObj*)(uintptr_t)owner)->len;
    int64_t st = taut_rt_core_clamp_slice_start(olen, start);
    int64_t en = taut_rt_core_clamp_slice_end(olen, st, end);
    TautObj* sl = taut_rc_alloc_raw(11, 3, 3);
    sl->rc_mask = 1;
    sl->fields[0] = taut_rc_inc(owner);
    sl->fields[1] = st;
    sl->fields[2] = en - st;
    return (int64_t)(uintptr_t)sl;
}

int64_t taut_slice_len(int64_t sl) {
    return sl == 0 ? 0 : ((TautObj*)(uintptr_t)sl)->fields[2];
}

int64_t taut_slice_get(int64_t sl, int64_t idx) {
    if (sl == 0 || idx < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)sl;
    int64_t owner = hdr->fields[0];
    int64_t off = hdr->fields[1];
    int64_t len = hdr->fields[2];
    if (owner == 0 || idx >= len) return 0;
    return (int64_t)((const uint8_t*)((TautObj*)(uintptr_t)owner)->fields)[off + idx];
}

int64_t taut_bytes_to_text(int64_t b) {
    if (b == 0) return taut_text_new(0, 0);
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    return taut_text_new((int64_t)(uintptr_t)hdr->fields, hdr->len);
}

int64_t taut_bytes_slice_to_text(int64_t b, int64_t start, int64_t end) {
    if (b == 0) return taut_text_new(0, 0);
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    int64_t st = taut_rt_core_clamp_slice_start(hdr->len, start);
    int64_t en = taut_rt_core_clamp_slice_end(hdr->len, st, end);
    if (en <= st) return taut_text_new(0, 0);
    return taut_text_new((int64_t)(uintptr_t)((const uint8_t*)hdr->fields + st), en - st);
}

int64_t taut_bytes_eq_range(int64_t a, int64_t a_off, int64_t b, int64_t b_off, int64_t n) {
    if (n <= 0) return 1;
    if (a == 0 || b == 0 || a_off < 0 || b_off < 0) return 0;
    TautObj* ha = (TautObj*)(uintptr_t)a;
    TautObj* hb = (TautObj*)(uintptr_t)b;
    if (a_off + n > ha->len || b_off + n > hb->len) return 0;
    return TAUT_MEMCMP((const uint8_t*)ha->fields + a_off, (const uint8_t*)hb->fields + b_off, (size_t)n) == 0 ? 1 : 0;
}

int64_t taut_bytes_eq_text_range(int64_t b, int64_t off, int64_t n, int64_t s) {
    if (s == 0) return n == 0 ? 1 : 0;
    TautObj* hs = (TautObj*)(uintptr_t)s;
    if (n != hs->len) return 0;
    if (n <= 0) return 1;
    if (b == 0 || off < 0) return 0;
    TautObj* hb = (TautObj*)(uintptr_t)b;
    if (off + n > hb->len) return 0;
    return TAUT_MEMCMP((const uint8_t*)hb->fields + off, (const uint8_t*)hs->fields, (size_t)n) == 0 ? 1 : 0;
}

int64_t taut_bytes_copy_range(int64_t dst, int64_t dst_off, int64_t src, int64_t src_off, int64_t n) {
    if (dst == 0 || src == 0 || n <= 0 || dst_off < 0 || src_off < 0) return dst;
    int64_t uniq = taut_rc_ensure_unique(dst);
    TautObj* hd = (TautObj*)(uintptr_t)uniq;
    TautObj* hs = (TautObj*)(uintptr_t)src;
    if (dst_off + n <= hd->len && src_off + n <= hs->len) {
        uint8_t* dp = (uint8_t*)hd->fields + dst_off;
        const uint8_t* sp = (const uint8_t*)hs->fields + src_off;
#ifdef TAUT_NO_LIBC
        if (dp < sp || dp >= sp + n) {
            TAUT_MEMCPY(dp, sp, (size_t)n);
        } else if (dp > sp) {
            for (int64_t i = n - 1; i >= 0; i--) dp[i] = sp[i];
        }
#else
        memmove(dp, sp, (size_t)n);
#endif
    }
    return uniq;
}

int64_t taut_text_to_bytes(int64_t s) {
    if (s == 0) return taut_bytes_new(0);
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    int64_t lb = hdr->len;
    int64_t words = (lb + 7) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(10, lb, words);
    if (lb > 0) TAUT_MEMCPY(obj->fields, (const void*)hdr->fields, (size_t)lb);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_bytes_ptr(int64_t b) {
    if (b == 0) return 0;
    return (int64_t)(uintptr_t)((TautObj*)(uintptr_t)b)->fields;
}

int64_t taut_list_data_ptr(int64_t xs) {
    if (xs == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)xs;
    int64_t pad = (obj->tag == 17 || obj->tag == 18 || obj->tag == 21) ? 3 : 0;
    return (int64_t)(uintptr_t)(obj->fields + pad);
}
#else
extern int64_t taut_bytes_new(int64_t cap_bytes);
extern int64_t taut_bytes_filled(int64_t len_bytes, int64_t fill_byte);
extern int64_t taut_bytes_len(int64_t b);
extern int64_t taut_bytes_ptr(int64_t b);
extern int64_t taut_bytes_get(int64_t b, int64_t idx);
extern int64_t taut_bytes_set(int64_t b, int64_t idx, int64_t byte_val);
extern int64_t taut_bytes_push(int64_t b, int64_t byte_val);
extern int64_t taut_bytes_append(int64_t dst, int64_t src);
extern int64_t taut_bytes_slice_view(int64_t b, int64_t start, int64_t end);
extern int64_t taut_bytes_push_u16_le(int64_t b, int64_t v);
extern int64_t taut_bytes_push_u32_le(int64_t b, int64_t v);
extern int64_t taut_bytes_push_u64_le(int64_t b, int64_t v);
extern int64_t taut_bytes_write_u16_le(int64_t b, int64_t off, int64_t v);
extern int64_t taut_bytes_write_u32_le(int64_t b, int64_t off, int64_t v);
extern int64_t taut_bytes_write_u64_le(int64_t b, int64_t off, int64_t v);
extern int64_t taut_bytes_read_u16_le(int64_t b, int64_t off);
extern int64_t taut_bytes_read_u32_le(int64_t b, int64_t off);
extern int64_t taut_bytes_read_u64_le(int64_t b, int64_t off);
extern int64_t taut_bytes_read_u16_be(int64_t b, int64_t off);
extern int64_t taut_bytes_read_u32_be(int64_t b, int64_t off);
extern int64_t taut_bytes_read_u64_be(int64_t b, int64_t off);
extern int64_t taut_text_to_bytes(int64_t s);
extern int64_t taut_list_data_ptr(int64_t xs);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_list_elem_stride(int64_t xs) {
    if (xs == 0) return 8;
    TautObj* obj = (TautObj*)(uintptr_t)xs;
    if (obj->tag == 20) return 2;
    if (obj->tag == 19) return 4;
    if (obj->tag == 17) return 16;
    if (obj->tag == 18) return 32;
    if (obj->tag == 21) return obj->fields[0] > 0 ? obj->fields[0] : 8;
    return 8;
}
#else
extern int64_t taut_list_elem_stride(int64_t xs);
#endif

/* Portable GPU host stubs & scalar half/bf16/fma helpers (zero libc) */
#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_gpu_gid_x(void) { return 0; }
int64_t taut_gpu_gid_y(void) { return 0; }
int64_t taut_gpu_gid_z(void) { return 0; }
int64_t taut_gpu_lid_x(void) { return 0; }
int64_t taut_gpu_lid_y(void) { return 0; }
int64_t taut_gpu_lid_z(void) { return 0; }
int64_t taut_gpu_wgid_x(void) { return 0; }
int64_t taut_gpu_wgid_y(void) { return 0; }
int64_t taut_gpu_wgid_z(void) { return 0; }
int64_t taut_gpu_lane_id(void) { return 0; }
int64_t taut_gpu_sg_id(void) { return 0; }
int64_t taut_gpu_simd_sum(int64_t x) { return x; }
int64_t taut_gpu_simd_max(int64_t x) { return x; }
int64_t taut_gpu_mma_zero(int64_t s) { (void)s; return 0; }
int64_t taut_gpu_mma_load_a(int64_t r, int64_t b, int64_t o, int64_t st, int64_t tr) { (void)r; (void)b; (void)o; (void)st; (void)tr; return 0; }
int64_t taut_gpu_mma_load_b(int64_t r, int64_t b, int64_t o, int64_t st, int64_t tr) { (void)r; (void)b; (void)o; (void)st; (void)tr; return 0; }
int64_t taut_gpu_mma_load_c(int64_t c, int64_t b, int64_t o, int64_t st) { (void)c; (void)b; (void)o; (void)st; return 0; }
int64_t taut_gpu_mma_mad(int64_t c, int64_t a, int64_t b) { (void)c; (void)a; (void)b; return 0; }
int64_t taut_gpu_mma_store_sh(int64_t c, int64_t b, int64_t o, int64_t st) { (void)c; (void)b; (void)o; (void)st; return 0; }
int64_t taut_gpu_simd_barrier(void) { return 0; }

int64_t taut_gpu_u16_bits_to_f32(int64_t u) {
    uint16_t h = (uint16_t)(u & 0xFFFF);
    uint32_t s = ((uint32_t)(h >> 15)) << 31;
    uint32_t e = (h >> 10) & 31;
    uint32_t m = h & 1023;
    uint32_t f32 = 0;
    if (e == 0) {
        if (m != 0) {
            int sh = 0;
            while ((m & 1024) == 0) { m <<= 1; sh++; }
            f32 = s | ((uint32_t)(127 - 14 - sh) << 23) | ((m & 1023) << 13);
        } else {
            f32 = s;
        }
    } else if (e == 31) {
        f32 = s | (255u << 23) | (m << 13);
    } else {
        f32 = s | ((e + 112u) << 23) | (m << 13);
    }
    return (int64_t)f32;
}

int64_t taut_gpu_u16_bits_to_f16(int64_t u) {
    return taut_gpu_u16_bits_to_f32(u);
}

int64_t taut_gpu_u8_to_i8_f32(int64_t b) {
    union { uint32_t bits; float value; } u;
    u.value = (float)(int8_t)(b & 0xFF);
    return (int64_t)u.bits;
}

int64_t taut_gpu_fma(int64_t a, int64_t b, int64_t c) {
    union { uint32_t bits; float value; } ua = { .bits = (uint32_t)a };
    union { uint32_t bits; float value; } ub = { .bits = (uint32_t)b };
    union { uint32_t bits; float value; } uc = { .bits = (uint32_t)c };
    union { uint32_t bits; float value; } ur;
    ur.value = ua.value * ub.value + uc.value;
    return (int64_t)ur.bits;
}

int64_t taut_gpu_barrier(void) { return 0; }
#ifdef TAUT_JIT_RUNTIME
int64_t taut_gpu_shared_f32(int64_t n) { return taut_list_filled(n, 0, 0); }
int64_t taut_gpu_shared_f16(int64_t n) { return taut_list_filled(n, 0, 0); }
int64_t taut_gpu_shared_i32(int64_t n) { return taut_list_filled(n, 0, 0); }
int64_t taut_gpu_shared_u32(int64_t n) { return taut_list_filled(n, 0, 0); }
#else
int64_t taut_gpu_shared_f32(int64_t n) { int64_t z = 0; return taut_flat_list_filled(n, 4, &z); }
int64_t taut_gpu_shared_f16(int64_t n) { int64_t z = 0; return taut_flat_list_filled(n, 2, &z); }
int64_t taut_gpu_shared_i32(int64_t n) { int64_t z = 0; return taut_flat_list_filled(n, 4, &z); }
int64_t taut_gpu_shared_u32(int64_t n) { int64_t z = 0; return taut_flat_list_filled(n, 4, &z); }
#endif
int64_t taut_gpu_target_has_subgroups(void) { return 0; }
int64_t taut_gpu_target_has_f16(void) { return 0; }
int64_t taut_gpu_target_is_wgsl(void) { return 0; }
#else
extern int64_t taut_gpu_gid_x(void);
extern int64_t taut_gpu_gid_y(void);
extern int64_t taut_gpu_gid_z(void);
extern int64_t taut_gpu_lid_x(void);
extern int64_t taut_gpu_lid_y(void);
extern int64_t taut_gpu_lid_z(void);
extern int64_t taut_gpu_wgid_x(void);
extern int64_t taut_gpu_wgid_y(void);
extern int64_t taut_gpu_wgid_z(void);
extern int64_t taut_gpu_lane_id(void);
extern int64_t taut_gpu_sg_id(void);
extern int64_t taut_gpu_simd_sum(int64_t x);
extern int64_t taut_gpu_simd_max(int64_t x);
extern int64_t taut_gpu_mma_zero(int64_t s);
extern int64_t taut_gpu_mma_load_a(int64_t r, int64_t b, int64_t o, int64_t st, int64_t tr);
extern int64_t taut_gpu_mma_load_b(int64_t r, int64_t b, int64_t o, int64_t st, int64_t tr);
extern int64_t taut_gpu_mma_load_c(int64_t c, int64_t b, int64_t o, int64_t st);
extern int64_t taut_gpu_mma_mad(int64_t c, int64_t a, int64_t b);
extern int64_t taut_gpu_mma_store_sh(int64_t c, int64_t b, int64_t o, int64_t st);
extern int64_t taut_gpu_simd_barrier(void);
extern int64_t taut_gpu_u16_bits_to_f32(int64_t u);
extern int64_t taut_gpu_u16_bits_to_f16(int64_t u);
extern int64_t taut_gpu_u8_to_i8_f32(int64_t b);
extern int64_t taut_gpu_fma(int64_t a, int64_t b, int64_t c);
extern int64_t taut_gpu_barrier(void);
extern int64_t taut_gpu_shared_f32(int64_t n);
extern int64_t taut_gpu_shared_f16(int64_t n);
extern int64_t taut_gpu_shared_i32(int64_t n);
extern int64_t taut_gpu_shared_u32(int64_t n);
extern int64_t taut_gpu_target_has_subgroups(void);
extern int64_t taut_gpu_target_has_f16(void);
extern int64_t taut_gpu_target_is_wgsl(void);
#endif

#endif /* TAUT_PORTABLE_SYSTEMS */

/* Compiler-rt signed 64-bit checked-multiply helpers for zero-libc Wasm32 & Freestanding MCUs
 * where LLVM lowers `@llvm.smul.with.overflow.i64` to `__multi3` (Wasm32) or `__mulodi4`. */
#if (defined(TAUT_TARGET_WASM32) || defined(TAUT_TARGET_FREESTANDING)) && !defined(TAUT_MULODI4_DEFINED)
#define TAUT_MULODI4_DEFINED 1
typedef struct { uint64_t lo; uint64_t hi; } taut_u128_t;
taut_u128_t __multi3(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi) {
    uint64_t a0 = a_lo & 0xFFFFFFFFULL, a1 = a_lo >> 32;
    uint64_t b0 = b_lo & 0xFFFFFFFFULL, b1 = b_lo >> 32;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    taut_u128_t r;
    r.lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
    r.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32) + a_lo * b_hi + a_hi * b_lo;
    return r;
}
int64_t __mulodi4(int64_t a, int64_t b, int* overflow) {
    *overflow = 0;
    if (a == 0 || b == 0) return 0;
    int64_t min64 = (int64_t)0x8000000000000000ULL;
    uint64_t prod_u = (uint64_t)a * (uint64_t)b;
    int64_t res = (int64_t)prod_u;
    if ((a == min64 && b == -1) || (b == min64 && a == -1) || (res / a != b)) {
        *overflow = 1;
    }
    return res;
}
#endif
#endif /* !(PURE_TAUT_CORE && PURE_TAUT_PAL && hosted) */
