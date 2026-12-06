/* ===== Taut Standalone Wasm32 Runtime Shell (Zero libc / `-msimd128`) =====
 * Composed on top of the single unified Perceus RC core (`crates/taut-rt/c/taut_perceus_core.c`)
 * with `-DTAUT_TARGET_WASM32` so Wasm32 shares bit-identical TautObj header ABI,
 * `TAUT_RC_MASK_OVERFLOW`, COW, Drop, Weak, Text, List, Flat SIMD/POD Lists, Cell, and AsyncFrame.
 *
 * Provides Wasm32-specific zero-libc extensions:
 *   - Trap / print stubs
 *   - Text helpers, `TautBuf`, and accurate zero-libc `%.15g` decimal `taut_float_to_text`
 *   - `Bytes` operations (including zero-copy range compare/copy/slice primitives)
 *   - GPU host stubs & freestanding math (`exp`, `log`, `pow`, `sin`, `cos`, `tanh`, `sqrt`)
 *   - JS/TS <-> Wasm32 linear memory bridge exports
 */

#ifndef TAUT_PERCEUS_CORE_INCLUDED
#  define TAUT_TARGET_WASM32 1
#  include "../../../taut-rt/c/taut_perceus_core.c"
#endif

void taut_rt_assert_fail(int64_t line) { (void)line; __builtin_trap(); }
void taut_trace_push(int64_t f, int64_t fi, int64_t l) { (void)f; (void)fi; (void)l; }
void taut_trace_pop(void) {}
int64_t taut_rt_panic(int64_t m, int64_t fi, int64_t l) { (void)m; (void)fi; (void)l; __builtin_trap(); }
void taut_rt_overflow_trap(int64_t line) { (void)line; __builtin_trap(); }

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

int64_t taut_float_to_text(int64_t bits);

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
    int64_t st = start < 0 ? 0 : (start > len ? len : start);
    int64_t en = end < 0 ? 0 : (end > len ? len : end);
    if (st >= en) return taut_text_new(0, 0);
    return taut_text_new((int64_t)(uintptr_t)((const uint8_t*)hdr->fields + st), en - st);
}

int64_t taut_byte_to_text(int64_t b) {
    uint8_t ch = (uint8_t)(b & 0xFF);
    return taut_text_new((int64_t)(uintptr_t)&ch, 1);
}

int64_t taut_str_concat(int64_t a, int64_t b) {
    int64_t la = a ? ((TautObj*)(uintptr_t)a)->len : 0;
    int64_t lb = b ? ((TautObj*)(uintptr_t)b)->len : 0;
    int64_t total = la + lb;
    int64_t words = (total + 8) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(5, total, words);
    uint8_t* dst = (uint8_t*)obj->fields;
    if (la > 0) memcpy(dst, ((TautObj*)(uintptr_t)a)->fields, (size_t)la);
    if (lb > 0) memcpy(dst + la, ((TautObj*)(uintptr_t)b)->fields, (size_t)lb);
    dst[total] = 0;
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_int_to_float(int64_t v) { union { double d; int64_t i; } u; u.d = (double)v; return u.i; }
int64_t taut_float_to_int(int64_t bits) { union { double d; int64_t i; } u; u.i = bits; return (int64_t)u.d; }

/* Zero-libc decimal float formatter matching `snprintf("%.15g")` semantics across finite/subnormal/specials. */
int64_t taut_float_to_text(int64_t bits) {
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

    uint64_t sig = (uint64_t)(d * 1e14 + 0.5);
    if (sig >= 1000000000000000ULL) {
        sig /= 10;
        exp10 += 1;
    }
    char digs[16];
    for (int i = 14; i >= 0; i--) {
        digs[i] = (char)('0' + (sig % 10));
        sig /= 10;
    }
    int ndig = 15;
    while (ndig > 1 && digs[ndig - 1] == '0') ndig--;

    if (exp10 >= -4 && exp10 < 15) {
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

/* Zero-libc IEEE-754 decimal float parser matching `strtod` semantics (signs, frac, exp, nan/inf). */
int64_t taut_parse_float(int64_t s) {
    if (s == 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    const uint8_t* p = (const uint8_t*)hdr->fields;
    int64_t n = hdr->len;
    int64_t i = 0;
    while (i < n && (p[i] == ' ' || p[i] == '\t' || p[i] == '\n' || p[i] == '\r')) i++;
    if (i >= n) return 0;

    int neg = 0;
    if (p[i] == '-') { neg = 1; i++; }
    else if (p[i] == '+') { i++; }
    if (i >= n) return 0;

    uint8_t c0 = (uint8_t)(p[i] | 32);
    if (c0 == 'n' && i + 2 < n && (p[i + 1] | 32) == 'a' && (p[i + 2] | 32) == 'n') {
        uint64_t qnan = 0x7FF8000000000000ULL | (neg ? (1ULL << 63) : 0ULL);
        return (int64_t)qnan;
    }
    if (c0 == 'i' && i + 2 < n && (p[i + 1] | 32) == 'n' && (p[i + 2] | 32) == 'f') {
        uint64_t inf = 0x7FF0000000000000ULL | (neg ? (1ULL << 63) : 0ULL);
        return (int64_t)inf;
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
    if (!saw_digit) return 0;
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        i++;
        int eneg = 0;
        if (i < n && p[i] == '-') { eneg = 1; i++; }
        else if (i < n && p[i] == '+') { i++; }
        int ev = 0;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            if (ev < 10000) ev = ev * 10 + (int)(p[i] - '0');
            i++;
        }
        exp10 += eneg ? -ev : ev;
    }

    double val = (double)mant;
    if (mant != 0 && exp10 != 0) {
        static const double pow_pos[9] = { 1e1, 1e2, 1e4, 1e8, 1e16, 1e32, 1e64, 1e128, 1e256 };
        static const double pow_neg[9] = { 1e-1, 1e-2, 1e-4, 1e-8, 1e-16, 1e-32, 1e-64, 1e-128, 1e-256 };
        int ae = exp10 < 0 ? -exp10 : exp10;
        if (ae > 350) {
            val = exp10 > 0 ? __builtin_inf() : 0.0;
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

int64_t taut_bytes_new(int64_t cap_bytes) {
    int64_t words = (cap_bytes + 7) / 8; if (words < 1) words = 1;
    return (int64_t)(uintptr_t)taut_rc_alloc_raw(10, 0, words);
}
int64_t taut_bytes_filled(int64_t len_bytes, int64_t fill_byte) {
    if (len_bytes < 0) len_bytes = 0;
    int64_t words = (len_bytes + 7) / 8; if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(10, len_bytes, words);
    if (len_bytes > 0) memset(obj->fields, (int)(fill_byte & 0xFF), (size_t)len_bytes);
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_bytes_len(int64_t b) { return b == 0 ? 0 : ((TautObj*)(uintptr_t)b)->len; }
int64_t taut_bytes_ptr(int64_t b) { return b == 0 ? 0 : (int64_t)(uintptr_t)((TautObj*)(uintptr_t)b)->fields; }
int64_t taut_bytes_get(int64_t b, int64_t idx) {
    if (b == 0 || idx < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (idx >= hdr->len) return 0;
    return (int64_t)((const uint8_t*)hdr->fields)[idx];
}
int64_t taut_bytes_set(int64_t b, int64_t idx, int64_t bv) {
    if (b == 0 || idx < 0) return b;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (idx >= hdr->len) return b;
    if (hdr->rc > 1) {
        int64_t words = (hdr->len + 7) / 8; if (words < 1) words = 1;
        TautObj* fresh = taut_rc_alloc_raw(10, hdr->len, words);
        memcpy(fresh->fields, hdr->fields, (size_t)hdr->len);
        taut_rc_dec(b);
        hdr = fresh;
    }
    ((uint8_t*)hdr->fields)[idx] = (uint8_t)(bv & 0xFF);
    return (int64_t)(uintptr_t)hdr;
}
int64_t taut_bytes_read_u16_le(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 2 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    return (int64_t)((uint32_t)p[0] | ((uint32_t)p[1] << 8));
}
int64_t taut_bytes_read_u32_le(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 4 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    uint32_t v = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
    return (int64_t)(uint64_t)v;
}
int64_t taut_bytes_read_u64_le(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 8 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    uint64_t lo = (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24);
    uint64_t hi = (uint64_t)p[4] | ((uint64_t)p[5] << 8) | ((uint64_t)p[6] << 16) | ((uint64_t)p[7] << 24);
    return (int64_t)(lo | (hi << 32));
}
int64_t taut_bytes_write_u32_le(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t uniq = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (off + 4 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint32_t v = (uint32_t)val;
        p[0] = (uint8_t)(v & 0xFF); p[1] = (uint8_t)((v >> 8) & 0xFF);
        p[2] = (uint8_t)((v >> 16) & 0xFF); p[3] = (uint8_t)((v >> 24) & 0xFF);
    }
    return uniq;
}
int64_t taut_bytes_write_u64_le(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t uniq = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (off + 8 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint64_t v = (uint64_t)val;
        for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (i * 8)) & 0xFF);
    }
    return uniq;
}
int64_t taut_bytes_read_u16_be(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 2 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    return (int64_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}
int64_t taut_bytes_read_u32_be(int64_t b, int64_t off) {
    if (b == 0 || off < 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    if (off + 4 > hdr->len) return 0;
    const uint8_t* p = (const uint8_t*)hdr->fields + off;
    return (int64_t)(((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3]);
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
    int64_t uniq = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (off + 2 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint16_t v = (uint16_t)val;
        p[0] = (uint8_t)(v & 0xFF);
        p[1] = (uint8_t)((v >> 8) & 0xFF);
    }
    return uniq;
}
int64_t taut_bytes_write_u16_be(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t uniq = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (off + 2 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint16_t v = (uint16_t)val;
        p[0] = (uint8_t)((v >> 8) & 0xFF);
        p[1] = (uint8_t)(v & 0xFF);
    }
    return uniq;
}
int64_t taut_bytes_write_u32_be(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t uniq = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (off + 4 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint32_t v = (uint32_t)val;
        p[0] = (uint8_t)((v >> 24) & 0xFF);
        p[1] = (uint8_t)((v >> 16) & 0xFF);
        p[2] = (uint8_t)((v >> 8) & 0xFF);
        p[3] = (uint8_t)(v & 0xFF);
    }
    return uniq;
}
int64_t taut_bytes_write_u64_be(int64_t b, int64_t off, int64_t val) {
    if (b == 0 || off < 0) return b;
    int64_t uniq = taut_rc_ensure_unique(b);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (off + 8 <= hdr->len) {
        uint8_t* p = (uint8_t*)hdr->fields + off;
        uint64_t v = (uint64_t)val;
        for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> ((7 - i) * 8)) & 0xFF);
    }
    return uniq;
}
int64_t taut_clz(int64_t x) {
    uint64_t u = (uint64_t)x;
    return u == 0 ? 64 : (int64_t)__builtin_clzll(u);
}
int64_t taut_ctz(int64_t x) {
    uint64_t u = (uint64_t)x;
    return u == 0 ? 64 : (int64_t)__builtin_ctzll(u);
}
int64_t taut_popcnt(int64_t x) { return (int64_t)__builtin_popcountll((uint64_t)x); }
int64_t taut_bswap16(int64_t x) { return (int64_t)__builtin_bswap16((uint16_t)x); }
int64_t taut_bswap32(int64_t x) { return (int64_t)__builtin_bswap32((uint32_t)x); }
int64_t taut_bswap64(int64_t x) { return (int64_t)__builtin_bswap64((uint64_t)x); }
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
int64_t taut_f32_to_text(int64_t bits) {
    union { float f; uint32_t u; } u;
    u.u = (uint32_t)bits;
    double d = (double)u.f;
    return taut_float_to_text(d);
}
int64_t taut_parse_f32(int64_t s) {
    double d = taut_parse_float(s);
    union { float f; uint32_t u; } u;
    u.f = (float)d;
    return (int64_t)u.u;
}
int64_t taut_bytes_slice(int64_t owner, int64_t start, int64_t end) {
    int64_t olen = owner == 0 ? 0 : ((TautObj*)(uintptr_t)owner)->len;
    int64_t st = start < 0 ? 0 : (start > olen ? olen : start);
    int64_t en = end < st ? st : (end > olen ? olen : end);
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
int64_t taut_bytes_eq_range(int64_t a, int64_t a_off, int64_t b, int64_t b_off, int64_t n) {
    if (n <= 0) return 1;
    if (a == 0 || b == 0 || a_off < 0 || b_off < 0) return 0;
    TautObj* ha = (TautObj*)(uintptr_t)a;
    TautObj* hb = (TautObj*)(uintptr_t)b;
    if (a_off + n > ha->len || b_off + n > hb->len) return 0;
    return memcmp((const uint8_t*)ha->fields + a_off, (const uint8_t*)hb->fields + b_off, (size_t)n) == 0 ? 1 : 0;
}
int64_t taut_bytes_eq_text_range(int64_t b, int64_t off, int64_t n, int64_t s) {
    if (s == 0) return n == 0 ? 1 : 0;
    TautObj* hs = (TautObj*)(uintptr_t)s;
    if (n != hs->len) return 0;
    if (n <= 0) return 1;
    if (b == 0 || off < 0) return 0;
    TautObj* hb = (TautObj*)(uintptr_t)b;
    if (off + n > hb->len) return 0;
    return memcmp((const uint8_t*)hb->fields + off, (const uint8_t*)hs->fields, (size_t)n) == 0 ? 1 : 0;
}
int64_t taut_bytes_copy_range(int64_t dst, int64_t dst_off, int64_t src, int64_t src_off, int64_t n) {
    if (dst == 0 || src == 0 || n <= 0 || dst_off < 0 || src_off < 0) return dst;
    int64_t uniq = taut_rc_ensure_unique(dst);
    TautObj* hd = (TautObj*)(uintptr_t)uniq;
    TautObj* hs = (TautObj*)(uintptr_t)src;
    if (dst_off + n <= hd->len && src_off + n <= hs->len) {
        uint8_t* dp = (uint8_t*)hd->fields + dst_off;
        const uint8_t* sp = (const uint8_t*)hs->fields + src_off;
        if (dp < sp || dp >= sp + n) {
            memcpy(dp, sp, (size_t)n);
        } else if (dp > sp) {
            for (int64_t i = n - 1; i >= 0; i--) dp[i] = sp[i];
        }
    }
    return uniq;
}
int64_t taut_bytes_slice_to_text(int64_t b, int64_t start, int64_t end) {
    if (b == 0) return taut_text_new(0, 0);
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    int64_t st = start < 0 ? 0 : (start > hdr->len ? hdr->len : start);
    int64_t en = end < 0 ? 0 : (end > hdr->len ? hdr->len : end);
    if (en <= st) return taut_text_new(0, 0);
    return taut_text_new((int64_t)(uintptr_t)((const uint8_t*)hdr->fields + st), en - st);
}
int64_t taut_text_cstr_ptr(int64_t s) {
    if (s == 0) return (int64_t)(uintptr_t)"";
    return (int64_t)(uintptr_t)((TautObj*)(uintptr_t)s)->fields;
}
int64_t taut_bytes_push(int64_t b, int64_t bv) {
    if (b == 0) b = taut_bytes_new(16);
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    int64_t old_len = hdr->len;
    if (hdr->rc == 1 && old_len < hdr->cap * 8) {
        ((uint8_t*)hdr->fields)[old_len] = (uint8_t)(bv & 0xFF);
        hdr->len = old_len + 1;
        return b;
    }
    int64_t nc = (old_len < hdr->cap * 8) ? (hdr->cap * 8) : (hdr->cap * 16);
    if (nc < old_len + 1) nc = old_len + 1;
    if (nc < 16) nc = 16;
    TautObj* fresh = taut_rc_alloc_raw(10, old_len + 1, (nc + 7) / 8);
    if (old_len > 0) memcpy(fresh->fields, hdr->fields, (size_t)old_len);
    ((uint8_t*)fresh->fields)[old_len] = (uint8_t)(bv & 0xFF);
    taut_rc_dec(b);
    return (int64_t)(uintptr_t)fresh;
}
int64_t taut_text_to_bytes(int64_t s) {
    if (s == 0) return taut_bytes_new(0);
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    int64_t words = (hdr->len + 7) / 8; if (words < 1) words = 1;
    TautObj* fresh = taut_rc_alloc_raw(10, hdr->len, words);
    if (hdr->len > 0) memcpy(fresh->fields, hdr->fields, (size_t)hdr->len);
    return (int64_t)(uintptr_t)fresh;
}
int64_t taut_bytes_to_text(int64_t b) {
    if (b == 0) return taut_text_new(0, 0);
    TautObj* hdr = (TautObj*)(uintptr_t)b;
    return taut_text_new((int64_t)(uintptr_t)hdr->fields, hdr->len);
}
int64_t taut_float_is_nan(int64_t bits) {
    union { double d; int64_t i; } u;
    u.i = bits;
    return (u.d != u.d) ? 1 : 0;
}
int64_t taut_float_is_finite(int64_t bits) {
    uint64_t exp = ((uint64_t)bits >> 52) & 0x7FFULL;
    return (exp != 0x7FFULL) ? 1 : 0;
}
int64_t taut_list_data_ptr(int64_t xs) {
    if (xs == 0) return 0;
    return (int64_t)(uintptr_t)((TautObj*)(uintptr_t)xs)->fields;
}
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
    uint32_t f32 = (e == 0) ? s : (e == 31 ? (s | (255u << 23) | (m << 13)) : (s | ((e + 112u) << 23) | (m << 13)));
    return (int64_t)f32;
}
int64_t taut_gpu_u16_bits_to_f16(int64_t u) { return taut_gpu_u16_bits_to_f32(u); }
int64_t taut_gpu_u8_to_i8_f32(int64_t b) {
    union { uint32_t bits; float value; } u; u.value = (float)(int8_t)(b & 0xFF); return (int64_t)u.bits;
}
int64_t taut_gpu_fma(int64_t a, int64_t b, int64_t c) {
    union { uint32_t bits; float value; } ua = { .bits = (uint32_t)a }, ub = { .bits = (uint32_t)b }, uc = { .bits = (uint32_t)c }, ur;
    ur.value = ua.value * ub.value + uc.value; return (int64_t)ur.bits;
}
int64_t taut_gpu_barrier(void) { return 0; }
int64_t taut_gpu_shared_f32(int64_t n) { int64_t z = 0; return taut_flat_list_filled(n, 4, &z); }
int64_t taut_gpu_shared_f16(int64_t n) { int64_t z = 0; return taut_flat_list_filled(n, 2, &z); }
int64_t taut_gpu_target_has_subgroups(void) { return 0; }
int64_t taut_gpu_target_has_f16(void) { return 0; }
int64_t taut_gpu_target_is_wgsl(void) { return 0; }
int64_t taut_tg_host_unsupported(int64_t op_name) { (void)op_name; __builtin_trap(); return 0; }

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
int64_t taut_float_bits(int64_t bits) {
    union { double d; int64_t i; } u;
    u.i = bits;
    if (u.d == 0.0) { u.d = 0.0; return u.i; }
    return bits;
}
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
