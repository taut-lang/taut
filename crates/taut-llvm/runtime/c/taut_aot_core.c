/* ===== Taut LLVM AOT Runtime Extensions (appended after crates/taut-rt/c/taut_perceus_core.c) ===== */

typedef struct {
    const char* fn_name;
    const char* file;
    int64_t line;
} TautTraceFrame;


#ifdef TAUT_RT_MINIMAL_SIZE
void taut_trace_push(int64_t fn_name_ptr, int64_t file_ptr, int64_t line) {
    (void)fn_name_ptr; (void)file_ptr; (void)line;
}
void taut_trace_pop(void) {}
static void taut_print_backtrace(void) {}
#else
static TAUT_TLS TautTraceFrame g_tn_trace_stack[256];
static TAUT_TLS int g_tn_trace_depth = 0;

void taut_trace_push(int64_t fn_name_ptr, int64_t file_ptr, int64_t line) {
    if (g_tn_trace_depth >= 0 && g_tn_trace_depth < 256) {
        g_tn_trace_stack[g_tn_trace_depth].fn_name = (const char*)(uintptr_t)fn_name_ptr;
        g_tn_trace_stack[g_tn_trace_depth].file = (const char*)(uintptr_t)file_ptr;
        g_tn_trace_stack[g_tn_trace_depth].line = line;
    }
    g_tn_trace_depth++;
}

void taut_trace_pop(void) {
    if (g_tn_trace_depth > 0) g_tn_trace_depth--;
}

static void taut_print_backtrace(void) {
    int n = g_tn_trace_depth < 256 ? g_tn_trace_depth : 256;
    if (n > 0) {
        fprintf(stderr, "stack backtrace:\n");
        for (int idx = 0, i = n - 1; i >= 0; i--, idx++) {
            const char* fn = g_tn_trace_stack[i].fn_name ? g_tn_trace_stack[i].fn_name : "<unknown>";
            const char* fi = g_tn_trace_stack[i].file ? g_tn_trace_stack[i].file : "<unknown>";
            fprintf(stderr, "  %2d: %s (%s:%lld)\n", idx, fn, fi, (long long)g_tn_trace_stack[i].line);
        }
        return;
    }
#ifdef TAUT_HAVE_EXECINFO
    void* addrs[64];
    int frames = backtrace(addrs, 64);
    if (frames > 0) {
        char** syms = backtrace_symbols(addrs, frames);
        if (syms) {
            fprintf(stderr, "stack backtrace:\n");
            for (int i = 0; i < frames; i++) {
                fprintf(stderr, "  %2d: %s\n", i, syms[i]);
            }
            free(syms);
        }
    }
#endif
}
#endif

int64_t taut_rt_panic(int64_t msg_obj, int64_t file_ptr, int64_t line) {
    const char* file = file_ptr ? (const char*)(uintptr_t)file_ptr : "<unknown>";
    if (msg_obj != 0) {
        TautObj* s = (TautObj*)(uintptr_t)msg_obj;
        fprintf(stderr, "TAUT PANIC: %.*s at %s:%lld\n", (int)s->len, (const char*)s->fields, file, (long long)line);
    } else {
        fprintf(stderr, "TAUT PANIC at %s:%lld\n", file, (long long)line);
    }
    taut_print_backtrace();
    fflush(stderr);
    exit(101);
    return 0;
}

void taut_rt_assert_fail(int64_t line) {
#ifdef TAUT_RT_MINIMAL_SIZE
    const char* file = "<unknown>";
#else
    const char* file = (g_tn_trace_depth > 0 && g_tn_trace_depth <= 256 && g_tn_trace_stack[g_tn_trace_depth - 1].file)
        ? g_tn_trace_stack[g_tn_trace_depth - 1].file
        : "<unknown>";
#endif
    fprintf(stderr, "TAUT ASSERTION FAILED at %s:%lld\n", file, (long long)line);
    taut_print_backtrace();
    fflush(stderr);
    exit(1);
}

void taut_rt_overflow_trap(int64_t line) {
#ifdef TAUT_RT_MINIMAL_SIZE
    const char* file = "<unknown>";
#else
    const char* file = (g_tn_trace_depth > 0 && g_tn_trace_depth <= 256 && g_tn_trace_stack[g_tn_trace_depth - 1].file)
        ? g_tn_trace_stack[g_tn_trace_depth - 1].file
        : "<unknown>";
#endif
    fprintf(stderr, "TAUT INTEGER OVERFLOW TRAP at %s:%lld\n", file, (long long)line);
    taut_print_backtrace();
    fflush(stderr);
    exit(1);
}

int64_t taut_tg_host_unsupported(int64_t op_name_obj) {
    TautObj* s = (TautObj*)(uintptr_t)op_name_obj;
    if (s && s->len > 0) {
        fprintf(stderr, "TAUT RUNTIME ERROR: GPU tensor primitive `%.*s` has no equivalent CPU host implementation (execute on GPU via shader export/dispatch, not host fallback)\n", (int)s->len, (const char*)s->fields);
    } else {
        fprintf(stderr, "TAUT RUNTIME ERROR: GPU tensor primitive has no equivalent CPU host implementation (execute on GPU via shader export/dispatch, not host fallback)\n");
    }
    fflush(stderr);
    exit(1);
    return 0;
}

int64_t taut_rt_print_int(int64_t v) {
    printf("%lld\n", (long long)v);
    fflush(stdout);
    return v;
}

int64_t taut_rt_print_float(int64_t bits) {
    union { double d; int64_t i; } u;
    u.i = bits;
    double d = (u.d == 0.0) ? 0.0 : u.d;
    printf("%.15g\n", d);
    fflush(stdout);
    return 0;
}

int64_t taut_rt_print_bool(int64_t v) {
    fputs(v ? "true\n" : "false\n", stdout);
    fflush(stdout);
    return 0;
}

int64_t taut_rt_print_text(int64_t s) {
    if (s != 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)s;
        if (hdr->len > 0) {
            fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, stdout);
        }
    }
    fputc('\n', stdout);
    fflush(stdout);
    return 0;
}

int64_t taut_rt_print_int_part(int64_t v) {
    printf("%lld ", (long long)v);
    return v;
}

int64_t taut_rt_print_float_part(int64_t bits) {
    union { double d; int64_t i; } u;
    u.i = bits;
    double d = (u.d == 0.0) ? 0.0 : u.d;
    printf("%.15g ", d);
    return 0;
}

int64_t taut_rt_print_bool_part(int64_t v) {
    fputs(v ? "true " : "false ", stdout);
    return 0;
}

int64_t taut_rt_print_text_part(int64_t s) {
    if (s != 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)s;
        if (hdr->len > 0) {
            fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, stdout);
        }
    }
    fputc(' ', stdout);
    return 0;
}

/* Portable text/float primitives live in `crates/taut-rt/c/taut_portable_core.c`. */

typedef struct {
    uint8_t* data;
    size_t len;
    size_t cap;
    uint8_t inline_buf[128];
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

__attribute__((noinline))
static void taut_buf_grow(TautBuf* b, size_t need) {
    size_t nc = b->cap * 2;
    while (nc < need) nc *= 2;
    if (b->data == b->inline_buf) {
        uint8_t* heap = (uint8_t*)malloc(nc);
        if (b->len > 0) memcpy(heap, b->inline_buf, b->len);
        b->data = heap;
    } else {
        b->data = (uint8_t*)realloc(b->data, nc);
    }
    b->cap = nc;
}

int64_t taut_buf_push_str(int64_t h, int64_t s) {
    if (__builtin_expect(h == 0 || s == 0, 0)) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    size_t n = (size_t)hdr->len;
    if (n > 0) {
        if (__builtin_expect(b->len + n > b->cap, 0)) taut_buf_grow(b, b->len + n);
        memcpy(b->data + b->len, (const void*)hdr->fields, n);
        b->len += n;
    }
    return (int64_t)b->len;
}

int64_t taut_buf_push_slice(int64_t h, int64_t s, int64_t start, int64_t end) {
    if (__builtin_expect(h == 0 || s == 0, 0)) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    int64_t slen = hdr->len;
    int64_t st = start < 0 ? 0 : (start > slen ? slen : start);
    int64_t en = end < 0 ? 0 : (end > slen ? slen : end);
    if (en > st) {
        size_t n = (size_t)(en - st);
        if (__builtin_expect(b->len + n > b->cap, 0)) taut_buf_grow(b, b->len + n);
        memcpy(b->data + b->len, (const uint8_t*)hdr->fields + st, n);
        b->len += n;
    }
    return (int64_t)b->len;
}

int64_t taut_buf_push_bytes_range(int64_t h, int64_t bytes_obj, int64_t start, int64_t end) {
    return taut_buf_push_slice(h, bytes_obj, start, end);
}

int64_t taut_buf_push_byte(int64_t h, int64_t byte_val) {
    if (__builtin_expect(h == 0, 0)) return 0;
    TautBuf* b = (TautBuf*)(uintptr_t)h;
    if (__builtin_expect(b->len + 1 > b->cap, 0)) taut_buf_grow(b, b->len + 1);
    b->data[b->len++] = (uint8_t)(byte_val & 0xFF);
    return (int64_t)b->len;
}

int64_t taut_buf_finish(int64_t h) {
    if (__builtin_expect(h == 0, 0)) return taut_text_new(0, 0);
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

extern int64_t taut_fn_main(void);
