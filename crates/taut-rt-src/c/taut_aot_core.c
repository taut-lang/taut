/* ===== Taut LLVM AOT Runtime Extensions (appended after crates/taut-rt-src/c/taut_perceus_core.c) ===== */

#ifdef TAUT_RT_MINIMAL_SIZE
void taut_trace_push(int64_t fn_name_ptr, int64_t file_ptr, int64_t line) { (void)fn_name_ptr; (void)file_ptr; (void)line; }
void taut_trace_pop(void) {}
int64_t taut_rt_trace_buf_abi(void) { return 0; }
#else
typedef struct { int64_t depth; int64_t frames[256 * 3]; } TautTraceTls;
static TAUT_TLS TautTraceTls g_tn_trace = {0};

void taut_trace_push(int64_t fn_name_ptr, int64_t file_ptr, int64_t line) {
    TautTraceTls* t = &g_tn_trace;
    int64_t d = t->depth;
    if ((uint64_t)d < 256u) {
        int64_t* s = &t->frames[d * 3];
        s[0] = fn_name_ptr; s[1] = file_ptr; s[2] = line;
    }
    t->depth = d + 1;
}

void taut_trace_pop(void) {
    if (g_tn_trace.depth > 0) g_tn_trace.depth--;
}

int64_t taut_rt_trace_buf_abi(void) { return (int64_t)(uintptr_t)&g_tn_trace; }
#endif

#ifdef TAUT_RT_PURE_TAUT_CORE
void taut_rt_stderr_abi(const uint8_t* p, int64_t n, int64_t mode) {
    if (p && n > 0) fwrite((const void*)p, 1, (size_t)n, stderr);
    if (mode >= 0) { fflush(stderr); exit((int)mode); }
}
#else
static void taut_print_backtrace(void) {
#ifndef TAUT_RT_MINIMAL_SIZE
    int64_t n = g_tn_trace.depth < 256 ? g_tn_trace.depth : 256;
    if (n > 0) {
        fprintf(stderr, "stack backtrace:\n");
        for (int64_t idx = 0, i = n - 1; i >= 0; i--, idx++) {
            const char* fn = g_tn_trace.frames[i * 3] ? (const char*)(uintptr_t)g_tn_trace.frames[i * 3] : "<unknown>";
            const char* fi = g_tn_trace.frames[i * 3 + 1] ? (const char*)(uintptr_t)g_tn_trace.frames[i * 3 + 1] : "<unknown>";
            fprintf(stderr, "  %2lld: %s (%s:%lld)\n", (long long)idx, fn, fi, (long long)g_tn_trace.frames[i * 3 + 2]);
        }
        return;
    }
#  ifdef TAUT_HAVE_EXECINFO
    void* addrs[64];
    int frames = backtrace(addrs, 64);
    if (frames > 0) {
        char** syms = backtrace_symbols(addrs, frames);
        if (syms) {
            fprintf(stderr, "stack backtrace:\n");
            for (int i = 0; i < frames; i++) fprintf(stderr, "  %2d: %s\n", i, syms[i]);
            free(syms);
        }
    }
#  endif
#endif
}

static inline const char* taut_trace_top_file(void) {
#ifdef TAUT_RT_MINIMAL_SIZE
    return "<unknown>";
#else
    int64_t d = g_tn_trace.depth;
    return (d > 0 && d <= 256 && g_tn_trace.frames[(d - 1) * 3 + 1])
        ? (const char*)(uintptr_t)g_tn_trace.frames[(d - 1) * 3 + 1] : "<unknown>";
#endif
}

static void taut_rt_trap_line(const char* kind, int64_t line) {
    fprintf(stderr, "TAUT %s at %s:%lld\n", kind, taut_trace_top_file(), (long long)line);
    taut_print_backtrace();
    fflush(stderr);
    exit(1);
}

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

void taut_rt_assert_fail(int64_t line) { taut_rt_trap_line("ASSERTION FAILED", line); }
void taut_rt_overflow_trap(int64_t line) { taut_rt_trap_line("INTEGER OVERFLOW TRAP", line); }

int64_t taut_tg_host_unsupported(int64_t op_name_obj) {
    TautObj* s = (TautObj*)(uintptr_t)op_name_obj;
    if (s && s->len > 0) fprintf(stderr, "TAUT RUNTIME ERROR: GPU tensor primitive `%.*s` has no equivalent CPU host implementation (execute on GPU via shader export/dispatch, not host fallback)\n", (int)s->len, (const char*)s->fields);
    else fprintf(stderr, "TAUT RUNTIME ERROR: GPU tensor primitive has no equivalent CPU host implementation (execute on GPU via shader export/dispatch, not host fallback)\n");
    fflush(stderr);
    exit(1);
    return 0;
}

static inline double taut_aot_bits_to_f64(int64_t bits) {
    union { double d; int64_t i; } u = { .i = bits };
    return u.d == 0.0 ? 0.0 : u.d;
}
static inline void taut_aot_write_text(int64_t s, char end_ch, int do_flush) {
    if (s != 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)s;
        if (hdr->len > 0) fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, stdout);
    }
    fputc(end_ch, stdout);
    if (do_flush) fflush(stdout);
}

int64_t taut_rt_print_int(int64_t v)        { printf("%lld\n", (long long)v); fflush(stdout); return v; }
int64_t taut_rt_print_float(int64_t bits)   { printf("%.15g\n", taut_aot_bits_to_f64(bits)); fflush(stdout); return 0; }
int64_t taut_rt_print_bool(int64_t v)       { fputs(v ? "true\n" : "false\n", stdout); fflush(stdout); return 0; }
int64_t taut_rt_print_text(int64_t s)       { taut_aot_write_text(s, '\n', 1); return 0; }
int64_t taut_rt_print_int_part(int64_t v)   { printf("%lld ", (long long)v); return v; }
int64_t taut_rt_print_float_part(int64_t b) { printf("%.15g ", taut_aot_bits_to_f64(b)); return 0; }
int64_t taut_rt_print_bool_part(int64_t v)  { fputs(v ? "true " : "false ", stdout); return 0; }
int64_t taut_rt_print_text_part(int64_t s)  { taut_aot_write_text(s, ' ', 0); return 0; }
#endif

extern int64_t taut_fn_main(void);
