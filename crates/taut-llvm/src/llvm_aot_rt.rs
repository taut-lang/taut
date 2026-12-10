const TAUT_AOT_CORE_EXT_C: &str = include_str!("../runtime/c/taut_aot_core.c");

/// Composes the complete LLVM AOT core C runtime by prepending the single shared
/// C11 Perceus core (`taut_rt_src::PERCEUS_CORE_C_SRC`) and portable text/float core
/// (`taut_rt_src::PORTABLE_CORE_C_SRC` with `TAUT_PORTABLE_TEXT`) before AOT extensions.
pub(crate) fn taut_aot_runtime_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let rt_core_h = taut_rt_src::RT_CORE_GEN_H_SRC;
        let core = taut_rt_src::PERCEUS_CORE_C_SRC;
        let portable = taut_rt_src::PORTABLE_CORE_C_SRC;
        let mut s = String::with_capacity(
            rt_core_h.len() + core.len() + portable.len() + TAUT_AOT_CORE_EXT_C.len() + 112,
        );
        s.push_str(rt_core_h);
        s.push('\n');
        s.push_str(core);
        s.push_str("\n#define TAUT_PORTABLE_TEXT 1\n");
        s.push_str(portable);
        s.push_str("\n#undef TAUT_PORTABLE_TEXT\n");
        s.push_str(TAUT_AOT_CORE_EXT_C);
        s
    })
}

/// Composes the Perceus core + AOT extensions WITHOUT `TAUT_PORTABLE_TEXT` (~635 LOC smaller)
/// for heap/list/record programs that do not call portable text/float-formatting/TautBuf ops.
pub(crate) fn taut_aot_runtime_core_only_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let rt_core_h = taut_rt_src::RT_CORE_GEN_H_SRC;
        let core = taut_rt_src::PERCEUS_CORE_C_SRC;
        let mut s = String::with_capacity(rt_core_h.len() + core.len() + TAUT_AOT_CORE_EXT_C.len() + 32);
        s.push_str(rt_core_h);
        s.push('\n');
        s.push_str(core);
        s.push('\n');
        s.push_str(TAUT_AOT_CORE_EXT_C);
        s
    })
}

/// Ultra-minimal ~75-line C11 runtime for pure scalar/static-text executables with zero heap/RC,
/// OS, sync, net, or systems-core runtime calls (cuts cold `clang` C compile from ~138ms to ~15ms).
pub(crate) const TAUT_AOT_TINY_SCALAR_RT_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t rc;
    int64_t tag;
    int64_t len;
    int64_t cap;
    uint64_t rc_mask;
    int64_t fields[];
} TautObj;

static int64_t g_reuse = 0;
static int64_t g_cow = 0;
static int64_t g_polls = 0;
static int64_t g_suspends = 0;
static inline int64_t taut_total_live(void) { return 0; }
static inline int64_t taut_total_allocs(void) { return 0; }

void taut_trace_push(int64_t fn_name_ptr, int64_t file_ptr, int64_t line) {
    (void)fn_name_ptr; (void)file_ptr; (void)line;
}
void taut_trace_pop(void) {}

int64_t taut_rt_panic(int64_t msg_obj, int64_t file_ptr, int64_t line) {
    const char* file = file_ptr ? (const char*)(uintptr_t)file_ptr : "<unknown>";
    if (msg_obj != 0) {
        TautObj* s = (TautObj*)(uintptr_t)msg_obj;
        fprintf(stderr, "TAUT PANIC: %.*s at %s:%lld\n", (int)s->len, (const char*)s->fields, file, (long long)line);
    } else {
        fprintf(stderr, "TAUT PANIC at %s:%lld\n", file, (long long)line);
    }
    fflush(stderr);
    exit(101);
    return 0;
}

void taut_rt_assert_fail(int64_t line) {
    fprintf(stderr, "TAUT ASSERTION FAILED at <unknown>:%lld\n", (long long)line);
    fflush(stderr);
    exit(1);
}

void taut_rt_overflow_trap(int64_t line) {
    fprintf(stderr, "TAUT INTEGER OVERFLOW TRAP at <unknown>:%lld\n", (long long)line);
    fflush(stderr);
    exit(1);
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
        if (hdr->len > 0) fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, stdout);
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
        if (hdr->len > 0) fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, stdout);
    }
    fputc(' ', stdout);
    return 0;
}

extern int64_t taut_fn_main(void);
"#;

pub(crate) const TAUT_AOT_MAIN_STATS_C: &str = r#"
int main(void) {
    int64_t res = taut_fn_main();
    int64_t tot_live = taut_total_live();
    int64_t tot_allocs = taut_total_allocs();
    printf("main() => %lld\n", (long long)res);
    if (tot_allocs > 0 || g_polls > 0) {
        printf("Perceus/Async stats: allocs=%lld, unique_reuse_hits=%lld, cow_clones=%lld, live_objects=%lld, async_polls=%lld, async_suspends=%lld\n",
               (long long)tot_allocs, (long long)g_reuse, (long long)g_cow,
               (long long)tot_live, (long long)g_polls, (long long)g_suspends);
    }
    return tot_live == 0 ? 0 : 2;
}
"#;

pub(crate) const TAUT_AOT_MAIN_CLI_C: &str = r#"
int main(void) {
    int64_t res = taut_fn_main();
    if (getenv("TAUT_PRINT_STATS") != NULL) {
        int64_t tot_live = taut_total_live();
        int64_t tot_allocs = taut_total_allocs();
        printf("Perceus/Async stats: allocs=%lld, unique_reuse_hits=%lld, cow_clones=%lld, live_objects=%lld, async_polls=%lld, async_suspends=%lld\n",
               (long long)tot_allocs, (long long)g_reuse, (long long)g_cow,
               (long long)tot_live, (long long)g_polls, (long long)g_suspends);
    }
    return (int)res;
}
"#;

/// Runner `main()` for `taut run --backend=aot`: preserves `taut run` contract identically to JIT
/// (prints `main() => <val>`, emits Perceus/Async stats when non-zero, and returns exit code 0
/// on normal return while panics/assert failures still exit non-zero).
pub(crate) const TAUT_AOT_MAIN_RUN_C: &str = r#"
int main(void) {
    int64_t res = taut_fn_main();
    int64_t tot_live = taut_total_live();
    int64_t tot_allocs = taut_total_allocs();
    printf("main() => %lld\n", (long long)res);
    if (tot_allocs > 0 || g_polls > 0) {
        printf("Perceus/Async stats: allocs=%lld, unique_reuse_hits=%lld, cow_clones=%lld, live_objects=%lld, async_polls=%lld, async_suspends=%lld\n",
               (long long)tot_allocs, (long long)g_reuse, (long long)g_cow,
               (long long)tot_live, (long long)g_polls, (long long)g_suspends);
    }
    return 0;
}
"#;

/// Generates a single-binary multi-test C11 harness for `taut test --backend=aot` with
/// per-test timing (`timespec_get`) and exact per-test Perceus allocation/live-object deltas.
pub(crate) fn generate_aot_test_harness_c(sanitized_syms: &[String]) -> String {
    let mut c = String::from("\n#include <time.h>\n");
    for sym in sanitized_syms {
        c.push_str(&format!("extern int64_t {}(void);\n", sym));
    }
    c.push_str(
        r#"
static int64_t taut_test_now_us(void) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (int64_t)ts.tv_sec * 1000000LL + (int64_t)(ts.tv_nsec / 1000LL);
}
static int taut_run_test_case(int idx) {
    int64_t live0 = taut_total_live();
    int64_t alloc0 = taut_total_allocs();
    int64_t t0 = taut_test_now_us();
    switch (idx) {
"#,
    );
    for (i, sym) in sanitized_syms.iter().enumerate() {
        c.push_str(&format!("        case {}: (void){}(); break;\n", i, sym));
    }
    c.push_str(&format!(
        r#"        default: return 1;
    }}
    int64_t dt_us = taut_test_now_us() - t0;
    if (dt_us < 0) dt_us = 0;
    int64_t alloc_delta = taut_total_allocs() - alloc0;
    int64_t live_delta = taut_total_live() - live0;
    printf("@@TAUT_TEST_OK %d %lld %lld %lld\n", idx, (long long)dt_us, (long long)alloc_delta, (long long)live_delta);
    fflush(stdout);
    return 0;
}}
int main(int argc, char** argv) {{
    int count = {};
    if (argc >= 3 && strcmp(argv[1], "--one") == 0) {{
        int idx = atoi(argv[2]);
        return taut_run_test_case(idx);
    }}
    int start = 0;
    if (argc >= 3 && strcmp(argv[1], "--from") == 0) {{
        start = atoi(argv[2]);
    }}
    for (int i = start; i < count; i++) {{
        if (taut_run_test_case(i) != 0) return 1;
    }}
    return 0;
}}
"#,
        sanitized_syms.len()
    ));
    c
}

pub(crate) const TAUT_AOT_OS_C: &str = taut_rt_src::OS_C_SRC;

pub(crate) const TAUT_AOT_HTTP_C: &str = taut_rt_src::HTTP_C_SRC;


pub(crate) const TAUT_NONATOMIC_RC_IR_HELPERS: &str = include_str!("../runtime/ir/nonatomic_rc_helpers.ll");

pub(crate) const TAUT_INLINE_IR_HELPERS: &str = include_str!("../runtime/ir/inline_helpers.ll");

pub(crate) const TAUT_TBAA_METADATA: &str = include_str!("../runtime/ir/tbaa_metadata.ll");

