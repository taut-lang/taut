const TAUT_AOT_CORE_EXT_C: &str = include_str!("../runtime/c/taut_aot_core.c");

/// Composes the complete LLVM AOT core C runtime by prepending the single shared
/// C11 Perceus core (`taut_rt_src::PERCEUS_CORE_C_SRC`) and portable text/float core
/// (`taut_rt_src::PORTABLE_CORE_C_SRC` with `TAUT_PORTABLE_TEXT`) before AOT extensions.
pub(crate) fn taut_aot_runtime_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let core = taut_rt_src::PERCEUS_CORE_C_SRC;
        let portable = taut_rt_src::PORTABLE_CORE_C_SRC;
        let mut s = String::with_capacity(core.len() + portable.len() + TAUT_AOT_CORE_EXT_C.len() + 96);
        s.push_str(core);
        s.push_str("\n#define TAUT_PORTABLE_TEXT 1\n");
        s.push_str(portable);
        s.push_str("\n#undef TAUT_PORTABLE_TEXT\n");
        s.push_str(TAUT_AOT_CORE_EXT_C);
        s
    })
}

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

pub(crate) const TAUT_AOT_HTTP_C: &str = include_str!("../runtime/c/taut_aot_http.c");


pub(crate) const TAUT_NONATOMIC_RC_IR_HELPERS: &str = include_str!("../runtime/ir/nonatomic_rc_helpers.ll");

pub(crate) const TAUT_INLINE_IR_HELPERS: &str = include_str!("../runtime/ir/inline_helpers.ll");

pub(crate) const TAUT_TBAA_METADATA: &str = include_str!("../runtime/ir/tbaa_metadata.ll");

