/* ===== Taut Freestanding Bare-Metal Runtime Shell (Zero libc / Zero OS!) =====
 * Composed on top of the single unified Perceus RC core (`crates/taut-rt-src/c/taut_perceus_core.c`)
 * with `-DTAUT_TARGET_FREESTANDING` so bare-metal MCUs share bit-identical TautObj header ABI,
 * `TAUT_RC_MASK_OVERFLOW`, COW, Text, List, and Flat SIMD/POD List semantics with JIT/AOT/Wasm32.
 */

#ifndef TAUT_PERCEUS_CORE_INCLUDED
#  define TAUT_TARGET_FREESTANDING 1
#  include "../../../taut-rt-src/c/taut_perceus_core.c"
#endif

#ifndef TAUT_PORTABLE_CORE_INCLUDED
#  define TAUT_PORTABLE_BUF 1
#  include "../../../taut-rt-src/c/taut_portable_core.c"
#  undef TAUT_PORTABLE_BUF
#endif

void taut_rt_assert_fail(int64_t line) { (void)line; for (;;) {} }
void taut_trace_push(int64_t f, int64_t fi, int64_t l) { (void)f; (void)fi; (void)l; }
void taut_trace_pop(void) {}
int64_t taut_rt_panic(int64_t m, int64_t fi, int64_t l) { (void)m; (void)fi; (void)l; for (;;) {} }
void taut_rt_overflow_trap(int64_t line) { (void)line; for (;;) {} }
int64_t taut_tg_host_unsupported(int64_t op_name) { (void)op_name; for (;;) {} }
int64_t taut_rt_print_int(int64_t v) { return v; }
int64_t taut_rt_print_float(int64_t bits) { (void)bits; return 0; }
int64_t taut_rt_print_bool(int64_t v) { (void)v; return 0; }
int64_t taut_rt_print_text(int64_t s) { (void)s; return 0; }
int64_t taut_rt_print_int_part(int64_t v) { return v; }
int64_t taut_rt_print_float_part(int64_t bits) { (void)bits; return 0; }
int64_t taut_rt_print_bool_part(int64_t v) { (void)v; return 0; }
int64_t taut_rt_print_text_part(int64_t s) { (void)s; return 0; }

/* Freestanding `TautBuf` (`taut_buf_*`) lives in unified `crates/taut-rt-src/c/taut_portable_core.c`. */
