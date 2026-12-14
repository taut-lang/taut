/* ===== Taut Unified Perceus RC Core Runtime (C11) =====
 * Single source of truth shared by ALL four Taut execution targets:
 *   1. Cranelift JIT (`crates/taut-rt/build.rs`, -DTAUT_JIT_RUNTIME -DTAUT_THREAD_SAFE)
 *   2. Native LLVM AOT (`crates/taut-llvm`, embedded via `taut_rt::PERCEUS_CORE_C_SRC`, ST or -DTAUT_THREAD_SAFE)
 *   3. Standalone Wasm32 (`crates/taut-llvm/runtime/c/taut_wasm32_rt.c`, -DTAUT_TARGET_WASM32, zero-libc)
 *   4. Bare-Metal Freestanding (`crates/taut-llvm/runtime/c/taut_freestanding_rt.c`, -DTAUT_TARGET_FREESTANDING, zero-libc)
 *
 * Guarantees bit-identical 40-byte `TautObj` header ABI, `TAUT_RC_MASK_OVERFLOW` (>64-field bitmaps),
 * COW cloning, weak references, Text, List, Flat SIMD/POD Lists, Cell, and stackless AsyncFrame semantics.
 */

#ifndef TAUT_PERCEUS_CORE_INCLUDED
#  define TAUT_PERCEUS_CORE_INCLUDED 1
#endif

#if !defined(_WIN32) && !defined(__APPLE__) && !defined(TAUT_TARGET_WASM32) && !defined(TAUT_TARGET_FREESTANDING)
#  ifndef _GNU_SOURCE
#    define _GNU_SOURCE 1
#  endif
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif

#if defined(_WIN32) && defined(TAUT_INCLUDE_NET) && !defined(TAUT_TARGET_WASM32) && !defined(TAUT_TARGET_FREESTANDING)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <winsock2.h>
#  include <ws2tcpip.h>
#endif

#if defined(TAUT_TARGET_WASM32) || defined(TAUT_TARGET_FREESTANDING)
#  define TAUT_NO_LIBC 1
#  include <stddef.h>
#  include <stdint.h>
#else
#  include <math.h>
#  include <stdint.h>
#  include <stdio.h>
#  include <stdlib.h>
#  include <string.h>
#  if !defined(_WIN32)
#    include <time.h>
#  endif
#endif

#ifndef TAUT_RT_CORE_GEN_H_INCLUDED
#  include "taut_rt_core_gen.h"
#endif

#if defined(TAUT_TARGET_WASM32)
void* memcpy(void* dst, const void* src, size_t n) {
    uint8_t* d = (uint8_t*)dst;
    const uint8_t* s = (const uint8_t*)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}
void* memset(void* dst, int v, size_t n) {
    uint8_t* d = (uint8_t*)dst;
    uint8_t b = (uint8_t)v;
    for (size_t i = 0; i < n; i++) d[i] = b;
    return dst;
}
int memcmp(const void* a, const void* b, size_t n) {
    const uint8_t* pa = (const uint8_t*)a;
    const uint8_t* pb = (const uint8_t*)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) return (int)pa[i] - (int)pb[i];
    }
    return 0;
}
#  define TAUT_MEMCPY memcpy
#  define TAUT_MEMSET memset
#  define TAUT_MEMCMP memcmp
#elif defined(TAUT_TARGET_FREESTANDING)
static inline void* taut_fs_memcpy(void* dst, const void* src, size_t n) {
    uint8_t* d = (uint8_t*)dst;
    const uint8_t* s = (const uint8_t*)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}
static inline void* taut_fs_memset(void* dst, int v, size_t n) {
    uint8_t* d = (uint8_t*)dst;
    uint8_t b = (uint8_t)v;
    for (size_t i = 0; i < n; i++) d[i] = b;
    return dst;
}
static inline int taut_fs_memcmp(const void* a, const void* b, size_t n) {
    const uint8_t* pa = (const uint8_t*)a;
    const uint8_t* pb = (const uint8_t*)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) return (int)pa[i] - (int)pb[i];
    }
    return 0;
}
#  define TAUT_MEMCPY taut_fs_memcpy
#  define TAUT_MEMSET taut_fs_memset
#  define TAUT_MEMCMP taut_fs_memcmp
#else
#  define TAUT_MEMCPY memcpy
#  define TAUT_MEMSET memset
#  define TAUT_MEMCMP memcmp
#endif

#if defined(_MSC_VER)
#  pragma warning(disable: 4200) /* zero-sized flexible array member in struct */
#  include <intrin.h>
#  define TAUT_LIKELY(x)                (x)
#  define TAUT_UNLIKELY(x)              (x)
#  define TAUT_NOINLINE                 __declspec(noinline)
#  define TAUT_ALIGN64_STRUCT           __declspec(align(64)) struct
#  if defined(_M_X64) || defined(_M_ARM64)
#    define TAUT_ATOMIC_LOAD64(p)       ((int64_t)__iso_volatile_load64((const volatile __int64*)(p)))
#    define TAUT_ATOMIC_LOAD64_RLX(p)   ((int64_t)__iso_volatile_load64((const volatile __int64*)(p)))
#    define TAUT_ATOMIC_STORE64_RLX(p, v) (__iso_volatile_store64((volatile __int64*)(p), (__int64)(v)))
#  else
#    define TAUT_ATOMIC_LOAD64(p)       ((int64_t)_InterlockedCompareExchange64((volatile long long*)(p), 0, 0))
#    define TAUT_ATOMIC_LOAD64_RLX(p)   ((int64_t)_InterlockedCompareExchange64((volatile long long*)(p), 0, 0))
#    define TAUT_ATOMIC_STORE64_RLX(p, v) TAUT_ATOMIC_STORE64((p), (v))
#  endif
#  define TAUT_ATOMIC_LOAD32_RLX(p)     ((int)__iso_volatile_load32((const volatile int*)(p)))
#  define TAUT_ATOMIC_LOAD32_ACQ(p)     ((int)_InterlockedCompareExchange((volatile long*)(p), 0, 0))
#  define TAUT_ATOMIC_STORE32_REL(p, v) ((void)_InterlockedExchange((volatile long*)(p), (long)(v)))
#  define TAUT_ATOMIC_FETCH_ADD32(p, v) ((int)_InterlockedExchangeAdd((volatile long*)(p), (long)(v)))
static __inline int taut_msvc_cas64(volatile int64_t* p, int64_t* exp, int64_t des) {
    long long old = (long long)*exp;
    long long prev = _InterlockedCompareExchange64((volatile long long*)p, (long long)des, old);
    if (prev == old) return 1;
    *exp = (int64_t)prev;
    return 0;
}
#  define TAUT_ATOMIC_CAS64_REL(p, ep, des) taut_msvc_cas64((volatile int64_t*)(p), (ep), (des))
#  define TAUT_ATOMIC_LOAD_PTR_ACQ(T, p)    ((T*)_InterlockedCompareExchangePointer((void* volatile*)(p), NULL, NULL))
#  define TAUT_ATOMIC_STORE_PTR_REL(p, v)   ((void)_InterlockedExchangePointer((void* volatile*)(p), (void*)(v)))
#  if defined(_M_IX86)
static __inline long long taut_msvc_x86_xchg64(volatile long long* p, long long v) {
    long long old = _InterlockedCompareExchange64(p, 0, 0);
    for (;;) {
        long long prev = _InterlockedCompareExchange64(p, v, old);
        if (prev == old) return old;
        old = prev;
    }
}
static __inline long long taut_msvc_x86_xadd64(volatile long long* p, long long d) {
    long long old = _InterlockedCompareExchange64(p, 0, 0);
    for (;;) {
        long long prev = _InterlockedCompareExchange64(p, old + d, old);
        if (prev == old) return old;
        old = prev;
    }
}
#    define TAUT_ATOMIC_STORE64(p, v)     ((void)taut_msvc_x86_xchg64((volatile long long*)(p), (long long)(v)))
#    define TAUT_ATOMIC_ADD64(p, v)       ((int64_t)(taut_msvc_x86_xadd64((volatile long long*)(p), (long long)(v)) + (long long)(v)))
#    define TAUT_ATOMIC_SUB64(p, v)       ((int64_t)(taut_msvc_x86_xadd64((volatile long long*)(p), -(long long)(v)) - (long long)(v)))
#    define TAUT_ATOMIC_FETCH_SUB64(p, v) ((int64_t)taut_msvc_x86_xadd64((volatile long long*)(p), -(long long)(v)))
#  else
#    define TAUT_ATOMIC_STORE64(p, v)     ((void)_InterlockedExchange64((volatile long long*)(p), (long long)(v)))
#    define TAUT_ATOMIC_ADD64(p, v)       ((int64_t)(_InterlockedExchangeAdd64((volatile long long*)(p), (long long)(v)) + (long long)(v)))
#    define TAUT_ATOMIC_SUB64(p, v)       ((int64_t)(_InterlockedExchangeAdd64((volatile long long*)(p), -(long long)(v)) - (long long)(v)))
#    define TAUT_ATOMIC_FETCH_SUB64(p, v) ((int64_t)_InterlockedExchangeAdd64((volatile long long*)(p), -(long long)(v)))
#  endif
#else
#  define TAUT_LIKELY(x)                __builtin_expect(!!(x), 1)
#  define TAUT_UNLIKELY(x)              __builtin_expect(!!(x), 0)
#  define TAUT_NOINLINE                 __attribute__((noinline))
#  define TAUT_ALIGN64_STRUCT           struct __attribute__((aligned(64)))
#  define TAUT_ATOMIC_LOAD64(p)         __atomic_load_n((p), __ATOMIC_ACQUIRE)
#  define TAUT_ATOMIC_LOAD64_RLX(p)     __atomic_load_n((p), __ATOMIC_RELAXED)
#  define TAUT_ATOMIC_STORE64(p, v)     __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#  define TAUT_ATOMIC_STORE64_RLX(p, v) __atomic_store_n((p), (v), __ATOMIC_RELAXED)
#  define TAUT_ATOMIC_ADD64(p, v)       __atomic_add_fetch((p), (v), __ATOMIC_ACQ_REL)
#  define TAUT_ATOMIC_SUB64(p, v)       __atomic_sub_fetch((p), (v), __ATOMIC_ACQ_REL)
#  define TAUT_ATOMIC_FETCH_SUB64(p, v) __atomic_fetch_sub((p), (v), __ATOMIC_ACQ_REL)
#  define TAUT_ATOMIC_LOAD32_RLX(p)     __atomic_load_n((p), __ATOMIC_RELAXED)
#  define TAUT_ATOMIC_LOAD32_ACQ(p)     __atomic_load_n((p), __ATOMIC_ACQUIRE)
#  define TAUT_ATOMIC_STORE32_REL(p, v) __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#  define TAUT_ATOMIC_FETCH_ADD32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_ACQ_REL)
#  define TAUT_ATOMIC_CAS64_REL(p, ep, des) __atomic_compare_exchange_n((p), (ep), (des), 1, __ATOMIC_RELEASE, __ATOMIC_RELAXED)
#  define TAUT_ATOMIC_LOAD_PTR_ACQ(T, p)    __atomic_load_n((p), __ATOMIC_ACQUIRE)
#  define TAUT_ATOMIC_STORE_PTR_REL(p, v)   __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#endif

#if (defined(__APPLE__) || defined(__linux__)) && !defined(TAUT_LLI_MODE) && !defined(TAUT_RT_MINIMAL_SIZE) && !defined(TAUT_JIT_RUNTIME) && !defined(TAUT_NO_LIBC)
#  include <execinfo.h>
#  define TAUT_HAVE_EXECINFO 1
#endif

#ifdef TAUT_THREAD_SAFE
#  if defined(_WIN32)
#    ifndef TAUT_WIN_PTHREAD_COMPAT
#      define TAUT_WIN_PTHREAD_COMPAT 1
#      ifndef WIN32_LEAN_AND_MEAN
#        define WIN32_LEAN_AND_MEAN
#      endif
#      include <windows.h>
typedef HANDLE pthread_t;
typedef SRWLOCK pthread_mutex_t;
#      define PTHREAD_MUTEX_INITIALIZER SRWLOCK_INIT
typedef CONDITION_VARIABLE pthread_cond_t;
#      define PTHREAD_COND_INITIALIZER CONDITION_VARIABLE_INIT
typedef INIT_ONCE pthread_once_t;
#      define PTHREAD_ONCE_INIT INIT_ONCE_STATIC_INIT
typedef struct { DWORD idx; } pthread_key_t;
typedef struct { void* (*fn)(void*); void* arg; } TautWinThrArg;
static DWORD WINAPI taut_win_thr_entry(LPVOID p) {
    TautWinThrArg* a = (TautWinThrArg*)p;
    void* (*fn)(void*) = a->fn; void* arg = a->arg;
    free(a);
    (void)fn(arg);
    return 0;
}
static inline int pthread_create(pthread_t* th, const void* attr, void* (*fn)(void*), void* arg) {
    (void)attr;
    TautWinThrArg* a = (TautWinThrArg*)malloc(sizeof(TautWinThrArg));
    if (!a) return -1;
    a->fn = fn; a->arg = arg;
    *th = CreateThread(NULL, 0, taut_win_thr_entry, a, 0, NULL);
    if (!*th) { free(a); return -1; }
    return 0;
}
static inline int pthread_join(pthread_t th, void** ret) {
    (void)ret;
    if (th) { WaitForSingleObject(th, INFINITE); CloseHandle(th); }
    return 0;
}
static inline int pthread_detach(pthread_t th) {
    if (th) CloseHandle(th);
    return 0;
}
static inline int pthread_mutex_init(pthread_mutex_t* m, const void* a) { (void)a; InitializeSRWLock(m); return 0; }
static inline int pthread_mutex_destroy(pthread_mutex_t* m) { (void)m; return 0; }
static inline int pthread_mutex_lock(pthread_mutex_t* m) { AcquireSRWLockExclusive(m); return 0; }
static inline int pthread_mutex_trylock(pthread_mutex_t* m) { return TryAcquireSRWLockExclusive(m) ? 0 : 1; }
static inline int pthread_mutex_unlock(pthread_mutex_t* m) { ReleaseSRWLockExclusive(m); return 0; }
static inline int pthread_cond_init(pthread_cond_t* c, const void* a) { (void)a; InitializeConditionVariable(c); return 0; }
static inline int pthread_cond_destroy(pthread_cond_t* c) { (void)c; return 0; }
static inline int pthread_cond_wait(pthread_cond_t* c, pthread_mutex_t* m) { SleepConditionVariableSRW(c, m, INFINITE, 0); return 0; }
static inline int pthread_cond_signal(pthread_cond_t* c) { WakeConditionVariable(c); return 0; }
static inline int pthread_cond_broadcast(pthread_cond_t* c) { WakeAllConditionVariable(c); return 0; }
static BOOL CALLBACK taut_win_once_trampoline(PINIT_ONCE o, PVOID param, PVOID* ctx) {
    (void)o; (void)ctx;
    void (*fn)(void) = (void (*)(void))param;
    if (fn) fn();
    return TRUE;
}
static inline int pthread_once(pthread_once_t* once, void (*fn)(void)) {
    return InitOnceExecuteOnce(once, taut_win_once_trampoline, (PVOID)(uintptr_t)fn, NULL) ? 0 : -1;
}
static inline int pthread_key_create(pthread_key_t* k, void (*dtor)(void*)) {
#      if defined(_WIN64)
    DWORD id = FlsAlloc((PFLS_CALLBACK_FUNCTION)(uintptr_t)dtor);
    if (id == FLS_OUT_OF_INDEXES) return -1;
#      else
    (void)dtor;
    DWORD id = TlsAlloc();
    if (id == TLS_OUT_OF_INDEXES) return -1;
#      endif
    k->idx = id;
    return 0;
}
static inline void* pthread_getspecific(pthread_key_t k) {
#      if defined(_WIN64)
    return FlsGetValue(k.idx);
#      else
    return TlsGetValue(k.idx);
#      endif
}
static inline int pthread_setspecific(pthread_key_t k, const void* val) {
#      if defined(_WIN64)
    return FlsSetValue(k.idx, (PVOID)(uintptr_t)val) ? 0 : -1;
#      else
    return TlsSetValue(k.idx, (LPVOID)(uintptr_t)val) ? 0 : -1;
#      endif
}
static inline int sched_yield(void) { SwitchToThread(); return 0; }
#    endif
#  else
#    include <pthread.h>
#  endif
#endif

#if defined(_WIN32) && !defined(_MSC_VER) && !defined(TAUT_JIT_RUNTIME) && !defined(TAUT_NO_LIBC)
/* MSVC-targeted .obj references _fltused from msvcrt; provide it for MinGW/zig cc toolchains. */
int _fltused = 1;
#endif

typedef struct {
    int64_t rc;
    int64_t tag;
    int64_t len;
    int64_t cap;
    uint64_t rc_mask;
    int64_t fields[];
} TautObj;

#define TAUT_RC_MASK_OVERFLOW (UINT64_MAX - 1ULL)
#define TAUT_RC_IMMORTAL      (-3LL)

#ifndef TAUT_RT_PURE_TAUT_CORE
static inline int taut_rc_slot_is_rc(const TautObj* obj, int64_t idx) {
    uint64_t mask = obj->rc_mask;
    if (TAUT_LIKELY(mask == 0)) return 0;
    if (mask == UINT64_MAX) return 1;
    if (TAUT_UNLIKELY(mask == TAUT_RC_MASK_OVERFLOW)) {
        const uint64_t* bm = (const uint64_t*)(uintptr_t)obj->fields[obj->len];
        if (!bm) return 0;
        return ((bm[(size_t)idx >> 6] >> ((size_t)idx & 63u)) & 1ULL) != 0;
    }
    return idx < 64 && ((mask & (1ULL << idx)) != 0);
}
#endif

static int64_t g_live = 0;
static int64_t g_allocs = 0;
#ifndef TAUT_RT_PURE_TAUT_CORE
static int64_t g_reuse = 0;
static int64_t g_cow = 0;
static int64_t g_immortal_count = 0;
static int64_t g_suspends = 0;
#else
static int64_t g_reuse = 0;
extern int64_t taut_cow_count(void);
extern int64_t taut_async_suspends_count(void);
#  define g_cow (taut_cow_count())
#  define g_suspends (taut_async_suspends_count())
#endif
static int64_t g_polls = 0;

#if defined(TAUT_LLI_MODE) || !defined(TAUT_THREAD_SAFE) || defined(TAUT_NO_LIBC)
#  define TAUT_TLS
#elif defined(_MSC_VER)
#  define TAUT_TLS __declspec(thread)
#else
#  define TAUT_TLS _Thread_local
#endif

/* ===== Re-Entrancy-Safe TLS Iterative Drop Worklist (O(1) stack on deep ADTs/lists) ===== */
#define TAUT_DROP_WL_INLINE 64
typedef struct {
    TautObj* inline_buf[TAUT_DROP_WL_INLINE];
    TautObj** heap_buf;
    size_t len;
    size_t cap;
    int draining;
} TautDropWorklist;

static TAUT_TLS TautDropWorklist g_drop_wl = {{0}, NULL, 0, 0, 0};

/* ===== `@mem.no_cow` Guard Stack & `TAUT_TRACE_COW` Runtime Diagnostics ===== */
#ifdef TAUT_RT_PURE_TAUT_CORE
extern void taut_cow_record_abi(int64_t tag, int64_t len, int64_t bytes);
#else
#define TAUT_NO_COW_MAX_DEPTH 32
static TAUT_TLS const char* g_no_cow_stack[TAUT_NO_COW_MAX_DEPTH];
static TAUT_TLS int g_no_cow_depth = 0;

void taut_no_cow_enter(int64_t fn_name_cstr) {
    if (g_no_cow_depth >= 0 && g_no_cow_depth < TAUT_NO_COW_MAX_DEPTH) {
        g_no_cow_stack[g_no_cow_depth] = (const char*)(uintptr_t)fn_name_cstr;
    }
    g_no_cow_depth++;
}

void taut_no_cow_exit(void) {
    if (g_no_cow_depth > 0) g_no_cow_depth--;
}

#ifndef TAUT_NO_LIBC
static volatile int64_t g_trace_cow_threshold = -1; /* -1 = uninit, 0 = off, 1 = all, N > 1 = bytes >= N */

static TAUT_NOINLINE int64_t taut_trace_cow_init_slow(void) {
    const char* env = getenv("TAUT_TRACE_COW");
    int64_t thr = 0;
    if (env && env[0] != '\0') {
        if (env[0] == '0' && env[1] == '\0') {
            thr = 0;
        } else {
            long long v = strtoll(env, NULL, 10);
            thr = v > 0 ? (int64_t)v : 1;
        }
    }
#  if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    TAUT_ATOMIC_STORE64(&g_trace_cow_threshold, thr);
#  else
    g_trace_cow_threshold = thr;
#  endif
    return thr;
}
#endif

void taut_cow_record_abi(int64_t tag, int64_t len, int64_t bytes) {
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    int64_t cow_num = TAUT_ATOMIC_ADD64(&g_cow, 1);
#else
    int64_t cow_num = ++g_cow;
#endif
    if (TAUT_UNLIKELY(g_no_cow_depth > 0)) {
        int idx = g_no_cow_depth <= TAUT_NO_COW_MAX_DEPTH ? (g_no_cow_depth - 1) : (TAUT_NO_COW_MAX_DEPTH - 1);
        const char* fn = (idx >= 0 && g_no_cow_stack[idx]) ? g_no_cow_stack[idx] : "<unknown>";
#ifdef TAUT_NO_LIBC
        (void)fn; (void)tag; (void)len; (void)bytes; (void)cow_num;
        __builtin_trap();
#else
        fprintf(stderr, "[taut:no_cow] Copy-on-Write clone inside @mem.no_cow function '%s' (tag=%lld, len=%lld, bytes=%lld)\n",
                fn, (long long)tag, (long long)len, (long long)bytes);
        fflush(stderr);
        abort();
#endif
    }
#ifndef TAUT_NO_LIBC
#  if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    int64_t thr = TAUT_ATOMIC_LOAD64_RLX(&g_trace_cow_threshold);
#  else
    int64_t thr = g_trace_cow_threshold;
#  endif
    if (TAUT_UNLIKELY(thr < 0)) {
        thr = taut_trace_cow_init_slow();
    }
    if (TAUT_UNLIKELY(thr > 0 && (thr == 1 || bytes >= thr))) {
        fprintf(stderr, "[taut:cow] #%lld tag=%lld len=%lld bytes=%lld\n",
                (long long)cow_num, (long long)tag, (long long)len, (long long)bytes);
    }
#else
    (void)tag; (void)len; (void)bytes; (void)cow_num;
#endif
}

int64_t taut_cow_count(void) {
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    return TAUT_ATOMIC_LOAD64(&g_cow);
#else
    return g_cow;
#endif
}

void taut_reset_cow_count(void) {
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    TAUT_ATOMIC_STORE64(&g_cow, 0);
#else
    g_cow = 0;
#endif
}
#endif /* !TAUT_RT_PURE_TAUT_CORE */

static inline int64_t taut_flat_pad_words(int64_t tag) {
    return (tag == 17 || tag == 18 || tag == 21) ? 3 : 0;
}

/* ===== Allocator & Ownership Mode ===== */
#ifdef TAUT_JIT_RUNTIME
/* Exported TLS sentinel (0x7FFFFFFFu != 0u) so AOT `--no-runtime` static libraries
 * (e.g. `libkova.a`) linked into `taut` always route biased RC checks to thread-safe
 * `taut_rc_inc`/`taut_rc_dec` without duplicating the runtime. */
#ifdef _MSC_VER
__declspec(thread) uint32_t taut_tls_owner_tid = 0x7FFFFFFFu;
#else
__thread uint32_t taut_tls_owner_tid = 0x7FFFFFFFu;
#endif
/* JIT Runtime Hooks implemented in Rust (`crates/taut-rt/src/perceus.rs`) */
extern int64_t taut_jit_lookup_drop(int64_t tag, int64_t* out_is_inout);
extern int64_t taut_rt_has_host_error(void);
#ifdef TAUT_INCLUDE_SYNC
void taut_drop_mutex_handle(int64_t raw);
void taut_drop_channel_handle(int64_t raw, int is_rc);
#endif

static inline int64_t taut_total_live(void) { return TAUT_ATOMIC_LOAD64(&g_live); }
static inline int taut_rc_is_unique_mt(TautObj* obj) { return TAUT_ATOMIC_LOAD64(&obj->rc) == 1; }

void taut_perceus_reset_stats(void) {
    TAUT_ATOMIC_STORE64(&g_live, 0);
    TAUT_ATOMIC_STORE64(&g_allocs, 0);
    TAUT_ATOMIC_STORE64(&g_reuse, 0);
    TAUT_ATOMIC_STORE64(&g_cow, 0);
    TAUT_ATOMIC_STORE64(&g_polls, 0);
    TAUT_ATOMIC_STORE64(&g_suspends, 0);
}

void taut_perceus_snapshot_stats(int64_t out[6]) {
    out[0] = TAUT_ATOMIC_LOAD64(&g_live);
    out[1] = TAUT_ATOMIC_LOAD64(&g_allocs);
    out[2] = TAUT_ATOMIC_LOAD64(&g_reuse);
    out[3] = TAUT_ATOMIC_LOAD64(&g_cow);
    out[4] = TAUT_ATOMIC_LOAD64(&g_polls);
    out[5] = TAUT_ATOMIC_LOAD64(&g_suspends);
}

static inline int taut_flat_needs_aligned64(int64_t tag) {
    return (tag == 17 || tag == 18);
}

static inline void* taut_alloc_bytes_aligned64(size_t n) {
    if (n == 0) n = 64;
#if defined(_WIN32)
    void* p = malloc(n);
    if (!p) abort();
    return p;
#elif defined(__APPLE__) || defined(__ANDROID__)
    void* p = NULL;
    if (posix_memalign(&p, 64, n) != 0 || !p) abort();
    return p;
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
    size_t sz = (n + 63u) & ~(size_t)63u;
    void* p = aligned_alloc(64u, sz);
    if (!p) abort();
    return p;
#else
    void* p = NULL;
    if (posix_memalign(&p, 64, n) != 0 || !p) abort();
    return p;
#endif
}

static inline TautObj* taut_rc_alloc_raw(int64_t tag, int64_t lu, int64_t cap) {
    int64_t pad = taut_flat_pad_words(tag);
    size_t nbytes = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
    TautObj* obj = (TautObj*)(taut_flat_needs_aligned64(tag) ? taut_alloc_bytes_aligned64(nbytes) : malloc(nbytes));
    if (!obj) abort();
    obj->rc = 1;
    obj->tag = tag;
    obj->len = lu;
    obj->cap = cap;
    obj->rc_mask = 0;
    TAUT_ATOMIC_ADD64(&g_live, 1);
    TAUT_ATOMIC_ADD64(&g_allocs, 1);
    return obj;
}

void taut_rc_mark_shared(int64_t ptr) { (void)ptr; }

static TAUT_TLS int64_t g_jit_scope_depth = 0;
static TAUT_TLS int64_t g_jit_scope_paused = 0;
int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    if (g_jit_scope_depth >= 64) return -2;
    int64_t idx = g_jit_scope_depth;
    g_jit_scope_paused = idx + 1;
    g_jit_scope_depth = 0;
    return idx;
}
void taut_alloc_scope_commit(void) {
    if (g_jit_scope_paused > 0) {
        g_jit_scope_depth = g_jit_scope_paused;
        g_jit_scope_paused = 0;
    }
}
int64_t taut_alloc_scope_enter(int64_t cap_bytes) {
    int64_t m = taut_alloc_scope_prepare(cap_bytes);
    if (m >= 0) taut_alloc_scope_commit();
    return m;
}
void taut_alloc_scope_exit(int64_t mark) {
    (void)mark;
    if (g_jit_scope_depth > 0) g_jit_scope_depth--;
}
int64_t taut_alloc_scope_used(void) { return 0; }
int64_t taut_alloc_scope_active(void) { return g_jit_scope_depth > 0 ? 1 : 0; }

#elif defined(TAUT_TARGET_WASM32)

extern unsigned char __heap_base;
static uintptr_t g_heap_ptr = 0;
static uintptr_t g_heap_end = 0;

static inline void wasm_heap_init(void) {
    if (g_heap_ptr == 0) {
        g_heap_ptr = ((uintptr_t)&__heap_base + 15u) & ~(uintptr_t)15u;
        g_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
}

static void* wasm_alloc(size_t n) {
    wasm_heap_init();
    size_t aligned = (n + 15u) & ~(size_t)15u;
    if (aligned < 16u) aligned = 16u;
    if (g_heap_ptr + aligned > g_heap_end) {
        size_t need = (g_heap_ptr + aligned) - g_heap_end;
        size_t pages = (need + 65535u) / 65536u;
        if (pages < 4u) pages = 4u;
        int prev = __builtin_wasm_memory_grow(0, pages);
        if (prev < 0) __builtin_trap();
        g_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
    void* p = (void*)g_heap_ptr;
    g_heap_ptr += aligned;
    return p;
}

#define TAUT_FL_MAX 16
static TautObj* g_fl[TAUT_FL_MAX + 1] = {0};
#define TAUT_BIG_FL_MIN 7
#define TAUT_BIG_FL_MAX 28
static TautObj* g_big_fl[TAUT_BIG_FL_MAX + 1] = {0};

static inline int wasm_big_bucket(size_t bytes) {
    int b = TAUT_BIG_FL_MIN;
    size_t sz = (size_t)1u << TAUT_BIG_FL_MIN;
    while (sz < bytes && b < TAUT_BIG_FL_MAX) {
        sz <<= 1;
        b++;
    }
    return b;
}

static void* wasm_big_alloc(size_t need) {
    if (need <= ((size_t)1u << TAUT_BIG_FL_MAX)) {
        int b = wasm_big_bucket(need);
        if (g_big_fl[b] != 0) {
            void* p = (void*)g_big_fl[b];
            g_big_fl[b] = *(TautObj**)p;
            return p;
        }
        return wasm_alloc((size_t)1u << b);
    }
    return wasm_alloc(need);
}

static void wasm_big_free(void* p, size_t need) {
    if (!p || need > ((size_t)1u << TAUT_BIG_FL_MAX)) return;
    int b = wasm_big_bucket(need);
    *(TautObj**)p = g_big_fl[b];
    g_big_fl[b] = (TautObj*)p;
}

static int g_arena_depth = 0;
static uintptr_t g_arena_marks[32];

int64_t taut_arena_enter(void) {
    wasm_heap_init();
    int idx = g_arena_depth;
    if (idx < 32) g_arena_marks[idx] = g_heap_ptr;
    g_arena_depth++;
    return (int64_t)idx;
}

void taut_arena_exit(int64_t mark) {
    if (g_arena_depth <= 0) return;
    g_arena_depth--;
    int idx = (int)mark;
    if (idx >= 0 && idx < 32) g_heap_ptr = g_arena_marks[idx];
}
static int g_wasm_scope_paused = 0;
int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    if (g_arena_depth >= 32) return -2;
    int idx = g_arena_depth;
    g_wasm_scope_paused = idx + 1;
    g_arena_depth = 0;
    return (int64_t)idx;
}
void taut_alloc_scope_commit(void) {
    if (g_wasm_scope_paused > 0) {
        wasm_heap_init();
        int idx = g_wasm_scope_paused - 1;
        if (idx >= 0 && idx < 32) g_arena_marks[idx] = g_heap_ptr;
        g_arena_depth = g_wasm_scope_paused;
        g_wasm_scope_paused = 0;
    }
}
int64_t taut_alloc_scope_enter(int64_t cap_bytes) {
    int64_t m = taut_alloc_scope_prepare(cap_bytes);
    if (m >= 0) taut_alloc_scope_commit();
    return m;
}
void taut_alloc_scope_exit(int64_t mark) { taut_arena_exit(mark); }
int64_t taut_alloc_scope_used(void) {
    if (g_arena_depth <= 0 || g_arena_depth > 32) return 0;
    uintptr_t base = g_arena_marks[g_arena_depth - 1];
    return g_heap_ptr > base ? (int64_t)(g_heap_ptr - base) : 0;
}
int64_t taut_alloc_scope_active(void) { return g_arena_depth > 0 ? 1 : 0; }

static inline int64_t taut_total_live(void) { return g_live; }
static inline int64_t taut_total_allocs(void) { return g_allocs; }
void taut_rc_mark_shared(int64_t ptr) { (void)ptr; }

static inline TautObj* taut_rc_alloc_raw(int64_t tag, int64_t lu, int64_t cap) {
    TautObj* obj;
    int64_t pad = taut_flat_pad_words(tag);
    if (g_arena_depth > 0) {
        obj = (TautObj*)wasm_alloc(sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t));
        obj->rc = -2;
        obj->tag = tag;
        obj->len = lu;
        obj->cap = cap;
        obj->rc_mask = 0;
        return obj;
    }
    if (pad == 0 && cap >= 1 && cap <= TAUT_FL_MAX) {
        if (g_fl[cap] != 0) {
            obj = g_fl[cap];
            g_fl[cap] = *(TautObj**)obj;
        } else {
            obj = (TautObj*)wasm_alloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t));
        }
    } else {
        size_t need = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
        obj = (TautObj*)wasm_big_alloc(need);
    }
    obj->rc = 1;
    obj->tag = tag;
    obj->len = lu;
    obj->cap = cap;
    obj->rc_mask = 0;
    g_live++;
    g_allocs++;
    return obj;
}

#elif defined(TAUT_TARGET_FREESTANDING)

#ifndef TAUT_EMBEDDED_HEAP_BYTES
#  define TAUT_EMBEDDED_HEAP_BYTES 32768
#endif

static uint8_t g_tn_static_heap[TAUT_EMBEDDED_HEAP_BYTES] __attribute__((aligned(16)));
static size_t g_tn_heap_off = 0;
#define g_tn_live g_live

static void* tn_fs_alloc(size_t bytes) {
    size_t aligned = (bytes + 15u) & ~(size_t)15u;
    if (g_tn_heap_off + aligned > sizeof(g_tn_static_heap)) {
        for (;;) {} /* OOM trap on bare-metal MCU */
    }
    void* p = &g_tn_static_heap[g_tn_heap_off];
    g_tn_heap_off += aligned;
    return p;
}

int64_t taut_arena_enter(void) { return (int64_t)g_tn_heap_off; }
void taut_arena_exit(int64_t mark) {
    if (mark >= 0 && (size_t)mark <= g_tn_heap_off) g_tn_heap_off = (size_t)mark;
}
static int64_t g_fs_scope_depth = 0;
static int64_t g_fs_scope_paused = 0;
static size_t g_fs_scope_marks[16];
int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    if (g_fs_scope_depth >= 16) return -2;
    int64_t idx = g_fs_scope_depth;
    g_fs_scope_paused = idx + 1;
    g_fs_scope_depth = 0;
    return idx;
}
void taut_alloc_scope_commit(void) {
    if (g_fs_scope_paused > 0) {
        int idx = (int)(g_fs_scope_paused - 1);
        if (idx >= 0 && idx < 16) g_fs_scope_marks[idx] = g_tn_heap_off;
        g_fs_scope_depth = g_fs_scope_paused;
        g_fs_scope_paused = 0;
    }
}
int64_t taut_alloc_scope_enter(int64_t cap_bytes) {
    int64_t m = taut_alloc_scope_prepare(cap_bytes);
    if (m >= 0) taut_alloc_scope_commit();
    return m;
}
void taut_alloc_scope_exit(int64_t mark) {
    if (g_fs_scope_depth <= 0) return;
    g_fs_scope_depth--;
    if (mark >= 0 && mark < 16 && g_fs_scope_marks[mark] <= g_tn_heap_off) g_tn_heap_off = g_fs_scope_marks[mark];
}
int64_t taut_alloc_scope_used(void) {
    if (g_fs_scope_depth <= 0 || g_fs_scope_depth > 16) return 0;
    size_t b = g_fs_scope_marks[g_fs_scope_depth - 1];
    return g_tn_heap_off > b ? (int64_t)(g_tn_heap_off - b) : 0;
}
int64_t taut_alloc_scope_active(void) { return g_fs_scope_depth > 0 ? 1 : 0; }

static inline int64_t taut_total_live(void) { return g_live; }
static inline int64_t taut_total_allocs(void) { return g_allocs; }
void taut_rc_mark_shared(int64_t ptr) { (void)ptr; }

static inline TautObj* taut_rc_alloc_raw(int64_t tag, int64_t lu, int64_t cap) {
    int64_t pad = taut_flat_pad_words(tag);
    TautObj* obj = (TautObj*)tn_fs_alloc(sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t));
    obj->rc = 1;
    obj->tag = tag;
    obj->len = lu;
    obj->cap = cap;
    obj->rc_mask = 0;
    g_live++;
    g_allocs++;
    return obj;
}

#else /* Hosted LLVM AOT */

#if defined(__SANITIZE_ADDRESS__)
#  define TAUT_ASAN_ACTIVE 1
#elif defined(__has_feature)
#  if __has_feature(address_sanitizer)
#    define TAUT_ASAN_ACTIVE 1
#  endif
#endif
#if defined(TAUT_ASAN_ACTIVE)
/* Under ASan, bypass the Perceus freelist so every freed TautObj immediately enters
 * ASan's quarantine and any heap-use-after-free is trapped deterministically. */
#define TAUT_FREELIST_MAX_CAP 0
#define TAUT_FREELIST_LIMIT 0
#else
#define TAUT_FREELIST_MAX_CAP 16
#define TAUT_FREELIST_LIMIT 512
#endif

#ifndef TAUT_THREAD_SAFE
static TautObj* g_freelist[TAUT_FREELIST_MAX_CAP + 1] = {0};
static int g_freelist_len[TAUT_FREELIST_MAX_CAP + 1] = {0};
#endif

static inline int taut_flat_needs_aligned64(int64_t tag) {
    return (tag == 17 || tag == 18);
}

static inline void* taut_alloc_bytes_aligned64(size_t n) {
    if (n == 0) n = 64;
#if defined(_WIN32)
    void* p = malloc(n);
    if (!p) abort();
    return p;
#elif defined(__APPLE__) || defined(__ANDROID__)
    void* p = NULL;
    if (posix_memalign(&p, 64, n) != 0 || !p) abort();
    return p;
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
    size_t sz = (n + 63u) & ~(size_t)63u;
    void* p = aligned_alloc(64u, sz);
    if (!p) abort();
    return p;
#else
    void* p = NULL;
    if (posix_memalign(&p, 64, n) != 0 || !p) abort();
    return p;
#endif
}

/* Tier-2 Chunked 64 KiB Slab Arena (ADR-0001 D09: `@mem.arena` zero-malloc bulk scope) */
#define TAUT_ARENA_SLAB_SIZE 65536
typedef struct TautSlab {
    struct TautSlab* prev;
    size_t used;
    size_t cap;
    size_t _align_pad[5]; /* 64-byte header so `data[]` starts 64-byte aligned on POSIX */
    uint8_t data[];
} TautSlab;

typedef struct {
    TautSlab* slab;
    size_t used;
} TautArenaMark;

#ifndef TAUT_THREAD_SAFE
typedef struct {
    TautSlab* arena_slab;
    int64_t arena_depth;
    TautArenaMark arena_marks[64];
    int64_t arena_paused_depth;
} TautStArena;
static TautStArena g_st_arena = {NULL, 0, {{NULL, 0}}, 0};
#  define g_arena_slab         (g_st_arena.arena_slab)
#  define g_arena_depth        (g_st_arena.arena_depth)
#  define g_arena_marks        (g_st_arena.arena_marks)
#  define g_arena_paused_depth (g_st_arena.arena_paused_depth)
#endif

static TautSlab* taut_slab_new(size_t min_bytes, TautSlab* prev) {
    size_t cap = min_bytes > TAUT_ARENA_SLAB_SIZE ? min_bytes : TAUT_ARENA_SLAB_SIZE;
    TautSlab* s = (TautSlab*)taut_alloc_bytes_aligned64(sizeof(TautSlab) + cap);
    s->prev = prev;
    s->used = 0;
    s->cap = cap;
    return s;
}

#ifdef TAUT_THREAD_SAFE
/* ===== Lock-Free Per-Thread Perceus Heap Cache + Central Batch Pool (tcmalloc/mcache pattern) ===== */
#define TAUT_MT_MAX_CACHES  256
#define TAUT_MT_BATCH_SZ    64
#define TAUT_MT_CACHE_HI    128
#define TAUT_MT_CENTRAL_MAX 256

typedef TAUT_ALIGN64_STRUCT {
    TautObj* freelist[TAUT_FREELIST_MAX_CAP + 1];
    int freelist_len[TAUT_FREELIST_MAX_CAP + 1];
    int64_t live_delta;
    int64_t allocs_delta;
    uint32_t owner_tid;
    TautSlab* arena_slab;
    int64_t arena_depth;
    TautArenaMark arena_marks[64];
    int64_t arena_paused_depth;
} TautMtCache;

/* Exported 1-cycle TLS owner ID for Biased Non-Atomic Perceus RC (0x7FFFFFFF = uninit, 0 = shared/atomic!) */
TAUT_TLS uint32_t taut_tls_owner_tid = 0x7FFFFFFFu;
static TAUT_TLS TautMtCache* g_tn_tls_cache = NULL;

static TautMtCache* g_mt_caches[TAUT_MT_MAX_CACHES];
static volatile int g_mt_cache_count = 0;
static pthread_key_t g_mt_cache_key;
static pthread_once_t g_mt_cache_once = PTHREAD_ONCE_INIT;

typedef TAUT_ALIGN64_STRUCT {
    pthread_mutex_t mu;
    TautObj* batches[TAUT_MT_CENTRAL_MAX];
    int counts[TAUT_MT_CENTRAL_MAX];
    int n_batches;
} TautCentralBin;

static TautCentralBin g_mt_central[TAUT_FREELIST_MAX_CAP + 1];

static void taut_mt_cache_dtor(void* p) {
    TautMtCache* c = (TautMtCache*)p;
    if (!c) return;
    TAUT_ATOMIC_ADD64(&g_live, c->live_delta);
    TAUT_ATOMIC_ADD64(&g_allocs, c->allocs_delta);
    c->live_delta = 0;
    c->allocs_delta = 0;
    for (int k = 1; k <= TAUT_FREELIST_MAX_CAP; k++) {
        TautObj* cur = c->freelist[k];
        while (cur) {
            TautObj* nxt = *(TautObj**)cur;
            free(cur);
            cur = nxt;
        }
        c->freelist[k] = NULL;
        c->freelist_len[k] = 0;
    }
    while (c->arena_slab) {
        TautSlab* prev = c->arena_slab->prev;
        free(c->arena_slab);
        c->arena_slab = prev;
    }
    if (g_drop_wl.heap_buf) {
        free(g_drop_wl.heap_buf);
        g_drop_wl.heap_buf = NULL;
        g_drop_wl.cap = 0;
        g_drop_wl.len = 0;
    }
}

static void taut_mt_init_key(void) {
    pthread_key_create(&g_mt_cache_key, taut_mt_cache_dtor);
    for (int k = 1; k <= TAUT_FREELIST_MAX_CAP; k++) {
        pthread_mutex_init(&g_mt_central[k].mu, NULL);
        g_mt_central[k].n_batches = 0;
    }
}

static TautMtCache* taut_mt_get_cache_slow(void) {
    pthread_once(&g_mt_cache_once, taut_mt_init_key);
    TautMtCache* c = (TautMtCache*)pthread_getspecific(g_mt_cache_key);
    if (c) {
        g_tn_tls_cache = c;
        taut_tls_owner_tid = c->owner_tid;
        return c;
    }
    c = (TautMtCache*)calloc(1, sizeof(TautMtCache));
    if (!c) abort();
    pthread_setspecific(g_mt_cache_key, c);
    int slot = TAUT_ATOMIC_FETCH_ADD32(&g_mt_cache_count, 1);
    c->owner_tid = (uint32_t)(slot + 1);
    if (slot < TAUT_MT_MAX_CACHES) {
        TAUT_ATOMIC_STORE_PTR_REL(&g_mt_caches[slot], c);
    }
    g_tn_tls_cache = c;
    taut_tls_owner_tid = c->owner_tid;
    return c;
}

static inline TautMtCache* taut_mt_get_cache(void) {
    TautMtCache* c = g_tn_tls_cache;
    if (TAUT_LIKELY(c != NULL)) return c;
    return taut_mt_get_cache_slow();
}

static inline int taut_rc_is_unique_mt(TautObj* obj) {
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) {
        return ((uint32_t)r) == 1u;
    }
    int64_t ra = TAUT_ATOMIC_LOAD64(&obj->rc);
    return ra > 0 && ((uint32_t)ra) == 1u;
}

#ifdef TAUT_RT_PURE_TAUT_CORE
extern void taut_rc_mark_shared(int64_t ptr);
#else
void taut_rc_mark_shared(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (r <= 0 || ((uint64_t)r >> 32) == 0) return;
    TAUT_ATOMIC_STORE64(&obj->rc, (int64_t)((uint32_t)r));
    uint64_t mask = obj->rc_mask;
    if (mask == UINT64_MAX) {
        for (int64_t i = 0; i < obj->len; i++) {
            if (obj->fields[i] != 0) taut_rc_mark_shared(obj->fields[i]);
        }
    } else if (mask == TAUT_RC_MASK_OVERFLOW) {
        const uint64_t* bm = (const uint64_t*)(uintptr_t)obj->fields[obj->len];
        if (bm) {
            for (int64_t i = 0; i < obj->len; i++) {
                if (((bm[(size_t)i >> 6] >> ((size_t)i & 63u)) & 1ULL) && obj->fields[i] != 0) {
                    taut_rc_mark_shared(obj->fields[i]);
                }
            }
        }
    } else if (mask != 0) {
        int64_t n = obj->len < 64 ? obj->len : 64;
        for (int64_t i = 0; i < n; i++) {
            if ((mask & (1ULL << i)) && obj->fields[i] != 0) {
                taut_rc_mark_shared(obj->fields[i]);
            }
        }
    }
}
#endif

static void taut_mt_central_push(int cap, TautObj* head, int count) {
    TautCentralBin* bin = &g_mt_central[cap];
    pthread_mutex_lock(&bin->mu);
    int cur = TAUT_ATOMIC_LOAD32_RLX(&bin->n_batches);
    if (cur < TAUT_MT_CENTRAL_MAX) {
        bin->batches[cur] = head;
        bin->counts[cur] = count;
        TAUT_ATOMIC_STORE32_REL(&bin->n_batches, cur + 1);
        pthread_mutex_unlock(&bin->mu);
        return;
    }
    pthread_mutex_unlock(&bin->mu);
    while (head) {
        TautObj* nxt = *(TautObj**)head;
        free(head);
        head = nxt;
    }
}

static int taut_mt_central_pop(int cap, TautObj** out_head) {
    TautCentralBin* bin = &g_mt_central[cap];
    if (TAUT_ATOMIC_LOAD32_RLX(&bin->n_batches) <= 0) return 0;
    pthread_mutex_lock(&bin->mu);
    int cur = TAUT_ATOMIC_LOAD32_RLX(&bin->n_batches);
    if (cur <= 0) {
        pthread_mutex_unlock(&bin->mu);
        return 0;
    }
    int idx = cur - 1;
    *out_head = bin->batches[idx];
    int cnt = bin->counts[idx];
    TAUT_ATOMIC_STORE32_REL(&bin->n_batches, idx);
    pthread_mutex_unlock(&bin->mu);
    return cnt;
}

static inline int64_t taut_sum_mt_deltas(int64_t base, int is_allocs) {
    int n = TAUT_ATOMIC_LOAD32_ACQ(&g_mt_cache_count);
    if (n > TAUT_MT_MAX_CACHES) n = TAUT_MT_MAX_CACHES;
    for (int i = 0; i < n; i++) {
        TautMtCache* c = TAUT_ATOMIC_LOAD_PTR_ACQ(TautMtCache, &g_mt_caches[i]);
        if (c) base += TAUT_ATOMIC_LOAD64_RLX(is_allocs ? &c->allocs_delta : &c->live_delta);
    }
    return base;
}
static inline int64_t taut_total_live(void) { return taut_sum_mt_deltas(TAUT_ATOMIC_LOAD64(&g_live), 0); }
static inline int64_t taut_total_allocs(void) { return taut_sum_mt_deltas(TAUT_ATOMIC_LOAD64(&g_allocs), 1); }

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_arena_enter(void) {
    TautMtCache* c = taut_mt_get_cache();
    int idx = (int)c->arena_depth;
    if (idx < 64) {
        c->arena_marks[idx].slab = c->arena_slab;
        c->arena_marks[idx].used = c->arena_slab ? c->arena_slab->used : 0;
    }
    c->arena_depth++;
    return (int64_t)idx;
}

void taut_arena_exit(int64_t mark) {
    TautMtCache* c = taut_mt_get_cache();
    if (c->arena_depth <= 0) return;
    c->arena_depth--;
    int idx = (int)mark;
    if (idx >= 0 && idx < 64) {
        TautSlab* target = c->arena_marks[idx].slab;
        size_t saved_used = c->arena_marks[idx].used;
        while (c->arena_slab && c->arena_slab != target) {
            TautSlab* prev = c->arena_slab->prev;
            free(c->arena_slab);
            c->arena_slab = prev;
        }
        if (c->arena_slab) c->arena_slab->used = saved_used;
    }
    if (c->arena_depth == 0 && c->arena_slab) {
        while (c->arena_slab->prev) {
            TautSlab* prev = c->arena_slab->prev;
            free(c->arena_slab);
            c->arena_slab = prev;
        }
        c->arena_slab->used = 0;
    }
}

int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    TautMtCache* c = taut_mt_get_cache();
    int idx = (int)c->arena_depth;
    if (idx < 0 || idx >= 64) return -2;
    TautSlab* cur = c->arena_slab;
    size_t cur_used = cur ? cur->used : 0;
    size_t cur_cap = cur ? cur->cap : 0;
    c->arena_marks[idx].slab = cur;
    c->arena_marks[idx].used = cur_used;
    size_t avail = (cur && cur_cap > cur_used) ? (cur_cap - cur_used) : 0;
    if (avail < (size_t)cap_bytes) {
        size_t alloc_cap = (size_t)(((cap_bytes + 7) / 8) * 8);
        if (alloc_cap < 4096u) alloc_cap = 4096u;
        TautSlab* ns = (TautSlab*)malloc(sizeof(TautSlab) + alloc_cap);
        if (!ns) return -3;
        ns->prev = cur;
        ns->used = 0;
        ns->cap = alloc_cap;
        c->arena_slab = ns;
    }
    c->arena_paused_depth = (int64_t)(idx + 1);
    c->arena_depth = 0;
    return (int64_t)idx;
}
void taut_alloc_scope_commit(void) {
    TautMtCache* c = taut_mt_get_cache();
    if (c->arena_paused_depth > 0) {
        c->arena_depth = c->arena_paused_depth;
        c->arena_paused_depth = 0;
    }
}
int64_t taut_alloc_scope_enter(int64_t cap_bytes) {
    int64_t m = taut_alloc_scope_prepare(cap_bytes);
    if (m >= 0) taut_alloc_scope_commit();
    return m;
}
void taut_alloc_scope_exit(int64_t mark) { taut_arena_exit(mark); }
int64_t taut_alloc_scope_used(void) {
    TautMtCache* c = taut_mt_get_cache();
    if (c->arena_depth <= 0 || c->arena_depth > 64) return 0;
    TautSlab* target = c->arena_marks[c->arena_depth - 1].slab;
    size_t saved = c->arena_marks[c->arena_depth - 1].used;
    int64_t total = 0;
    TautSlab* s = c->arena_slab;
    while (s && s != target) { total += (int64_t)s->used; s = s->prev; }
    if (s && s == target && s->used > saved) total += (int64_t)(s->used - saved);
    return total;
}
int64_t taut_alloc_scope_active(void) { return taut_mt_get_cache()->arena_depth > 0 ? 1 : 0; }
#else
int64_t taut_arena_state_ptr_abi(void) {
    return (int64_t)(uintptr_t)&taut_mt_get_cache()->arena_slab;
}
#endif

static inline TautObj* taut_mt_arena_alloc_obj(TautMtCache* c, int64_t tag, int64_t lu, int64_t cap) {
    int64_t pad = taut_flat_pad_words(tag);
    size_t align_mask = pad > 0 ? 63u : 7u;
    size_t bytes = (size_t)taut_rt_core_arena_align_up((int64_t)(sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t)), 7);
    size_t start = c->arena_slab ? (size_t)taut_rt_core_arena_align_up((int64_t)c->arena_slab->used, (int64_t)align_mask) : 0u;
    if (!c->arena_slab || start + bytes > c->arena_slab->cap) {
        c->arena_slab = taut_slab_new(bytes, c->arena_slab);
        start = 0u;
    }
    TautObj* obj = (TautObj*)(c->arena_slab->data + start);
    c->arena_slab->used = start + bytes;
    obj->rc = -2;
    obj->tag = tag;
    obj->len = lu;
    obj->cap = cap;
    obj->rc_mask = 0;
    return obj;
}
#else
static inline int64_t taut_total_live(void) { return g_live; }
static inline int64_t taut_total_allocs(void) { return g_allocs; }

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_arena_enter(void) {
    int idx = (int)g_arena_depth;
    if (idx < 64) {
        g_arena_marks[idx].slab = g_arena_slab;
        g_arena_marks[idx].used = g_arena_slab ? g_arena_slab->used : 0;
    }
    g_arena_depth++;
    return (int64_t)idx;
}

void taut_arena_exit(int64_t mark) {
    if (g_arena_depth <= 0) return;
    g_arena_depth--;
    int idx = (int)mark;
    if (idx >= 0 && idx < 64) {
        TautSlab* target = g_arena_marks[idx].slab;
        size_t saved_used = g_arena_marks[idx].used;
        while (g_arena_slab && g_arena_slab != target) {
            TautSlab* prev = g_arena_slab->prev;
            free(g_arena_slab);
            g_arena_slab = prev;
        }
        if (g_arena_slab) {
            g_arena_slab->used = saved_used;
        }
    }
    if (g_arena_depth == 0 && g_arena_slab) {
        while (g_arena_slab->prev) {
            TautSlab* prev = g_arena_slab->prev;
            free(g_arena_slab);
            g_arena_slab = prev;
        }
        g_arena_slab->used = 0;
    }
}

int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    int idx = (int)g_arena_depth;
    if (idx < 0 || idx >= 64) return -2;
    TautSlab* cur = g_arena_slab;
    size_t cur_used = cur ? cur->used : 0;
    size_t cur_cap = cur ? cur->cap : 0;
    g_arena_marks[idx].slab = cur;
    g_arena_marks[idx].used = cur_used;
    size_t avail = (cur && cur_cap > cur_used) ? (cur_cap - cur_used) : 0;
    if (avail < (size_t)cap_bytes) {
        size_t alloc_cap = (size_t)(((cap_bytes + 7) / 8) * 8);
        if (alloc_cap < 4096u) alloc_cap = 4096u;
        TautSlab* ns = (TautSlab*)malloc(sizeof(TautSlab) + alloc_cap);
        if (!ns) return -3;
        ns->prev = cur;
        ns->used = 0;
        ns->cap = alloc_cap;
        g_arena_slab = ns;
    }
    g_arena_paused_depth = (int64_t)(idx + 1);
    g_arena_depth = 0;
    return (int64_t)idx;
}
void taut_alloc_scope_commit(void) {
    if (g_arena_paused_depth > 0) {
        g_arena_depth = g_arena_paused_depth;
        g_arena_paused_depth = 0;
    }
}
int64_t taut_alloc_scope_enter(int64_t cap_bytes) {
    int64_t m = taut_alloc_scope_prepare(cap_bytes);
    if (m >= 0) taut_alloc_scope_commit();
    return m;
}
void taut_alloc_scope_exit(int64_t mark) { taut_arena_exit(mark); }
int64_t taut_alloc_scope_used(void) {
    if (g_arena_depth <= 0 || g_arena_depth > 64) return 0;
    TautSlab* target = g_arena_marks[g_arena_depth - 1].slab;
    size_t saved = g_arena_marks[g_arena_depth - 1].used;
    int64_t total = 0;
    TautSlab* s = g_arena_slab;
    while (s && s != target) { total += (int64_t)s->used; s = s->prev; }
    if (s && s == target && s->used > saved) total += (int64_t)(s->used - saved);
    return total;
}
int64_t taut_alloc_scope_active(void) { return g_arena_depth > 0 ? 1 : 0; }
#else
int64_t taut_arena_state_ptr_abi(void) {
    return (int64_t)(uintptr_t)&g_st_arena;
}
#endif

static inline TautObj* taut_arena_alloc_obj(int64_t tag, int64_t lu, int64_t cap) {
    int64_t pad = taut_flat_pad_words(tag);
    size_t align_mask = pad > 0 ? 63u : 7u;
    size_t bytes = (size_t)taut_rt_core_arena_align_up((int64_t)(sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t)), 7);
    size_t start = g_arena_slab ? (size_t)taut_rt_core_arena_align_up((int64_t)g_arena_slab->used, (int64_t)align_mask) : 0u;
    if (!g_arena_slab || start + bytes > g_arena_slab->cap) {
        g_arena_slab = taut_slab_new(bytes, g_arena_slab);
        start = 0u;
    }
    TautObj* obj = (TautObj*)(g_arena_slab->data + start);
    g_arena_slab->used = start + bytes;
    obj->rc = -2;
    obj->tag = tag;
    obj->len = lu;
    obj->cap = cap;
    obj->rc_mask = 0;
    return obj;
}
#endif

#ifdef TAUT_USE_SYNC
void taut_drop_mutex_handle(int64_t raw);
void taut_drop_channel_handle(int64_t raw, int is_rc);
#endif

static inline TautObj* taut_rc_alloc_raw(int64_t tag, int64_t lu, int64_t cap) {
    TautObj* obj;
    int64_t pad = taut_flat_pad_words(tag);
#ifdef TAUT_THREAD_SAFE
    TautMtCache* c = taut_mt_get_cache();
    if (TAUT_UNLIKELY(c->arena_depth > 0)) return taut_mt_arena_alloc_obj(c, tag, lu, cap);
    if (TAUT_UNLIKELY(pad > 0)) {
        size_t nbytes = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
        obj = (TautObj*)(taut_flat_needs_aligned64(tag) ? taut_alloc_bytes_aligned64(nbytes) : malloc(nbytes));
        if (!obj) abort();
    } else if (TAUT_LIKELY(cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP)) {
        obj = c->freelist[cap];
        if (TAUT_LIKELY(obj != NULL)) {
            c->freelist[cap] = *(TautObj**)obj;
            c->freelist_len[cap]--;
        } else {
            TautObj* batch = NULL;
            int got = taut_mt_central_pop((int)cap, &batch);
            if (got > 0) {
                obj = batch;
                c->freelist[cap] = *(TautObj**)obj;
                c->freelist_len[cap] = got - 1;
            } else {
                obj = (TautObj*)malloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t));
                if (!obj) abort();
            }
        }
    } else {
        obj = (TautObj*)malloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t));
        if (!obj) abort();
    }
    obj->rc = taut_rt_core_biased_rc_init((int64_t)c->owner_tid);
    obj->tag = tag;
    obj->len = lu;
    obj->cap = cap;
    obj->rc_mask = 0;
    c->live_delta++;
    c->allocs_delta++;
    return obj;
#else
    if (TAUT_UNLIKELY(g_arena_depth > 0)) return taut_arena_alloc_obj(tag, lu, cap);
    if (TAUT_UNLIKELY(pad > 0)) {
        size_t nbytes = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
        obj = (TautObj*)(taut_flat_needs_aligned64(tag) ? taut_alloc_bytes_aligned64(nbytes) : malloc(nbytes));
        if (!obj) abort();
    } else if (TAUT_LIKELY(cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP && g_freelist[cap] != NULL)) {
        obj = g_freelist[cap];
        g_freelist[cap] = *(TautObj**)obj;
        g_freelist_len[cap]--;
    } else {
        obj = (TautObj*)malloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t));
        if (!obj) abort();
    }
    obj->rc = 1;
    obj->tag = tag;
    obj->len = lu;
    obj->cap = cap;
    obj->rc_mask = 0;
    g_live++;
    g_allocs++;
    return obj;
#endif
}
#endif /* TAUT_JIT_RUNTIME */

/* ===== Core Perceus RC Operations (Shared JIT + AOT) ===== */

int64_t taut_rc_alloc_raw_abi(int64_t tag, int64_t len, int64_t cap) {
    return (int64_t)(uintptr_t)taut_rc_alloc_raw(tag, len, cap);
}

int64_t taut_rc_is_unique_abi(int64_t ptr) {
    if (ptr == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    return taut_rc_is_unique_mt(obj) ? 1 : 0;
#else
    return obj->rc == 1 ? 1 : 0;
#endif
}

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_rc_alloc(int64_t tag, int64_t len) {
    int64_t lu = len < 0 ? 0 : len;
    int64_t cap = lu < 1 ? 1 : lu;
    TautObj* obj = taut_rc_alloc_raw(tag, lu, cap);
    if (cap == 1) {
        obj->fields[0] = 0;
    } else if (cap == 2) {
        obj->fields[0] = 0;
        obj->fields[1] = 0;
    } else {
        TAUT_MEMSET(obj->fields, 0, (size_t)cap * sizeof(int64_t));
    }
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_rc_alloc_overflow(int64_t tag, int64_t len, int64_t bitmap_ptr) {
    int64_t lu = len < 0 ? 0 : len;
    int64_t cap = lu + 1;
    TautObj* obj = taut_rc_alloc_raw(tag, lu, cap);
    if (lu > 0) {
        TAUT_MEMSET(obj->fields, 0, (size_t)lu * sizeof(int64_t));
    }
    obj->fields[lu] = bitmap_ptr;
    obj->rc_mask = TAUT_RC_MASK_OVERFLOW;
    return (int64_t)(uintptr_t)obj;
}
#else
extern int64_t taut_rc_alloc(int64_t tag, int64_t len);
extern int64_t taut_rc_alloc_overflow(int64_t tag, int64_t len, int64_t bitmap_ptr);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
void taut_rc_set_rc_mask(int64_t ptr, int64_t mask) {
    if (ptr == 0) return;
    ((TautObj*)(uintptr_t)ptr)->rc_mask = (uint64_t)mask;
}
#else
extern void taut_rc_set_rc_mask(int64_t ptr, int64_t mask);
#endif

int64_t taut_rc_inc(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_LIKELY(TAUT_ATOMIC_LOAD64(&obj->rc) > 0)) {
        TAUT_ATOMIC_ADD64(&obj->rc, 1);
    }
#elif defined(TAUT_THREAD_SAFE)
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) {
        TAUT_ATOMIC_STORE64_RLX(&obj->rc, r + 1);
        return ptr;
    }
    if (TAUT_LIKELY(r > 0)) {
        TAUT_ATOMIC_ADD64(&obj->rc, 1);
    }
#else
    if (TAUT_LIKELY(obj->rc > 0)) {
        obj->rc++;
    }
#endif
    return ptr;
}

void taut_rc_dec(int64_t ptr);

static TAUT_TLS int64_t g_dropping_stack[64];
static TAUT_TLS int g_dropping_depth = 0;

static int taut_is_currently_dropping(int64_t ptr) {
    int n = g_dropping_depth < 64 ? g_dropping_depth : 64;
    for (int i = 0; i < n; i++) {
        if (g_dropping_stack[i] == ptr) return 1;
    }
    return 0;
}

#ifdef TAUT_THREAD_SAFE
static pthread_mutex_t g_drops_mu = PTHREAD_MUTEX_INITIALIZER;
void taut_drops_lock_abi(void) { pthread_mutex_lock(&g_drops_mu); }
void taut_drops_unlock_abi(void) { pthread_mutex_unlock(&g_drops_mu); }
#else
void taut_drops_lock_abi(void) {}
void taut_drops_unlock_abi(void) {}
#endif

#if defined(TAUT_RT_PURE_TAUT_CORE)
extern void taut_rc_register_drop(int64_t tag, int64_t fn_ptr, int64_t is_inout);
extern int64_t taut_rc_lookup_drop_abi(int64_t tag, int64_t* out_is_inout);
#elif defined(TAUT_TARGET_FREESTANDING)
void taut_rc_register_drop(int64_t tag, int64_t fn_ptr, int64_t is_inout) {
    (void)tag; (void)fn_ptr; (void)is_inout;
}
#elif !defined(TAUT_JIT_RUNTIME)
typedef struct {
    int64_t tag;
    int64_t fn_ptr;
    int is_inout;
} TautDropEntry;

#  if defined(TAUT_TARGET_WASM32)
static TautDropEntry g_drops[128];
static int g_drop_count = 0;
#  else
static TautDropEntry* g_drops = NULL;
static int g_drop_count = 0;
static int g_drop_cap = 0;
#  endif

void taut_rc_register_drop(int64_t tag, int64_t fn_ptr, int64_t is_inout) {
    if (fn_ptr == 0) return;
#  ifdef TAUT_THREAD_SAFE
    pthread_mutex_lock(&g_drops_mu);
#  endif
    for (int i = 0; i < g_drop_count; i++) {
        if (g_drops[i].tag == tag) {
            g_drops[i].fn_ptr = fn_ptr;
            g_drops[i].is_inout = (is_inout != 0) ? 1 : 0;
#  ifdef TAUT_THREAD_SAFE
            pthread_mutex_unlock(&g_drops_mu);
#  endif
            return;
        }
    }
#  if defined(TAUT_TARGET_WASM32)
    if (g_drop_count < 128) {
        g_drops[g_drop_count].tag = tag;
        g_drops[g_drop_count].fn_ptr = fn_ptr;
        g_drops[g_drop_count].is_inout = (is_inout != 0) ? 1 : 0;
        g_drop_count++;
    }
#  else
    if (g_drop_count >= g_drop_cap) {
        int nc = g_drop_cap == 0 ? 16 : g_drop_cap * 2;
        g_drops = (TautDropEntry*)realloc(g_drops, (size_t)nc * sizeof(TautDropEntry));
        g_drop_cap = nc;
    }
    g_drops[g_drop_count].tag = tag;
    g_drops[g_drop_count].fn_ptr = fn_ptr;
    g_drops[g_drop_count].is_inout = (is_inout != 0) ? 1 : 0;
    g_drop_count++;
#  endif
#  ifdef TAUT_THREAD_SAFE
    pthread_mutex_unlock(&g_drops_mu);
#  endif
}
#endif

/* ===== Weak Reference Registry (Shared JIT + AOT + Wasm32) ===== */
#ifdef TAUT_THREAD_SAFE
static pthread_mutex_t g_weak_mu = PTHREAD_MUTEX_INITIALIZER;
void taut_weak_lock_abi(void) { pthread_mutex_lock(&g_weak_mu); }
void taut_weak_unlock_abi(void) { pthread_mutex_unlock(&g_weak_mu); }
#else
void taut_weak_lock_abi(void) {}
void taut_weak_unlock_abi(void) {}
#endif

#if defined(TAUT_TARGET_FREESTANDING) || defined(TAUT_SKIP_WEAK)
static inline void taut_weak_invalidate_target(int64_t target) { (void)target; }
static inline void taut_weak_release_cb(int64_t cb_addr) { (void)cb_addr; }
static inline void taut_weak_retain_cb(int64_t cb_addr) { (void)cb_addr; }
#  ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_weak_new(int64_t target) { (void)target; return taut_rc_alloc(25, 1); }
int64_t taut_weak_upgrade(int64_t weak_obj) { (void)weak_obj; return taut_rc_alloc(2, 0); }
int64_t taut_weak_is_alive(int64_t weak_obj) { (void)weak_obj; return 0; }
#  endif
#elif defined(TAUT_RT_PURE_TAUT_CORE)
extern void taut_weak_invalidate_target(int64_t target);
extern void taut_weak_release_cb(int64_t cb_addr);
extern void taut_weak_retain_cb(int64_t cb_addr);
extern int64_t taut_weak_new(int64_t target);
extern int64_t taut_weak_upgrade(int64_t weak_obj);
extern int64_t taut_weak_is_alive(int64_t weak_obj);
#else
typedef struct TautWeakCB {
    int64_t target;
    int alive;
    int64_t weak_count;
    struct TautWeakCB* next;
} TautWeakCB;

#  if defined(TAUT_TARGET_WASM32)
#    define TAUT_WEAK_BUCKETS 64
#    define TAUT_WEAK_SHIFT 58
static TautWeakCB* g_weak_cb_fl = NULL;
static inline TautWeakCB* taut_weak_cb_alloc(void) {
    if (g_weak_cb_fl) {
        TautWeakCB* p = g_weak_cb_fl;
        g_weak_cb_fl = p->next;
        return p;
    }
    return (TautWeakCB*)wasm_alloc(sizeof(TautWeakCB));
}
static inline void taut_weak_cb_free(TautWeakCB* cb) {
    cb->next = g_weak_cb_fl;
    g_weak_cb_fl = cb;
}
#  else
#    define TAUT_WEAK_BUCKETS 1024
#    define TAUT_WEAK_SHIFT 54
static inline TautWeakCB* taut_weak_cb_alloc(void) { return (TautWeakCB*)malloc(sizeof(TautWeakCB)); }
static inline void taut_weak_cb_free(TautWeakCB* cb) { free(cb); }
#  endif
static TautWeakCB* g_weak_buckets[TAUT_WEAK_BUCKETS];
static int64_t g_weak_active = 0;
#  ifdef TAUT_THREAD_SAFE
#    define TAUT_WEAK_LOCK()       pthread_mutex_lock(&g_weak_mu)
#    define TAUT_WEAK_UNLOCK()     pthread_mutex_unlock(&g_weak_mu)
#    define TAUT_WEAK_HAS_ANY()    (TAUT_ATOMIC_LOAD64(&g_weak_active) > 0)
#    define TAUT_WEAK_INC_ACTIVE() TAUT_ATOMIC_ADD64(&g_weak_active, 1)
#    define TAUT_WEAK_DEC_ACTIVE() TAUT_ATOMIC_SUB64(&g_weak_active, 1)
#  else
#    define TAUT_WEAK_LOCK()       ((void)0)
#    define TAUT_WEAK_UNLOCK()     ((void)0)
#    define TAUT_WEAK_HAS_ANY()    (g_weak_active > 0)
#    define TAUT_WEAK_INC_ACTIVE() (g_weak_active++)
#    define TAUT_WEAK_DEC_ACTIVE() (g_weak_active--)
#  endif

static inline uint32_t taut_weak_bucket(int64_t target) {
    return (uint32_t)(((uint64_t)target * 11400714819323198485ULL) >> TAUT_WEAK_SHIFT);
}

static void taut_weak_invalidate_target(int64_t target) {
    if (TAUT_LIKELY(!TAUT_WEAK_HAS_ANY())) return;
    TAUT_WEAK_LOCK();
    uint32_t b = taut_weak_bucket(target);
    TautWeakCB** pp = &g_weak_buckets[b];
    while (*pp) {
        TautWeakCB* cur = *pp;
        if (cur->target == target) {
            *pp = cur->next;
            cur->next = NULL;
            cur->alive = 0;
            cur->target = 0;
            TAUT_WEAK_DEC_ACTIVE();
            if (cur->weak_count <= 0) {
                taut_weak_cb_free(cur);
            }
            break;
        }
        pp = &cur->next;
    }
    TAUT_WEAK_UNLOCK();
}

static void taut_weak_release_cb(int64_t cb_addr) {
    if (cb_addr == 0) return;
    TAUT_WEAK_LOCK();
    TautWeakCB* cb = (TautWeakCB*)(uintptr_t)cb_addr;
    if (cb->weak_count > 0) cb->weak_count--;
    if (cb->weak_count <= 0) {
        if (cb->alive && cb->target != 0) {
            uint32_t b = taut_weak_bucket(cb->target);
            TautWeakCB** pp = &g_weak_buckets[b];
            while (*pp) {
                if (*pp == cb) {
                    *pp = cb->next;
                    TAUT_WEAK_DEC_ACTIVE();
                    break;
                }
                pp = &(*pp)->next;
            }
        }
        taut_weak_cb_free(cb);
    }
    TAUT_WEAK_UNLOCK();
}

static void taut_weak_retain_cb(int64_t cb_addr) {
    if (cb_addr == 0) return;
    TAUT_WEAK_LOCK();
    TautWeakCB* cb = (TautWeakCB*)(uintptr_t)cb_addr;
    cb->weak_count++;
    TAUT_WEAK_UNLOCK();
}

int64_t taut_weak_new(int64_t target) {
    int64_t w = taut_rc_alloc(25, 1);
    if (target == 0) return w;
    TAUT_WEAK_LOCK();
    uint32_t b = taut_weak_bucket(target);
    TautWeakCB* cur = g_weak_buckets[b];
    while (cur) {
        if (cur->target == target) {
            cur->weak_count++;
            break;
        }
        cur = cur->next;
    }
    if (!cur) {
        cur = taut_weak_cb_alloc();
        cur->target = target;
        cur->alive = 1;
        cur->weak_count = 1;
        cur->next = g_weak_buckets[b];
        g_weak_buckets[b] = cur;
        TAUT_WEAK_INC_ACTIVE();
    }
    TAUT_WEAK_UNLOCK();
    ((TautObj*)(uintptr_t)w)->fields[0] = (int64_t)(uintptr_t)cur;
    return w;
}

int64_t taut_weak_upgrade(int64_t weak_obj) {
    if (weak_obj == 0) return taut_rc_alloc(2, 0);
    int64_t cb_addr = ((TautObj*)(uintptr_t)weak_obj)->fields[0];
    if (cb_addr == 0) return taut_rc_alloc(2, 0);
    int64_t target = 0;
    TAUT_WEAK_LOCK();
    TautWeakCB* cb = (TautWeakCB*)(uintptr_t)cb_addr;
    if (cb->alive && cb->target != 0) {
        target = cb->target;
        taut_rc_inc(target);
    }
    TAUT_WEAK_UNLOCK();
    if (target != 0) {
        int64_t opt = taut_rc_alloc(3, 1);
        TautObj* hdr = (TautObj*)(uintptr_t)opt;
        hdr->rc_mask = 1ULL;
        hdr->fields[0] = target;
        return opt;
    }
    return taut_rc_alloc(2, 0);
}

int64_t taut_weak_is_alive(int64_t weak_obj) {
    if (weak_obj == 0) return 0;
    int64_t cb_addr = ((TautObj*)(uintptr_t)weak_obj)->fields[0];
    if (cb_addr == 0) return 0;
    int64_t alive = 0;
    TAUT_WEAK_LOCK();
    TautWeakCB* cb = (TautWeakCB*)(uintptr_t)cb_addr;
    if (cb->alive && cb->target != 0) alive = 1;
    TAUT_WEAK_UNLOCK();
    return alive;
}
#endif

static inline void taut_drop_wl_push(TautDropWorklist* wl, TautObj* obj) {
    if (TAUT_LIKELY(wl->heap_buf == NULL && wl->len < TAUT_DROP_WL_INLINE)) {
        wl->inline_buf[wl->len++] = obj;
        return;
    }
#if defined(TAUT_TARGET_FREESTANDING)
    /* Bare-metal MCU fixed buffer: if saturated, drop directly on current stack frame. */
    (void)obj;
#elif defined(TAUT_TARGET_WASM32)
    if (wl->heap_buf == NULL) {
        size_t nc = 256u;
        TautObj** nb = (TautObj**)wasm_big_alloc(nc * sizeof(TautObj*));
        TAUT_MEMCPY(nb, wl->inline_buf, wl->len * sizeof(TautObj*));
        wl->heap_buf = nb;
        wl->cap = nc;
    } else if (wl->len >= wl->cap) {
        size_t old_bytes = wl->cap * sizeof(TautObj*);
        size_t nc = wl->cap * 2u;
        TautObj** nb = (TautObj**)wasm_big_alloc(nc * sizeof(TautObj*));
        TAUT_MEMCPY(nb, wl->heap_buf, old_bytes);
        wasm_big_free(wl->heap_buf, old_bytes);
        wl->heap_buf = nb;
        wl->cap = nc;
    }
    wl->heap_buf[wl->len++] = obj;
#elif defined(TAUT_RT_PURE_TAUT_CORE)
    extern void taut_drop_wl_push_slow_abi(int64_t wl_ptr, int64_t obj);
    taut_drop_wl_push_slow_abi((int64_t)(uintptr_t)wl, (int64_t)(uintptr_t)obj);
#else
    if (wl->heap_buf == NULL) {
        size_t nc = 256u;
        TautObj** nb = (TautObj**)malloc(nc * sizeof(TautObj*));
        if (!nb) abort();
        TAUT_MEMCPY(nb, wl->inline_buf, wl->len * sizeof(TautObj*));
        wl->heap_buf = nb;
        wl->cap = nc;
    } else if (wl->len >= wl->cap) {
        size_t nc = wl->cap * 2u;
        TautObj** nb = (TautObj**)realloc(wl->heap_buf, nc * sizeof(TautObj*));
        if (!nb) abort();
        wl->heap_buf = nb;
        wl->cap = nc;
    }
    wl->heap_buf[wl->len++] = obj;
#endif
}

static inline TautObj* taut_drop_wl_pop(TautDropWorklist* wl) {
    wl->len--;
    return wl->heap_buf ? wl->heap_buf[wl->len] : wl->inline_buf[wl->len];
}

static inline void taut_drop_wl_release_heap(TautDropWorklist* wl) {
    if (TAUT_UNLIKELY(wl->heap_buf != NULL)) {
#if defined(TAUT_TARGET_WASM32)
        wasm_big_free(wl->heap_buf, wl->cap * sizeof(TautObj*));
#elif !defined(TAUT_TARGET_FREESTANDING)
        free(wl->heap_buf);
#endif
        wl->heap_buf = NULL;
        wl->cap = 0;
    }
}

static void taut_rc_free_slow(TautObj* obj);

static TAUT_NOINLINE void taut_rc_dec_in_drain(TautDropWorklist* wl, int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
    TautObj* child = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_LIKELY(TAUT_ATOMIC_LOAD64(&child->rc) > 0)) {
        int64_t prev = TAUT_ATOMIC_FETCH_SUB64(&child->rc, 1);
        if (prev == 1) {
            if (TAUT_LIKELY(!(g_dropping_depth > 0 && taut_is_currently_dropping(ptr)))) {
                taut_drop_wl_push(wl, child);
            }
        }
    }
#elif defined(TAUT_THREAD_SAFE)
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&child->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) {
        if (TAUT_LIKELY(((uint32_t)r) <= 1u)) {
            if (TAUT_LIKELY(!(g_dropping_depth > 0 && taut_is_currently_dropping(ptr)))) {
                taut_drop_wl_push(wl, child);
            }
        } else {
            TAUT_ATOMIC_STORE64_RLX(&child->rc, r - 1);
        }
        return;
    }
    if (TAUT_LIKELY(r > 0)) {
        int64_t old = TAUT_ATOMIC_FETCH_SUB64(&child->rc, 1);
        if (TAUT_UNLIKELY(((uint32_t)old) <= 1u)) {
            if (TAUT_LIKELY(!(g_dropping_depth > 0 && taut_is_currently_dropping(ptr)))) {
                taut_drop_wl_push(wl, child);
            }
        }
    }
#else
    if (TAUT_LIKELY(child->rc > 0)) {
        if (TAUT_UNLIKELY(--child->rc <= 0)) {
            if (TAUT_LIKELY(!(g_dropping_depth > 0 && taut_is_currently_dropping(ptr)))) {
#  if defined(TAUT_TARGET_FREESTANDING)
                if (wl->len < TAUT_DROP_WL_INLINE) {
                    taut_drop_wl_push(wl, child);
                } else {
                    int prev_d = wl->draining;
                    wl->draining = 0;
                    taut_rc_free_slow(child);
                    wl->draining = prev_d;
                }
#  else
                taut_drop_wl_push(wl, child);
#  endif
            }
        }
    }
#endif
}

TAUT_NOINLINE
static void taut_rc_free_slow(TautObj* obj) {
    int64_t entry_ptr = (int64_t)(uintptr_t)obj;
    if (TAUT_UNLIKELY(g_dropping_depth > 0 && taut_is_currently_dropping(entry_ptr))) {
        return;
    }
    TautDropWorklist* wl = &g_drop_wl;
    if (TAUT_UNLIKELY(wl->draining)) {
#if defined(TAUT_TARGET_FREESTANDING)
        if (wl->len < TAUT_DROP_WL_INLINE) {
            taut_drop_wl_push(wl, obj);
            return;
        }
#else
        taut_drop_wl_push(wl, obj);
        return;
#endif
    }
    wl->draining = 1;
    TautObj* cur = obj;
    for (;;) {
        int64_t self_ptr = (int64_t)(uintptr_t)cur;
        if (TAUT_LIKELY(!(g_dropping_depth > 0 && taut_is_currently_dropping(self_ptr)))) {
            taut_weak_invalidate_target(self_ptr);
            int resurrected = 0;
            {
                int64_t drop_fn_ptr = 0;
                int drop_is_inout = 0;
#ifdef TAUT_JIT_RUNTIME
                int64_t inout_flag = 0;
                drop_fn_ptr = taut_jit_lookup_drop(cur->tag, &inout_flag);
                drop_is_inout = (inout_flag != 0) ? 1 : 0;
#elif defined(TAUT_RT_PURE_TAUT_CORE)
                int64_t inout_flag = 0;
                drop_fn_ptr = taut_rc_lookup_drop_abi(cur->tag, &inout_flag);
                drop_is_inout = (inout_flag != 0) ? 1 : 0;
#elif !defined(TAUT_TARGET_FREESTANDING)
                if (TAUT_UNLIKELY(g_drop_count > 0)) {
                    int64_t tag = cur->tag;
                    for (int i = 0; i < g_drop_count; i++) {
                        if (g_drops[i].tag == tag) {
                            drop_fn_ptr = g_drops[i].fn_ptr;
                            drop_is_inout = g_drops[i].is_inout;
                            break;
                        }
                    }
                }
#endif
                if (TAUT_UNLIKELY(drop_fn_ptr != 0)) {
                    if (g_dropping_depth < 64) {
                        g_dropping_stack[g_dropping_depth] = self_ptr;
                    }
                    g_dropping_depth++;
#ifdef TAUT_JIT_RUNTIME
                    TAUT_ATOMIC_STORE64(&cur->rc, 1);
#elif defined(TAUT_THREAD_SAFE)
                    TAUT_ATOMIC_STORE64(&cur->rc, ((int64_t)taut_tls_owner_tid << 32) | 1LL);
#else
                    cur->rc = 1;
#endif
                    int64_t (*drop_fn)(int64_t) = (int64_t (*)(int64_t))(uintptr_t)drop_fn_ptr;
                    if (drop_is_inout) {
                        int64_t slot = self_ptr;
                        (void)drop_fn((int64_t)(uintptr_t)&slot);
                        if (slot != self_ptr && slot != 0) {
                            taut_rc_dec_in_drain(wl, slot);
                        }
                    } else {
                        (void)drop_fn(self_ptr);
                    }
                    if (g_dropping_depth > 0) g_dropping_depth--;
#ifdef TAUT_JIT_RUNTIME
                    int64_t post = TAUT_ATOMIC_LOAD64(&cur->rc);
                    if (post > 1) {
                        TAUT_ATOMIC_SUB64(&cur->rc, 1);
                        resurrected = 1;
                    } else {
                        TAUT_ATOMIC_STORE64(&cur->rc, 0);
                    }
#elif defined(TAUT_THREAD_SAFE)
                    int64_t post = TAUT_ATOMIC_LOAD64(&cur->rc);
                    if (((uint32_t)post) > 1u) {
                        TAUT_ATOMIC_FETCH_SUB64(&cur->rc, 1);
                        resurrected = 1;
                    } else {
                        TAUT_ATOMIC_STORE64(&cur->rc, 0);
                    }
#else
                    if (cur->rc > 1) {
                        cur->rc--;
                        resurrected = 1;
                    } else {
                        cur->rc = 0;
                    }
#endif
                }
            }
            if (TAUT_LIKELY(!resurrected)) {
                uint64_t mask = cur->rc_mask;
                if (mask == UINT64_MAX) {
                    for (int64_t i = 0; i < cur->len; i++) {
                        if (cur->fields[i] != 0) taut_rc_dec_in_drain(wl, cur->fields[i]);
                    }
                } else if (mask == TAUT_RC_MASK_OVERFLOW) {
                    const uint64_t* bm = (const uint64_t*)(uintptr_t)cur->fields[cur->len];
                    if (bm) {
                        for (int64_t i = 0; i < cur->len; i++) {
                            if (((bm[(size_t)i >> 6] >> ((size_t)i & 63u)) & 1ULL) && cur->fields[i] != 0) {
                                taut_rc_dec_in_drain(wl, cur->fields[i]);
                            }
                        }
                    }
                } else if (mask != 0) {
                    int64_t n = cur->len < 64 ? cur->len : 64;
                    for (int64_t i = 0; i < n; i++) {
                        if ((mask & (1ULL << i)) && cur->fields[i] != 0) {
                            taut_rc_dec_in_drain(wl, cur->fields[i]);
                        }
                    }
                }
                if (TAUT_UNLIKELY(cur->tag == 25)) {
                    taut_weak_release_cb(cur->fields[0]);
                }
#ifdef TAUT_JIT_RUNTIME
#  ifdef TAUT_INCLUDE_SYNC
                if (cur->tag == 14) {
                    taut_drop_mutex_handle(cur->fields[0]);
                } else if (cur->tag == 15) {
                    taut_drop_channel_handle(cur->fields[0], cur->fields[1] != 0);
                }
#  endif
                TAUT_ATOMIC_SUB64(&g_live, 1);
                free(cur);
#elif defined(TAUT_TARGET_WASM32)
                g_live--;
                int64_t cap = cur->cap;
                int64_t pad = taut_flat_pad_words(cur->tag);
                if (pad == 0 && cap >= 1 && cap <= TAUT_FL_MAX) {
                    *(TautObj**)cur = g_fl[cap];
                    g_fl[cap] = cur;
                } else if (cap >= 0) {
                    size_t need = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
                    wasm_big_free(cur, need);
                }
#elif defined(TAUT_TARGET_FREESTANDING)
                g_live--;
#else
#  ifdef TAUT_USE_SYNC
                if (cur->tag == 14) {
                    taut_drop_mutex_handle(cur->fields[0]);
                } else if (cur->tag == 15) {
                    taut_drop_channel_handle(cur->fields[0], cur->fields[1] != 0);
                }
#  endif
#  ifdef TAUT_THREAD_SAFE
                TautMtCache* c = taut_mt_get_cache();
                c->live_delta--;
                int64_t cap = cur->cap;
                if (TAUT_LIKELY(taut_flat_pad_words(cur->tag) == 0 && cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP)) {
                    *(TautObj**)cur = c->freelist[cap];
                    c->freelist[cap] = cur;
                    int n = ++c->freelist_len[cap];
                    if (TAUT_UNLIKELY(n >= TAUT_MT_CACHE_HI)) {
                        TautObj* bhead = c->freelist[cap];
                        TautObj* scan = bhead;
                        for (int i = 1; i < TAUT_MT_BATCH_SZ && scan; i++) {
                            scan = *(TautObj**)scan;
                        }
                        if (scan) {
                            c->freelist[cap] = *(TautObj**)scan;
                            *(TautObj**)scan = NULL;
                            c->freelist_len[cap] -= TAUT_MT_BATCH_SZ;
                            taut_mt_central_push((int)cap, bhead, TAUT_MT_BATCH_SZ);
                        }
                    }
                } else {
                    free(cur);
                }
#  else
                g_live--;
                int64_t cap = cur->cap;
                if (TAUT_LIKELY(taut_flat_pad_words(cur->tag) == 0 && cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP && g_freelist_len[cap] < TAUT_FREELIST_LIMIT)) {
                    *(TautObj**)cur = g_freelist[cap];
                    g_freelist[cap] = cur;
                    g_freelist_len[cap]++;
                } else {
                    free(cur);
                }
#  endif
#endif
            }
        }
        if (TAUT_LIKELY(wl->len == 0)) break;
        cur = taut_drop_wl_pop(wl);
    }
    taut_drop_wl_release_heap(wl);
    wl->draining = 0;
}

/* ===== Zero-Contention Immortal Freeze (`TAUT_RC_IMMORTAL = -3LL`) ===== */
#ifndef TAUT_RT_PURE_TAUT_CORE
#ifndef TAUT_NO_LIBC
#  ifdef TAUT_THREAD_SAFE
static pthread_mutex_t g_immortal_mu = PTHREAD_MUTEX_INITIALIZER;
#  endif
static int64_t* g_immortal_roots = NULL;
static size_t g_immortal_roots_len = 0;
static size_t g_immortal_roots_cap = 0;

static void taut_immortal_record_root(int64_t root) {
#  ifdef TAUT_THREAD_SAFE
    pthread_mutex_lock(&g_immortal_mu);
#  endif
    if (g_immortal_roots_len >= g_immortal_roots_cap) {
        size_t nc = g_immortal_roots_cap == 0 ? 16u : g_immortal_roots_cap * 2u;
        int64_t* nb = (int64_t*)realloc(g_immortal_roots, nc * sizeof(int64_t));
        if (nb) {
            g_immortal_roots = nb;
            g_immortal_roots_cap = nc;
        }
    }
    if (g_immortal_roots_len < g_immortal_roots_cap) {
        g_immortal_roots[g_immortal_roots_len++] = root;
    }
#  ifdef TAUT_THREAD_SAFE
    pthread_mutex_unlock(&g_immortal_mu);
#  endif
}
#endif

static inline void taut_freeze_wl_push(TautObj* inline_buf[TAUT_DROP_WL_INLINE], TautObj*** heap_buf, size_t* len, size_t* cap, TautObj* obj) {
    if (TAUT_LIKELY(*heap_buf == NULL && *len < TAUT_DROP_WL_INLINE)) {
        inline_buf[(*len)++] = obj;
        return;
    }
#if defined(TAUT_TARGET_FREESTANDING)
    (void)heap_buf; (void)cap; (void)obj;
#elif defined(TAUT_TARGET_WASM32)
    if (*heap_buf == NULL) {
        size_t nc = 256u;
        TautObj** nb = (TautObj**)wasm_big_alloc(nc * sizeof(TautObj*));
        TAUT_MEMCPY(nb, inline_buf, (*len) * sizeof(TautObj*));
        *heap_buf = nb;
        *cap = nc;
    } else if (*len >= *cap) {
        size_t old_bytes = (*cap) * sizeof(TautObj*);
        size_t nc = (*cap) * 2u;
        TautObj** nb = (TautObj**)wasm_big_alloc(nc * sizeof(TautObj*));
        TAUT_MEMCPY(nb, *heap_buf, old_bytes);
        wasm_big_free(*heap_buf, old_bytes);
        *heap_buf = nb;
        *cap = nc;
    }
    (*heap_buf)[(*len)++] = obj;
#else
    if (*heap_buf == NULL) {
        size_t nc = 256u;
        TautObj** nb = (TautObj**)malloc(nc * sizeof(TautObj*));
        if (!nb) abort();
        TAUT_MEMCPY(nb, inline_buf, (*len) * sizeof(TautObj*));
        *heap_buf = nb;
        *cap = nc;
    } else if (*len >= *cap) {
        size_t nc = (*cap) * 2u;
        TautObj** nb = (TautObj**)realloc(*heap_buf, nc * sizeof(TautObj*));
        if (!nb) abort();
        *heap_buf = nb;
        *cap = nc;
    }
    (*heap_buf)[(*len)++] = obj;
#endif
}

int64_t taut_rc_freeze_immortal(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    TautObj* root_obj = (TautObj*)(uintptr_t)ptr;
    TautObj* inline_buf[TAUT_DROP_WL_INLINE];
    TautObj** heap_buf = NULL;
    size_t len = 0;
    size_t cap = 0;
    int root_transitioned = 0;
    taut_freeze_wl_push(inline_buf, &heap_buf, &len, &cap, root_obj);
    while (len > 0) {
        len--;
        TautObj* cur = heap_buf ? heap_buf[len] : inline_buf[len];
        if (!cur) continue;
        int transitioned = 0;
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
        int64_t r = TAUT_ATOMIC_LOAD64(&cur->rc);
        while (r > 0) {
            if (TAUT_ATOMIC_CAS64_REL(&cur->rc, &r, TAUT_RC_IMMORTAL)) {
                transitioned = 1;
                break;
            }
        }
#else
        if (cur->rc > 0) {
            cur->rc = TAUT_RC_IMMORTAL;
            transitioned = 1;
        }
#endif
        if (!transitioned) continue;
        if (cur == root_obj) root_transitioned = 1;
#ifdef TAUT_JIT_RUNTIME
        TAUT_ATOMIC_SUB64(&g_live, 1);
        TAUT_ATOMIC_ADD64(&g_immortal_count, 1);
#elif defined(TAUT_TARGET_WASM32) || defined(TAUT_TARGET_FREESTANDING)
        g_live--;
        g_immortal_count++;
#elif defined(TAUT_THREAD_SAFE)
        TautMtCache* c = taut_mt_get_cache();
        c->live_delta--;
        TAUT_ATOMIC_ADD64(&g_immortal_count, 1);
#else
        g_live--;
        g_immortal_count++;
#endif
        uint64_t mask = cur->rc_mask;
        if (mask == UINT64_MAX) {
            for (int64_t i = 0; i < cur->len; i++) {
                if (cur->fields[i] != 0) {
                    taut_freeze_wl_push(inline_buf, &heap_buf, &len, &cap, (TautObj*)(uintptr_t)cur->fields[i]);
                }
            }
        } else if (mask == TAUT_RC_MASK_OVERFLOW) {
            const uint64_t* bm = (const uint64_t*)(uintptr_t)cur->fields[cur->len];
            if (bm) {
                for (int64_t i = 0; i < cur->len; i++) {
                    if (((bm[(size_t)i >> 6] >> ((size_t)i & 63u)) & 1ULL) && cur->fields[i] != 0) {
                        taut_freeze_wl_push(inline_buf, &heap_buf, &len, &cap, (TautObj*)(uintptr_t)cur->fields[i]);
                    }
                }
            }
        } else if (mask != 0) {
            int64_t n = cur->len < 64 ? cur->len : 64;
            for (int64_t i = 0; i < n; i++) {
                if ((mask & (1ULL << i)) && cur->fields[i] != 0) {
                    taut_freeze_wl_push(inline_buf, &heap_buf, &len, &cap, (TautObj*)(uintptr_t)cur->fields[i]);
                }
            }
        }
    }
    if (heap_buf != NULL) {
#if defined(TAUT_TARGET_WASM32)
        wasm_big_free(heap_buf, cap * sizeof(TautObj*));
#elif !defined(TAUT_TARGET_FREESTANDING)
        free(heap_buf);
#endif
    }
#ifndef TAUT_NO_LIBC
    if (root_transitioned) {
        taut_immortal_record_root(ptr);
    }
#else
    (void)root_transitioned;
#endif
    return ptr;
}

int64_t taut_rc_is_immortal(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    return TAUT_ATOMIC_LOAD64(&obj->rc) == TAUT_RC_IMMORTAL ? 1 : 0;
#else
    return obj->rc == TAUT_RC_IMMORTAL ? 1 : 0;
#endif
}

int64_t taut_rc_immortal_count(void) {
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    return TAUT_ATOMIC_LOAD64(&g_immortal_count);
#else
    return g_immortal_count;
#endif
}

/* ===== Unique Move-Out Slot Primitive (`taut_rc_take_slot`) for Zero-Copy Nested `inout` Projection ===== */
int64_t taut_rc_take_slot(int64_t parent, int64_t idx, int64_t ancestors_unique) {
    if (TAUT_UNLIKELY(parent == 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)parent;
    if (TAUT_UNLIKELY(idx < 0 || idx >= obj->len)) return 0;
    int64_t val = obj->fields[idx];
    if (!taut_rc_slot_is_rc(obj, idx)) {
        return val;
    }
    if (ancestors_unique != 0 && taut_rc_is_unique_abi(parent)) {
        obj->fields[idx] = 0;
        return val;
    }
    if (val != 0) {
        taut_rc_inc(val);
    }
    return val;
}
#endif /* !TAUT_RT_PURE_TAUT_CORE */

void taut_rc_free_obj(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
    taut_rc_free_slow((TautObj*)(uintptr_t)ptr);
}

#ifdef TAUT_RT_PURE_TAUT_CORE
extern void taut_rc_make_shared(int64_t ptr);
#  ifndef TAUT_THREAD_SAFE
extern void taut_rc_mark_shared(int64_t ptr);
#  endif
#else
/* Shared/atomic sentinel MUST be 0u (matching `taut_tls_owner_tid` invariant: 0x7FFFFFFFu = uninit, 1..N = thread tid, 0 = shared/atomic!) */
#define TAUT_SHARED_OWNER_TID 0u

void taut_rc_make_shared(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
#if !defined(TAUT_JIT_RUNTIME) && defined(TAUT_THREAD_SAFE)
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (r < 0 || ((uint32_t)((uint64_t)r >> 32)) == TAUT_SHARED_OWNER_TID) return;
    /* Atomically mark upper 32-bit owner_tid as TAUT_SHARED_OWNER_TID (never equals any thread's tid,
       even 0 on threads that haven't allocated yet) so ALL threads use atomic RMW on this object. */
    while (r > 0 && ((uint32_t)((uint64_t)r >> 32)) != TAUT_SHARED_OWNER_TID) {
        int64_t desired = ((int64_t)TAUT_SHARED_OWNER_TID << 32) | (int64_t)((uint32_t)r);
        if (TAUT_ATOMIC_CAS64_REL(&obj->rc, &r, desired)) {
            break;
        }
    }
#ifdef TAUT_RT_PURE_TAUT_CORE
    extern void taut_rc_make_shared_children_abi(int64_t ptr);
    taut_rc_make_shared_children_abi(ptr);
#else
    uint64_t mask = obj->rc_mask;
    if (mask == UINT64_MAX) {
        for (int64_t i = 0; i < obj->len; i++) {
            if (obj->fields[i] != 0) taut_rc_make_shared(obj->fields[i]);
        }
    } else if (mask == TAUT_RC_MASK_OVERFLOW) {
        const uint64_t* bm = (const uint64_t*)(uintptr_t)obj->fields[obj->len];
        if (bm) {
            for (int64_t i = 0; i < obj->len; i++) {
                if (((bm[(size_t)i >> 6] >> ((size_t)i & 63u)) & 1ULL) && obj->fields[i] != 0) {
                    taut_rc_make_shared(obj->fields[i]);
                }
            }
        }
    } else if (mask != 0) {
        int64_t n = obj->len < 64 ? obj->len : 64;
        for (int64_t i = 0; i < n; i++) {
            if ((mask & (1ULL << i)) && obj->fields[i] != 0) {
                taut_rc_make_shared(obj->fields[i]);
            }
        }
    }
#endif
#else
    (void)ptr;
#endif
}
#endif /* !TAUT_RT_PURE_TAUT_CORE */

void taut_rc_dec(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_LIKELY(TAUT_ATOMIC_LOAD64(&obj->rc) > 0)) {
        int64_t prev = TAUT_ATOMIC_FETCH_SUB64(&obj->rc, 1);
        if (prev == 1) {
            taut_rc_free_slow(obj);
        }
    }
#elif defined(TAUT_THREAD_SAFE)
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) {
        if (TAUT_LIKELY(((uint32_t)r) <= 1u)) {
            taut_rc_free_slow(obj);
        } else {
            TAUT_ATOMIC_STORE64_RLX(&obj->rc, r - 1);
        }
        return;
    }
    if (TAUT_LIKELY(r > 0)) {
        int64_t old = TAUT_ATOMIC_FETCH_SUB64(&obj->rc, 1);
        if (TAUT_UNLIKELY(((uint32_t)old) <= 1u)) {
            taut_rc_free_slow(obj);
        }
    }
#else
    if (TAUT_LIKELY(obj->rc > 0)) {
        if (TAUT_UNLIKELY(--obj->rc <= 0)) {
            taut_rc_free_slow(obj);
        }
    }
#endif
}

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_cstruct_alloc_aligned(int64_t byte_size, int64_t align);
int64_t taut_cstruct_data_ptr(int64_t obj);

TAUT_NOINLINE
static int64_t taut_rc_cow_clone_slow(TautObj* obj) {
    if (obj->tag == 26) {
        int64_t align = (int64_t)(((uint64_t)obj->fields[0] >> 32) & 0xFFFFFFFFULL);
        if (align < 16) align = 16;
        taut_cow_record_abi(obj->tag, obj->len, obj->len);
        int64_t fresh_i = taut_cstruct_alloc_aligned(obj->len, align);
        if (fresh_i != 0 && obj->len > 0) {
            int64_t dst_p = taut_cstruct_data_ptr(fresh_i);
            int64_t src_p = taut_cstruct_data_ptr((int64_t)(uintptr_t)obj);
            TAUT_MEMCPY((void*)(uintptr_t)dst_p, (const void*)(uintptr_t)src_p, (size_t)obj->len);
        }
        taut_rc_dec((int64_t)(uintptr_t)obj);
        return fresh_i;
    }
    int is_byte_payload = (obj->tag == 5 || obj->tag == 10 || obj->tag == 12 || obj->tag == 16);
    if (is_byte_payload) {
        taut_cow_record_abi(obj->tag, obj->len, obj->len);
        int64_t extra = obj->tag == 5 ? 1 : 0;
        int64_t words = taut_rt_core_bytes_words(obj->len, extra);
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, obj->len, words);
        if (obj->len > 0) TAUT_MEMCPY(fresh->fields, obj->fields, (size_t)obj->len);
        if (extra) ((uint8_t*)fresh->fields)[obj->len] = 0;
        taut_rc_dec((int64_t)(uintptr_t)obj);
        return (int64_t)(uintptr_t)fresh;
    }
    if (obj->tag == 17 || obj->tag == 18 || obj->tag == 19 || obj->tag == 20) {
        int64_t eb = taut_rt_core_flat_elem_bytes(obj->tag);
        int64_t pad = taut_flat_pad_words(obj->tag);
        int64_t total_bytes = obj->len * eb;
        taut_cow_record_abi(obj->tag, obj->len, total_bytes);
        int64_t words = taut_rt_core_bytes_words(total_bytes, 0);
        if (words < 2) words = 2;
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, obj->len, words);
        if (total_bytes > 0) TAUT_MEMCPY(fresh->fields + pad, obj->fields + pad, (size_t)total_bytes);
        taut_rc_dec((int64_t)(uintptr_t)obj);
        return (int64_t)(uintptr_t)fresh;
    }
    if (obj->tag == 21) {
        int64_t stride = obj->fields[0] > 0 ? obj->fields[0] : 8;
        int64_t data_bytes = obj->len > 0 ? obj->len * stride : 0;
        int64_t cap_bytes = obj->cap > 0 ? obj->cap * 8 : 0;
        int64_t copy_bytes = data_bytes < cap_bytes ? data_bytes : cap_bytes;
        int64_t words = (data_bytes + 7) / 8;
        if (words < obj->cap) words = obj->cap;
        if (words < 4) words = 4;
        taut_cow_record_abi(21, obj->len, copy_bytes);
        TautObj* fresh = taut_rc_alloc_raw(21, obj->len, words);
        fresh->fields[0] = stride;
        if (copy_bytes > 0) {
            TAUT_MEMCPY(fresh->fields + 3, obj->fields + 3, (size_t)copy_bytes);
        }
        taut_rc_dec((int64_t)(uintptr_t)obj);
        return (int64_t)(uintptr_t)fresh;
    }
    taut_cow_record_abi(obj->tag, obj->len, obj->len * 8);
    uint64_t mask = obj->rc_mask;
    int64_t cap = (mask == TAUT_RC_MASK_OVERFLOW) ? (obj->len + 1) : (obj->len < 1 ? 1 : obj->len);
    TautObj* fresh = taut_rc_alloc_raw(obj->tag, obj->len, cap);
    fresh->rc_mask = mask;
    TAUT_MEMCPY(fresh->fields, obj->fields, (size_t)obj->len * sizeof(int64_t));
    if (mask == TAUT_RC_MASK_OVERFLOW) {
        fresh->fields[obj->len] = obj->fields[obj->len];
        const uint64_t* bm = (const uint64_t*)(uintptr_t)obj->fields[obj->len];
        if (bm) {
            for (int64_t i = 0; i < obj->len; i++) {
                if (((bm[(size_t)i >> 6] >> ((size_t)i & 63u)) & 1ULL) && obj->fields[i] != 0) {
                    taut_rc_inc(obj->fields[i]);
                }
            }
        }
    } else if (mask == UINT64_MAX) {
        for (int64_t i = 0; i < obj->len; i++) {
            if (obj->fields[i] != 0) taut_rc_inc(obj->fields[i]);
        }
    } else if (mask != 0) {
        int64_t n = obj->len < 64 ? obj->len : 64;
        for (int64_t i = 0; i < n; i++) {
            if ((mask & (1ULL << i)) && obj->fields[i] != 0) {
                taut_rc_inc(obj->fields[i]);
            }
        }
    }
    if (obj->tag == 25) {
        taut_weak_retain_cb(fresh->fields[0]);
    }
    taut_rc_dec((int64_t)(uintptr_t)obj);
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_rc_cow_clone_slow_abi(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    return taut_rc_cow_clone_slow((TautObj*)(uintptr_t)ptr);
}
#else
extern int64_t taut_rc_cow_clone_slow_abi(int64_t ptr);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_rc_ensure_unique(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_LIKELY(taut_rc_is_unique_mt(obj))) {
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
        return ptr;
    }
#elif defined(TAUT_THREAD_SAFE)
    if (TAUT_LIKELY(taut_rc_is_unique_mt(obj))) {
        return ptr;
    }
#else
    if (TAUT_LIKELY(obj->rc == 1)) {
        return ptr;
    }
#endif
    return taut_rc_cow_clone_slow(obj);
}

int64_t taut_rc_drop_reuse(int64_t ptr, int64_t tag, int64_t len, int64_t rc_mask) {
    if (TAUT_LIKELY(ptr != 0)) {
        TautObj* obj = (TautObj*)(uintptr_t)ptr;
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
        int uniq = taut_rc_is_unique_mt(obj);
#else
        int uniq = (obj->rc == 1);
#endif
        if (TAUT_LIKELY(uniq && obj->cap >= len && obj->tag != 11 && obj->tag != 12 && obj->tag != 26 && obj->rc_mask != TAUT_RC_MASK_OVERFLOW)) {
            int64_t old_len = obj->len;
            for (int64_t i = 0; i < old_len; i++) {
                if (taut_rc_slot_is_rc(obj, i)) {
                    int64_t child = obj->fields[i];
                    obj->fields[i] = 0;
                    taut_rc_dec(child);
                }
            }
            obj->tag = tag;
            obj->len = len;
            obj->rc_mask = (uint64_t)rc_mask;
            for (int64_t i = 0; i < len; i++) {
                obj->fields[i] = 0;
            }
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
            TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
            g_reuse++;
#endif
            return ptr;
        }
        taut_rc_dec(ptr);
    }
    int64_t fresh = taut_rc_alloc(tag, len);
    taut_rc_set_rc_mask(fresh, rc_mask);
    return fresh;
}
#else
extern int64_t taut_rc_ensure_unique(int64_t ptr);
extern int64_t taut_rc_drop_reuse(int64_t ptr, int64_t tag, int64_t len, int64_t rc_mask);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_rc_get_field(int64_t ptr, int64_t idx) {
    if (TAUT_UNLIKELY(ptr == 0 || idx < 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (TAUT_UNLIKELY(idx >= obj->len)) return 0;
    return obj->fields[idx];
}

void taut_rc_set_field(int64_t ptr, int64_t idx, int64_t val) {
    if (TAUT_UNLIKELY(ptr == 0 || idx < 0)) return;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (TAUT_LIKELY(idx < obj->len)) {
        uint64_t mask = obj->rc_mask;
        if (TAUT_LIKELY(mask == 0)) {
            obj->fields[idx] = val;
            return;
        }
        int64_t old = obj->fields[idx];
        obj->fields[idx] = val;
        if (taut_rc_slot_is_rc(obj, idx) && old != 0) {
            taut_rc_dec(old);
        }
    }
}

void taut_rc_set_field_raw(int64_t ptr, int64_t idx, int64_t val) {
    if (ptr == 0 || idx < 0) return;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (idx < obj->len) {
        obj->fields[idx] = val;
    }
}

int64_t taut_rc_get_tag(int64_t ptr) {
    if (ptr == 0) return -1;
    return ((TautObj*)(uintptr_t)ptr)->tag;
}

int64_t taut_rc_get_len(int64_t ptr) {
    if (ptr == 0) return 0;
    return ((TautObj*)(uintptr_t)ptr)->len;
}

int64_t taut_text_new(int64_t data_ptr, int64_t byte_len) {
    int64_t blen = byte_len < 0 ? 0 : byte_len;
    int64_t words = (blen + 8) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(5, blen, words);
    if (blen > 0 && data_ptr != 0) {
        TAUT_MEMCPY((void*)obj->fields, (const void*)(uintptr_t)data_ptr, (size_t)blen);
    }
    ((uint8_t*)obj->fields)[blen] = 0;
    return (int64_t)(uintptr_t)obj;
}
#else
extern int64_t taut_rc_get_field(int64_t ptr, int64_t idx);
extern void taut_rc_set_field(int64_t ptr, int64_t idx, int64_t val);
extern void taut_rc_set_field_raw(int64_t ptr, int64_t idx, int64_t val);
extern int64_t taut_rc_get_tag(int64_t ptr);
extern int64_t taut_rc_get_len(int64_t ptr);
extern int64_t taut_text_new(int64_t data_ptr, int64_t byte_len);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
const char* taut_text_data_ptr(int64_t ptr) {
    if (ptr == 0) return "";
    return (const char*)((TautObj*)(uintptr_t)ptr)->fields;
}

int64_t taut_text_byte_len(int64_t ptr) {
    if (ptr == 0) return 0;
    return ((TautObj*)(uintptr_t)ptr)->len;
}

void* taut_obj_fields_ptr(int64_t ptr) {
    if (ptr == 0) return NULL;
    return (void*)((TautObj*)(uintptr_t)ptr)->fields;
}
#else
extern const char* taut_text_data_ptr(int64_t ptr);
extern int64_t taut_text_byte_len(int64_t ptr);
extern void* taut_obj_fields_ptr(int64_t ptr);
#endif

int64_t taut_rt_live_objects(void) {
    return taut_total_live();
}

#ifdef TAUT_RT_PURE_TAUT_CORE
void taut_rt_live_sub_abi(int64_t delta) {
#  ifdef TAUT_THREAD_SAFE
    taut_mt_get_cache()->live_delta -= delta;
#  else
    g_live -= delta;
#  endif
}
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_text_eq(int64_t a, int64_t b) {
    if (a == b) return 1;
    if (a == 0 || b == 0) return 0;
    TautObj* ha = (TautObj*)(uintptr_t)a;
    TautObj* hb = (TautObj*)(uintptr_t)b;
    if (ha->len != hb->len) return 0;
    return TAUT_MEMCMP((const void*)ha->fields, (const void*)hb->fields, (size_t)ha->len) == 0 ? 1 : 0;
}

int64_t taut_text_cmp(int64_t a, int64_t b) {
    if (a == b) return 0;
    if (a == 0) return -1;
    if (b == 0) return 1;
    TautObj* ha = (TautObj*)(uintptr_t)a;
    TautObj* hb = (TautObj*)(uintptr_t)b;
    int64_t la = ha->len;
    int64_t lb = hb->len;
    int64_t min_len = la < lb ? la : lb;
    if (min_len > 0) {
        int cmp = TAUT_MEMCMP((const void*)ha->fields, (const void*)hb->fields, (size_t)min_len);
        if (cmp < 0) return -1;
        if (cmp > 0) return 1;
    }
    if (la < lb) return -1;
    if (la > lb) return 1;
    return 0;
}
#else
extern int64_t taut_text_eq(int64_t a, int64_t b);
extern int64_t taut_text_cmp(int64_t a, int64_t b);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_rc_can_realloc_abi(int64_t ptr) {
#ifdef TAUT_NO_LIBC
    (void)ptr;
    return 0;
#else
    if (ptr == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#  ifdef TAUT_JIT_RUNTIME
    return (taut_rc_is_unique_mt(obj) && !TAUT_WEAK_HAS_ANY()) ? 1 : 0;
#  elif defined(TAUT_THREAD_SAFE)
    return (obj->rc > 0 && taut_rc_is_unique_mt(obj)) ? 1 : 0;
#  else
    return obj->rc == 1 ? 1 : 0;
#  endif
#endif
}

void taut_rc_stat_reuse_abi(void) {
#ifdef TAUT_THREAD_SAFE
    TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
    g_reuse++;
#endif
}

void taut_rc_stat_cow_abi(void) {
    taut_cow_record_abi(0, 0, 0);
}
#endif /* !TAUT_RT_PURE_TAUT_CORE */

#ifndef TAUT_RT_PURE_TAUT_CORE
void taut_rc_inc_n_abi(int64_t ptr, int64_t n) {
    if (ptr == 0 || n <= 0) return;
    TautObj* iv = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_ATOMIC_LOAD64(&iv->rc) > 0) TAUT_ATOMIC_ADD64(&iv->rc, n);
#elif defined(TAUT_THREAD_SAFE)
    int64_t ir = TAUT_ATOMIC_LOAD64_RLX(&iv->rc);
    if ((uint32_t)((uint64_t)ir >> 32) == taut_tls_owner_tid) {
        TAUT_ATOMIC_STORE64_RLX(&iv->rc, ir + n);
    } else if (ir > 0) {
        TAUT_ATOMIC_ADD64(&iv->rc, n);
    }
#else
    if (iv->rc > 0) iv->rc += n;
#endif
}

void taut_rt_abort_abi(void) {
#ifdef TAUT_NO_LIBC
    __builtin_trap();
#else
    abort();
#endif
}
#endif /* !TAUT_RT_PURE_TAUT_CORE */

#ifndef TAUT_NO_LIBC
int64_t taut_float_fmt_large_abi(int64_t bits, int64_t prec) {
    union { double d; uint64_t u; } u;
    u.u = (uint64_t)bits;
    int p = (int)(prec < 0 ? 0 : (prec > 12 ? 12 : prec));
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.*f", p, u.d);
    if (n < 0) n = 0;
    if (n >= (int)sizeof(buf)) n = (int)sizeof(buf) - 1;
    return taut_text_new((int64_t)(uintptr_t)buf, (int64_t)n);
}
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_list_push(int64_t ptr, int64_t val) {
    if (ptr == 0) {
        int64_t f = taut_rc_alloc(4, 1);
        taut_rc_set_field(f, 0, val);
        return f;
    }
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    int64_t old_len = obj->len;
    uint64_t mask = obj->rc_mask;
#ifdef TAUT_JIT_RUNTIME
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = (is_uniq && !TAUT_WEAK_HAS_ANY());
#elif defined(TAUT_THREAD_SAFE)
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = is_uniq;
#elif defined(TAUT_NO_LIBC)
    int shared = (obj->rc != 1);
#else
    int shared = (obj->rc != 1);
    int can_realloc = (obj->rc == 1);
#endif
    if (!shared && old_len < obj->cap) {
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
        obj->fields[old_len] = val;
        obj->len = old_len + 1;
        return ptr;
    }
    int64_t new_cap = (old_len >= obj->cap)
        ? taut_rt_core_next_list_cap(obj->cap, old_len + 1)
        : taut_rt_core_next_list_cap(0, (old_len + 4) > (old_len + 1) ? (old_len + 4) : (old_len + 1));
#ifndef TAUT_NO_LIBC
    if (can_realloc) {
        int64_t bytes = taut_rt_core_checked_alloc_bytes((int64_t)sizeof(TautObj), new_cap, (int64_t)sizeof(int64_t));
        if (bytes < 0) abort();
        TautObj* grown = (TautObj*)realloc(obj, (size_t)bytes);
        if (!grown) abort();
        grown->cap = new_cap;
        grown->fields[old_len] = val;
        grown->len = old_len + 1;
#  ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#  else
        g_reuse++;
#  endif
        return (int64_t)(uintptr_t)grown;
    }
#endif
    int64_t fp = taut_rc_alloc(4, new_cap);
    TautObj* fresh = (TautObj*)(uintptr_t)fp;
    fresh->len = old_len + 1;
    fresh->rc_mask = mask;
    for (int64_t i = 0; i < old_len; i++) {
        fresh->fields[i] = obj->fields[i];
        if (shared && mask == UINT64_MAX && obj->fields[i] != 0) {
            taut_rc_inc(obj->fields[i]);
        }
    }
    fresh->fields[old_len] = val;
    if (shared) {
        taut_cow_record_abi(4, old_len, old_len * 8);
    } else {
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
        obj->rc_mask = 0;
    }
    taut_rc_dec(ptr);
    return fp;
}

int64_t taut_list_f32_filled(int64_t len) {
    int64_t n = len < 0 ? 0 : len;
    int64_t total_bytes = n * 4;
    int64_t words = (total_bytes + 7) / 8;
    if (words < 2) words = 2;
    TautObj* fresh = taut_rc_alloc_raw(19, n, words);
    if (total_bytes > 0) {
        TAUT_MEMSET(fresh->fields, 0, (size_t)total_bytes);
    }
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_list_filled(int64_t len, int64_t init_val, int64_t elem_is_rc) {
    int64_t n = len < 0 ? 0 : len;
    int64_t cap = n < 1 ? 1 : n;
    TautObj* fresh = taut_rc_alloc_raw(4, n, cap);
    if (elem_is_rc != 0) {
        fresh->rc_mask = UINT64_MAX;
        if (init_val != 0 && n > 0) {
            TautObj* iv = (TautObj*)(uintptr_t)init_val;
#ifdef TAUT_JIT_RUNTIME
            if (TAUT_ATOMIC_LOAD64(&iv->rc) > 0) TAUT_ATOMIC_ADD64(&iv->rc, n);
#elif defined(TAUT_THREAD_SAFE)
            int64_t ir = TAUT_ATOMIC_LOAD64_RLX(&iv->rc);
            if ((uint32_t)((uint64_t)ir >> 32) == taut_tls_owner_tid) {
                TAUT_ATOMIC_STORE64_RLX(&iv->rc, ir + n);
            } else if (ir > 0) {
                TAUT_ATOMIC_ADD64(&iv->rc, n);
            }
#else
            if (iv->rc > 0) iv->rc += n;
#endif
        }
    }
    if (init_val == 0) {
        TAUT_MEMSET(fresh->fields, 0, (size_t)n * sizeof(int64_t));
    } else {
#if defined(__APPLE__) && !defined(TAUT_NO_LIBC)
        int64_t pat[2] = { init_val, init_val };
        memset_pattern16(fresh->fields, pat, (size_t)n * sizeof(int64_t));
#else
        int64_t i = 0;
        for (; i + 4 <= n; i += 4) {
            fresh->fields[i] = init_val;
            fresh->fields[i + 1] = init_val;
            fresh->fields[i + 2] = init_val;
            fresh->fields[i + 3] = init_val;
        }
        for (; i < n; i++) {
            fresh->fields[i] = init_val;
        }
#endif
    }
    return (int64_t)(uintptr_t)fresh;
}
#else
extern int64_t taut_list_push(int64_t ptr, int64_t val);
extern int64_t taut_list_f32_filled(int64_t len);
extern int64_t taut_list_filled(int64_t len, int64_t init_val, int64_t elem_is_rc);
#endif

#ifndef TAUT_SKIP_EXT_LIST
#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_flat_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr) {
    int64_t n = len < 0 ? 0 : len;
    int64_t stride = elem_bytes <= 0 ? 8 : elem_bytes;
    int64_t tag = (stride == 2) ? 20 : ((stride == 4) ? 19 : ((stride == 16) ? 17 : 18));
    int64_t pad = taut_flat_pad_words(tag);
    int64_t total_bytes = n * stride;
    int64_t words = (total_bytes + 7) / 8;
    if (words < 4) words = 4;
    TautObj* fresh = taut_rc_alloc_raw(tag, n, words);
    uint8_t* dst = (uint8_t*)(fresh->fields + pad);
    if (init_ptr == NULL) {
        if (total_bytes > 0) TAUT_MEMSET(dst, 0, (size_t)total_bytes);
    } else {
        for (int64_t i = 0; i < n; i++) {
            TAUT_MEMCPY(dst + (size_t)(i * stride), init_ptr, (size_t)stride);
        }
    }
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_flat_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr) {
    int64_t stride = elem_bytes <= 0 ? 8 : elem_bytes;
    int64_t tag = (stride == 2) ? 20 : ((stride == 4) ? 19 : ((stride == 16) ? 17 : 18));
    int64_t pad = taut_flat_pad_words(tag);
    if (ptr == 0) {
        return taut_flat_list_filled(1, stride, val_ptr);
    }
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (obj->tag != tag && obj->len == 0) {
        taut_rc_dec(ptr);
        return taut_flat_list_filled(1, stride, val_ptr);
    }
    int64_t old_len = obj->len;
    int64_t cap_elems = (obj->cap * 8) / stride;
#ifdef TAUT_JIT_RUNTIME
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = (is_uniq && !TAUT_WEAK_HAS_ANY());
#elif defined(TAUT_THREAD_SAFE)
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = (obj->rc > 0 && is_uniq);
#elif defined(TAUT_NO_LIBC)
    int shared = (obj->rc != 1);
#else
    int shared = (obj->rc != 1);
    int can_realloc = (obj->rc == 1);
#endif
    if (!shared && old_len < cap_elems) {
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
        if (val_ptr) TAUT_MEMCPY((uint8_t*)(obj->fields + pad) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
        obj->len = old_len + 1;
        return ptr;
    }
    int64_t new_elems = (old_len >= cap_elems) ? (cap_elems * 2) : (old_len + 4);
    if (new_elems < old_len + 1) new_elems = old_len + 1;
    if (new_elems < 4) new_elems = 4;
    int64_t new_words = (new_elems * stride + 7) / 8;
    if (new_words < 4) new_words = 4;
#ifndef TAUT_NO_LIBC
    if (can_realloc && pad == 0) {
        TautObj* grown = (TautObj*)realloc(obj, sizeof(TautObj) + (size_t)new_words * sizeof(int64_t));
        if (!grown) abort();
        grown->cap = new_words;
        if (val_ptr) TAUT_MEMCPY((uint8_t*)grown->fields + (size_t)(old_len * stride), val_ptr, (size_t)stride);
        grown->len = old_len + 1;
#  ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#  else
        g_reuse++;
#  endif
        return (int64_t)(uintptr_t)grown;
    }
#endif
    TautObj* fresh = taut_rc_alloc_raw(tag, old_len + 1, new_words);
    if (old_len > 0) {
        TAUT_MEMCPY(fresh->fields + pad, obj->fields + pad, (size_t)(old_len * stride));
    }
    if (val_ptr) TAUT_MEMCPY((uint8_t*)(fresh->fields + pad) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
    if (shared) {
        taut_cow_record_abi(tag, old_len, old_len * stride);
    } else {
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
    }
    taut_rc_dec(ptr);
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_flat_pod_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr) {
    int64_t n = len < 0 ? 0 : len;
    int64_t stride = elem_bytes <= 0 ? 8 : elem_bytes;
    int64_t total_bytes = n * stride;
    int64_t words = (total_bytes + 7) / 8;
    int64_t min_words = (4 * stride + 7) / 8;
    if (min_words < 4) min_words = 4;
    if (words < min_words) words = min_words;
    TautObj* fresh = taut_rc_alloc_raw(21, n, words);
    fresh->fields[0] = stride;
    uint8_t* dst = (uint8_t*)(fresh->fields + 3);
    if (init_ptr == NULL) {
        if (total_bytes > 0) TAUT_MEMSET(dst, 0, (size_t)total_bytes);
    } else {
        for (int64_t i = 0; i < n; i++) {
            TAUT_MEMCPY(dst + (size_t)(i * stride), init_ptr, (size_t)stride);
        }
    }
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_flat_pod_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr) {
    int64_t stride = elem_bytes <= 0 ? 8 : elem_bytes;
    if (ptr == 0) {
        return taut_flat_pod_list_filled(1, stride, val_ptr);
    }
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (obj->tag != 21 && obj->len == 0) {
        taut_rc_dec(ptr);
        return taut_flat_pod_list_filled(1, stride, val_ptr);
    }
    int64_t old_len = obj->len;
    int64_t cap_elems = (obj->cap * 8) / stride;
#ifdef TAUT_JIT_RUNTIME
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = (is_uniq && !TAUT_WEAK_HAS_ANY());
#elif defined(TAUT_THREAD_SAFE)
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = (obj->rc > 0 && is_uniq);
#elif defined(TAUT_NO_LIBC)
    int shared = (obj->rc != 1);
#else
    int shared = (obj->rc != 1);
    int can_realloc = (obj->rc == 1);
#endif
    if (!shared && old_len < cap_elems) {
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
        if (val_ptr) TAUT_MEMCPY((uint8_t*)(obj->fields + 3) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
        obj->len = old_len + 1;
        return ptr;
    }
    int64_t new_elems = (old_len >= cap_elems) ? (cap_elems * 2) : (old_len + 4);
    if (new_elems < old_len + 1) new_elems = old_len + 1;
    if (new_elems < 4) new_elems = 4;
    int64_t new_words = (new_elems * stride + 7) / 8;
    if (new_words < 4) new_words = 4;
#ifndef TAUT_NO_LIBC
    if (can_realloc) {
        TautObj* grown = (TautObj*)realloc(obj, sizeof(TautObj) + (size_t)(new_words + 3) * sizeof(int64_t));
        if (!grown) abort();
        grown->cap = new_words;
        if (val_ptr) TAUT_MEMCPY((uint8_t*)(grown->fields + 3) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
        grown->len = old_len + 1;
#  ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#  else
        g_reuse++;
#  endif
        return (int64_t)(uintptr_t)grown;
    }
#endif
    TautObj* fresh = taut_rc_alloc_raw(21, old_len + 1, new_words);
    fresh->fields[0] = stride;
    if (old_len > 0) {
        TAUT_MEMCPY(fresh->fields + 3, obj->fields + 3, (size_t)(old_len * stride));
    }
    if (val_ptr) TAUT_MEMCPY((uint8_t*)(fresh->fields + 3) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
    if (shared) {
        taut_cow_record_abi(21, old_len, old_len * stride);
    } else {
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
    }
    taut_rc_dec(ptr);
    return (int64_t)(uintptr_t)fresh;
}
#else
extern int64_t taut_flat_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr);
extern int64_t taut_flat_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr);
extern int64_t taut_flat_pod_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr);
extern int64_t taut_flat_pod_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_cstruct_alloc(int64_t byte_size) {
    int64_t bs = byte_size < 0 ? 0 : byte_size;
    int64_t words = (bs + 7) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(12, bs, words);
    TAUT_MEMSET(obj->fields, 0, (size_t)words * sizeof(int64_t));
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_cstruct_alloc_aligned(int64_t byte_size, int64_t align) {
    if (align <= 8) return taut_cstruct_alloc(byte_size);
    int64_t a = 16;
    int64_t cap_a = align > 4096 ? 4096 : align;
    while (a < cap_a) a <<= 1;
    int64_t bs = byte_size < 0 ? 0 : byte_size;
    int64_t words = (bs + a + 15) / 8;
    if (words < 2) words = 2;
    TautObj* obj = taut_rc_alloc_raw(26, bs, words);
    TAUT_MEMSET(obj->fields, 0, (size_t)words * sizeof(int64_t));
    uintptr_t fields_addr = (uintptr_t)obj + 40u;
    uintptr_t base = fields_addr + 8u;
    uintptr_t rem = base & ((uintptr_t)a - 1u);
    uint64_t pad = (uint64_t)(rem == 0u ? 8u : (8u + ((uintptr_t)a - rem)));
    obj->fields[0] = (int64_t)(pad | ((uint64_t)a << 32));
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_cstruct_data_ptr(int64_t obj) {
    if (obj == 0) return 0;
    TautObj* o = (TautObj*)(uintptr_t)obj;
    if (TAUT_UNLIKELY(o->tag == 26)) {
        uint64_t pad = (uint64_t)o->fields[0] & 0xFFFFFFFFULL;
        return (int64_t)((uintptr_t)o + 40u + (uintptr_t)pad);
    }
    return (int64_t)(uintptr_t)o->fields;
}
#else
extern int64_t taut_cstruct_alloc(int64_t byte_size);
extern int64_t taut_cstruct_alloc_aligned(int64_t byte_size, int64_t align);
extern int64_t taut_cstruct_data_ptr(int64_t obj);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_list_pop_shrink(int64_t ptr) {
    if (ptr == 0) return 0;
    int64_t uniq = taut_rc_ensure_unique(ptr);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (hdr->len > 0) {
        if (hdr->tag == 10 || hdr->tag >= 17) {
            hdr->len -= 1;
            return uniq;
        }
        int64_t last_idx = hdr->len - 1;
        int64_t old = hdr->fields[last_idx];
        hdr->fields[last_idx] = 0;
        hdr->len = last_idx;
        if (hdr->rc_mask == UINT64_MAX && old != 0) {
            taut_rc_dec(old);
        }
    }
    return uniq;
}

/* O(1) capacity-preserving Perceus list clear (unique: resets len=0 keeping cap; shared: allocates tiny empty list). */
int64_t taut_list_clear(int64_t ptr) {
    if (ptr == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    int is_uniq = taut_rc_is_unique_mt(obj);
#else
    int is_uniq = (obj->rc == 1);
#endif
    int is_flat = (obj->tag == 10 || obj->tag >= 17);
    if (!is_uniq) {
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, 0, is_flat ? 4 : 1);
        fresh->rc_mask = obj->rc_mask;
        if (obj->tag == 21) fresh->fields[0] = obj->fields[0];
        taut_cow_record_abi(obj->tag, obj->len, 0);
        taut_rc_dec(ptr);
        return (int64_t)(uintptr_t)fresh;
    }
    if (!is_flat && obj->rc_mask == UINT64_MAX) {
        int64_t n = obj->len;
        for (int64_t i = 0; i < n; i++) {
            int64_t old = obj->fields[i];
            obj->fields[i] = 0;
            if (old != 0) taut_rc_dec(old);
        }
    }
    obj->len = 0;
#ifdef TAUT_THREAD_SAFE
    TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
    g_reuse++;
#endif
    return ptr;
}

static int64_t taut_flat_elem_stride(const TautObj* obj) {
    if (obj->tag == 20) return 2;
    if (obj->tag == 19) return 4;
    if (obj->tag == 17) return 16;
    if (obj->tag == 18) return 32;
    if (obj->tag == 21) return obj->fields[0] > 0 ? obj->fields[0] : 8;
    return 8;
}

/* Single-grow bulk list concatenation (`dst = list_extend(dst, src)`).
 * Consumes `dst` (in-place when unique), borrows `src`, safe for self-extend (`dst == src`),
 * and always returns a unique (`rc == 1`) list handle. */
int64_t taut_list_extend(int64_t dst, int64_t src) {
    if (src == 0) return dst;
    TautObj* so = (TautObj*)(uintptr_t)src;
    int64_t slen = so->len;
    if (slen <= 0) return dst;

    int src_flat = (so->tag == 17 || so->tag == 18 || so->tag == 19 || so->tag == 20 || so->tag == 21);

    /* Fast clone when `dst` is null or empty with a different storage tag (e.g. empty `[]` extended with flat list). */
    if (dst == 0 || (((TautObj*)(uintptr_t)dst)->len == 0 && ((TautObj*)(uintptr_t)dst)->tag != so->tag)) {
        if (src_flat) {
            int64_t stride = taut_flat_elem_stride(so);
            int64_t pad = taut_flat_pad_words(so->tag);
            int64_t total_bytes = slen * stride;
            int64_t words = (total_bytes + 7) / 8;
            if (words < 4) words = 4;
            TautObj* fresh = taut_rc_alloc_raw(so->tag, slen, words);
            if (so->tag == 21) fresh->fields[0] = stride;
            TAUT_MEMCPY(fresh->fields + pad, so->fields + pad, (size_t)total_bytes);
            if (dst != 0) taut_rc_dec(dst);
            return (int64_t)(uintptr_t)fresh;
        }
        int64_t cap = slen < 4 ? 4 : slen;
        TautObj* fresh = taut_rc_alloc_raw(4, slen, cap);
        fresh->rc_mask = so->rc_mask;
        TAUT_MEMCPY(fresh->fields, so->fields, (size_t)slen * sizeof(int64_t));
        if (so->rc_mask == UINT64_MAX) {
            for (int64_t i = 0; i < slen; i++) {
                if (so->fields[i] != 0) taut_rc_inc(so->fields[i]);
            }
        }
        if (dst != 0) taut_rc_dec(dst);
        return (int64_t)(uintptr_t)fresh;
    }

    TautObj* obj = (TautObj*)(uintptr_t)dst;
    int64_t old_len = obj->len;
    int64_t new_len = old_len + slen;
#ifndef TAUT_NO_LIBC
    int self_extend = (dst == src);
#endif
#ifdef TAUT_JIT_RUNTIME
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = (is_uniq && !TAUT_WEAK_HAS_ANY());
#elif defined(TAUT_THREAD_SAFE)
    int is_uniq = taut_rc_is_unique_mt(obj);
    int shared = !is_uniq;
    int can_realloc = (obj->rc > 0 && is_uniq);
#elif defined(TAUT_NO_LIBC)
    int shared = (obj->rc != 1);
#else
    int shared = (obj->rc != 1);
    int can_realloc = (obj->rc == 1);
#endif

    if (src_flat) {
        int64_t stride = taut_flat_elem_stride(so);
        int64_t pad = taut_flat_pad_words(obj->tag);
        int64_t cap_elems = (obj->cap * 8) / stride;
        if (!shared && new_len <= cap_elems) {
            uint8_t* dptr = (uint8_t*)(obj->fields + pad);
            const uint8_t* sptr = (const uint8_t*)(so->fields + pad);
            TAUT_MEMCPY(dptr + (size_t)(old_len * stride), sptr, (size_t)(slen * stride));
            obj->len = new_len;
#ifdef TAUT_THREAD_SAFE
            TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
            g_reuse++;
#endif
            return dst;
        }
        int64_t new_elems = cap_elems * 2;
        if (new_elems < new_len) new_elems = new_len;
        if (new_elems < 4) new_elems = 4;
        int64_t new_words = (new_elems * stride + 7) / 8;
        if (new_words < 4) new_words = 4;
#ifndef TAUT_NO_LIBC
        if (can_realloc && obj->tag != 17 && obj->tag != 18) {
            TautObj* grown = (TautObj*)realloc(obj, sizeof(TautObj) + (size_t)(new_words + pad) * sizeof(int64_t));
            if (!grown) abort();
            grown->cap = new_words;
            const TautObj* src_obj = self_extend ? grown : so;
            uint8_t* dptr = (uint8_t*)(grown->fields + pad);
            const uint8_t* sptr = (const uint8_t*)(src_obj->fields + pad);
            TAUT_MEMCPY(dptr + (size_t)(old_len * stride), sptr, (size_t)(slen * stride));
            grown->len = new_len;
#  ifdef TAUT_THREAD_SAFE
            TAUT_ATOMIC_ADD64(&g_reuse, 1);
#  else
            g_reuse++;
#  endif
            return (int64_t)(uintptr_t)grown;
        }
#endif
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, new_len, new_words);
        if (obj->tag == 21) fresh->fields[0] = stride;
        uint8_t* dptr = (uint8_t*)(fresh->fields + pad);
        if (old_len > 0) {
            TAUT_MEMCPY(dptr, obj->fields + pad, (size_t)(old_len * stride));
        }
        TAUT_MEMCPY(dptr + (size_t)(old_len * stride), so->fields + pad, (size_t)(slen * stride));
        if (shared) {
            taut_cow_record_abi(obj->tag, old_len, old_len * stride);
        } else {
#ifdef TAUT_THREAD_SAFE
            TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
            g_reuse++;
#endif
        }
        taut_rc_dec(dst);
        return (int64_t)(uintptr_t)fresh;
    }

    /* Boxed List (`tag == 4`) */
    uint64_t mask = (obj->rc_mask == UINT64_MAX || so->rc_mask == UINT64_MAX) ? UINT64_MAX : 0ULL;
    if (!shared && new_len <= obj->cap) {
        obj->rc_mask = mask;
        for (int64_t i = 0; i < slen; i++) {
            int64_t v = so->fields[i];
            if (mask == UINT64_MAX && v != 0) taut_rc_inc(v);
            obj->fields[old_len + i] = v;
        }
        obj->len = new_len;
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
        return dst;
    }
    int64_t new_cap = taut_rt_core_next_list_cap(obj->cap, new_len);
#ifndef TAUT_NO_LIBC
    if (can_realloc) {
        int64_t bytes = taut_rt_core_checked_alloc_bytes((int64_t)sizeof(TautObj), new_cap, (int64_t)sizeof(int64_t));
        if (bytes < 0) abort();
        TautObj* grown = (TautObj*)realloc(obj, (size_t)bytes);
        if (!grown) abort();
        grown->cap = new_cap;
        grown->rc_mask = mask;
        const TautObj* src_obj = self_extend ? grown : so;
        for (int64_t i = 0; i < slen; i++) {
            int64_t v = src_obj->fields[i];
            if (mask == UINT64_MAX && v != 0) taut_rc_inc(v);
            grown->fields[old_len + i] = v;
        }
        grown->len = new_len;
#  ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#  else
        g_reuse++;
#  endif
        return (int64_t)(uintptr_t)grown;
    }
#endif
    int64_t fp = taut_rc_alloc(4, new_cap);
    TautObj* fresh = (TautObj*)(uintptr_t)fp;
    fresh->len = new_len;
    fresh->rc_mask = mask;
    for (int64_t i = 0; i < old_len; i++) {
        int64_t v = obj->fields[i];
        fresh->fields[i] = v;
        if (shared && mask == UINT64_MAX && v != 0) taut_rc_inc(v);
    }
    for (int64_t i = 0; i < slen; i++) {
        int64_t v = so->fields[i];
        fresh->fields[old_len + i] = v;
        if (mask == UINT64_MAX && v != 0) taut_rc_inc(v);
    }
    if (shared) {
        taut_cow_record_abi(4, old_len, old_len * 8);
    } else {
#ifdef TAUT_THREAD_SAFE
        TAUT_ATOMIC_ADD64(&g_reuse, 1);
#else
        g_reuse++;
#endif
        obj->rc_mask = 0;
    }
    taut_rc_dec(dst);
    return fp;
}

/* Clamped O(n) list sub-range copy (`xs[start..end]` / `list_slice(xs, start, end)`).
 * Borrows `ptr` and returns a fresh unique (`rc == 1`) list with matching storage tag (boxed, RC, or flat). */
int64_t taut_list_slice(int64_t ptr, int64_t start, int64_t end) {
    if (ptr == 0) return taut_rc_alloc(4, 0);
    TautObj* so = (TautObj*)(uintptr_t)ptr;
    int64_t len = so->len;
    int64_t st = start < 0 ? 0 : (start > len ? len : start);
    int64_t en = end < 0 ? 0 : (end > len ? len : end);
    int64_t slen = en > st ? (en - st) : 0;
    int src_flat = (so->tag == 17 || so->tag == 18 || so->tag == 19 || so->tag == 20 || so->tag == 21);
    if (src_flat) {
        int64_t stride = taut_flat_elem_stride(so);
        int64_t pad = taut_flat_pad_words(so->tag);
        int64_t total_bytes = slen * stride;
        int64_t words = (total_bytes + 7) / 8;
        if (words < 4) words = 4;
        TautObj* fresh = taut_rc_alloc_raw(so->tag, slen, words);
        if (so->tag == 21) fresh->fields[0] = stride;
        if (total_bytes > 0) {
            TAUT_MEMCPY(
                (uint8_t*)(fresh->fields + pad),
                (const uint8_t*)(so->fields + pad) + (size_t)(st * stride),
                (size_t)total_bytes
            );
        }
        return (int64_t)(uintptr_t)fresh;
    }
    int64_t cap = slen < 4 ? 4 : slen;
    TautObj* fresh = taut_rc_alloc_raw(4, slen, cap);
    fresh->rc_mask = so->rc_mask;
    if (slen > 0) {
        TAUT_MEMCPY(fresh->fields, so->fields + st, (size_t)slen * sizeof(int64_t));
        if (so->rc_mask == UINT64_MAX) {
            for (int64_t i = 0; i < slen; i++) {
                if (fresh->fields[i] != 0) taut_rc_inc(fresh->fields[i]);
            }
        }
    }
    return (int64_t)(uintptr_t)fresh;
}
#else
extern int64_t taut_list_pop_shrink(int64_t ptr);
extern int64_t taut_list_clear(int64_t ptr);
extern int64_t taut_list_extend(int64_t dst, int64_t src);
extern int64_t taut_list_slice(int64_t ptr, int64_t start, int64_t end);
#endif
#endif /* TAUT_SKIP_EXT_LIST */

/* ===== Cell & Stackless AsyncFrame Runtime (Shared JIT + AOT) ===== */
#if defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)
extern int64_t taut_sched_should_preempt(void);
extern void taut_sched_consume_poll_budget(void);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
void taut_async_on_suspend_abi(void) {
#ifdef TAUT_THREAD_SAFE
    TAUT_ATOMIC_ADD64(&g_suspends, 1);
#else
    g_suspends++;
#endif
}
#endif

void taut_async_on_poll_abi(void) {
#ifdef TAUT_THREAD_SAFE
    TAUT_ATOMIC_ADD64(&g_polls, 1);
#else
    g_polls++;
#endif
#if defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)
    taut_sched_consume_poll_budget();
#endif
}

#ifndef TAUT_SKIP_ASYNC

#ifndef TAUT_RT_PURE_TAUT_CORE
static int64_t taut_async_yield_poll(int64_t frame) {
    int64_t st = taut_rc_get_field(frame, 0);
    if (st == 0) {
        taut_rc_set_field(frame, 0, 1);
        taut_async_on_suspend_abi();
        return 0;
    } else {
        int64_t val = taut_rc_get_field(frame, 4);
        taut_rc_set_field(frame, 2, val);
        taut_rc_set_field(frame, 0, -1);
        return 1;
    }
}

int64_t taut_async_yield_poll_ptr_abi(void) {
    return (int64_t)(uintptr_t)&taut_async_yield_poll;
}

int64_t taut_async_frame_alloc(int64_t total_slots, int64_t poll_fn_ptr) {
    int64_t slots = total_slots < 4 ? 4 : total_slots;
    int64_t f = taut_rc_alloc(6, slots);
    taut_rc_set_field(f, 0, 0);
    taut_rc_set_field(f, 1, poll_fn_ptr);
    taut_rc_set_field(f, 2, 0);
    taut_rc_set_field(f, 3, 0);
    return f;
}

int64_t taut_async_frame_alloc_overflow(int64_t total_slots, int64_t poll_fn_ptr, int64_t bitmap_ptr) {
    int64_t slots = total_slots < 4 ? 4 : total_slots;
    int64_t f = taut_rc_alloc_overflow(6, slots, bitmap_ptr);
    taut_rc_set_field_raw(f, 0, 0);
    taut_rc_set_field_raw(f, 1, poll_fn_ptr);
    taut_rc_set_field_raw(f, 2, 0);
    taut_rc_set_field_raw(f, 3, 0);
    return f;
}

int64_t taut_async_yield_create(int64_t val) {
    int64_t f = taut_async_frame_alloc(5, (int64_t)(uintptr_t)&taut_async_yield_poll);
    taut_rc_set_field(f, 4, val);
    return f;
}

int64_t taut_async_poll_frame(int64_t frame) {
    if (frame == 0) return 1;
    taut_async_on_poll_abi();
    int64_t pp = taut_rc_get_field(frame, 1);
    if (pp == 0) return 1;
    int64_t (*poll_fn)(int64_t) = (int64_t (*)(int64_t))(uintptr_t)pp;
    return poll_fn(frame);
}
#else
extern int64_t taut_async_yield_poll(int64_t frame);
extern int64_t taut_async_yield_poll_ptr_abi(void);
extern int64_t taut_async_frame_alloc(int64_t total_slots, int64_t poll_fn_ptr);
extern int64_t taut_async_frame_alloc_overflow(int64_t total_slots, int64_t poll_fn_ptr, int64_t bitmap_ptr);
extern int64_t taut_async_yield_create(int64_t val);
extern int64_t taut_async_poll_frame(int64_t frame);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_cell_new(int64_t init_val, int64_t elem_is_rc) {
    int64_t obj = taut_rc_alloc(24, 1);
    TautObj* hdr = (TautObj*)(uintptr_t)obj;
    if (elem_is_rc != 0) {
        hdr->rc_mask = 1ULL;
        if (init_val != 0) taut_rc_inc(init_val);
    }
    hdr->fields[0] = init_val;
    return obj;
}

int64_t taut_cell_get(int64_t cell) {
    if (cell == 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)cell;
    int64_t v = hdr->fields[0];
    if ((hdr->rc_mask & 1ULL) && v != 0) taut_rc_inc(v);
    return v;
}

int64_t taut_cell_set(int64_t cell, int64_t val) {
    if (cell == 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)cell;
    int is_rc = (hdr->rc_mask & 1ULL) != 0;
    int64_t old = hdr->fields[0];
    if (is_rc && val != 0) taut_rc_inc(val);
    hdr->fields[0] = val;
    if (is_rc && old != 0) taut_rc_dec(old);
    return 0;
}
#else
extern int64_t taut_cell_new(int64_t init_val, int64_t elem_is_rc);
extern int64_t taut_cell_get(int64_t cell);
extern int64_t taut_cell_set(int64_t cell, int64_t val);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_async_take_result(int64_t frame) {
    if (frame == 0) return 0;
    int64_t res = taut_rc_get_field(frame, 2);
    taut_rc_set_field_raw(frame, 2, 0);
    return res;
}

int64_t taut_async_wait_hint(int64_t frame) {
    int64_t yield_ptr = (int64_t)(uintptr_t)&taut_async_yield_poll;
    int64_t cur = frame;
    for (int depth = 0; depth < 64 && cur != 0; depth++) {
        TautObj* obj = (TautObj*)(uintptr_t)cur;
        if (obj->tag != 6) return 0;
        if (obj->fields[1] == yield_ptr) {
            return obj->fields[4];
        }
        int64_t child = obj->fields[3];
        if (child == 0 || child == cur) return 0;
        cur = child;
    }
    return 0;
}
#else
extern int64_t taut_async_take_result(int64_t frame);
extern int64_t taut_async_wait_hint(int64_t frame);
#endif

#if defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)
extern int64_t taut_sched_block_on_pending_async(int64_t frame);
#endif

#if !defined(TAUT_RT_PURE_TAUT_SYNC)
int64_t taut_async_block_on(int64_t frame) {
    if (frame == 0) return 0;
#if defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)
    /* Fast path: poll inline first (up to 8 pure-yield steps with wait_hint==0) so
     * immediately-ready or pure-compute coroutines pay ZERO scheduler startup cost.
     * As soon as a coroutine parks on Timer/Socket/BlockingPool (hint != 0), delegate
     * ownership directly to the unified M:N Netpoller + BlockingPool (0% CPU wait!). */
    for (int spin = 0; spin < 8; spin++) {
        if (taut_async_poll_frame(frame) != 0) {
            int64_t res = taut_async_take_result(frame);
            taut_rc_dec(frame);
            return res;
        }
#  ifdef TAUT_JIT_RUNTIME
        if (taut_rt_has_host_error() != 0) {
            taut_rc_dec(frame);
            return 0;
        }
#  endif
        if (taut_async_wait_hint(frame) != 0) {
            return taut_sched_block_on_pending_async(frame);
        }
    }
    return taut_sched_block_on_pending_async(frame);
#else
    for (;;) {
        if (taut_async_poll_frame(frame) != 0) {
            int64_t res = taut_async_take_result(frame);
            taut_rc_dec(frame);
            return res;
        }
#  ifdef TAUT_JIT_RUNTIME
        if (taut_rt_has_host_error() != 0) {
            taut_rc_dec(frame);
            return 0;
        }
#  endif
#  if !defined(TAUT_NO_LIBC) && !defined(__wasm__) && !defined(TAUT_LLI_MODE) && !defined(_WIN32)
        if (taut_async_wait_hint(frame) != 0) {
            struct timespec ts;
            ts.tv_sec = 0;
            ts.tv_nsec = 1000000L; /* 1ms paced backoff in single-threaded non-sync builds */
            nanosleep(&ts, NULL);
        }
#  endif
    }
#endif
}
#endif /* !TAUT_RT_PURE_TAUT_SYNC */
#else
#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_async_yield_poll_ptr_abi(void) { return 0; }
#endif
#endif /* TAUT_SKIP_ASYNC */

/* Global preemption hint flag (written by M:N sysmon / Coop Poll Budget;
 * remains 0 in single-threaded, freestanding, and Wasm32 builds so loop
 * back-edges cost a single relaxed load + not-taken branch with zero sync bloat). */
volatile uint32_t taut_preempt_flag = 0;

#if defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)
void taut_sched_enter_blocking(void);
void taut_sched_exit_blocking(void);
#  ifndef TAUT_ENTER_BLOCKING
#    define TAUT_ENTER_BLOCKING() taut_sched_enter_blocking()
#    define TAUT_EXIT_BLOCKING()  taut_sched_exit_blocking()
#  endif
#else
int64_t taut_async_should_preempt(void) { return 0; }
#  ifndef TAUT_NO_LIBC
void taut_sched_enter_blocking(void) {}
void taut_sched_exit_blocking(void) {}
#  endif
#  ifndef TAUT_ENTER_BLOCKING
#    define TAUT_ENTER_BLOCKING() ((void)0)
#    define TAUT_EXIT_BLOCKING()  ((void)0)
#  endif
#endif

/* Safe host CLI argv capture (`DEF-85`) & constant-time optimizer barrier (`DEF-86a`). */
static int g_taut_saved_argc = 0;
static char** g_taut_saved_argv = NULL;

void taut_rt_set_args(int argc, char** argv) {
    g_taut_saved_argc = (argc > 0 && argv != NULL) ? argc : 0;
    g_taut_saved_argv = (argc > 0 && argv != NULL) ? argv : NULL;
}

int64_t taut_ct_barrier_int(int64_t x) {
    volatile int64_t v = x;
    return v;
}

#ifdef TAUT_INCLUDE_PORTABLE_CORE
#  include "taut_portable_core.c"
#endif

#ifdef TAUT_INCLUDE_SYSTEMS_CORE
#  include "taut_systems_core.c"
#endif

#ifdef TAUT_INCLUDE_OS
#  include "taut_os.c"
#endif

#ifdef TAUT_INCLUDE_SYNC
#  include "taut_sync.c"
#endif

#ifdef TAUT_INCLUDE_NET
#  include "taut_net.c"
#endif

#ifdef TAUT_INCLUDE_SIMD
#  include "taut_simd_rt.c"
#endif

#ifdef TAUT_INCLUDE_HTTP
#  include "taut_http.c"
#endif

#ifdef TAUT_INCLUDE_COV
#  include "taut_cov.c"
#endif
