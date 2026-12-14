/* ===== Taut Unified Perceus RC Core Runtime (C11) =====
 * Single source of truth shared by ALL four Taut execution targets:
 *   1. Cranelift JIT (`crates/taut-rt/build.rs`, -DTAUT_JIT_RUNTIME -DTAUT_THREAD_SAFE)
 *   2. Native LLVM AOT (`crates/taut-llvm`, ST or -DTAUT_THREAD_SAFE)
 *   3. Standalone Wasm32 (`taut_wasm32_rt.c`, -DTAUT_TARGET_WASM32, zero-libc)
 *   4. Bare-Metal Freestanding (`taut_freestanding_rt.c`, -DTAUT_TARGET_FREESTANDING, zero-libc)
 *
 * Guarantees bit-identical 40-byte `TautObj` header ABI, `TAUT_RC_MASK_OVERFLOW`,
 * COW cloning, weak references, Text, List, Flat SIMD/POD Lists, Cell, and AsyncFrame semantics.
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

#if defined(TAUT_TARGET_WASM32) || defined(TAUT_TARGET_FREESTANDING)
#  ifdef TAUT_TARGET_WASM32
#    define TAUT_MEMFN_QUAL
#    define TAUT_MEMCPY memcpy
#    define TAUT_MEMSET memset
#    define TAUT_MEMCMP memcmp
#  else
#    define TAUT_MEMFN_QUAL static inline
#    define TAUT_MEMCPY taut_fs_memcpy
#    define TAUT_MEMSET taut_fs_memset
#    define TAUT_MEMCMP taut_fs_memcmp
#  endif
TAUT_MEMFN_QUAL void* TAUT_MEMCPY(void* dst, const void* src, size_t n) {
    uint8_t* d = (uint8_t*)dst; const uint8_t* s = (const uint8_t*)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}
TAUT_MEMFN_QUAL void* TAUT_MEMSET(void* dst, int v, size_t n) {
    uint8_t* d = (uint8_t*)dst; uint8_t b = (uint8_t)v;
    for (size_t i = 0; i < n; i++) d[i] = b;
    return dst;
}
TAUT_MEMFN_QUAL int TAUT_MEMCMP(const void* a, const void* b, size_t n) {
    const uint8_t *pa = (const uint8_t*)a, *pb = (const uint8_t*)b;
    for (size_t i = 0; i < n; i++) if (pa[i] != pb[i]) return (int)pa[i] - (int)pb[i];
    return 0;
}
#else
#  define TAUT_MEMCPY memcpy
#  define TAUT_MEMSET memset
#  define TAUT_MEMCMP memcmp
#endif

#if defined(_MSC_VER)
#  pragma warning(disable: 4200)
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
    long long old = (long long)*exp, prev = _InterlockedCompareExchange64((volatile long long*)p, (long long)des, old);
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
    for (;;) { long long prev = _InterlockedCompareExchange64(p, v, old); if (prev == old) return old; old = prev; }
}
static __inline long long taut_msvc_x86_xadd64(volatile long long* p, long long d) {
    long long old = _InterlockedCompareExchange64(p, 0, 0);
    for (;;) { long long prev = _InterlockedCompareExchange64(p, old + d, old); if (prev == old) return old; old = prev; }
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
    TautWinThrArg* a = (TautWinThrArg*)p; void* (*fn)(void*) = a->fn; void* arg = a->arg;
    free(a); (void)fn(arg); return 0;
}
static inline int pthread_create(pthread_t* th, const void* attr, void* (*fn)(void*), void* arg) {
    (void)attr; TautWinThrArg* a = (TautWinThrArg*)malloc(sizeof(TautWinThrArg));
    if (!a) return -1;
    a->fn = fn; a->arg = arg;
    *th = CreateThread(NULL, 0, taut_win_thr_entry, a, 0, NULL);
    if (!*th) { free(a); return -1; }
    return 0;
}
static inline int pthread_join(pthread_t th, void** ret) { (void)ret; if (th) { WaitForSingleObject(th, INFINITE); CloseHandle(th); } return 0; }
static inline int pthread_detach(pthread_t th) { if (th) CloseHandle(th); return 0; }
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
    (void)o; (void)ctx; void (*fn)(void) = (void (*)(void))param; if (fn) fn(); return TRUE;
}
static inline int pthread_once(pthread_once_t* once, void (*fn)(void)) { return InitOnceExecuteOnce(once, taut_win_once_trampoline, (PVOID)(uintptr_t)fn, NULL) ? 0 : -1; }
#      if defined(_WIN64)
static inline int pthread_key_create(pthread_key_t* k, void (*dtor)(void*)) { DWORD id = FlsAlloc((PFLS_CALLBACK_FUNCTION)(uintptr_t)dtor); if (id == FLS_OUT_OF_INDEXES) return -1; k->idx = id; return 0; }
static inline void* pthread_getspecific(pthread_key_t k) { return FlsGetValue(k.idx); }
static inline int pthread_setspecific(pthread_key_t k, const void* val) { return FlsSetValue(k.idx, (PVOID)(uintptr_t)val) ? 0 : -1; }
#      else
static inline int pthread_key_create(pthread_key_t* k, void (*dtor)(void*)) { (void)dtor; DWORD id = TlsAlloc(); if (id == TLS_OUT_OF_INDEXES) return -1; k->idx = id; return 0; }
static inline void* pthread_getspecific(pthread_key_t k) { return TlsGetValue(k.idx); }
static inline int pthread_setspecific(pthread_key_t k, const void* val) { return TlsSetValue(k.idx, (LPVOID)(uintptr_t)val) ? 0 : -1; }
#      endif
static inline int sched_yield(void) { SwitchToThread(); return 0; }
#    endif
#  else
#    include <pthread.h>
#  endif
#endif

#if defined(_WIN32) && !defined(_MSC_VER) && !defined(TAUT_JIT_RUNTIME) && !defined(TAUT_NO_LIBC)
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

#define TAUT_FOR_EACH_RC_CHILD(OBJ_, CH_VAR_, BODY_) do { \
    const TautObj* tn_o_ = (OBJ_); \
    uint64_t tn_m_ = tn_o_->rc_mask; \
    if (tn_m_ == UINT64_MAX) { \
        for (int64_t tn_i_ = 0; tn_i_ < tn_o_->len; tn_i_++) { \
            int64_t CH_VAR_ = tn_o_->fields[tn_i_]; \
            if (CH_VAR_ != 0) { BODY_; } \
        } \
    } else if (tn_m_ == TAUT_RC_MASK_OVERFLOW) { \
        const uint64_t* tn_bm_ = (const uint64_t*)(uintptr_t)tn_o_->fields[tn_o_->len]; \
        if (tn_bm_) { \
            for (int64_t tn_i_ = 0; tn_i_ < tn_o_->len; tn_i_++) { \
                if (((tn_bm_[(size_t)tn_i_ >> 6] >> ((size_t)tn_i_ & 63u)) & 1ULL) && tn_o_->fields[tn_i_] != 0) { \
                    int64_t CH_VAR_ = tn_o_->fields[tn_i_]; \
                    BODY_; \
                } \
            } \
        } \
    } else if (tn_m_ != 0) { \
        int64_t tn_n_ = tn_o_->len < 64 ? tn_o_->len : 64; \
        for (int64_t tn_i_ = 0; tn_i_ < tn_n_; tn_i_++) { \
            if ((tn_m_ & (1ULL << tn_i_)) && tn_o_->fields[tn_i_] != 0) { \
                int64_t CH_VAR_ = tn_o_->fields[tn_i_]; \
                BODY_; \
            } \
        } \
    } \
} while (0)

#ifndef TAUT_RT_PURE_TAUT_CORE
static inline int taut_rc_slot_is_rc(const TautObj* obj, int64_t idx) {
    uint64_t mask = obj->rc_mask;
    if (TAUT_LIKELY(mask == 0)) return 0;
    if (mask == UINT64_MAX) return 1;
    if (TAUT_UNLIKELY(mask == TAUT_RC_MASK_OVERFLOW)) {
        const uint64_t* bm = (const uint64_t*)(uintptr_t)obj->fields[obj->len];
        return bm && (((bm[(size_t)idx >> 6] >> ((size_t)idx & 63u)) & 1ULL) != 0);
    }
    return idx < 64 && ((mask & (1ULL << idx)) != 0);
}
#endif

static int64_t g_live = 0, g_allocs = 0, g_reuse = 0, g_polls = 0;
#ifndef TAUT_RT_PURE_TAUT_CORE
static int64_t g_cow = 0, g_immortal_count = 0, g_suspends = 0;
#else
extern int64_t taut_cow_count(void);
extern int64_t taut_async_suspends_count(void);
#  define g_cow (taut_cow_count())
#  define g_suspends (taut_async_suspends_count())
#endif

#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
#  define TAUT_INC_REUSE() ((void)TAUT_ATOMIC_ADD64(&g_reuse, 1))
#else
#  define TAUT_INC_REUSE() ((void)(g_reuse++))
#endif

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
    size_t len, cap;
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
    if (g_no_cow_depth >= 0 && g_no_cow_depth < TAUT_NO_COW_MAX_DEPTH)
        g_no_cow_stack[g_no_cow_depth] = (const char*)(uintptr_t)fn_name_cstr;
    g_no_cow_depth++;
}
void taut_no_cow_exit(void) { if (g_no_cow_depth > 0) g_no_cow_depth--; }

#ifndef TAUT_NO_LIBC
static volatile int64_t g_trace_cow_threshold = -1;
static TAUT_NOINLINE int64_t taut_trace_cow_init_slow(void) {
    const char* env = getenv("TAUT_TRACE_COW");
    int64_t thr = 0;
    if (env && env[0] != '\0' && !(env[0] == '0' && env[1] == '\0')) {
        long long v = strtoll(env, NULL, 10);
        thr = v > 0 ? (int64_t)v : 1;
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
        (void)fn; (void)tag; (void)len; (void)bytes; (void)cow_num; __builtin_trap();
#else
        fprintf(stderr, "[taut:no_cow] Copy-on-Write clone inside @mem.no_cow function '%s' (tag=%lld, len=%lld, bytes=%lld)\n",
                fn, (long long)tag, (long long)len, (long long)bytes);
        fflush(stderr); abort();
#endif
    }
#ifndef TAUT_NO_LIBC
#  if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    int64_t thr = TAUT_ATOMIC_LOAD64_RLX(&g_trace_cow_threshold);
#  else
    int64_t thr = g_trace_cow_threshold;
#  endif
    if (TAUT_UNLIKELY(thr < 0)) thr = taut_trace_cow_init_slow();
    if (TAUT_UNLIKELY(thr > 0 && (thr == 1 || bytes >= thr)))
        fprintf(stderr, "[taut:cow] #%lld tag=%lld len=%lld bytes=%lld\n", (long long)cow_num, (long long)tag, (long long)len, (long long)bytes);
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
#endif

static inline int64_t taut_flat_pad_words(int64_t tag) { return (tag == 17 || tag == 18 || tag == 21) ? 3 : 0; }
static inline int taut_flat_needs_aligned64(int64_t tag) { return (tag == 17 || tag == 18); }

#ifndef TAUT_NO_LIBC
static inline void* taut_alloc_bytes_aligned64(size_t n) {
    if (n == 0) n = 64;
#if defined(_WIN32)
    void* p = malloc(n); if (!p) abort(); return p;
#elif !defined(__APPLE__) && !defined(__ANDROID__) && defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
    void* p = aligned_alloc(64u, (n + 63u) & ~(size_t)63u); if (!p) abort(); return p;
#else
    void* p = NULL; if (posix_memalign(&p, 64, n) != 0 || !p) abort(); return p;
#endif
}
#endif

/* ===== Allocator & Ownership Mode ===== */
#ifdef TAUT_JIT_RUNTIME
#ifdef _MSC_VER
__declspec(thread) uint32_t taut_tls_owner_tid = 0x7FFFFFFFu;
#else
__thread uint32_t taut_tls_owner_tid = 0x7FFFFFFFu;
#endif
extern int64_t taut_jit_lookup_drop(int64_t tag, int64_t* out_is_inout);
extern int64_t taut_rt_has_host_error(void);
#ifdef TAUT_INCLUDE_SYNC
void taut_drop_mutex_handle(int64_t raw);
void taut_drop_channel_handle(int64_t raw, int is_rc);
#endif
static inline int64_t taut_total_live(void) { return TAUT_ATOMIC_LOAD64(&g_live); }
static inline int taut_rc_is_unique_mt(TautObj* obj) { return TAUT_ATOMIC_LOAD64(&obj->rc) == 1; }
void taut_perceus_reset_stats(void) {
    TAUT_ATOMIC_STORE64(&g_live, 0); TAUT_ATOMIC_STORE64(&g_allocs, 0); TAUT_ATOMIC_STORE64(&g_reuse, 0);
    TAUT_ATOMIC_STORE64(&g_cow, 0); TAUT_ATOMIC_STORE64(&g_polls, 0); TAUT_ATOMIC_STORE64(&g_suspends, 0);
}
void taut_perceus_snapshot_stats(int64_t out[6]) {
    out[0] = TAUT_ATOMIC_LOAD64(&g_live); out[1] = TAUT_ATOMIC_LOAD64(&g_allocs); out[2] = TAUT_ATOMIC_LOAD64(&g_reuse);
    out[3] = TAUT_ATOMIC_LOAD64(&g_cow); out[4] = TAUT_ATOMIC_LOAD64(&g_polls); out[5] = TAUT_ATOMIC_LOAD64(&g_suspends);
}
static inline TautObj* taut_rc_alloc_raw(int64_t tag, int64_t lu, int64_t cap) {
    int64_t pad = taut_flat_pad_words(tag);
    size_t nbytes = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
    TautObj* obj = (TautObj*)(taut_flat_needs_aligned64(tag) ? taut_alloc_bytes_aligned64(nbytes) : malloc(nbytes));
    if (!obj) abort();
    obj->rc = 1; obj->tag = tag; obj->len = lu; obj->cap = cap; obj->rc_mask = 0;
    TAUT_ATOMIC_ADD64(&g_live, 1); TAUT_ATOMIC_ADD64(&g_allocs, 1);
    return obj;
}
void taut_rc_mark_shared(int64_t ptr) { (void)ptr; }
static TAUT_TLS int64_t g_jit_scope_depth = 0, g_jit_scope_paused = 0;
int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    if (g_jit_scope_depth >= 64) return -2;
    int64_t idx = g_jit_scope_depth; g_jit_scope_paused = idx + 1; g_jit_scope_depth = 0; return idx;
}
void taut_alloc_scope_commit(void) { if (g_jit_scope_paused > 0) { g_jit_scope_depth = g_jit_scope_paused; g_jit_scope_paused = 0; } }
void taut_alloc_scope_exit(int64_t mark) { (void)mark; if (g_jit_scope_depth > 0) g_jit_scope_depth--; }
int64_t taut_alloc_scope_used(void) { return 0; }
int64_t taut_alloc_scope_active(void) { return g_jit_scope_depth > 0 ? 1 : 0; }

#elif defined(TAUT_TARGET_WASM32)
extern unsigned char __heap_base;
static uintptr_t g_heap_ptr = 0, g_heap_end = 0;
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
        size_t pages = ((g_heap_ptr + aligned - g_heap_end) + 65535u) / 65536u;
        if (pages < 4u) pages = 4u;
        if (__builtin_wasm_memory_grow(0, pages) < 0) __builtin_trap();
        g_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
    void* p = (void*)g_heap_ptr; g_heap_ptr += aligned; return p;
}
#define TAUT_FL_MAX 16
#define TAUT_BIG_FL_MIN 7
#define TAUT_BIG_FL_MAX 28
static TautObj* g_fl[TAUT_FL_MAX + 1] = {0};
static TautObj* g_big_fl[TAUT_BIG_FL_MAX + 1] = {0};
static inline int wasm_big_bucket(size_t bytes) {
    int b = TAUT_BIG_FL_MIN; size_t sz = (size_t)1u << TAUT_BIG_FL_MIN;
    while (sz < bytes && b < TAUT_BIG_FL_MAX) { sz <<= 1; b++; }
    return b;
}
static void* wasm_big_alloc(size_t need) {
    if (need <= ((size_t)1u << TAUT_BIG_FL_MAX)) {
        int b = wasm_big_bucket(need);
        if (g_big_fl[b]) { void* p = g_big_fl[b]; g_big_fl[b] = *(TautObj**)p; return p; }
        return wasm_alloc((size_t)1u << b);
    }
    return wasm_alloc(need);
}
static void wasm_big_free(void* p, size_t need) {
    if (!p || need > ((size_t)1u << TAUT_BIG_FL_MAX)) return;
    int b = wasm_big_bucket(need); *(TautObj**)p = g_big_fl[b]; g_big_fl[b] = (TautObj*)p;
}
static int g_arena_depth = 0, g_wasm_scope_paused = 0;
static uintptr_t g_arena_marks[32];
int64_t taut_arena_enter(void) {
    wasm_heap_init(); int idx = g_arena_depth;
    if (idx < 32) g_arena_marks[idx] = g_heap_ptr;
    g_arena_depth++; return (int64_t)idx;
}
void taut_arena_exit(int64_t mark) {
    if (g_arena_depth <= 0) return;
    g_arena_depth--;
    if (mark >= 0 && mark < 32) g_heap_ptr = g_arena_marks[(int)mark];
}
int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    if (g_arena_depth >= 32) return -2;
    int idx = g_arena_depth; g_wasm_scope_paused = idx + 1; g_arena_depth = 0; return (int64_t)idx;
}
void taut_alloc_scope_commit(void) {
    if (g_wasm_scope_paused > 0) {
        wasm_heap_init(); int idx = g_wasm_scope_paused - 1;
        if (idx >= 0 && idx < 32) g_arena_marks[idx] = g_heap_ptr;
        g_arena_depth = g_wasm_scope_paused; g_wasm_scope_paused = 0;
    }
}
void taut_alloc_scope_exit(int64_t mark) { taut_arena_exit(mark); }
int64_t taut_alloc_scope_used(void) {
    if (g_arena_depth <= 0 || g_arena_depth > 32) return 0;
    uintptr_t b = g_arena_marks[g_arena_depth - 1];
    return g_heap_ptr > b ? (int64_t)(g_heap_ptr - b) : 0;
}
int64_t taut_alloc_scope_active(void) { return g_arena_depth > 0 ? 1 : 0; }
static inline int64_t taut_total_live(void) { return g_live; }
static inline int64_t taut_total_allocs(void) { return g_allocs; }
void taut_rc_mark_shared(int64_t ptr) { (void)ptr; }
static inline TautObj* taut_rc_alloc_raw(int64_t tag, int64_t lu, int64_t cap) {
    TautObj* obj; int64_t pad = taut_flat_pad_words(tag);
    if (g_arena_depth > 0) {
        obj = (TautObj*)wasm_alloc(sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t));
        obj->rc = -2; obj->tag = tag; obj->len = lu; obj->cap = cap; obj->rc_mask = 0; return obj;
    }
    if (pad == 0 && cap >= 1 && cap <= TAUT_FL_MAX) {
        if (g_fl[cap]) { obj = g_fl[cap]; g_fl[cap] = *(TautObj**)obj; }
        else obj = (TautObj*)wasm_alloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t));
    } else obj = (TautObj*)wasm_big_alloc(sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t));
    obj->rc = 1; obj->tag = tag; obj->len = lu; obj->cap = cap; obj->rc_mask = 0;
    g_live++; g_allocs++; return obj;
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
    if (g_tn_heap_off + aligned > sizeof(g_tn_static_heap)) for (;;) {}
    void* p = &g_tn_static_heap[g_tn_heap_off]; g_tn_heap_off += aligned; return p;
}
int64_t taut_arena_enter(void) { return (int64_t)g_tn_heap_off; }
void taut_arena_exit(int64_t mark) { if (mark >= 0 && (size_t)mark <= g_tn_heap_off) g_tn_heap_off = (size_t)mark; }
static int64_t g_fs_scope_depth = 0, g_fs_scope_paused = 0;
static size_t g_fs_scope_marks[16];
int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    if (g_fs_scope_depth >= 16) return -2;
    int64_t idx = g_fs_scope_depth; g_fs_scope_paused = idx + 1; g_fs_scope_depth = 0; return idx;
}
void taut_alloc_scope_commit(void) {
    if (g_fs_scope_paused > 0) {
        int idx = (int)(g_fs_scope_paused - 1);
        if (idx >= 0 && idx < 16) g_fs_scope_marks[idx] = g_tn_heap_off;
        g_fs_scope_depth = g_fs_scope_paused; g_fs_scope_paused = 0;
    }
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
    TautObj* obj = (TautObj*)tn_fs_alloc(sizeof(TautObj) + (size_t)(cap + taut_flat_pad_words(tag)) * sizeof(int64_t));
    obj->rc = 1; obj->tag = tag; obj->len = lu; obj->cap = cap; obj->rc_mask = 0;
    g_live++; g_allocs++; return obj;
}

#else /* Hosted LLVM AOT */

/* Portable ASan detection (DEF-136: split #if for GCC + Clang compatibility). */
#if defined(__SANITIZE_ADDRESS__)
#  define TAUT_ASAN_ACTIVE 1
#elif defined(__has_feature)
#  if __has_feature(address_sanitizer)
#    define TAUT_ASAN_ACTIVE 1
#  endif
#endif
#ifdef TAUT_ASAN_ACTIVE
/* Under ASan, bypass the Perceus freelist so every freed TautObj immediately enters
 * ASan's quarantine and any heap-use-after-free is trapped deterministically. */
#  define TAUT_FREELIST_MAX_CAP 0
#  define TAUT_FREELIST_LIMIT 0
#else
#  define TAUT_FREELIST_MAX_CAP 16
#  define TAUT_FREELIST_LIMIT 512
#endif

#define TAUT_ARENA_SLAB_SIZE 65536
typedef struct TautSlab {
    struct TautSlab* prev;
    size_t used, cap;
    size_t _align_pad[5];
    uint8_t data[];
} TautSlab;
typedef struct { TautSlab* slab; size_t used; } TautArenaMark;
/* ABI-pinned layout consumed by `packages/taut-rt/core/perceus_core.taut` via `taut_arena_state_ptr_abi`. */
typedef struct {
    TautSlab* arena_slab;       /* +0 */
    int64_t arena_depth;        /* +8 */
    TautArenaMark arena_marks[64]; /* +16 */
    int64_t arena_paused_depth; /* +1040 */
} TautArenaState;

static TautSlab* taut_slab_new(size_t min_bytes, TautSlab* prev) {
    size_t cap = min_bytes > TAUT_ARENA_SLAB_SIZE ? min_bytes : TAUT_ARENA_SLAB_SIZE;
    TautSlab* s = (TautSlab*)taut_alloc_bytes_aligned64(sizeof(TautSlab) + cap);
    s->prev = prev; s->used = 0; s->cap = cap; return s;
}

#ifdef TAUT_THREAD_SAFE
#define TAUT_MT_MAX_CACHES  256
#define TAUT_MT_BATCH_SZ    64
#define TAUT_MT_CACHE_HI    128
#define TAUT_MT_CENTRAL_MAX 256
typedef TAUT_ALIGN64_STRUCT {
    TautObj* freelist[TAUT_FREELIST_MAX_CAP + 1];
    int freelist_len[TAUT_FREELIST_MAX_CAP + 1];
    int64_t live_delta, allocs_delta;
    uint32_t owner_tid;
    TautArenaState arena;
} TautMtCache;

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
    c->live_delta = 0; c->allocs_delta = 0;
    for (int k = 1; k <= TAUT_FREELIST_MAX_CAP; k++) {
        for (TautObj* cur = c->freelist[k]; cur; ) { TautObj* nxt = *(TautObj**)cur; free(cur); cur = nxt; }
        c->freelist[k] = NULL; c->freelist_len[k] = 0;
    }
    while (c->arena.arena_slab) { TautSlab* prev = c->arena.arena_slab->prev; free(c->arena.arena_slab); c->arena.arena_slab = prev; }
    if (g_drop_wl.heap_buf) { free(g_drop_wl.heap_buf); g_drop_wl.heap_buf = NULL; g_drop_wl.cap = 0; g_drop_wl.len = 0; }
}
static void taut_mt_init_key(void) {
    pthread_key_create(&g_mt_cache_key, taut_mt_cache_dtor);
    for (int k = 1; k <= TAUT_FREELIST_MAX_CAP; k++) { pthread_mutex_init(&g_mt_central[k].mu, NULL); g_mt_central[k].n_batches = 0; }
}
static TautMtCache* taut_mt_get_cache_slow(void) {
    pthread_once(&g_mt_cache_once, taut_mt_init_key);
    TautMtCache* c = (TautMtCache*)pthread_getspecific(g_mt_cache_key);
    if (c) { g_tn_tls_cache = c; taut_tls_owner_tid = c->owner_tid; return c; }
    c = (TautMtCache*)calloc(1, sizeof(TautMtCache));
    if (!c) abort();
    pthread_setspecific(g_mt_cache_key, c);
    int slot = TAUT_ATOMIC_FETCH_ADD32(&g_mt_cache_count, 1);
    c->owner_tid = (uint32_t)(slot + 1);
    if (slot < TAUT_MT_MAX_CACHES) TAUT_ATOMIC_STORE_PTR_REL(&g_mt_caches[slot], c);
    g_tn_tls_cache = c; taut_tls_owner_tid = c->owner_tid; return c;
}
static inline TautMtCache* taut_mt_get_cache(void) {
    TautMtCache* c = g_tn_tls_cache; return TAUT_LIKELY(c != NULL) ? c : taut_mt_get_cache_slow();
}
static inline TautArenaState* taut_cur_arena(void) { return &taut_mt_get_cache()->arena; }
static inline int taut_rc_is_unique_mt(TautObj* obj) {
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) return ((uint32_t)r) == 1u;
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
    TAUT_FOR_EACH_RC_CHILD(obj, ch_, taut_rc_mark_shared(ch_));
}
#endif
static void taut_mt_central_push(int cap, TautObj* head, int count) {
    TautCentralBin* bin = &g_mt_central[cap];
    pthread_mutex_lock(&bin->mu);
    int cur = TAUT_ATOMIC_LOAD32_RLX(&bin->n_batches);
    if (cur < TAUT_MT_CENTRAL_MAX) {
        bin->batches[cur] = head; bin->counts[cur] = count;
        TAUT_ATOMIC_STORE32_REL(&bin->n_batches, cur + 1);
        pthread_mutex_unlock(&bin->mu);
        return;
    }
    pthread_mutex_unlock(&bin->mu);
    while (head) { TautObj* nxt = *(TautObj**)head; free(head); head = nxt; }
}
static int taut_mt_central_pop(int cap, TautObj** out_head) {
    TautCentralBin* bin = &g_mt_central[cap];
    if (TAUT_ATOMIC_LOAD32_RLX(&bin->n_batches) <= 0) return 0;
    pthread_mutex_lock(&bin->mu);
    int cur = TAUT_ATOMIC_LOAD32_RLX(&bin->n_batches);
    if (cur <= 0) { pthread_mutex_unlock(&bin->mu); return 0; }
    *out_head = bin->batches[cur - 1];
    int cnt = bin->counts[cur - 1];
    TAUT_ATOMIC_STORE32_REL(&bin->n_batches, cur - 1);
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
#else
static TautObj* g_freelist[TAUT_FREELIST_MAX_CAP + 1] = {0};
static int g_freelist_len[TAUT_FREELIST_MAX_CAP + 1] = {0};
static TautArenaState g_st_arena = {NULL, 0, {{NULL, 0}}, 0};
static inline TautArenaState* taut_cur_arena(void) { return &g_st_arena; }
static inline int64_t taut_total_live(void) { return g_live; }
static inline int64_t taut_total_allocs(void) { return g_allocs; }
#ifndef TAUT_RT_PURE_TAUT_CORE
void taut_rc_mark_shared(int64_t ptr) { (void)ptr; }
#endif
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_arena_enter(void) {
    TautArenaState* a = taut_cur_arena();
    int idx = (int)a->arena_depth;
    if (idx < 64) { a->arena_marks[idx].slab = a->arena_slab; a->arena_marks[idx].used = a->arena_slab ? a->arena_slab->used : 0; }
    a->arena_depth++; return (int64_t)idx;
}
void taut_arena_exit(int64_t mark) {
    TautArenaState* a = taut_cur_arena();
    if (a->arena_depth <= 0) return;
    a->arena_depth--;
    int idx = (int)mark;
    if (idx >= 0 && idx < 64) {
        TautSlab* target = a->arena_marks[idx].slab;
        while (a->arena_slab && a->arena_slab != target) { TautSlab* prev = a->arena_slab->prev; free(a->arena_slab); a->arena_slab = prev; }
        if (a->arena_slab) a->arena_slab->used = a->arena_marks[idx].used;
    }
    if (a->arena_depth == 0 && a->arena_slab) {
        while (a->arena_slab->prev) { TautSlab* prev = a->arena_slab->prev; free(a->arena_slab); a->arena_slab = prev; }
        a->arena_slab->used = 0;
    }
}
int64_t taut_alloc_scope_prepare(int64_t cap_bytes) {
    if (cap_bytes <= 0 || cap_bytes > 1073741824LL) return -1;
    TautArenaState* a = taut_cur_arena();
    int idx = (int)a->arena_depth;
    if (idx < 0 || idx >= 64) return -2;
    TautSlab* cur = a->arena_slab;
    size_t cur_used = cur ? cur->used : 0, cur_cap = cur ? cur->cap : 0;
    a->arena_marks[idx].slab = cur; a->arena_marks[idx].used = cur_used;
    size_t avail = (cur && cur_cap > cur_used) ? (cur_cap - cur_used) : 0;
    if (avail < (size_t)cap_bytes) {
        size_t alloc_cap = (size_t)(((cap_bytes + 7) / 8) * 8);
        if (alloc_cap < 4096u) alloc_cap = 4096u;
        TautSlab* ns = (TautSlab*)malloc(sizeof(TautSlab) + alloc_cap);
        if (!ns) return -3;
        ns->prev = cur; ns->used = 0; ns->cap = alloc_cap; a->arena_slab = ns;
    }
    a->arena_paused_depth = (int64_t)(idx + 1); a->arena_depth = 0; return (int64_t)idx;
}
void taut_alloc_scope_commit(void) {
    TautArenaState* a = taut_cur_arena();
    if (a->arena_paused_depth > 0) { a->arena_depth = a->arena_paused_depth; a->arena_paused_depth = 0; }
}
void taut_alloc_scope_exit(int64_t mark) { taut_arena_exit(mark); }
int64_t taut_alloc_scope_used(void) {
    TautArenaState* a = taut_cur_arena();
    if (a->arena_depth <= 0 || a->arena_depth > 64) return 0;
    TautSlab* target = a->arena_marks[a->arena_depth - 1].slab;
    size_t saved = a->arena_marks[a->arena_depth - 1].used;
    int64_t total = 0;
    TautSlab* s = a->arena_slab;
    while (s && s != target) { total += (int64_t)s->used; s = s->prev; }
    if (s && s == target && s->used > saved) total += (int64_t)(s->used - saved);
    return total;
}
int64_t taut_alloc_scope_active(void) { return taut_cur_arena()->arena_depth > 0 ? 1 : 0; }
#else
int64_t taut_arena_state_ptr_abi(void) { return (int64_t)(uintptr_t)taut_cur_arena(); }
#endif

static inline TautObj* taut_arena_alloc_obj(TautArenaState* a, int64_t tag, int64_t lu, int64_t cap) {
    int64_t pad = taut_flat_pad_words(tag);
    size_t align_mask = pad > 0 ? 63u : 7u;
    size_t bytes = (size_t)taut_rt_core_arena_align_up((int64_t)(sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t)), 7);
    size_t start = a->arena_slab ? (size_t)taut_rt_core_arena_align_up((int64_t)a->arena_slab->used, (int64_t)align_mask) : 0u;
    if (!a->arena_slab || start + bytes > a->arena_slab->cap) { a->arena_slab = taut_slab_new(bytes, a->arena_slab); start = 0u; }
    TautObj* obj = (TautObj*)(a->arena_slab->data + start);
    a->arena_slab->used = start + bytes;
    obj->rc = -2; obj->tag = tag; obj->len = lu; obj->cap = cap; obj->rc_mask = 0;
    return obj;
}

#ifdef TAUT_USE_SYNC
void taut_drop_mutex_handle(int64_t raw);
void taut_drop_channel_handle(int64_t raw, int is_rc);
#endif

static inline TautObj* taut_rc_alloc_raw(int64_t tag, int64_t lu, int64_t cap) {
    TautObj* obj; int64_t pad = taut_flat_pad_words(tag);
#ifdef TAUT_THREAD_SAFE
    TautMtCache* c = taut_mt_get_cache();
    if (TAUT_UNLIKELY(c->arena.arena_depth > 0)) return taut_arena_alloc_obj(&c->arena, tag, lu, cap);
    if (TAUT_UNLIKELY(pad > 0)) {
        size_t nb = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
        obj = (TautObj*)(taut_flat_needs_aligned64(tag) ? taut_alloc_bytes_aligned64(nb) : malloc(nb));
        if (!obj) abort();
    } else if (TAUT_LIKELY(cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP)) {
        if (TAUT_LIKELY((obj = c->freelist[cap]) != NULL)) {
            c->freelist[cap] = *(TautObj**)obj; c->freelist_len[cap]--;
        } else {
            TautObj* batch = NULL; int got = taut_mt_central_pop((int)cap, &batch);
            if (got > 0) { obj = batch; c->freelist[cap] = *(TautObj**)obj; c->freelist_len[cap] = got - 1; }
            else { obj = (TautObj*)malloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t)); if (!obj) abort(); }
        }
    } else { obj = (TautObj*)malloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t)); if (!obj) abort(); }
    obj->rc = taut_rt_core_biased_rc_init((int64_t)c->owner_tid);
    obj->tag = tag; obj->len = lu; obj->cap = cap; obj->rc_mask = 0;
    c->live_delta++; c->allocs_delta++; return obj;
#else
    if (TAUT_UNLIKELY(g_st_arena.arena_depth > 0)) return taut_arena_alloc_obj(&g_st_arena, tag, lu, cap);
    if (TAUT_UNLIKELY(pad > 0)) {
        size_t nb = sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t);
        obj = (TautObj*)(taut_flat_needs_aligned64(tag) ? taut_alloc_bytes_aligned64(nb) : malloc(nb));
        if (!obj) abort();
    } else if (TAUT_LIKELY(cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP && g_freelist[cap] != NULL)) {
        obj = g_freelist[cap]; g_freelist[cap] = *(TautObj**)obj; g_freelist_len[cap]--;
    } else { obj = (TautObj*)malloc(sizeof(TautObj) + (size_t)cap * sizeof(int64_t)); if (!obj) abort(); }
    obj->rc = 1; obj->tag = tag; obj->len = lu; obj->cap = cap; obj->rc_mask = 0;
    g_live++; g_allocs++; return obj;
#endif
}
#endif /* Allocator mode */

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_alloc_scope_enter(int64_t cap_bytes) {
    int64_t m = taut_alloc_scope_prepare(cap_bytes);
    if (m >= 0) taut_alloc_scope_commit();
    return m;
}
#endif

/* ===== Core Perceus RC Operations (Shared JIT + AOT + Wasm32 + Freestanding) ===== */
static inline int taut_obj_is_unique(TautObj* obj) {
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
    return taut_rc_is_unique_mt(obj);
#else
    return obj->rc == 1;
#endif
}

int64_t taut_rc_alloc_raw_abi(int64_t tag, int64_t len, int64_t cap) { return (int64_t)(uintptr_t)taut_rc_alloc_raw(tag, len, cap); }
int64_t taut_rc_is_unique_abi(int64_t ptr) { return ptr ? (taut_obj_is_unique((TautObj*)(uintptr_t)ptr) ? 1 : 0) : 0; }

#ifdef TAUT_RT_PURE_TAUT_CORE
extern int64_t taut_rc_alloc(int64_t tag, int64_t len);
extern int64_t taut_rc_alloc_overflow(int64_t tag, int64_t len, int64_t bitmap_ptr);
extern void taut_rc_set_rc_mask(int64_t ptr, int64_t mask);
extern int64_t taut_rc_cow_clone_slow_abi(int64_t ptr);
extern int64_t taut_rc_ensure_unique(int64_t ptr);
extern int64_t taut_rc_drop_reuse(int64_t ptr, int64_t tag, int64_t len, int64_t rc_mask);
extern int64_t taut_rc_get_field(int64_t ptr, int64_t idx);
extern void taut_rc_set_field(int64_t ptr, int64_t idx, int64_t val);
extern void taut_rc_set_field_raw(int64_t ptr, int64_t idx, int64_t val);
extern int64_t taut_rc_get_tag(int64_t ptr);
extern int64_t taut_rc_get_len(int64_t ptr);
extern int64_t taut_text_new(int64_t data_ptr, int64_t byte_len);
extern const char* taut_text_data_ptr(int64_t ptr);
extern int64_t taut_text_byte_len(int64_t ptr);
extern void* taut_obj_fields_ptr(int64_t ptr);
extern int64_t taut_text_eq(int64_t a, int64_t b);
extern int64_t taut_text_cmp(int64_t a, int64_t b);
extern int64_t taut_list_push(int64_t ptr, int64_t val);
extern int64_t taut_list_f32_filled(int64_t len);
extern int64_t taut_list_filled(int64_t len, int64_t init_val, int64_t elem_is_rc);
extern int64_t taut_flat_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr);
extern int64_t taut_flat_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr);
extern int64_t taut_flat_pod_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr);
extern int64_t taut_flat_pod_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr);
extern int64_t taut_cstruct_alloc(int64_t byte_size);
extern int64_t taut_cstruct_alloc_aligned(int64_t byte_size, int64_t align);
extern int64_t taut_cstruct_data_ptr(int64_t obj);
extern int64_t taut_list_pop_shrink(int64_t ptr);
extern int64_t taut_list_clear(int64_t ptr);
extern int64_t taut_list_extend(int64_t dst, int64_t src);
extern int64_t taut_list_slice(int64_t ptr, int64_t start, int64_t end);
extern void taut_rc_make_shared(int64_t ptr);
#  ifndef TAUT_THREAD_SAFE
extern void taut_rc_mark_shared(int64_t ptr);
#  endif
extern int64_t taut_async_yield_poll(int64_t frame);
extern int64_t taut_async_yield_poll_ptr_abi(void);
extern int64_t taut_async_frame_alloc(int64_t total_slots, int64_t poll_fn_ptr);
extern int64_t taut_async_frame_alloc_overflow(int64_t total_slots, int64_t poll_fn_ptr, int64_t bitmap_ptr);
extern int64_t taut_async_yield_create(int64_t val);
extern int64_t taut_async_poll_frame(int64_t frame);
extern int64_t taut_async_take_result(int64_t frame);
extern int64_t taut_async_wait_hint(int64_t frame);
extern int64_t taut_cell_new(int64_t init_val, int64_t elem_is_rc);
extern int64_t taut_cell_get(int64_t cell);
extern int64_t taut_cell_set(int64_t cell, int64_t val);
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_rc_alloc(int64_t tag, int64_t len) {
    int64_t lu = len < 0 ? 0 : len, cap = lu < 1 ? 1 : lu;
    TautObj* obj = taut_rc_alloc_raw(tag, lu, cap);
    if (cap == 1) obj->fields[0] = 0;
    else if (cap == 2) { obj->fields[0] = 0; obj->fields[1] = 0; }
    else TAUT_MEMSET(obj->fields, 0, (size_t)cap * sizeof(int64_t));
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_rc_alloc_overflow(int64_t tag, int64_t len, int64_t bitmap_ptr) {
    int64_t lu = len < 0 ? 0 : len;
    TautObj* obj = taut_rc_alloc_raw(tag, lu, lu + 1);
    if (lu > 0) TAUT_MEMSET(obj->fields, 0, (size_t)lu * sizeof(int64_t));
    obj->fields[lu] = bitmap_ptr; obj->rc_mask = TAUT_RC_MASK_OVERFLOW;
    return (int64_t)(uintptr_t)obj;
}
void taut_rc_set_rc_mask(int64_t ptr, int64_t mask) { if (ptr) ((TautObj*)(uintptr_t)ptr)->rc_mask = (uint64_t)mask; }
#endif

int64_t taut_rc_inc(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_LIKELY(TAUT_ATOMIC_LOAD64(&obj->rc) > 0)) TAUT_ATOMIC_ADD64(&obj->rc, 1);
#elif defined(TAUT_THREAD_SAFE)
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) { TAUT_ATOMIC_STORE64_RLX(&obj->rc, r + 1); return ptr; }
    if (TAUT_LIKELY(r > 0)) TAUT_ATOMIC_ADD64(&obj->rc, 1);
#else
    if (TAUT_LIKELY(obj->rc > 0)) obj->rc++;
#endif
    return ptr;
}

void taut_rc_dec(int64_t ptr);
static TAUT_TLS int64_t g_dropping_stack[64];
static TAUT_TLS int g_dropping_depth = 0;
static int taut_is_currently_dropping(int64_t ptr) {
    int n = g_dropping_depth < 64 ? g_dropping_depth : 64;
    for (int i = 0; i < n; i++) if (g_dropping_stack[i] == ptr) return 1;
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
void taut_rc_register_drop(int64_t tag, int64_t fn_ptr, int64_t is_inout) { (void)tag; (void)fn_ptr; (void)is_inout; }
#elif !defined(TAUT_JIT_RUNTIME)
typedef struct { int64_t tag, fn_ptr; int is_inout; } TautDropEntry;
#  if defined(TAUT_TARGET_WASM32)
static TautDropEntry g_drops[128];
static int g_drop_count = 0;
#  else
static TautDropEntry* g_drops = NULL;
static int g_drop_count = 0, g_drop_cap = 0;
#  endif
void taut_rc_register_drop(int64_t tag, int64_t fn_ptr, int64_t is_inout) {
    if (!fn_ptr) return;
    taut_drops_lock_abi();
    for (int i = 0; i < g_drop_count; i++) {
        if (g_drops[i].tag == tag) {
            g_drops[i].fn_ptr = fn_ptr; g_drops[i].is_inout = is_inout != 0;
            taut_drops_unlock_abi(); return;
        }
    }
#  if defined(TAUT_TARGET_WASM32)
    if (g_drop_count < 128) {
#  else
    if (g_drop_count >= g_drop_cap) {
        g_drop_cap = g_drop_cap ? g_drop_cap * 2 : 16;
        g_drops = (TautDropEntry*)realloc(g_drops, (size_t)g_drop_cap * sizeof(TautDropEntry));
    }
    {
#  endif
        g_drops[g_drop_count].tag = tag; g_drops[g_drop_count].fn_ptr = fn_ptr; g_drops[g_drop_count].is_inout = is_inout != 0;
        g_drop_count++;
    }
    taut_drops_unlock_abi();
}
#endif

/* ===== Weak Reference Registry ===== */
#ifdef TAUT_THREAD_SAFE
static pthread_mutex_t g_weak_mu = PTHREAD_MUTEX_INITIALIZER;
void taut_weak_lock_abi(void) { pthread_mutex_lock(&g_weak_mu); }
void taut_weak_unlock_abi(void) { pthread_mutex_unlock(&g_weak_mu); }
#else
void taut_weak_lock_abi(void) {}
void taut_weak_unlock_abi(void) {}
#endif

#if defined(TAUT_TARGET_FREESTANDING) || defined(TAUT_SKIP_WEAK)
#  define TAUT_WEAK_HAS_ANY() 0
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
typedef struct TautWeakCB { int64_t target; int alive; int64_t weak_count; struct TautWeakCB* next; } TautWeakCB;
#  if defined(TAUT_TARGET_WASM32)
#    define TAUT_WEAK_BUCKETS 64
#    define TAUT_WEAK_SHIFT 58
static TautWeakCB* g_weak_cb_fl = NULL;
static inline TautWeakCB* taut_weak_cb_alloc(void) {
    if (g_weak_cb_fl) { TautWeakCB* p = g_weak_cb_fl; g_weak_cb_fl = p->next; return p; }
    return (TautWeakCB*)wasm_alloc(sizeof(TautWeakCB));
}
static inline void taut_weak_cb_free(TautWeakCB* cb) { cb->next = g_weak_cb_fl; g_weak_cb_fl = cb; }
#  else
#    define TAUT_WEAK_BUCKETS 1024
#    define TAUT_WEAK_SHIFT 54
static inline TautWeakCB* taut_weak_cb_alloc(void) { return (TautWeakCB*)malloc(sizeof(TautWeakCB)); }
static inline void taut_weak_cb_free(TautWeakCB* cb) { free(cb); }
#  endif
static TautWeakCB* g_weak_buckets[TAUT_WEAK_BUCKETS];
static int64_t g_weak_active = 0;
#  ifdef TAUT_THREAD_SAFE
#    define TAUT_WEAK_HAS_ANY()    (TAUT_ATOMIC_LOAD64(&g_weak_active) > 0)
#    define TAUT_WEAK_INC_ACTIVE() TAUT_ATOMIC_ADD64(&g_weak_active, 1)
#    define TAUT_WEAK_DEC_ACTIVE() TAUT_ATOMIC_SUB64(&g_weak_active, 1)
#  else
#    define TAUT_WEAK_HAS_ANY()    (g_weak_active > 0)
#    define TAUT_WEAK_INC_ACTIVE() (g_weak_active++)
#    define TAUT_WEAK_DEC_ACTIVE() (g_weak_active--)
#  endif
static inline uint32_t taut_weak_bucket(int64_t target) { return (uint32_t)(((uint64_t)target * 11400714819323198485ULL) >> TAUT_WEAK_SHIFT); }

static void taut_weak_invalidate_target(int64_t target) {
    if (TAUT_LIKELY(!TAUT_WEAK_HAS_ANY())) return;
    taut_weak_lock_abi();
    for (TautWeakCB** pp = &g_weak_buckets[taut_weak_bucket(target)]; *pp; pp = &(*pp)->next) {
        TautWeakCB* cur = *pp;
        if (cur->target == target) {
            *pp = cur->next; cur->next = NULL; cur->alive = 0; cur->target = 0;
            TAUT_WEAK_DEC_ACTIVE();
            if (cur->weak_count <= 0) taut_weak_cb_free(cur);
            break;
        }
    }
    taut_weak_unlock_abi();
}
static void taut_weak_release_cb(int64_t cb_addr) {
    if (!cb_addr) return;
    taut_weak_lock_abi();
    TautWeakCB* cb = (TautWeakCB*)(uintptr_t)cb_addr;
    if (cb->weak_count > 0) cb->weak_count--;
    if (cb->weak_count <= 0) {
        if (cb->alive && cb->target != 0) {
            for (TautWeakCB** pp = &g_weak_buckets[taut_weak_bucket(cb->target)]; *pp; pp = &(*pp)->next) {
                if (*pp == cb) { *pp = cb->next; TAUT_WEAK_DEC_ACTIVE(); break; }
            }
        }
        taut_weak_cb_free(cb);
    }
    taut_weak_unlock_abi();
}
static void taut_weak_retain_cb(int64_t cb_addr) {
    if (!cb_addr) return;
    taut_weak_lock_abi(); ((TautWeakCB*)(uintptr_t)cb_addr)->weak_count++; taut_weak_unlock_abi();
}
int64_t taut_weak_new(int64_t target) {
    int64_t w = taut_rc_alloc(25, 1);
    if (!target) return w;
    taut_weak_lock_abi();
    uint32_t b = taut_weak_bucket(target);
    TautWeakCB* cur = g_weak_buckets[b];
    while (cur && cur->target != target) cur = cur->next;
    if (cur) cur->weak_count++;
    else {
        cur = taut_weak_cb_alloc();
        cur->target = target; cur->alive = 1; cur->weak_count = 1;
        cur->next = g_weak_buckets[b]; g_weak_buckets[b] = cur;
        TAUT_WEAK_INC_ACTIVE();
    }
    taut_weak_unlock_abi();
    ((TautObj*)(uintptr_t)w)->fields[0] = (int64_t)(uintptr_t)cur;
    return w;
}
int64_t taut_weak_upgrade(int64_t weak_obj) {
    int64_t cb_addr = weak_obj ? ((TautObj*)(uintptr_t)weak_obj)->fields[0] : 0;
    if (!cb_addr) return taut_rc_alloc(2, 0);
    int64_t target = 0;
    taut_weak_lock_abi();
    TautWeakCB* cb = (TautWeakCB*)(uintptr_t)cb_addr;
    if (cb->alive && cb->target != 0) { target = cb->target; taut_rc_inc(target); }
    taut_weak_unlock_abi();
    if (!target) return taut_rc_alloc(2, 0);
    int64_t opt = taut_rc_alloc(3, 1);
    TautObj* hdr = (TautObj*)(uintptr_t)opt; hdr->rc_mask = 1ULL; hdr->fields[0] = target; return opt;
}
int64_t taut_weak_is_alive(int64_t weak_obj) {
    int64_t cb_addr = weak_obj ? ((TautObj*)(uintptr_t)weak_obj)->fields[0] : 0;
    if (!cb_addr) return 0;
    taut_weak_lock_abi();
    TautWeakCB* cb = (TautWeakCB*)(uintptr_t)cb_addr;
    int64_t alive = (cb->alive && cb->target != 0) ? 1 : 0;
    taut_weak_unlock_abi();
    return alive;
}
#endif

static inline int taut_obj_can_realloc(TautObj* obj, int is_uniq) {
#ifdef TAUT_NO_LIBC
    (void)obj; (void)is_uniq; return 0;
#elif defined(TAUT_JIT_RUNTIME)
    (void)obj; return is_uniq && !TAUT_WEAK_HAS_ANY();
#else
    (void)obj; return is_uniq;
#endif
}

static inline void taut_drop_wl_push(TautDropWorklist* wl, TautObj* obj) {
    if (TAUT_LIKELY(wl->heap_buf == NULL && wl->len < TAUT_DROP_WL_INLINE)) { wl->inline_buf[wl->len++] = obj; return; }
#if defined(TAUT_TARGET_FREESTANDING)
    (void)obj;
#elif defined(TAUT_TARGET_WASM32)
    if (!wl->heap_buf) {
        size_t nc = 256u; TautObj** nb = (TautObj**)wasm_big_alloc(nc * sizeof(TautObj*));
        TAUT_MEMCPY(nb, wl->inline_buf, wl->len * sizeof(TautObj*)); wl->heap_buf = nb; wl->cap = nc;
    } else if (wl->len >= wl->cap) {
        size_t ob = wl->cap * sizeof(TautObj*), nc = wl->cap * 2u;
        TautObj** nb = (TautObj**)wasm_big_alloc(nc * sizeof(TautObj*));
        TAUT_MEMCPY(nb, wl->heap_buf, ob); wasm_big_free(wl->heap_buf, ob); wl->heap_buf = nb; wl->cap = nc;
    }
    wl->heap_buf[wl->len++] = obj;
#elif defined(TAUT_RT_PURE_TAUT_CORE)
    extern void taut_drop_wl_push_slow_abi(int64_t wl_ptr, int64_t obj);
    taut_drop_wl_push_slow_abi((int64_t)(uintptr_t)wl, (int64_t)(uintptr_t)obj);
#else
    if (!wl->heap_buf) {
        size_t nc = 256u; TautObj** nb = (TautObj**)malloc(nc * sizeof(TautObj*));
        if (!nb) abort();
        TAUT_MEMCPY(nb, wl->inline_buf, wl->len * sizeof(TautObj*)); wl->heap_buf = nb; wl->cap = nc;
    } else if (wl->len >= wl->cap) {
        size_t nc = wl->cap * 2u; TautObj** nb = (TautObj**)realloc(wl->heap_buf, nc * sizeof(TautObj*));
        if (!nb) abort();
        wl->heap_buf = nb; wl->cap = nc;
    }
    wl->heap_buf[wl->len++] = obj;
#endif
}
static inline TautObj* taut_drop_wl_pop(TautDropWorklist* wl) { wl->len--; return wl->heap_buf ? wl->heap_buf[wl->len] : wl->inline_buf[wl->len]; }
static inline void taut_drop_wl_release_heap(TautDropWorklist* wl) {
    if (TAUT_UNLIKELY(wl->heap_buf != NULL)) {
#if defined(TAUT_TARGET_WASM32)
        wasm_big_free(wl->heap_buf, wl->cap * sizeof(TautObj*));
#elif !defined(TAUT_TARGET_FREESTANDING)
        free(wl->heap_buf);
#endif
        wl->heap_buf = NULL; wl->cap = 0;
    }
}

static void taut_rc_free_slow(TautObj* obj);

static TAUT_NOINLINE void taut_rc_dec_in_drain(TautDropWorklist* wl, int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
    TautObj* child = (TautObj*)(uintptr_t)ptr;
    int hit_zero = 0;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_LIKELY(TAUT_ATOMIC_LOAD64(&child->rc) > 0) && TAUT_ATOMIC_FETCH_SUB64(&child->rc, 1) == 1) hit_zero = 1;
#elif defined(TAUT_THREAD_SAFE)
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&child->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) {
        if (TAUT_LIKELY(((uint32_t)r) <= 1u)) hit_zero = 1;
        else { TAUT_ATOMIC_STORE64_RLX(&child->rc, r - 1); return; }
    } else if (TAUT_LIKELY(r > 0) && TAUT_UNLIKELY(((uint32_t)TAUT_ATOMIC_FETCH_SUB64(&child->rc, 1)) <= 1u)) hit_zero = 1;
#else
    if (TAUT_LIKELY(child->rc > 0) && TAUT_UNLIKELY(--child->rc <= 0)) hit_zero = 1;
#endif
    if (hit_zero && TAUT_LIKELY(!(g_dropping_depth > 0 && taut_is_currently_dropping(ptr)))) {
#if defined(TAUT_TARGET_FREESTANDING)
        if (wl->len < TAUT_DROP_WL_INLINE) taut_drop_wl_push(wl, child);
        else { int pd = wl->draining; wl->draining = 0; taut_rc_free_slow(child); wl->draining = pd; }
#else
        taut_drop_wl_push(wl, child);
#endif
    }
}

TAUT_NOINLINE
static void taut_rc_free_slow(TautObj* obj) {
    int64_t entry_ptr = (int64_t)(uintptr_t)obj;
    if (TAUT_UNLIKELY(g_dropping_depth > 0 && taut_is_currently_dropping(entry_ptr))) return;
    TautDropWorklist* wl = &g_drop_wl;
    if (TAUT_UNLIKELY(wl->draining)) {
#if defined(TAUT_TARGET_FREESTANDING)
        if (wl->len < TAUT_DROP_WL_INLINE) { taut_drop_wl_push(wl, obj); return; }
#else
        taut_drop_wl_push(wl, obj); return;
#endif
    }
    wl->draining = 1;
    TautObj* cur = obj;
    for (;;) {
        int64_t self_ptr = (int64_t)(uintptr_t)cur;
        if (TAUT_LIKELY(!(g_dropping_depth > 0 && taut_is_currently_dropping(self_ptr)))) {
            taut_weak_invalidate_target(self_ptr);
            int resurrected = 0;
            int64_t drop_fn_ptr = 0, inout_flag = 0;
#ifdef TAUT_JIT_RUNTIME
            drop_fn_ptr = taut_jit_lookup_drop(cur->tag, &inout_flag);
#elif defined(TAUT_RT_PURE_TAUT_CORE)
            drop_fn_ptr = taut_rc_lookup_drop_abi(cur->tag, &inout_flag);
#elif !defined(TAUT_TARGET_FREESTANDING)
            if (TAUT_UNLIKELY(g_drop_count > 0)) {
                for (int i = 0; i < g_drop_count; i++)
                    if (g_drops[i].tag == cur->tag) { drop_fn_ptr = g_drops[i].fn_ptr; inout_flag = g_drops[i].is_inout; break; }
            }
#endif
            if (TAUT_UNLIKELY(drop_fn_ptr != 0)) {
                if (g_dropping_depth < 64) g_dropping_stack[g_dropping_depth] = self_ptr;
                g_dropping_depth++;
#ifdef TAUT_JIT_RUNTIME
                TAUT_ATOMIC_STORE64(&cur->rc, 1);
#elif defined(TAUT_THREAD_SAFE)
                TAUT_ATOMIC_STORE64(&cur->rc, ((int64_t)taut_tls_owner_tid << 32) | 1LL);
#else
                cur->rc = 1;
#endif
                int64_t (*drop_fn)(int64_t) = (int64_t (*)(int64_t))(uintptr_t)drop_fn_ptr;
                if (inout_flag) {
                    int64_t slot = self_ptr; (void)drop_fn((int64_t)(uintptr_t)&slot);
                    if (slot != self_ptr && slot != 0) taut_rc_dec_in_drain(wl, slot);
                } else (void)drop_fn(self_ptr);
                if (g_dropping_depth > 0) g_dropping_depth--;
#ifdef TAUT_JIT_RUNTIME
                if (TAUT_ATOMIC_LOAD64(&cur->rc) > 1) { TAUT_ATOMIC_SUB64(&cur->rc, 1); resurrected = 1; }
                else TAUT_ATOMIC_STORE64(&cur->rc, 0);
#elif defined(TAUT_THREAD_SAFE)
                if (((uint32_t)TAUT_ATOMIC_LOAD64(&cur->rc)) > 1u) { TAUT_ATOMIC_FETCH_SUB64(&cur->rc, 1); resurrected = 1; }
                else TAUT_ATOMIC_STORE64(&cur->rc, 0);
#else
                if (cur->rc > 1) { cur->rc--; resurrected = 1; } else cur->rc = 0;
#endif
            }
            if (TAUT_LIKELY(!resurrected)) {
                TAUT_FOR_EACH_RC_CHILD(cur, ch_, taut_rc_dec_in_drain(wl, ch_));
                if (TAUT_UNLIKELY(cur->tag == 25)) taut_weak_release_cb(cur->fields[0]);
#if (defined(TAUT_JIT_RUNTIME) && defined(TAUT_INCLUDE_SYNC)) || (!defined(TAUT_JIT_RUNTIME) && !defined(TAUT_NO_LIBC) && defined(TAUT_USE_SYNC))
                if (cur->tag == 14) taut_drop_mutex_handle(cur->fields[0]);
                else if (cur->tag == 15) taut_drop_channel_handle(cur->fields[0], cur->fields[1] != 0);
#endif
#ifdef TAUT_JIT_RUNTIME
                TAUT_ATOMIC_SUB64(&g_live, 1); free(cur);
#elif defined(TAUT_TARGET_WASM32)
                g_live--;
                int64_t cap = cur->cap, pad = taut_flat_pad_words(cur->tag);
                if (pad == 0 && cap >= 1 && cap <= TAUT_FL_MAX) { *(TautObj**)cur = g_fl[cap]; g_fl[cap] = cur; }
                else if (cap >= 0) wasm_big_free(cur, sizeof(TautObj) + (size_t)(cap + pad) * sizeof(int64_t));
#elif defined(TAUT_TARGET_FREESTANDING)
                g_live--;
#elif defined(TAUT_THREAD_SAFE)
                TautMtCache* c = taut_mt_get_cache(); c->live_delta--;
                int64_t cap = cur->cap;
                if (TAUT_LIKELY(taut_flat_pad_words(cur->tag) == 0 && cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP)) {
                    *(TautObj**)cur = c->freelist[cap]; c->freelist[cap] = cur;
                    if (TAUT_UNLIKELY(++c->freelist_len[cap] >= TAUT_MT_CACHE_HI)) {
                        TautObj *bhead = c->freelist[cap], *scan = bhead;
                        for (int i = 1; i < TAUT_MT_BATCH_SZ && scan; i++) scan = *(TautObj**)scan;
                        if (scan) {
                            c->freelist[cap] = *(TautObj**)scan; *(TautObj**)scan = NULL;
                            c->freelist_len[cap] -= TAUT_MT_BATCH_SZ;
                            taut_mt_central_push((int)cap, bhead, TAUT_MT_BATCH_SZ);
                        }
                    }
                } else free(cur);
#else
                g_live--;
                int64_t cap = cur->cap;
                if (TAUT_LIKELY(taut_flat_pad_words(cur->tag) == 0 && cap >= 1 && cap <= TAUT_FREELIST_MAX_CAP && g_freelist_len[cap] < TAUT_FREELIST_LIMIT)) {
                    *(TautObj**)cur = g_freelist[cap]; g_freelist[cap] = cur; g_freelist_len[cap]++;
                } else free(cur);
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
static size_t g_immortal_roots_len = 0, g_immortal_roots_cap = 0;
static void taut_immortal_record_root(int64_t root) {
#  ifdef TAUT_THREAD_SAFE
    pthread_mutex_lock(&g_immortal_mu);
#  endif
    if (g_immortal_roots_len >= g_immortal_roots_cap) {
        size_t nc = g_immortal_roots_cap ? g_immortal_roots_cap * 2u : 16u;
        int64_t* nb = (int64_t*)realloc(g_immortal_roots, nc * sizeof(int64_t));
        if (nb) { g_immortal_roots = nb; g_immortal_roots_cap = nc; }
    }
    if (g_immortal_roots_len < g_immortal_roots_cap) g_immortal_roots[g_immortal_roots_len++] = root;
#  ifdef TAUT_THREAD_SAFE
    pthread_mutex_unlock(&g_immortal_mu);
#  endif
}
#endif

int64_t taut_rc_freeze_immortal(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    TautObj* root_obj = (TautObj*)(uintptr_t)ptr;
    TautDropWorklist fwl; fwl.heap_buf = NULL; fwl.len = 0; fwl.cap = 0; fwl.draining = 0;
    int root_transitioned = 0;
    taut_drop_wl_push(&fwl, root_obj);
    while (fwl.len > 0) {
        TautObj* cur = taut_drop_wl_pop(&fwl);
        if (!cur) continue;
        int transitioned = 0;
#if defined(TAUT_JIT_RUNTIME) || defined(TAUT_THREAD_SAFE)
        int64_t r = TAUT_ATOMIC_LOAD64(&cur->rc);
        while (r > 0) { if (TAUT_ATOMIC_CAS64_REL(&cur->rc, &r, TAUT_RC_IMMORTAL)) { transitioned = 1; break; } }
#else
        if (cur->rc > 0) { cur->rc = TAUT_RC_IMMORTAL; transitioned = 1; }
#endif
        if (!transitioned) continue;
        if (cur == root_obj) root_transitioned = 1;
#ifdef TAUT_JIT_RUNTIME
        TAUT_ATOMIC_SUB64(&g_live, 1); TAUT_ATOMIC_ADD64(&g_immortal_count, 1);
#elif !defined(TAUT_NO_LIBC) && defined(TAUT_THREAD_SAFE)
        taut_mt_get_cache()->live_delta--; TAUT_ATOMIC_ADD64(&g_immortal_count, 1);
#else
        g_live--; g_immortal_count++;
#endif
        TAUT_FOR_EACH_RC_CHILD(cur, ch_, taut_drop_wl_push(&fwl, (TautObj*)(uintptr_t)ch_));
    }
    taut_drop_wl_release_heap(&fwl);
#ifndef TAUT_NO_LIBC
    if (root_transitioned) taut_immortal_record_root(ptr);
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

int64_t taut_rc_take_slot(int64_t parent, int64_t idx, int64_t ancestors_unique) {
    if (TAUT_UNLIKELY(parent == 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)parent;
    if (TAUT_UNLIKELY(idx < 0 || idx >= obj->len)) return 0;
    int64_t val = obj->fields[idx];
    if (!taut_rc_slot_is_rc(obj, idx)) return val;
    if (ancestors_unique != 0 && taut_obj_is_unique(obj)) { obj->fields[idx] = 0; return val; }
    if (val != 0) taut_rc_inc(val);
    return val;
}

#define TAUT_SHARED_OWNER_TID 0u
void taut_rc_make_shared(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
#if !defined(TAUT_JIT_RUNTIME) && defined(TAUT_THREAD_SAFE)
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (r < 0 || ((uint32_t)((uint64_t)r >> 32)) == TAUT_SHARED_OWNER_TID) return;
    while (r > 0 && ((uint32_t)((uint64_t)r >> 32)) != TAUT_SHARED_OWNER_TID) {
        if (TAUT_ATOMIC_CAS64_REL(&obj->rc, &r, ((int64_t)TAUT_SHARED_OWNER_TID << 32) | (int64_t)((uint32_t)r))) break;
    }
    TAUT_FOR_EACH_RC_CHILD(obj, ch_, taut_rc_make_shared(ch_));
#else
    (void)ptr;
#endif
}
#endif

void taut_rc_free_obj(int64_t ptr) { if (TAUT_LIKELY(ptr != 0)) taut_rc_free_slow((TautObj*)(uintptr_t)ptr); }

void taut_rc_dec(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_LIKELY(TAUT_ATOMIC_LOAD64(&obj->rc) > 0) && TAUT_ATOMIC_FETCH_SUB64(&obj->rc, 1) == 1) taut_rc_free_slow(obj);
#elif defined(TAUT_THREAD_SAFE)
    int64_t r = TAUT_ATOMIC_LOAD64_RLX(&obj->rc);
    if (TAUT_LIKELY((uint32_t)((uint64_t)r >> 32) == taut_tls_owner_tid)) {
        if (TAUT_LIKELY(((uint32_t)r) <= 1u)) taut_rc_free_slow(obj);
        else TAUT_ATOMIC_STORE64_RLX(&obj->rc, r - 1);
        return;
    }
    if (TAUT_LIKELY(r > 0) && TAUT_UNLIKELY(((uint32_t)TAUT_ATOMIC_FETCH_SUB64(&obj->rc, 1)) <= 1u)) taut_rc_free_slow(obj);
#else
    if (TAUT_LIKELY(obj->rc > 0) && TAUT_UNLIKELY(--obj->rc <= 0)) taut_rc_free_slow(obj);
#endif
}

int64_t taut_rt_live_objects(void) { return taut_total_live(); }

#ifdef TAUT_RT_PURE_TAUT_CORE
void taut_rt_live_sub_abi(int64_t delta) {
#  ifdef TAUT_THREAD_SAFE
    taut_mt_get_cache()->live_delta -= delta;
#  else
    g_live -= delta;
#  endif
}
#endif

#ifndef TAUT_NO_LIBC
int64_t taut_text_new(int64_t data_ptr, int64_t byte_len);
int64_t taut_float_fmt_large_abi(int64_t bits, int64_t prec) {
    union { double d; uint64_t u; } u; u.u = (uint64_t)bits;
    int p = (int)(prec < 0 ? 0 : (prec > 12 ? 12 : prec));
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.*f", p, u.d);
    if (n < 0) n = 0;
    if (n >= (int)sizeof(buf)) n = (int)sizeof(buf) - 1;
    return taut_text_new((int64_t)(uintptr_t)buf, (int64_t)n);
}
#endif

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_cstruct_alloc_aligned(int64_t byte_size, int64_t align);
int64_t taut_cstruct_data_ptr(int64_t obj);

TAUT_NOINLINE
static int64_t taut_rc_cow_clone_slow(TautObj* obj) {
    int64_t old_ptr = (int64_t)(uintptr_t)obj;
    if (obj->tag == 26) {
        int64_t align = (int64_t)(((uint64_t)obj->fields[0] >> 32) & 0xFFFFFFFFULL);
        if (align < 16) align = 16;
        taut_cow_record_abi(26, obj->len, obj->len);
        int64_t fresh_i = taut_cstruct_alloc_aligned(obj->len, align);
        if (fresh_i && obj->len > 0)
            TAUT_MEMCPY((void*)(uintptr_t)taut_cstruct_data_ptr(fresh_i), (const void*)(uintptr_t)taut_cstruct_data_ptr(old_ptr), (size_t)obj->len);
        taut_rc_dec(old_ptr);
        return fresh_i;
    }
    if (obj->tag == 5 || obj->tag == 10 || obj->tag == 12 || obj->tag == 16) {
        taut_cow_record_abi(obj->tag, obj->len, obj->len);
        int64_t extra = obj->tag == 5 ? 1 : 0;
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, obj->len, taut_rt_core_bytes_words(obj->len, extra));
        if (obj->len > 0) TAUT_MEMCPY(fresh->fields, obj->fields, (size_t)obj->len);
        if (extra) ((uint8_t*)fresh->fields)[obj->len] = 0;
        taut_rc_dec(old_ptr);
        return (int64_t)(uintptr_t)fresh;
    }
    if (obj->tag >= 17 && obj->tag <= 20) {
        int64_t eb = taut_rt_core_flat_elem_bytes(obj->tag), pad = taut_flat_pad_words(obj->tag), tb = obj->len * eb;
        taut_cow_record_abi(obj->tag, obj->len, tb);
        int64_t words = taut_rt_core_bytes_words(tb, 0); if (words < 2) words = 2;
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, obj->len, words);
        if (tb > 0) TAUT_MEMCPY(fresh->fields + pad, obj->fields + pad, (size_t)tb);
        taut_rc_dec(old_ptr);
        return (int64_t)(uintptr_t)fresh;
    }
    if (obj->tag == 21) {
        int64_t stride = obj->fields[0] > 0 ? obj->fields[0] : 8;
        int64_t db = obj->len > 0 ? obj->len * stride : 0, cb = obj->cap > 0 ? obj->cap * 8 : 0;
        int64_t copy_b = db < cb ? db : cb, words = (db + 7) / 8;
        if (words < obj->cap) words = obj->cap;
        if (words < 4) words = 4;
        taut_cow_record_abi(21, obj->len, copy_b);
        TautObj* fresh = taut_rc_alloc_raw(21, obj->len, words);
        fresh->fields[0] = stride;
        if (copy_b > 0) TAUT_MEMCPY(fresh->fields + 3, obj->fields + 3, (size_t)copy_b);
        taut_rc_dec(old_ptr);
        return (int64_t)(uintptr_t)fresh;
    }
    taut_cow_record_abi(obj->tag, obj->len, obj->len * 8);
    uint64_t mask = obj->rc_mask;
    int64_t cap = (mask == TAUT_RC_MASK_OVERFLOW) ? (obj->len + 1) : (obj->len < 1 ? 1 : obj->len);
    TautObj* fresh = taut_rc_alloc_raw(obj->tag, obj->len, cap);
    fresh->rc_mask = mask;
    TAUT_MEMCPY(fresh->fields, obj->fields, (size_t)obj->len * sizeof(int64_t));
    if (mask == TAUT_RC_MASK_OVERFLOW) fresh->fields[obj->len] = obj->fields[obj->len];
    TAUT_FOR_EACH_RC_CHILD(obj, ch_, taut_rc_inc(ch_));
    if (obj->tag == 25) taut_weak_retain_cb(fresh->fields[0]);
    taut_rc_dec(old_ptr);
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_rc_cow_clone_slow_abi(int64_t ptr) { return ptr ? taut_rc_cow_clone_slow((TautObj*)(uintptr_t)ptr) : 0; }

int64_t taut_rc_ensure_unique(int64_t ptr) {
    if (TAUT_UNLIKELY(ptr == 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (TAUT_LIKELY(taut_obj_is_unique(obj))) {
#ifdef TAUT_JIT_RUNTIME
        TAUT_INC_REUSE();
#endif
        return ptr;
    }
    return taut_rc_cow_clone_slow(obj);
}

int64_t taut_rc_drop_reuse(int64_t ptr, int64_t tag, int64_t len, int64_t rc_mask) {
    if (TAUT_LIKELY(ptr != 0)) {
        TautObj* obj = (TautObj*)(uintptr_t)ptr;
        if (TAUT_LIKELY(taut_obj_is_unique(obj) && obj->cap >= len && obj->tag != 11 && obj->tag != 12 && obj->tag != 26 && obj->rc_mask != TAUT_RC_MASK_OVERFLOW)) {
            for (int64_t i = 0; i < obj->len; i++) {
                if (taut_rc_slot_is_rc(obj, i)) { int64_t ch = obj->fields[i]; obj->fields[i] = 0; taut_rc_dec(ch); }
            }
            obj->tag = tag; obj->len = len; obj->rc_mask = (uint64_t)rc_mask;
            for (int64_t i = 0; i < len; i++) obj->fields[i] = 0;
            TAUT_INC_REUSE(); return ptr;
        }
        taut_rc_dec(ptr);
    }
    int64_t fresh = taut_rc_alloc(tag, len);
    taut_rc_set_rc_mask(fresh, rc_mask);
    return fresh;
}

int64_t taut_rc_get_field(int64_t ptr, int64_t idx) {
    if (TAUT_UNLIKELY(!ptr || idx < 0)) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    return TAUT_UNLIKELY(idx >= obj->len) ? 0 : obj->fields[idx];
}
void taut_rc_set_field(int64_t ptr, int64_t idx, int64_t val) {
    if (TAUT_UNLIKELY(!ptr || idx < 0)) return;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (TAUT_LIKELY(idx < obj->len)) {
        if (TAUT_LIKELY(obj->rc_mask == 0)) { obj->fields[idx] = val; return; }
        int64_t old = obj->fields[idx]; obj->fields[idx] = val;
        if (taut_rc_slot_is_rc(obj, idx) && old != 0) taut_rc_dec(old);
    }
}
void taut_rc_set_field_raw(int64_t ptr, int64_t idx, int64_t val) {
    if (ptr && idx >= 0 && idx < ((TautObj*)(uintptr_t)ptr)->len) ((TautObj*)(uintptr_t)ptr)->fields[idx] = val;
}
int64_t taut_rc_get_tag(int64_t ptr) { return ptr ? ((TautObj*)(uintptr_t)ptr)->tag : -1; }
int64_t taut_rc_get_len(int64_t ptr) { return ptr ? ((TautObj*)(uintptr_t)ptr)->len : 0; }

int64_t taut_text_new(int64_t data_ptr, int64_t byte_len) {
    int64_t blen = byte_len < 0 ? 0 : byte_len, words = (blen + 8) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(5, blen, words);
    if (blen > 0 && data_ptr != 0) TAUT_MEMCPY(obj->fields, (const void*)(uintptr_t)data_ptr, (size_t)blen);
    ((uint8_t*)obj->fields)[blen] = 0;
    return (int64_t)(uintptr_t)obj;
}
const char* taut_text_data_ptr(int64_t ptr) { return ptr ? (const char*)((TautObj*)(uintptr_t)ptr)->fields : ""; }
int64_t taut_text_byte_len(int64_t ptr) { return ptr ? ((TautObj*)(uintptr_t)ptr)->len : 0; }
void* taut_obj_fields_ptr(int64_t ptr) { return ptr ? (void*)((TautObj*)(uintptr_t)ptr)->fields : NULL; }

int64_t taut_text_eq(int64_t a, int64_t b) {
    if (a == b) return 1;
    if (!a || !b) return 0;
    TautObj *ha = (TautObj*)(uintptr_t)a, *hb = (TautObj*)(uintptr_t)b;
    return (ha->len == hb->len && TAUT_MEMCMP(ha->fields, hb->fields, (size_t)ha->len) == 0) ? 1 : 0;
}
int64_t taut_text_cmp(int64_t a, int64_t b) {
    if (a == b) return 0;
    if (!a) return -1;
    if (!b) return 1;
    TautObj *ha = (TautObj*)(uintptr_t)a, *hb = (TautObj*)(uintptr_t)b;
    int64_t min_len = ha->len < hb->len ? ha->len : hb->len;
    if (min_len > 0) { int c = TAUT_MEMCMP(ha->fields, hb->fields, (size_t)min_len); if (c != 0) return c < 0 ? -1 : 1; }
    return ha->len < hb->len ? -1 : (ha->len > hb->len ? 1 : 0);
}

int64_t taut_rc_can_realloc_abi(int64_t ptr) {
    if (!ptr) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    return taut_obj_can_realloc(obj, taut_obj_is_unique(obj)) ? 1 : 0;
}
void taut_rc_stat_reuse_abi(void) { TAUT_INC_REUSE(); }
void taut_rc_stat_cow_abi(void) { taut_cow_record_abi(0, 0, 0); }

void taut_rc_inc_n_abi(int64_t ptr, int64_t n) {
    if (!ptr || n <= 0) return;
    TautObj* iv = (TautObj*)(uintptr_t)ptr;
#ifdef TAUT_JIT_RUNTIME
    if (TAUT_ATOMIC_LOAD64(&iv->rc) > 0) TAUT_ATOMIC_ADD64(&iv->rc, n);
#elif defined(TAUT_THREAD_SAFE)
    int64_t ir = TAUT_ATOMIC_LOAD64_RLX(&iv->rc);
    if ((uint32_t)((uint64_t)ir >> 32) == taut_tls_owner_tid) TAUT_ATOMIC_STORE64_RLX(&iv->rc, ir + n);
    else if (ir > 0) TAUT_ATOMIC_ADD64(&iv->rc, n);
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

int64_t taut_list_push(int64_t ptr, int64_t val) {
    if (!ptr) { int64_t f = taut_rc_alloc(4, 1); taut_rc_set_field(f, 0, val); return f; }
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    int64_t old_len = obj->len; uint64_t mask = obj->rc_mask;
    int is_uniq = taut_obj_is_unique(obj), shared = !is_uniq;
    if (!shared && old_len < obj->cap) { TAUT_INC_REUSE(); obj->fields[old_len] = val; obj->len = old_len + 1; return ptr; }
    int64_t new_cap = (old_len >= obj->cap) ? taut_rt_core_next_list_cap(obj->cap, old_len + 1) : taut_rt_core_next_list_cap(0, old_len + 4);
#ifndef TAUT_NO_LIBC
    if (taut_obj_can_realloc(obj, is_uniq)) {
        int64_t bytes = taut_rt_core_checked_alloc_bytes((int64_t)sizeof(TautObj), new_cap, (int64_t)sizeof(int64_t));
        if (bytes < 0) abort();
        TautObj* grown = (TautObj*)realloc(obj, (size_t)bytes); if (!grown) abort();
        grown->cap = new_cap; grown->fields[old_len] = val; grown->len = old_len + 1; TAUT_INC_REUSE();
        return (int64_t)(uintptr_t)grown;
    }
#endif
    int64_t fp = taut_rc_alloc(4, new_cap);
    TautObj* fresh = (TautObj*)(uintptr_t)fp; fresh->len = old_len + 1; fresh->rc_mask = mask;
    for (int64_t i = 0; i < old_len; i++) {
        fresh->fields[i] = obj->fields[i];
        if (shared && mask == UINT64_MAX && obj->fields[i] != 0) taut_rc_inc(obj->fields[i]);
    }
    fresh->fields[old_len] = val;
    if (shared) taut_cow_record_abi(4, old_len, old_len * 8);
    else { TAUT_INC_REUSE(); obj->rc_mask = 0; }
    taut_rc_dec(ptr); return fp;
}

int64_t taut_list_f32_filled(int64_t len) {
    int64_t n = len < 0 ? 0 : len, tb = n * 4, words = (tb + 7) / 8;
    if (words < 2) words = 2;
    TautObj* fresh = taut_rc_alloc_raw(19, n, words);
    if (tb > 0) TAUT_MEMSET(fresh->fields, 0, (size_t)tb);
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_list_filled(int64_t len, int64_t init_val, int64_t elem_is_rc) {
    int64_t n = len < 0 ? 0 : len;
    TautObj* fresh = taut_rc_alloc_raw(4, n, n < 1 ? 1 : n);
    if (elem_is_rc != 0) { fresh->rc_mask = UINT64_MAX; taut_rc_inc_n_abi(init_val, n); }
    if (init_val == 0) TAUT_MEMSET(fresh->fields, 0, (size_t)n * sizeof(int64_t));
    else {
#if defined(__APPLE__) && !defined(TAUT_NO_LIBC)
        int64_t pat[2] = { init_val, init_val };
        memset_pattern16(fresh->fields, pat, (size_t)n * sizeof(int64_t));
#else
        for (int64_t i = 0; i < n; i++) fresh->fields[i] = init_val;
#endif
    }
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_cstruct_alloc(int64_t byte_size) {
    int64_t bs = byte_size < 0 ? 0 : byte_size, words = (bs + 7) / 8; if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(12, bs, words);
    TAUT_MEMSET(obj->fields, 0, (size_t)words * sizeof(int64_t));
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_cstruct_alloc_aligned(int64_t byte_size, int64_t align) {
    if (align <= 8) return taut_cstruct_alloc(byte_size);
    int64_t a = 16, cap_a = align > 4096 ? 4096 : align;
    while (a < cap_a) a <<= 1;
    int64_t bs = byte_size < 0 ? 0 : byte_size, words = (bs + a + 15) / 8; if (words < 2) words = 2;
    TautObj* obj = taut_rc_alloc_raw(26, bs, words);
    TAUT_MEMSET(obj->fields, 0, (size_t)words * sizeof(int64_t));
    uintptr_t rem = ((uintptr_t)obj + 48u) & ((uintptr_t)a - 1u);
    uint64_t pad = (uint64_t)(rem == 0u ? 8u : (8u + ((uintptr_t)a - rem)));
    obj->fields[0] = (int64_t)(pad | ((uint64_t)a << 32));
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_cstruct_data_ptr(int64_t obj) {
    if (!obj) return 0;
    TautObj* o = (TautObj*)(uintptr_t)obj;
    if (TAUT_UNLIKELY(o->tag == 26)) return (int64_t)((uintptr_t)o + 40u + (uintptr_t)((uint64_t)o->fields[0] & 0xFFFFFFFFULL));
    return (int64_t)(uintptr_t)o->fields;
}

#ifndef TAUT_SKIP_EXT_LIST
static int64_t taut_flat_fill_impl(int64_t tag, int64_t len, int64_t stride, const void* init_ptr) {
    int64_t n = len < 0 ? 0 : len, pad = taut_flat_pad_words(tag), tb = n * stride, words = (tb + 7) / 8;
    int64_t min_w = (tag == 21) ? ((4 * stride + 7) / 8) : 4;
    if (min_w < 4) min_w = 4;
    if (words < min_w) words = min_w;
    TautObj* fresh = taut_rc_alloc_raw(tag, n, words);
    if (tag == 21) fresh->fields[0] = stride;
    uint8_t* dst = (uint8_t*)(fresh->fields + pad);
    if (!init_ptr) { if (tb > 0) TAUT_MEMSET(dst, 0, (size_t)tb); }
    else for (int64_t i = 0; i < n; i++) TAUT_MEMCPY(dst + (size_t)(i * stride), init_ptr, (size_t)stride);
    return (int64_t)(uintptr_t)fresh;
}

static int64_t taut_flat_push_impl(int64_t ptr, int64_t tag, int64_t stride, const void* val_ptr) {
    int64_t pad = taut_flat_pad_words(tag);
    if (!ptr) return taut_flat_fill_impl(tag, 1, stride, val_ptr);
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    if (obj->tag != tag && obj->len == 0) { taut_rc_dec(ptr); return taut_flat_fill_impl(tag, 1, stride, val_ptr); }
    int64_t old_len = obj->len, cap_elems = (obj->cap * 8) / stride;
    int is_uniq = taut_obj_is_unique(obj), shared = !is_uniq;
    if (!shared && old_len < cap_elems) {
        TAUT_INC_REUSE();
        if (val_ptr) TAUT_MEMCPY((uint8_t*)(obj->fields + pad) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
        obj->len = old_len + 1; return ptr;
    }
    int64_t new_elems = (old_len >= cap_elems) ? (cap_elems * 2) : (old_len + 4);
    if (new_elems < old_len + 1) new_elems = old_len + 1;
    if (new_elems < 4) new_elems = 4;
    int64_t new_words = (new_elems * stride + 7) / 8; if (new_words < 4) new_words = 4;
#ifndef TAUT_NO_LIBC
    if (taut_obj_can_realloc(obj, is_uniq) && !taut_flat_needs_aligned64(tag)) {
        TautObj* grown = (TautObj*)realloc(obj, sizeof(TautObj) + (size_t)(new_words + pad) * sizeof(int64_t));
        if (!grown) abort();
        grown->cap = new_words;
        if (val_ptr) TAUT_MEMCPY((uint8_t*)(grown->fields + pad) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
        grown->len = old_len + 1; TAUT_INC_REUSE(); return (int64_t)(uintptr_t)grown;
    }
#endif
    TautObj* fresh = taut_rc_alloc_raw(tag, old_len + 1, new_words);
    if (tag == 21) fresh->fields[0] = stride;
    if (old_len > 0) TAUT_MEMCPY(fresh->fields + pad, obj->fields + pad, (size_t)(old_len * stride));
    if (val_ptr) TAUT_MEMCPY((uint8_t*)(fresh->fields + pad) + (size_t)(old_len * stride), val_ptr, (size_t)stride);
    if (shared) taut_cow_record_abi(tag, old_len, old_len * stride); else TAUT_INC_REUSE();
    taut_rc_dec(ptr); return (int64_t)(uintptr_t)fresh;
}

int64_t taut_flat_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr) {
    int64_t s = elem_bytes <= 0 ? 8 : elem_bytes;
    return taut_flat_fill_impl((s == 2) ? 20 : ((s == 4) ? 19 : ((s == 16) ? 17 : 18)), len, s, init_ptr);
}
int64_t taut_flat_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr) {
    int64_t s = elem_bytes <= 0 ? 8 : elem_bytes;
    return taut_flat_push_impl(ptr, (s == 2) ? 20 : ((s == 4) ? 19 : ((s == 16) ? 17 : 18)), s, val_ptr);
}
int64_t taut_flat_pod_list_filled(int64_t len, int64_t elem_bytes, const void* init_ptr) {
    return taut_flat_fill_impl(21, len, elem_bytes <= 0 ? 8 : elem_bytes, init_ptr);
}
int64_t taut_flat_pod_list_push(int64_t ptr, int64_t elem_bytes, const void* val_ptr) {
    return taut_flat_push_impl(ptr, 21, elem_bytes <= 0 ? 8 : elem_bytes, val_ptr);
}

int64_t taut_list_pop_shrink(int64_t ptr) {
    if (!ptr) return 0;
    int64_t uniq = taut_rc_ensure_unique(ptr);
    TautObj* hdr = (TautObj*)(uintptr_t)uniq;
    if (hdr->len > 0) {
        if (hdr->tag == 10 || hdr->tag >= 17) { hdr->len -= 1; return uniq; }
        int64_t last = hdr->len - 1, old = hdr->fields[last];
        hdr->fields[last] = 0; hdr->len = last;
        if (hdr->rc_mask == UINT64_MAX && old != 0) taut_rc_dec(old);
    }
    return uniq;
}

int64_t taut_list_clear(int64_t ptr) {
    if (!ptr) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ptr;
    int is_flat = (obj->tag == 10 || obj->tag >= 17);
    if (!taut_obj_is_unique(obj)) {
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, 0, is_flat ? 4 : 1);
        fresh->rc_mask = obj->rc_mask;
        if (obj->tag == 21) fresh->fields[0] = obj->fields[0];
        taut_cow_record_abi(obj->tag, obj->len, 0); taut_rc_dec(ptr);
        return (int64_t)(uintptr_t)fresh;
    }
    if (!is_flat && obj->rc_mask == UINT64_MAX) {
        for (int64_t i = 0; i < obj->len; i++) { int64_t old = obj->fields[i]; obj->fields[i] = 0; if (old) taut_rc_dec(old); }
    }
    obj->len = 0; TAUT_INC_REUSE(); return ptr;
}

static int64_t taut_flat_elem_stride(const TautObj* obj) {
    return (obj->tag == 20) ? 2 : (obj->tag == 19) ? 4 : (obj->tag == 17) ? 16 : (obj->tag == 18) ? 32 : (obj->tag == 21 && obj->fields[0] > 0) ? obj->fields[0] : 8;
}

int64_t taut_list_slice(int64_t ptr, int64_t start, int64_t end) {
    if (!ptr) return taut_rc_alloc(4, 0);
    TautObj* so = (TautObj*)(uintptr_t)ptr; int64_t len = so->len;
    int64_t st = start < 0 ? 0 : (start > len ? len : start), en = end < 0 ? 0 : (end > len ? len : end);
    int64_t slen = en > st ? (en - st) : 0;
    if (so->tag >= 17 && so->tag <= 21) {
        int64_t stride = taut_flat_elem_stride(so), pad = taut_flat_pad_words(so->tag), tb = slen * stride, words = (tb + 7) / 8;
        if (words < 4) words = 4;
        TautObj* fresh = taut_rc_alloc_raw(so->tag, slen, words);
        if (so->tag == 21) fresh->fields[0] = stride;
        if (tb > 0) TAUT_MEMCPY((uint8_t*)(fresh->fields + pad), (const uint8_t*)(so->fields + pad) + (size_t)(st * stride), (size_t)tb);
        return (int64_t)(uintptr_t)fresh;
    }
    TautObj* fresh = taut_rc_alloc_raw(4, slen, slen < 4 ? 4 : slen);
    fresh->rc_mask = so->rc_mask;
    if (slen > 0) {
        TAUT_MEMCPY(fresh->fields, so->fields + st, (size_t)slen * sizeof(int64_t));
        if (so->rc_mask == UINT64_MAX) for (int64_t i = 0; i < slen; i++) if (fresh->fields[i]) taut_rc_inc(fresh->fields[i]);
    }
    return (int64_t)(uintptr_t)fresh;
}

int64_t taut_list_extend(int64_t dst, int64_t src) {
    if (!src) return dst;
    TautObj* so = (TautObj*)(uintptr_t)src; int64_t slen = so->len;
    if (slen <= 0) return dst;
    int src_flat = (so->tag >= 17 && so->tag <= 21);
    if (!dst || (((TautObj*)(uintptr_t)dst)->len == 0 && ((TautObj*)(uintptr_t)dst)->tag != so->tag)) {
        int64_t res = taut_list_slice(src, 0, slen);
        if (dst) taut_rc_dec(dst);
        return res;
    }
    TautObj* obj = (TautObj*)(uintptr_t)dst;
    int64_t old_len = obj->len, new_len = old_len + slen;
    int is_uniq = taut_obj_is_unique(obj), shared = !is_uniq;
#ifndef TAUT_NO_LIBC
    int self_extend = (dst == src);
#endif
    if (src_flat) {
        int64_t stride = taut_flat_elem_stride(so), pad = taut_flat_pad_words(obj->tag), cap_elems = (obj->cap * 8) / stride;
        if (!shared && new_len <= cap_elems) {
            TAUT_MEMCPY((uint8_t*)(obj->fields + pad) + (size_t)(old_len * stride), so->fields + pad, (size_t)(slen * stride));
            obj->len = new_len; TAUT_INC_REUSE(); return dst;
        }
        int64_t new_elems = cap_elems * 2; if (new_elems < new_len) new_elems = new_len; if (new_elems < 4) new_elems = 4;
        int64_t new_words = (new_elems * stride + 7) / 8; if (new_words < 4) new_words = 4;
#ifndef TAUT_NO_LIBC
        if (taut_obj_can_realloc(obj, is_uniq) && !taut_flat_needs_aligned64(obj->tag)) {
            TautObj* grown = (TautObj*)realloc(obj, sizeof(TautObj) + (size_t)(new_words + pad) * sizeof(int64_t));
            if (!grown) abort();
            grown->cap = new_words;
            const TautObj* src_obj = self_extend ? grown : so;
            TAUT_MEMCPY((uint8_t*)(grown->fields + pad) + (size_t)(old_len * stride), src_obj->fields + pad, (size_t)(slen * stride));
            grown->len = new_len; TAUT_INC_REUSE(); return (int64_t)(uintptr_t)grown;
        }
#endif
        TautObj* fresh = taut_rc_alloc_raw(obj->tag, new_len, new_words);
        if (obj->tag == 21) fresh->fields[0] = stride;
        uint8_t* dp = (uint8_t*)(fresh->fields + pad);
        if (old_len > 0) TAUT_MEMCPY(dp, obj->fields + pad, (size_t)(old_len * stride));
        TAUT_MEMCPY(dp + (size_t)(old_len * stride), so->fields + pad, (size_t)(slen * stride));
        if (shared) taut_cow_record_abi(obj->tag, old_len, old_len * stride); else TAUT_INC_REUSE();
        taut_rc_dec(dst); return (int64_t)(uintptr_t)fresh;
    }
    uint64_t mask = (obj->rc_mask == UINT64_MAX || so->rc_mask == UINT64_MAX) ? UINT64_MAX : 0ULL;
    if (!shared && new_len <= obj->cap) {
        obj->rc_mask = mask;
        for (int64_t i = 0; i < slen; i++) { int64_t v = so->fields[i]; if (mask == UINT64_MAX && v) taut_rc_inc(v); obj->fields[old_len + i] = v; }
        obj->len = new_len; TAUT_INC_REUSE(); return dst;
    }
    int64_t new_cap = taut_rt_core_next_list_cap(obj->cap, new_len);
#ifndef TAUT_NO_LIBC
    if (taut_obj_can_realloc(obj, is_uniq)) {
        int64_t bytes = taut_rt_core_checked_alloc_bytes((int64_t)sizeof(TautObj), new_cap, (int64_t)sizeof(int64_t));
        if (bytes < 0) abort();
        TautObj* grown = (TautObj*)realloc(obj, (size_t)bytes); if (!grown) abort();
        grown->cap = new_cap; grown->rc_mask = mask;
        const TautObj* src_obj = self_extend ? grown : so;
        for (int64_t i = 0; i < slen; i++) { int64_t v = src_obj->fields[i]; if (mask == UINT64_MAX && v) taut_rc_inc(v); grown->fields[old_len + i] = v; }
        grown->len = new_len; TAUT_INC_REUSE(); return (int64_t)(uintptr_t)grown;
    }
#endif
    int64_t fp = taut_rc_alloc(4, new_cap);
    TautObj* fresh = (TautObj*)(uintptr_t)fp; fresh->len = new_len; fresh->rc_mask = mask;
    for (int64_t i = 0; i < old_len; i++) { int64_t v = obj->fields[i]; fresh->fields[i] = v; if (shared && mask == UINT64_MAX && v) taut_rc_inc(v); }
    for (int64_t i = 0; i < slen; i++) { int64_t v = so->fields[i]; fresh->fields[old_len + i] = v; if (mask == UINT64_MAX && v) taut_rc_inc(v); }
    if (shared) taut_cow_record_abi(4, old_len, old_len * 8); else { TAUT_INC_REUSE(); obj->rc_mask = 0; }
    taut_rc_dec(dst); return fp;
}
#endif /* TAUT_SKIP_EXT_LIST */
#endif /* !TAUT_RT_PURE_TAUT_CORE */

/* ===== Cell & Stackless AsyncFrame Runtime ===== */
#if defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)
extern int64_t taut_sched_should_preempt(void);
extern void taut_sched_consume_poll_budget(void);
extern int64_t taut_sched_block_on_pending_async(int64_t frame);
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
    if (taut_rc_get_field(frame, 0) == 0) { taut_rc_set_field(frame, 0, 1); taut_async_on_suspend_abi(); return 0; }
    taut_rc_set_field(frame, 2, taut_rc_get_field(frame, 4));
    taut_rc_set_field(frame, 0, -1); return 1;
}
int64_t taut_async_yield_poll_ptr_abi(void) { return (int64_t)(uintptr_t)&taut_async_yield_poll; }
int64_t taut_async_frame_alloc(int64_t total_slots, int64_t poll_fn_ptr) {
    int64_t f = taut_rc_alloc(6, total_slots < 4 ? 4 : total_slots);
    taut_rc_set_field(f, 1, poll_fn_ptr); return f;
}
int64_t taut_async_frame_alloc_overflow(int64_t total_slots, int64_t poll_fn_ptr, int64_t bitmap_ptr) {
    int64_t f = taut_rc_alloc_overflow(6, total_slots < 4 ? 4 : total_slots, bitmap_ptr);
    taut_rc_set_field_raw(f, 1, poll_fn_ptr); return f;
}
int64_t taut_async_yield_create(int64_t val) {
    int64_t f = taut_async_frame_alloc(5, (int64_t)(uintptr_t)&taut_async_yield_poll);
    taut_rc_set_field(f, 4, val); return f;
}
int64_t taut_async_poll_frame(int64_t frame) {
    if (!frame) return 1;
    taut_async_on_poll_abi();
    int64_t pp = taut_rc_get_field(frame, 1);
    return pp ? ((int64_t (*)(int64_t))(uintptr_t)pp)(frame) : 1;
}
int64_t taut_cell_new(int64_t init_val, int64_t elem_is_rc) {
    int64_t obj = taut_rc_alloc(24, 1); TautObj* hdr = (TautObj*)(uintptr_t)obj;
    if (elem_is_rc) { hdr->rc_mask = 1ULL; if (init_val) taut_rc_inc(init_val); }
    hdr->fields[0] = init_val; return obj;
}
int64_t taut_cell_get(int64_t cell) {
    if (!cell) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)cell; int64_t v = hdr->fields[0];
    if ((hdr->rc_mask & 1ULL) && v) taut_rc_inc(v);
    return v;
}
int64_t taut_cell_set(int64_t cell, int64_t val) {
    if (!cell) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)cell; int is_rc = (hdr->rc_mask & 1ULL) != 0; int64_t old = hdr->fields[0];
    if (is_rc && val) taut_rc_inc(val);
    hdr->fields[0] = val;
    if (is_rc && old) taut_rc_dec(old);
    return 0;
}
int64_t taut_async_take_result(int64_t frame) {
    if (!frame) return 0;
    int64_t res = taut_rc_get_field(frame, 2); taut_rc_set_field_raw(frame, 2, 0); return res;
}
int64_t taut_async_wait_hint(int64_t frame) {
    int64_t yield_ptr = (int64_t)(uintptr_t)&taut_async_yield_poll, cur = frame;
    for (int d = 0; d < 64 && cur != 0; d++) {
        TautObj* obj = (TautObj*)(uintptr_t)cur;
        if (obj->tag != 6) return 0;
        if (obj->fields[1] == yield_ptr) return obj->fields[4];
        int64_t child = obj->fields[3];
        if (!child || child == cur) return 0;
        cur = child;
    }
    return 0;
}
#endif /* !TAUT_RT_PURE_TAUT_CORE */

#if !defined(TAUT_RT_PURE_TAUT_SYNC)
int64_t taut_async_block_on(int64_t frame) {
    if (!frame) return 0;
#if defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)
    for (int spin = 0; spin < 8; spin++) {
        if (taut_async_poll_frame(frame) != 0) { int64_t res = taut_async_take_result(frame); taut_rc_dec(frame); return res; }
#  ifdef TAUT_JIT_RUNTIME
        if (taut_rt_has_host_error() != 0) { taut_rc_dec(frame); return 0; }
#  endif
        if (taut_async_wait_hint(frame) != 0) return taut_sched_block_on_pending_async(frame);
    }
    return taut_sched_block_on_pending_async(frame);
#else
    for (;;) {
        if (taut_async_poll_frame(frame) != 0) { int64_t res = taut_async_take_result(frame); taut_rc_dec(frame); return res; }
#  ifdef TAUT_JIT_RUNTIME
        if (taut_rt_has_host_error() != 0) { taut_rc_dec(frame); return 0; }
#  endif
#  if !defined(TAUT_NO_LIBC) && !defined(__wasm__) && !defined(TAUT_LLI_MODE) && !defined(_WIN32)
        if (taut_async_wait_hint(frame) != 0) { struct timespec ts = { 0, 1000000L }; nanosleep(&ts, NULL); }
#  endif
    }
#endif
}
#endif
#elif !defined(TAUT_RT_PURE_TAUT_CORE)
int64_t taut_async_yield_poll_ptr_abi(void) { return 0; }
#endif /* TAUT_SKIP_ASYNC */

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
int64_t taut_rt_saved_argc_abi(void) { return (int64_t)g_taut_saved_argc; }
int64_t taut_rt_saved_argv_abi(void) { return (int64_t)(uintptr_t)g_taut_saved_argv; }
int64_t taut_ct_barrier_int(int64_t x) { volatile int64_t v = x; return v; }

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
