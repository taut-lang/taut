/* ===== Taut L1 Per-Thread Size-Class Slab Allocator (Single-Source C11, H11) =====
 * Mimalloc-inspired 64 KiB aligned slab allocator shared across Cranelift JIT, LLVM AOT, and Kova.
 * Verified by `tests/formal/slab_allocator_model.taut` and `proofs/lean4/SlabAllocatorSoundness.lean`.
 *   - 20 size classes (16..2048 B), O(1) 257B lookup table, >2048 B -> libc L3.
 *   - Standalone 64 KiB OS pages (mmap+trim / VirtualAlloc); 128B 2-cache-line header (0 false sharing).
 *   - Wait-free 3-level lock-free radix page directory: 100% UB-free on foreign malloc/aligned ptrs.
 *   - 0-lock / 0-atomic local alloc & free; ABA-free single-commit CAS remote free; safe abandonment.
 */
#ifndef TAUT_SLAB_H_INCLUDED
#define TAUT_SLAB_H_INCLUDED 1

#if defined(TAUT_TARGET_WASM32) || defined(TAUT_TARGET_FREESTANDING) || defined(TAUT_NO_LIBC)
#  define TAUT_SLAB_DISABLED 1
#  define TAUT_SLAB_NO_LIBC  1
#else
#  if !defined(_WIN32) && !defined(__APPLE__)
#    ifndef _GNU_SOURCE
#      define _GNU_SOURCE 1
#    endif
#    ifndef _POSIX_C_SOURCE
#      define _POSIX_C_SOURCE 200809L
#    endif
#  endif
#  if defined(_WIN32) && defined(TAUT_INCLUDE_NET)
#    ifndef WIN32_LEAN_AND_MEAN
#      define WIN32_LEAN_AND_MEAN
#    endif
#    include <winsock2.h>
#    include <ws2tcpip.h>
#  endif
#  include <stddef.h>
#  include <stdint.h>
#  include <stdlib.h>
#  include <string.h>
#  if defined(TAUT_JIT_RUNTIME) && !defined(TAUT_THREAD_SAFE)
#    define TAUT_THREAD_SAFE 1
#  endif
#  ifndef TAUT_ASAN_ACTIVE
#    if defined(__SANITIZE_ADDRESS__)
#      define TAUT_ASAN_ACTIVE 1
#    elif defined(__has_feature)
#      if __has_feature(address_sanitizer)
#        define TAUT_ASAN_ACTIVE 1
#      endif
#    endif
#  endif
#  if defined(TAUT_ASAN_ACTIVE) || defined(TAUT_RT_MINIMAL_SIZE) || defined(TAUT_SLAB_DISABLE) || (defined(TAUT_LLI_MODE) && defined(TAUT_THREAD_SAFE))
#    define TAUT_SLAB_DISABLED 1
#  endif
#endif

#ifdef TAUT_SLAB_DISABLED
#  ifndef TAUT_SLAB_NO_LIBC
static inline int taut_slab_contains(const void* p) { (void)p; return 0; }
static inline void* taut_slab_alloc(size_t bytes) { return malloc(bytes ? bytes : 1u); }
static inline void* taut_slab_calloc(size_t bytes) { return calloc(1u, bytes ? bytes : 1u); }
static inline void taut_slab_free(void* p) { free(p); }
static inline int64_t taut_slab_os_pages_live(void) { return 0; }
#  endif
#else /* Hosted L1 Per-Thread Size-Class Slab Allocator */

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <sys/mman.h>
#  ifdef TAUT_THREAD_SAFE
#    include <pthread.h>
#  endif
#  if !defined(MAP_ANON) && defined(MAP_ANONYMOUS)
#    define MAP_ANON MAP_ANONYMOUS
#  endif
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#  include <intrin.h>
#  define TS_LIKELY(x)   (x)
#  define TS_UNLIKELY(x) (x)
#  define TS_NOINLINE    __declspec(noinline)
#  ifdef TAUT_THREAD_SAFE
#    define TS_TLS __declspec(thread)
#  else
#    define TS_TLS
#  endif
#  if defined(_M_ARM64) || defined(_M_ARM64EC)
static __inline void* ts_ld_ptr_acq(void* const volatile* p) { return (void*)(uintptr_t)__ldar64((volatile unsigned __int64*)p); }
static __inline void ts_st_ptr_rel(void* volatile* p, void* v) { __stlr64((volatile unsigned __int64*)p, (unsigned __int64)(uintptr_t)v); }
#  else
static __inline void* ts_ld_ptr_acq(void* const volatile* p) { void* v = *p; _ReadWriteBarrier(); return v; }
static __inline void ts_st_ptr_rel(void* volatile* p, void* v) { _ReadWriteBarrier(); *p = v; }
#  endif
static __inline int ts_cas_uptr(volatile uintptr_t* p, uintptr_t* ep, uintptr_t des) {
    void *o = (void*)(*ep), *pr = _InterlockedCompareExchangePointer((void* volatile*)p, (void*)des, o);
    if (pr == o) return 1; *ep = (uintptr_t)pr; return 0;
}
static __inline void ts_bitop64(volatile uint64_t* p, uint64_t m, int is_or) {
#  if defined(_M_X64) || defined(_M_ARM64) || defined(_M_ARM64EC)
    if (is_or) (void)_InterlockedOr64((volatile long long*)p, (long long)m);
    else (void)_InterlockedAnd64((volatile long long*)p, (long long)m);
#  else
    for (long long o = _InterlockedCompareExchange64((volatile long long*)p, 0, 0), pr;;) {
        long long nv = is_or ? (o | (long long)m) : (o & (long long)m);
        pr = _InterlockedCompareExchange64((volatile long long*)p, nv, o);
        if (pr == o) break; o = pr;
    }
#  endif
}
static __inline int64_t ts_add64(volatile int64_t* p, int64_t d) {
#  if defined(_M_X64) || defined(_M_ARM64) || defined(_M_ARM64EC)
    return (int64_t)(_InterlockedExchangeAdd64((volatile long long*)p, (long long)d) + (long long)d);
#  else
    for (long long o = _InterlockedCompareExchange64((volatile long long*)p, 0, 0), pr;;) {
        pr = _InterlockedCompareExchange64((volatile long long*)p, o + (long long)d, o);
        if (pr == o) return (int64_t)(o + (long long)d); o = pr;
    }
#  endif
}
#  define TS_LD_PTR_ACQ(T, p)    ((T*)ts_ld_ptr_acq((void* const volatile*)(p)))
#  define TS_LD_PTR_RLX(T, p)    ((T*)(*(void* const volatile*)(p)))
#  define TS_ST_PTR_REL(p, v)    ts_st_ptr_rel((void* volatile*)(p), (void*)(v))
#  define TS_LD_UPTR_ACQ(p)      ((uintptr_t)ts_ld_ptr_acq((void* const volatile*)(p)))
#  define TS_LD_UPTR_RLX(p)      (*(p))
#  define TS_ST_UPTR_REL(p, v)   ts_st_ptr_rel((void* volatile*)(p), (void*)(v))
#  define TS_XCHG_UPTR(p, v)     ((uintptr_t)_InterlockedExchangePointer((void* volatile*)(p), (void*)(v)))
#  define TS_CAS_UPTR(p, ep, d)  ts_cas_uptr((p), (ep), (d))
#  define TS_LD64_ACQ(p)         ((uint64_t)_InterlockedCompareExchange64((volatile long long*)(p), 0, 0))
#  define TS_OR64_REL(p, m)      ts_bitop64((p), (m), 1)
#  define TS_AND64_REL(p, m)     ts_bitop64((p), (m), 0)
#  define TS_ADD64(p, d)         ts_add64((p), (d))
#  define TS_LD32_RLX(p)         ((int32_t)__iso_volatile_load32((const volatile int*)(p)))
#  define TS_ST32_REL(p, v)      ((void)_InterlockedExchange((volatile long*)(p), (long)(v)))
#else
#  define TS_LIKELY(x)           __builtin_expect(!!(x), 1)
#  define TS_UNLIKELY(x)         __builtin_expect(!!(x), 0)
#  define TS_NOINLINE            __attribute__((noinline))
#  if defined(TAUT_THREAD_SAFE) && !defined(TAUT_LLI_MODE)
#    define TS_TLS _Thread_local
#  else
#    define TS_TLS
#  endif
#  ifdef TAUT_THREAD_SAFE
#    define TS_LD_PTR_ACQ(T, p)   ((T*)__atomic_load_n((p), __ATOMIC_ACQUIRE))
#    define TS_LD_PTR_RLX(T, p)   ((T*)__atomic_load_n((p), __ATOMIC_RELAXED))
#    define TS_ST_PTR_REL(p, v)   __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#    define TS_LD_UPTR_ACQ(p)     __atomic_load_n((p), __ATOMIC_ACQUIRE)
#    define TS_LD_UPTR_RLX(p)     __atomic_load_n((p), __ATOMIC_RELAXED)
#    define TS_ST_UPTR_REL(p, v)  __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#    define TS_XCHG_UPTR(p, v)    __atomic_exchange_n((p), (v), __ATOMIC_ACQ_REL)
#    define TS_CAS_UPTR(p, ep, d) __atomic_compare_exchange_n((p), (ep), (d), 1, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)
#    define TS_LD64_ACQ(p)        __atomic_load_n((p), __ATOMIC_ACQUIRE)
#    define TS_OR64_REL(p, m)     ((void)__atomic_fetch_or((p), (m), __ATOMIC_ACQ_REL))
#    define TS_AND64_REL(p, m)    ((void)__atomic_fetch_and((p), (m), __ATOMIC_ACQ_REL))
#    define TS_ADD64(p, d)        __atomic_add_fetch((p), (d), __ATOMIC_ACQ_REL)
#    define TS_LD32_RLX(p)        __atomic_load_n((p), __ATOMIC_RELAXED)
#    define TS_ST32_REL(p, v)     __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#  else
#    define TS_LD_PTR_ACQ(T, p)   ((T*)(*(p)))
#    define TS_LD_PTR_RLX(T, p)   ((T*)(*(p)))
#    define TS_ST_PTR_REL(p, v)   (*(p) = (v))
#    define TS_LD_UPTR_ACQ(p)     (*(p))
#    define TS_LD_UPTR_RLX(p)     (*(p))
#    define TS_ST_UPTR_REL(p, v)  (*(p) = (v))
#    define TS_XCHG_UPTR(p, v)    ({ uintptr_t _o = *(p); *(p) = (v); _o; })
#    define TS_CAS_UPTR(p, ep, d) ((*(p) == *(ep)) ? (*(p) = (d), 1) : (*(ep) = *(p), 0))
#    define TS_LD64_ACQ(p)        (*(p))
#    define TS_OR64_REL(p, m)     (*(p) |= (m))
#    define TS_AND64_REL(p, m)    (*(p) &= (m))
#    define TS_ADD64(p, d)        (*(p) += (d))
#    define TS_LD32_RLX(p)        (*(p))
#    define TS_ST32_REL(p, v)     (*(p) = (v))
#  endif
#endif

/* ===== Slab Geometry Constants (Proved in `SlabAllocatorSoundness.lean`) ===== */
#define TAUT_SLAB_PAGE_SHIFT       16u
#define TAUT_SLAB_PAGE_SIZE        65536u
#define TAUT_SLAB_PAGE_MASK        65535u
#define TAUT_SLAB_HDR_SIZE         128u
#define TAUT_SLAB_MAX_BYTES        2048u
#define TAUT_SLAB_NUM_CLASSES      20u
#define TAUT_SLAB_MAGIC            0x54534C42u
#define TAUT_SLAB_TF_ABANDONED     ((uintptr_t)1u)
#define TAUT_SLAB_TF_PTR_MASK      (~(uintptr_t)3u)
#define TAUT_SLAB_TLS_EMPTY_MAX    2u
#define TAUT_SLAB_GLOBAL_EMPTY_MAX 4u
#define TAUT_SLAB_FULL_SCAN_BUDGET 8u

static const uint16_t g_taut_slab_class_size[TAUT_SLAB_NUM_CLASSES] = {
    16u, 24u, 32u, 48u, 64u, 80u, 96u, 112u, 128u, 160u,
    192u, 256u, 320u, 384u, 512u, 640u, 768u, 1024u, 1536u, 2048u
};
static const uint8_t g_taut_slab_size_to_cls[257] = {
    0,0,0, 1, 2, 3,3, 4,4, 5,5, 6,6, 7,7, 8,8,
    9,9,9,9, 10,10,10,10,
    11,11,11,11,11,11,11,11, 12,12,12,12,12,12,12,12, 13,13,13,13,13,13,13,13,
    14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,
    15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,
    16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,
    17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17, 17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,
    18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18, 18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,
    18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18, 18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,
    19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19, 19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,
    19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19, 19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19
};

struct TautSlabHeap;
typedef struct TautSlabPage {
    /* Cache line 0 (owner-private hot fields) */
    void*                local_free;
    uint8_t*             bump_cur;
    uint8_t*             bump_end;
    struct TautSlabPage *next, *prev;
    uint32_t             local_used, block_size;
    uint16_t             block_count;
    uint8_t              size_class, in_full_list;
    uint32_t             magic;
    uint64_t             _pad_cl0;
    /* Cache line 1 (cross-thread atomic & abandonment fields) */
    struct TautSlabHeap* volatile owner_heap;
    volatile uintptr_t   thread_free;
    struct TautSlabPage *ab_next, *ab_prev;
    uint64_t             _pad_cl1[4];
} TautSlabPage;
typedef char taut_slab_hdr_size_check[(sizeof(TautSlabPage) <= TAUT_SLAB_HDR_SIZE) ? 1 : -1];

typedef struct TautSlabHeap {
    TautSlabPage* active[TAUT_SLAB_NUM_CLASSES];
    TautSlabPage* hot_pages[16];
    TautSlabPage* full_head[TAUT_SLAB_NUM_CLASSES];
    TautSlabPage* full_tail[TAUT_SLAB_NUM_CLASSES];
    TautSlabPage* empty_pages;
    uint32_t      empty_count, _pad;
} TautSlabHeap;

#ifdef TAUT_THREAD_SAFE
#  if defined(_WIN32)
typedef SRWLOCK ts_mu_t;
#    define TS_MU_INIT SRWLOCK_INIT
static inline void ts_mu_lock(ts_mu_t* m) { AcquireSRWLockExclusive(m); }
static inline void ts_mu_unlock(ts_mu_t* m) { ReleaseSRWLockExclusive(m); }
#  else
typedef pthread_mutex_t ts_mu_t;
#    define TS_MU_INIT PTHREAD_MUTEX_INITIALIZER
static inline void ts_mu_lock(ts_mu_t* m) { pthread_mutex_lock(m); }
static inline void ts_mu_unlock(ts_mu_t* m) { pthread_mutex_unlock(m); }
#  endif
#else
typedef int ts_mu_t;
#  define TS_MU_INIT 0
static inline void ts_mu_lock(ts_mu_t* m) { (void)m; }
static inline void ts_mu_unlock(ts_mu_t* m) { (void)m; }
#endif

/* ===== Wait-Free 3-Level Lock-Free Radix Page Directory ===== */
#if UINTPTR_MAX > 0xFFFFFFFFu
#  define TS_DIR_L0_SIZE 16384u
#  define TS_DIR_L1_SIZE 1024u
#  define TS_DIR_MAX_VPN (1ULL << 36)
#else
#  define TS_DIR_L0_SIZE 1u
#  define TS_DIR_L1_SIZE 16u
#  define TS_DIR_MAX_VPN (1ULL << 16)
#endif
typedef struct { volatile uint64_t bits[64]; } TautSlabDirL2;
typedef struct { TautSlabDirL2* volatile sub[TS_DIR_L1_SIZE]; } TautSlabDirL1;
static TautSlabDirL1* volatile g_ts_dir_l0[TS_DIR_L0_SIZE];
static ts_mu_t g_ts_dir_mu = TS_MU_INIT;
static volatile int64_t g_ts_os_pages = 0;

static inline int64_t taut_slab_os_pages_live(void) {
    return (int64_t)TS_LD64_ACQ((const volatile uint64_t*)&g_ts_os_pages);
}
static inline int ts_dir_idx(const void* p, size_t* i0, size_t* i1, size_t* i2) {
    uint64_t vpn = (uint64_t)((uintptr_t)p >> TAUT_SLAB_PAGE_SHIFT);
#if UINTPTR_MAX > 0xFFFFFFFFu
    if (TS_UNLIKELY(vpn >= TS_DIR_MAX_VPN)) return 0;
    *i0 = (size_t)((vpn >> 22) & (TS_DIR_L0_SIZE - 1u));
#else
    *i0 = 0u;
#endif
    *i1 = (size_t)((vpn >> 12) & (TS_DIR_L1_SIZE - 1u));
    *i2 = (size_t)(vpn & 0xFFFu);
    return 1;
}
static inline int taut_slab_contains(const void* p) {
    size_t i0, i1, i2;
    if (TS_UNLIKELY(!p || !ts_dir_idx(p, &i0, &i1, &i2))) return 0;
    TautSlabDirL1* l1 = TS_LD_PTR_ACQ(TautSlabDirL1, &g_ts_dir_l0[i0]);
    if (TS_UNLIKELY(!l1)) return 0;
    TautSlabDirL2* l2 = TS_LD_PTR_ACQ(TautSlabDirL2, &l1->sub[i1]);
    if (TS_UNLIKELY(!l2)) return 0;
    return (int)((TS_LD64_ACQ(&l2->bits[i2 >> 6]) >> (i2 & 63u)) & 1ULL);
}
static TS_NOINLINE int ts_dir_set(void* page_base) {
    size_t i0, i1, i2;
    if (TS_UNLIKELY(!ts_dir_idx(page_base, &i0, &i1, &i2))) return 0;
    TautSlabDirL1* l1 = TS_LD_PTR_ACQ(TautSlabDirL1, &g_ts_dir_l0[i0]);
    if (TS_UNLIKELY(!l1)) {
        ts_mu_lock(&g_ts_dir_mu);
        l1 = TS_LD_PTR_ACQ(TautSlabDirL1, &g_ts_dir_l0[i0]);
        if (!l1 && (l1 = (TautSlabDirL1*)calloc(1u, sizeof(TautSlabDirL1))) != NULL) TS_ST_PTR_REL(&g_ts_dir_l0[i0], l1);
        ts_mu_unlock(&g_ts_dir_mu);
        if (!l1) return 0;
    }
    TautSlabDirL2* l2 = TS_LD_PTR_ACQ(TautSlabDirL2, &l1->sub[i1]);
    if (TS_UNLIKELY(!l2)) {
        ts_mu_lock(&g_ts_dir_mu);
        l2 = TS_LD_PTR_ACQ(TautSlabDirL2, &l1->sub[i1]);
        if (!l2 && (l2 = (TautSlabDirL2*)calloc(1u, sizeof(TautSlabDirL2))) != NULL) TS_ST_PTR_REL(&l1->sub[i1], l2);
        ts_mu_unlock(&g_ts_dir_mu);
        if (!l2) return 0;
    }
    TS_OR64_REL(&l2->bits[i2 >> 6], (1ULL << (i2 & 63u)));
    return 1;
}
static inline void ts_dir_clear(void* page_base) {
    size_t i0, i1, i2;
    if (TS_UNLIKELY(!ts_dir_idx(page_base, &i0, &i1, &i2))) return;
    TautSlabDirL1* l1 = TS_LD_PTR_ACQ(TautSlabDirL1, &g_ts_dir_l0[i0]);
    TautSlabDirL2* l2 = l1 ? TS_LD_PTR_ACQ(TautSlabDirL2, &l1->sub[i1]) : NULL;
    if (l2) TS_AND64_REL(&l2->bits[i2 >> 6], ~(1ULL << (i2 & 63u)));
}

/* ===== OS 64 KiB Standalone Page Alloc / Free & Global Pools ===== */
static TS_NOINLINE void* ts_os_alloc_page(void) {
#if defined(_WIN32)
    void* p = VirtualAlloc(NULL, TAUT_SLAB_PAGE_SIZE, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    if (!p) return NULL;
    if (TS_UNLIKELY(((uintptr_t)p & (uintptr_t)TAUT_SLAB_PAGE_MASK) != 0)) { VirtualFree(p, 0, MEM_RELEASE); return NULL; }
    TS_ADD64(&g_ts_os_pages, 1);
    return p;
#else
    const size_t sz = (size_t)TAUT_SLAB_PAGE_SIZE * 2u;
    void* raw = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (TS_UNLIKELY(raw == MAP_FAILED || !raw)) return NULL;
    uintptr_t ru = (uintptr_t)raw, au = (ru + (uintptr_t)TAUT_SLAB_PAGE_MASK) & ~(uintptr_t)TAUT_SLAB_PAGE_MASK;
    size_t pre = (size_t)(au - ru), suf = sz - pre - (size_t)TAUT_SLAB_PAGE_SIZE;
    if (pre > 0u) (void)munmap((void*)ru, pre);
    if (suf > 0u) (void)munmap((void*)(au + (uintptr_t)TAUT_SLAB_PAGE_SIZE), suf);
    TS_ADD64(&g_ts_os_pages, 1);
    return (void*)au;
#endif
}
static TS_NOINLINE void ts_os_free_page(void* page_base) {
    if (!page_base) return;
    ts_dir_clear(page_base);
    TS_ADD64(&g_ts_os_pages, -1);
#if defined(_WIN32)
    (void)VirtualFree(page_base, 0, MEM_RELEASE);
#else
    (void)munmap(page_base, TAUT_SLAB_PAGE_SIZE);
#endif
}

static ts_mu_t g_ts_empty_mu = TS_MU_INIT;
static TautSlabPage* g_ts_empty_head = NULL;
static volatile int32_t g_ts_empty_count = 0;
#ifdef TAUT_THREAD_SAFE
static ts_mu_t g_ts_ab_mu = TS_MU_INIT;
static TautSlabPage *g_ts_ab_head[TAUT_SLAB_NUM_CLASSES], *g_ts_ab_tail[TAUT_SLAB_NUM_CLASSES];
static volatile int32_t g_ts_ab_count[TAUT_SLAB_NUM_CLASSES];
#endif

static void ts_global_empty_push(TautSlabPage* p) {
    if (TS_LD32_RLX(&g_ts_empty_count) >= (int32_t)TAUT_SLAB_GLOBAL_EMPTY_MAX) { ts_os_free_page(p); return; }
    ts_mu_lock(&g_ts_empty_mu);
    if (g_ts_empty_count < (int32_t)TAUT_SLAB_GLOBAL_EMPTY_MAX) {
        p->next = g_ts_empty_head; g_ts_empty_head = p;
        TS_ST32_REL(&g_ts_empty_count, g_ts_empty_count + 1);
        ts_mu_unlock(&g_ts_empty_mu); return;
    }
    ts_mu_unlock(&g_ts_empty_mu);
    ts_os_free_page(p);
}
static TautSlabPage* ts_global_empty_pop(void) {
    if (TS_LD32_RLX(&g_ts_empty_count) <= 0) return NULL;
    ts_mu_lock(&g_ts_empty_mu);
    TautSlabPage* p = g_ts_empty_head;
    if (p) { g_ts_empty_head = p->next; p->next = NULL; TS_ST32_REL(&g_ts_empty_count, g_ts_empty_count - 1); }
    ts_mu_unlock(&g_ts_empty_mu);
    return p;
}

/* ===== Intrusive Page List & Drain Helpers ===== */
static inline void ts_list_push(TautSlabPage** h, TautSlabPage* p) { p->prev = NULL; p->next = *h; if (*h) (*h)->prev = p; *h = p; }
static inline void ts_list_rem(TautSlabPage** h, TautSlabPage* p) {
    if (p->prev) p->prev->next = p->next; else *h = p->next;
    if (p->next) p->next->prev = p->prev;
    p->next = p->prev = NULL;
}
static inline void ts_full_push(TautSlabHeap* h, uint32_t c, TautSlabPage* p) {
    p->in_full_list = 1u; p->next = NULL; p->prev = h->full_tail[c];
    if (h->full_tail[c]) h->full_tail[c]->next = p; else h->full_head[c] = p;
    h->full_tail[c] = p;
}
static inline void ts_full_rem(TautSlabHeap* h, uint32_t c, TautSlabPage* p) {
    if (p->prev) p->prev->next = p->next; else h->full_head[c] = p->next;
    if (p->next) p->next->prev = p->prev; else h->full_tail[c] = p->prev;
    p->next = p->prev = NULL; p->in_full_list = 0u;
}
static inline void* ts_page_take_local(TautSlabPage* p) {
    void* blk = p->local_free;
    if (TS_LIKELY(blk != NULL)) { p->local_free = *(void**)blk; p->local_used++; return blk; }
    uint8_t* cur = p->bump_cur;
    if (TS_LIKELY(cur < p->bump_end)) { p->bump_cur = cur + p->block_size; p->local_used++; return (void*)cur; }
    return NULL;
}
static inline void ts_hot_put(TautSlabHeap* h, TautSlabPage* p) {
    h->hot_pages[((uintptr_t)p >> TAUT_SLAB_PAGE_SHIFT) & 15u] = p;
}
static inline void ts_hot_evict(TautSlabHeap* h, TautSlabPage* p) {
    size_t i = ((uintptr_t)p >> TAUT_SLAB_PAGE_SHIFT) & 15u;
    if (h && h->hot_pages[i] == p) h->hot_pages[i] = NULL;
}
static inline void ts_page_init(TautSlabPage* p, TautSlabHeap* h, uint32_t c) {
    uint32_t bs = (uint32_t)g_taut_slab_class_size[c];
    uint16_t cnt = (uint16_t)((TAUT_SLAB_PAGE_SIZE - TAUT_SLAB_HDR_SIZE) / bs);
    uint8_t* st = (uint8_t*)p + TAUT_SLAB_HDR_SIZE;
    p->local_free = NULL; p->bump_cur = st; p->bump_end = st + (size_t)cnt * (size_t)bs;
    p->next = p->prev = p->ab_next = p->ab_prev = NULL;
    p->local_used = 0u; p->block_size = bs; p->block_count = cnt;
    p->size_class = (uint8_t)c; p->in_full_list = 0u; p->magic = TAUT_SLAB_MAGIC;
    TS_ST_UPTR_REL(&p->thread_free, (uintptr_t)0u);
    TS_ST_PTR_REL(&p->owner_heap, h);
    ts_hot_put(h, p);
}
static inline void ts_retire_empty(TautSlabHeap* h, TautSlabPage* p) {
    ts_hot_evict(h, p);
    TS_ST_PTR_REL(&p->owner_heap, NULL); TS_ST_UPTR_REL(&p->thread_free, (uintptr_t)0u);
    p->next = p->prev = NULL;
    if (h && h->empty_count < TAUT_SLAB_TLS_EMPTY_MAX) { p->next = h->empty_pages; h->empty_pages = p; h->empty_count++; return; }
    ts_global_empty_push(p);
}

#ifdef TAUT_THREAD_SAFE
static inline void ts_ab_push(uint32_t c, TautSlabPage* p, int front) {
    if (front) {
        p->ab_prev = NULL; p->ab_next = g_ts_ab_head[c];
        if (g_ts_ab_head[c]) g_ts_ab_head[c]->ab_prev = p; else g_ts_ab_tail[c] = p;
        g_ts_ab_head[c] = p;
    } else {
        p->ab_next = NULL; p->ab_prev = g_ts_ab_tail[c];
        if (g_ts_ab_tail[c]) g_ts_ab_tail[c]->ab_next = p; else g_ts_ab_head[c] = p;
        g_ts_ab_tail[c] = p;
    }
}
static inline void ts_ab_rem(uint32_t c, TautSlabPage* p) {
    if (p->ab_prev) p->ab_prev->ab_next = p->ab_next; else g_ts_ab_head[c] = p->ab_next;
    if (p->ab_next) p->ab_next->ab_prev = p->ab_prev; else g_ts_ab_tail[c] = p->ab_prev;
    p->ab_next = p->ab_prev = NULL;
}
static inline uint32_t ts_splice_list(TautSlabPage* p, void* list) {
    if (!list) return 0u;
    uint32_t n = 0u; void *tail = list, *cur = list;
    while (cur) { tail = cur; cur = *(void**)cur; n++; }
    *(void**)tail = p->local_free; p->local_free = list;
    return n;
}
static inline uint32_t ts_drain_remote(TautSlabPage* p) {
    if ((TS_LD_UPTR_RLX(&p->thread_free) & TAUT_SLAB_TF_PTR_MASK) == 0u) return 0u;
    uintptr_t raw = TS_XCHG_UPTR(&p->thread_free, (uintptr_t)0u);
    uint32_t n = ts_splice_list(p, (void*)(raw & TAUT_SLAB_TF_PTR_MASK));
    p->local_used -= n;
    return n;
}

static TS_TLS TautSlabHeap* g_ts_tls_heap = NULL;
static TS_TLS int g_ts_tls_exiting = 0;

static void ts_abandon_list(TautSlabPage* list, uint32_t c) {
    while (list) {
        TautSlabPage* nxt = list->next;
        list->next = list->prev = NULL; list->in_full_list = 0u;
        ts_mu_lock(&g_ts_ab_mu);
        uintptr_t old_tf = TS_XCHG_UPTR(&list->thread_free, TAUT_SLAB_TF_ABANDONED);
        list->local_used -= ts_splice_list(list, (void*)(old_tf & TAUT_SLAB_TF_PTR_MASK));
        TS_ST_PTR_REL(&list->owner_heap, NULL);
        if (list->local_used == 0u) {
            TS_ST_UPTR_REL(&list->thread_free, (uintptr_t)0u);
            ts_mu_unlock(&g_ts_ab_mu);
            ts_global_empty_push(list);
        } else {
            ts_ab_push(c, list, (list->local_free != NULL || list->bump_cur < list->bump_end));
            TS_ST32_REL(&g_ts_ab_count[c], g_ts_ab_count[c] + 1);
            ts_mu_unlock(&g_ts_ab_mu);
        }
        list = nxt;
    }
}
static void ts_heap_dtor(void* arg) {
    TautSlabHeap* h = (TautSlabHeap*)arg;
    if (!h) return;
    g_ts_tls_heap = NULL; g_ts_tls_exiting = 1;
    for (uint32_t c = 0u; c < TAUT_SLAB_NUM_CLASSES; c++) {
        ts_abandon_list(h->active[c], c); h->active[c] = NULL;
        ts_abandon_list(h->full_head[c], c); h->full_head[c] = h->full_tail[c] = NULL;
    }
    while (h->empty_pages) { TautSlabPage* p = h->empty_pages; h->empty_pages = p->next; p->next = NULL; ts_global_empty_push(p); }
    free(h);
}
#  if defined(_WIN32)
static INIT_ONCE g_ts_fls_once = INIT_ONCE_STATIC_INIT;
static DWORD g_ts_fls_idx = FLS_OUT_OF_INDEXES;
static void WINAPI ts_win_fls_dtor(void* p) { ts_heap_dtor(p); }
static BOOL CALLBACK ts_win_fls_init(PINIT_ONCE o, PVOID a, PVOID* c) { (void)o; (void)a; (void)c; g_ts_fls_idx = FlsAlloc(ts_win_fls_dtor); return TRUE; }
#  else
static pthread_once_t g_ts_key_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_ts_key;
static void ts_posix_key_init(void) { (void)pthread_key_create(&g_ts_key, ts_heap_dtor); }
#  endif
static TS_NOINLINE TautSlabHeap* ts_get_heap_slow(void) {
    if (TS_UNLIKELY(g_ts_tls_exiting)) return NULL;
#  if defined(_WIN32)
    InitOnceExecuteOnce(&g_ts_fls_once, ts_win_fls_init, NULL, NULL);
    TautSlabHeap* ex = (g_ts_fls_idx != FLS_OUT_OF_INDEXES) ? (TautSlabHeap*)FlsGetValue(g_ts_fls_idx) : NULL;
    if (ex) { g_ts_tls_heap = ex; return ex; }
    TautSlabHeap* h = (TautSlabHeap*)calloc(1u, sizeof(TautSlabHeap));
    if (h && g_ts_fls_idx != FLS_OUT_OF_INDEXES) (void)FlsSetValue(g_ts_fls_idx, h);
    g_ts_tls_heap = h; return h;
#  else
    pthread_once(&g_ts_key_once, ts_posix_key_init);
    TautSlabHeap* ex = (TautSlabHeap*)pthread_getspecific(g_ts_key);
    if (ex) { g_ts_tls_heap = ex; return ex; }
    TautSlabHeap* h = (TautSlabHeap*)calloc(1u, sizeof(TautSlabHeap));
    if (h) (void)pthread_setspecific(g_ts_key, h);
    g_ts_tls_heap = h; return h;
#  endif
}
static inline TautSlabHeap* ts_get_heap(void) {
    TautSlabHeap* h = g_ts_tls_heap; return TS_LIKELY(h != NULL) ? h : ts_get_heap_slow();
}
#else
static TautSlabHeap g_ts_st_heap;
static inline TautSlabHeap* ts_get_heap(void) { return &g_ts_st_heap; }
#endif

/* ===== Slow-Path Refill & Public Allocation / Free Entrypoints ===== */
static TS_NOINLINE void* ts_alloc_slow(TautSlabHeap* h, uint32_t c) {
    while (h->active[c] != NULL) {
        TautSlabPage* p = h->active[c];
        void* blk = ts_page_take_local(p);
        if (blk) return blk;
#ifdef TAUT_THREAD_SAFE
        if (ts_drain_remote(p) > 0u) {
            if (p->local_used == 0u) { p->local_free = NULL; p->bump_cur = (uint8_t*)p + TAUT_SLAB_HDR_SIZE; }
            if ((blk = ts_page_take_local(p)) != NULL) return blk;
        }
#endif
        ts_list_rem(&h->active[c], p);
        ts_full_push(h, c, p);
    }
#ifdef TAUT_THREAD_SAFE
    for (uint32_t k = 0u; k < TAUT_SLAB_FULL_SCAN_BUDGET && h->full_head[c] != NULL; k++) {
        TautSlabPage* fp = h->full_head[c];
        if ((TS_LD_UPTR_RLX(&fp->thread_free) & TAUT_SLAB_TF_PTR_MASK) != 0u) {
            ts_full_rem(h, c, fp);
            (void)ts_drain_remote(fp);
            ts_list_push(&h->active[c], fp);
            if (fp->local_used == 0u) { fp->local_free = NULL; fp->bump_cur = (uint8_t*)fp + TAUT_SLAB_HDR_SIZE; }
            void* blk = ts_page_take_local(fp);
            if (blk) return blk;
        } else if (fp != h->full_tail[c]) {
            ts_full_rem(h, c, fp); ts_full_push(h, c, fp);
        } else break;
    }
    if (TS_LD32_RLX(&g_ts_ab_count[c]) > 0) {
        ts_mu_lock(&g_ts_ab_mu);
        TautSlabPage* ap = g_ts_ab_head[c];
        if (ap && (ap->local_free != NULL || ap->bump_cur < ap->bump_end)) {
            ts_ab_rem(c, ap);
            TS_ST32_REL(&g_ts_ab_count[c], g_ts_ab_count[c] - 1);
            TS_ST_PTR_REL(&ap->owner_heap, h);
            TS_ST_UPTR_REL(&ap->thread_free, (uintptr_t)0u);
            ts_mu_unlock(&g_ts_ab_mu);
            ap->in_full_list = 0u; ts_hot_put(h, ap); ts_list_push(&h->active[c], ap);
            return ts_page_take_local(ap);
        }
        ts_mu_unlock(&g_ts_ab_mu);
    }
#endif
    TautSlabPage* fresh = h->empty_pages;
    if (fresh) { h->empty_pages = fresh->next; fresh->next = NULL; h->empty_count--; }
    else if ((fresh = ts_global_empty_pop()) == NULL) {
        void* raw = ts_os_alloc_page();
        if (TS_UNLIKELY(!raw)) return malloc((size_t)g_taut_slab_class_size[c]);
        if (TS_UNLIKELY(!ts_dir_set(raw))) { ts_os_free_page(raw); return malloc((size_t)g_taut_slab_class_size[c]); }
        fresh = (TautSlabPage*)raw;
    }
    ts_page_init(fresh, h, c);
    ts_list_push(&h->active[c], fresh);
    return ts_page_take_local(fresh);
}

static inline void* taut_slab_alloc(size_t bytes) {
    if (TS_UNLIKELY(bytes > TAUT_SLAB_MAX_BYTES)) return malloc(bytes);
    uint32_t c = (uint32_t)g_taut_slab_size_to_cls[(bytes + 7u) >> 3];
    TautSlabHeap* h = ts_get_heap();
#ifdef TAUT_THREAD_SAFE
    if (TS_UNLIKELY(!h)) return malloc((size_t)g_taut_slab_class_size[c]);
#endif
    TautSlabPage* p = h->active[c];
    if (TS_LIKELY(p != NULL)) {
        void* blk = ts_page_take_local(p);
        if (TS_LIKELY(blk != NULL)) return blk;
    }
    return ts_alloc_slow(h, c);
}

static inline void* taut_slab_calloc(size_t bytes) {
    if (TS_UNLIKELY(bytes > TAUT_SLAB_MAX_BYTES)) return calloc(1u, bytes);
    void* p = taut_slab_alloc(bytes);
    if (TS_LIKELY(p != NULL)) {
        if (TS_LIKELY(bytes <= 64u && (bytes & 7u) == 0u)) {
            uint64_t* w = (uint64_t*)p;
            for (size_t i = 0u, nw = bytes >> 3; i < nw; i++) w[i] = 0ULL;
        } else {
            memset(p, 0, bytes);
        }
    }
    return p;
}

#ifdef TAUT_THREAD_SAFE
static TS_NOINLINE void ts_free_remote(TautSlabPage* page, void* p) {
    for (;;) {
        uintptr_t old_tf = TS_LD_UPTR_ACQ(&page->thread_free);
        if (TS_LIKELY((old_tf & TAUT_SLAB_TF_ABANDONED) == 0u)) {
            *(void**)p = (void*)(old_tf & TAUT_SLAB_TF_PTR_MASK);
            if (TS_LIKELY(TS_CAS_UPTR(&page->thread_free, &old_tf, (uintptr_t)p))) return; /* ZERO post-CAS touch! */
            continue;
        }
        ts_mu_lock(&g_ts_ab_mu);
        if ((TS_LD_UPTR_ACQ(&page->thread_free) & TAUT_SLAB_TF_ABANDONED) == 0u) {
            ts_mu_unlock(&g_ts_ab_mu); continue;
        }
        uint32_t c = (uint32_t)page->size_class;
        int was_full = (page->local_free == NULL && page->bump_cur >= page->bump_end);
        *(void**)p = page->local_free; page->local_free = p;
        if (--page->local_used == 0u) {
            ts_ab_rem(c, page);
            TS_ST32_REL(&g_ts_ab_count[c], g_ts_ab_count[c] - 1);
            TS_ST_PTR_REL(&page->owner_heap, NULL);
            TS_ST_UPTR_REL(&page->thread_free, (uintptr_t)0u);
            ts_mu_unlock(&g_ts_ab_mu);
            ts_global_empty_push(page); return;
        }
        if (was_full && page != g_ts_ab_head[c]) { ts_ab_rem(c, page); ts_ab_push(c, page, 1); }
        ts_mu_unlock(&g_ts_ab_mu); return;
    }
}
#endif

static TS_NOINLINE void ts_free_local_slow(TautSlabHeap* my, TautSlabPage* page, uint32_t used) {
    uint32_t c = (uint32_t)page->size_class;
    if (page->in_full_list) {
        ts_full_rem(my, c, page); ts_list_push(&my->active[c], page);
    }
    if (used == 0u) {
        if (page == my->active[c] && page->next == NULL && page->prev == NULL) {
            page->local_free = NULL; page->bump_cur = (uint8_t*)page + TAUT_SLAB_HDR_SIZE;
        } else {
            ts_list_rem(&my->active[c], page); ts_retire_empty(my, page);
        }
    }
}

static TS_NOINLINE void ts_free_miss(void* p, TautSlabPage* page, TautSlabHeap* my) {
    if (TS_UNLIKELY(!taut_slab_contains(p))) { free(p); return; }
    if (TS_UNLIKELY(((uintptr_t)p & (uintptr_t)TAUT_SLAB_PAGE_MASK) < (uintptr_t)TAUT_SLAB_HDR_SIZE)) return;
#ifdef TAUT_THREAD_SAFE
    TautSlabHeap* own = TS_LD_PTR_RLX(TautSlabHeap, &page->owner_heap);
    if (TS_UNLIKELY(own != my || !my)) { ts_free_remote(page, p); return; }
#endif
    ts_hot_put(my, page);
    *(void**)p = page->local_free; page->local_free = p;
    uint32_t used = --page->local_used;
    if (TS_UNLIKELY(page->in_full_list || (used == 0u && (page->next != NULL || page->prev != NULL))))
        ts_free_local_slow(my, page, used);
}

static inline void taut_slab_free(void* p) {
    if (TS_UNLIKELY(!p)) return;
    uintptr_t a = (uintptr_t)p;
    TautSlabPage* page = (TautSlabPage*)(a & ~(uintptr_t)TAUT_SLAB_PAGE_MASK);
#ifdef TAUT_THREAD_SAFE
    TautSlabHeap* my = g_ts_tls_heap;
#else
    TautSlabHeap* my = &g_ts_st_heap;
#endif
    if (TS_LIKELY(my && my->hot_pages[(a >> TAUT_SLAB_PAGE_SHIFT) & 15u] == page
                  && (a & (uintptr_t)TAUT_SLAB_PAGE_MASK) >= (uintptr_t)TAUT_SLAB_HDR_SIZE)) {
        *(void**)p = page->local_free; page->local_free = p;
        uint32_t used = --page->local_used;
        if (TS_UNLIKELY(page->in_full_list || (used == 0u && (page->next != NULL || page->prev != NULL))))
            ts_free_local_slow(my, page, used);
        return;
    }
    ts_free_miss(p, page, my);
}
#endif /* TAUT_SLAB_DISABLED */
#endif /* TAUT_SLAB_H_INCLUDED */
