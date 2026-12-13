/* ===== Taut Single-Source Dynamic Test Coverage Runtime (C11, H11) =====
 * Shared by Cranelift JIT (`taut-rt`), Native LLVM AOT (`taut-llvm`), and Kova (`taut-kova`).
 *
 * Lock-free 2-level chunked counter table (up to 4,194,304 coverage sites):
 *   - Hot path: single atomic pointer load + atomic fetch_add on uint64_t slot
 *   - Cold path (first hit in a 1024-site chunk): tiny spinlock allocates zeroed chunk
 *   - On process exit (`atexit`), if `TAUT_COV_OUT` is set and non-empty, appends
 *     `<site_id> <count>\n` lines so multi-invocation test binaries accumulate cleanly.
 */

#ifndef TAUT_COV_C_INCLUDED
#define TAUT_COV_C_INCLUDED 1

#if !defined(TAUT_TARGET_WASM32) && !defined(TAUT_TARGET_FREESTANDING)

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if defined(_MSC_VER)
#  include <intrin.h>
#  define TAUT_COV_LOAD_PTR(p)     ((uint64_t*)_InterlockedCompareExchangePointer((void* volatile*)(p), NULL, NULL))
#  define TAUT_COV_STORE_PTR(p, v) ((void)_InterlockedExchangePointer((void* volatile*)(p), (void*)(v)))
#  if defined(_M_IX86)
static __inline void taut_cov_inc64(volatile uint64_t* p) {
    long long old = _InterlockedCompareExchange64((volatile long long*)p, 0, 0);
    for (;;) {
        long long prev = _InterlockedCompareExchange64((volatile long long*)p, old + 1, old);
        if (prev == old) break;
        old = prev;
    }
}
static __inline uint64_t taut_cov_load64(const volatile uint64_t* p) {
    return (uint64_t)_InterlockedCompareExchange64((volatile long long*)p, 0, 0);
}
static __inline void taut_cov_store64(volatile uint64_t* p, uint64_t v) {
    long long old = _InterlockedCompareExchange64((volatile long long*)p, 0, 0);
    for (;;) {
        long long prev = _InterlockedCompareExchange64((volatile long long*)p, (long long)v, old);
        if (prev == old) break;
        old = prev;
    }
}
#  else
#    define taut_cov_inc64(p)      ((void)_InterlockedIncrement64((volatile long long*)(p)))
#    define taut_cov_load64(p)     ((uint64_t)__iso_volatile_load64((const volatile __int64*)(p)))
#    define taut_cov_store64(p, v) (__iso_volatile_store64((volatile __int64*)(p), (__int64)(v)))
#  endif
static volatile long g_taut_cov_lock = 0;
static volatile long g_taut_cov_atexit_reg = 0;
static __inline void taut_cov_lock(void) {
    while (_InterlockedExchange(&g_taut_cov_lock, 1) != 0) {}
}
static __inline void taut_cov_unlock(void) {
    _InterlockedExchange(&g_taut_cov_lock, 0);
}
static __inline int taut_cov_claim_atexit(void) {
    return _InterlockedExchange(&g_taut_cov_atexit_reg, 1) == 0;
}
#else
#  define TAUT_COV_LOAD_PTR(p)     __atomic_load_n((p), __ATOMIC_ACQUIRE)
#  define TAUT_COV_STORE_PTR(p, v) __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#  define taut_cov_inc64(p)        ((void)__atomic_fetch_add((p), 1ULL, __ATOMIC_RELAXED))
#  define taut_cov_load64(p)       __atomic_load_n((p), __ATOMIC_ACQUIRE)
#  define taut_cov_store64(p, v)   __atomic_store_n((p), (v), __ATOMIC_RELEASE)
static volatile int g_taut_cov_lock = 0;
static volatile int g_taut_cov_atexit_reg = 0;
static inline void taut_cov_lock(void) {
    while (__atomic_exchange_n(&g_taut_cov_lock, 1, __ATOMIC_ACQUIRE) != 0) {}
}
static inline void taut_cov_unlock(void) {
    __atomic_store_n(&g_taut_cov_lock, 0, __ATOMIC_RELEASE);
}
static inline int taut_cov_claim_atexit(void) {
    return __atomic_exchange_n(&g_taut_cov_atexit_reg, 1, __ATOMIC_ACQ_REL) == 0;
}
#endif

#define TAUT_COV_CHUNK_SHIFT 10
#define TAUT_COV_CHUNK_SIZE  (1 << TAUT_COV_CHUNK_SHIFT)
#define TAUT_COV_MAX_CHUNKS  4096
#define TAUT_COV_MAX_SITES   (TAUT_COV_MAX_CHUNKS * TAUT_COV_CHUNK_SIZE)

static uint64_t* g_taut_cov_chunks[TAUT_COV_MAX_CHUNKS];
static int64_t g_taut_cov_max_chunk = -1;

static void taut_cov_flush_atexit(void) {
    const char* out_path = getenv("TAUT_COV_OUT");
    if (!out_path || !out_path[0]) {
        return;
    }
    FILE* f = fopen(out_path, "a");
    if (!f) {
        return;
    }
    taut_cov_lock();
    int64_t max_c = g_taut_cov_max_chunk;
    taut_cov_unlock();
    for (int64_t c = 0; c <= max_c && c < TAUT_COV_MAX_CHUNKS; c++) {
        uint64_t* chunk = TAUT_COV_LOAD_PTR(&g_taut_cov_chunks[c]);
        if (!chunk) continue;
        for (int64_t i = 0; i < TAUT_COV_CHUNK_SIZE; i++) {
            uint64_t cnt = taut_cov_load64(&chunk[i]);
            if (cnt > 0) {
                int64_t site_id = (c << TAUT_COV_CHUNK_SHIFT) | i;
                fprintf(f, "%lld %llu\n", (long long)site_id, (unsigned long long)cnt);
            }
        }
    }
    fclose(f);
}

void taut_cov_hit(int64_t site_id) {
    if (site_id < 0 || site_id >= TAUT_COV_MAX_SITES) {
        return;
    }
    int64_t chunk_idx = site_id >> TAUT_COV_CHUNK_SHIFT;
    int64_t offset = site_id & (TAUT_COV_CHUNK_SIZE - 1);
    uint64_t* chunk = TAUT_COV_LOAD_PTR(&g_taut_cov_chunks[chunk_idx]);
    if (!chunk) {
        if (taut_cov_claim_atexit()) {
            atexit(taut_cov_flush_atexit);
        }
        taut_cov_lock();
        chunk = TAUT_COV_LOAD_PTR(&g_taut_cov_chunks[chunk_idx]);
        if (!chunk) {
            chunk = (uint64_t*)calloc(TAUT_COV_CHUNK_SIZE, sizeof(uint64_t));
            if (chunk) {
                TAUT_COV_STORE_PTR(&g_taut_cov_chunks[chunk_idx], chunk);
                if (chunk_idx > g_taut_cov_max_chunk) {
                    g_taut_cov_max_chunk = chunk_idx;
                }
            }
        }
        taut_cov_unlock();
        if (!chunk) return;
    }
    taut_cov_inc64(&chunk[offset]);
}

void taut_cov_reset(void) {
    taut_cov_lock();
    int64_t max_c = g_taut_cov_max_chunk;
    for (int64_t c = 0; c <= max_c && c < TAUT_COV_MAX_CHUNKS; c++) {
        uint64_t* chunk = TAUT_COV_LOAD_PTR(&g_taut_cov_chunks[c]);
        if (!chunk) continue;
        for (int64_t i = 0; i < TAUT_COV_CHUNK_SIZE; i++) {
            taut_cov_store64(&chunk[i], 0ULL);
        }
    }
    taut_cov_unlock();
}

int64_t taut_cov_max_site(void) {
    taut_cov_lock();
    int64_t max_c = g_taut_cov_max_chunk;
    taut_cov_unlock();
    if (max_c < 0) return 0;
    return (max_c + 1) << TAUT_COV_CHUNK_SHIFT;
}

uint64_t taut_cov_get(int64_t site_id) {
    if (site_id < 0 || site_id >= TAUT_COV_MAX_SITES) return 0;
    int64_t chunk_idx = site_id >> TAUT_COV_CHUNK_SHIFT;
    uint64_t* chunk = TAUT_COV_LOAD_PTR(&g_taut_cov_chunks[chunk_idx]);
    if (!chunk) return 0;
    return taut_cov_load64(&chunk[site_id & (TAUT_COV_CHUNK_SIZE - 1)]);
}

#endif /* !TAUT_TARGET_WASM32 && !TAUT_TARGET_FREESTANDING */
#endif /* TAUT_COV_C_INCLUDED */
