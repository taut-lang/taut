
/* ===== Taut Cross-OS (POSIX + Win32) Multi-Threading, Atomics, Mutex & MPMC Channel =====
 * Single source of truth shared by Cranelift JIT (`crates/taut-rt/build.rs`, -DTAUT_JIT_RUNTIME
 * -DTAUT_INCLUDE_SYNC) and Native LLVM AOT (`crates/taut-llvm`, `taut_rt_src::SYNC_C_SRC`).
 */
#ifndef TAUT_SYNC_INCLUDED
#  define TAUT_SYNC_INCLUDED 1
#endif
#undef TAUT_ENTER_BLOCKING
#undef TAUT_EXIT_BLOCKING
#define TAUT_ENTER_BLOCKING() taut_sched_enter_blocking()
#define TAUT_EXIT_BLOCKING()  taut_sched_exit_blocking()
#if defined(_MSC_VER) && !defined(__clang__)
#  include <intrin.h>
#  define TAUT_ALIGNED_STRUCT(N) __declspec(align(N)) struct
#  define TAUT_ALIGNED_VAR(N)    __declspec(align(N))
#  define TAUT_CPU_PAUSE()       YieldProcessor()
#  define TN_ATOM_RELAXED 0
#  define TN_ATOM_ACQUIRE 1
#  define TN_ATOM_RELEASE 2
#  define TN_ATOM_ACQ_REL 3
#  define TN_ATOM_SEQ_CST 4
static __inline int64_t tn_atom_load_i64(volatile int64_t* p, int ord) {
    (void)ord;
    return (int64_t)_InterlockedCompareExchange64((volatile long long*)p, 0, 0);
}
static __inline void tn_atom_store_i64(volatile int64_t* p, int64_t v, int ord) {
    (void)ord;
#  if defined(_M_IX86)
    (void)taut_msvc_x86_xchg64((volatile long long*)p, (long long)v);
#  else
    (void)_InterlockedExchange64((volatile long long*)p, (long long)v);
#  endif
}
static __inline int64_t tn_atom_fetch_add_i64(volatile int64_t* p, int64_t d, int ord) {
    (void)ord;
#  if defined(_M_IX86)
    return (int64_t)taut_msvc_x86_xadd64((volatile long long*)p, (long long)d);
#  else
    return (int64_t)_InterlockedExchangeAdd64((volatile long long*)p, (long long)d);
#  endif
}
static __inline int64_t tn_atom_fetch_sub_i64(volatile int64_t* p, int64_t d, int ord) {
    (void)ord;
#  if defined(_M_IX86)
    return (int64_t)taut_msvc_x86_xadd64((volatile long long*)p, -(long long)d);
#  else
    return (int64_t)_InterlockedExchangeAdd64((volatile long long*)p, -(long long)d);
#  endif
}
static __inline int64_t tn_atom_sub_fetch_i64(volatile int64_t* p, int64_t d, int ord) {
    (void)ord;
#  if defined(_M_IX86)
    return (int64_t)(taut_msvc_x86_xadd64((volatile long long*)p, -(long long)d) - (long long)d);
#  else
    return (int64_t)(_InterlockedExchangeAdd64((volatile long long*)p, -(long long)d) - (long long)d);
#  endif
}
static __inline int64_t tn_atom_xchg_i64(volatile int64_t* p, int64_t v, int ord) {
    (void)ord;
#  if defined(_M_IX86)
    return (int64_t)taut_msvc_x86_xchg64((volatile long long*)p, (long long)v);
#  else
    return (int64_t)_InterlockedExchange64((volatile long long*)p, (long long)v);
#  endif
}
static __inline int tn_atom_cas_i64(volatile int64_t* p, int64_t* exp, int64_t des, int s_ord, int f_ord) {
    (void)s_ord; (void)f_ord;
    long long old = (long long)*exp;
    long long prev = _InterlockedCompareExchange64((volatile long long*)p, (long long)des, old);
    if (prev == old) return 1;
    *exp = (int64_t)prev;
    return 0;
}
static __inline uint64_t tn_atom_load_u64(volatile uint64_t* p, int ord) {
    (void)ord;
    return (uint64_t)_InterlockedCompareExchange64((volatile long long*)p, 0, 0);
}
static __inline void tn_atom_store_u64(volatile uint64_t* p, uint64_t v, int ord) {
    (void)ord;
#  if defined(_M_IX86)
    (void)taut_msvc_x86_xchg64((volatile long long*)p, (long long)v);
#  else
    (void)_InterlockedExchange64((volatile long long*)p, (long long)v);
#  endif
}
static __inline uint64_t tn_atom_fetch_add_u64(volatile uint64_t* p, uint64_t d, int ord) {
    (void)ord;
#  if defined(_M_IX86)
    return (uint64_t)taut_msvc_x86_xadd64((volatile long long*)p, (long long)d);
#  else
    return (uint64_t)_InterlockedExchangeAdd64((volatile long long*)p, (long long)d);
#  endif
}
static __inline int32_t tn_atom_load_i32(volatile int32_t* p, int ord) {
    (void)ord;
    return (int32_t)_InterlockedCompareExchange((volatile long*)p, 0, 0);
}
static __inline void tn_atom_store_i32(volatile int32_t* p, int32_t v, int ord) {
    (void)ord;
    (void)_InterlockedExchange((volatile long*)p, (long)v);
}
static __inline int32_t tn_atom_fetch_add_i32(volatile int32_t* p, int32_t d, int ord) {
    (void)ord;
    return (int32_t)_InterlockedExchangeAdd((volatile long*)p, (long)d);
}
static __inline int32_t tn_atom_sub_fetch_i32(volatile int32_t* p, int32_t d, int ord) {
    (void)ord;
    return (int32_t)(_InterlockedExchangeAdd((volatile long*)p, -(long)d) - (long)d);
}
static __inline int32_t tn_atom_xchg_i32(volatile int32_t* p, int32_t v, int ord) {
    (void)ord;
    return (int32_t)_InterlockedExchange((volatile long*)p, (long)v);
}
static __inline int tn_atom_cas_i32(volatile int32_t* p, int32_t* exp, int32_t des, int s_ord, int f_ord) {
    (void)s_ord; (void)f_ord;
    long old = (long)*exp;
    long prev = _InterlockedCompareExchange((volatile long*)p, (long)des, old);
    if (prev == old) return 1;
    *exp = (int32_t)prev;
    return 0;
}
static __inline uint32_t tn_atom_load_u32(volatile uint32_t* p, int ord) {
    (void)ord;
    return (uint32_t)_InterlockedCompareExchange((volatile long*)p, 0, 0);
}
static __inline void tn_atom_store_u32(volatile uint32_t* p, uint32_t v, int ord) {
    (void)ord;
    (void)_InterlockedExchange((volatile long*)p, (long)v);
}
static __inline void* tn_atom_load_ptr_raw(void* volatile* p, int ord) {
    (void)ord;
    return _InterlockedCompareExchangePointer(p, NULL, NULL);
}
static __inline void tn_atom_store_ptr_raw(void* volatile* p, void* v, int ord) {
    (void)ord;
    (void)_InterlockedExchangePointer(p, v);
}
#  define tn_atom_load_ptr(T, p, ord)    ((T*)tn_atom_load_ptr_raw((void* volatile*)(p), (ord)))
#  define tn_atom_store_ptr(p, v, ord)   tn_atom_store_ptr_raw((void* volatile*)(p), (void*)(v), (ord))
#else
#  define TAUT_ALIGNED_STRUCT(N) struct __attribute__((aligned(N)))
#  define TAUT_ALIGNED_VAR(N)    __attribute__((aligned(N)))
#  if defined(__aarch64__)
#    define TAUT_CPU_PAUSE()     __asm__ __volatile__("yield" ::: "memory")
#  elif defined(__x86_64__)
#    define TAUT_CPU_PAUSE()     __asm__ __volatile__("pause" ::: "memory")
#  else
#    define TAUT_CPU_PAUSE()     ((void)sched_yield())
#  endif
#  define TN_ATOM_RELAXED __ATOMIC_RELAXED
#  define TN_ATOM_ACQUIRE __ATOMIC_ACQUIRE
#  define TN_ATOM_RELEASE __ATOMIC_RELEASE
#  define TN_ATOM_ACQ_REL __ATOMIC_ACQ_REL
#  define TN_ATOM_SEQ_CST __ATOMIC_SEQ_CST
#  define tn_atom_load_i64(p, ord)              __atomic_load_n((p), (ord))
#  define tn_atom_store_i64(p, v, ord)          __atomic_store_n((p), (v), (ord))
#  define tn_atom_fetch_add_i64(p, d, ord)      __atomic_fetch_add((p), (d), (ord))
#  define tn_atom_fetch_sub_i64(p, d, ord)      __atomic_fetch_sub((p), (d), (ord))
#  define tn_atom_sub_fetch_i64(p, d, ord)      __atomic_sub_fetch((p), (d), (ord))
#  define tn_atom_xchg_i64(p, v, ord)           __atomic_exchange_n((p), (v), (ord))
#  define tn_atom_cas_i64(p, e, d, so, fo)      __atomic_compare_exchange_n((p), (e), (d), 0, (so), (fo))
#  define tn_atom_load_u64(p, ord)              __atomic_load_n((p), (ord))
#  define tn_atom_store_u64(p, v, ord)          __atomic_store_n((p), (v), (ord))
#  define tn_atom_fetch_add_u64(p, d, ord)      __atomic_fetch_add((p), (d), (ord))
#  define tn_atom_load_i32(p, ord)              __atomic_load_n((p), (ord))
#  define tn_atom_store_i32(p, v, ord)          __atomic_store_n((p), (v), (ord))
#  define tn_atom_fetch_add_i32(p, d, ord)      __atomic_fetch_add((p), (d), (ord))
#  define tn_atom_sub_fetch_i32(p, d, ord)      __atomic_sub_fetch((p), (d), (ord))
#  define tn_atom_xchg_i32(p, v, ord)           __atomic_exchange_n((p), (v), (ord))
#  define tn_atom_cas_i32(p, e, d, so, fo)      __atomic_compare_exchange_n((p), (e), (d), 0, (so), (fo))
#  define tn_atom_load_u32(p, ord)              __atomic_load_n((p), (ord))
#  define tn_atom_store_u32(p, v, ord)          __atomic_store_n((p), (v), (ord))
#  define tn_atom_load_ptr(T, p, ord)           __atomic_load_n((p), (ord))
#  define tn_atom_store_ptr(p, v, ord)          __atomic_store_n((p), (v), (ord))
#endif

#ifdef TAUT_JIT_RUNTIME
/* Host JIT context propagation hooks (`crates/taut-rt/src/systems.rs`):
 * keeps the Cranelift JIT executable arena mapped and propagates the active `JitExecState`
 * across OS threads (`taut_thread_spawn`) and M:N scheduler tasks (`taut_sched_spawn`). */
extern void* taut_jit_capture_ctx(void);
extern void* taut_jit_enter_ctx(void* ctx);
extern void  taut_jit_leave_ctx(void* guard);
extern void  taut_jit_drop_ctx(void* ctx);
#endif

#if defined(_WIN32)
#  ifndef TAUT_WIN_PTHREAD_COMPAT
#    define TAUT_WIN_PTHREAD_COMPAT 1
#    ifndef WIN32_LEAN_AND_MEAN
#      define WIN32_LEAN_AND_MEAN
#    endif
#    include <windows.h>
typedef HANDLE pthread_t;
typedef SRWLOCK pthread_mutex_t;
#    define PTHREAD_MUTEX_INITIALIZER SRWLOCK_INIT
typedef CONDITION_VARIABLE pthread_cond_t;
#    define PTHREAD_COND_INITIALIZER CONDITION_VARIABLE_INIT
typedef INIT_ONCE pthread_once_t;
#    define PTHREAD_ONCE_INIT INIT_ONCE_STATIC_INIT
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
static inline int pthread_key_create(pthread_key_t* k, void (*dtor)(void*)) {
#    if defined(_WIN64)
    DWORD id = FlsAlloc((PFLS_CALLBACK_FUNCTION)(uintptr_t)dtor);
    if (id == FLS_OUT_OF_INDEXES) return -1;
#    else
    (void)dtor;
    DWORD id = TlsAlloc();
    if (id == TLS_OUT_OF_INDEXES) return -1;
#    endif
    k->idx = id;
    return 0;
}
static inline void* pthread_getspecific(pthread_key_t k) {
#    if defined(_WIN64)
    return FlsGetValue(k.idx);
#    else
    return TlsGetValue(k.idx);
#    endif
}
static inline int pthread_setspecific(pthread_key_t k, const void* val) {
#    if defined(_WIN64)
    return FlsSetValue(k.idx, (PVOID)(uintptr_t)val) ? 0 : -1;
#    else
    return TlsSetValue(k.idx, (LPVOID)(uintptr_t)val) ? 0 : -1;
#    endif
}
static inline int sched_yield(void) { SwitchToThread(); return 0; }
#  endif
#else
#  include <errno.h>
#  include <pthread.h>
#  include <time.h>
#  include <unistd.h>
#endif

#ifndef TAUT_RT_PURE_TAUT_SYNC
typedef struct {
    int64_t closure;
    int64_t result;
    pthread_t th;
#ifdef TAUT_JIT_RUNTIME
    void* jit_ctx;
#endif
} TautThreadRec;

static void* taut_thread_trampoline(void* arg) {
    TautThreadRec* tr = (TautThreadRec*)arg;
#ifdef TAUT_JIT_RUNTIME
    void* jit_guard = taut_jit_enter_ctx(tr->jit_ctx);
    tr->jit_ctx = NULL;
#endif
    int64_t cl = tr->closure;
    int64_t fn_addr = ((TautObj*)(uintptr_t)cl)->fields[0];
    int64_t res = 0;
    if (fn_addr != 0) {
        int64_t (*fn)(int64_t) = (int64_t (*)(int64_t))(uintptr_t)fn_addr;
        res = fn(cl);
    }
    taut_rc_dec(cl);
    tr->result = res;
#ifdef TAUT_JIT_RUNTIME
    taut_jit_leave_ctx(jit_guard);
#endif
    return NULL;
}

int64_t taut_thread_spawn(int64_t closure_ptr) {
    if (closure_ptr == 0) return 0;
    taut_rc_mark_shared(closure_ptr);
    TautThreadRec* tr = (TautThreadRec*)calloc(1, sizeof(TautThreadRec));
    if (!tr) return 0;
    tr->closure = taut_rc_inc(closure_ptr);
#ifdef TAUT_JIT_RUNTIME
    tr->jit_ctx = taut_jit_capture_ctx();
#endif
    if (pthread_create(&tr->th, NULL, taut_thread_trampoline, tr) != 0) {
#ifdef TAUT_JIT_RUNTIME
        taut_jit_drop_ctx(tr->jit_ctx);
#endif
        taut_rc_dec(tr->closure);
        free(tr);
        return 0;
    }
    return (int64_t)(uintptr_t)tr;
}

void taut_sched_enter_blocking(void);
void taut_sched_exit_blocking(void);

int64_t taut_thread_join(int64_t handle) {
    if (handle == 0) return 0;
    TautThreadRec* tr = (TautThreadRec*)(uintptr_t)handle;
    TAUT_ENTER_BLOCKING();
    pthread_join(tr->th, NULL);
    TAUT_EXIT_BLOCKING();
    int64_t res = tr->result;
    free(tr);
    return res;
}

int64_t taut_thread_sleep_ms(int64_t ms) {
    if (ms > 0) {
        TAUT_ENTER_BLOCKING();
#if defined(_WIN32)
        Sleep((DWORD)ms);
#else
        struct timespec ts;
        ts.tv_sec = ms / 1000;
        ts.tv_nsec = (ms % 1000) * 1000000L;
        nanosleep(&ts, NULL);
#endif
        TAUT_EXIT_BLOCKING();
    }
    return 0;
}
#else
typedef struct { int64_t (*fn)(int64_t); int64_t arg; pthread_t th; } TautOsJoinArg;
static void* taut_os_join_trampoline(void* p) {
    TautOsJoinArg* a = (TautOsJoinArg*)p;
    if (a->fn) (void)a->fn(a->arg);
    return NULL;
}
int64_t taut_os_thread_spawn_joinable_abi(int64_t fn_ptr, int64_t arg) {
    TautOsJoinArg* a = (TautOsJoinArg*)malloc(sizeof(TautOsJoinArg));
    if (!a) return 0;
    a->fn = (int64_t (*)(int64_t))(uintptr_t)fn_ptr; a->arg = arg;
    if (pthread_create(&a->th, NULL, taut_os_join_trampoline, a) != 0) { free(a); return 0; }
    return (int64_t)(uintptr_t)a;
}
void taut_os_thread_join_abi(int64_t h) {
    if (!h) return;
    TautOsJoinArg* a = (TautOsJoinArg*)(uintptr_t)h;
    pthread_join(a->th, NULL);
    free(a);
}
void taut_os_sleep_ms_abi(int64_t ms) {
#if defined(_WIN32)
    Sleep((DWORD)ms);
#else
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
#endif
}
extern void taut_sched_enter_blocking(void);
extern void taut_sched_exit_blocking(void);
#endif

int64_t taut_thread_hw_concurrency(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return si.dwNumberOfProcessors > 0 ? (int64_t)si.dwNumberOfProcessors : 1;
#else
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return n > 0 ? (int64_t)n : 1;
#endif
}

#ifndef TAUT_RT_PURE_TAUT_CORE
static inline int taut_decode_ord(int64_t o) {
    switch (o) {
        case 0: return TN_ATOM_RELAXED;
        case 1: return TN_ATOM_ACQUIRE;
        case 2: return TN_ATOM_RELEASE;
        case 3: return TN_ATOM_ACQ_REL;
        default: return TN_ATOM_SEQ_CST;
    }
}
static inline int taut_decode_load_ord(int64_t o) {
    if (o == 0) return TN_ATOM_RELAXED;
    if (o == 1 || o == 3) return TN_ATOM_ACQUIRE;
    return TN_ATOM_SEQ_CST;
}
static inline int taut_decode_store_ord(int64_t o) {
    if (o == 0) return TN_ATOM_RELAXED;
    if (o == 2 || o == 3) return TN_ATOM_RELEASE;
    return TN_ATOM_SEQ_CST;
}

int64_t taut_atomic_new(int64_t init_val) {
    TautObj* obj = taut_rc_alloc_raw(13, 1, 1);
    tn_atom_store_i64(&obj->fields[0], init_val, TN_ATOM_SEQ_CST);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_atomic_load(int64_t a, int64_t ord) {
    if (a == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)a;
    return tn_atom_load_i64(&obj->fields[0], taut_decode_load_ord(ord));
}

int64_t taut_atomic_store(int64_t a, int64_t val, int64_t ord) {
    if (a == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)a;
    tn_atom_store_i64(&obj->fields[0], val, taut_decode_store_ord(ord));
    return 0;
}

int64_t taut_atomic_fetch_add(int64_t a, int64_t delta, int64_t ord) {
    if (a == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)a;
    return tn_atom_fetch_add_i64(&obj->fields[0], delta, taut_decode_ord(ord));
}

int64_t taut_atomic_fetch_sub(int64_t a, int64_t delta, int64_t ord) {
    if (a == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)a;
    return tn_atom_fetch_sub_i64(&obj->fields[0], delta, taut_decode_ord(ord));
}

int64_t taut_atomic_cas(int64_t a, int64_t expected, int64_t desired, int64_t ord) {
    if (a == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)a;
    int64_t exp = expected;
    return tn_atom_cas_i64(&obj->fields[0], &exp, desired, taut_decode_ord(ord), taut_decode_load_ord(ord)) ? 1 : 0;
}

int64_t taut_atomic_swap(int64_t a, int64_t val, int64_t ord) {
    if (a == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)a;
    return tn_atom_xchg_i64(&obj->fields[0], val, taut_decode_ord(ord));
}
#endif

#ifndef TAUT_RT_PURE_TAUT_SYNC
void taut_drop_mutex_handle(int64_t raw) {
    if (raw != 0) {
        pthread_mutex_t* mu = (pthread_mutex_t*)(uintptr_t)raw;
        pthread_mutex_destroy(mu);
        free(mu);
    }
}

int64_t taut_mutex_new(int64_t init_val, int64_t elem_is_rc) {
    pthread_mutex_t* mu = (pthread_mutex_t*)malloc(sizeof(pthread_mutex_t));
    pthread_mutex_init(mu, NULL);
    TautObj* obj = taut_rc_alloc_raw(14, 2, 2);
    if (elem_is_rc != 0) {
        obj->rc_mask = 2;
        if (init_val != 0) { taut_rc_mark_shared(init_val); taut_rc_inc(init_val); }
    }
    obj->fields[0] = (int64_t)(uintptr_t)mu;
    obj->fields[1] = init_val;
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_mutex_lock(int64_t m) {
    if (m != 0) {
        pthread_mutex_t* mu = (pthread_mutex_t*)(uintptr_t)((TautObj*)(uintptr_t)m)->fields[0];
        if (TAUT_UNLIKELY(pthread_mutex_trylock(mu) != 0)) {
            TAUT_ENTER_BLOCKING();
            pthread_mutex_lock(mu);
            TAUT_EXIT_BLOCKING();
        }
    }
    return 0;
}

int64_t taut_mutex_unlock(int64_t m) {
    if (m != 0) {
        pthread_mutex_unlock((pthread_mutex_t*)(uintptr_t)((TautObj*)(uintptr_t)m)->fields[0]);
    }
    return 0;
}

int64_t taut_mutex_get(int64_t m) {
    if (m == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)m;
    int64_t v = obj->fields[1];
    if ((obj->rc_mask & 2) && v != 0) taut_rc_inc(v);
    return v;
}

int64_t taut_mutex_set(int64_t m, int64_t val) {
    if (m == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)m;
    int is_rc = (obj->rc_mask & 2) != 0;
    int64_t old = obj->fields[1];
    if (is_rc && val != 0) { taut_rc_mark_shared(val); taut_rc_inc(val); }
    obj->fields[1] = val;
    if (is_rc && old != 0) taut_rc_dec(old);
    return 0;
}

typedef struct TautChanNode {
    int64_t val;
    struct TautChanNode* next;
} TautChanNode;

/* Kernel-parked multi-channel select waiter node (lock order: ALWAYS ch->mu BEFORE waiter->mu!). */
typedef struct TautChanWaiter {
    pthread_mutex_t* mu;
    pthread_cond_t* cv;
    int* signaled;
    struct TautChanWaiter* next;
} TautChanWaiter;

typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t cv_not_empty;
    pthread_cond_t cv_not_full;
    TautChanNode* head;
    TautChanNode* tail;
    TautChanWaiter* waiters;
    int64_t len;
    int64_t cap; /* 0 = unbounded, >0 = bounded backpressure capacity */
    int closed;
} TautChanInner;

static inline void taut_chan_notify_waiters_locked(TautChanInner* ch) {
    TautChanWaiter* w = ch->waiters;
    while (w) {
        pthread_mutex_lock(w->mu);
        *w->signaled = 1;
        pthread_cond_signal(w->cv);
        pthread_mutex_unlock(w->mu);
        w = w->next;
    }
}

static inline void taut_chan_add_waiter(TautChanInner* ch, TautChanWaiter* w) {
    pthread_mutex_lock(&ch->mu);
    w->next = ch->waiters;
    ch->waiters = w;
    pthread_mutex_unlock(&ch->mu);
}

static inline void taut_chan_remove_waiter(TautChanInner* ch, TautChanWaiter* w) {
    pthread_mutex_lock(&ch->mu);
    TautChanWaiter** pp = &ch->waiters;
    while (*pp) {
        if (*pp == w) {
            *pp = w->next;
            break;
        }
        pp = &(*pp)->next;
    }
    pthread_mutex_unlock(&ch->mu);
}

void taut_drop_channel_handle(int64_t raw, int is_rc) {
    if (raw == 0) return;
    TautChanInner* ch = (TautChanInner*)(uintptr_t)raw;
    TautChanNode* n = ch->head;
    while (n) {
        TautChanNode* nxt = n->next;
        if (is_rc && n->val != 0) taut_rc_dec(n->val);
        free(n);
        n = nxt;
    }
    pthread_cond_destroy(&ch->cv_not_empty);
    pthread_cond_destroy(&ch->cv_not_full);
    pthread_mutex_destroy(&ch->mu);
    free(ch);
}

static int64_t taut_chan_alloc_aot(int64_t cap, int64_t elem_is_rc) {
    TautChanInner* ch = (TautChanInner*)calloc(1, sizeof(TautChanInner));
    pthread_mutex_init(&ch->mu, NULL);
    pthread_cond_init(&ch->cv_not_empty, NULL);
    pthread_cond_init(&ch->cv_not_full, NULL);
    ch->cap = cap;
    TautObj* obj = taut_rc_alloc_raw(15, 2, 2);
    obj->fields[0] = (int64_t)(uintptr_t)ch;
    obj->fields[1] = elem_is_rc != 0 ? 1 : 0;
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_chan_new(int64_t elem_is_rc) {
    return taut_chan_alloc_aot(0, elem_is_rc);
}

int64_t taut_chan_bounded(int64_t cap, int64_t elem_is_rc) {
    int64_t bounded_cap = cap <= 0 ? 1 : cap;
    return taut_chan_alloc_aot(bounded_cap, elem_is_rc);
}

void taut_sched_enter_blocking(void);
void taut_sched_exit_blocking(void);

int64_t taut_chan_send(int64_t ch_ptr, int64_t val) {
    if (ch_ptr == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ch_ptr;
    TautChanInner* ch = (TautChanInner*)(uintptr_t)obj->fields[0];
    int is_rc = obj->fields[1] != 0;
    pthread_mutex_lock(&ch->mu);
    if (ch->cap > 0 && ch->len >= ch->cap && !ch->closed) {
        taut_sched_enter_blocking();
        while (ch->cap > 0 && ch->len >= ch->cap && !ch->closed) {
            pthread_cond_wait(&ch->cv_not_full, &ch->mu);
        }
        taut_sched_exit_blocking();
    }
    if (ch->closed) {
        pthread_mutex_unlock(&ch->mu);
        return 0;
    }
    if (is_rc && val != 0) { taut_rc_mark_shared(val); taut_rc_inc(val); }
    TautChanNode* node = (TautChanNode*)malloc(sizeof(TautChanNode));
    node->val = val;
    node->next = NULL;
    if (ch->tail) ch->tail->next = node;
    else ch->head = node;
    ch->tail = node;
    ch->len += 1;
    pthread_cond_signal(&ch->cv_not_empty);
    taut_chan_notify_waiters_locked(ch);
    pthread_mutex_unlock(&ch->mu);
    return 1;
}

int64_t taut_chan_try_send(int64_t ch_ptr, int64_t val) {
    if (ch_ptr == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ch_ptr;
    TautChanInner* ch = (TautChanInner*)(uintptr_t)obj->fields[0];
    int is_rc = obj->fields[1] != 0;
    pthread_mutex_lock(&ch->mu);
    if (ch->closed || (ch->cap > 0 && ch->len >= ch->cap)) {
        pthread_mutex_unlock(&ch->mu);
        return 0;
    }
    if (is_rc && val != 0) { taut_rc_mark_shared(val); taut_rc_inc(val); }
    TautChanNode* node = (TautChanNode*)malloc(sizeof(TautChanNode));
    node->val = val;
    node->next = NULL;
    if (ch->tail) ch->tail->next = node;
    else ch->head = node;
    ch->tail = node;
    ch->len += 1;
    pthread_cond_signal(&ch->cv_not_empty);
    taut_chan_notify_waiters_locked(ch);
    pthread_mutex_unlock(&ch->mu);
    return 1;
}

static int64_t taut_make_option_aot(int has_val, int64_t val, int is_rc) {
    if (has_val) {
        TautObj* opt = taut_rc_alloc_raw(3, 1, 1);
        if (is_rc) opt->rc_mask = 1;
        opt->fields[0] = val;
        return (int64_t)(uintptr_t)opt;
    }
    return taut_rc_alloc(2, 0);
}

int64_t taut_chan_recv(int64_t ch_ptr) {
    if (ch_ptr == 0) return taut_make_option_aot(0, 0, 0);
    TautObj* obj = (TautObj*)(uintptr_t)ch_ptr;
    TautChanInner* ch = (TautChanInner*)(uintptr_t)obj->fields[0];
    int is_rc = obj->fields[1] != 0;
    pthread_mutex_lock(&ch->mu);
    if (!ch->head && !ch->closed) {
        taut_sched_enter_blocking();
        while (!ch->head && !ch->closed) {
            pthread_cond_wait(&ch->cv_not_empty, &ch->mu);
        }
        taut_sched_exit_blocking();
    }
    if (ch->head) {
        TautChanNode* n = ch->head;
        ch->head = n->next;
        if (!ch->head) ch->tail = NULL;
        ch->len -= 1;
        int64_t v = n->val;
        free(n);
        if (ch->cap > 0) pthread_cond_signal(&ch->cv_not_full);
        pthread_mutex_unlock(&ch->mu);
        return taut_make_option_aot(1, v, is_rc);
    }
    pthread_mutex_unlock(&ch->mu);
    return taut_make_option_aot(0, 0, is_rc);
}

int64_t taut_chan_try_recv(int64_t ch_ptr) {
    if (ch_ptr == 0) return taut_make_option_aot(0, 0, 0);
    TautObj* obj = (TautObj*)(uintptr_t)ch_ptr;
    TautChanInner* ch = (TautChanInner*)(uintptr_t)obj->fields[0];
    int is_rc = obj->fields[1] != 0;
    pthread_mutex_lock(&ch->mu);
    if (ch->head) {
        TautChanNode* n = ch->head;
        ch->head = n->next;
        if (!ch->head) ch->tail = NULL;
        ch->len -= 1;
        int64_t v = n->val;
        free(n);
        if (ch->cap > 0) pthread_cond_signal(&ch->cv_not_full);
        pthread_mutex_unlock(&ch->mu);
        return taut_make_option_aot(1, v, is_rc);
    }
    pthread_mutex_unlock(&ch->mu);
    return taut_make_option_aot(0, 0, is_rc);
}

int64_t taut_chan_close(int64_t ch_ptr) {
    if (ch_ptr == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ch_ptr;
    TautChanInner* ch = (TautChanInner*)(uintptr_t)obj->fields[0];
    pthread_mutex_lock(&ch->mu);
    ch->closed = 1;
    pthread_cond_broadcast(&ch->cv_not_empty);
    pthread_cond_broadcast(&ch->cv_not_full);
    taut_chan_notify_waiters_locked(ch);
    pthread_mutex_unlock(&ch->mu);
    return 0;
}

/* Internal non-blocking pop helper returning: 1=got item (*out_val), 0=empty open, -1=closed & empty */
static int taut_chan_pop_status(TautChanInner* ch, int64_t* out_val) {
    pthread_mutex_lock(&ch->mu);
    if (ch->head) {
        TautChanNode* n = ch->head;
        ch->head = n->next;
        if (!ch->head) ch->tail = NULL;
        ch->len -= 1;
        *out_val = n->val;
        free(n);
        if (ch->cap > 0) pthread_cond_signal(&ch->cv_not_full);
        pthread_mutex_unlock(&ch->mu);
        return 1;
    }
    int is_closed = ch->closed;
    pthread_mutex_unlock(&ch->mu);
    return is_closed ? -1 : 0;
}

static volatile uint64_t g_chan_select_rr = 0;

/* Kernel-parked zero-busy-spin multi-channel select across 2 channels with optional timeout (ms < 0 = infinite).
 * Returns:
 *   1  -> received item from ch_a (stored in *out_val)
 *   2  -> received item from ch_b (stored in *out_val)
 *  -1  -> both channels closed & empty
 *   0  -> timed out
 */
int64_t taut_chan_select2_timeout(int64_t ch_a_ptr, int64_t ch_b_ptr, int64_t timeout_ms, int64_t* out_val) {
    if (out_val) *out_val = 0;
    if (ch_a_ptr == 0 || ch_b_ptr == 0) return -1;
    TautChanInner* ca = (TautChanInner*)(uintptr_t)((TautObj*)(uintptr_t)ch_a_ptr)->fields[0];
    TautChanInner* cb = (TautChanInner*)(uintptr_t)((TautObj*)(uintptr_t)ch_b_ptr)->fields[0];

    int prefer_b = (int)(tn_atom_fetch_add_u64(&g_chan_select_rr, 1, TN_ATOM_RELAXED) & 1u);
    int64_t v = 0;
    int sa = prefer_b ? taut_chan_pop_status(cb, &v) : taut_chan_pop_status(ca, &v);
    if (sa == 1) { if (out_val) *out_val = v; return prefer_b ? 2 : 1; }
    int sb = prefer_b ? taut_chan_pop_status(ca, &v) : taut_chan_pop_status(cb, &v);
    if (sb == 1) { if (out_val) *out_val = v; return prefer_b ? 1 : 2; }
    if (sa == -1 && sb == -1) return -1;
    if (timeout_ms == 0) return 0;

    pthread_mutex_t sel_mu;
    pthread_cond_t sel_cv;
    pthread_mutex_init(&sel_mu, NULL);
    pthread_cond_init(&sel_cv, NULL);
    int signaled = 0;
    TautChanWaiter wa = { &sel_mu, &sel_cv, &signaled, NULL };
    TautChanWaiter wb = { &sel_mu, &sel_cv, &signaled, NULL };

    taut_chan_add_waiter(ca, &wa);
    if (cb != ca) taut_chan_add_waiter(cb, &wb);

#if !defined(_WIN32)
    struct timespec abs_dl;
    if (timeout_ms > 0) {
        clock_gettime(CLOCK_REALTIME, &abs_dl);
        abs_dl.tv_sec += (time_t)(timeout_ms / 1000);
        abs_dl.tv_nsec += (long)((timeout_ms % 1000) * 1000000L);
        if (abs_dl.tv_nsec >= 1000000000L) {
            abs_dl.tv_sec += 1;
            abs_dl.tv_nsec -= 1000000000L;
        }
    }
#else
    ULONGLONG win_dl = timeout_ms > 0 ? (GetTickCount64() + (ULONGLONG)timeout_ms) : 0;
#endif

    int64_t ret = 0;
    for (;;) {
        int r1 = prefer_b ? taut_chan_pop_status(cb, &v) : taut_chan_pop_status(ca, &v);
        if (r1 == 1) { if (out_val) *out_val = v; ret = prefer_b ? 2 : 1; break; }
        int r2 = prefer_b ? taut_chan_pop_status(ca, &v) : taut_chan_pop_status(cb, &v);
        if (r2 == 1) { if (out_val) *out_val = v; ret = prefer_b ? 1 : 2; break; }
        if (r1 == -1 && r2 == -1) { ret = -1; break; }

        pthread_mutex_lock(&sel_mu);
        if (!signaled) {
            taut_sched_enter_blocking();
            if (timeout_ms < 0) {
                pthread_cond_wait(&sel_cv, &sel_mu);
            } else {
#if defined(_WIN32)
                ULONGLONG now = GetTickCount64();
                if (now >= win_dl) {
                    taut_sched_exit_blocking();
                    pthread_mutex_unlock(&sel_mu);
                    ret = 0;
                    break;
                }
                BOOL ok = SleepConditionVariableSRW(&sel_cv, &sel_mu, (DWORD)(win_dl - now), 0);
                if (!ok && GetLastError() == ERROR_TIMEOUT) {
                    taut_sched_exit_blocking();
                    pthread_mutex_unlock(&sel_mu);
                    ret = 0;
                    break;
                }
#else
                int rc = pthread_cond_timedwait(&sel_cv, &sel_mu, &abs_dl);
                if (rc == ETIMEDOUT) {
                    taut_sched_exit_blocking();
                    pthread_mutex_unlock(&sel_mu);
                    ret = 0;
                    break;
                }
#endif
            }
            taut_sched_exit_blocking();
        }
        signaled = 0;
        pthread_mutex_unlock(&sel_mu);
    }

    taut_chan_remove_waiter(ca, &wa);
    if (cb != ca) taut_chan_remove_waiter(cb, &wb);
    pthread_cond_destroy(&sel_cv);
    pthread_mutex_destroy(&sel_mu);
    return ret;
}

/* Kernel-parked zero-busy-spin N-way channel select with fair round-robin start offset.
 * Returns:
 *   0..n-1 -> received item from chans[idx] (stored in *out_val)
 *  -1      -> all channels closed & empty (or n <= 0)
 *  -2      -> timed out
 */
int64_t taut_chan_select_n_timeout(const int64_t* chans, int64_t n, int64_t timeout_ms, int64_t* out_val) {
    if (out_val) *out_val = 0;
    if (!chans || n <= 0) return -1;

    int64_t start = (int64_t)(tn_atom_fetch_add_u64(&g_chan_select_rr, 1, TN_ATOM_RELAXED) % (uint64_t)n);
    int64_t v = 0;
    int all_closed = 1;
    for (int64_t k = 0; k < n; k++) {
        int64_t idx = (start + k) % n;
        int64_t cp = chans[idx];
        if (cp == 0) continue;
        TautChanInner* ch = (TautChanInner*)(uintptr_t)((TautObj*)(uintptr_t)cp)->fields[0];
        int st = taut_chan_pop_status(ch, &v);
        if (st == 1) {
            if (out_val) *out_val = v;
            return idx;
        }
        if (st == 0) all_closed = 0;
    }
    if (all_closed) return -1;
    if (timeout_ms == 0) return -2;

    pthread_mutex_t sel_mu;
    pthread_cond_t sel_cv;
    pthread_mutex_init(&sel_mu, NULL);
    pthread_cond_init(&sel_cv, NULL);
    int signaled = 0;

    TautChanWaiter stack_waiters[64];
    TautChanInner* stack_inners[64];
    TautChanWaiter* waiters = (n <= 64) ? stack_waiters : (TautChanWaiter*)malloc((size_t)n * sizeof(TautChanWaiter));
    TautChanInner** inners = (n <= 64) ? stack_inners : (TautChanInner**)malloc((size_t)n * sizeof(TautChanInner*));
    int64_t n_unique = 0;

    for (int64_t i = 0; i < n; i++) {
        int64_t cp = chans[i];
        if (cp == 0) continue;
        TautChanInner* ch = (TautChanInner*)(uintptr_t)((TautObj*)(uintptr_t)cp)->fields[0];
        int dup = 0;
        for (int64_t j = 0; j < n_unique; j++) {
            if (inners[j] == ch) { dup = 1; break; }
        }
        if (dup) continue;
        inners[n_unique] = ch;
        waiters[n_unique].mu = &sel_mu;
        waiters[n_unique].cv = &sel_cv;
        waiters[n_unique].signaled = &signaled;
        waiters[n_unique].next = NULL;
        taut_chan_add_waiter(ch, &waiters[n_unique]);
        n_unique++;
    }

#if !defined(_WIN32)
    struct timespec abs_dl;
    if (timeout_ms > 0) {
        clock_gettime(CLOCK_REALTIME, &abs_dl);
        abs_dl.tv_sec += (time_t)(timeout_ms / 1000);
        abs_dl.tv_nsec += (long)((timeout_ms % 1000) * 1000000L);
        if (abs_dl.tv_nsec >= 1000000000L) {
            abs_dl.tv_sec += 1;
            abs_dl.tv_nsec -= 1000000000L;
        }
    }
#else
    ULONGLONG win_dl = timeout_ms > 0 ? (GetTickCount64() + (ULONGLONG)timeout_ms) : 0;
#endif

    int64_t ret = -2;
    for (;;) {
        all_closed = 1;
        int found = 0;
        for (int64_t k = 0; k < n; k++) {
            int64_t idx = (start + k) % n;
            int64_t cp = chans[idx];
            if (cp == 0) continue;
            TautChanInner* ch = (TautChanInner*)(uintptr_t)((TautObj*)(uintptr_t)cp)->fields[0];
            int st = taut_chan_pop_status(ch, &v);
            if (st == 1) {
                if (out_val) *out_val = v;
                ret = idx;
                found = 1;
                break;
            }
            if (st == 0) all_closed = 0;
        }
        if (found) break;
        if (all_closed) { ret = -1; break; }

        pthread_mutex_lock(&sel_mu);
        if (!signaled) {
            taut_sched_enter_blocking();
            if (timeout_ms < 0) {
                pthread_cond_wait(&sel_cv, &sel_mu);
            } else {
#if defined(_WIN32)
                ULONGLONG now = GetTickCount64();
                if (now >= win_dl) {
                    taut_sched_exit_blocking();
                    pthread_mutex_unlock(&sel_mu);
                    ret = -2;
                    break;
                }
                BOOL ok = SleepConditionVariableSRW(&sel_cv, &sel_mu, (DWORD)(win_dl - now), 0);
                if (!ok && GetLastError() == ERROR_TIMEOUT) {
                    taut_sched_exit_blocking();
                    pthread_mutex_unlock(&sel_mu);
                    ret = -2;
                    break;
                }
#else
                int rc = pthread_cond_timedwait(&sel_cv, &sel_mu, &abs_dl);
                if (rc == ETIMEDOUT) {
                    taut_sched_exit_blocking();
                    pthread_mutex_unlock(&sel_mu);
                    ret = -2;
                    break;
                }
#endif
            }
            taut_sched_exit_blocking();
        }
        signaled = 0;
        pthread_mutex_unlock(&sel_mu);
    }

    for (int64_t j = 0; j < n_unique; j++) {
        taut_chan_remove_waiter(inners[j], &waiters[j]);
    }
    if (n > 64) {
        free(waiters);
        free(inners);
    }
    pthread_cond_destroy(&sel_cv);
    pthread_mutex_destroy(&sel_mu);
    return ret;
}
#else
extern void taut_drop_mutex_handle(int64_t raw);
extern int64_t taut_mutex_new(int64_t init_val, int64_t elem_is_rc);
extern int64_t taut_mutex_lock(int64_t m);
extern int64_t taut_mutex_unlock(int64_t m);
extern int64_t taut_mutex_get(int64_t m);
extern int64_t taut_mutex_set(int64_t m, int64_t val);
extern void taut_drop_channel_handle(int64_t raw, int is_rc);
extern int64_t taut_chan_new(int64_t elem_is_rc);
extern int64_t taut_chan_bounded(int64_t cap, int64_t elem_is_rc);
extern int64_t taut_chan_send(int64_t ch_ptr, int64_t val);
extern int64_t taut_chan_try_send(int64_t ch_ptr, int64_t val);
extern int64_t taut_chan_recv(int64_t ch_ptr);
extern int64_t taut_chan_try_recv(int64_t ch_ptr);
extern int64_t taut_chan_close(int64_t ch_ptr);
extern int64_t taut_chan_select2_timeout(int64_t ch_a_ptr, int64_t ch_b_ptr, int64_t timeout_ms, int64_t* out_val);
extern int64_t taut_chan_select_n_timeout(const int64_t* chans, int64_t n, int64_t timeout_ms, int64_t* out_val);
#endif

/* ===== Taut Unified M:N Async + P/M Detach Preemptive Work-Stealing Scheduler =====
 *
 * Key architectural properties (Zero setjmp/longjmp, Zero cgo stack-switch overhead):
 *   1. Unified 64B cache-line-aligned `TautTask` executes BOTH `SyncClosure` and stackless `AsyncFrame`.
 *   2. Decoupled `TautP` (fixed P-core logical processor owning lock-free SPMC ring + priv batch)
 *      and `TautM` (elastic OS worker thread pool, up to `TN_MAX_MS`).
 *   3. `sysmon` (0.5ms quantum) performs:
 *      - Per-P precise preemption (`p->preempt_flag = 1`) for CPU-bound tasks & stackless `AsyncFrame`s.
 *      - Active `detach M` after 2ms (`TN_P_SYSCALL -> TN_P_HANDOFF`) on marked blocking libc/channel calls.
 *      - Passive `detach M` after 10ms (`TN_P_USER -> TN_P_HANDOFF`) on unmarked blocking `extern "C"` calls.
 *   4. Built-in lazy Netpoller (`kqueue`/`epoll`/`WSAPoll`) + Timer wheel + `AsyncBlockingPool`
 *      for zero-worker-block `async_dns_lookup` / `spawn_blocking` / non-blocking socket I/O.
 */
#if !defined(_WIN32)
#  include <sched.h>
#  include <unistd.h>
#endif
#ifdef __APPLE__
#  include <sys/sysctl.h>
#  include <sys/event.h>
#elif defined(__linux__)
#  include <sys/epoll.h>
#  include <sys/eventfd.h>
#endif

#define TN_MAX_WORKERS        16
#define TN_MAX_MS             128
#define TN_INJ_SHARDS         8
#define TN_INJ_MASK           (TN_INJ_SHARDS - 1)
#define TN_MAX_QUEUES         (TN_MAX_WORKERS + TN_INJ_SHARDS + 1)
#define TN_DEQUE_CAP          4096
#define TN_DEQUE_MASK         (TN_DEQUE_CAP - 1)
#define TN_STEAL_BATCH        32
#define TN_MAX_SPINNING       1

/* Preemption & Detach M thresholds (nanoseconds) */
#define TN_PREEMPT_QUANTUM_NS  500000ULL    /* 0.5 ms Per-P preemption slice */
#define TN_ACTIVE_DETACH_NS    2000000ULL   /* 2.0 ms active `enter_blocking` M-detach */
#define TN_PASSIVE_DETACH_NS   10000000ULL  /* 10.0 ms unmarked `extern "C"` M-detach */

/* P ownership state machine (proves 100% race-free ownership transfer M_old -> sysmon -> M_new) */
#define TN_P_IDLE     0
#define TN_P_SCHED    1  /* M exclusively owns P's ring/priv (sysmon NEVER detaches) */
#define TN_P_USER     2  /* M is running user closure/poll_fn (passive detach eligible after 10ms) */
#define TN_P_SYSCALL  3  /* M is in marked blocking libc/OS call (active detach eligible after 2ms) */
#define TN_P_HANDOFF  4  /* sysmon exclusively holds P while attaching M_new */

#define TN_TASK_SYNC_CLOSURE  0
#define TN_TASK_ASYNC_FRAME   1

/* Wait hint tags (wire-compatible with std/net/async_net.taut!) */
#define TN_WAIT_SHIFT         56
#define TN_WAIT_PAYLOAD_MASK  ((1ULL << 56) - 1ULL)
#define TN_WAIT_YIELD         0
#define TN_WAIT_READ          1
#define TN_WAIT_WRITE         2
#define TN_WAIT_TIMER         3
#define TN_WAIT_BLOCKING      4

static inline int64_t taut_wait_hint_timer(uint64_t deadline_ms) {
    return taut_rt_core_pack_wait_hint((int64_t)TN_WAIT_TIMER, (int64_t)(deadline_ms & TN_WAIT_PAYLOAD_MASK));
}
static inline int64_t taut_wait_hint_blocking(int64_t req_ptr) {
    return taut_rt_core_pack_wait_hint((int64_t)TN_WAIT_BLOCKING, (int64_t)((uint64_t)req_ptr & TN_WAIT_PAYLOAD_MASK));
}

/* 64-byte cache-line aligned unified task: executes BOTH sync closures AND stackless AsyncFrames! */
typedef TAUT_ALIGNED_STRUCT(64) TautTask {
    int64_t closure;            /* +0: SyncClosure ptr OR AsyncFrame ptr */
    volatile int64_t result;    /* +8 */
    volatile int64_t done;      /* +16 */
    volatile int64_t refcount;  /* +24: 2 = runner + joiner */
    int64_t kind;               /* +32: TN_TASK_SYNC_CLOSURE or TN_TASK_ASYNC_FRAME */
    uint64_t wait_deadline_ms;  /* +40 */
    struct TautTask* next_wait; /* +48 */
    int32_t wait_fd;            /* +56 */
    int32_t wait_is_write;      /* +60 */
#ifdef TAUT_JIT_RUNTIME
    void* jit_ctx;
#endif
} TautTask;

struct TautM;

/* Logical Processor `P`: OS-independent 8B-aligned hot prefix before OS `wake_mu`/`wake_cv`. */
typedef TAUT_ALIGNED_STRUCT(64) TautP {
    volatile int64_t head;            /* +0 */
    char _pad0[56];
    volatile int64_t tail;            /* +64 */
    int64_t cached_head;              /* +72 */
    char _pad1[48];
    volatile int64_t status;          /* +128: TN_P_IDLE / SCHED / USER / SYSCALL / HANDOFF */
    volatile int64_t preempt_flag;    /* +136: Per-P preemption flag */
    volatile uint64_t run_epoch;      /* +144 */
    uint64_t last_seen_epoch;         /* +152 */
    volatile uint64_t run_start_ns;   /* +160 */
    volatile uint64_t syscall_start_ns; /* +168 */
    volatile int64_t sleeping;        /* +176 */
    int64_t id;                       /* +184 */
    int64_t priv_count;               /* +192 */
    int64_t local_completed;          /* +200 */
    int64_t local_steals;             /* +208 */
    TautTask* priv[TN_STEAL_BATCH];   /* +216 */
    TautTask* ring[TN_DEQUE_CAP];     /* +472 */
    pthread_mutex_t wake_mu;
    pthread_cond_t  wake_cv;
} TautP;

/* OS Thread `M`: OS-independent 8B-aligned hot prefix before OS `th`/`wake_mu`/`wake_cv`. */
typedef struct TautM {
    int64_t m_id;              /* +0 */
    TautP* p;                  /* +8 */
    TautP* handoff_p;          /* +16 */
    int64_t is_main;           /* +24 */
    int64_t blocking_depth;    /* +32 */
    int64_t preempt_depth;     /* +40 */
    int64_t in_async_task;     /* +48 */
    int64_t async_poll_budget; /* +56 */
    int64_t in_idle_pool;      /* +64 */
    int64_t shutdown;          /* +72 */
    pthread_t th;
    pthread_mutex_t wake_mu;
    pthread_cond_t  wake_cv;
    struct TautM* next_idle;
} TautM;

#if defined(TAUT_RT_PURE_TAUT_SYNC) && !defined(_MSC_VER) && !defined(TAUT_JIT_RUNTIME)
_Static_assert(sizeof(TautTask) == 64, "TautTask ABI size mismatch");
_Static_assert(__builtin_offsetof(TautTask, done) == 16, "TautTask.done ABI offset mismatch");
_Static_assert(__builtin_offsetof(TautTask, refcount) == 24, "TautTask.refcount ABI offset mismatch");
_Static_assert(__builtin_offsetof(TautP, status) == 128, "TautP.status ABI offset mismatch");
_Static_assert(__builtin_offsetof(TautP, run_epoch) == 144, "TautP.run_epoch ABI offset mismatch");
_Static_assert(__builtin_offsetof(TautP, run_start_ns) == 160, "TautP.run_start_ns ABI offset mismatch");
_Static_assert(__builtin_offsetof(TautP, priv) == 216, "TautP.priv ABI offset mismatch");
_Static_assert(__builtin_offsetof(TautP, ring) == 472, "TautP.ring ABI offset mismatch");
_Static_assert(__builtin_offsetof(TautM, async_poll_budget) == 56, "TautM.async_poll_budget ABI offset mismatch");
#endif

#define TN_ASYNC_POLL_BUDGET 64

/* Sharded join-waiter table (0 extra bytes on 64B `TautTask`; Dekker SEQ_CST wake protocol). */
#define TN_JOIN_SHARDS 16
typedef TAUT_ALIGNED_STRUCT(64) {
    pthread_mutex_t mu;
    pthread_cond_t  cv;
    volatile int32_t waiters;
} TautJoinWaitShard;
static TautJoinWaitShard g_join_waiters[TN_JOIN_SHARDS];

/* Global preemption hint flag (defined in `taut_perceus_core.c`) */
extern volatile uint32_t taut_preempt_flag;

static TautP g_workers[TN_MAX_QUEUES];
static int g_num_workers = 0;
static int g_num_queues = 0;
static volatile int64_t g_sched_inited = 0;
static volatile int32_t g_workers_started = 0;
static volatile int32_t g_main_claimed = 0;
static uint64_t g_main_stripe_seq = 0;
static pthread_mutex_t g_sched_init_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_ext_push_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_m_pool_mu = PTHREAD_MUTEX_INITIALIZER;
static TautM* g_idle_m_head = NULL;
static int g_total_ms = 0;
static volatile int64_t g_next_m_id = 1;
static TautM g_main_m;
static pthread_t g_sysmon_th;
static TAUT_ALIGNED_VAR(64) volatile int64_t g_sched_sleeping = 0;
static TAUT_ALIGNED_VAR(64) volatile int64_t g_sched_spinning = 0;
static TAUT_ALIGNED_VAR(64) volatile int64_t g_sched_preemptions = 0;
static TAUT_ALIGNED_VAR(64) volatile int64_t g_sched_detaches = 0;

/* Fast lock-free slab ring pool for TautTask (64B-aligned slots eliminate false sharing!) */
#define TN_TASK_POOL_CAP 65536
#define TN_TASK_POOL_MASK (TN_TASK_POOL_CAP - 1)
static TAUT_ALIGNED_VAR(64) TautTask g_task_pool[TN_TASK_POOL_CAP];
static TAUT_ALIGNED_VAR(64) volatile uint64_t g_task_pool_cursor = 0;
static uint64_t g_main_task_cursor = 0;

static pthread_key_t g_sched_m_key;
static int g_sched_tls_ready = 0;

static inline TautM* tn_tls_get_m(void) {
    if (TAUT_UNLIKELY(!g_sched_tls_ready)) return NULL;
    return (TautM*)pthread_getspecific(g_sched_m_key);
}
static inline void tn_tls_set_m(TautM* m) {
    if (g_sched_tls_ready) pthread_setspecific(g_sched_m_key, (void*)m);
}

static inline uint64_t tn_mono_ns(void) {
#if defined(_WIN32)
    static LARGE_INTEGER freq = {0};
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER cnt;
    QueryPerformanceCounter(&cnt);
    return (uint64_t)((double)cnt.QuadPart * 1e9 / (double)(freq.QuadPart > 0 ? freq.QuadPart : 1));
#elif defined(__APPLE__)
    /* Matches `taut_time_now_ns()` in `taut_net.c` bit-for-bit so `wait_timer(time_now_ms() + ms)` aligns! */
    return (uint64_t)clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static inline uint64_t tn_mono_ms(void) {
    return tn_mono_ns() / 1000000ULL;
}

#ifndef TAUT_RT_PURE_TAUT_SYNC
static inline TautTask* tn_task_alloc_main(void) {
    uint64_t idx = (g_main_task_cursor++) & 32767u;
    TautTask* slot = &g_task_pool[idx];
    if (TAUT_LIKELY(tn_atom_load_i64(&slot->refcount, TN_ATOM_ACQUIRE) == 0)) {
        slot->done = 0;
        slot->result = 0;
        slot->kind = TN_TASK_SYNC_CLOSURE;
        slot->wait_deadline_ms = 0;
        slot->next_wait = NULL;
#ifdef TAUT_JIT_RUNTIME
        slot->jit_ctx = NULL;
#endif
        tn_atom_store_i64(&slot->refcount, 2, TN_ATOM_RELEASE);
        return slot;
    }
    TautTask* heap_t = (TautTask*)calloc(1, sizeof(TautTask));
    heap_t->kind = TN_TASK_SYNC_CLOSURE;
    heap_t->refcount = 2;
    return heap_t;
}

static inline TautTask* tn_task_alloc(void) {
    uint64_t idx = 32768u + (tn_atom_fetch_add_u64(&g_task_pool_cursor, 1, TN_ATOM_RELAXED) & 32767u);
    TautTask* slot = &g_task_pool[idx];
    int64_t expected = 0;
    if (TAUT_LIKELY(tn_atom_cas_i64(&slot->refcount, &expected, 2, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED))) {
        slot->done = 0;
        slot->result = 0;
        slot->kind = TN_TASK_SYNC_CLOSURE;
        slot->wait_deadline_ms = 0;
        slot->next_wait = NULL;
#ifdef TAUT_JIT_RUNTIME
        slot->jit_ctx = NULL;
#endif
        return slot;
    }
    TautTask* heap_t = (TautTask*)calloc(1, sizeof(TautTask));
    heap_t->kind = TN_TASK_SYNC_CLOSURE;
    heap_t->refcount = 2;
    return heap_t;
}

static inline void tn_task_release(TautTask* t) {
    if (TAUT_LIKELY(tn_atom_load_i64(&t->refcount, TN_ATOM_ACQUIRE) == 1)) {
        tn_atom_store_i64(&t->refcount, 0, TN_ATOM_RELEASE);
        if (t < &g_task_pool[0] || t >= &g_task_pool[TN_TASK_POOL_CAP]) {
            free(t);
        }
        return;
    }
    if (tn_atom_sub_fetch_i64(&t->refcount, 1, TN_ATOM_ACQ_REL) == 0) {
        if (t < &g_task_pool[0] || t >= &g_task_pool[TN_TASK_POOL_CAP]) {
            free(t);
        }
    }
}

/* Monotonic SPMC FIFO Push (caller holds exclusive ownership of P!) */
static inline int tn_deque_push_owner(TautP* w, TautTask* t) {
    int64_t b = tn_atom_load_i64(&w->tail, TN_ATOM_RELAXED);
    if (TAUT_UNLIKELY(b - w->cached_head >= TN_DEQUE_CAP - 64)) {
        w->cached_head = tn_atom_load_i64(&w->head, TN_ATOM_ACQUIRE);
        if (b - w->cached_head >= TN_DEQUE_CAP - 64) return 0;
    }
    tn_atom_store_ptr(&w->ring[taut_rt_core_ring_slot(b)], t, TN_ATOM_RELAXED);
    tn_atom_store_i64(&w->tail, b + 1, TN_ATOM_RELEASE);
    return 1;
}

static inline TautTask* tn_ring_take_batch(TautP* src, TautP* dst, int is_steal) {
    for (;;) {
        int64_t top = tn_atom_load_i64(&src->head, TN_ATOM_ACQUIRE);
        int64_t bot = tn_atom_load_i64(&src->tail, TN_ATOM_ACQUIRE);
        int64_t avail = bot - top;
        if (avail <= 0) return NULL;
        int64_t take = 1;
        if (dst != NULL && avail > 1) {
            take = taut_rt_core_ring_batch_take(avail, is_steal ? 1 : 0, TN_STEAL_BATCH, dst->priv_count);
        }
        TautTask* buf[TN_STEAL_BATCH];
        for (int64_t i = 0; i < take; i++) {
            buf[i] = tn_atom_load_ptr(TautTask, &src->ring[taut_rt_core_ring_slot(top + i)], TN_ATOM_RELAXED);
        }
        if (tn_atom_cas_i64(&src->head, &top, top + take, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
            if (dst != NULL && take > 1) {
                for (int64_t i = 1; i < take; i++) {
                    dst->priv[dst->priv_count++] = buf[i];
                }
            }
            if (is_steal) {
                if (dst != NULL) tn_atom_fetch_add_i64(&dst->local_steals, take, TN_ATOM_RELAXED);
                else tn_atom_fetch_add_i64(&g_workers[g_num_workers + TN_INJ_SHARDS].local_steals, take, TN_ATOM_RELAXED);
            }
            return buf[0];
        }
        if (is_steal) return NULL;
    }
}

static inline TautTask* tn_deque_pop_owner(TautP* w) {
    if (TAUT_LIKELY(w->priv_count > 0)) {
        return w->priv[--w->priv_count];
    }
    if (tn_atom_load_i64(&w->head, TN_ATOM_RELAXED) >= tn_atom_load_i64(&w->tail, TN_ATOM_RELAXED)) {
        return NULL;
    }
    return tn_ring_take_batch(w, w, 0);
}

static inline TautTask* tn_deque_steal_batch(TautP* victim, TautP* thief) {
    if (tn_atom_load_i64(&victim->head, TN_ATOM_RELAXED) >= tn_atom_load_i64(&victim->tail, TN_ATOM_RELAXED)) {
        return NULL;
    }
    return tn_ring_take_batch(victim, thief, 1);
}

static inline int tn_sched_any_work(void) {
    for (int i = 0; i < g_num_queues; i++) {
        if (tn_atom_load_i64(&g_workers[i].head, TN_ATOM_ACQUIRE) < tn_atom_load_i64(&g_workers[i].tail, TN_ATOM_ACQUIRE)) {
            return 1;
        }
    }
    return 0;
}

static TautTask* tn_sched_find_work(TautP* self_p) {
    int my_id = self_p ? (int)self_p->id : -1;
    if (self_p != NULL) {
        TautTask* local = tn_deque_pop_owner(self_p);
        if (local) return local;
    }
    int shard_base = (my_id >= 0 ? my_id : 0);
    for (int k = 0; k < TN_INJ_SHARDS; k++) {
        int vid = g_num_workers + ((shard_base + k) & TN_INJ_MASK);
        TautTask* stolen = tn_deque_steal_batch(&g_workers[vid], self_p);
        if (stolen) return stolen;
    }
    TautTask* ext_t = tn_deque_steal_batch(&g_workers[g_num_workers + TN_INJ_SHARDS], self_p);
    if (ext_t) return ext_t;
    int start = (my_id >= 0 ? my_id + 1 : 0);
    for (int i = 0; i < g_num_workers; i++) {
        int vid = (start + i) % g_num_workers;
        if (vid == my_id) continue;
        TautTask* stolen = tn_deque_steal_batch(&g_workers[vid], self_p);
        if (stolen) return stolen;
    }
    return NULL;
}

static inline void tn_wake_one_sleeper(void) {
    if (TAUT_UNLIKELY(tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_ACQUIRE) > 0)) {
        for (int i = 0; i < g_num_workers; i++) {
            if (tn_atom_load_i64(&g_workers[i].sleeping, TN_ATOM_RELAXED)) {
                if (tn_atom_xchg_i64(&g_workers[i].sleeping, 0, TN_ATOM_ACQ_REL) != 0) {
                    tn_atom_fetch_sub_i64(&g_sched_sleeping, 1, TN_ATOM_RELEASE);
                    pthread_mutex_lock(&g_workers[i].wake_mu);
                    pthread_cond_signal(&g_workers[i].wake_cv);
                    pthread_mutex_unlock(&g_workers[i].wake_mu);
                    return;
                }
            }
        }
    }
}

static void tn_sched_wake_async_task(TautTask* t) {
    if (!t) return;
    pthread_mutex_lock(&g_ext_push_mu);
    int pushed = tn_deque_push_owner(&g_workers[g_num_workers + TN_INJ_SHARDS], t);
    pthread_mutex_unlock(&g_ext_push_mu);
    if (!pushed) {
        while (!pushed) {
            sched_yield();
            pthread_mutex_lock(&g_ext_push_mu);
            pushed = tn_deque_push_owner(&g_workers[g_num_workers + TN_INJ_SHARDS], t);
            pthread_mutex_unlock(&g_ext_push_mu);
        }
    }
    tn_wake_one_sleeper();
}
#else
extern void taut_sched_task_release_abi(int64_t t);
extern int64_t taut_sched_deque_push_owner_abi(int64_t w, int64_t t);
extern int64_t taut_sched_deque_pop_owner_abi(int64_t w);
extern int64_t taut_sched_deque_steal_batch_abi(int64_t victim, int64_t thief);
extern int64_t taut_sched_any_work_abi(void);
extern int64_t taut_sched_find_work_abi(int64_t self_p);
extern void taut_sched_wake_one_sleeper_abi(void);
extern void taut_sched_wake_async_task_abi(int64_t t);
static inline void tn_task_release(TautTask* t) { taut_sched_task_release_abi((int64_t)(uintptr_t)t); }
static inline int tn_deque_push_owner(TautP* w, TautTask* t) { return (int)taut_sched_deque_push_owner_abi((int64_t)(uintptr_t)w, (int64_t)(uintptr_t)t); }
static inline TautTask* tn_deque_pop_owner(TautP* w) { return (TautTask*)(uintptr_t)taut_sched_deque_pop_owner_abi((int64_t)(uintptr_t)w); }
static inline TautTask* tn_deque_steal_batch(TautP* v, TautP* th) { return (TautTask*)(uintptr_t)taut_sched_deque_steal_batch_abi((int64_t)(uintptr_t)v, (int64_t)(uintptr_t)th); }
static inline int tn_sched_any_work(void) { return (int)taut_sched_any_work_abi(); }
static inline TautTask* tn_sched_find_work(TautP* sp) { return (TautTask*)(uintptr_t)taut_sched_find_work_abi((int64_t)(uintptr_t)sp); }
static inline void tn_wake_one_sleeper(void) { taut_sched_wake_one_sleeper_abi(); }
static inline void tn_sched_wake_async_task(TautTask* t) { taut_sched_wake_async_task_abi((int64_t)(uintptr_t)t); }
#endif /* !TAUT_RT_PURE_TAUT_SYNC */

/* ===== Built-in Lazy AsyncBlockingPool (Offloads blocking libc/DNS/File I/O off M:N workers) ===== */
#ifndef TAUT_RT_PURE_TAUT_SYNC
#define TN_BLOCKING_MAX_THREADS 64
#define TN_BLOCKING_Q_CAP       4096
#define TN_BLOCKING_Q_MASK      (TN_BLOCKING_Q_CAP - 1)

typedef struct TautBlockingReq {
    int64_t (*fn)(int64_t);
    int64_t arg;
    int64_t result;
    pthread_mutex_t mu;
    int done;
    TautTask* waker;
} TautBlockingReq;

static pthread_mutex_t g_blk_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t  g_blk_cv = PTHREAD_COND_INITIALIZER;
static TautBlockingReq* g_blk_q[TN_BLOCKING_Q_CAP];
static int g_blk_head = 0;
static int g_blk_tail = 0;
static int g_blk_count = 0;
static int g_blk_threads = 0;
static int g_blk_idle = 0;

static void* tn_blocking_worker_loop(void* arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_blk_mu);
        while (g_blk_count == 0) {
            g_blk_idle++;
            pthread_cond_wait(&g_blk_cv, &g_blk_mu);
            g_blk_idle--;
        }
        TautBlockingReq* req = g_blk_q[g_blk_head];
        g_blk_head = (g_blk_head + 1) & TN_BLOCKING_Q_MASK;
        g_blk_count--;
        pthread_mutex_unlock(&g_blk_mu);

        int64_t res = req->fn ? req->fn(req->arg) : 0;

        TautTask* to_wake = NULL;
        pthread_mutex_lock(&req->mu);
        req->result = res;
        req->done = 1;
        to_wake = req->waker;
        req->waker = NULL;
        pthread_mutex_unlock(&req->mu);

        if (to_wake) {
            tn_sched_wake_async_task(to_wake);
        }
    }
    return NULL;
}

int64_t taut_sched_submit_blocking(int64_t (*fn)(int64_t), int64_t arg) {
    TautBlockingReq* req = (TautBlockingReq*)calloc(1, sizeof(TautBlockingReq));
    req->fn = fn;
    req->arg = arg;
    pthread_mutex_init(&req->mu, NULL);

    pthread_mutex_lock(&g_blk_mu);
    while (g_blk_count >= TN_BLOCKING_Q_CAP) {
        pthread_mutex_unlock(&g_blk_mu);
        sched_yield();
        pthread_mutex_lock(&g_blk_mu);
    }
    g_blk_q[g_blk_tail] = req;
    g_blk_tail = (g_blk_tail + 1) & TN_BLOCKING_Q_MASK;
    g_blk_count++;
    if (g_blk_idle == 0 && g_blk_threads < TN_BLOCKING_MAX_THREADS) {
        pthread_t th;
        if (pthread_create(&th, NULL, tn_blocking_worker_loop, NULL) == 0) {
            pthread_detach(th);
            g_blk_threads++;
        }
    }
    pthread_cond_signal(&g_blk_cv);
    pthread_mutex_unlock(&g_blk_mu);
    return (int64_t)(uintptr_t)req;
}

int64_t taut_sched_blocking_is_done(int64_t req_ptr) {
    if (req_ptr == 0) return 1;
    TautBlockingReq* req = (TautBlockingReq*)(uintptr_t)req_ptr;
    pthread_mutex_lock(&req->mu);
    int d = req->done;
    pthread_mutex_unlock(&req->mu);
    return (int64_t)d;
}

int64_t taut_sched_blocking_take(int64_t req_ptr) {
    if (req_ptr == 0) return 0;
    TautBlockingReq* req = (TautBlockingReq*)(uintptr_t)req_ptr;
    pthread_mutex_lock(&req->mu);
    int64_t res = req->result;
    pthread_mutex_unlock(&req->mu);
    pthread_mutex_destroy(&req->mu);
    free(req);
    return res;
}

static void tn_blocking_park_task(TautBlockingReq* req, TautTask* t) {
    int already_done = 0;
    pthread_mutex_lock(&req->mu);
    if (req->done) {
        already_done = 1;
    } else {
        req->waker = t;
    }
    pthread_mutex_unlock(&req->mu);
    if (already_done) {
        tn_sched_wake_async_task(t);
    }
}
#else
typedef struct TautBlockingReq TautBlockingReq;
extern int64_t taut_sched_submit_blocking(int64_t (*fn)(int64_t), int64_t arg);
extern int64_t taut_sched_blocking_is_done(int64_t req_ptr);
extern int64_t taut_sched_blocking_take(int64_t req_ptr);
extern void taut_sched_blocking_park_abi(int64_t req_ptr, int64_t task_ptr);
static inline void tn_blocking_park_task(TautBlockingReq* req, TautTask* t) {
    taut_sched_blocking_park_abi((int64_t)(uintptr_t)req, (int64_t)(uintptr_t)t);
}
#endif

/* ===== Built-in Lazy Shared Netpoller + Timer Thread (kqueue / epoll / condvar timer wheel) ===== */
static pthread_mutex_t g_poller_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t  g_poller_cv = PTHREAD_COND_INITIALIZER;
static TautTask* g_timer_head = NULL;
static TautTask* g_fd_wait_head = NULL;
static int g_poller_started = 0;
#ifdef __APPLE__
static int g_poller_kq = -1;
#elif defined(__linux__)
static int g_poller_ep = -1;
static int g_poller_evfd = -1;
#endif

static void tn_poller_del_fd_locked(int fd, int is_write) {
    if (fd < 0) return;
#ifdef __APPLE__
    if (g_poller_kq >= 0) {
        struct kevent kev;
        EV_SET(&kev, (uintptr_t)fd, is_write ? EVFILT_WRITE : EVFILT_READ, EV_DELETE, 0, 0, NULL);
        (void)kevent(g_poller_kq, &kev, 1, NULL, 0, NULL);
    }
#elif defined(__linux__)
    if (g_poller_ep >= 0) {
        (void)epoll_ctl(g_poller_ep, EPOLL_CTL_DEL, fd, NULL);
    }
    (void)is_write;
#else
    (void)fd; (void)is_write;
#endif
}

static int tn_poller_unlink_fd_wait_locked(TautTask* target) {
    TautTask** pp = &g_fd_wait_head;
    while (*pp != NULL) {
        if (*pp == target) {
            *pp = target->next_wait;
            target->next_wait = NULL;
            return 1;
        }
        pp = &(*pp)->next_wait;
    }
    return 0;
}

static void tn_poller_wakeup_locked(void) {
#ifdef __APPLE__
    if (g_poller_kq >= 0) {
        struct kevent kev;
        EV_SET(&kev, 1, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
        (void)kevent(g_poller_kq, &kev, 1, NULL, 0, NULL);
    }
#elif defined(__linux__)
    if (g_poller_evfd >= 0) {
        uint64_t one = 1;
        ssize_t _r = write(g_poller_evfd, &one, sizeof(one));
        (void)_r;
    }
#else
    pthread_cond_signal(&g_poller_cv);
#endif
}

static void* tn_poller_loop(void* arg) {
    (void)arg;
    for (;;) {
        uint64_t now = tn_mono_ms();
        TautTask* ready_list = NULL;
        uint64_t next_dl = UINT64_MAX;

        pthread_mutex_lock(&g_poller_mu);
        TautTask** pp = &g_timer_head;
        while (*pp != NULL) {
            TautTask* cur = *pp;
            if (cur->wait_deadline_ms <= now) {
                *pp = cur->next_wait;
                cur->next_wait = ready_list;
                ready_list = cur;
            } else {
                if (cur->wait_deadline_ms < next_dl) next_dl = cur->wait_deadline_ms;
                pp = &cur->next_wait;
            }
        }
        TautTask** fp = &g_fd_wait_head;
        while (*fp != NULL) {
            TautTask* cur = *fp;
            if (cur->wait_deadline_ms <= now) {
                *fp = cur->next_wait;
                cur->next_wait = ready_list;
                tn_poller_del_fd_locked(cur->wait_fd, cur->wait_is_write);
                ready_list = cur;
            } else {
                if (cur->wait_deadline_ms < next_dl) next_dl = cur->wait_deadline_ms;
                fp = &cur->next_wait;
            }
        }
        pthread_mutex_unlock(&g_poller_mu);

        while (ready_list != NULL) {
            TautTask* nxt = ready_list->next_wait;
            ready_list->next_wait = NULL;
            tn_sched_wake_async_task(ready_list);
            ready_list = nxt;
        }

        int wait_ms = 50;
        if (next_dl != UINT64_MAX) {
            uint64_t now2 = tn_mono_ms();
            wait_ms = (next_dl <= now2) ? 0 : (int)((next_dl - now2) > 50ULL ? 50ULL : (next_dl - now2));
        }

#ifdef __APPLE__
        struct kevent evs[64];
        struct timespec ts;
        ts.tv_sec = wait_ms / 1000;
        ts.tv_nsec = (long)(wait_ms % 1000) * 1000000L;
        int n = kevent(g_poller_kq, NULL, 0, evs, 64, &ts);
        if (n > 0) {
            TautTask* fd_ready = NULL;
            pthread_mutex_lock(&g_poller_mu);
            for (int i = 0; i < n; i++) {
                if (evs[i].filter != EVFILT_USER && evs[i].udata != NULL) {
                    TautTask* wt = (TautTask*)evs[i].udata;
                    if (tn_poller_unlink_fd_wait_locked(wt)) {
                        wt->next_wait = fd_ready;
                        fd_ready = wt;
                    }
                }
            }
            pthread_mutex_unlock(&g_poller_mu);
            while (fd_ready != NULL) {
                TautTask* nxt = fd_ready->next_wait;
                fd_ready->next_wait = NULL;
                tn_sched_wake_async_task(fd_ready);
                fd_ready = nxt;
            }
        }
#elif defined(__linux__)
        struct epoll_event evs[64];
        int n = epoll_wait(g_poller_ep, evs, 64, wait_ms);
        if (n > 0) {
            TautTask* fd_ready = NULL;
            pthread_mutex_lock(&g_poller_mu);
            for (int i = 0; i < n; i++) {
                if (evs[i].data.ptr == NULL) {
                    uint64_t drain = 0;
                    ssize_t _r = read(g_poller_evfd, &drain, sizeof(drain));
                    (void)_r;
                } else {
                    TautTask* wt = (TautTask*)evs[i].data.ptr;
                    if (tn_poller_unlink_fd_wait_locked(wt)) {
                        wt->next_wait = fd_ready;
                        fd_ready = wt;
                    }
                }
            }
            pthread_mutex_unlock(&g_poller_mu);
            while (fd_ready != NULL) {
                TautTask* nxt = fd_ready->next_wait;
                fd_ready->next_wait = NULL;
                tn_sched_wake_async_task(fd_ready);
                fd_ready = nxt;
            }
        }
#else
        pthread_mutex_lock(&g_poller_mu);
        if (g_timer_head == NULL && g_fd_wait_head == NULL) {
            pthread_cond_wait(&g_poller_cv, &g_poller_mu);
        } else if (wait_ms > 0) {
#if defined(_WIN32)
            SleepConditionVariableSRW(&g_poller_cv, &g_poller_mu, (DWORD)wait_ms, 0);
#else
            struct timespec abs_dl;
            clock_gettime(CLOCK_REALTIME, &abs_dl);
            abs_dl.tv_nsec += (long)wait_ms * 1000000L;
            if (abs_dl.tv_nsec >= 1000000000L) { abs_dl.tv_sec++; abs_dl.tv_nsec -= 1000000000L; }
            pthread_cond_timedwait(&g_poller_cv, &g_poller_mu, &abs_dl);
#endif
        }
        pthread_mutex_unlock(&g_poller_mu);
#endif
    }
    return NULL;
}

static void tn_poller_ensure_started_locked(void) {
    if (g_poller_started) return;
#ifdef __APPLE__
    g_poller_kq = kqueue();
    if (g_poller_kq >= 0) {
        struct kevent kev;
        EV_SET(&kev, 1, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, NULL);
        (void)kevent(g_poller_kq, &kev, 1, NULL, 0, NULL);
    }
#elif defined(__linux__)
    g_poller_ep = epoll_create1(EPOLL_CLOEXEC);
    g_poller_evfd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    if (g_poller_ep >= 0 && g_poller_evfd >= 0) {
        struct epoll_event ev;
        memset(&ev, 0, sizeof(ev));
        ev.events = EPOLLIN | EPOLLET;
        ev.data.ptr = NULL;
        (void)epoll_ctl(g_poller_ep, EPOLL_CTL_ADD, g_poller_evfd, &ev);
    }
#endif
    pthread_t th;
    if (pthread_create(&th, NULL, tn_poller_loop, NULL) == 0) {
        pthread_detach(th);
    }
    g_poller_started = 1;
}

static void tn_poller_park_timer(TautTask* t, uint64_t deadline_ms) {
    if (deadline_ms <= tn_mono_ms()) {
        tn_sched_wake_async_task(t);
        return;
    }
    pthread_mutex_lock(&g_poller_mu);
    tn_poller_ensure_started_locked();
    t->wait_deadline_ms = deadline_ms;
    t->next_wait = g_timer_head;
    g_timer_head = t;
    tn_poller_wakeup_locked();
    pthread_mutex_unlock(&g_poller_mu);
}

static void tn_poller_park_fd(TautTask* t, int fd, int is_write) {
    pthread_mutex_lock(&g_poller_mu);
    tn_poller_ensure_started_locked();
    t->wait_fd = fd;
    t->wait_is_write = is_write;
    t->wait_deadline_ms = tn_mono_ms() + 50ULL; /* Bounded 50ms watchdog so coroutine timeouts NEVER stall */
    t->next_wait = g_fd_wait_head;
    g_fd_wait_head = t;
#ifdef __APPLE__
    struct kevent kev;
    EV_SET(&kev, (uintptr_t)fd, is_write ? EVFILT_WRITE : EVFILT_READ,
           EV_ADD | EV_ENABLE | EV_ONESHOT, 0, 0, (void*)t);
    int r = kevent(g_poller_kq, &kev, 1, NULL, 0, NULL);
    if (r < 0) {
        (void)tn_poller_unlink_fd_wait_locked(t);
        pthread_mutex_unlock(&g_poller_mu);
        tn_sched_wake_async_task(t);
        return;
    }
    tn_poller_wakeup_locked();
    pthread_mutex_unlock(&g_poller_mu);
#elif defined(__linux__)
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = (is_write ? EPOLLOUT : EPOLLIN) | EPOLLONESHOT;
    ev.data.ptr = (void*)t;
    int r = epoll_ctl(g_poller_ep, EPOLL_CTL_ADD, fd, &ev);
    if (r < 0) r = epoll_ctl(g_poller_ep, EPOLL_CTL_MOD, fd, &ev);
    if (r < 0) {
        (void)tn_poller_unlink_fd_wait_locked(t);
        pthread_mutex_unlock(&g_poller_mu);
        tn_sched_wake_async_task(t);
        return;
    }
    tn_poller_wakeup_locked();
    pthread_mutex_unlock(&g_poller_mu);
#else
    (void)tn_poller_unlink_fd_wait_locked(t);
    pthread_mutex_unlock(&g_poller_mu);
    tn_sched_wake_async_task(t);
#endif
}

/* ===== Forward declarations for P/M execution & handoff ===== */
static void* tn_m_worker_loop(void* arg);

static TautM* tn_m_alloc_and_start(TautP* initial_p) {
    TautM* m = (TautM*)calloc(1, sizeof(TautM));
    m->m_id = tn_atom_fetch_add_i64(&g_next_m_id, 1, TN_ATOM_RELAXED);
    m->handoff_p = initial_p;
    pthread_mutex_init(&m->wake_mu, NULL);
    pthread_cond_init(&m->wake_cv, NULL);
    if (pthread_create(&m->th, NULL, tn_m_worker_loop, m) != 0) {
        pthread_cond_destroy(&m->wake_cv);
        pthread_mutex_destroy(&m->wake_mu);
        free(m);
        return NULL;
    }
    pthread_detach(m->th);
    return m;
}

/* Hands a detached P to an idle M from pool (or spawns a fresh M if under TN_MAX_MS). */
static void tn_handoff_p_to_m(TautP* p) {
    tn_atom_store_i64(&p->preempt_flag, 0, TN_ATOM_RELAXED);
    tn_atom_store_u64(&p->run_start_ns, 0, TN_ATOM_RELAXED);
    tn_atom_store_u64(&p->syscall_start_ns, 0, TN_ATOM_RELAXED);
    tn_atom_fetch_add_u64(&p->run_epoch, 1, TN_ATOM_RELAXED);
    p->last_seen_epoch = tn_atom_load_u64(&p->run_epoch, TN_ATOM_RELAXED);
    tn_atom_store_i64(&p->status, TN_P_SCHED, TN_ATOM_RELEASE);

    pthread_mutex_lock(&g_m_pool_mu);
    TautM* m = g_idle_m_head;
    if (m != NULL) {
        g_idle_m_head = m->next_idle;
        m->next_idle = NULL;
        m->in_idle_pool = 0;
        pthread_mutex_unlock(&g_m_pool_mu);

        pthread_mutex_lock(&m->wake_mu);
        m->handoff_p = p;
        pthread_cond_signal(&m->wake_cv);
        pthread_mutex_unlock(&m->wake_mu);
        return;
    }
    if (g_total_ms < TN_MAX_MS) {
        g_total_ms++;
        pthread_mutex_unlock(&g_m_pool_mu);
        if (!tn_m_alloc_and_start(p)) {
            pthread_mutex_lock(&g_m_pool_mu);
            g_total_ms--;
            pthread_mutex_unlock(&g_m_pool_mu);
            tn_atom_store_i64(&p->status, TN_P_IDLE, TN_ATOM_RELEASE);
        }
        return;
    }
    pthread_mutex_unlock(&g_m_pool_mu);
    /* Saturated at TN_MAX_MS: mark P idle so next returning M claims it */
    tn_atom_store_i64(&p->status, TN_P_IDLE, TN_ATOM_RELEASE);
}

static void tn_sysmon_detach_p(TautP* p, int64_t expected_status) {
    if (tn_atom_cas_i64(&p->status, &expected_status, TN_P_HANDOFF, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
        tn_atom_fetch_add_i64(&g_sched_detaches, 1, TN_ATOM_RELAXED);
        tn_handoff_p_to_m(p);
    }
}

static inline TautM* tn_sched_get_or_claim_m(void);

#ifndef TAUT_RT_PURE_TAUT_SYNC
/* Executes ONE `TautTask` (either SyncClosure or Stackless AsyncFrame) on M (with optional bound P). */
static void tn_sched_run_task(TautTask* t, TautM* m) {
    TautP* p = (m != NULL) ? m->p : NULL;
    if (p != NULL) {
        tn_atom_fetch_add_u64(&p->run_epoch, 1, TN_ATOM_RELAXED);
        tn_atom_store_u64(&p->run_start_ns, tn_mono_ns(), TN_ATOM_RELAXED);
        tn_atom_store_i64(&p->preempt_flag, 0, TN_ATOM_RELAXED);
        /* Release ownership of P->ring/priv: sysmon may now detach P if user code blocks! */
        tn_atom_store_i64(&p->status, TN_P_USER, TN_ATOM_RELEASE);
    }

#ifdef TAUT_JIT_RUNTIME
    void* jit_guard = taut_jit_enter_ctx(t->jit_ctx);
    t->jit_ctx = NULL;
#endif

    int task_completed = 1;
    int64_t res = 0;
    int64_t wait_hint = 0;
    int was_preempted = 0;

    if (TAUT_LIKELY(t->kind == TN_TASK_SYNC_CLOSURE)) {
        int64_t cl = t->closure;
        int64_t fn_addr = ((TautObj*)(uintptr_t)cl)->fields[0];
        if (fn_addr != 0) {
            int64_t (*fn)(int64_t) = (int64_t (*)(int64_t))(uintptr_t)fn_addr;
            res = fn(cl);
        }
        taut_rc_dec(cl);
    } else {
#ifndef TAUT_SKIP_ASYNC
        /* Stackless AsyncFrame polling directly on M:N worker (ZERO stack growth on suspend!).
         * Use `tn_sched_get_or_claim_m()` when `m == NULL` (e.g., main-thread `sched.join` inline help)
         * so the 64-poll Coop Poll Budget applies identically on helper/main threads too! */
        int64_t frame = t->closure;
        TautM* budget_m = (m != NULL) ? m : tn_sched_get_or_claim_m();
        int64_t prev_in_async = 0;
        int64_t prev_budget = TN_ASYNC_POLL_BUDGET;
        if (budget_m != NULL) {
            prev_in_async = budget_m->in_async_task;
            prev_budget = budget_m->async_poll_budget;
            budget_m->in_async_task = 1;
            budget_m->async_poll_budget = TN_ASYNC_POLL_BUDGET;
        }
        int64_t ready = taut_async_poll_frame(frame);
        int budget_exhausted = (budget_m != NULL && budget_m->async_poll_budget <= 0);
        if (budget_m != NULL) {
            budget_m->in_async_task = prev_in_async;
            budget_m->async_poll_budget = prev_budget;
        }
#ifdef TAUT_JIT_RUNTIME
        if (ready == 0 && taut_rt_has_host_error() != 0) {
            taut_rc_dec(frame);
            res = 0;
            task_completed = 1;
        } else
#endif
        if (ready != 0) {
            res = taut_async_take_result(frame);
            taut_rc_dec(frame);
            task_completed = 1;
        } else {
            task_completed = 0;
            int64_t child_fr = ((TautObj*)(uintptr_t)frame)->fields[3];
            if (child_fr != 0) taut_rc_mark_shared(child_fr);
            wait_hint = taut_async_wait_hint(frame);
            if ((m != NULL && m->p != NULL && tn_atom_load_i64(&m->p->preempt_flag, TN_ATOM_RELAXED) != 0)
                || budget_exhausted) {
                was_preempted = 1;
            }
        }
#else
        task_completed = 1;
#endif
    }

#ifdef TAUT_JIT_RUNTIME
    if (!task_completed) {
        /* Preserve JIT executable arena + host-error context across suspend/resume! */
        t->jit_ctx = taut_jit_capture_ctx();
    }
    taut_jit_leave_ctx(jit_guard);
#endif

    /* Attempt to reclaim exclusive P ownership (TN_P_USER -> TN_P_SCHED).
     * If CAS fails, sysmon detached P while we were blocked: clear m->p and DO NOT touch p! */
    if (m != NULL && m->p != NULL) {
        TautP* cur_p = m->p;
        int64_t exp = TN_P_USER;
        if (tn_atom_cas_i64(&cur_p->status, &exp, TN_P_SCHED, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
            tn_atom_store_u64(&cur_p->run_start_ns, 0, TN_ATOM_RELAXED);
            tn_atom_store_i64(&cur_p->preempt_flag, 0, TN_ATOM_RELAXED);
            tn_atom_fetch_add_u64(&cur_p->run_epoch, 1, TN_ATOM_RELAXED);
            if (task_completed) {
                tn_atom_fetch_add_i64(&cur_p->local_completed, 1, TN_ATOM_RELAXED);
            }
        } else {
            /* Detached by sysmon! Safely abandon old P reference with zero races. */
            m->p = NULL;
            if (!task_completed) was_preempted = 1;
        }
    } else if (task_completed) {
        tn_atom_fetch_add_i64(&g_workers[g_num_workers + TN_INJ_SHARDS].local_completed, 1, TN_ATOM_RELAXED);
    }

    if (task_completed) {
        t->result = res;
        tn_atom_store_i64(&t->done, 1, TN_ATOM_SEQ_CST);
        TautJoinWaitShard* jw = &g_join_waiters[(((uintptr_t)t) >> 6) & (TN_JOIN_SHARDS - 1)];
        if (TAUT_UNLIKELY(tn_atom_load_i32(&jw->waiters, TN_ATOM_SEQ_CST) > 0)) {
            pthread_mutex_lock(&jw->mu);
            pthread_cond_broadcast(&jw->cv);
            pthread_mutex_unlock(&jw->mu);
        }
        tn_task_release(t);
    } else {
        if (was_preempted) {
            tn_atom_fetch_add_i64(&g_sched_preemptions, 1, TN_ATOM_RELAXED);
        }
        uint64_t h = (uint64_t)wait_hint;
        int kind = (int)((h >> TN_WAIT_SHIFT) & 7ULL);
        uint64_t payload = h & TN_WAIT_PAYLOAD_MASK;
        if (kind == TN_WAIT_YIELD) {
            /* Preempted tasks go to the global queue (Go `gopreempt_m -> globrunqput`) so they
             * NEVER monopolize their local P ring and starve newly injected latency-sensitive tasks! */
            if (!was_preempted && m != NULL && m->p != NULL) {
                if (!tn_deque_push_owner(m->p, t)) {
                    tn_sched_wake_async_task(t);
                } else {
                    tn_wake_one_sleeper();
                }
            } else {
                tn_sched_wake_async_task(t);
            }
        } else if (kind == TN_WAIT_BLOCKING) {
            tn_blocking_park_task((TautBlockingReq*)(uintptr_t)payload, t);
        } else if (kind == TN_WAIT_TIMER) {
            tn_poller_park_timer(t, payload);
        } else if (kind == TN_WAIT_READ || kind == TN_WAIT_WRITE) {
            tn_poller_park_fd(t, (int)payload, kind == TN_WAIT_WRITE);
        } else {
            tn_sched_wake_async_task(t);
        }
    }
}
#else
extern void taut_sched_run_task_abi(int64_t t, int64_t m);
static inline void tn_sched_run_task(TautTask* t, TautM* m) {
    taut_sched_run_task_abi((int64_t)(uintptr_t)t, (int64_t)(uintptr_t)m);
}
#endif /* !TAUT_RT_PURE_TAUT_SYNC */

/* Go-style background sysmon watchdog (0.5ms quantum): Per-P preemption + 2ms/10ms M-detach! */
static void* tn_sysmon_loop(void* arg) {
    (void)arg;
#ifdef __APPLE__
    /* Match worker QoS so Apple Silicon never priority-inverts sysmon behind CPU-hog workers. */
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
#if !defined(_WIN32)
    struct timespec ts;
    ts.tv_sec = 0;
    ts.tv_nsec = 500000L; /* 0.5 ms */
#endif
    for (;;) {
#if defined(_WIN32)
        Sleep(1);
#else
        nanosleep(&ts, NULL);
#endif
        uint64_t now = tn_mono_ns();
        int any_preempt = 0;
        for (int i = 0; i < g_num_workers; i++) {
            TautP* p = &g_workers[i];
            int64_t st = tn_atom_load_i64(&p->status, TN_ATOM_ACQUIRE);
            if (st == TN_P_SYSCALL) {
                uint64_t sc_ns = tn_atom_load_u64(&p->syscall_start_ns, TN_ATOM_RELAXED);
                if (sc_ns != 0 && now > sc_ns) {
                    int64_t act = taut_rt_core_sysmon_action(
                        TN_P_SYSCALL, 1, (int64_t)(now - sc_ns),
                        (int64_t)TN_PREEMPT_QUANTUM_NS, (int64_t)TN_ACTIVE_DETACH_NS, (int64_t)TN_PASSIVE_DETACH_NS);
                    if (act == TAUT_RT_CORE_SYSMON_DETACH_ACTIVE) {
                        tn_sysmon_detach_p(p, TN_P_SYSCALL);
                    }
                }
            } else if (st == TN_P_USER) {
                if (tn_atom_load_i64(&p->preempt_flag, TN_ATOM_RELAXED) != 0) {
                    any_preempt = 1;
                }
                uint64_t ep = tn_atom_load_u64(&p->run_epoch, TN_ATOM_RELAXED);
                uint64_t rs_ns = tn_atom_load_u64(&p->run_start_ns, TN_ATOM_RELAXED);
                if (rs_ns != 0 && now > rs_ns) {
                    int64_t same_ep = (ep == p->last_seen_epoch) ? 1 : 0;
                    int64_t act = taut_rt_core_sysmon_action(
                        TN_P_USER, same_ep, (int64_t)(now - rs_ns),
                        (int64_t)TN_PREEMPT_QUANTUM_NS, (int64_t)TN_ACTIVE_DETACH_NS, (int64_t)TN_PASSIVE_DETACH_NS);
                    if (act == TAUT_RT_CORE_SYSMON_DETACH_PASSIVE) {
                        tn_sysmon_detach_p(p, TN_P_USER);
                    } else if (act == TAUT_RT_CORE_SYSMON_PREEMPT) {
                        tn_atom_store_i64(&p->preempt_flag, 1, TN_ATOM_RELAXED);
                        any_preempt = 1;
                    } else if (!same_ep) {
                        p->last_seen_epoch = ep;
                        /* If sysmon was delayed past the preemption quantum on a loaded host,
                         * flag preemption immediately on first observation instead of waiting another tick. */
                        if ((now - rs_ns) >= TN_PREEMPT_QUANTUM_NS) {
                            tn_atom_store_i64(&p->preempt_flag, 1, TN_ATOM_RELAXED);
                            any_preempt = 1;
                        }
                    }
                }
            } else if (st == TN_P_IDLE && tn_sched_any_work()) {
                int64_t exp = TN_P_IDLE;
                if (tn_atom_cas_i64(&p->status, &exp, TN_P_HANDOFF, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
                    tn_handoff_p_to_m(p);
                }
            }
        }
        tn_atom_store_u32(&taut_preempt_flag, any_preempt ? 1U : 0U, TN_ATOM_RELAXED);
    }
    return NULL;
}

static inline uint64_t tn_fast_ticks(void) {
#if defined(__aarch64__) && !defined(_WIN32)
    uint64_t v;
    __asm__ __volatile__("mrs %0, cntvct_el0" : "=r"(v));
    return v;
#else
    return tn_mono_ns();
#endif
}

/* Attempt to claim an idle P directly without parking M. */
#ifndef TAUT_RT_PURE_TAUT_SYNC
static TautP* tn_try_claim_idle_p(void) {
    for (int i = 0; i < g_num_workers; i++) {
        TautP* p = &g_workers[i];
        int64_t exp = TN_P_IDLE;
        if (tn_atom_cas_i64(&p->status, &exp, TN_P_SCHED, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
            tn_atom_store_i64(&p->preempt_flag, 0, TN_ATOM_RELAXED);
            tn_atom_store_u64(&p->run_start_ns, 0, TN_ATOM_RELAXED);
            tn_atom_store_u64(&p->syscall_start_ns, 0, TN_ATOM_RELAXED);
            return p;
        }
    }
    return NULL;
}
#else
extern int64_t taut_sched_try_claim_idle_p_abi(void);
static inline TautP* tn_try_claim_idle_p(void) {
    return (TautP*)(uintptr_t)taut_sched_try_claim_idle_p_abi();
}
#endif

static void* tn_m_worker_loop(void* arg) {
    TautM* m = (TautM*)arg;
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
    tn_tls_set_m(m);

    pthread_mutex_lock(&m->wake_mu);
    m->p = m->handoff_p;
    m->handoff_p = NULL;
    pthread_mutex_unlock(&m->wake_mu);

    tn_atom_fetch_add_i32(&g_workers_started, 1, TN_ATOM_RELEASE);

#if defined(__aarch64__) && !defined(_WIN32)
    const uint64_t idle_park_ticks = 24000ULL;
#else
    const uint64_t idle_park_ticks = 1000000ULL;
#endif

    for (;;) {
        /* If detached from our previous P, try to claim an idle P or park on g_idle_m_head! */
        while (m->p == NULL) {
            TautP* claimed = tn_try_claim_idle_p();
            if (claimed != NULL) {
                m->p = claimed;
                break;
            }
            pthread_mutex_lock(&g_m_pool_mu);
            m->next_idle = g_idle_m_head;
            g_idle_m_head = m;
            m->in_idle_pool = 1;
            pthread_mutex_unlock(&g_m_pool_mu);

            pthread_mutex_lock(&m->wake_mu);
            while (m->handoff_p == NULL && !m->shutdown) {
                pthread_cond_wait(&m->wake_cv, &m->wake_mu);
            }
            m->p = m->handoff_p;
            m->handoff_p = NULL;
            pthread_mutex_unlock(&m->wake_mu);
        }

        TautP* p = m->p;
        /* Go-style periodic global/injection fairness check every 16 dispatches (prevents local-ring starvation). */
        TautTask* t = NULL;
        if (TAUT_UNLIKELY(((p->local_completed) & 15) == 15)) {
            int vid = g_num_workers + (p->id & TN_INJ_MASK);
            t = tn_deque_steal_batch(&g_workers[vid], p);
            if (!t) t = tn_deque_steal_batch(&g_workers[g_num_workers + TN_INJ_SHARDS], p);
        }
        if (!t) t = tn_deque_pop_owner(p);
        if (!t) t = tn_sched_find_work(p);
        if (t) {
            if (TAUT_UNLIKELY(tn_atom_load_i64(&g_sched_spinning, TN_ATOM_RELAXED) == 0 &&
                              tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_RELAXED) > 0)) {
                if (p->priv_count > 0 || tn_sched_any_work()) {
                    tn_wake_one_sleeper();
                }
            }
            tn_sched_run_task(t, m);
            continue;
        }

        /* Go-style nmspinning cap (<= 1 active spinner) */
        int is_spinner = 0;
        int64_t cur_sp = tn_atom_load_i64(&g_sched_spinning, TN_ATOM_RELAXED);
        while (cur_sp < TN_MAX_SPINNING) {
            if (tn_atom_cas_i64(&g_sched_spinning, &cur_sp, cur_sp + 1, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
                is_spinner = 1;
                break;
            }
        }
        if (is_spinner) {
            uint64_t idle_start = tn_fast_ticks();
            uint32_t backoff = 32;
            for (;;) {
                t = tn_sched_find_work(p);
                if (t) {
                    int64_t rem = tn_atom_sub_fetch_i64(&g_sched_spinning, 1, TN_ATOM_ACQ_REL);
                    if (rem == 0 && tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_RELAXED) > 0 && tn_sched_any_work()) {
                        tn_wake_one_sleeper();
                    }
                    tn_sched_run_task(t, m);
                    break;
                }
                if ((tn_fast_ticks() - idle_start) >= idle_park_ticks) {
                    tn_atom_sub_fetch_i64(&g_sched_spinning, 1, TN_ATOM_ACQ_REL);
                    break;
                }
                for (uint32_t s = 0; s < backoff; s++) {
                    TAUT_CPU_PAUSE();
                }
                if (backoff < 256u) backoff <<= 1;
            }
            if (t) continue;
        }

        /* Park cleanly in kernel sleep on P's wake_cv (p->status == TN_P_SCHED so sysmon never detaches!) */
        pthread_mutex_lock(&p->wake_mu);
        tn_atom_store_i64(&p->sleeping, 1, TN_ATOM_SEQ_CST);
        tn_atom_fetch_add_i64(&g_sched_sleeping, 1, TN_ATOM_SEQ_CST);
        if (!tn_sched_any_work()) {
            pthread_cond_wait(&p->wake_cv, &p->wake_mu);
        }
        if (tn_atom_xchg_i64(&p->sleeping, 0, TN_ATOM_ACQ_REL) != 0) {
            tn_atom_fetch_sub_i64(&g_sched_sleeping, 1, TN_ATOM_RELEASE);
        }
        pthread_mutex_unlock(&p->wake_mu);
    }
    return NULL;
}

#ifdef TAUT_RT_PURE_TAUT_SYNC
typedef struct {
    volatile int64_t inited;
    int64_t workers_base;
    int64_t worker_stride;
    int64_t num_workers;
    int64_t num_queues;
    int64_t task_pool_base;
    int64_t task_pool_end;
    int64_t sleeping_ptr;
    int64_t spinning_ptr;
    int64_t preemptions_ptr;
    int64_t detaches_ptr;
    int64_t task_pool_cur_ptr;
    int64_t main_task_cur_ptr;
    int64_t main_stripe_ptr;
    int64_t ext_mu_ptr;
} TautSchedDesc;
static TautSchedDesc g_sched_desc;
#endif

TAUT_NOINLINE
static void tn_sched_init_slow(void) {
    pthread_mutex_lock(&g_sched_init_mu);
    if (!g_sched_inited) {
#ifdef __APPLE__
        pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
        pthread_key_create(&g_sched_m_key, NULL);
        g_sched_tls_ready = 1;
#if defined(_WIN32)
        SYSTEM_INFO si;
        GetSystemInfo(&si);
        long n = (long)(si.dwNumberOfProcessors > 0 ? si.dwNumberOfProcessors : 2);
#else
        long n = sysconf(_SC_NPROCESSORS_ONLN);
#endif
#ifdef __APPLE__
        int32_t perf_cpus = 0;
        size_t perf_sz = sizeof(perf_cpus);
        if (sysctlbyname("hw.perflevel0.physicalcpu", &perf_cpus, &perf_sz, NULL, 0) == 0 && perf_cpus >= 2) {
            n = (long)perf_cpus;
        }
#endif
        if (n > 2) n = n - 1;
        if (n < 2) n = 2;
        if (n > TN_MAX_WORKERS) n = TN_MAX_WORKERS;
        g_num_workers = (int)n;
        g_num_queues = g_num_workers + TN_INJ_SHARDS + 1;
        for (int i = 0; i < TN_JOIN_SHARDS; i++) {
            pthread_mutex_init(&g_join_waiters[i].mu, NULL);
            pthread_cond_init(&g_join_waiters[i].cv, NULL);
            g_join_waiters[i].waiters = 0;
        }
        for (int i = 0; i < g_num_queues; i++) {
            g_workers[i].head = 0;
            g_workers[i].tail = 0;
            g_workers[i].cached_head = 0;
            g_workers[i].status = (i < g_num_workers) ? TN_P_SCHED : TN_P_IDLE;
            g_workers[i].preempt_flag = 0;
            g_workers[i].run_epoch = 0;
            g_workers[i].last_seen_epoch = 0;
            g_workers[i].run_start_ns = 0;
            g_workers[i].syscall_start_ns = 0;
            g_workers[i].sleeping = 0;
            g_workers[i].priv_count = 0;
            g_workers[i].local_completed = 0;
            g_workers[i].local_steals = 0;
            g_workers[i].id = i;
            pthread_mutex_init(&g_workers[i].wake_mu, NULL);
            pthread_cond_init(&g_workers[i].wake_cv, NULL);
        }
#ifdef TAUT_RT_PURE_TAUT_SYNC
        g_sched_desc.workers_base = (int64_t)(uintptr_t)&g_workers[0];
        g_sched_desc.worker_stride = (int64_t)sizeof(TautP);
        g_sched_desc.num_workers = (int64_t)g_num_workers;
        g_sched_desc.num_queues = (int64_t)g_num_queues;
        g_sched_desc.task_pool_base = (int64_t)(uintptr_t)&g_task_pool[0];
        g_sched_desc.task_pool_end = (int64_t)(uintptr_t)&g_task_pool[TN_TASK_POOL_CAP];
        g_sched_desc.sleeping_ptr = (int64_t)(uintptr_t)&g_sched_sleeping;
        g_sched_desc.spinning_ptr = (int64_t)(uintptr_t)&g_sched_spinning;
        g_sched_desc.preemptions_ptr = (int64_t)(uintptr_t)&g_sched_preemptions;
        g_sched_desc.detaches_ptr = (int64_t)(uintptr_t)&g_sched_detaches;
        g_sched_desc.task_pool_cur_ptr = (int64_t)(uintptr_t)&g_task_pool_cursor;
        g_sched_desc.main_task_cur_ptr = (int64_t)(uintptr_t)&g_main_task_cursor;
        g_sched_desc.main_stripe_ptr = (int64_t)(uintptr_t)&g_main_stripe_seq;
        g_sched_desc.ext_mu_ptr = (int64_t)(uintptr_t)&g_ext_push_mu;
#endif
        pthread_mutex_lock(&g_m_pool_mu);
        g_total_ms = g_num_workers;
        pthread_mutex_unlock(&g_m_pool_mu);
        for (int i = 0; i < g_num_workers; i++) {
            (void)tn_m_alloc_and_start(&g_workers[i]);
        }
        while (tn_atom_load_i32(&g_workers_started, TN_ATOM_ACQUIRE) < g_num_workers) {
            sched_yield();
        }
        pthread_create(&g_sysmon_th, NULL, tn_sysmon_loop, NULL);
        pthread_detach(g_sysmon_th);
#ifdef TAUT_RT_PURE_TAUT_SYNC
        tn_atom_store_i64(&g_sched_desc.inited, 1, TN_ATOM_RELEASE);
#endif
        tn_atom_store_i64(&g_sched_inited, 1, TN_ATOM_RELEASE);
    }
    pthread_mutex_unlock(&g_sched_init_mu);
}

static inline void tn_sched_ensure_init(void) {
    if (TAUT_UNLIKELY(tn_atom_load_i64(&g_sched_inited, TN_ATOM_ACQUIRE) == 0)) {
        tn_sched_init_slow();
    }
}

static inline TautM* tn_sched_get_or_claim_m(void) {
    TautM* m = tn_tls_get_m();
    if (TAUT_LIKELY(m != NULL)) return m;
    int32_t exp = 0;
    if (tn_atom_cas_i32(&g_main_claimed, &exp, 1, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
        memset(&g_main_m, 0, sizeof(g_main_m));
        g_main_m.m_id = 0;
        g_main_m.is_main = 1;
        tn_tls_set_m(&g_main_m);
        return &g_main_m;
    }
    return NULL;
}

#ifndef TAUT_RT_PURE_TAUT_SYNC
/* Public Active Blocking Hooks (~1-3ns fast path; 2ms auto M-detach when blocked!) */
void taut_sched_enter_blocking(void) {
    if (TAUT_UNLIKELY(!tn_atom_load_i64(&g_sched_inited, TN_ATOM_RELAXED))) return;
    TautM* m = tn_tls_get_m();
    if (!m || !m->p) return;
    if (m->blocking_depth++ > 0) return;
    TautP* p = m->p;
    tn_atom_store_u64(&p->syscall_start_ns, tn_mono_ns(), TN_ATOM_RELAXED);
    int64_t exp = TN_P_USER;
    if (!tn_atom_cas_i64(&p->status, &exp, TN_P_SYSCALL, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
        m->p = NULL;
    }
}

void taut_sched_exit_blocking(void) {
    if (TAUT_UNLIKELY(!tn_atom_load_i64(&g_sched_inited, TN_ATOM_RELAXED))) return;
    TautM* m = tn_tls_get_m();
    if (!m || m->blocking_depth <= 0) return;
    if (--m->blocking_depth > 0) return;
    if (!m->p) return;
    TautP* p = m->p;
    int64_t exp = TN_P_SYSCALL;
    if (tn_atom_cas_i64(&p->status, &exp, TN_P_USER, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
        tn_atom_store_u64(&p->syscall_start_ns, 0, TN_ATOM_RELAXED);
    } else {
        m->p = NULL;
    }
}

int64_t taut_sched_enter_blocking_ret(void) {
    taut_sched_enter_blocking();
    return 0;
}

int64_t taut_sched_exit_blocking_ret(void) {
    taut_sched_exit_blocking();
    return 0;
}

typedef struct {
    int64_t closure;
#ifdef TAUT_JIT_RUNTIME
    void* jit_ctx;
#endif
} TautBlockingClosureArg;

static int64_t tn_blocking_closure_trampoline(int64_t raw_arg) {
    TautBlockingClosureArg* ba = (TautBlockingClosureArg*)(uintptr_t)raw_arg;
#ifdef TAUT_JIT_RUNTIME
    void* jit_guard = taut_jit_enter_ctx(ba->jit_ctx);
    ba->jit_ctx = NULL;
#endif
    int64_t cl = ba->closure;
    free(ba);
    int64_t res = 0;
    if (cl != 0) {
        int64_t fn_addr = ((TautObj*)(uintptr_t)cl)->fields[0];
        if (fn_addr != 0) {
            int64_t (*fn)(int64_t) = (int64_t (*)(int64_t))(uintptr_t)fn_addr;
            res = fn(cl);
        }
        taut_rc_dec(cl);
    }
#ifdef TAUT_JIT_RUNTIME
    taut_jit_leave_ctx(jit_guard);
#endif
    return res;
}

int64_t taut_blocking_spawn_closure(int64_t closure_ptr) {
    if (closure_ptr == 0) return 0;
    taut_rc_mark_shared(closure_ptr);
    TautBlockingClosureArg* ba = (TautBlockingClosureArg*)calloc(1, sizeof(TautBlockingClosureArg));
    if (!ba) return 0;
    ba->closure = taut_rc_inc(closure_ptr);
#ifdef TAUT_JIT_RUNTIME
    ba->jit_ctx = taut_jit_capture_ctx();
#endif
    return taut_sched_submit_blocking(&tn_blocking_closure_trampoline, (int64_t)(uintptr_t)ba);
}

/* Per-P Coop Poll Budget hook (invoked by `taut_async_poll_frame` on every nested poll). */
void taut_sched_consume_poll_budget(void) {
    if (TAUT_UNLIKELY(!tn_atom_load_i64(&g_sched_inited, TN_ATOM_RELAXED))) return;
    TautM* m = tn_tls_get_m();
    if (TAUT_LIKELY(m != NULL && m->in_async_task)) {
        if (m->async_poll_budget > 0) {
            m->async_poll_budget--;
            if (TAUT_UNLIKELY(m->async_poll_budget == 0)) {
                if (m->p != NULL) tn_atom_store_i64(&m->p->preempt_flag, 1, TN_ATOM_RELAXED);
                tn_atom_store_u32(&taut_preempt_flag, 1, TN_ATOM_RELAXED);
            }
        }
    }
}

int64_t taut_async_should_preempt(void) {
    TautM* m = tn_tls_get_m();
    if (TAUT_LIKELY(m != NULL && m->in_async_task)) {
        if (TAUT_UNLIKELY(m->async_poll_budget <= 0)) return 1;
        if (m->p != NULL) {
            return (int64_t)(tn_atom_load_i64(&m->p->preempt_flag, TN_ATOM_RELAXED) != 0);
        }
        return 1;
    }
    return 0;
}

int64_t taut_sched_should_preempt(void) {
    TautM* m = tn_tls_get_m();
    if (TAUT_LIKELY(m != NULL && m->p != NULL)) {
        return (int64_t)(tn_atom_load_i64(&m->p->preempt_flag, TN_ATOM_RELAXED) != 0);
    }
    return 0;
}

void taut_sched_preempt_point(void) {
    if (!tn_atom_load_i64(&g_sched_inited, TN_ATOM_RELAXED)) return;
    TautM* m = tn_tls_get_m();
    if (m && m->p) {
        if (tn_atom_load_i64(&m->p->preempt_flag, TN_ATOM_RELAXED) == 0) {
            return;
        }
        tn_atom_store_i64(&m->p->preempt_flag, 0, TN_ATOM_RELAXED);
    }
    tn_atom_store_u32(&taut_preempt_flag, 0, TN_ATOM_RELAXED);
    tn_atom_fetch_add_i64(&g_sched_preemptions, 1, TN_ATOM_RELAXED);
    if (m && m->preempt_depth < 4) {
        m->preempt_depth++;
        TautTask* next = tn_sched_find_work(NULL);
        if (next) {
            tn_sched_run_task(next, NULL);
        } else {
            sched_yield();
        }
        m->preempt_depth--;
    } else {
        sched_yield();
    }
}

static int64_t tn_sched_enqueue_task(TautTask* t, TautM* m) {
    int pushed = 0;
    uint64_t seq = 0;
    if (TAUT_LIKELY(m != NULL && m->is_main)) {
        seq = g_main_stripe_seq++;
        int shard = (int)((seq >> 4) & TN_INJ_MASK);
        pushed = tn_deque_push_owner(&g_workers[g_num_workers + shard], t);
    } else if (m != NULL && m->p != NULL) {
        TautP* p = m->p;
        int64_t exp = TN_P_USER;
        if (tn_atom_cas_i64(&p->status, &exp, TN_P_SCHED, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
            pushed = tn_deque_push_owner(p, t);
            tn_atom_store_i64(&p->status, TN_P_USER, TN_ATOM_RELEASE);
        } else {
            m->p = NULL;
            pthread_mutex_lock(&g_ext_push_mu);
            pushed = tn_deque_push_owner(&g_workers[g_num_workers + TN_INJ_SHARDS], t);
            pthread_mutex_unlock(&g_ext_push_mu);
        }
    } else {
        pthread_mutex_lock(&g_ext_push_mu);
        pushed = tn_deque_push_owner(&g_workers[g_num_workers + TN_INJ_SHARDS], t);
        pthread_mutex_unlock(&g_ext_push_mu);
    }
    if (TAUT_UNLIKELY(!pushed)) {
        tn_sched_run_task(t, NULL);
    } else {
        int64_t slp = tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_ACQUIRE);
        if (TAUT_UNLIKELY(slp >= g_num_workers ||
                          (slp > 0 && ((seq & 63u) == 0) &&
                           tn_atom_load_i64(&g_sched_spinning, TN_ATOM_ACQUIRE) == 0))) {
            tn_wake_one_sleeper();
        }
    }
    return (int64_t)(uintptr_t)t;
}

int64_t taut_sched_spawn_owned(int64_t closure_ptr) {
    if (closure_ptr == 0) return 0;
    taut_rc_mark_shared(closure_ptr);
    tn_sched_ensure_init();
    TautM* m = tn_sched_get_or_claim_m();
    TautTask* t = TAUT_LIKELY(m != NULL && m->is_main) ? tn_task_alloc_main() : tn_task_alloc();
    t->closure = closure_ptr;
    t->kind = TN_TASK_SYNC_CLOSURE;
#ifdef TAUT_JIT_RUNTIME
    t->jit_ctx = taut_jit_capture_ctx();
#endif
    return tn_sched_enqueue_task(t, m);
}

int64_t taut_sched_spawn(int64_t closure_ptr) {
    if (closure_ptr == 0) return 0;
    return taut_sched_spawn_owned(taut_rc_inc(closure_ptr));
}

int64_t taut_sched_spawn_async_owned(int64_t frame_ptr) {
    if (frame_ptr == 0) return 0;
    taut_rc_mark_shared(frame_ptr);
    tn_sched_ensure_init();
    TautM* m = tn_sched_get_or_claim_m();
    TautTask* t = TAUT_LIKELY(m != NULL && m->is_main) ? tn_task_alloc_main() : tn_task_alloc();
    t->closure = frame_ptr;
    t->kind = TN_TASK_ASYNC_FRAME;
#ifdef TAUT_JIT_RUNTIME
    t->jit_ctx = taut_jit_capture_ctx();
#endif
    return tn_sched_enqueue_task(t, m);
}

int64_t taut_sched_spawn_async(int64_t frame_ptr) {
    if (frame_ptr == 0) return 0;
    return taut_sched_spawn_async_owned(taut_rc_inc(frame_ptr));
}

int64_t taut_sched_join(int64_t handle) {
    if (handle == 0) return 0;
    TautTask* t = (TautTask*)(uintptr_t)handle;
    if (TAUT_LIKELY(tn_atom_load_i64(&t->done, TN_ATOM_ACQUIRE) != 0)) {
        int64_t res = t->result;
        tn_task_release(t);
        return res;
    }
    TautJoinWaitShard* jw = &g_join_waiters[(((uintptr_t)t) >> 6) & (TN_JOIN_SHARDS - 1)];
    int idle_spins = 0;
    while (!tn_atom_load_i64(&t->done, TN_ATOM_ACQUIRE)) {
        TautTask* help = tn_sched_find_work(NULL);
        if (help) {
            tn_sched_run_task(help, NULL);
            idle_spins = 0;
        } else if (idle_spins < 64) {
            TAUT_CPU_PAUSE();
            idle_spins++;
        } else {
            TAUT_ENTER_BLOCKING();
            pthread_mutex_lock(&jw->mu);
            tn_atom_fetch_add_i32(&jw->waiters, 1, TN_ATOM_SEQ_CST);
            while (!tn_atom_load_i64(&t->done, TN_ATOM_SEQ_CST) && !tn_sched_any_work()) {
#if defined(_WIN32)
                SleepConditionVariableSRW(&jw->cv, &jw->mu, 10, 0);
#else
                struct timespec abs_dl;
                clock_gettime(CLOCK_REALTIME, &abs_dl);
                abs_dl.tv_nsec += 10000000L;
                if (abs_dl.tv_nsec >= 1000000000L) { abs_dl.tv_sec++; abs_dl.tv_nsec -= 1000000000L; }
                pthread_cond_timedwait(&jw->cv, &jw->mu, &abs_dl);
#endif
            }
            tn_atom_sub_fetch_i32(&jw->waiters, 1, TN_ATOM_RELAXED);
            pthread_mutex_unlock(&jw->mu);
            TAUT_EXIT_BLOCKING();
            idle_spins = 0;
        }
    }
    int64_t res = t->result;
    tn_task_release(t);
    return res;
}

int64_t taut_sched_block_on_pending_async(int64_t frame) {
    int64_t h = taut_sched_spawn_async_owned(frame);
    if (TAUT_UNLIKELY(h == 0)) {
        taut_rc_dec(frame);
        return 0;
    }
    return taut_sched_join(h);
}

int64_t taut_sched_yield(void) {
    taut_sched_preempt_point();
    return 0;
}

int64_t taut_sched_workers(void) {
    tn_sched_ensure_init();
    return (int64_t)g_num_workers;
}

int64_t taut_sched_preemptions(void) {
    return tn_atom_load_i64(&g_sched_preemptions, TN_ATOM_RELAXED);
}

int64_t taut_sched_detaches(void) {
    return tn_atom_load_i64(&g_sched_detaches, TN_ATOM_RELAXED);
}

int64_t taut_sched_steals(void) {
    int64_t sum = 0;
    for (int i = 0; i < g_num_queues; i++) {
        sum += tn_atom_load_i64(&g_workers[i].local_steals, TN_ATOM_RELAXED);
    }
    return sum;
}

int64_t taut_sched_tasks_completed(void) {
    int64_t sum = 0;
    for (int i = 0; i < g_num_queues; i++) {
        sum += tn_atom_load_i64(&g_workers[i].local_completed, TN_ATOM_RELAXED);
    }
    return sum;
}
#else
/* Thin OS/TLS/condvar leaf hooks consumed by `packages/taut-rt/sync/mn_sched_core.taut` (~28 LOC). */
int64_t taut_sched_desc_abi(void) { return (int64_t)(uintptr_t)&g_sched_desc; }
void taut_sched_ensure_init_abi(void) { tn_sched_ensure_init(); }
int64_t taut_sched_tls_get_m_abi(void) { return (int64_t)(uintptr_t)tn_tls_get_m(); }
int64_t taut_sched_get_or_claim_m_abi(void) { return (int64_t)(uintptr_t)tn_sched_get_or_claim_m(); }
int64_t taut_sched_mono_ns_abi(void) { return (int64_t)tn_mono_ns(); }
void taut_sched_p_signal_abi(int64_t p_idx) {
    if (p_idx < 0 || p_idx >= g_num_workers) return;
    pthread_mutex_lock(&g_workers[p_idx].wake_mu);
    pthread_cond_signal(&g_workers[p_idx].wake_cv);
    pthread_mutex_unlock(&g_workers[p_idx].wake_mu);
}
void taut_sched_join_wake_abi(int64_t shard_idx) {
    TautJoinWaitShard* jw = &g_join_waiters[shard_idx & (TN_JOIN_SHARDS - 1)];
    if (TAUT_UNLIKELY(tn_atom_load_i32(&jw->waiters, TN_ATOM_SEQ_CST) > 0)) {
        pthread_mutex_lock(&jw->mu);
        pthread_cond_broadcast(&jw->cv);
        pthread_mutex_unlock(&jw->mu);
    }
}
void taut_sched_poller_park_timer_abi(int64_t task_ptr, int64_t deadline_ms) {
    tn_poller_park_timer((TautTask*)(uintptr_t)task_ptr, (uint64_t)deadline_ms);
}
void taut_sched_poller_park_fd_abi(int64_t task_ptr, int64_t fd, int64_t is_write) {
    tn_poller_park_fd((TautTask*)(uintptr_t)task_ptr, (int)fd, (int)is_write);
}
void taut_sched_set_preempt_flag_abi(int64_t val) {
    tn_atom_store_u32(&taut_preempt_flag, val ? 1U : 0U, TN_ATOM_RELAXED);
}
void taut_sched_join_park_abi(int64_t task_ptr, int64_t shard_idx) {
    TautTask* t = (TautTask*)(uintptr_t)task_ptr;
    TautJoinWaitShard* jw = &g_join_waiters[shard_idx & (TN_JOIN_SHARDS - 1)];
    pthread_mutex_lock(&jw->mu);
    tn_atom_fetch_add_i32(&jw->waiters, 1, TN_ATOM_SEQ_CST);
    while (!tn_atom_load_i64(&t->done, TN_ATOM_SEQ_CST) && !tn_sched_any_work()) {
#if defined(_WIN32)
        SleepConditionVariableSRW(&jw->cv, &jw->mu, 10, 0);
#else
        struct timespec abs_dl;
        clock_gettime(CLOCK_REALTIME, &abs_dl);
        abs_dl.tv_nsec += 10000000L;
        if (abs_dl.tv_nsec >= 1000000000L) { abs_dl.tv_sec++; abs_dl.tv_nsec -= 1000000000L; }
        pthread_cond_timedwait(&jw->cv, &jw->mu, &abs_dl);
#endif
    }
    tn_atom_sub_fetch_i32(&jw->waiters, 1, TN_ATOM_RELAXED);
    pthread_mutex_unlock(&jw->mu);
}
#endif /* !TAUT_RT_PURE_TAUT_SYNC */

/* =========================================================================
 * Condvar (with nanosecond timeout), Sharded Futex Wait/Notify (32/64-bit),
 * and Width-Parameterized Cross-Thread Atomic Memory Primitives (1/2/4/8B)
 * ========================================================================= */

static int taut_cond_timedwait_ns_impl(pthread_cond_t* cv, pthread_mutex_t* mu, int64_t timeout_ns) {
    if (timeout_ns < 0) {
        pthread_cond_wait(cv, mu);
        return 0;
    }
    if (timeout_ns == 0) {
        return 1;
    }
#if defined(_WIN32)
    int64_t ms64 = (timeout_ns + 999999LL) / 1000000LL;
    if (ms64 <= 0) ms64 = 1;
    DWORD ms = (ms64 > (int64_t)(INFINITE - 1)) ? (INFINITE - 1) : (DWORD)ms64;
    BOOL ok = SleepConditionVariableSRW(cv, mu, ms, 0);
    return ok ? 0 : 1;
#else
    struct timespec abs_dl;
    clock_gettime(CLOCK_REALTIME, &abs_dl);
    int64_t add_sec = timeout_ns / 1000000000LL;
    int64_t add_ns  = timeout_ns % 1000000000LL;
    if (add_sec > 3153600000LL) add_sec = 3153600000LL;
    abs_dl.tv_sec += (time_t)add_sec;
    abs_dl.tv_nsec += (long)add_ns;
    if (abs_dl.tv_nsec >= 1000000000L) {
        abs_dl.tv_sec += 1;
        abs_dl.tv_nsec -= 1000000000L;
    }
    int rc = pthread_cond_timedwait(cv, mu, &abs_dl);
    return (rc == ETIMEDOUT) ? 1 : 0;
#endif
}

#ifndef TAUT_RT_PURE_TAUT_SYNC
int64_t taut_condvar_new(void) {
    pthread_cond_t* cv = (pthread_cond_t*)malloc(sizeof(pthread_cond_t));
    if (!cv) return 0;
    pthread_cond_init(cv, NULL);
    return (int64_t)(uintptr_t)cv;
}

int64_t taut_condvar_free(int64_t handle) {
    if (handle != 0) {
        pthread_cond_t* cv = (pthread_cond_t*)(uintptr_t)handle;
        pthread_cond_destroy(cv);
        free(cv);
    }
    return 0;
}

int64_t taut_condvar_wait(int64_t handle, int64_t mutex_obj) {
    if (handle == 0 || mutex_obj == 0) return 0;
    pthread_cond_t* cv = (pthread_cond_t*)(uintptr_t)handle;
    pthread_mutex_t* mu = (pthread_mutex_t*)(uintptr_t)((TautObj*)(uintptr_t)mutex_obj)->fields[0];
    TAUT_ENTER_BLOCKING();
    pthread_cond_wait(cv, mu);
    TAUT_EXIT_BLOCKING();
    return 0;
}

int64_t taut_condvar_wait_timeout_ns(int64_t handle, int64_t mutex_obj, int64_t timeout_ns) {
    if (handle == 0 || mutex_obj == 0) return 0;
    pthread_cond_t* cv = (pthread_cond_t*)(uintptr_t)handle;
    pthread_mutex_t* mu = (pthread_mutex_t*)(uintptr_t)((TautObj*)(uintptr_t)mutex_obj)->fields[0];
    TAUT_ENTER_BLOCKING();
    int timed_out = taut_cond_timedwait_ns_impl(cv, mu, timeout_ns);
    TAUT_EXIT_BLOCKING();
    return timed_out ? 0 : 1;
}

int64_t taut_condvar_notify_one(int64_t handle) {
    if (handle != 0) {
        pthread_cond_signal((pthread_cond_t*)(uintptr_t)handle);
    }
    return 0;
}

int64_t taut_condvar_notify_all(int64_t handle) {
    if (handle != 0) {
        pthread_cond_broadcast((pthread_cond_t*)(uintptr_t)handle);
    }
    return 0;
}

#define TAUT_FUTEX_BUCKETS 64

typedef struct TautFutexWaiter {
    uintptr_t addr;
    pthread_cond_t cv;
    int woken;
    struct TautFutexWaiter* prev;
    struct TautFutexWaiter* next;
} TautFutexWaiter;

typedef struct {
    pthread_mutex_t mu;
    TautFutexWaiter* head;
    TautFutexWaiter* tail;
} TautFutexBucket;

static TautFutexBucket g_futex_buckets[TAUT_FUTEX_BUCKETS];
static volatile int32_t g_futex_init_state = 0;

static void taut_futex_ensure_init(void) {
    if (TAUT_LIKELY(tn_atom_load_i32(&g_futex_init_state, TN_ATOM_ACQUIRE) == 2)) return;
    int32_t expected = 0;
    if (tn_atom_cas_i32(&g_futex_init_state, &expected, 1, TN_ATOM_ACQ_REL, TN_ATOM_ACQUIRE)) {
        for (int i = 0; i < TAUT_FUTEX_BUCKETS; i++) {
            pthread_mutex_init(&g_futex_buckets[i].mu, NULL);
            g_futex_buckets[i].head = NULL;
            g_futex_buckets[i].tail = NULL;
        }
        tn_atom_store_i32(&g_futex_init_state, 2, TN_ATOM_RELEASE);
    } else {
        while (tn_atom_load_i32(&g_futex_init_state, TN_ATOM_ACQUIRE) != 2) {
            TAUT_CPU_PAUSE();
        }
    }
}

static inline size_t taut_futex_hash(uintptr_t addr) {
    return (size_t)(((addr >> 2) ^ (addr >> 9) ^ (addr >> 16)) & (TAUT_FUTEX_BUCKETS - 1));
}

static inline void taut_futex_unlink(TautFutexBucket* b, TautFutexWaiter* w) {
    if (w->prev) w->prev->next = w->next;
    else b->head = w->next;
    if (w->next) w->next->prev = w->prev;
    else b->tail = w->prev;
    w->prev = NULL;
    w->next = NULL;
}

static int64_t taut_atomic_wait_common(uintptr_t addr, int is64, uint64_t expected, int64_t timeout_ns) {
    if (addr == 0) return 1;
    taut_futex_ensure_init();
    TautFutexBucket* b = &g_futex_buckets[taut_futex_hash(addr)];
    pthread_mutex_lock(&b->mu);
    int eq = 0;
    if (is64) {
        uint64_t cur = tn_atom_load_u64((volatile uint64_t*)addr, TN_ATOM_SEQ_CST);
        eq = (cur == expected);
    } else {
        uint32_t cur = tn_atom_load_u32((volatile uint32_t*)addr, TN_ATOM_SEQ_CST);
        eq = (cur == (uint32_t)expected);
    }
    if (!eq) {
        pthread_mutex_unlock(&b->mu);
        return 1; /* WAIT_NOT_EQUAL */
    }
    if (timeout_ns == 0) {
        pthread_mutex_unlock(&b->mu);
        return 2; /* WAIT_TIMED_OUT */
    }
    TautFutexWaiter w;
    w.addr = addr;
    w.woken = 0;
    w.prev = b->tail;
    w.next = NULL;
    pthread_cond_init(&w.cv, NULL);
    if (b->tail) b->tail->next = &w;
    else b->head = &w;
    b->tail = &w;

    TAUT_ENTER_BLOCKING();
    if (timeout_ns < 0) {
        while (!w.woken) {
            pthread_cond_wait(&w.cv, &b->mu);
        }
    } else {
#if defined(_WIN32)
        ULONGLONG start_ms = GetTickCount64();
        int64_t total_ms = (timeout_ns + 999999LL) / 1000000LL;
        if (total_ms <= 0) total_ms = 1;
        while (!w.woken) {
            ULONGLONG elapsed = GetTickCount64() - start_ms;
            if ((int64_t)elapsed >= total_ms) break;
            int64_t rem = total_ms - (int64_t)elapsed;
            DWORD ms = (rem > (int64_t)(INFINITE - 1)) ? (INFINITE - 1) : (DWORD)rem;
            BOOL ok = SleepConditionVariableSRW(&w.cv, &b->mu, ms, 0);
            if (!ok && !w.woken) break;
        }
#else
        struct timespec abs_dl;
        clock_gettime(CLOCK_REALTIME, &abs_dl);
        int64_t add_sec = timeout_ns / 1000000000LL;
        int64_t add_ns  = timeout_ns % 1000000000LL;
        if (add_sec > 3153600000LL) add_sec = 3153600000LL;
        abs_dl.tv_sec += (time_t)add_sec;
        abs_dl.tv_nsec += (long)add_ns;
        if (abs_dl.tv_nsec >= 1000000000L) {
            abs_dl.tv_sec += 1;
            abs_dl.tv_nsec -= 1000000000L;
        }
        while (!w.woken) {
            int rc = pthread_cond_timedwait(&w.cv, &b->mu, &abs_dl);
            if (rc == ETIMEDOUT) break;
        }
#endif
    }
    TAUT_EXIT_BLOCKING();

    int woken = w.woken;
    if (!woken) {
        taut_futex_unlink(b, &w);
    }
    pthread_mutex_unlock(&b->mu);
    pthread_cond_destroy(&w.cv);
    return woken ? 0 : 2; /* 0 = WAIT_OK, 2 = WAIT_TIMED_OUT */
}

int64_t taut_atomic_wait32(int64_t addr_raw, int64_t expected, int64_t timeout_ns) {
    return taut_atomic_wait_common((uintptr_t)addr_raw, 0, (uint64_t)(uint32_t)expected, timeout_ns);
}

int64_t taut_atomic_wait64(int64_t addr_raw, int64_t expected, int64_t timeout_ns) {
    return taut_atomic_wait_common((uintptr_t)addr_raw, 1, (uint64_t)expected, timeout_ns);
}

int64_t taut_atomic_notify(int64_t addr_raw, int64_t max_count) {
    if (addr_raw == 0 || max_count == 0) return 0;
    taut_futex_ensure_init();
    uintptr_t addr = (uintptr_t)addr_raw;
    TautFutexBucket* b = &g_futex_buckets[taut_futex_hash(addr)];
    pthread_mutex_lock(&b->mu);
    int64_t woken = 0;
    TautFutexWaiter* cur = b->head;
    while (cur && (max_count < 0 || woken < max_count)) {
        TautFutexWaiter* nxt = cur->next;
        if (cur->addr == addr) {
            taut_futex_unlink(b, cur);
            cur->woken = 1;
            pthread_cond_signal(&cur->cv);
            woken++;
        }
        cur = nxt;
    }
    pthread_mutex_unlock(&b->mu);
    return woken;
}
#else
/* Thin cross-OS (POSIX + Win32) mutex/condvar/thread ABI hooks consumed by `packages/taut-rt/sync/`. */
int64_t taut_os_mu_alloc(void) {
    pthread_mutex_t* mu = (pthread_mutex_t*)malloc(sizeof(pthread_mutex_t));
    if (!mu) return 0;
    pthread_mutex_init(mu, NULL);
    return (int64_t)(uintptr_t)mu;
}
void taut_os_mu_free(int64_t h) {
    if (!h) return;
    pthread_mutex_t* mu = (pthread_mutex_t*)(uintptr_t)h;
    pthread_mutex_destroy(mu);
    free(mu);
}
void taut_os_mu_lock(int64_t h) { if (h) pthread_mutex_lock((pthread_mutex_t*)(uintptr_t)h); }
int64_t taut_os_mu_trylock(int64_t h) { return (h && pthread_mutex_trylock((pthread_mutex_t*)(uintptr_t)h) == 0) ? 1 : 0; }
void taut_os_mu_unlock(int64_t h) { if (h) pthread_mutex_unlock((pthread_mutex_t*)(uintptr_t)h); }
int64_t taut_os_cv_alloc(void) {
    pthread_cond_t* cv = (pthread_cond_t*)malloc(sizeof(pthread_cond_t));
    if (!cv) return 0;
    pthread_cond_init(cv, NULL);
    return (int64_t)(uintptr_t)cv;
}
void taut_os_cv_free(int64_t h) {
    if (!h) return;
    pthread_cond_t* cv = (pthread_cond_t*)(uintptr_t)h;
    pthread_cond_destroy(cv);
    free(cv);
}
void taut_os_cv_signal(int64_t h) { if (h) pthread_cond_signal((pthread_cond_t*)(uintptr_t)h); }
void taut_os_cv_broadcast(int64_t h) { if (h) pthread_cond_broadcast((pthread_cond_t*)(uintptr_t)h); }
void taut_os_cv_wait(int64_t cv, int64_t mu) { if (cv && mu) pthread_cond_wait((pthread_cond_t*)(uintptr_t)cv, (pthread_mutex_t*)(uintptr_t)mu); }
int64_t taut_os_cv_timedwait_ns(int64_t cv, int64_t mu, int64_t ns) {
    if (!cv || !mu) return 1;
    return (int64_t)taut_cond_timedwait_ns_impl((pthread_cond_t*)(uintptr_t)cv, (pthread_mutex_t*)(uintptr_t)mu, ns);
}
int64_t taut_os_deadline_now_plus_ms(int64_t timeout_ms) {
    if (timeout_ms < 0) timeout_ms = 0;
#if defined(_WIN32)
    return (int64_t)(GetTickCount64() + (ULONGLONG)timeout_ms);
#else
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)((ts.tv_nsec + 999999L) / 1000000L) + timeout_ms;
#endif
}
int64_t taut_os_cv_timedwait_dl_ms(int64_t cv_h, int64_t mu_h, int64_t dl_ms) {
    if (!cv_h || !mu_h) return 1;
    pthread_cond_t* cv = (pthread_cond_t*)(uintptr_t)cv_h;
    pthread_mutex_t* mu = (pthread_mutex_t*)(uintptr_t)mu_h;
#if defined(_WIN32)
    ULONGLONG now = GetTickCount64();
    if (now >= (ULONGLONG)dl_ms) return 1;
    BOOL ok = SleepConditionVariableSRW(cv, mu, (DWORD)((ULONGLONG)dl_ms - now), 0);
    return (!ok && GetLastError() == ERROR_TIMEOUT) ? 1 : 0;
#else
    struct timespec abs_dl;
    abs_dl.tv_sec = (time_t)(dl_ms / 1000LL);
    abs_dl.tv_nsec = (long)((dl_ms % 1000LL) * 1000000L);
    return (pthread_cond_timedwait(cv, mu, &abs_dl) == ETIMEDOUT) ? 1 : 0;
#endif
}
typedef struct { int64_t (*fn)(int64_t); int64_t arg; } TautOsDetachArg;
static void* taut_os_detach_trampoline(void* p) {
    TautOsDetachArg* a = (TautOsDetachArg*)p;
    int64_t (*fn)(int64_t) = a->fn; int64_t arg = a->arg;
    free(a);
    if (fn) (void)fn(arg);
    return NULL;
}
int64_t taut_os_spawn_detached_abi(int64_t fn_ptr, int64_t arg) {
    TautOsDetachArg* a = (TautOsDetachArg*)malloc(sizeof(TautOsDetachArg));
    if (!a) return 0;
    a->fn = (int64_t (*)(int64_t))(uintptr_t)fn_ptr; a->arg = arg;
    pthread_t th;
    if (pthread_create(&th, NULL, taut_os_detach_trampoline, a) != 0) { free(a); return 0; }
    pthread_detach(th);
    return 1;
}
void taut_os_yield_abi(void) { sched_yield(); }
extern int64_t taut_condvar_new(void);
extern int64_t taut_condvar_free(int64_t handle);
extern int64_t taut_condvar_wait(int64_t handle, int64_t mutex_obj);
extern int64_t taut_condvar_wait_timeout_ns(int64_t handle, int64_t mutex_obj, int64_t timeout_ns);
extern int64_t taut_condvar_notify_one(int64_t handle);
extern int64_t taut_condvar_notify_all(int64_t handle);
extern int64_t taut_atomic_wait32(int64_t addr_raw, int64_t expected, int64_t timeout_ns);
extern int64_t taut_atomic_wait64(int64_t addr_raw, int64_t expected, int64_t timeout_ns);
extern int64_t taut_atomic_notify(int64_t addr_raw, int64_t max_count);
#endif

#ifdef TAUT_RT_PURE_TAUT_SYNC
/* Exact-width subword (1/2/4B) seq_cst leaf hooks consumed by `packages/taut-rt/sync/atomic_mem_core.taut`
 * (64-bit atomics execute directly via native LLVM atomics in pure Taut with zero C calls). */
int64_t taut_os_atomic_sub_load_abi(int64_t addr_raw, int64_t width) {
    uintptr_t a = (uintptr_t)addr_raw;
#if defined(_MSC_VER) && !defined(__clang__)
    if (width == 1) return (int64_t)(uint8_t)_InterlockedCompareExchange8((volatile char*)a, 0, 0);
    if (width == 2) return (int64_t)(uint16_t)_InterlockedCompareExchange16((volatile short*)a, 0, 0);
    return (int64_t)(uint32_t)_InterlockedCompareExchange((volatile long*)a, 0, 0);
#else
    if (width == 1) return (int64_t)__atomic_load_n((volatile uint8_t*)a, __ATOMIC_SEQ_CST);
    if (width == 2) return (int64_t)__atomic_load_n((volatile uint16_t*)a, __ATOMIC_SEQ_CST);
    return (int64_t)__atomic_load_n((volatile uint32_t*)a, __ATOMIC_SEQ_CST);
#endif
}

void taut_os_atomic_sub_store_abi(int64_t addr_raw, int64_t width, int64_t val) {
    uintptr_t a = (uintptr_t)addr_raw;
#if defined(_MSC_VER) && !defined(__clang__)
    if (width == 1) {
        volatile char* p = (volatile char*)a;
        char old = *p;
        for (;;) { char prev = _InterlockedCompareExchange8(p, (char)(uint8_t)val, old); if (prev == old) break; old = prev; }
    } else if (width == 2) {
        (void)_InterlockedExchange16((volatile short*)a, (short)(uint16_t)val);
    } else {
        (void)_InterlockedExchange((volatile long*)a, (long)(uint32_t)val);
    }
#else
    if (width == 1) __atomic_store_n((volatile uint8_t*)a, (uint8_t)val, __ATOMIC_SEQ_CST);
    else if (width == 2) __atomic_store_n((volatile uint16_t*)a, (uint16_t)val, __ATOMIC_SEQ_CST);
    else __atomic_store_n((volatile uint32_t*)a, (uint32_t)val, __ATOMIC_SEQ_CST);
#endif
}

int64_t taut_os_atomic_sub_cas_abi(int64_t addr_raw, int64_t width, int64_t expected, int64_t desired) {
    uintptr_t a = (uintptr_t)addr_raw;
#if defined(_MSC_VER) && !defined(__clang__)
    if (width == 1) return (int64_t)(uint8_t)_InterlockedCompareExchange8((volatile char*)a, (char)(uint8_t)desired, (char)(uint8_t)expected);
    if (width == 2) return (int64_t)(uint16_t)_InterlockedCompareExchange16((volatile short*)a, (short)(uint16_t)desired, (short)(uint16_t)expected);
    return (int64_t)(uint32_t)_InterlockedCompareExchange((volatile long*)a, (long)(uint32_t)desired, (long)(uint32_t)expected);
#else
    if (width == 1) { uint8_t e = (uint8_t)expected; (void)__atomic_compare_exchange_n((volatile uint8_t*)a, &e, (uint8_t)desired, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); return (int64_t)e; }
    if (width == 2) { uint16_t e = (uint16_t)expected; (void)__atomic_compare_exchange_n((volatile uint16_t*)a, &e, (uint16_t)desired, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); return (int64_t)e; }
    uint32_t e = (uint32_t)expected; (void)__atomic_compare_exchange_n((volatile uint32_t*)a, &e, (uint32_t)desired, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); return (int64_t)e;
#endif
}
#else
#if defined(_MSC_VER) && !defined(__clang__)
static inline uint64_t taut_rmw_apply(uint64_t cur, int64_t op, uint64_t rhs) {
    switch (op) {
        case 0: return cur + rhs;
        case 1: return cur - rhs;
        case 2: return cur & rhs;
        case 3: return cur | rhs;
        case 4: return cur ^ rhs;
        default: return rhs;
    }
}
#endif

int64_t taut_atomic_mem_load(int64_t addr_raw, int64_t width) {
    if (addr_raw == 0) return 0;
    uintptr_t a = (uintptr_t)addr_raw;
#if defined(_MSC_VER) && !defined(__clang__)
    if (width == 1) return (int64_t)(uint8_t)_InterlockedCompareExchange8((volatile char*)a, 0, 0);
    if (width == 2) return (int64_t)(uint16_t)_InterlockedCompareExchange16((volatile short*)a, 0, 0);
    if (width == 4) return (int64_t)(uint32_t)_InterlockedCompareExchange((volatile long*)a, 0, 0);
    return (int64_t)tn_atom_load_u64((volatile uint64_t*)a, TN_ATOM_SEQ_CST);
#else
    if (width == 1) return (int64_t)__atomic_load_n((volatile uint8_t*)a, __ATOMIC_SEQ_CST);
    if (width == 2) return (int64_t)__atomic_load_n((volatile uint16_t*)a, __ATOMIC_SEQ_CST);
    if (width == 4) return (int64_t)__atomic_load_n((volatile uint32_t*)a, __ATOMIC_SEQ_CST);
    return (int64_t)__atomic_load_n((volatile uint64_t*)a, __ATOMIC_SEQ_CST);
#endif
}

int64_t taut_atomic_mem_store(int64_t addr_raw, int64_t width, int64_t val) {
    if (addr_raw == 0) return 0;
    uintptr_t a = (uintptr_t)addr_raw;
#if defined(_MSC_VER) && !defined(__clang__)
    if (width == 1) {
        volatile char* p = (volatile char*)a;
        char old = *p;
        for (;;) {
            char prev = _InterlockedCompareExchange8(p, (char)(uint8_t)val, old);
            if (prev == old) break;
            old = prev;
        }
    } else if (width == 2) {
        (void)_InterlockedExchange16((volatile short*)a, (short)(uint16_t)val);
    } else if (width == 4) {
        (void)_InterlockedExchange((volatile long*)a, (long)(uint32_t)val);
    } else {
        tn_atom_store_u64((volatile uint64_t*)a, (uint64_t)val, TN_ATOM_SEQ_CST);
    }
#else
    if (width == 1) __atomic_store_n((volatile uint8_t*)a, (uint8_t)val, __ATOMIC_SEQ_CST);
    else if (width == 2) __atomic_store_n((volatile uint16_t*)a, (uint16_t)val, __ATOMIC_SEQ_CST);
    else if (width == 4) __atomic_store_n((volatile uint32_t*)a, (uint32_t)val, __ATOMIC_SEQ_CST);
    else __atomic_store_n((volatile uint64_t*)a, (uint64_t)val, __ATOMIC_SEQ_CST);
#endif
    return 0;
}

int64_t taut_atomic_mem_rmw(int64_t addr_raw, int64_t width, int64_t op, int64_t rhs) {
    if (addr_raw == 0) return 0;
    uintptr_t a = (uintptr_t)addr_raw;
    uint64_t r = (uint64_t)rhs;
#if defined(_MSC_VER) && !defined(__clang__)
    if (width == 1) {
        volatile char* p = (volatile char*)a;
        char old = _InterlockedCompareExchange8(p, 0, 0);
        for (;;) {
            char next = (char)(uint8_t)taut_rmw_apply((uint8_t)old, op, r);
            char prev = _InterlockedCompareExchange8(p, next, old);
            if (prev == old) return (int64_t)(uint8_t)old;
            old = prev;
        }
    } else if (width == 2) {
        volatile short* p = (volatile short*)a;
        short old = _InterlockedCompareExchange16(p, 0, 0);
        for (;;) {
            short next = (short)(uint16_t)taut_rmw_apply((uint16_t)old, op, r);
            short prev = _InterlockedCompareExchange16(p, next, old);
            if (prev == old) return (int64_t)(uint16_t)old;
            old = prev;
        }
    } else if (width == 4) {
        volatile long* p = (volatile long*)a;
        long old = _InterlockedCompareExchange(p, 0, 0);
        for (;;) {
            long next = (long)(uint32_t)taut_rmw_apply((uint32_t)old, op, r);
            long prev = _InterlockedCompareExchange(p, next, old);
            if (prev == old) return (int64_t)(uint32_t)old;
            old = prev;
        }
    } else {
        volatile int64_t* p = (volatile int64_t*)a;
        int64_t old = tn_atom_load_i64(p, TN_ATOM_SEQ_CST);
        for (;;) {
            int64_t next = (int64_t)taut_rmw_apply((uint64_t)old, op, r);
            int64_t exp = old;
            if (tn_atom_cas_i64(p, &exp, next, TN_ATOM_SEQ_CST, TN_ATOM_SEQ_CST)) return old;
            old = exp;
        }
    }
#else
    if (width == 1) {
        volatile uint8_t* p = (volatile uint8_t*)a;
        uint8_t v = (uint8_t)r;
        switch (op) {
            case 0: return (int64_t)__atomic_fetch_add(p, v, __ATOMIC_SEQ_CST);
            case 1: return (int64_t)__atomic_fetch_sub(p, v, __ATOMIC_SEQ_CST);
            case 2: return (int64_t)__atomic_fetch_and(p, v, __ATOMIC_SEQ_CST);
            case 3: return (int64_t)__atomic_fetch_or(p, v, __ATOMIC_SEQ_CST);
            case 4: return (int64_t)__atomic_fetch_xor(p, v, __ATOMIC_SEQ_CST);
            default: return (int64_t)__atomic_exchange_n(p, v, __ATOMIC_SEQ_CST);
        }
    } else if (width == 2) {
        volatile uint16_t* p = (volatile uint16_t*)a;
        uint16_t v = (uint16_t)r;
        switch (op) {
            case 0: return (int64_t)__atomic_fetch_add(p, v, __ATOMIC_SEQ_CST);
            case 1: return (int64_t)__atomic_fetch_sub(p, v, __ATOMIC_SEQ_CST);
            case 2: return (int64_t)__atomic_fetch_and(p, v, __ATOMIC_SEQ_CST);
            case 3: return (int64_t)__atomic_fetch_or(p, v, __ATOMIC_SEQ_CST);
            case 4: return (int64_t)__atomic_fetch_xor(p, v, __ATOMIC_SEQ_CST);
            default: return (int64_t)__atomic_exchange_n(p, v, __ATOMIC_SEQ_CST);
        }
    } else if (width == 4) {
        volatile uint32_t* p = (volatile uint32_t*)a;
        uint32_t v = (uint32_t)r;
        switch (op) {
            case 0: return (int64_t)__atomic_fetch_add(p, v, __ATOMIC_SEQ_CST);
            case 1: return (int64_t)__atomic_fetch_sub(p, v, __ATOMIC_SEQ_CST);
            case 2: return (int64_t)__atomic_fetch_and(p, v, __ATOMIC_SEQ_CST);
            case 3: return (int64_t)__atomic_fetch_or(p, v, __ATOMIC_SEQ_CST);
            case 4: return (int64_t)__atomic_fetch_xor(p, v, __ATOMIC_SEQ_CST);
            default: return (int64_t)__atomic_exchange_n(p, v, __ATOMIC_SEQ_CST);
        }
    } else {
        volatile uint64_t* p = (volatile uint64_t*)a;
        switch (op) {
            case 0: return (int64_t)__atomic_fetch_add(p, r, __ATOMIC_SEQ_CST);
            case 1: return (int64_t)__atomic_fetch_sub(p, r, __ATOMIC_SEQ_CST);
            case 2: return (int64_t)__atomic_fetch_and(p, r, __ATOMIC_SEQ_CST);
            case 3: return (int64_t)__atomic_fetch_or(p, r, __ATOMIC_SEQ_CST);
            case 4: return (int64_t)__atomic_fetch_xor(p, r, __ATOMIC_SEQ_CST);
            default: return (int64_t)__atomic_exchange_n(p, r, __ATOMIC_SEQ_CST);
        }
    }
#endif
}

int64_t taut_atomic_mem_cas(int64_t addr_raw, int64_t width, int64_t expected, int64_t desired) {
    if (addr_raw == 0) return 0;
    uintptr_t a = (uintptr_t)addr_raw;
#if defined(_MSC_VER) && !defined(__clang__)
    if (width == 1) {
        return (int64_t)(uint8_t)_InterlockedCompareExchange8(
            (volatile char*)a, (char)(uint8_t)desired, (char)(uint8_t)expected);
    } else if (width == 2) {
        return (int64_t)(uint16_t)_InterlockedCompareExchange16(
            (volatile short*)a, (short)(uint16_t)desired, (short)(uint16_t)expected);
    } else if (width == 4) {
        return (int64_t)(uint32_t)_InterlockedCompareExchange(
            (volatile long*)a, (long)(uint32_t)desired, (long)(uint32_t)expected);
    } else {
        int64_t exp = expected;
        (void)tn_atom_cas_i64((volatile int64_t*)a, &exp, desired, TN_ATOM_SEQ_CST, TN_ATOM_SEQ_CST);
        return exp;
    }
#else
    if (width == 1) {
        uint8_t exp = (uint8_t)expected;
        (void)__atomic_compare_exchange_n((volatile uint8_t*)a, &exp, (uint8_t)desired, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return (int64_t)exp;
    } else if (width == 2) {
        uint16_t exp = (uint16_t)expected;
        (void)__atomic_compare_exchange_n((volatile uint16_t*)a, &exp, (uint16_t)desired, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return (int64_t)exp;
    } else if (width == 4) {
        uint32_t exp = (uint32_t)expected;
        (void)__atomic_compare_exchange_n((volatile uint32_t*)a, &exp, (uint32_t)desired, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return (int64_t)exp;
    } else {
        uint64_t exp = (uint64_t)expected;
        (void)__atomic_compare_exchange_n((volatile uint64_t*)a, &exp, (uint64_t)desired, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return (int64_t)exp;
    }
#endif
}
#endif /* TAUT_RT_PURE_TAUT_SYNC */

#ifndef TAUT_RT_PURE_TAUT_CORE
int64_t taut_atomic_mem_fence(int64_t ord) {
#if defined(_MSC_VER) && !defined(__clang__)
    (void)ord;
    MemoryBarrier();
#else
    int mo = __ATOMIC_SEQ_CST;
    if (ord == 1) mo = __ATOMIC_ACQUIRE;
    else if (ord == 2) mo = __ATOMIC_RELEASE;
    else if (ord == 3) mo = __ATOMIC_ACQ_REL;
    __atomic_thread_fence(mo);
#endif
    return 0;
}
#else
extern int64_t taut_atomic_mem_fence(int64_t ord);
#endif
