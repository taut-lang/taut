
/* ===== Taut Cross-OS (POSIX + Win32) Multi-Threading, Atomics, Mutex & MPMC Channel =====
 * Single source of truth shared by Cranelift JIT (`crates/taut-rt/build.rs`, -DTAUT_JIT_RUNTIME
 * -DTAUT_INCLUDE_SYNC) and Native LLVM AOT (`crates/taut-llvm`, `taut_rt_src::SYNC_C_SRC`).
 */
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
    (void)_InterlockedExchange64((volatile long long*)p, (long long)v);
}
static __inline int64_t tn_atom_fetch_add_i64(volatile int64_t* p, int64_t d, int ord) {
    (void)ord;
    return (int64_t)_InterlockedExchangeAdd64((volatile long long*)p, (long long)d);
}
static __inline int64_t tn_atom_fetch_sub_i64(volatile int64_t* p, int64_t d, int ord) {
    (void)ord;
    return (int64_t)_InterlockedExchangeAdd64((volatile long long*)p, -(long long)d);
}
static __inline int64_t tn_atom_sub_fetch_i64(volatile int64_t* p, int64_t d, int ord) {
    (void)ord;
    return (int64_t)(_InterlockedExchangeAdd64((volatile long long*)p, -(long long)d) - (long long)d);
}
static __inline int64_t tn_atom_xchg_i64(volatile int64_t* p, int64_t v, int ord) {
    (void)ord;
    return (int64_t)_InterlockedExchange64((volatile long long*)p, (long long)v);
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
static __inline uint64_t tn_atom_fetch_add_u64(volatile uint64_t* p, uint64_t d, int ord) {
    (void)ord;
    return (uint64_t)_InterlockedExchangeAdd64((volatile long long*)p, (long long)d);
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
#  define tn_atom_fetch_add_u64(p, d, ord)      __atomic_fetch_add((p), (d), (ord))
#  define tn_atom_load_i32(p, ord)              __atomic_load_n((p), (ord))
#  define tn_atom_store_i32(p, v, ord)          __atomic_store_n((p), (v), (ord))
#  define tn_atom_fetch_add_i32(p, d, ord)      __atomic_fetch_add((p), (d), (ord))
#  define tn_atom_sub_fetch_i32(p, d, ord)      __atomic_sub_fetch((p), (d), (ord))
#  define tn_atom_xchg_i32(p, v, ord)           __atomic_exchange_n((p), (v), (ord))
#  define tn_atom_cas_i32(p, e, d, so, fo)      __atomic_compare_exchange_n((p), (e), (d), 0, (so), (fo))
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

int64_t taut_thread_join(int64_t handle) {
    if (handle == 0) return 0;
    TautThreadRec* tr = (TautThreadRec*)(uintptr_t)handle;
    pthread_join(tr->th, NULL);
    int64_t res = tr->result;
    free(tr);
    return res;
}

int64_t taut_thread_sleep_ms(int64_t ms) {
    if (ms > 0) {
#if defined(_WIN32)
        Sleep((DWORD)ms);
#else
        struct timespec ts;
        ts.tv_sec = ms / 1000;
        ts.tv_nsec = (ms % 1000) * 1000000L;
        nanosleep(&ts, NULL);
#endif
    }
    return 0;
}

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
        pthread_mutex_lock((pthread_mutex_t*)(uintptr_t)((TautObj*)(uintptr_t)m)->fields[0]);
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

int64_t taut_chan_send(int64_t ch_ptr, int64_t val) {
    if (ch_ptr == 0) return 0;
    TautObj* obj = (TautObj*)(uintptr_t)ch_ptr;
    TautChanInner* ch = (TautChanInner*)(uintptr_t)obj->fields[0];
    int is_rc = obj->fields[1] != 0;
    pthread_mutex_lock(&ch->mu);
    while (ch->cap > 0 && ch->len >= ch->cap && !ch->closed) {
        pthread_cond_wait(&ch->cv_not_full, &ch->mu);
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
    while (!ch->head && !ch->closed) {
        pthread_cond_wait(&ch->cv_not_empty, &ch->mu);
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
            if (timeout_ms < 0) {
                pthread_cond_wait(&sel_cv, &sel_mu);
            } else {
#if defined(_WIN32)
                ULONGLONG now = GetTickCount64();
                if (now >= win_dl) {
                    pthread_mutex_unlock(&sel_mu);
                    ret = 0;
                    break;
                }
                BOOL ok = SleepConditionVariableSRW(&sel_cv, &sel_mu, (DWORD)(win_dl - now), 0);
                if (!ok && GetLastError() == ERROR_TIMEOUT) {
                    pthread_mutex_unlock(&sel_mu);
                    ret = 0;
                    break;
                }
#else
                int rc = pthread_cond_timedwait(&sel_cv, &sel_mu, &abs_dl);
                if (rc == ETIMEDOUT) {
                    pthread_mutex_unlock(&sel_mu);
                    ret = 0;
                    break;
                }
#endif
            }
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
            if (timeout_ms < 0) {
                pthread_cond_wait(&sel_cv, &sel_mu);
            } else {
#if defined(_WIN32)
                ULONGLONG now = GetTickCount64();
                if (now >= win_dl) {
                    pthread_mutex_unlock(&sel_mu);
                    ret = -2;
                    break;
                }
                BOOL ok = SleepConditionVariableSRW(&sel_cv, &sel_mu, (DWORD)(win_dl - now), 0);
                if (!ok && GetLastError() == ERROR_TIMEOUT) {
                    pthread_mutex_unlock(&sel_mu);
                    ret = -2;
                    break;
                }
#else
                int rc = pthread_cond_timedwait(&sel_cv, &sel_mu, &abs_dl);
                if (rc == ETIMEDOUT) {
                    pthread_mutex_unlock(&sel_mu);
                    ret = -2;
                    break;
                }
#endif
            }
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

/* ===== Taut Lock-Free P-Core SPMC Batch-Stealing M:N Preemptive Scheduler (Zero cgo Overhead!) ===== */
#if !defined(_WIN32)
#  include <sched.h>
#endif
#ifdef __APPLE__
#  include <sys/sysctl.h>
#endif

#define TN_MAX_WORKERS  16
#define TN_INJ_SHARDS   8
#define TN_INJ_MASK     (TN_INJ_SHARDS - 1)
#define TN_MAX_QUEUES   (TN_MAX_WORKERS + TN_INJ_SHARDS + 1)
#define TN_DEQUE_CAP    4096
#define TN_DEQUE_MASK   (TN_DEQUE_CAP - 1)
#define TN_STEAL_BATCH  32
#define TN_MAX_SPINNING 1

/* 64-byte cache-line aligned per task: eliminates 3-way false sharing between main spawner, worker & joiner! */
typedef TAUT_ALIGNED_STRUCT(64) {
    int64_t closure;
    volatile int64_t result;
    volatile int32_t done;
    volatile int32_t refcount; /* 2 = runner + joiner */
#ifdef TAUT_JIT_RUNTIME
    void* jit_ctx;
#endif
} TautTask;

/* Cache-line-isolated Lock-Free Monotonic SPMC FIFO Ring + Private Batch Cache!
 * Mathematically ABA-free & safe for adaptive batch-stealing: BOTH owner and thieves consume from `head` via CAS,
 * while ONLY the owner writes `ring[tail]` and monotonically advances `tail` (tail NEVER decreases)!
 * Producer caches `cached_head` in its own cache line so push NEVER touches contended `head` on the hot path! */
typedef TAUT_ALIGNED_STRUCT(64) {
    volatile int64_t head; /* monotonic consumer cursor (CAS by owner & thieves) */
    char _pad0[56];
    volatile int64_t tail; /* monotonic producer cursor (owner-only release store) */
    int64_t cached_head;   /* producer-private shadow of head (zero cross-core read on push!) */
    char _pad1[48];
    volatile uint64_t task_epoch;
    volatile uint64_t last_seen_epoch;
    volatile int32_t busy;
    volatile int32_t sleeping;
    int id;
    int priv_count;
    int64_t local_completed;
    int64_t local_steals;
    pthread_mutex_t wake_mu;
    pthread_cond_t  wake_cv;
    pthread_t th;
    TautTask* priv[TN_STEAL_BATCH];
    TautTask* ring[TN_DEQUE_CAP];
} TautWorker;

/* Exported global preemption poll flag checked by LLVM loop back-edges (0.25ns predicted-not-taken!) */
volatile uint32_t taut_preempt_flag = 0;

static TautWorker g_workers[TN_MAX_QUEUES];
static int g_num_workers = 0;
static int g_num_queues = 0;
static volatile int32_t g_sched_inited = 0;
static volatile int32_t g_workers_started = 0;
static volatile int32_t g_main_claimed = 0;
static uint64_t g_main_stripe_seq = 0;
static pthread_mutex_t g_sched_init_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_ext_push_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_t g_sysmon_th;
static TAUT_ALIGNED_VAR(64) volatile int64_t g_sched_sleeping = 0;
static TAUT_ALIGNED_VAR(64) volatile int64_t g_sched_spinning = 0;
static TAUT_ALIGNED_VAR(64) volatile int64_t g_sched_preemptions = 0;

/* Fast lock-free slab ring pool for TautTask (64B-aligned slots eliminate false sharing!) */
#define TN_TASK_POOL_CAP 65536
#define TN_TASK_POOL_MASK (TN_TASK_POOL_CAP - 1)
static TAUT_ALIGNED_VAR(64) TautTask g_task_pool[TN_TASK_POOL_CAP];
static TAUT_ALIGNED_VAR(64) volatile uint64_t g_task_pool_cursor = 0;
static uint64_t g_main_task_cursor = 0;

static inline TautTask* tn_task_alloc_main(void) {
    uint64_t idx = (g_main_task_cursor++) & 32767u;
    TautTask* slot = &g_task_pool[idx];
    if (TAUT_LIKELY(tn_atom_load_i32(&slot->refcount, TN_ATOM_ACQUIRE) == 0)) {
        slot->done = 0;
        slot->result = 0;
#ifdef TAUT_JIT_RUNTIME
        slot->jit_ctx = NULL;
#endif
        tn_atom_store_i32(&slot->refcount, 2, TN_ATOM_RELEASE);
        return slot;
    }
    TautTask* heap_t = (TautTask*)calloc(1, sizeof(TautTask));
    heap_t->refcount = 2;
    return heap_t;
}

static inline TautTask* tn_task_alloc(void) {
    uint64_t idx = 32768u + (tn_atom_fetch_add_u64(&g_task_pool_cursor, 1, TN_ATOM_RELAXED) & 32767u);
    TautTask* slot = &g_task_pool[idx];
    int32_t expected = 0;
    if (TAUT_LIKELY(tn_atom_cas_i32(&slot->refcount, &expected, 2, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED))) {
        slot->done = 0;
        slot->result = 0;
#ifdef TAUT_JIT_RUNTIME
        slot->jit_ctx = NULL;
#endif
        return slot;
    }
    TautTask* heap_t = (TautTask*)calloc(1, sizeof(TautTask));
    heap_t->refcount = 2;
    return heap_t;
}
static pthread_key_t g_sched_tls_key;
static int g_sched_tls_ready = 0;

static inline int tn_tls_get_worker_id(void) {
    if (!g_sched_tls_ready) return -1;
    uintptr_t v = (uintptr_t)pthread_getspecific(g_sched_tls_key);
    return (int)(v & 0xFFFFu) - 1;
}
static inline int tn_tls_get_preempt_depth(void) {
    if (!g_sched_tls_ready) return 0;
    uintptr_t v = (uintptr_t)pthread_getspecific(g_sched_tls_key);
    return (int)(v >> 16);
}
static inline void tn_tls_set(int wid, int depth) {
    if (!g_sched_tls_ready) return;
    uintptr_t v = ((uintptr_t)(wid + 1) & 0xFFFFu) | ((uintptr_t)(depth & 0xFFFF) << 16);
    pthread_setspecific(g_sched_tls_key, (void*)v);
}

static inline void tn_task_release(TautTask* t) {
    if (TAUT_LIKELY(tn_atom_load_i32(&t->refcount, TN_ATOM_ACQUIRE) == 1)) {
        tn_atom_store_i32(&t->refcount, 0, TN_ATOM_RELEASE);
        if (t < &g_task_pool[0] || t >= &g_task_pool[TN_TASK_POOL_CAP]) {
            free(t);
        }
        return;
    }
    if (tn_atom_sub_fetch_i32(&t->refcount, 1, TN_ATOM_ACQ_REL) == 0) {
        if (t < &g_task_pool[0] || t >= &g_task_pool[TN_TASK_POOL_CAP]) {
            free(t);
        }
    }
}

/* Monotonic SPMC FIFO Push (single owner: 1 store + 1 release store, ZERO CAS, ZERO read of contended head!) */
static inline int tn_deque_push_owner(TautWorker* w, TautTask* t) {
    int64_t b = tn_atom_load_i64(&w->tail, TN_ATOM_RELAXED);
    if (TAUT_UNLIKELY(b - w->cached_head >= TN_DEQUE_CAP - 64)) {
        w->cached_head = tn_atom_load_i64(&w->head, TN_ATOM_ACQUIRE);
        if (b - w->cached_head >= TN_DEQUE_CAP - 64) return 0;
    }
    tn_atom_store_ptr(&w->ring[b & TN_DEQUE_MASK], t, TN_ATOM_RELAXED);
    tn_atom_store_i64(&w->tail, b + 1, TN_ATOM_RELEASE);
    return 1;
}

/* Monotonic SPMC Adaptive Batch Pop/Steal (100% race-free & ABA-free):
 * - Massive bursts (avail >= 32): grabs 32-task batch in ONE CAS (32x less bus traffic!)
 * - Cache-line bursts (8..31): grabs 8-task batch (1 full 64B cache line of pointers!)
 * - Small heavy tasks or tail (< 8): grabs 1 task at a time -> ZERO head-of-line blocking / stragglers! */
static inline TautTask* tn_ring_take_batch(TautWorker* src, TautWorker* dst, int is_steal) {
    for (;;) {
        int64_t top = tn_atom_load_i64(&src->head, TN_ATOM_ACQUIRE);
        int64_t bot = tn_atom_load_i64(&src->tail, TN_ATOM_ACQUIRE);
        int64_t avail = bot - top;
        if (avail <= 0) return NULL;
        int64_t take = 1;
        if (dst != NULL && avail > 1) {
            if (is_steal) {
                take = avail >= 32 ? TN_STEAL_BATCH : (avail > 16 ? 8 : 1);
            } else {
                take = avail > TN_STEAL_BATCH ? TN_STEAL_BATCH : avail;
            }
            int64_t free_priv = TN_STEAL_BATCH - dst->priv_count;
            if (take - 1 > free_priv) take = free_priv + 1;
            if (take < 1) take = 1;
        }
        TautTask* buf[TN_STEAL_BATCH];
        for (int64_t i = 0; i < take; i++) {
            buf[i] = tn_atom_load_ptr(TautTask, &src->ring[(top + i) & TN_DEQUE_MASK], TN_ATOM_RELAXED);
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
        /* Contended CAS: if stealing, move on to another shard/victim immediately */
        if (is_steal) return NULL;
    }
}

static inline TautTask* tn_deque_pop_owner(TautWorker* w) {
    if (TAUT_LIKELY(w->priv_count > 0)) {
        return w->priv[--w->priv_count];
    }
    if (tn_atom_load_i64(&w->head, TN_ATOM_RELAXED) >= tn_atom_load_i64(&w->tail, TN_ATOM_RELAXED)) {
        return NULL;
    }
    return tn_ring_take_batch(w, w, 0);
}

static inline TautTask* tn_deque_steal_batch(TautWorker* victim, TautWorker* thief) {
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

static TautTask* tn_sched_find_work(int my_id) {
    TautWorker* self_w = (my_id >= 0 && my_id < g_num_workers) ? &g_workers[my_id] : NULL;
    if (self_w != NULL) {
        TautTask* local = tn_deque_pop_owner(self_w);
        if (local) return local;
    }
    /* Only workers batch-steal into priv[]; main thread steals 1 at a time so workers never starve! */
    TautWorker* steal_dst = self_w;
    /* 1. Probe the 4 stealable main-thread injection shards FIRST (rotated by worker id -> 4x less contention!) */
    int shard_base = (my_id >= 0 ? my_id : 0);
    for (int k = 0; k < TN_INJ_SHARDS; k++) {
        int vid = g_num_workers + ((shard_base + k) & TN_INJ_MASK);
        TautTask* stolen = tn_deque_steal_batch(&g_workers[vid], steal_dst);
        if (stolen) return stolen;
    }
    /* 2. Probe external fallback queue */
    TautTask* ext_t = tn_deque_steal_batch(&g_workers[g_num_workers + TN_INJ_SHARDS], steal_dst);
    if (ext_t) return ext_t;
    /* 3. Steal from peer worker rings */
    int start = (my_id >= 0 ? my_id + 1 : 0);
    for (int i = 0; i < g_num_workers; i++) {
        int vid = (start + i) % g_num_workers;
        if (vid == my_id) continue;
        TautTask* stolen = tn_deque_steal_batch(&g_workers[vid], steal_dst);
        if (stolen) return stolen;
    }
    return NULL;
}

static void tn_sched_run_task(TautTask* t, int wid) {
    if (wid >= 0 && wid < g_num_workers) {
        tn_atom_fetch_add_u64(&g_workers[wid].task_epoch, 1, TN_ATOM_RELAXED);
        tn_atom_store_i32(&g_workers[wid].busy, 1, TN_ATOM_RELEASE);
    }
#ifdef TAUT_JIT_RUNTIME
    void* jit_guard = taut_jit_enter_ctx(t->jit_ctx);
    t->jit_ctx = NULL;
#endif
    int64_t cl = t->closure;
    int64_t fn_addr = ((TautObj*)(uintptr_t)cl)->fields[0];
    int64_t res = 0;
    if (fn_addr != 0) {
        /* Executes DIRECTLY on the worker's 8MB native OS stack: ZERO cgo stack switch! */
        int64_t (*fn)(int64_t) = (int64_t (*)(int64_t))(uintptr_t)fn_addr;
        res = fn(cl);
    }
    taut_rc_dec(cl);
#ifdef TAUT_JIT_RUNTIME
    taut_jit_leave_ctx(jit_guard);
#endif
    t->result = res;
    tn_atom_store_i32(&t->done, 1, TN_ATOM_RELEASE);
    if (wid >= 0 && wid <= g_num_workers) {
        tn_atom_fetch_add_i64(&g_workers[wid].local_completed, 1, TN_ATOM_RELAXED);
        if (wid < g_num_workers) {
            tn_atom_store_i32(&g_workers[wid].busy, 0, TN_ATOM_RELEASE);
        }
    } else {
        tn_atom_fetch_add_i64(&g_workers[g_num_workers + TN_INJ_SHARDS].local_completed, 1, TN_ATOM_RELAXED);
    }
    tn_task_release(t);
}

/* Go-style background sysmon preemption watchdog (500us quantum) */
static void* tn_sysmon_loop(void* arg) {
    (void)arg;
#if !defined(_WIN32)
    struct timespec ts;
    ts.tv_sec = 0;
    ts.tv_nsec = 500000L; /* 0.5 ms quantum */
#endif
    for (;;) {
#if defined(_WIN32)
        Sleep(1);
#else
        nanosleep(&ts, NULL);
#endif
        int need_preempt = 0;
        for (int i = 0; i < g_num_workers; i++) {
            if (tn_atom_load_i32(&g_workers[i].busy, TN_ATOM_ACQUIRE)) {
                uint64_t ep = tn_atom_load_u64(&g_workers[i].task_epoch, TN_ATOM_RELAXED);
                if (ep == g_workers[i].last_seen_epoch) {
                    need_preempt = 1;
                } else {
                    g_workers[i].last_seen_epoch = ep;
                }
            }
        }
        if (need_preempt) {
            tn_atom_store_u32(&taut_preempt_flag, 1, TN_ATOM_RELAXED);
        }
    }
    return NULL;
}

static inline uint64_t tn_fast_ticks(void) {
#if defined(__aarch64__) && !defined(_WIN32)
    uint64_t v;
    __asm__ __volatile__("mrs %0, cntvct_el0" : "=r"(v));
    return v;
#elif defined(_WIN32)
    static LARGE_INTEGER freq = {0};
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER cnt;
    QueryPerformanceCounter(&cnt);
    return (uint64_t)((double)cnt.QuadPart * 1e9 / (double)(freq.QuadPart > 0 ? freq.QuadPart : 1));
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static inline void tn_wake_worker(TautWorker* w) {
    if (TAUT_UNLIKELY(tn_atom_load_i32(&w->sleeping, TN_ATOM_RELAXED) != 0)) {
        if (tn_atom_xchg_i32(&w->sleeping, 0, TN_ATOM_ACQ_REL) != 0) {
            tn_atom_fetch_sub_i64(&g_sched_sleeping, 1, TN_ATOM_RELEASE);
            pthread_mutex_lock(&w->wake_mu);
            pthread_cond_signal(&w->wake_cv);
            pthread_mutex_unlock(&w->wake_mu);
        }
    }
}

static inline void tn_wake_one_sleeper(void) {
    if (TAUT_UNLIKELY(tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_ACQUIRE) > 0)) {
        for (int i = 0; i < g_num_workers; i++) {
            if (tn_atom_load_i32(&g_workers[i].sleeping, TN_ATOM_RELAXED)) {
                if (tn_atom_xchg_i32(&g_workers[i].sleeping, 0, TN_ATOM_ACQ_REL) != 0) {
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

static void* tn_worker_loop(void* arg) {
    TautWorker* w = (TautWorker*)arg;
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
    tn_tls_set(w->id, 0);
    tn_atom_fetch_add_i32(&g_workers_started, 1, TN_ATOM_RELEASE);
    /* ARM64 cntvct_el0 runs at 24 MHz (24,000 ticks = 1.0 ms); other arches/Win32 use ns (1,000,000 = 1.0 ms) */
#if defined(__aarch64__) && !defined(_WIN32)
    const uint64_t idle_park_ticks = 24000ULL;
#else
    const uint64_t idle_park_ticks = 1000000ULL;
#endif
    for (;;) {
        TautTask* t = tn_deque_pop_owner(w);
        if (!t) t = tn_sched_find_work(w->id);
        if (t) {
            /* Handoff wake: if no other worker is spinning and more work is waiting, wake 1 sleeper! */
            if (TAUT_UNLIKELY(tn_atom_load_i64(&g_sched_spinning, TN_ATOM_RELAXED) == 0 &&
                              tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_RELAXED) > 0)) {
                if (w->priv_count > 0 || tn_sched_any_work()) {
                    tn_wake_one_sleeper();
                }
            }
            tn_sched_run_task(t, w->id);
            continue;
        }
        /* Go-style nmspinning cap (<= TN_MAX_SPINNING active spinners):
         * Prevents idle P-cores from pounding main()'s injection tail cache lines! */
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
                t = tn_sched_find_work(w->id);
                if (t) {
                    int64_t rem = tn_atom_sub_fetch_i64(&g_sched_spinning, 1, TN_ATOM_ACQ_REL);
                    if (rem == 0 && tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_RELAXED) > 0 && tn_sched_any_work()) {
                        tn_wake_one_sleeper();
                    }
                    tn_sched_run_task(t, w->id);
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
        /* Park cleanly in kernel sleep with Dekker SEQ_CST barrier (mathematically lost-wakeup-free!) */
        pthread_mutex_lock(&w->wake_mu);
        tn_atom_store_i32(&w->sleeping, 1, TN_ATOM_SEQ_CST);
        tn_atom_fetch_add_i64(&g_sched_sleeping, 1, TN_ATOM_SEQ_CST);
        if (!tn_sched_any_work()) {
            pthread_cond_wait(&w->wake_cv, &w->wake_mu);
        }
        if (tn_atom_xchg_i32(&w->sleeping, 0, TN_ATOM_ACQ_REL) != 0) {
            tn_atom_fetch_sub_i64(&g_sched_sleeping, 1, TN_ATOM_RELEASE);
        }
        pthread_mutex_unlock(&w->wake_mu);
    }
    return NULL;
}

TAUT_NOINLINE
static void tn_sched_init_slow(void) {
    pthread_mutex_lock(&g_sched_init_mu);
    if (!g_sched_inited) {
#ifdef __APPLE__
        pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
        pthread_key_create(&g_sched_tls_key, NULL);
        g_sched_tls_ready = 1;
#if defined(_WIN32)
        SYSTEM_INFO si;
        GetSystemInfo(&si);
        long n = (long)(si.dwNumberOfProcessors > 0 ? si.dwNumberOfProcessors : 2);
#else
        long n = sysconf(_SC_NPROCESSORS_ONLN);
#endif
#ifdef __APPLE__
        /* Pin worker count strictly to Apple Silicon P-cores (hw.perflevel0.physicalcpu)
         * so NO worker is ever demoted onto slow E-cores (zero stragglers & zero oversubscription)! */
        int32_t perf_cpus = 0;
        size_t perf_sz = sizeof(perf_cpus);
        if (sysctlbyname("hw.perflevel0.physicalcpu", &perf_cpus, &perf_sz, NULL, 0) == 0 && perf_cpus >= 2) {
            n = (long)perf_cpus;
        }
#endif
        if (n > 2) n = n - 1; /* Reserve 1 P-core for main spawner/joiner */
        if (n < 2) n = 2;
        if (n > TN_MAX_WORKERS) n = TN_MAX_WORKERS;
        g_num_workers = (int)n;
        g_num_queues = g_num_workers + TN_INJ_SHARDS + 1;
        for (int i = 0; i < g_num_queues; i++) {
            g_workers[i].head = 0;
            g_workers[i].tail = 0;
            g_workers[i].cached_head = 0;
            g_workers[i].task_epoch = 0;
            g_workers[i].last_seen_epoch = 0;
            g_workers[i].busy = 0;
            g_workers[i].sleeping = 0;
            g_workers[i].priv_count = 0;
            g_workers[i].local_completed = 0;
            g_workers[i].local_steals = 0;
            g_workers[i].id = i;
            pthread_mutex_init(&g_workers[i].wake_mu, NULL);
            pthread_cond_init(&g_workers[i].wake_cv, NULL);
        }
        for (int i = 0; i < g_num_workers; i++) {
            pthread_create(&g_workers[i].th, NULL, tn_worker_loop, &g_workers[i]);
            pthread_detach(g_workers[i].th);
        }
        while (tn_atom_load_i32(&g_workers_started, TN_ATOM_ACQUIRE) < g_num_workers) {
            sched_yield();
        }
        pthread_create(&g_sysmon_th, NULL, tn_sysmon_loop, NULL);
        pthread_detach(g_sysmon_th);
        tn_atom_store_i32(&g_sched_inited, 1, TN_ATOM_RELEASE);
    }
    pthread_mutex_unlock(&g_sched_init_mu);
}

static inline void tn_sched_ensure_init(void) {
    if (TAUT_UNLIKELY(tn_atom_load_i32(&g_sched_inited, TN_ATOM_ACQUIRE) == 0)) {
        tn_sched_init_slow();
    }
}

static inline int tn_sched_get_or_claim_wid(void) {
    int wid = tn_tls_get_worker_id();
    if (TAUT_LIKELY(wid >= 0)) return wid;
    int32_t exp = 0;
    if (tn_atom_cas_i32(&g_main_claimed, &exp, 1, TN_ATOM_ACQ_REL, TN_ATOM_RELAXED)) {
        tn_tls_set(g_num_workers, 0);
        return g_num_workers;
    }
    return -1;
}

/* Called on LLVM loop back-edge slow path when `taut_preempt_flag != 0` */
void taut_sched_preempt_point(void) {
    if (!tn_atom_load_i32(&g_sched_inited, TN_ATOM_RELAXED)) return;
    tn_atom_store_u32(&taut_preempt_flag, 0, TN_ATOM_RELAXED);
    tn_atom_fetch_add_i64(&g_sched_preemptions, 1, TN_ATOM_RELAXED);
    int wid = tn_tls_get_worker_id();
    int depth = tn_tls_get_preempt_depth();
    if (depth < 4) {
        tn_tls_set(wid, depth + 1);
        TautTask* next = tn_sched_find_work(wid);
        if (next) {
            tn_sched_run_task(next, wid);
        } else {
            sched_yield();
        }
        tn_tls_set(wid, depth);
    } else {
        sched_yield();
    }
}

int64_t taut_sched_spawn_owned(int64_t closure_ptr) {
    if (closure_ptr == 0) return 0;
    taut_rc_mark_shared(closure_ptr);
    tn_sched_ensure_init();
    int wid = tn_sched_get_or_claim_wid();
    TautTask* t = TAUT_LIKELY(wid == g_num_workers) ? tn_task_alloc_main() : tn_task_alloc();
    t->closure = closure_ptr; /* Ownership moved directly: ZERO rc_inc + ZERO caller rc_dec! */
#ifdef TAUT_JIT_RUNTIME
    t->jit_ctx = taut_jit_capture_ctx();
#endif
    int pushed = 0;
    uint64_t seq = 0;
    if (TAUT_LIKELY(wid == g_num_workers)) {
        /* Stripe 16 consecutive tasks across 8 stealable injection shards so main()'s tail stays L1-exclusive! */
        seq = g_main_stripe_seq++;
        int shard = (int)((seq >> 4) & TN_INJ_MASK);
        pushed = tn_deque_push_owner(&g_workers[g_num_workers + shard], t);
    } else if (wid >= 0 && wid < g_num_workers) {
        pushed = tn_deque_push_owner(&g_workers[wid], t);
    } else {
        pthread_mutex_lock(&g_ext_push_mu);
        pushed = tn_deque_push_owner(&g_workers[g_num_workers + TN_INJ_SHARDS], t);
        pthread_mutex_unlock(&g_ext_push_mu);
    }
    if (TAUT_UNLIKELY(!pushed)) {
        tn_sched_run_task(t, wid);
    } else {
        int64_t slp = tn_atom_load_i64(&g_sched_sleeping, TN_ATOM_ACQUIRE);
        if (TAUT_UNLIKELY(slp >= g_num_workers ||
                          (slp > 0 && ((seq & 63u) == 0) &&
                           tn_atom_load_i64(&g_sched_spinning, TN_ATOM_ACQUIRE) == 0))) {
            /* Zero-contention Go wakep(): instant wake when all workers sleep; otherwise sampled every 64th spawn,
             * while running workers perform parallel tree handoff wakes off main()'s hot path! */
            tn_wake_one_sleeper();
        }
    }
    return (int64_t)(uintptr_t)t;
}

int64_t taut_sched_spawn(int64_t closure_ptr) {
    if (closure_ptr == 0) return 0;
    return taut_sched_spawn_owned(taut_rc_inc(closure_ptr));
}

int64_t taut_sched_join(int64_t handle) {
    if (handle == 0) return 0;
    TautTask* t = (TautTask*)(uintptr_t)handle;
    if (TAUT_LIKELY(tn_atom_load_i32(&t->done, TN_ATOM_ACQUIRE) != 0)) {
        int64_t res = t->result;
        tn_task_release(t);
        return res;
    }
    int wid = tn_sched_get_or_claim_wid();
    while (!tn_atom_load_i32(&t->done, TN_ATOM_ACQUIRE)) {
        TautTask* help = tn_sched_find_work(wid);
        if (help) {
            tn_sched_run_task(help, wid);
        } else {
            TAUT_CPU_PAUSE();
        }
    }
    int64_t res = t->result;
    tn_task_release(t);
    return res;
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
