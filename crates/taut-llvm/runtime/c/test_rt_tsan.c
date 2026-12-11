/* Standalone ThreadSanitizer (-fsanitize=thread) Concurrency, Backpressure,
 * Multi-Channel Select & OS Event Reactor (kqueue/epoll) Stress Harness.
 *
 * Verifies ZERO data races and ZERO memory leaks (`taut_rt_live_objects() == 0`) across:
 *   1. M:N work-stealing scheduler (`taut_sched_spawn` / `taut_sched_join` across 512 tasks)
 *   2. High-concurrency MPMC bounded channel backpressure with RC `Text` payloads
 *   3. Kernel-parked zero-spin `taut_chan_select2_timeout` (racing 2 channels + timeout + close)
 *   4. Cross-OS non-blocking `kqueue`/`epoll` reactor with concurrent loopback TCP socket I/O
 */
#if !defined(_WIN32) && !defined(__APPLE__)
#  ifndef _GNU_SOURCE
#    define _GNU_SOURCE 1
#  endif
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif
#define TAUT_THREAD_SAFE 1
#define TAUT_USE_SYNC 1
#include "../../../taut-rt-src/c/taut_perceus_core.c"
#include "../../../taut-rt-src/c/taut_portable_core.c"
#include "../../../taut-rt-src/c/taut_aot_core.c"
#include "../../../taut-rt-src/c/taut_systems_core.c"
#include "../../../taut-rt-src/c/taut_sync.c"
#include "../../../taut-rt-src/c/taut_net.c"

#include <assert.h>

/* ---- 1. M:N Work-Stealing Scheduler Stress (512 concurrent closures) ---- */
static int64_t tsan_sched_fn(int64_t closure_ptr) {
    TautObj* cl = (TautObj*)(uintptr_t)closure_ptr;
    int64_t idx = cl->fields[1];
    int64_t shared_acc = cl->fields[2];
    taut_atomic_fetch_add(shared_acc, idx, 4);
    int64_t txt = taut_text_new((int64_t)(uintptr_t)"work", 4);
    int64_t res = idx * 2 + taut_text_byte_len(txt);
    taut_rc_dec(txt);
    return res;
}

static void test_tsan_work_stealing_scheduler(void) {
    enum { N_TASKS = 512 };
    int64_t acc = taut_atomic_new(0);
    taut_rc_mark_shared(acc);
    int64_t handles[N_TASKS];

    for (int i = 0; i < N_TASKS; i++) {
        TautObj* cl = taut_rc_alloc_raw(12, 3, 3);
        cl->rc_mask = (1ULL << 2);
        cl->fields[0] = (int64_t)(uintptr_t)&tsan_sched_fn;
        cl->fields[1] = (int64_t)i;
        cl->fields[2] = taut_rc_inc(acc);
        handles[i] = taut_sched_spawn_owned((int64_t)(uintptr_t)cl);
    }

    int64_t total_ret = 0;
    for (int i = 0; i < N_TASKS; i++) {
        total_ret += taut_sched_join(handles[i]);
    }
    int64_t expected_sum = (int64_t)N_TASKS * (N_TASKS - 1) / 2;
    assert(taut_atomic_load(acc, 4) == expected_sum);
    assert(total_ret == expected_sum * 2 + (int64_t)N_TASKS * 4);
    assert(taut_sched_tasks_completed() >= N_TASKS);
    (void)taut_sched_steals();
    taut_rc_dec(acc);
}

/* ---- 2. High-Concurrency MPMC Bounded Channel Backpressure (RC Text Payloads) ---- */
typedef struct {
    int64_t ch;
    int id;
    int count;
} ChanProdArg;

static void* chan_mpmc_producer(void* p) {
    ChanProdArg* a = (ChanProdArg*)p;
    for (int i = 0; i < a->count; i++) {
        char buf[32];
        int n = snprintf(buf, sizeof(buf), "p%d-item-%d", a->id, i);
        int64_t s = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)n);
        assert(taut_chan_send(a->ch, s) == 1);
        taut_rc_dec(s);
    }
    return NULL;
}

typedef struct {
    int64_t ch;
    int64_t consumed;
} ChanConsArg;

static void* chan_mpmc_consumer(void* p) {
    ChanConsArg* a = (ChanConsArg*)p;
    int64_t got = 0;
    for (;;) {
        int64_t opt = taut_chan_recv(a->ch);
        TautObj* o = (TautObj*)(uintptr_t)opt;
        if (o->tag == 2) {
            taut_rc_dec(opt);
            break;
        }
        assert(o->tag == 3);
        int64_t txt = o->fields[0];
        assert(taut_text_byte_len(txt) >= 8);
        taut_rc_dec(opt);
        got++;
    }
    a->consumed = got;
    return NULL;
}

static void test_tsan_mpmc_bounded_backpressure(void) {
    enum { N_PROD = 4, N_CONS = 4, PER_PROD = 128 };
    /* Tiny capacity = 4 forces continuous backpressure blocking on both senders & receivers! */
    int64_t ch = taut_chan_bounded(4, 1);
    taut_rc_mark_shared(ch);

    pthread_t prods[N_PROD];
    ChanProdArg pargs[N_PROD];
    pthread_t cons[N_CONS];
    ChanConsArg cargs[N_CONS];

    for (int i = 0; i < N_CONS; i++) {
        cargs[i].ch = ch;
        cargs[i].consumed = 0;
        assert(pthread_create(&cons[i], NULL, chan_mpmc_consumer, &cargs[i]) == 0);
    }
    for (int i = 0; i < N_PROD; i++) {
        pargs[i].ch = ch;
        pargs[i].id = i;
        pargs[i].count = PER_PROD;
        assert(pthread_create(&prods[i], NULL, chan_mpmc_producer, &pargs[i]) == 0);
    }
    for (int i = 0; i < N_PROD; i++) {
        assert(pthread_join(prods[i], NULL) == 0);
    }
    taut_chan_close(ch);
    int64_t total_got = 0;
    for (int i = 0; i < N_CONS; i++) {
        assert(pthread_join(cons[i], NULL) == 0);
        total_got += cargs[i].consumed;
    }
    assert(total_got == N_PROD * PER_PROD);
    taut_rc_dec(ch);
}

/* ---- 3. Kernel-Parked Multi-Channel Select (`taut_chan_select2_timeout`) ---- */
typedef struct {
    int64_t ch;
    int delay_ms;
    int count;
    int64_t base;
} SelectProdArg;

static void* select_producer(void* p) {
    SelectProdArg* a = (SelectProdArg*)p;
    if (a->delay_ms > 0) taut_thread_sleep_ms(a->delay_ms);
    for (int i = 0; i < a->count; i++) {
        assert(taut_chan_send(a->ch, a->base + i) == 1);
    }
    taut_chan_close(a->ch);
    return NULL;
}

static void test_tsan_chan_select2(void) {
    int64_t ch_a = taut_chan_bounded(2, 0);
    int64_t ch_b = taut_chan_bounded(2, 0);
    taut_rc_mark_shared(ch_a);
    taut_rc_mark_shared(ch_b);

    /* Timeout test when both channels are empty and open (kernel-parked condvar timedwait). */
    int64_t v = -1;
    assert(taut_chan_select2_timeout(ch_a, ch_b, 15, &v) == 0);

    pthread_t ta, tb;
    SelectProdArg aa = { ch_a, 5, 32, 1000 };
    SelectProdArg ab = { ch_b, 2, 32, 2000 };
    assert(pthread_create(&ta, NULL, select_producer, &aa) == 0);
    assert(pthread_create(&tb, NULL, select_producer, &ab) == 0);

    int got_a = 0, got_b = 0;
    int64_t sum = 0;
    for (;;) {
        int64_t r = taut_chan_select2_timeout(ch_a, ch_b, 2000, &v);
        if (r == -1) break;
        assert(r == 1 || r == 2);
        if (r == 1) {
            assert(v >= 1000 && v < 1032);
            got_a++;
        } else {
            assert(v >= 2000 && v < 2032);
            got_b++;
        }
        sum += v;
    }
    assert(pthread_join(ta, NULL) == 0);
    assert(pthread_join(tb, NULL) == 0);
    assert(got_a == 32 && got_b == 32);
    assert(sum == 32 * 1000 + 32 * 2000 + 2 * (32 * 31 / 2));

    taut_rc_dec(ch_a);
    taut_rc_dec(ch_b);
}

static void test_tsan_chan_select_n(void) {
    int64_t chans[4];
    for (int i = 0; i < 4; i++) {
        chans[i] = taut_chan_bounded(2, 0);
        taut_rc_mark_shared(chans[i]);
    }
    int64_t v = -1;
    assert(taut_chan_select_n_timeout(chans, 4, 10, &v) == -2);

    pthread_t th[4];
    SelectProdArg args[4];
    for (int i = 0; i < 4; i++) {
        args[i].ch = chans[i];
        args[i].delay_ms = i * 2;
        args[i].count = 24;
        args[i].base = (int64_t)(i + 1) * 1000;
        assert(pthread_create(&th[i], NULL, select_producer, &args[i]) == 0);
    }

    int counts[4] = {0, 0, 0, 0};
    int64_t total = 0;
    for (;;) {
        int64_t idx = taut_chan_select_n_timeout(chans, 4, 2000, &v);
        if (idx == -1) break;
        assert(idx >= 0 && idx < 4);
        counts[idx]++;
        total += v;
    }
    for (int i = 0; i < 4; i++) {
        assert(pthread_join(th[i], NULL) == 0);
        assert(counts[i] == 24);
        taut_rc_dec(chans[i]);
    }
    int64_t expected = 24 * (1000 + 2000 + 3000 + 4000) + 4 * (24 * 23 / 2);
    assert(total == expected);
}

/* ---- 4. Cross-OS Non-Blocking Reactor (kqueue/epoll) + Loopback Socket I/O ---- */
typedef struct {
    int port;
} TcpClientArg;

static void* tcp_loopback_client(void* p) {
    TcpClientArg* a = (TcpClientArg*)p;
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    assert(fd >= 0);
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)a->port);
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    assert(connect(fd, (struct sockaddr*)&addr, sizeof(addr)) == 0);
    const char msg[] = "ping";
    assert(send(fd, msg, 4, 0) == 4);
    char reply[8];
    ssize_t n = recv(fd, reply, 4, 0);
    assert(n == 4 && memcmp(reply, "pong", 4) == 0);
    close(fd);
    return NULL;
}

static void test_tsan_os_reactor_loopback(void) {
    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    assert(lfd >= 0);
    int opt = 1;
    setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = 0;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    assert(bind(lfd, (struct sockaddr*)&addr, sizeof(addr)) == 0);
    assert(listen(lfd, 8) == 0);
    socklen_t alen = sizeof(addr);
    assert(getsockname(lfd, (struct sockaddr*)&addr, &alen) == 0);
    int port = (int)ntohs(addr.sin_port);
    int fl = fcntl(lfd, F_GETFL, 0);
    fcntl(lfd, F_SETFL, fl | O_NONBLOCK);

    int64_t rfd = taut_reactor_new();
    assert(rfd >= 0);
    /* Test registering READ|WRITE then modifying down to READ-only (kqueue EV_DELETE parity!) */
    assert(taut_reactor_add(rfd, (int64_t)lfd, 3, 99) == 1);
    assert(taut_reactor_add(rfd, (int64_t)lfd, 1, 77) == 1);

    pthread_t cth;
    TcpClientArg carg = { port };
    assert(pthread_create(&cth, NULL, tcp_loopback_client, &carg) == 0);

    int64_t evs = taut_reactor_wait(rfd, 2000, 16);
    assert(taut_rc_get_len(evs) >= 1);
    int64_t packed = taut_rc_get_field(evs, 0);
    assert((packed >> 8) == 77);
    assert((packed & 1) != 0);
    taut_rc_dec(evs);

    int cfd = accept(lfd, NULL, NULL);
    assert(cfd >= 0);
    int cfl = fcntl(cfd, F_GETFL, 0);
    fcntl(cfd, F_SETFL, cfl | O_NONBLOCK);
    assert(taut_reactor_add(rfd, (int64_t)cfd, 1, 88) == 1);

    int64_t cevs = taut_reactor_wait(rfd, 2000, 16);
    assert(taut_rc_get_len(cevs) >= 1);
    taut_rc_dec(cevs);

    char buf[8];
    ssize_t n = recv(cfd, buf, 4, 0);
    assert(n == 4 && memcmp(buf, "ping", 4) == 0);
    assert(send(cfd, "pong", 4, 0) == 4);

    assert(pthread_join(cth, NULL) == 0);
    taut_reactor_del(rfd, (int64_t)cfd);
    taut_reactor_del(rfd, (int64_t)lfd);
    taut_reactor_close(rfd);
    close(cfd);
    close(lfd);
}

/* ---- 5. P/M Detach M Same-Pool Channel Self-Deadlock Recovery ---- */
typedef struct {
    int64_t ch;
    volatile int32_t entered;
    volatile int32_t done;
    volatile int64_t sum;
} TsanChanDetachCtx;

static int64_t tsan_chan_detach_consumer(int64_t cl_ptr) {
    TautObj* cl = (TautObj*)(uintptr_t)cl_ptr;
    TsanChanDetachCtx* ctx = (TsanChanDetachCtx*)(uintptr_t)cl->fields[1];
    tn_atom_fetch_add_i32(&ctx->entered, 1, TN_ATOM_ACQ_REL);
    int64_t opt = taut_chan_recv(ctx->ch);
    TautObj* o = (TautObj*)(uintptr_t)opt;
    int64_t v = (o && o->tag == 3) ? o->fields[0] : 0;
    taut_rc_dec(opt);
    tn_atom_fetch_add_i64(&ctx->sum, v, TN_ATOM_ACQ_REL);
    tn_atom_fetch_add_i32(&ctx->done, 1, TN_ATOM_ACQ_REL);
    return v;
}

static int64_t tsan_chan_detach_producer(int64_t cl_ptr) {
    TautObj* cl = (TautObj*)(uintptr_t)cl_ptr;
    TsanChanDetachCtx* ctx = (TsanChanDetachCtx*)(uintptr_t)cl->fields[1];
    int64_t val = cl->fields[2];
    taut_chan_send(ctx->ch, val);
    return 1;
}

static void test_tsan_pm_detach_and_channel_deadlock_recovery(void) {
    int n_workers = (int)taut_sched_workers();
    int n = n_workers + 4;
    if (n > 24) n = 24;
    TsanChanDetachCtx* ctx = (TsanChanDetachCtx*)calloc(1, sizeof(TsanChanDetachCtx));
    ctx->ch = taut_chan_new(0);
    taut_rc_mark_shared(ctx->ch);
    int64_t det_before = taut_sched_detaches();

    int64_t ch_h[24], ph_h[24];
    for (int i = 0; i < n; i++) {
        TautObj* cl = taut_rc_alloc_raw(12, 2, 2);
        cl->fields[0] = (int64_t)(uintptr_t)&tsan_chan_detach_consumer;
        cl->fields[1] = (int64_t)(uintptr_t)ctx;
        ch_h[i] = taut_sched_spawn_owned((int64_t)(uintptr_t)cl);
    }
    /* Wait until all P-workers are blocked inside `taut_chan_recv` */
    uint64_t w0 = tn_mono_ns();
    while (tn_atom_load_i32(&ctx->entered, TN_ATOM_ACQUIRE) < n_workers &&
           (tn_mono_ns() - w0) < 100000000ULL) {
        taut_thread_sleep_ms(1);
    }
    /* Submit producers onto the SAME scheduler: MUST NOT deadlock (sysmon detaches blocked Ms!) */
    for (int i = 0; i < n; i++) {
        TautObj* cl = taut_rc_alloc_raw(12, 3, 3);
        cl->fields[0] = (int64_t)(uintptr_t)&tsan_chan_detach_producer;
        cl->fields[1] = (int64_t)(uintptr_t)ctx;
        cl->fields[2] = i + 1;
        ph_h[i] = taut_sched_spawn_owned((int64_t)(uintptr_t)cl);
    }
    while (tn_atom_load_i32(&ctx->done, TN_ATOM_ACQUIRE) < n) {
        taut_thread_sleep_ms(1);
    }
    for (int i = 0; i < n; i++) (void)taut_sched_join(ph_h[i]);
    for (int i = 0; i < n; i++) (void)taut_sched_join(ch_h[i]);

    assert(ctx->sum == (int64_t)n * (n + 1) / 2);
    assert(taut_sched_detaches() > det_before);
    taut_chan_close(ctx->ch);
    taut_rc_dec(ctx->ch);
    free(ctx);
}

/* ---- 6. Unified M:N AsyncFrame + Blocking DNS Offload + Netpoller Timer ---- */
static int64_t tsan_async_dns_timer_poll(int64_t frame) {
    TautObj* f = (TautObj*)(uintptr_t)frame;
    if (f->fields[0] == 0) {
        int64_t host = taut_text_new((int64_t)(uintptr_t)"localhost", 9);
        int64_t req = taut_net_dns_async_start(host);
        taut_rc_dec(host);
        f->fields[4] = req;
        f->fields[0] = 1;
        f->fields[3] = taut_async_yield_create(taut_wait_hint_blocking(req));
        return 0;
    } else if (f->fields[0] == 1) {
        int64_t req = f->fields[4];
        if (!taut_sched_blocking_is_done(req)) {
            if (f->fields[3]) taut_rc_dec(f->fields[3]);
            f->fields[3] = taut_async_yield_create(taut_wait_hint_blocking(req));
            return 0;
        }
        int64_t ips = taut_net_dns_async_take(req);
        int64_t cnt = taut_rc_get_len(ips);
        taut_rc_dec(ips);
        if (f->fields[3]) { taut_rc_dec(f->fields[3]); f->fields[3] = 0; }
        f->fields[5] = cnt > 0 ? 1 : 0;
        uint64_t dl = (uint64_t)taut_time_now_ms() + 2ULL;
        f->fields[6] = (int64_t)dl;
        f->fields[0] = 2;
        f->fields[3] = taut_async_yield_create(taut_wait_hint_timer(dl));
        return 0;
    } else {
        uint64_t dl = (uint64_t)f->fields[6];
        if ((uint64_t)taut_time_now_ms() < dl) {
            if (f->fields[3]) taut_rc_dec(f->fields[3]);
            f->fields[3] = taut_async_yield_create(taut_wait_hint_timer(dl));
            return 0;
        }
        if (f->fields[3]) { taut_rc_dec(f->fields[3]); f->fields[3] = 0; }
        f->fields[2] = f->fields[5];
        f->fields[0] = -1;
        return 1;
    }
}

static void test_tsan_unified_mn_async_dns_and_timer(void) {
    enum { N_COROS = 48 };
    int64_t handles[N_COROS];
    for (int i = 0; i < N_COROS; i++) {
        int64_t fr = taut_async_frame_alloc(7, (int64_t)(uintptr_t)&tsan_async_dns_timer_poll);
        handles[i] = taut_sched_spawn_async_owned(fr);
    }
    int64_t ok = 0;
    for (int i = 0; i < N_COROS; i++) {
        ok += taut_sched_join(handles[i]);
    }
    assert(ok == N_COROS);
}

int main(void) {
    assert(taut_rt_live_objects() == 0);

    test_tsan_work_stealing_scheduler();
    assert(taut_rt_live_objects() == 0);

    test_tsan_mpmc_bounded_backpressure();
    assert(taut_rt_live_objects() == 0);

    test_tsan_chan_select2();
    assert(taut_rt_live_objects() == 0);

    test_tsan_chan_select_n();
    assert(taut_rt_live_objects() == 0);

    test_tsan_os_reactor_loopback();
    assert(taut_rt_live_objects() == 0);

    test_tsan_pm_detach_and_channel_deadlock_recovery();
    assert(taut_rt_live_objects() == 0);

    test_tsan_unified_mn_async_dns_and_timer();
    assert(taut_rt_live_objects() == 0);

    return 0;
}
