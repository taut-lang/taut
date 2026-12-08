// Multi-threaded C11 kqueue/epoll C10K+ HTTP/1.1 Keep-Alive Load Generator
// Identical neutral client used to benchmark BOTH Taut and Go back-to-back with zero client GC bias.
// Phase 1: Single-thread paced non-blocking dialer (<=32 in-flight, safely < macOS somaxconn=128)
//          guarantees 10,000/10,000 live TCP connections with 0 SYN-queue drops on both servers.
// Phase 2: 4 parallel kqueue/epoll worker threads drive concurrent Keep-Alive waves across all sockets.
// Usage: c10k_loadgen <port> <num_conns> <reqs_per_conn> <hold_ms> <path>
#if !defined(__APPLE__)
#  define _GNU_SOURCE 1
#endif
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

#ifdef __APPLE__
#  include <sys/event.h>
#else
#  include <sys/epoll.h>
#endif

static inline int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static int cmp_i64(const void* a, const void* b) {
    int64_t x = *(const int64_t*)a;
    int64_t y = *(const int64_t*)b;
    return (x > y) - (x < y);
}

typedef struct {
    int fd;
    int state; // 1=ready/idle, 2=inflight, 3=done
    int reqs_done;
    int64_t sent_ns;
    int rlen;
    char rbuf[512];
} Conn;

typedef struct {
    int tid;
    int* fds;
    int nconns;
    int reqs_per_conn;
    const char* req_wire;
    int req_len;
    pthread_mutex_t* sync_mu;
    pthread_cond_t* sync_cv;
    int* ready_workers;
    int* start_traffic;
    int* done_workers;
    int* release_close;
    // Outputs
    int64_t ok_reqs;
    int64_t err_reqs;
    int64_t* lats;
    int64_t lat_count;
} WorkerArg;

static void set_nb_nodelay(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0) fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
}

static int add_ev(int rfd, int fd, int idx, int want_write) {
#ifdef __APPLE__
    struct kevent evs[2];
    int n = 0;
    if (!want_write) {
        EV_SET(&evs[n++], fd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, (void*)(intptr_t)idx);
    } else {
        EV_SET(&evs[n++], fd, EVFILT_WRITE, EV_ADD | EV_ENABLE | EV_ONESHOT, 0, 0, (void*)(intptr_t)idx);
    }
    return kevent(rfd, evs, n, NULL, 0, NULL);
#else
    struct epoll_event ev;
    ev.events = want_write ? EPOLLOUT : EPOLLIN;
    ev.data.u64 = (uint64_t)idx;
    if (epoll_ctl(rfd, EPOLL_CTL_ADD, fd, &ev) < 0 && errno == EEXIST) {
        return epoll_ctl(rfd, EPOLL_CTL_MOD, fd, &ev);
    }
    return 0;
#endif
}

static void del_ev(int rfd, int fd) {
#ifdef __APPLE__
    struct kevent evs[2];
    EV_SET(&evs[0], fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
    EV_SET(&evs[1], fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
    kevent(rfd, evs, 2, NULL, 0, NULL);
#else
    epoll_ctl(rfd, EPOLL_CTL_DEL, fd, NULL);
#endif
}

// Single-threaded paced non-blocking dialer with transient retry (never overflows somaxconn=128)
static int dial_all(int port, int target, int* out_fds, int* out_errs) {
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_port = htons((uint16_t)port);
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

#ifdef __APPLE__
    int rfd = kqueue();
    struct kevent evs[256];
#else
    int rfd = epoll_create1(0);
    struct epoll_event evs[256];
#endif

    const int BATCH = 32;
    int pending_fds[64];
    int pending_state[64];
    for (int i = 0; i < 64; i++) {
        pending_fds[i] = -1;
        pending_state[i] = 0;
    }

    int connected = 0;
    int errs = 0;
    int retries_budget = target * 2;
    int inflight = 0;

    while (connected < target && (connected + errs < target || inflight > 0)) {
        // Fill up to BATCH in-flight connects
        int launched_this_iter = 0;
        while (inflight < BATCH && (connected + inflight) < target && launched_this_iter < BATCH) {
            int slot = -1;
            for (int i = 0; i < BATCH; i++) {
                if (pending_state[i] == 0) { slot = i; break; }
            }
            if (slot < 0) break;
            int fd = socket(AF_INET, SOCK_STREAM, 0);
            if (fd < 0) {
                if (retries_budget-- > 0) { usleep(1000); break; }
                errs++;
                break;
            }
            set_nb_nodelay(fd);
            int rc = connect(fd, (struct sockaddr*)&sa, sizeof(sa));
            if (rc == 0) {
                out_fds[connected++] = fd;
                launched_this_iter++;
                if ((connected & 63) == 0) usleep(150);
            } else if (errno == EINPROGRESS) {
                pending_fds[slot] = fd;
                pending_state[slot] = 1;
                add_ev(rfd, fd, slot, 1);
                inflight++;
                launched_this_iter++;
            } else {
                close(fd);
                if (retries_budget-- > 0) {
                    usleep(1000);
                    break;
                }
                errs++;
                break;
            }
        }
        if (inflight == 0) {
            if (connected + errs >= target) break;
            continue;
        }
#ifdef __APPLE__
        struct timespec ts = { 0, 20000000L };
        int n = kevent(rfd, NULL, 0, evs, 256, &ts);
#else
        int n = epoll_wait(rfd, evs, 256, 20);
#endif
        if (n == 0) {
            // Timeout waiting for handshake: abort stuck dials and retry
            for (int i = 0; i < BATCH; i++) {
                if (pending_state[i] == 1) {
                    del_ev(rfd, pending_fds[i]);
                    close(pending_fds[i]);
                    pending_fds[i] = -1;
                    pending_state[i] = 0;
                    inflight--;
                    if (retries_budget-- <= 0) errs++;
                }
            }
            usleep(2000);
            continue;
        }
        for (int i = 0; i < n; i++) {
#ifdef __APPLE__
            int slot = (int)(intptr_t)evs[i].udata;
#else
            int slot = (int)evs[i].data.u64;
#endif
            if (slot < 0 || slot >= BATCH || pending_state[slot] != 1) continue;
            int fd = pending_fds[slot];
            int soerr = 0;
            socklen_t sl = sizeof(soerr);
            getsockopt(fd, SOL_SOCKET, SO_ERROR, &soerr, &sl);
            del_ev(rfd, fd);
            pending_fds[slot] = -1;
            pending_state[slot] = 0;
            inflight--;
            if (soerr == 0 && connected < target) {
                out_fds[connected++] = fd;
            } else {
                close(fd);
                if (retries_budget-- > 0) {
                    usleep(500);
                } else {
                    errs++;
                }
            }
        }
    }
    close(rfd);
    *out_errs = errs;
    return connected;
}

static void* worker_main(void* raw) {
    WorkerArg* w = (WorkerArg*)raw;
#ifdef __APPLE__
    int rfd = kqueue();
    struct kevent evs[512];
#else
    int rfd = epoll_create1(0);
    struct epoll_event evs[512];
#endif
    Conn* conns = (Conn*)calloc((size_t)(w->nconns > 0 ? w->nconns : 1), sizeof(Conn));
    for (int i = 0; i < w->nconns; i++) {
        conns[i].fd = w->fds[i];
        conns[i].state = 1;
        add_ev(rfd, conns[i].fd, i, 0);
    }

    int64_t total_target = (int64_t)w->nconns * (int64_t)w->reqs_per_conn;
    w->lats = (int64_t*)malloc((size_t)(total_target > 0 ? total_target : 1) * sizeof(int64_t));
    w->lat_count = 0;

    // Barrier 1: all workers registered sockets, wait for main thread to start traffic
    pthread_mutex_lock(w->sync_mu);
    (*w->ready_workers)++;
    pthread_cond_broadcast(w->sync_cv);
    while (!(*w->start_traffic)) {
        pthread_cond_wait(w->sync_cv, w->sync_mu);
    }
    pthread_mutex_unlock(w->sync_mu);

    // Concurrent Keep-Alive request waves across ALL connections owned by this worker
    int max_inflight = w->nconns < 256 ? w->nconns : 256;
    int cur_inflight = 0;
    int rr_cursor = 0;
    int active_conns = w->nconns;
    int64_t ok_reqs = 0, err_reqs = 0;
    int64_t last_progress = now_ns();

    if (w->reqs_per_conn > 0 && w->nconns > 0) {
        while (active_conns > 0) {
            int scanned = 0;
            while (cur_inflight < max_inflight && scanned < w->nconns) {
                int idx = rr_cursor;
                rr_cursor = (rr_cursor + 1) % w->nconns;
                scanned++;
                if (conns[idx].state == 1 && conns[idx].reqs_done < w->reqs_per_conn) {
                    conns[idx].sent_ns = now_ns();
                    ssize_t wn = send(conns[idx].fd, w->req_wire, (size_t)w->req_len, 0);
                    if (wn == w->req_len) {
                        conns[idx].state = 2;
                        conns[idx].rlen = 0;
                        cur_inflight++;
                    } else if (wn < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
                        break;
                    } else {
                        err_reqs++;
                        conns[idx].state = 3;
                        active_conns--;
                    }
                }
            }
            if (cur_inflight == 0) break;
#ifdef __APPLE__
            struct timespec ts = { 0, 50000000L };
            int n = kevent(rfd, NULL, 0, evs, 512, &ts);
#else
            int n = epoll_wait(rfd, evs, 512, 50);
#endif
            if (n == 0 && (now_ns() - last_progress) > 5000000000LL) break;
            for (int i = 0; i < n; i++) {
#ifdef __APPLE__
                int idx = (int)(intptr_t)evs[i].udata;
#else
                int idx = (int)evs[i].data.u64;
#endif
                if (idx < 0 || idx >= w->nconns || conns[idx].state != 2) continue;
                for (;;) {
                    int space = (int)sizeof(conns[idx].rbuf) - 1 - conns[idx].rlen;
                    if (space <= 0) break;
                    ssize_t rn = recv(conns[idx].fd, conns[idx].rbuf + conns[idx].rlen, (size_t)space, 0);
                    if (rn > 0) {
                        conns[idx].rlen += (int)rn;
                        conns[idx].rbuf[conns[idx].rlen] = '\0';
                        if (strstr(conns[idx].rbuf, "\r\n\r\n") != NULL &&
                            strchr(conns[idx].rbuf, '}') != NULL) {
                            int64_t dt = now_ns() - conns[idx].sent_ns;
                            if (w->lat_count < total_target) w->lats[w->lat_count++] = dt;
                            ok_reqs++;
                            last_progress = now_ns();
                            conns[idx].reqs_done++;
                            cur_inflight--;
                            if (conns[idx].reqs_done >= w->reqs_per_conn) {
                                conns[idx].state = 3;
                                active_conns--;
                            } else {
                                conns[idx].state = 1;
                            }
                            break;
                        }
                    } else if (rn < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
                        break;
                    } else {
                        err_reqs++;
                        cur_inflight--;
                        conns[idx].state = 3;
                        active_conns--;
                        break;
                    }
                }
            }
        }
    }
    w->ok_reqs = ok_reqs;
    w->err_reqs = err_reqs;

    // Barrier 2: keep all sockets open while parent samples post-traffic RSS
    pthread_mutex_lock(w->sync_mu);
    (*w->done_workers)++;
    pthread_cond_broadcast(w->sync_cv);
    while (!(*w->release_close)) {
        pthread_cond_wait(w->sync_cv, w->sync_mu);
    }
    pthread_mutex_unlock(w->sync_mu);

    struct linger lg;
    lg.l_onoff = 1;
    lg.l_linger = 0;
    for (int i = 0; i < w->nconns; i++) {
        if (conns[i].fd >= 0) {
            setsockopt(conns[i].fd, SOL_SOCKET, SO_LINGER, &lg, sizeof(lg));
            close(conns[i].fd);
        }
    }
    close(rfd);
    free(conns);
    return NULL;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s <port> <num_conns> <reqs_per_conn> <hold_ms> <path>\n", argv[0]);
        return 2;
    }
    int port = atoi(argv[1]);
    int nconns = atoi(argv[2]);
    int reqs_per_conn = atoi(argv[3]);
    int hold_ms = atoi(argv[4]);
    const char* path = argv[5];

    char req_wire[256];
    int req_len = snprintf(
        req_wire, sizeof(req_wire),
        "GET %s HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nConnection: keep-alive\r\n\r\n",
        path, port
    );

    int* all_fds = (int*)malloc((size_t)(nconns > 0 ? nconns : 1) * sizeof(int));
    int total_cerr = 0;
    int64_t t_dial0 = now_ns();
    int total_conn = dial_all(port, nconns, all_fds, &total_cerr);
    double dial_ms = (double)(now_ns() - t_dial0) / 1e6;

    int nworkers = (total_conn >= 1000) ? 4 : 1;
    pthread_mutex_t sync_mu = PTHREAD_MUTEX_INITIALIZER;
    pthread_cond_t sync_cv = PTHREAD_COND_INITIALIZER;
    int ready_workers = 0, start_traffic = 0, done_workers = 0, release_close = 0;

    WorkerArg args[4];
    pthread_t ths[4];
    int base = total_conn / nworkers;
    int rem = total_conn % nworkers;
    int cursor = 0;
    for (int i = 0; i < nworkers; i++) {
        int chunk = base + (i < rem ? 1 : 0);
        memset(&args[i], 0, sizeof(WorkerArg));
        args[i].tid = i;
        args[i].fds = all_fds + cursor;
        args[i].nconns = chunk;
        cursor += chunk;
        args[i].reqs_per_conn = reqs_per_conn;
        args[i].req_wire = req_wire;
        args[i].req_len = req_len;
        args[i].sync_mu = &sync_mu;
        args[i].sync_cv = &sync_cv;
        args[i].ready_workers = &ready_workers;
        args[i].start_traffic = &start_traffic;
        args[i].done_workers = &done_workers;
        args[i].release_close = &release_close;
        pthread_create(&ths[i], NULL, worker_main, &args[i]);
    }

    pthread_mutex_lock(&sync_mu);
    while (ready_workers < nworkers) pthread_cond_wait(&sync_cv, &sync_mu);
    pthread_mutex_unlock(&sync_mu);

    printf("CONNECTED %d %d %.2f\n", total_conn, total_cerr, dial_ms);
    fflush(stdout);

    if (hold_ms > 0) usleep((useconds_t)hold_ms * 1000u);

    int64_t t_start = now_ns();
    pthread_mutex_lock(&sync_mu);
    start_traffic = 1;
    pthread_cond_broadcast(&sync_cv);
    while (done_workers < nworkers) pthread_cond_wait(&sync_cv, &sync_mu);
    pthread_mutex_unlock(&sync_mu);
    double elapsed_ms = (double)(now_ns() - t_start) / 1e6;

    printf("TRAFFIC_DONE\n");
    fflush(stdout);
    usleep(200000);

    pthread_mutex_lock(&sync_mu);
    release_close = 1;
    pthread_cond_broadcast(&sync_cv);
    pthread_mutex_unlock(&sync_mu);

    int64_t ok_reqs = 0, err_reqs = 0, total_lats = 0;
    for (int i = 0; i < nworkers; i++) {
        pthread_join(ths[i], NULL);
        ok_reqs += args[i].ok_reqs;
        err_reqs += args[i].err_reqs;
        total_lats += args[i].lat_count;
    }

    int64_t* all_lats = (int64_t*)malloc((size_t)(total_lats > 0 ? total_lats : 1) * sizeof(int64_t));
    int64_t off = 0;
    for (int i = 0; i < nworkers; i++) {
        if (args[i].lat_count > 0) {
            memcpy(all_lats + off, args[i].lats, (size_t)args[i].lat_count * sizeof(int64_t));
            off += args[i].lat_count;
        }
        free(args[i].lats);
    }
    free(all_fds);

    double qps = elapsed_ms > 0.0 ? ((double)ok_reqs * 1000.0 / elapsed_ms) : 0.0;
    double p50 = 0, p95 = 0, p99 = 0, p999 = 0, p9999 = 0, pmax = 0;
    if (total_lats > 0) {
        qsort(all_lats, (size_t)total_lats, sizeof(int64_t), cmp_i64);
        p50   = (double)all_lats[(size_t)((double)(total_lats - 1) * 0.50)] / 1000.0;
        p95   = (double)all_lats[(size_t)((double)(total_lats - 1) * 0.95)] / 1000.0;
        p99   = (double)all_lats[(size_t)((double)(total_lats - 1) * 0.99)] / 1000.0;
        p999  = (double)all_lats[(size_t)((double)(total_lats - 1) * 0.999)] / 1000.0;
        p9999 = (double)all_lats[(size_t)((double)(total_lats - 1) * 0.9999)] / 1000.0;
        pmax  = (double)all_lats[total_lats - 1] / 1000.0;
    }
    free(all_lats);

    printf("RESULT {\"conns\":%d,\"conn_errs\":%d,\"dial_ms\":%.2f,\"ok\":%lld,\"errors\":%lld,"
           "\"elapsed_ms\":%.2f,\"qps\":%.1f,\"p50_us\":%.1f,\"p95_us\":%.1f,\"p99_us\":%.1f,"
           "\"p999_us\":%.1f,\"p9999_us\":%.1f,\"max_us\":%.1f}\n",
           total_conn, total_cerr, dial_ms, (long long)ok_reqs, (long long)err_reqs,
           elapsed_ms, qps, p50, p95, p99, p999, p9999, pmax);
    fflush(stdout);
    return 0;
}
