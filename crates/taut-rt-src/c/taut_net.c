/* ===== Taut Unified Cross-OS Non-Blocking Sockets, Event Reactor & Clock (C11) =====
 * Hosted 64-bit AOT/Kova uses Pure-Taut `packages/taut-rt/{net_pal,sync_pal,sync/blocking_pool_core}.taut`
 * (`TAUT_RT_PURE_TAUT_PAL` + `TAUT_RT_PURE_TAUT_SYNC` -> 0 active hosted AOT C11 LOC!).
 * Cranelift JIT, 32-bit hosted AOT, `TAUT_RT_LEGACY_C_PAL=1`, and `test_rt_tsan.c` use this PAL.
 */
#if !defined(TAUT_NET_INCLUDED) && (!defined(TAUT_RT_PURE_TAUT_PAL) || !defined(TAUT_RT_PURE_TAUT_SYNC))
#define TAUT_NET_INCLUDED 1

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <winsock2.h>
#  include <ws2tcpip.h>
#  include <windows.h>
#  include <time.h>
#  ifdef _MSC_VER
#    pragma comment(lib, "ws2_32.lib")
#  endif
static volatile LONG taut_wsa_ready = 0;
static void taut_wsa_ensure(void) {
    if (InterlockedCompareExchange(&taut_wsa_ready, 0, 0) == 0) {
        WSADATA wd;
        if (WSAStartup(MAKEWORD(2, 2), &wd) == 0) InterlockedExchange(&taut_wsa_ready, 1);
    }
}
typedef SOCKET tn_sock_t;
#  define TN_BAD_SOCK INVALID_SOCKET
#  define tn_sock_close(s) closesocket((SOCKET)(s))
#  define tn_sock_is_wb() (WSAGetLastError() == WSAEWOULDBLOCK)
#  define tn_sock_is_inprog() (WSAGetLastError() == WSAEWOULDBLOCK || WSAGetLastError() == WSAEINPROGRESS)
#  define tn_setsockopt(s, l, o, p, n) setsockopt((SOCKET)(s), (l), (o), (const char*)(p), (int)(n))
#  define tn_getsockopt(s, l, o, p, n) getsockopt((SOCKET)(s), (l), (o), (char*)(p), (n))
#  define TN_SEND_FLAGS 0
#else
#  include <arpa/inet.h>
#  include <errno.h>
#  include <fcntl.h>
#  include <netdb.h>
#  include <netinet/in.h>
#  include <netinet/tcp.h>
#  include <poll.h>
#  include <signal.h>
#  include <sys/socket.h>
#  include <sys/time.h>
#  include <sys/un.h>
#  include <time.h>
#  include <unistd.h>
#  ifdef __APPLE__
#    include <sys/event.h>
#  elif defined(__linux__)
#    include <sys/epoll.h>
#  endif
typedef int tn_sock_t;
#  define TN_BAD_SOCK (-1)
#  define tn_sock_close(s) close((int)(s))
#  define tn_sock_is_wb() (errno == EAGAIN || errno == EWOULDBLOCK)
#  define tn_sock_is_inprog() (errno == EINPROGRESS || errno == EWOULDBLOCK)
#  define tn_setsockopt(s, l, o, p, n) setsockopt((int)(s), (l), (o), (p), (socklen_t)(n))
#  define tn_getsockopt(s, l, o, p, n) getsockopt((int)(s), (l), (o), (p), (n))
#  define taut_wsa_ensure() ((void)0)
#  ifdef MSG_NOSIGNAL
#    define TN_SEND_FLAGS MSG_NOSIGNAL
#  else
#    define TN_SEND_FLAGS 0
#  endif
#endif

#ifndef TAUT_RT_PURE_TAUT_PAL
#  ifdef TAUT_LLI_MODE
static _Atomic int taut_last_eagain = 0;
#  else
static TAUT_TLS int taut_last_eagain = 0;
#  endif
#  define TAUT_SET_NET_EAGAIN(v) (taut_last_eagain = (v))

static inline const char* taut_net_text_cstr(int64_t s) {
    if (s == 0) return "";
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    return hdr->len > 0 ? (const char*)hdr->fields : "";
}

static inline void tn_sock_tune_stream(tn_sock_t fd) {
#if defined(_WIN32)
    BOOL one = TRUE;
#else
    int one = 1;
#endif
    tn_setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#if !defined(_WIN32) && defined(SO_NOSIGPIPE)
    tn_setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
}

int64_t taut_time_now_ns(void) {
#if defined(_WIN32)
    static LARGE_INTEGER freq = {0};
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER cnt;
    QueryPerformanceCounter(&cnt);
    return (int64_t)((double)cnt.QuadPart * 1e9 / (double)(freq.QuadPart > 0 ? freq.QuadPart : 1));
#elif defined(__APPLE__)
    return (int64_t)clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
#endif
}
int64_t taut_time_now_ms(void) { return taut_time_now_ns() / 1000000LL; }
int64_t taut_net_last_would_block(void) { return taut_last_eagain ? 1 : 0; }
int64_t taut_net_has_reuseport_lb(void) {
#if defined(__linux__) && defined(SO_REUSEPORT)
    return 1;
#else
    return 0;
#endif
}

static int taut_resolve_host_port(const char* host, int port, int allow_v6, int allow_dns, struct sockaddr_storage* ss, socklen_t* slen, int* family) {
    memset(ss, 0, sizeof(*ss));
    struct sockaddr_in* sa4 = (struct sockaddr_in*)ss;
    struct sockaddr_in6* sa6 = (struct sockaddr_in6*)ss;
    if (host[0] == '\0' || strcmp(host, "0.0.0.0") == 0) {
        sa4->sin_family = AF_INET; sa4->sin_port = htons((uint16_t)port); sa4->sin_addr.s_addr = htonl(INADDR_ANY);
        *slen = sizeof(*sa4); *family = AF_INET; return 1;
    }
    if (strcmp(host, "localhost") == 0) {
        sa4->sin_family = AF_INET; sa4->sin_port = htons((uint16_t)port); inet_pton(AF_INET, "127.0.0.1", &sa4->sin_addr);
        *slen = sizeof(*sa4); *family = AF_INET; return 1;
    }
    if (inet_pton(AF_INET, host, &sa4->sin_addr) == 1) {
        sa4->sin_family = AF_INET; sa4->sin_port = htons((uint16_t)port);
        *slen = sizeof(*sa4); *family = AF_INET; return 1;
    }
    if (allow_v6 && inet_pton(AF_INET6, host, &sa6->sin6_addr) == 1) {
        sa6->sin6_family = AF_INET6; sa6->sin6_port = htons((uint16_t)port);
        *slen = sizeof(*sa6); *family = AF_INET6; return 1;
    }
    if (!allow_dns) return 0;
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = allow_v6 ? AF_UNSPEC : AF_INET;
    hints.ai_socktype = SOCK_STREAM;
    TAUT_ENTER_BLOCKING();
    int rc = getaddrinfo(host, NULL, &hints, &res);
    TAUT_EXIT_BLOCKING();
    if (rc != 0 || !res) return 0;
    int found = 0;
    for (struct addrinfo* p = res; p; p = p->ai_next) {
        if (p->ai_family == AF_INET && p->ai_addr) {
            sa4->sin_family = AF_INET; sa4->sin_port = htons((uint16_t)port);
            sa4->sin_addr = ((struct sockaddr_in*)p->ai_addr)->sin_addr;
            *slen = sizeof(*sa4); *family = AF_INET; found = 1; break;
        }
        if (allow_v6 && p->ai_family == AF_INET6 && p->ai_addr) {
            sa6->sin6_family = AF_INET6; sa6->sin6_port = htons((uint16_t)port);
            sa6->sin6_addr = ((struct sockaddr_in6*)p->ai_addr)->sin6_addr;
            *slen = sizeof(*sa6); *family = AF_INET6; found = 1; break;
        }
    }
    freeaddrinfo(res);
    return found;
}

static int taut_parse_ipv4_port(int64_t addr_text, struct sockaddr_in* sa) {
    if (addr_text == 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)addr_text;
    char buf[256];
    size_t n = (size_t)hdr->len;
    if (n >= sizeof(buf)) n = sizeof(buf) - 1;
    memcpy(buf, (const void*)hdr->fields, n);
    buf[n] = '\0';
    char* colon = strrchr(buf, ':');
    if (!colon) return 0;
    *colon = '\0';
    struct sockaddr_storage ss; socklen_t slen = 0; int fam = AF_INET;
    if (!taut_resolve_host_port(buf, atoi(colon + 1), 0, 1, &ss, &slen, &fam)) return 0;
    memcpy(sa, &ss, sizeof(*sa));
    return 1;
}

int64_t taut_net_tcp_listen(int64_t addr_text) {
    taut_wsa_ensure();
    struct sockaddr_in sa;
    if (!taut_parse_ipv4_port(addr_text, &sa)) return -1;
    tn_sock_t fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd == TN_BAD_SOCK) return -1;
#if defined(_WIN32)
    BOOL one = TRUE;
    int backlog = 1024;
#else
    int one = 1;
    int backlog = 4096;
#endif
    tn_setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
#if !defined(_WIN32) && defined(SO_REUSEPORT)
    tn_setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof(one));
#endif
    if (bind(fd, (struct sockaddr*)&sa, sizeof(sa)) != 0 || listen(fd, backlog) != 0) {
        tn_sock_close(fd);
        return -1;
    }
    return (int64_t)fd;
}

static int64_t taut_net_local_port_impl(int64_t fd) {
    if (fd < 0) return -1;
    struct sockaddr_in sa; socklen_t sl = sizeof(sa);
    if (getsockname((tn_sock_t)fd, (struct sockaddr*)&sa, &sl) != 0) return -1;
    return (int64_t)ntohs(sa.sin_port);
}
int64_t taut_net_tcp_local_port(int64_t fd) { return taut_net_local_port_impl(fd); }
int64_t taut_net_udp_local_port(int64_t fd) { return taut_net_local_port_impl(fd); }

int64_t taut_net_tcp_accept(int64_t fd) {
    taut_last_eagain = 0;
    if (fd < 0) return -1;
    TAUT_ENTER_BLOCKING();
    tn_sock_t cfd = accept((tn_sock_t)fd, NULL, NULL);
    TAUT_EXIT_BLOCKING();
    if (cfd == TN_BAD_SOCK) {
        if (tn_sock_is_wb()) taut_last_eagain = 1;
        return -1;
    }
    tn_sock_tune_stream(cfd);
    return (int64_t)cfd;
}

int64_t taut_net_tcp_connect(int64_t addr_text) {
    taut_wsa_ensure();
    struct sockaddr_in sa;
    if (!taut_parse_ipv4_port(addr_text, &sa)) return -1;
    tn_sock_t fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd == TN_BAD_SOCK) return -1;
    TAUT_ENTER_BLOCKING();
    int rc = connect(fd, (struct sockaddr*)&sa, sizeof(sa));
    TAUT_EXIT_BLOCKING();
    if (rc != 0) { tn_sock_close(fd); return -1; }
    tn_sock_tune_stream(fd);
    return (int64_t)fd;
}

int64_t taut_net_set_nonblocking(int64_t fd, int64_t nb) {
    if (fd < 0) return 0;
#if defined(_WIN32)
    u_long mode = nb ? 1ul : 0ul;
    return ioctlsocket((SOCKET)fd, FIONBIO, &mode) == 0 ? 1 : 0;
#else
    int flags = fcntl((int)fd, F_GETFL, 0);
    if (flags < 0) return 0;
    return fcntl((int)fd, F_SETFL, nb ? (flags | O_NONBLOCK) : (flags & ~O_NONBLOCK)) == 0 ? 1 : 0;
#endif
}

int64_t taut_net_set_nodelay(int64_t fd, int64_t nd) {
    if (fd < 0) return 0;
#if defined(_WIN32)
    BOOL val = nd ? TRUE : FALSE;
#else
    int val = nd ? 1 : 0;
#endif
    return tn_setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &val, sizeof(val)) == 0 ? 1 : 0;
}

typedef struct { int64_t rc; int64_t tag; int64_t len; int64_t cap; uint64_t rc_mask; int64_t pad0; } TautImmortalEmptyObj;
static TautImmortalEmptyObj g_taut_empty_text_immortal = { -1, 5, 0, 1, 0, 0 };
static TautImmortalEmptyObj g_taut_empty_bytes_immortal = { -1, 10, 0, 1, 0, 0 };

static int64_t taut_net_recv_obj(int64_t fd, int64_t max_bytes, int64_t tag) {
    taut_last_eagain = 0;
    int64_t empty = (int64_t)(uintptr_t)(tag == 5 ? &g_taut_empty_text_immortal : &g_taut_empty_bytes_immortal);
    if (fd < 0 || max_bytes <= 0) return empty;
    size_t cap = (size_t)(max_bytes > 1048576 ? 1048576 : max_bytes);
    uint8_t stack_buf[8192];
    uint8_t* tmp = cap <= sizeof(stack_buf) ? stack_buf : (uint8_t*)malloc(cap);
    TAUT_ENTER_BLOCKING();
#if defined(_WIN32)
    int n = recv((SOCKET)fd, (char*)tmp, (int)cap, 0);
#else
    ssize_t n = recv((int)fd, tmp, cap, 0);
#endif
    TAUT_EXIT_BLOCKING();
    if (n <= 0) {
        if (n < 0 && tn_sock_is_wb()) taut_last_eagain = 1;
        if (tmp != stack_buf) free(tmp);
        return empty;
    }
    int64_t extra = tag == 5 ? 1 : 0;
    int64_t words = ((int64_t)n + extra + 7) / 8;
    TautObj* obj = taut_rc_alloc_raw(tag, (int64_t)n, words < 1 ? 1 : words);
    memcpy(obj->fields, tmp, (size_t)n);
    if (extra) ((char*)obj->fields)[n] = '\0';
    if (tmp != stack_buf) free(tmp);
    return (int64_t)(uintptr_t)obj;
}
int64_t taut_net_read(int64_t fd, int64_t max_bytes)      { return taut_net_recv_obj(fd, max_bytes, 10); }
int64_t taut_net_read_text(int64_t fd, int64_t max_bytes) { return taut_net_recv_obj(fd, max_bytes, 5); }

static int64_t taut_net_send_buf(int64_t fd, const uint8_t* p, size_t rem, int64_t wb_err) {
    size_t total = 0;
    while (rem > 0) {
#if defined(_WIN32)
        int chunk = rem > 0x7FFFFFFFu ? 0x7FFFFFFF : (int)rem;
        int n = send((SOCKET)fd, (const char*)(p + total), chunk, 0);
#else
        ssize_t n = send((int)fd, p + total, rem, TN_SEND_FLAGS);
        if (n < 0 && errno == EINTR) continue;
#endif
        if (n < 0) {
            if (tn_sock_is_wb()) { taut_last_eagain = 1; return total > 0 ? (int64_t)total : wb_err; }
            return total > 0 ? (int64_t)total : -1;
        }
        if (n == 0) break;
        total += (size_t)n; rem -= (size_t)n;
    }
    return (int64_t)total;
}

int64_t taut_net_write(int64_t fd, int64_t bytes_obj) {
    taut_last_eagain = 0;
    if (fd < 0 || bytes_obj == 0) return -1;
    TautObj* hdr = (TautObj*)(uintptr_t)bytes_obj;
    return hdr->len <= 0 ? 0 : taut_net_send_buf(fd, (const uint8_t*)hdr->fields, (size_t)hdr->len, -1);
}
int64_t taut_net_write_text(int64_t fd, int64_t text_obj) { return taut_net_write(fd, text_obj); }

int64_t taut_net_read_ptr(int64_t fd, uint8_t* dst, int64_t max_bytes) {
    taut_last_eagain = 0;
    if (fd < 0 || max_bytes < 0) return -1;
    if (max_bytes == 0) return 0;
    if (!dst) return -1;
    size_t cap = (size_t)(max_bytes > 1048576 ? 1048576 : max_bytes);
    TAUT_ENTER_BLOCKING();
#if defined(_WIN32)
    int n = recv((SOCKET)fd, (char*)dst, (int)cap, 0);
#else
    ssize_t n;
    do { n = recv((int)fd, dst, cap, 0); } while (n < 0 && errno == EINTR);
#endif
    TAUT_EXIT_BLOCKING();
    if (n < 0) {
        if (tn_sock_is_wb()) { taut_last_eagain = 1; return -2; }
        return -1;
    }
    return (int64_t)n;
}

int64_t taut_net_write_ptr(int64_t fd, const uint8_t* src, int64_t count) {
    taut_last_eagain = 0;
    if (fd < 0 || count < 0) return -1;
    if (count == 0) return 0;
    return src ? taut_net_send_buf(fd, src, (size_t)count, -2) : -1;
}

int64_t taut_net_close(int64_t fd) { if (fd >= 0) tn_sock_close(fd); return 0; }

static TAUT_TLS char taut_last_udp_peer[128] = "";

int64_t taut_net_udp_bind(int64_t addr_text) {
    taut_wsa_ensure();
    struct sockaddr_in sa;
    if (!taut_parse_ipv4_port(addr_text, &sa)) return -1;
    tn_sock_t fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd == TN_BAD_SOCK) return -1;
#if defined(_WIN32)
    BOOL opt = TRUE;
#else
    int opt = 1;
#endif
    tn_setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));
    if (bind(fd, (struct sockaddr*)&sa, sizeof(sa)) != 0) { tn_sock_close(fd); return -1; }
    return (int64_t)fd;
}

int64_t taut_net_udp_send_to(int64_t fd, int64_t bytes_obj, int64_t addr_text) {
    if (fd < 0 || bytes_obj == 0) return -1;
    struct sockaddr_in sa;
    if (!taut_parse_ipv4_port(addr_text, &sa)) return -1;
    TautObj* hdr = (TautObj*)(uintptr_t)bytes_obj;
#if defined(_WIN32)
    return (int64_t)sendto((SOCKET)fd, (const char*)hdr->fields, (int)hdr->len, 0, (struct sockaddr*)&sa, sizeof(sa));
#else
    return (int64_t)sendto((int)fd, (const char*)hdr->fields, (size_t)hdr->len, 0, (struct sockaddr*)&sa, sizeof(sa));
#endif
}

int64_t taut_net_udp_recv_from(int64_t fd, int64_t max_bytes) {
    TAUT_SET_NET_EAGAIN(0);
    taut_last_udp_peer[0] = '\0';
    if (fd < 0 || max_bytes <= 0) return taut_bytes_new(0);
    size_t cap = (size_t)(max_bytes > 65536 ? 65536 : max_bytes);
    uint8_t stack_buf[4096];
    uint8_t* tmp = cap <= sizeof(stack_buf) ? stack_buf : (uint8_t*)malloc(cap);
    if (!tmp) return taut_bytes_new(0);
    struct sockaddr_in peer; socklen_t plen = sizeof(peer);
    TAUT_ENTER_BLOCKING();
#if defined(_WIN32)
    int n = recvfrom((SOCKET)fd, (char*)tmp, (int)cap, 0, (struct sockaddr*)&peer, &plen);
#else
    ssize_t n = recvfrom((int)fd, (char*)tmp, cap, 0, (struct sockaddr*)&peer, &plen);
#endif
    TAUT_EXIT_BLOCKING();
    if (n < 0) {
        if (tn_sock_is_wb()) TAUT_SET_NET_EAGAIN(1);
        if (tmp != stack_buf) free(tmp);
        return taut_bytes_new(0);
    }
    char ipbuf[64] = "";
    inet_ntop(AF_INET, &peer.sin_addr, ipbuf, sizeof(ipbuf));
    snprintf(taut_last_udp_peer, sizeof(taut_last_udp_peer), "%s:%u", ipbuf, (unsigned)ntohs(peer.sin_port));
    int64_t words = ((int64_t)n + 7) / 8;
    TautObj* obj = taut_rc_alloc_raw(10, (int64_t)n, words < 1 ? 1 : words);
    if (n > 0) memcpy(obj->fields, tmp, (size_t)n);
    if (tmp != stack_buf) free(tmp);
    return (int64_t)(uintptr_t)obj;
}

int64_t taut_net_udp_last_peer(void) {
    return taut_text_new((int64_t)(uintptr_t)taut_last_udp_peer, (int64_t)strlen(taut_last_udp_peer));
}

int64_t taut_net_dns_lookup(int64_t host_text) {
    taut_wsa_ensure();
    const char* host = taut_net_text_cstr(host_text);
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC; hints.ai_socktype = SOCK_STREAM;
    char ips[64][INET6_ADDRSTRLEN];
    int count = 0, gai_rc = -1;
    if (host[0] != '\0') {
        TAUT_ENTER_BLOCKING();
        gai_rc = getaddrinfo(host, NULL, &hints, &res);
        TAUT_EXIT_BLOCKING();
    }
    if (gai_rc == 0 && res) {
        for (struct addrinfo* p = res; p && count < 64; p = p->ai_next) {
            char ipbuf[INET6_ADDRSTRLEN] = "";
            if (p->ai_family == AF_INET) inet_ntop(AF_INET, &((struct sockaddr_in*)p->ai_addr)->sin_addr, ipbuf, sizeof(ipbuf));
            else if (p->ai_family == AF_INET6) inet_ntop(AF_INET6, &((struct sockaddr_in6*)p->ai_addr)->sin6_addr, ipbuf, sizeof(ipbuf));
            else continue;
            int dup = 0;
            for (int k = 0; k < count; k++) if (strcmp(ips[k], ipbuf) == 0) { dup = 1; break; }
            if (!dup) { memcpy(ips[count], ipbuf, sizeof(ipbuf)); count++; }
        }
        freeaddrinfo(res);
    }
    TautObj* list = taut_rc_alloc_raw(4, (int64_t)count, (int64_t)(count > 0 ? count : 1));
    list->rc_mask = UINT64_MAX;
    for (int i = 0; i < count; i++) list->fields[i] = taut_text_new((int64_t)(uintptr_t)ips[i], (int64_t)strlen(ips[i]));
    return (int64_t)(uintptr_t)list;
}

int64_t taut_net_tcp_connect_nb(int64_t ip_text, int64_t port) {
    taut_wsa_ensure();
    TAUT_SET_NET_EAGAIN(0);
    if (ip_text == 0 || port <= 0 || port > 65535) return -1;
    struct sockaddr_storage ss; socklen_t slen = 0; int family = AF_INET;
    if (!taut_resolve_host_port(taut_net_text_cstr(ip_text), (int)port, 1, 0, &ss, &slen, &family)) return -1;
    tn_sock_t fd = socket(family, SOCK_STREAM, 0);
    if (fd == TN_BAD_SOCK) return -1;
    taut_net_set_nonblocking((int64_t)fd, 1);
    tn_sock_tune_stream(fd);
    if (connect(fd, (struct sockaddr*)&ss, slen) != 0) {
        if (tn_sock_is_inprog()) { TAUT_SET_NET_EAGAIN(1); return (int64_t)fd; }
        tn_sock_close(fd);
        return -1;
    }
    return (int64_t)fd;
}

int64_t taut_net_socket_error(int64_t fd) {
    if (fd < 0) return -1;
    int err = 0; socklen_t len = sizeof(err);
    return tn_getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &len) == 0 ? (int64_t)err : -1;
}

int64_t taut_net_set_timeout(int64_t fd, int64_t recv_ms, int64_t send_ms) {
    if (fd < 0) return 0;
    int ok = 1;
    int opts[2] = { SO_RCVTIMEO, SO_SNDTIMEO };
    int64_t vals[2] = { recv_ms, send_ms };
    for (int i = 0; i < 2; i++) {
        if (vals[i] < 0) continue;
#if defined(_WIN32)
        DWORD ms = (DWORD)(vals[i] > 0x7FFFFFFFLL ? 0x7FFFFFFFLL : vals[i]);
        if (tn_setsockopt(fd, SOL_SOCKET, opts[i], &ms, sizeof(ms)) != 0) ok = 0;
#else
        struct timeval tv = { (time_t)(vals[i] / 1000), (suseconds_t)((vals[i] % 1000) * 1000) };
        if (tn_setsockopt(fd, SOL_SOCKET, opts[i], &tv, sizeof(tv)) != 0) ok = 0;
#endif
    }
    return ok;
}

int64_t taut_net_set_reuseport(int64_t fd, int64_t on) {
#if !defined(_WIN32) && defined(SO_REUSEPORT)
    if (fd < 0) return 0;
    int val = on ? 1 : 0;
    return tn_setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &val, sizeof(val)) == 0 ? 1 : 0;
#else
    (void)fd; (void)on; return 0;
#endif
}

int64_t taut_net_ignore_sigpipe(void) {
#if defined(_WIN32)
    return 0;
#else
    return signal(SIGPIPE, SIG_IGN) == SIG_ERR ? -1 : 0;
#endif
}

static int64_t taut_net_poll_fd_c(int64_t fd, int want_write, int64_t timeout_ms) {
    if (fd < 0) return -1;
    int64_t eff_ms = timeout_ms > 2147483647LL ? 2147483647LL : timeout_ms;
#if defined(_WIN32)
    WSAPOLLFD pfd = { (SOCKET)fd, (SHORT)(want_write ? POLLWRNORM : POLLRDNORM), 0 };
    TAUT_ENTER_BLOCKING();
    int rc = WSAPoll(&pfd, 1, eff_ms < 0 ? -1 : (int)eff_ms);
    TAUT_EXIT_BLOCKING();
    if (rc <= 0) return rc;
    if (pfd.revents & POLLNVAL) return -1;
    if (want_write) return (pfd.revents & (POLLWRNORM | POLLERR | POLLHUP)) ? 1 : 0;
    return (pfd.revents & (POLLRDNORM | POLLHUP)) ? 1 : ((pfd.revents & POLLERR) ? -1 : 0);
#else
    int64_t deadline_ns = eff_ms > 0 ? (taut_time_now_ns() + eff_ms * 1000000LL) : 0;
    for (;;) {
        int wait_ms = eff_ms < 0 ? -1 : (int)eff_ms;
        if (eff_ms > 0) {
            int64_t rem_ns = deadline_ns - taut_time_now_ns();
            if (rem_ns <= 0) return 0;
            int64_t rem_ms = (rem_ns + 999999LL) / 1000000LL;
            wait_ms = (int)(rem_ms > 2147483647LL ? 2147483647LL : rem_ms);
        }
        struct pollfd pfd = { (int)fd, (short)(want_write ? POLLOUT : POLLIN), 0 };
        TAUT_ENTER_BLOCKING();
        int rc = poll(&pfd, 1, wait_ms);
        TAUT_EXIT_BLOCKING();
        if (rc < 0) { if (errno == EINTR) continue; return -1; }
        if (rc == 0) return 0;
        if (pfd.revents & POLLNVAL) return -1;
        if (want_write) return (pfd.revents & (POLLOUT | POLLERR | POLLHUP)) ? 1 : 0;
        return (pfd.revents & (POLLIN | POLLHUP)) ? 1 : ((pfd.revents & POLLERR) ? -1 : 0);
    }
#endif
}

int64_t taut_net_poll_readable(int64_t fd, int64_t timeout_ms) { return taut_net_poll_fd_c(fd, 0, timeout_ms); }

int64_t taut_net_tcp_connect_timeout(const uint8_t* host_ptr, int64_t host_len, int64_t port, int64_t timeout_ms) {
    taut_wsa_ensure();
    if (!host_ptr || host_len <= 0 || host_len >= 256 || port <= 0 || port > 65535) return -1;
    char host_buf[256];
    memcpy(host_buf, host_ptr, (size_t)host_len);
    host_buf[host_len] = '\0';
    struct sockaddr_storage ss; socklen_t slen = 0; int family = AF_INET;
    if (!taut_resolve_host_port(host_buf, (int)port, 1, 1, &ss, &slen, &family)) return -1;
    tn_sock_t fd = socket(family, SOCK_STREAM, 0);
    if (fd == TN_BAD_SOCK) return -1;
    if (!taut_net_set_nonblocking((int64_t)fd, 1)) { tn_sock_close(fd); return -1; }
    tn_sock_tune_stream(fd);
    int rc = connect(fd, (struct sockaddr*)&ss, slen);
    if (rc != 0) {
        if (!tn_sock_is_inprog() || taut_net_poll_fd_c((int64_t)fd, 1, timeout_ms) <= 0 || taut_net_socket_error((int64_t)fd) != 0) {
            tn_sock_close(fd);
            return -1;
        }
    }
    taut_net_set_nonblocking((int64_t)fd, 0);
    return (int64_t)fd;
}
#else
extern int64_t taut_net_dns_lookup(int64_t host_text);
#endif /* !TAUT_RT_PURE_TAUT_PAL */

#if (defined(TAUT_SYNC_INCLUDED) || defined(TAUT_INCLUDE_SYNC) || defined(TAUT_USE_SYNC)) && !defined(TAUT_RT_PURE_TAUT_SYNC)
static int64_t taut_dns_async_trampoline(int64_t host_text) {
    int64_t list = taut_net_dns_lookup(host_text);
    if (list != 0) {
        taut_rc_mark_shared(list);
        TautObj* lo = (TautObj*)(uintptr_t)list;
        for (int64_t i = 0; i < lo->len; i++) if (lo->fields[i] != 0) taut_rc_mark_shared(lo->fields[i]);
    }
    if (host_text != 0) taut_rc_dec(host_text);
    return list;
}
int64_t taut_net_dns_async_start(int64_t host_text) {
    if (host_text != 0) { taut_rc_mark_shared(host_text); taut_rc_inc(host_text); }
    return taut_sched_submit_blocking(&taut_dns_async_trampoline, host_text);
}
int64_t taut_net_dns_async_take(int64_t req_ptr) { return taut_sched_blocking_take(req_ptr); }
#endif

#ifndef TAUT_RT_PURE_TAUT_PAL
static int64_t taut_net_unix_open(int64_t path_text, int is_listen) {
#if !defined(_WIN32)
    if (path_text == 0) return -1;
    TautObj* hdr = (TautObj*)(uintptr_t)path_text;
    struct sockaddr_un su; memset(&su, 0, sizeof(su));
    su.sun_family = AF_UNIX;
    size_t max_n = sizeof(su.sun_path) - 1, n = (size_t)(hdr->len < (int64_t)max_n ? hdr->len : (int64_t)max_n);
    memcpy(su.sun_path, hdr->fields, n); su.sun_path[n] = '\0';
    if (is_listen) unlink(su.sun_path);
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    int err = is_listen ? (bind(fd, (struct sockaddr*)&su, sizeof(su)) != 0 || listen(fd, 64) != 0)
                        : (connect(fd, (struct sockaddr*)&su, sizeof(su)) != 0);
    if (err) { close(fd); return -1; }
    return (int64_t)fd;
#else
    (void)path_text; (void)is_listen; return -1;
#endif
}
int64_t taut_net_unix_listen(int64_t path_text)  { return taut_net_unix_open(path_text, 1); }
int64_t taut_net_unix_connect(int64_t path_text) { return taut_net_unix_open(path_text, 0); }
int64_t taut_net_unix_accept(int64_t fd) {
#if !defined(_WIN32)
    taut_last_eagain = 0;
    if (fd < 0) return -1;
    int cfd = accept((int)fd, NULL, NULL);
    if (cfd < 0 && tn_sock_is_wb()) taut_last_eagain = 1;
    return (int64_t)cfd;
#else
    (void)fd; return -1;
#endif
}

int64_t taut_time_unix_secs(void) { return (int64_t)time(NULL); }
int64_t taut_time_local_offset_secs(void) {
#if defined(_WIN32)
    TIME_ZONE_INFORMATION tzi;
    DWORD mode = GetTimeZoneInformation(&tzi);
    return -(int64_t)((mode == TIME_ZONE_ID_DAYLIGHT) ? (tzi.Bias + tzi.DaylightBias) : (tzi.Bias + tzi.StandardBias)) * 60LL;
#else
    time_t now = time(NULL); struct tm lt;
    return localtime_r(&now, &lt) ? (int64_t)lt.tm_gmtoff : 0;
#endif
}

/* Cross-OS Event Reactor (macOS kqueue / Linux epoll / Windows WSAPoll) */
#if defined(_WIN32)
#define TN_WIN_REACTOR_MAX 1024
typedef struct { WSAPOLLFD pfds[TN_WIN_REACTOR_MAX]; int64_t tokens[TN_WIN_REACTOR_MAX]; int count; } TnWinReactor;
#endif

int64_t taut_reactor_new(void) {
#ifdef __APPLE__
    return (int64_t)kqueue();
#elif defined(__linux__)
    return (int64_t)epoll_create1(EPOLL_CLOEXEC);
#elif defined(_WIN32)
    taut_wsa_ensure();
    return (int64_t)(uintptr_t)calloc(1, sizeof(TnWinReactor));
#else
    return -1;
#endif
}

int64_t taut_reactor_add(int64_t rfd, int64_t fd, int64_t mask, int64_t token) {
    if (rfd < 0 || fd < 0) return 0;
#ifdef __APPLE__
    struct kevent ch[2], out_ev[2];
    EV_SET(&ch[0], (uintptr_t)fd, EVFILT_READ,  (mask & 1) ? (EV_ADD | EV_ENABLE | EV_RECEIPT) : (EV_DELETE | EV_RECEIPT), 0, 0, (mask & 1) ? (void*)(uintptr_t)token : NULL);
    EV_SET(&ch[1], (uintptr_t)fd, EVFILT_WRITE, (mask & 2) ? (EV_ADD | EV_ENABLE | EV_RECEIPT) : (EV_DELETE | EV_RECEIPT), 0, 0, (mask & 2) ? (void*)(uintptr_t)token : NULL);
    int r = kevent((int)rfd, ch, 2, out_ev, 2, NULL);
    if (r < 0) return 0;
    for (int i = 0; i < r; i++) {
        if ((out_ev[i].flags & EV_ERROR) && out_ev[i].data != 0) {
            if (!(out_ev[i].data == ENOENT && ((out_ev[i].filter == EVFILT_READ && !(mask & 1)) || (out_ev[i].filter == EVFILT_WRITE && !(mask & 2))))) return 0;
        }
    }
    return 1;
#elif defined(__linux__)
    struct epoll_event ev;
    ev.events = ((mask & 1) ? (EPOLLIN | EPOLLRDHUP) : 0) | ((mask & 2) ? EPOLLOUT : 0);
    ev.data.u64 = (uint64_t)token;
    if (epoll_ctl((int)rfd, EPOLL_CTL_ADD, (int)fd, &ev) == 0) return 1;
    return (errno == EEXIST && epoll_ctl((int)rfd, EPOLL_CTL_MOD, (int)fd, &ev) == 0) ? 1 : 0;
#elif defined(_WIN32)
    TnWinReactor* wr = (TnWinReactor*)(uintptr_t)rfd;
    if (!wr || wr->count >= TN_WIN_REACTOR_MAX) return 0;
    SHORT ev = ((mask & 1) ? POLLRDNORM : 0) | ((mask & 2) ? POLLWRNORM : 0);
    for (int i = 0; i < wr->count; i++) {
        if (wr->pfds[i].fd == (SOCKET)fd) { wr->pfds[i].events = ev; wr->tokens[i] = token; return 1; }
    }
    wr->pfds[wr->count].fd = (SOCKET)fd; wr->pfds[wr->count].events = ev; wr->pfds[wr->count].revents = 0;
    wr->tokens[wr->count++] = token;
    return 1;
#else
    (void)mask; (void)token; return 0;
#endif
}

int64_t taut_reactor_del(int64_t rfd, int64_t fd) {
    if (rfd < 0 || fd < 0) return 0;
#ifdef __APPLE__
    struct kevent ch[2];
    EV_SET(&ch[0], (uintptr_t)fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
    EV_SET(&ch[1], (uintptr_t)fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
    kevent((int)rfd, ch, 2, NULL, 0, NULL);
    return 1;
#elif defined(__linux__)
    epoll_ctl((int)rfd, EPOLL_CTL_DEL, (int)fd, NULL);
    return 1;
#elif defined(_WIN32)
    TnWinReactor* wr = (TnWinReactor*)(uintptr_t)rfd;
    if (!wr) return 0;
    for (int i = 0; i < wr->count; i++) {
        if (wr->pfds[i].fd == (SOCKET)fd) {
            wr->count--;
            if (i < wr->count) { wr->pfds[i] = wr->pfds[wr->count]; wr->tokens[i] = wr->tokens[wr->count]; }
            break;
        }
    }
    return 1;
#else
    return 0;
#endif
}

int64_t taut_reactor_wait(int64_t rfd, int64_t timeout_ms, int64_t max_events) {
    if (rfd < 0) return (int64_t)(uintptr_t)taut_rc_alloc_raw(4, 0, 1);
    int cap = (int)(max_events < 1 ? 1 : (max_events > 1024 ? 1024 : max_events));
#ifdef __APPLE__
    struct kevent evs[1024];
    int64_t deadline_ns = timeout_ms > 0 ? (taut_time_now_ns() + timeout_ms * 1000000LL) : 0;
    int n = 0;
    for (;;) {
        struct timespec ts = { 0, 0 }, *tsp = NULL;
        if (timeout_ms == 0) tsp = &ts;
        else if (timeout_ms > 0) {
            int64_t rem_ns = deadline_ns - taut_time_now_ns();
            if (rem_ns <= 0) { n = 0; break; }
            ts.tv_sec = (time_t)(rem_ns / 1000000000LL); ts.tv_nsec = (long)(rem_ns % 1000000000LL); tsp = &ts;
        }
        n = kevent((int)rfd, NULL, 0, evs, cap, tsp);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) n = 0;
        break;
    }
    TautObj* list = taut_rc_alloc_raw(4, (int64_t)n, (int64_t)(n > 0 ? n : 1));
    for (int i = 0; i < n; i++) {
        int64_t rev = (evs[i].filter == EVFILT_READ ? 1 : 0) | (evs[i].filter == EVFILT_WRITE ? 2 : 0) | ((evs[i].flags & (EV_EOF | EV_ERROR)) ? 4 : 0);
        list->fields[i] = ((int64_t)(uintptr_t)evs[i].udata << 8) | rev;
    }
    return (int64_t)(uintptr_t)list;
#elif defined(__linux__)
    struct epoll_event evs[1024];
    int64_t deadline_ns = timeout_ms > 0 ? (taut_time_now_ns() + timeout_ms * 1000000LL) : 0;
    int n = 0;
    for (;;) {
        int wait_ms = (int)timeout_ms;
        if (timeout_ms > 0) {
            int64_t rem_ns = deadline_ns - taut_time_now_ns();
            if (rem_ns <= 0) { n = 0; break; }
            wait_ms = (int)((rem_ns + 999999LL) / 1000000LL);
        }
        n = epoll_wait((int)rfd, evs, cap, wait_ms);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) n = 0;
        break;
    }
    TautObj* list = taut_rc_alloc_raw(4, (int64_t)n, (int64_t)(n > 0 ? n : 1));
    for (int i = 0; i < n; i++) {
        int64_t rev = ((evs[i].events & EPOLLIN) ? 1 : 0) | ((evs[i].events & EPOLLOUT) ? 2 : 0) | ((evs[i].events & (EPOLLHUP | EPOLLERR)) ? 4 : 0);
        list->fields[i] = ((int64_t)evs[i].data.u64 << 8) | rev;
    }
    return (int64_t)(uintptr_t)list;
#elif defined(_WIN32)
    TnWinReactor* wr = (TnWinReactor*)(uintptr_t)rfd;
    if (!wr || wr->count <= 0) {
        if (timeout_ms > 0) Sleep((DWORD)timeout_ms);
        return (int64_t)(uintptr_t)taut_rc_alloc_raw(4, 0, 1);
    }
    if (WSAPoll(wr->pfds, (ULONG)wr->count, (INT)timeout_ms) <= 0) return (int64_t)(uintptr_t)taut_rc_alloc_raw(4, 0, 1);
    int64_t out_buf[1024]; int n = 0;
    for (int i = 0; i < wr->count && n < cap; i++) {
        SHORT re = wr->pfds[i].revents;
        if (!re) continue;
        int64_t rev = ((re & (POLLRDNORM | POLLIN)) ? 1 : 0) | ((re & (POLLWRNORM | POLLOUT)) ? 2 : 0) | ((re & (POLLHUP | POLLERR | POLLNVAL)) ? 4 : 0);
        out_buf[n++] = (wr->tokens[i] << 8) | rev;
    }
    TautObj* list = taut_rc_alloc_raw(4, (int64_t)n, (int64_t)(n > 0 ? n : 1));
    for (int i = 0; i < n; i++) list->fields[i] = out_buf[i];
    return (int64_t)(uintptr_t)list;
#else
    (void)rfd; (void)timeout_ms; (void)cap;
    return (int64_t)(uintptr_t)taut_rc_alloc_raw(4, 0, 1);
#endif
}

int64_t taut_reactor_close(int64_t rfd) {
#if defined(_WIN32)
    if (rfd > 0) free((TnWinReactor*)(uintptr_t)rfd);
#else
    if (rfd >= 0) close((int)rfd);
#endif
    return 0;
}
#endif /* !TAUT_RT_PURE_TAUT_PAL */
#endif /* TAUT_NET_INCLUDED */
