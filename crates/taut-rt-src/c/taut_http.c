/* ===== Taut Unified Cross-OS Native HTTP / HTTPS Streaming Runtime (C11, Zero-libcurl) =====
 * Hosted 64-bit AOT/Kova uses Pure-Taut `packages/taut-rt/http_pal.taut` (`TAUT_RT_PURE_TAUT_PAL`).
 * Cranelift JIT, 32-bit hosted AOT, and `TAUT_RT_LEGACY_C_PAL=1` use this compact `curl` CLI
 * popen streaming fallback (identical behavior across macOS, Linux, and Windows; zero libcurl-dev).
 */
#ifndef TAUT_RT_PURE_TAUT_PAL
#ifndef TAUT_HTTP_INCLUDED
#define TAUT_HTTP_INCLUDED 1

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <unistd.h>
#endif

static inline const char* taut_http_text_cstr(int64_t s) {
    if (s == 0) return "";
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    return hdr->len > 0 ? (const char*)hdr->fields : "";
}

static char* taut_http_dup_cstr(const char* s) {
    if (!s) return NULL;
    size_t n = strlen(s);
    char* out = (char*)malloc(n + 1);
    if (!out) return NULL;
    memcpy(out, s, n + 1);
    return out;
}

typedef struct {
    FILE* pipe;
    int eof;
    char* err;
    char* body_file;
} TautHttpStream;

int64_t taut_sys_http_open(int64_t method, int64_t url, int64_t headers, int64_t body) {
    TautHttpStream* st = (TautHttpStream*)calloc(1, sizeof(TautHttpStream));
    if (!st) return 0;
    const char* m = taut_http_text_cstr(method);
    const char* u = taut_http_text_cstr(url);
    const char* h = taut_http_text_cstr(headers);
    size_t cmd_cap = strlen(u) + strlen(h) + 512;
    char cmd_stack[1024];
    char* cmd = cmd_cap <= sizeof(cmd_stack) ? cmd_stack : (char*)malloc(cmd_cap);
    if (!cmd) {
        st->err = taut_http_dup_cstr("out of memory");
        st->eof = 1;
        return (int64_t)(uintptr_t)st;
    }
#if defined(_WIN32)
    const char* curl_bin = "curl.exe";
#else
    const char* curl_bin = "curl";
#endif
    size_t pos = (size_t)snprintf(cmd, cmd_cap, "%s -sS -N -L --max-time 300 -X \"%s\"", curl_bin, m[0] ? m : "POST");
    for (const char* p = h; p && *p; ) {
        const char* nl = strchr(p, '\n');
        size_t l = nl ? (size_t)(nl - p) : strlen(p);
        while (l > 0 && (p[l - 1] == '\r' || p[l - 1] == ' ')) l--;
        if (l > 0 && memchr(p, ':', l) && pos + l + 16 < cmd_cap) {
            pos += (size_t)snprintf(cmd + pos, cmd_cap - pos, " -H \"%.*s\"", (int)l, p);
        }
        if (!nl) break;
        p = nl + 1;
    }
    if (body != 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)body;
        size_t blen = hdr->len > 0 ? (size_t)hdr->len : 0;
        if (blen > 0) {
#if defined(_WIN32)
            char tmp_path[MAX_PATH], tmp_dir[MAX_PATH];
            FILE* bf = (GetTempPathA(MAX_PATH, tmp_dir) > 0 && GetTempFileNameA(tmp_dir, "tht", 0, tmp_path) > 0)
                ? fopen(tmp_path, "wb") : NULL;
#else
            char tmp_path[] = "/tmp/taut_http_XXXXXX";
            int fd = mkstemp(tmp_path);
            FILE* bf = fd >= 0 ? fdopen(fd, "wb") : NULL;
            if (fd >= 0 && !bf) { close(fd); remove(tmp_path); }
#endif
            if (bf) {
                fwrite((const void*)hdr->fields, 1, blen, bf);
                fclose(bf);
                st->body_file = taut_http_dup_cstr(tmp_path);
                pos += (size_t)snprintf(cmd + pos, cmd_cap - pos, " --data-binary \"@%s\"", tmp_path);
            }
        }
    }
    snprintf(cmd + pos, cmd_cap - pos, " \"%s\"", u ? u : "");
#if defined(_WIN32)
    st->pipe = _popen(cmd, "rb");
#else
    st->pipe = popen(cmd, "r");
#endif
    if (!st->pipe) {
        st->err = taut_http_dup_cstr("failed to invoke curl");
        st->eof = 1;
    }
    if (cmd != cmd_stack) free(cmd);
    return (int64_t)(uintptr_t)st;
}

int64_t taut_sys_http_sse_open(int64_t url, int64_t bearer, int64_t body) {
    const char* b = taut_http_text_cstr(bearer);
    size_t bl = strlen(b), hl = bl + 128;
    char h_stack[512];
    char* h = hl <= sizeof(h_stack) ? h_stack : (char*)malloc(hl);
    if (bl > 0) snprintf(h, hl, "Content-Type: application/json\nAccept: text/event-stream\nAuthorization: Bearer %s\n", b);
    else snprintf(h, hl, "Content-Type: application/json\nAccept: text/event-stream\n");
    int64_t m = taut_text_new((int64_t)(uintptr_t)"POST", 4);
    int64_t hs = taut_text_new((int64_t)(uintptr_t)h, (int64_t)strlen(h));
    if (h != h_stack) free(h);
    int64_t res = taut_sys_http_open(m, url, hs, body);
    taut_rc_dec(m);
    taut_rc_dec(hs);
    return res;
}

int64_t taut_sys_http_sse_next_line(int64_t handle) {
    if (handle == 0) return taut_text_new(0, 0);
    TautHttpStream* st = (TautHttpStream*)(uintptr_t)handle;
    if (!st->pipe || st->eof) return taut_text_new(0, 0);
    size_t cap = 1024, len = 0;
    char* buf = (char*)malloc(cap);
    if (!buf) { st->eof = 1; return taut_text_new(0, 0); }
    int ch;
    while ((ch = fgetc(st->pipe)) != EOF && ch != '\n') {
        if (len + 1 >= cap) { cap *= 2; buf = (char*)realloc(buf, cap); }
        buf[len++] = (char)ch;
    }
    if (ch == EOF && len == 0) { st->eof = 1; free(buf); return taut_text_new(0, 0); }
    if (len > 0 && buf[len - 1] == '\r') len--;
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf);
    return res;
}

int64_t taut_sys_http_sse_eof(int64_t handle) {
    return handle == 0 ? 1 : (((TautHttpStream*)(uintptr_t)handle)->eof ? 1 : 0);
}

int64_t taut_sys_http_sse_error(int64_t handle) {
    if (handle == 0) return taut_text_new(0, 0);
    TautHttpStream* st = (TautHttpStream*)(uintptr_t)handle;
    return st->err ? taut_text_new((int64_t)(uintptr_t)st->err, (int64_t)strlen(st->err)) : taut_text_new(0, 0);
}

int64_t taut_sys_http_sse_close(int64_t handle) {
    if (handle == 0) return 0;
    TautHttpStream* st = (TautHttpStream*)(uintptr_t)handle;
#if defined(_WIN32)
    if (st->pipe) _pclose(st->pipe);
#else
    if (st->pipe) pclose(st->pipe);
#endif
    if (st->body_file) { remove(st->body_file); free(st->body_file); }
    free(st->err);
    free(st);
    return 0;
}
#endif /* TAUT_HTTP_INCLUDED */
#endif /* !TAUT_RT_PURE_TAUT_PAL */
