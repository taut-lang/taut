/* Single-source C11 HTTP/SSE streaming transport (`taut-rt-src/c/taut_http.c`)
 * Shared bit-for-bit between Cranelift JIT (`taut-rt`) and Legacy C11 LLVM AOT.
 * Hosted Pure-Taut AOT (`-DTAUT_RT_PURE_TAUT_PAL`) links pure-Taut `packages/taut-rt/http_pal.taut`
 * directly (`0` active hosted C11 LOC!). */

#ifndef TAUT_RT_PURE_TAUT_PAL

static inline const char* taut_http_text_cstr(int64_t s) {
    if (s == 0) return "";
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    if (hdr->len <= 0) return "";
    return (const char*)hdr->fields;
}

static char* taut_http_cstr_copy(int64_t s) {
    if (s == 0) {
        char* empty = (char*)malloc(1);
        if (empty) empty[0] = '\0';
        return empty;
    }
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    size_t n = hdr->len > 0 ? (size_t)hdr->len : 0;
    char* out = (char*)malloc(n + 1);
    if (!out) return NULL;
    if (n > 0) memcpy(out, (const void*)hdr->fields, n);
    out[n] = '\0';
    return out;
}

static char* taut_http_dup_cstr(const char* src) {
    size_t n = src ? strlen(src) : 0;
    char* out = (char*)malloc(n + 1);
    if (!out) return NULL;
    if (n > 0) memcpy(out, src, n);
    out[n] = '\0';
    return out;
}

#if !defined(_WIN32) && !defined(TAUT_HTTP_NO_LIBCURL)
#  if defined(__has_include)
#    if !__has_include(<curl/curl.h>)
#      define TAUT_HTTP_NO_LIBCURL 1
#    endif
#  endif
#endif

#if !defined(_WIN32) && !defined(TAUT_HTTP_NO_LIBCURL)
#include <curl/curl.h>
#include <pthread.h>

typedef struct HttpLineNode {
    char* data;
    size_t len;
    struct HttpLineNode* next;
} HttpLineNode;

typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    HttpLineNode* head;
    HttpLineNode* tail;
    int done;
    int eof;
    int closed;
    char* err;
    char* method;
    char* url;
    char* headers;
    char* body;
    size_t body_len;
    char* line_buf;
    size_t line_len;
    size_t line_cap;
    char err_preview[4096];
    size_t err_preview_len;
    pthread_t th;
} TautHttpStream;

static void http_push_line(TautHttpStream* st, const char* data, size_t len) {
    HttpLineNode* node = (HttpLineNode*)malloc(sizeof(HttpLineNode));
    if (!node) return;
    node->data = (char*)malloc(len + 1);
    if (!node->data) {
        free(node);
        return;
    }
    if (len > 0) memcpy(node->data, data, len);
    node->data[len] = '\0';
    node->len = len;
    node->next = NULL;
    pthread_mutex_lock(&st->mu);
    if (!st->closed) {
        if (st->tail) st->tail->next = node;
        else st->head = node;
        st->tail = node;
        pthread_cond_signal(&st->cv);
    } else {
        free(node->data);
        free(node);
    }
    pthread_mutex_unlock(&st->mu);
}

static size_t taut_curl_write_cb(char* ptr, size_t size, size_t nmemb, void* userdata) {
    size_t total = size * nmemb;
    TautHttpStream* st = (TautHttpStream*)userdata;
    if (st->err_preview_len < sizeof(st->err_preview) - 1) {
        size_t take = sizeof(st->err_preview) - 1 - st->err_preview_len;
        if (total < take) take = total;
        memcpy(st->err_preview + st->err_preview_len, ptr, take);
        st->err_preview_len += take;
        st->err_preview[st->err_preview_len] = '\0';
    }
    if (st->line_len + total > st->line_cap) {
        size_t nc = st->line_cap ? st->line_cap * 2 : 1024;
        while (nc < st->line_len + total) nc *= 2;
        st->line_buf = (char*)realloc(st->line_buf, nc);
        st->line_cap = nc;
    }
    memcpy(st->line_buf + st->line_len, ptr, total);
    st->line_len += total;

    size_t start = 0;
    for (size_t i = 0; i < st->line_len; i++) {
        if (st->line_buf[i] == '\n') {
            size_t llen = i - start;
            if (llen > 0 && st->line_buf[start + llen - 1] == '\r') llen--;
            http_push_line(st, st->line_buf + start, llen);
            start = i + 1;
        }
    }
    if (start > 0) {
        size_t rem = st->line_len - start;
        if (rem > 0) memmove(st->line_buf, st->line_buf + start, rem);
        st->line_len = rem;
    }
    pthread_mutex_lock(&st->mu);
    int closed = st->closed;
    pthread_mutex_unlock(&st->mu);
    return closed ? 0 : total;
}

static void* taut_http_thread(void* arg) {
    TautHttpStream* st = (TautHttpStream*)arg;
    CURL* curl = curl_easy_init();
    if (!curl) {
        pthread_mutex_lock(&st->mu);
        st->err = taut_http_dup_cstr("curl_easy_init failed");
        st->done = 1;
        pthread_cond_signal(&st->cv);
        pthread_mutex_unlock(&st->mu);
        return NULL;
    }
    struct curl_slist* slist = NULL;
    char* p = st->headers;
    while (p && *p) {
        char* nl = strchr(p, '\n');
        size_t l = nl ? (size_t)(nl - p) : strlen(p);
        while (l > 0 && (p[l - 1] == '\r' || p[l - 1] == ' ')) l--;
        if (l > 0) {
            char h_stack[256];
            char* h = (l + 1 <= sizeof(h_stack)) ? h_stack : (char*)malloc(l + 1);
            if (h) {
                memcpy(h, p, l);
                h[l] = '\0';
                if (strchr(h, ':')) slist = curl_slist_append(slist, h);
                if (h != h_stack) free(h);
            }
        }
        if (!nl) break;
        p = nl + 1;
    }
    curl_easy_setopt(curl, CURLOPT_URL, st->url);
    curl_easy_setopt(curl, CURLOPT_CUSTOMREQUEST, (st->method && st->method[0]) ? st->method : "POST");
    if (slist) curl_easy_setopt(curl, CURLOPT_HTTPHEADER, slist);
    if (st->body_len > 0) {
        curl_easy_setopt(curl, CURLOPT_POSTFIELDS, st->body);
        curl_easy_setopt(curl, CURLOPT_POSTFIELDSIZE, (long)st->body_len);
    }
    curl_easy_setopt(curl, CURLOPT_TIMEOUT, 300L);
    curl_easy_setopt(curl, CURLOPT_FOLLOWLOCATION, 1L);
    curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, taut_curl_write_cb);
    curl_easy_setopt(curl, CURLOPT_WRITEDATA, st);

    CURLcode res = curl_easy_perform(curl);
    long http_code = 0;
    curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &http_code);

    if (st->line_len > 0) {
        size_t llen = st->line_len;
        if (llen > 0 && st->line_buf[llen - 1] == '\r') llen--;
        http_push_line(st, st->line_buf, llen);
    }
    pthread_mutex_lock(&st->mu);
    if (res != CURLE_OK && !st->closed) {
        const char* em = curl_easy_strerror(res);
        size_t el = strlen(em) + 32;
        st->err = (char*)malloc(el);
        snprintf(st->err, el, "http request failed: %s", em);
    } else if (http_code >= 400 && !st->err) {
        size_t el = st->err_preview_len + 32;
        st->err = (char*)malloc(el);
        snprintf(st->err, el, "HTTP %ld: %s", http_code, st->err_preview);
    }
    st->done = 1;
    pthread_cond_signal(&st->cv);
    pthread_mutex_unlock(&st->mu);

    if (slist) curl_slist_free_all(slist);
    curl_easy_cleanup(curl);
    return NULL;
}

int64_t taut_sys_http_open(int64_t method, int64_t url, int64_t headers, int64_t body) {
    TautHttpStream* st = (TautHttpStream*)calloc(1, sizeof(TautHttpStream));
    if (!st) return 0;
    pthread_mutex_init(&st->mu, NULL);
    pthread_cond_init(&st->cv, NULL);
    st->method = taut_http_cstr_copy(method);
    st->url = taut_http_cstr_copy(url);
    st->headers = taut_http_cstr_copy(headers);
    if (body != 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)body;
        st->body_len = hdr->len > 0 ? (size_t)hdr->len : 0;
        st->body = (char*)malloc(st->body_len + 1);
        if (st->body && st->body_len > 0) memcpy(st->body, (const void*)hdr->fields, st->body_len);
        if (st->body) st->body[st->body_len] = '\0';
    }
    pthread_create(&st->th, NULL, taut_http_thread, st);
    return (int64_t)(uintptr_t)st;
}

int64_t taut_sys_http_sse_open(int64_t url, int64_t bearer, int64_t body) {
    const char* b = taut_http_text_cstr(bearer);
    size_t bl = strlen(b);
    size_t hl = bl + 128;
    char h_stack[512];
    char* h = (hl <= sizeof(h_stack)) ? h_stack : (char*)malloc(hl);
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
    pthread_mutex_lock(&st->mu);
    if (!st->head && !st->done) {
        TAUT_ENTER_BLOCKING();
        while (!st->head && !st->done) {
            pthread_cond_wait(&st->cv, &st->mu);
        }
        TAUT_EXIT_BLOCKING();
    }
    if (!st->head) {
        st->eof = 1;
        pthread_mutex_unlock(&st->mu);
        return taut_text_new(0, 0);
    }
    HttpLineNode* node = st->head;
    st->head = node->next;
    if (!st->head) st->tail = NULL;
    pthread_mutex_unlock(&st->mu);
    int64_t res = taut_text_new((int64_t)(uintptr_t)node->data, (int64_t)node->len);
    free(node->data);
    free(node);
    return res;
}

int64_t taut_sys_http_sse_eof(int64_t handle) {
    if (handle == 0) return 1;
    TautHttpStream* st = (TautHttpStream*)(uintptr_t)handle;
    pthread_mutex_lock(&st->mu);
    int e = st->eof;
    pthread_mutex_unlock(&st->mu);
    return e ? 1 : 0;
}

int64_t taut_sys_http_sse_error(int64_t handle) {
    if (handle == 0) return taut_text_new(0, 0);
    TautHttpStream* st = (TautHttpStream*)(uintptr_t)handle;
    pthread_mutex_lock(&st->mu);
    int64_t res = st->err ? taut_text_new((int64_t)(uintptr_t)st->err, (int64_t)strlen(st->err)) : taut_text_new(0, 0);
    pthread_mutex_unlock(&st->mu);
    return res;
}

int64_t taut_sys_http_sse_close(int64_t handle) {
    if (handle == 0) return 0;
    TautHttpStream* st = (TautHttpStream*)(uintptr_t)handle;
    pthread_mutex_lock(&st->mu);
    st->closed = 1;
    pthread_mutex_unlock(&st->mu);
    pthread_join(st->th, NULL);
    while (st->head) {
        HttpLineNode* n = st->head;
        st->head = n->next;
        free(n->data);
        free(n);
    }
    free(st->err);
    free(st->method);
    free(st->url);
    free(st->headers);
    free(st->body);
    free(st->line_buf);
    pthread_cond_destroy(&st->cv);
    pthread_mutex_destroy(&st->mu);
    free(st);
    return 0;
}
#else
/* Fallback via `curl` CLI line streaming (Windows native or Unix cross-targets without libcurl headers). */
typedef struct {
    FILE* pipe;
    int eof;
    char* err;
    char* body_file;
} TautWinHttpStream;

int64_t taut_sys_http_open(int64_t method, int64_t url, int64_t headers, int64_t body) {
    TautWinHttpStream* st = (TautWinHttpStream*)calloc(1, sizeof(TautWinHttpStream));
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
    size_t pos = (size_t)snprintf(cmd, cmd_cap, "curl.exe -sS -N -L --max-time 300 -X \"%s\"", m[0] ? m : "POST");
#else
    size_t pos = (size_t)snprintf(cmd, cmd_cap, "curl -sS -N -L --max-time 300 -X \"%s\"", m[0] ? m : "POST");
#endif
    const char* p = h;
    while (p && *p) {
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
            char tmp_path[MAX_PATH];
            char tmp_dir[MAX_PATH];
            if (GetTempPathA(MAX_PATH, tmp_dir) > 0 && GetTempFileNameA(tmp_dir, "tht", 0, tmp_path) > 0) {
                FILE* bf = fopen(tmp_path, "wb");
                if (bf) {
                    fwrite((const void*)hdr->fields, 1, blen, bf);
                    fclose(bf);
                    st->body_file = taut_http_dup_cstr(tmp_path);
                    pos += (size_t)snprintf(cmd + pos, cmd_cap - pos, " --data-binary \"@%s\"", tmp_path);
                }
            }
#else
            char tmp_path[] = "/tmp/taut_http_XXXXXX";
            int fd = mkstemp(tmp_path);
            if (fd >= 0) {
                FILE* bf = fdopen(fd, "wb");
                if (bf) {
                    fwrite((const void*)hdr->fields, 1, blen, bf);
                    fclose(bf);
                    st->body_file = taut_http_dup_cstr(tmp_path);
                    pos += (size_t)snprintf(cmd + pos, cmd_cap - pos, " --data-binary \"@%s\"", tmp_path);
                } else {
                    close(fd);
                    remove(tmp_path);
                }
            }
#endif
        }
    }
    snprintf(cmd + pos, cmd_cap - pos, " \"%s\"", u ? u : "");
#if defined(_WIN32)
    st->pipe = _popen(cmd, "rb");
    if (!st->pipe) {
        st->err = taut_http_dup_cstr("failed to invoke curl.exe");
        st->eof = 1;
    }
#else
    st->pipe = popen(cmd, "r");
    if (!st->pipe) {
        st->err = taut_http_dup_cstr("failed to invoke curl");
        st->eof = 1;
    }
#endif
    if (cmd != cmd_stack) free(cmd);
    return (int64_t)(uintptr_t)st;
}

int64_t taut_sys_http_sse_open(int64_t url, int64_t bearer, int64_t body) {
    const char* b = taut_http_text_cstr(bearer);
    size_t bl = strlen(b);
    size_t hl = bl + 128;
    char h_stack[512];
    char* h = (hl <= sizeof(h_stack)) ? h_stack : (char*)malloc(hl);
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
    TautWinHttpStream* st = (TautWinHttpStream*)(uintptr_t)handle;
    if (!st->pipe || st->eof) return taut_text_new(0, 0);
    size_t cap = 1024, len = 0;
    char* buf = (char*)malloc(cap);
    if (!buf) { st->eof = 1; return taut_text_new(0, 0); }
    int ch;
    while ((ch = fgetc(st->pipe)) != EOF) {
        if (ch == '\n') break;
        if (len + 1 >= cap) { cap *= 2; buf = (char*)realloc(buf, cap); }
        buf[len++] = (char)ch;
    }
    if (ch == EOF && len == 0) {
        st->eof = 1;
        free(buf);
        return taut_text_new(0, 0);
    }
    if (len > 0 && buf[len - 1] == '\r') len--;
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf);
    return res;
}

int64_t taut_sys_http_sse_eof(int64_t handle) {
    if (handle == 0) return 1;
    TautWinHttpStream* st = (TautWinHttpStream*)(uintptr_t)handle;
    return st->eof ? 1 : 0;
}

int64_t taut_sys_http_sse_error(int64_t handle) {
    if (handle == 0) return taut_text_new(0, 0);
    TautWinHttpStream* st = (TautWinHttpStream*)(uintptr_t)handle;
    return st->err ? taut_text_new((int64_t)(uintptr_t)st->err, (int64_t)strlen(st->err)) : taut_text_new(0, 0);
}

int64_t taut_sys_http_sse_close(int64_t handle) {
    if (handle == 0) return 0;
    TautWinHttpStream* st = (TautWinHttpStream*)(uintptr_t)handle;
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
#endif
#endif /* !TAUT_RT_PURE_TAUT_PAL */
