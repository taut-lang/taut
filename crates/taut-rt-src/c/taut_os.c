/* ===== Taut Unified Cross-OS I/O, Filesystem & Process Runtime (C11) =====
 * Single source of truth shared between:
 *   1. Cranelift JIT (`crates/taut-rt/build.rs`, -DTAUT_INCLUDE_OS -DTAUT_THREAD_SAFE)
 *   2. Native LLVM AOT (`crates/taut-llvm`, embedded via `taut_rt::OS_C_SRC`)
 *   3. ASan/UBSan C harness (`test_rt_asan.c`)
 */

#ifndef TAUT_OS_INCLUDED
#define TAUT_OS_INCLUDED 1

#include <errno.h>
#include <sys/stat.h>
#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <direct.h>
#  include <windows.h>
#  define taut_os_getcwd(buf, sz) _getcwd((buf), (int)(sz))
#  define taut_os_popen(cmd, m)   _popen((cmd), (m))
#  define taut_os_pclose(fp)      _pclose(fp)
#  ifndef S_ISDIR
#    define S_ISDIR(m) (((m) & _S_IFMT) == _S_IFDIR)
#  endif
#  ifndef S_ISREG
#    define S_ISREG(m) (((m) & _S_IFMT) == _S_IFREG)
#  endif
#  define TAUT_STAT_STRUCT struct _stat64
#  define TAUT_STAT_FN(p, s) _stat64((p), (s))
#else
#  include <dirent.h>
#  include <poll.h>
#  include <sys/wait.h>
#  include <unistd.h>
#  define taut_os_getcwd(buf, sz) getcwd((buf), (sz))
#  define taut_os_popen(cmd, m)   popen((cmd), (m))
#  define taut_os_pclose(fp)      pclose(fp)
#  define TAUT_STAT_STRUCT struct stat
#  define TAUT_STAT_FN(p, s) stat((p), (s))
#endif

static TAUT_TLS int g_stdin_eof = 0;
static TAUT_TLS int64_t g_exec_exit_code = 0;
static TAUT_TLS char* g_exec_stderr_buf = NULL;
static TAUT_TLS size_t g_exec_stderr_len = 0;

#ifndef TAUT_RT_PURE_TAUT_PAL
static TAUT_TLS int g_file_ok = 1;
#define TAUT_MAX_OPEN_FILES 1024
static FILE* g_open_files[TAUT_MAX_OPEN_FILES];
#ifdef TAUT_THREAD_SAFE
static pthread_mutex_t g_open_files_mu = PTHREAD_MUTEX_INITIALIZER;
#  define TAUT_OS_FILES_LOCK()   pthread_mutex_lock(&g_open_files_mu)
#  define TAUT_OS_FILES_UNLOCK() pthread_mutex_unlock(&g_open_files_mu)
#else
#  define TAUT_OS_FILES_LOCK()   ((void)0)
#  define TAUT_OS_FILES_UNLOCK() ((void)0)
#endif
#endif

static char* taut_os_strdup(const char* s) {
    size_t n = strlen(s);
    char* out = (char*)malloc(n + 1);
    if (out) {
        memcpy(out, s, n);
        out[n] = '\0';
    }
    return out;
}

#ifndef TAUT_RT_PURE_TAUT_PAL
static int64_t taut_os_make_bytes(const uint8_t* data, size_t n) {
    int64_t words = ((int64_t)n + 7) / 8;
    if (words < 1) words = 1;
    TautObj* obj = taut_rc_alloc_raw(10, (int64_t)n, words);
    if (n > 0 && data) memcpy(obj->fields, data, n);
    return (int64_t)(uintptr_t)obj;
}
#endif

static char* taut_cstr_copy(int64_t s) {
    if (s == 0) {
        char* empty = (char*)malloc(1);
        empty[0] = '\0';
        return empty;
    }
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    size_t n = (size_t)hdr->len;
    char* out = (char*)malloc(n + 1);
    if (n > 0) memcpy(out, (const void*)hdr->fields, n);
    out[n] = '\0';
    return out;
}

#ifndef TAUT_RT_PURE_TAUT_PAL
static int taut_mkdir_one(const char* path) {
#if defined(_WIN32)
    return _mkdir(path);
#else
    return mkdir(path, 0755);
#endif
}

static int taut_mkdir_p(const char* path) {
    if (!path || !path[0]) return 0;
    char* tmp = taut_os_strdup(path);
    if (!tmp) return 0;
    size_t len = strlen(tmp);
    while (len > 1 && (tmp[len - 1] == '/' || tmp[len - 1] == '\\')) {
        tmp[--len] = '\0';
    }
    for (char* p = tmp + 1; *p; p++) {
        if (*p == '/' || *p == '\\') {
            char saved = *p;
            *p = '\0';
            if (!(len >= 2 && p == tmp + 2 && tmp[1] == ':')) {
                if (taut_mkdir_one(tmp) != 0 && errno != EEXIST) {
                    /* ignore if intermediate exists */
                }
            }
            *p = saved;
        }
    }
    int rc = taut_mkdir_one(tmp);
    int ok = (rc == 0 || errno == EEXIST);
    free(tmp);
    return ok;
}

static void taut_ensure_parent_dirs(char* p) {
    char* slash = NULL;
    for (char* c = p; *c; c++) {
        if (*c == '/' || *c == '\\') slash = c;
    }
    if (slash && slash != p) {
        char saved = *slash;
        *slash = '\0';
        taut_mkdir_p(p);
        *slash = saved;
    }
}

int64_t taut_sys_write_stdout(int64_t s) {
    if (s == 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    if (hdr->len > 0) {
        fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, stdout);
        fflush(stdout);
    }
    return hdr->len;
}
#endif

int64_t taut_sys_read_line(void) {
    size_t cap = 256, len = 0;
    char* buf = (char*)malloc(cap);
    int ch;
    while ((ch = fgetc(stdin)) != EOF) {
        if (ch == '\n') break;
        if (len + 1 >= cap) {
            cap *= 2;
            buf = (char*)realloc(buf, cap);
        }
        buf[len++] = (char)ch;
    }
    if (ch == EOF && len == 0) {
        g_stdin_eof = 1;
        free(buf);
        return taut_text_new(0, 0);
    }
    g_stdin_eof = 0;
    if (len > 0 && buf[len - 1] == '\r') len--;
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf);
    return res;
}

int64_t taut_sys_is_eof(void) { return g_stdin_eof ? 1 : 0; }

#ifndef TAUT_RT_PURE_TAUT_PAL
int64_t taut_sys_env(int64_t key) {
    char* k = taut_cstr_copy(key);
    const char* v = getenv(k);
    free(k);
    if (!v) return taut_text_new(0, 0);
    return taut_text_new((int64_t)(uintptr_t)v, (int64_t)strlen(v));
}

int64_t taut_sys_cwd(void) {
    char buf[4096];
    if (!taut_os_getcwd(buf, sizeof(buf))) return taut_text_new((int64_t)(uintptr_t)".", 1);
    return taut_text_new((int64_t)(uintptr_t)buf, (int64_t)strlen(buf));
}

int64_t taut_sys_read_file(int64_t path) {
    char* p = taut_cstr_copy(path);
    FILE* f = fopen(p, "rb");
    if (!f) {
        g_file_ok = 0;
        char msg[256];
        int ml = snprintf(msg, sizeof(msg), "%s", strerror(errno));
        free(p);
        return taut_text_new((int64_t)(uintptr_t)msg, (int64_t)ml);
    }
    free(p);
    size_t cap = 4096, len = 0;
    char* buf = (char*)malloc(cap);
    size_t n;
    while ((n = fread(buf + len, 1, cap - len, f)) > 0) {
        len += n;
        if (len == cap) {
            cap *= 2;
            buf = (char*)realloc(buf, cap);
        }
    }
    fclose(f);
    g_file_ok = 1;
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf);
    return res;
}

int64_t taut_sys_file_ok(void) { return g_file_ok ? 1 : 0; }

int64_t taut_sys_write_file(int64_t path, int64_t content) {
    char* p = taut_cstr_copy(path);
    taut_ensure_parent_dirs(p);
    FILE* f = fopen(p, "wb");
    free(p);
    if (!f) {
        g_file_ok = 0;
        return 0;
    }
    int ok = 1;
    if (content != 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)content;
        if (hdr->len > 0) {
            ok = fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, f) == (size_t)hdr->len;
        }
    }
    if (fclose(f) != 0) ok = 0;
    g_file_ok = ok;
    return ok ? 1 : 0;
}
#endif

#ifndef TAUT_ENTER_BLOCKING
#  define TAUT_ENTER_BLOCKING() ((void)0)
#  define TAUT_EXIT_BLOCKING()  ((void)0)
#endif

int64_t taut_sys_exec(int64_t cmd) {
    char* c = taut_cstr_copy(cmd);
    size_t clen = strlen(c);
    char* wrapped = (char*)malloc(clen + 16);
    snprintf(wrapped, clen + 16, "%s 2>&1", c);
    free(c);
    TAUT_ENTER_BLOCKING();
    FILE* fp = taut_os_popen(wrapped, "r");
    free(wrapped);
    if (!fp) {
        TAUT_EXIT_BLOCKING();
        g_exec_exit_code = -1;
        return taut_text_new(0, 0);
    }
    size_t cap = 4096, len = 0;
    char* buf = (char*)malloc(cap);
    size_t n;
    while ((n = fread(buf + len, 1, cap - len, fp)) > 0) {
        len += n;
        if (len == cap) {
            cap *= 2;
            buf = (char*)realloc(buf, cap);
        }
    }
    int st = taut_os_pclose(fp);
    TAUT_EXIT_BLOCKING();
#if defined(_WIN32)
    g_exec_exit_code = (st >= 0) ? (int64_t)st : -1;
#else
    if (WIFEXITED(st)) g_exec_exit_code = WEXITSTATUS(st);
    else g_exec_exit_code = -1;
#endif
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf);
    return res;
}

int64_t taut_sys_exec_exit_code(void) { return g_exec_exit_code; }

#ifndef TAUT_RT_PURE_TAUT_PAL
int64_t taut_sys_write_stderr(int64_t s) {
    if (s == 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    if (hdr->len > 0) {
        fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, stderr);
        fflush(stderr);
    }
    return hdr->len;
}

int64_t taut_sys_set_env(int64_t key, int64_t val) {
    if (key == 0) return 0;
    TautObj* kh = (TautObj*)(uintptr_t)key;
    if (kh->len <= 0 || memchr((const void*)kh->fields, 0, (size_t)kh->len) != NULL) return 0;
    if (val != 0) {
        TautObj* vh = (TautObj*)(uintptr_t)val;
        if (vh->len > 0 && memchr((const void*)vh->fields, 0, (size_t)vh->len) != NULL) return 0;
    }
    char* k = taut_cstr_copy(key);
    char* v = taut_cstr_copy(val);
    int ok = 0;
    if (k[0] != '\0' && strchr(k, '=') == NULL) {
#if defined(_WIN32)
        ok = (_putenv_s(k, v) == 0);
#else
        ok = (setenv(k, v, 1) == 0);
#endif
    }
    free(k);
    free(v);
    return ok ? 1 : 0;
}
#endif

int64_t taut_sys_exec_stderr(void) {
    if (!g_exec_stderr_buf || g_exec_stderr_len == 0) return taut_text_new(0, 0);
    return taut_text_new((int64_t)(uintptr_t)g_exec_stderr_buf, (int64_t)g_exec_stderr_len);
}

#if !defined(_WIN32)
static void taut_drain_pipes(int out_fd, int err_fd, char** out_buf, size_t* out_len, char** err_buf, size_t* err_len) {
    size_t ocap = 4096, olen = 0;
    size_t ecap = 4096, elen = 0;
    char* ob = (char*)malloc(ocap);
    char* eb = (char*)malloc(ecap);
    struct pollfd pfds[2];
    pfds[0].fd = out_fd; pfds[0].events = POLLIN;
    pfds[1].fd = err_fd; pfds[1].events = POLLIN;
    int open_cnt = 2;
    while (open_cnt > 0) {
        int r = poll(pfds, 2, -1);
        if (r < 0) { if (errno == EINTR) continue; break; }
        for (int i = 0; i < 2; i++) {
            if (pfds[i].fd < 0 || pfds[i].revents == 0) continue;
            if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
                char** bptr = (i == 0) ? &ob : &eb;
                size_t* lptr = (i == 0) ? &olen : &elen;
                size_t* cptr = (i == 0) ? &ocap : &ecap;
                if (*lptr == *cptr) { *cptr *= 2; *bptr = (char*)realloc(*bptr, *cptr); }
                ssize_t n = read(pfds[i].fd, *bptr + *lptr, *cptr - *lptr);
                if (n > 0) {
                    *lptr += (size_t)n;
                } else if (n == 0 || (n < 0 && errno != EINTR)) {
                    pfds[i].fd = -1;
                    open_cnt--;
                }
            }
        }
    }
    *out_buf = ob; *out_len = olen;
    *err_buf = eb; *err_len = elen;
}
#endif

int64_t taut_sys_exec_args(int64_t prog, int64_t args_list) {
    char* p = taut_cstr_copy(prog);
    int64_t argc = 0;
    TautObj* lh = (TautObj*)(uintptr_t)args_list;
    if (lh) argc = lh->len;
    if (g_exec_stderr_buf) { free(g_exec_stderr_buf); g_exec_stderr_buf = NULL; g_exec_stderr_len = 0; }
#if !defined(_WIN32)
    char** argv = (char**)malloc(sizeof(char*) * (size_t)(argc + 2));
    argv[0] = p;
    for (int64_t i = 0; i < argc; i++) {
        argv[i + 1] = taut_cstr_copy(lh->fields[i]);
    }
    argv[argc + 1] = NULL;
    int out_pipe[2], err_pipe[2];
    if (pipe(out_pipe) != 0 || pipe(err_pipe) != 0) {
        g_exec_exit_code = -1;
        for (int64_t i = 0; i <= argc; i++) free(argv[i]);
        free(argv);
        return taut_text_new(0, 0);
    }
    pid_t pid = fork();
    if (pid == 0) {
        dup2(out_pipe[1], STDOUT_FILENO);
        dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(out_pipe[1]);
    close(err_pipe[1]);
    size_t out_len = 0;
    char* out_buf = NULL;
    TAUT_ENTER_BLOCKING();
    taut_drain_pipes(out_pipe[0], err_pipe[0], &out_buf, &out_len, &g_exec_stderr_buf, &g_exec_stderr_len);
    close(out_pipe[0]);
    close(err_pipe[0]);
    int st = 0;
    if (pid > 0) {
        while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
        if (WIFEXITED(st)) g_exec_exit_code = WEXITSTATUS(st);
        else g_exec_exit_code = -1;
    } else {
        g_exec_exit_code = -1;
    }
    TAUT_EXIT_BLOCKING();
    for (int64_t i = 0; i <= argc; i++) free(argv[i]);
    free(argv);
    int64_t res = taut_text_new((int64_t)(uintptr_t)out_buf, (int64_t)out_len);
    free(out_buf);
    return res;
#else
    /* Windows fallback: quote argv and delegate to _popen */
    size_t cap = strlen(p) + 64;
    for (int64_t i = 0; i < argc; i++) {
        TautObj* a = (TautObj*)(uintptr_t)lh->fields[i];
        cap += (a ? (size_t)a->len : 0) + 4;
    }
    char* cmd = (char*)malloc(cap);
    size_t pos = (size_t)snprintf(cmd, cap, "\"%s\"", p);
    for (int64_t i = 0; i < argc; i++) {
        char* as = taut_cstr_copy(lh->fields[i]);
        pos += (size_t)snprintf(cmd + pos, cap - pos, " \"%s\"", as);
        free(as);
    }
    free(p);
    int64_t cmd_t = taut_text_new((int64_t)(uintptr_t)cmd, (int64_t)pos);
    free(cmd);
    int64_t out = taut_sys_exec(cmd_t);
    taut_rc_dec(cmd_t);
    return out;
#endif
}

#ifndef TAUT_RT_PURE_TAUT_PAL
int64_t taut_sys_fs_open(int64_t path, int64_t mode) {
    char* p = taut_cstr_copy(path);
    char* m = taut_cstr_copy(mode);
    const char* cm = NULL;
    if (strcmp(m, "r") == 0 || strcmp(m, "rb") == 0) cm = "rb";
    else if (strcmp(m, "w") == 0 || strcmp(m, "wb") == 0) cm = "wb";
    else if (strcmp(m, "a") == 0 || strcmp(m, "ab") == 0) cm = "ab";
    else if (strcmp(m, "rw") == 0 || strcmp(m, "r+") == 0 || strcmp(m, "r+b") == 0) cm = "r+b";
    else if (strcmp(m, "c") == 0 || strcmp(m, "w+") == 0 || strcmp(m, "w+b") == 0) cm = "w+b";
    else if (strcmp(m, "rwc") == 0) cm = "r+b";
    FILE* fp = NULL;
    if (cm) {
        fp = fopen(p, cm);
        if (!fp && strcmp(m, "rwc") == 0) fp = fopen(p, "w+b");
    }
    free(p);
    free(m);
    if (!fp) return -1;
    TAUT_OS_FILES_LOCK();
    for (int i = 1; i < TAUT_MAX_OPEN_FILES; i++) {
        if (g_open_files[i] == NULL) {
            g_open_files[i] = fp;
            TAUT_OS_FILES_UNLOCK();
            return (int64_t)i;
        }
    }
    TAUT_OS_FILES_UNLOCK();
    fclose(fp);
    return -1;
}

int64_t taut_sys_fs_read_bytes(int64_t fd, int64_t max_bytes) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES || max_bytes <= 0) {
        return taut_os_make_bytes(NULL, 0);
    }
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    if (!fp) {
        TAUT_OS_FILES_UNLOCK();
        return taut_os_make_bytes(NULL, 0);
    }
    size_t cap = (size_t)(max_bytes > 16777216 ? 16777216 : max_bytes);
    uint8_t* buf = (uint8_t*)malloc(cap);
    size_t n = fread(buf, 1, cap, fp);
    TAUT_OS_FILES_UNLOCK();
    int64_t out = taut_os_make_bytes(buf, n);
    free(buf);
    return out;
}

int64_t taut_sys_fs_write_bytes(int64_t fd, int64_t data_obj) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES || data_obj == 0) return -1;
    TautObj* hdr = (TautObj*)(uintptr_t)data_obj;
    if (hdr->len <= 0) return 0;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    if (!fp) {
        TAUT_OS_FILES_UNLOCK();
        return -1;
    }
    size_t n = fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, fp);
    TAUT_OS_FILES_UNLOCK();
    return (int64_t)n;
}

int64_t taut_sys_fs_seek(int64_t fd, int64_t offset, int64_t whence) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES) return -1;
    int w = (whence == 0) ? SEEK_SET : ((whence == 1) ? SEEK_CUR : ((whence == 2) ? SEEK_END : -1));
    if (w < 0) return -1;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    if (!fp) {
        TAUT_OS_FILES_UNLOCK();
        return -1;
    }
#if defined(_WIN32)
    int rc = _fseeki64(fp, offset, w);
    int64_t pos = (rc == 0) ? (int64_t)_ftelli64(fp) : -1;
#else
    int rc = fseeko(fp, (off_t)offset, w);
    int64_t pos = (rc == 0) ? (int64_t)ftello(fp) : -1;
#endif
    TAUT_OS_FILES_UNLOCK();
    return pos;
}

int64_t taut_sys_fs_flush(int64_t fd) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES) return 0;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    int ok = (fp != NULL && fflush(fp) == 0) ? 1 : 0;
    TAUT_OS_FILES_UNLOCK();
    return ok;
}

int64_t taut_sys_fs_close(int64_t fd) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES) return 0;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    g_open_files[fd] = NULL;
    TAUT_OS_FILES_UNLOCK();
    if (!fp) return 0;
    return fclose(fp) == 0 ? 1 : 0;
}

int64_t taut_sys_fs_read_file_bytes(int64_t path) {
    char* p = taut_cstr_copy(path);
    FILE* f = fopen(p, "rb");
    free(p);
    if (!f) { g_file_ok = 0; return taut_os_make_bytes(NULL, 0); }
    size_t cap = 4096, len = 0;
    uint8_t* buf = (uint8_t*)malloc(cap);
    size_t n;
    while ((n = fread(buf + len, 1, cap - len, f)) > 0) {
        len += n;
        if (len == cap) { cap *= 2; buf = (uint8_t*)realloc(buf, cap); }
    }
    fclose(f);
    g_file_ok = 1;
    int64_t res = taut_os_make_bytes(buf, len);
    free(buf);
    return res;
}

int64_t taut_sys_fs_write_file_bytes(int64_t path, int64_t data_obj) {
    char* p = taut_cstr_copy(path);
    taut_ensure_parent_dirs(p);
    FILE* f = fopen(p, "wb");
    free(p);
    if (!f) { g_file_ok = 0; return 0; }
    int ok = 1;
    if (data_obj != 0) {
        TautObj* hdr = (TautObj*)(uintptr_t)data_obj;
        if (hdr->len > 0) {
            ok = fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, f) == (size_t)hdr->len;
        }
    }
    if (fclose(f) != 0) ok = 0;
    g_file_ok = ok;
    return ok ? 1 : 0;
}

int64_t taut_sys_fs_exists(int64_t path) {
    char* p = taut_cstr_copy(path);
    TAUT_STAT_STRUCT st;
    int ok = (TAUT_STAT_FN(p, &st) == 0);
    free(p);
    return ok ? 1 : 0;
}
#endif

int64_t taut_sys_fs_is_dir(int64_t path) {
    char* p = taut_cstr_copy(path);
    TAUT_STAT_STRUCT st;
    int ok = (TAUT_STAT_FN(p, &st) == 0 && S_ISDIR(st.st_mode));
    free(p);
    return ok ? 1 : 0;
}

int64_t taut_sys_fs_is_file(int64_t path) {
    char* p = taut_cstr_copy(path);
    TAUT_STAT_STRUCT st;
    int ok = (TAUT_STAT_FN(p, &st) == 0 && S_ISREG(st.st_mode));
    free(p);
    return ok ? 1 : 0;
}

int64_t taut_sys_fs_file_size(int64_t path) {
    char* p = taut_cstr_copy(path);
    TAUT_STAT_STRUCT st;
    int64_t sz = (TAUT_STAT_FN(p, &st) == 0) ? (int64_t)st.st_size : -1;
    free(p);
    return sz;
}

int64_t taut_sys_fs_mtime_ms(int64_t path) {
    char* p = taut_cstr_copy(path);
    TAUT_STAT_STRUCT st;
    int64_t ms = (TAUT_STAT_FN(p, &st) == 0) ? ((int64_t)st.st_mtime * 1000LL) : -1;
    free(p);
    return ms;
}

#ifndef TAUT_RT_PURE_TAUT_PAL
int64_t taut_sys_fs_mkdir_all(int64_t path) {
    char* p = taut_cstr_copy(path);
    int ok = taut_mkdir_p(p);
    free(p);
    return ok ? 1 : 0;
}

int64_t taut_sys_fs_remove_file(int64_t path) {
    char* p = taut_cstr_copy(path);
    int ok = (remove(p) == 0);
    free(p);
    return ok ? 1 : 0;
}
#endif

static int taut_rm_rf(const char* path) {
#if !defined(_WIN32)
    struct stat st;
    if (lstat(path, &st) != 0) return 0;
    if (!S_ISDIR(st.st_mode)) return unlink(path) == 0;
    DIR* d = opendir(path);
    if (!d) return 0;
    struct dirent* ent;
    int ok = 1;
    while ((ent = readdir(d)) != NULL) {
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
        size_t clen = strlen(path) + strlen(ent->d_name) + 2;
        char* child = (char*)malloc(clen);
        snprintf(child, clen, "%s/%s", path, ent->d_name);
        if (!taut_rm_rf(child)) ok = 0;
        free(child);
    }
    closedir(d);
    return (rmdir(path) == 0) && ok;
#else
    DWORD attr = GetFileAttributesA(path);
    if (attr == INVALID_FILE_ATTRIBUTES) return 0;
    if (!(attr & FILE_ATTRIBUTE_DIRECTORY)) return DeleteFileA(path) != 0;
    size_t plen = strlen(path);
    char* pat = (char*)malloc(plen + 4);
    snprintf(pat, plen + 4, "%s\\*", path);
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA(pat, &fd);
    free(pat);
    int ok = 1;
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (strcmp(fd.cFileName, ".") == 0 || strcmp(fd.cFileName, "..") == 0) continue;
            size_t clen = plen + strlen(fd.cFileName) + 2;
            char* child = (char*)malloc(clen);
            snprintf(child, clen, "%s\\%s", path, fd.cFileName);
            if (!taut_rm_rf(child)) ok = 0;
            free(child);
        } while (FindNextFileA(h, &fd));
        FindClose(h);
    }
    return (RemoveDirectoryA(path) != 0) && ok;
#endif
}

int64_t taut_sys_fs_remove_dir_all(int64_t path) {
    char* p = taut_cstr_copy(path);
    int ok = taut_rm_rf(p);
    free(p);
    return ok ? 1 : 0;
}

#ifndef TAUT_RT_PURE_TAUT_PAL
int64_t taut_sys_fs_rename(int64_t src, int64_t dst) {
    char* s = taut_cstr_copy(src);
    char* d = taut_cstr_copy(dst);
    int ok = (rename(s, d) == 0);
    free(s);
    free(d);
    return ok ? 1 : 0;
}
#endif

static int taut_cstr_cmp(const void* a, const void* b) {
    return strcmp(*(const char* const*)a, *(const char* const*)b);
}

int64_t taut_sys_fs_read_dir(int64_t path) {
    char* p = taut_cstr_copy(path);
    size_t cap = 16, n = 0;
    char** names = (char**)malloc(sizeof(char*) * cap);
#if !defined(_WIN32)
    DIR* d = opendir(p);
    if (d) {
        struct dirent* ent;
        while ((ent = readdir(d)) != NULL) {
            if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
            if (n == cap) { cap *= 2; names = (char**)realloc(names, sizeof(char*) * cap); }
            names[n++] = taut_os_strdup(ent->d_name);
        }
        closedir(d);
    }
#else
    size_t plen = strlen(p);
    char* pat = (char*)malloc(plen + 4);
    snprintf(pat, plen + 4, "%s\\*", p);
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA(pat, &fd);
    free(pat);
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (strcmp(fd.cFileName, ".") == 0 || strcmp(fd.cFileName, "..") == 0) continue;
            if (n == cap) { cap *= 2; names = (char**)realloc(names, sizeof(char*) * cap); }
            names[n++] = taut_os_strdup(fd.cFileName);
        } while (FindNextFileA(h, &fd));
        FindClose(h);
    }
#endif
    free(p);
    if (n > 1) qsort(names, n, sizeof(char*), taut_cstr_cmp);
    TautObj* list = taut_rc_alloc_raw(4, (int64_t)n, (int64_t)(n > 0 ? n : 1));
    list->rc_mask = UINT64_MAX;
    for (size_t i = 0; i < n; i++) {
        list->fields[i] = taut_text_new((int64_t)(uintptr_t)names[i], (int64_t)strlen(names[i]));
        free(names[i]);
    }
    free(names);
    return (int64_t)(uintptr_t)list;
}

#endif /* TAUT_OS_INCLUDED */
