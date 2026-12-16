/* ===== Taut Unified Cross-OS I/O, Filesystem & Process Runtime (C11) =====
 * Hosted 64-bit AOT/Kova uses Pure-Taut `packages/taut-rt/{os_pal,sync_pal}.taut` (`TAUT_RT_PURE_TAUT_PAL`)
 * for 100% of OS/FS/Env/CSPRNG/Argv/Process primitives (0 active hosted AOT C11 LOC!).
 * Cranelift JIT, 32-bit hosted AOT, and `TAUT_RT_LEGACY_C_PAL=1` use this `#ifndef` PAL.
 */
#if !defined(TAUT_OS_INCLUDED) && !defined(TAUT_RT_PURE_TAUT_PAL)
#define TAUT_OS_INCLUDED 1

#include <errno.h>
#include <fcntl.h>
#include <sys/stat.h>
#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <direct.h>
#  include <io.h>
#  include <windows.h>
#  include <bcrypt.h>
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
#  if defined(__APPLE__)
#    include <crt_externs.h>
#  elif defined(__linux__)
#    include <sys/random.h>
#  endif
#  define taut_os_getcwd(buf, sz) getcwd((buf), (sz))
#  define taut_os_popen(cmd, m)   popen((cmd), (m))
#  define taut_os_pclose(fp)      pclose(fp)
#  define TAUT_STAT_STRUCT struct stat
#  define TAUT_STAT_FN(p, s) stat((p), (s))
#endif

#ifndef TAUT_ENTER_BLOCKING
#  define TAUT_ENTER_BLOCKING() ((void)0)
#  define TAUT_EXIT_BLOCKING()  ((void)0)
#endif

static TAUT_TLS char* g_exec_stderr_buf = NULL;
static TAUT_TLS size_t g_exec_stderr_len = 0;
static TAUT_TLS int64_t g_exec_exit_code = 0;
static TAUT_TLS int64_t g_fs_last_errno = 0;
static TAUT_TLS int g_stdin_eof = 0;
static TAUT_TLS int g_file_ok = 1;
#define TAUT_SET_FS_ERRNO(v) (g_fs_last_errno = (int64_t)(v))
#define TAUT_SET_EXEC_EXIT_CODE(v) (g_exec_exit_code = (int64_t)(v))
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

static inline const char* taut_text_cstr(int64_t s) {
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    return (hdr && hdr->len > 0) ? (const char*)hdr->fields : "";
}

/* ===== Always-Compiled Process Spawn (`fork`/`execvp` on POSIX, `CreateProcessA` on Win32) ===== */
#if !defined(_WIN32)
static void taut_drain_pipes(int out_fd, int err_fd, char** out_buf, size_t* out_len, char** err_buf, size_t* err_len) {
    size_t ocap = 4096, olen = 0, ecap = 4096, elen = 0;
    char* ob = (char*)malloc(ocap); char* eb = (char*)malloc(ecap);
    struct pollfd pfds[2] = { { out_fd, POLLIN, 0 }, { err_fd, POLLIN, 0 } };
    int open_cnt = 2;
    while (open_cnt > 0) {
        int r = poll(pfds, 2, -1);
        if (r < 0) { if (errno == EINTR) continue; break; }
        for (int i = 0; i < 2; i++) {
            if (pfds[i].fd < 0 || !pfds[i].revents) continue;
            if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
                char** bptr = i == 0 ? &ob : &eb; size_t* lptr = i == 0 ? &olen : &elen; size_t* cptr = i == 0 ? &ocap : &ecap;
                if (*lptr == *cptr) { *cptr *= 2; *bptr = (char*)realloc(*bptr, *cptr); }
                ssize_t n = read(pfds[i].fd, *bptr + *lptr, *cptr - *lptr);
                if (n > 0) *lptr += (size_t)n;
                else if (n == 0 || (n < 0 && errno != EINTR)) { pfds[i].fd = -1; open_cnt--; }
            }
        }
    }
    *out_buf = ob; *out_len = olen; *err_buf = eb; *err_len = elen;
}
#else
static int taut_win32_buf_ensure(char** buf, size_t* cap, size_t need) {
    if (need <= *cap) return 1;
    size_t ncap = *cap > 0 ? *cap : 256;
    while (ncap < need) ncap *= 2;
    char* nb = (char*)realloc(*buf, ncap);
    if (!nb) return 0;
    *buf = nb; *cap = ncap; return 1;
}
static int taut_win32_append_arg(char** buf, size_t* len, size_t* cap, const char* arg, int is_prog) {
    if (*len > 0) { if (!taut_win32_buf_ensure(buf, cap, *len + 2)) return 0; (*buf)[(*len)++] = ' '; }
    if (!taut_win32_buf_ensure(buf, cap, *len + 2)) return 0;
    (*buf)[(*len)++] = '"';
    for (const char* s = arg; ; ) {
        size_t bs = 0;
        while (*s == '\\' || (is_prog && *s == '/')) { bs++; s++; }
        if (*s == '\0') {
            if (!taut_win32_buf_ensure(buf, cap, *len + bs * 2 + 2)) return 0;
            for (size_t k = 0; k < bs * 2; k++) (*buf)[(*len)++] = '\\';
            (*buf)[(*len)++] = '"'; (*buf)[*len] = '\0'; return 1;
        }
        size_t emit = (*s == '"') ? (bs * 2 + 1) : bs;
        if (!taut_win32_buf_ensure(buf, cap, *len + emit + 2)) return 0;
        for (size_t k = 0; k < emit; k++) (*buf)[(*len)++] = '\\';
        (*buf)[(*len)++] = *s++;
    }
}
typedef struct { HANDLE h; char* buf; size_t len; } TautWin32DrainCtx;
static void taut_win32_drain_handle(HANDLE h, char** out_buf, size_t* out_len) {
    size_t cap = 4096, len = 0; char* buf = (char*)malloc(cap);
    if (!buf) { *out_buf = NULL; *out_len = 0; return; }
    for (;;) {
        if (len == cap) { cap *= 2; char* nb = (char*)realloc(buf, cap); if (!nb) break; buf = nb; }
        DWORD avail = (DWORD)((cap - len) > 65536 ? 65536 : (cap - len)), got = 0;
        if (!ReadFile(h, buf + len, avail, &got, NULL) || got == 0) break;
        len += (size_t)got;
    }
    *out_buf = buf; *out_len = len;
}
static DWORD WINAPI taut_win32_drain_thread(LPVOID param) {
    TautWin32DrainCtx* c = (TautWin32DrainCtx*)param; taut_win32_drain_handle(c->h, &c->buf, &c->len); return 0;
}
#endif

int64_t taut_sys_exec_args(int64_t prog, int64_t args_list) {
    const char* p = taut_text_cstr(prog);
    TautObj* lh = (TautObj*)(uintptr_t)args_list;
    int64_t argc = lh ? lh->len : 0;
    if (g_exec_stderr_buf) { free(g_exec_stderr_buf); g_exec_stderr_buf = NULL; g_exec_stderr_len = 0; }
#if !defined(_WIN32)
    char* stack_argv[32];
    char** argv = ((size_t)(argc + 2) <= 32) ? stack_argv : (char**)malloc(sizeof(char*) * (size_t)(argc + 2));
    argv[0] = (char*)p;
    for (int64_t i = 0; i < argc; i++) argv[i + 1] = (char*)taut_text_cstr(lh->fields[i]);
    argv[argc + 1] = NULL;
    int out_pipe[2], err_pipe[2];
    if (pipe(out_pipe) != 0 || pipe(err_pipe) != 0) {
        TAUT_SET_EXEC_EXIT_CODE(-1);
        if (argv != stack_argv) free(argv);
        return taut_text_new(0, 0);
    }
    pid_t pid = fork();
    if (pid == 0) {
        dup2(out_pipe[1], STDOUT_FILENO); dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[0]); close(out_pipe[1]); close(err_pipe[0]); close(err_pipe[1]);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(out_pipe[1]); close(err_pipe[1]);
    size_t out_len = 0, err_len = 0; char* out_buf = NULL; char* err_buf = NULL;
    TAUT_ENTER_BLOCKING();
    taut_drain_pipes(out_pipe[0], err_pipe[0], &out_buf, &out_len, &err_buf, &err_len);
    g_exec_stderr_buf = err_buf; g_exec_stderr_len = err_len;
    close(out_pipe[0]); close(err_pipe[0]);
    int st = 0;
    if (pid > 0) {
        while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
        TAUT_SET_EXEC_EXIT_CODE(WIFEXITED(st) ? WEXITSTATUS(st) : -1);
    } else TAUT_SET_EXEC_EXIT_CODE(-1);
    TAUT_EXIT_BLOCKING();
    if (argv != stack_argv) free(argv);
    int64_t res = taut_text_new((int64_t)(uintptr_t)out_buf, (int64_t)out_len);
    free(out_buf);
    return res;
#else
    char* cmdline = NULL; size_t cmd_len = 0, cmd_cap = 0;
    int ok = taut_win32_append_arg(&cmdline, &cmd_len, &cmd_cap, p, 1);
    for (int64_t i = 0; ok && i < argc; i++) ok = taut_win32_append_arg(&cmdline, &cmd_len, &cmd_cap, taut_text_cstr(lh->fields[i]), 0);
    if (!ok) { free(cmdline); TAUT_SET_EXEC_EXIT_CODE(-1); return taut_text_new(0, 0); }
    SECURITY_ATTRIBUTES sa = { sizeof(sa), NULL, TRUE };
    HANDLE out_r = NULL, out_w = NULL, err_r = NULL, err_w = NULL;
    if (!CreatePipe(&out_r, &out_w, &sa, 0) || !CreatePipe(&err_r, &err_w, &sa, 0)) {
        if (out_r) CloseHandle(out_r); if (out_w) CloseHandle(out_w);
        if (err_r) CloseHandle(err_r); if (err_w) CloseHandle(err_w);
        free(cmdline); TAUT_SET_EXEC_EXIT_CODE(-1); return taut_text_new(0, 0);
    }
    SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0); SetHandleInformation(err_r, HANDLE_FLAG_INHERIT, 0);
    STARTUPINFOA si; ZeroMemory(&si, sizeof(si)); si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES; si.hStdInput = GetStdHandle(STD_INPUT_HANDLE); si.hStdOutput = out_w; si.hStdError = err_w;
    PROCESS_INFORMATION pi; ZeroMemory(&pi, sizeof(pi));
    TAUT_ENTER_BLOCKING();
    BOOL created = CreateProcessA(NULL, cmdline, NULL, NULL, TRUE, 0, NULL, NULL, &si, &pi);
    CloseHandle(out_w); CloseHandle(err_w); free(cmdline);
    if (!created) { CloseHandle(out_r); CloseHandle(err_r); TAUT_SET_EXEC_EXIT_CODE(-1); TAUT_EXIT_BLOCKING(); return taut_text_new(0, 0); }
    TautWin32DrainCtx err_ctx = { err_r, NULL, 0 };
    HANDLE err_th = CreateThread(NULL, 0, taut_win32_drain_thread, &err_ctx, 0, NULL);
    char* out_buf = NULL; size_t out_len = 0;
    taut_win32_drain_handle(out_r, &out_buf, &out_len);
    if (err_th) { WaitForSingleObject(err_th, INFINITE); CloseHandle(err_th); }
    else taut_win32_drain_handle(err_r, &err_ctx.buf, &err_ctx.len);
    CloseHandle(out_r); CloseHandle(err_r);
    WaitForSingleObject(pi.hProcess, INFINITE);
    DWORD exit_code = 1; if (!GetExitCodeProcess(pi.hProcess, &exit_code)) exit_code = (DWORD)-1;
    CloseHandle(pi.hProcess); CloseHandle(pi.hThread);
    TAUT_SET_EXEC_EXIT_CODE((int64_t)(int32_t)exit_code);
    g_exec_stderr_buf = err_ctx.buf; g_exec_stderr_len = err_ctx.len;
    TAUT_EXIT_BLOCKING();
    int64_t res = taut_text_new((int64_t)(uintptr_t)out_buf, (int64_t)out_len);
    free(out_buf);
    return res;
#endif
}

/* ===== Legacy C11 / Cranelift JIT OS & Filesystem PAL ===== */
static char* taut_os_strdup(const char* s) {
    size_t n = strlen(s); char* o = (char*)malloc(n + 1); if (o) memcpy(o, s, n + 1); return o;
}
static int64_t taut_os_make_bytes(const uint8_t* data, size_t n) {
    int64_t words = ((int64_t)n + 7) / 8;
    TautObj* obj = taut_rc_alloc_raw(10, (int64_t)n, words < 1 ? 1 : words);
    if (n > 0 && data) memcpy(obj->fields, data, n);
    return (int64_t)(uintptr_t)obj;
}
static int64_t taut_os_empty_text_list(void) {
    TautObj* empty = taut_rc_alloc_raw(4, 0, 1);
    empty->rc_mask = UINT64_MAX;
    return (int64_t)(uintptr_t)empty;
}
static char* taut_os_read_all_fp(FILE* f, size_t* out_len) {
    size_t cap = 4096, len = 0, n; char* buf = (char*)malloc(cap);
    if (!buf) { *out_len = 0; return NULL; }
    while ((n = fread(buf + len, 1, cap - len, f)) > 0) {
        len += n;
        if (len == cap) { cap *= 2; char* nb = (char*)realloc(buf, cap); if (!nb) { free(buf); *out_len = 0; return NULL; } buf = nb; }
    }
    *out_len = len; return buf;
}
static int taut_mkdir_one(const char* p) {
#if defined(_WIN32)
    return _mkdir(p);
#else
    return mkdir(p, 0755);
#endif
}
static int taut_mkdir_p_slice(const char* path, size_t len) {
    if (!path || len == 0) return 0;
    while (len > 1 && (path[len - 1] == '/' || path[len - 1] == '\\')) len--;
    char stack_buf[512]; char* tmp = (len < sizeof(stack_buf)) ? stack_buf : (char*)malloc(len + 1);
    if (!tmp) return 0;
    memcpy(tmp, path, len); tmp[len] = '\0';
    for (char* p = tmp + 1; *p; p++) {
        if (*p == '/' || *p == '\\') {
            char saved = *p; *p = '\0';
            if (!(len >= 2 && p == tmp + 2 && tmp[1] == ':')) (void)taut_mkdir_one(tmp);
            *p = saved;
        }
    }
    int ok = (taut_mkdir_one(tmp) == 0 || errno == EEXIST);
    if (tmp != stack_buf) free(tmp);
    return ok;
}
static void taut_ensure_parent_dirs(const char* p) {
    if (!p) return;
    const char* slash = NULL;
    for (const char* c = p; *c; c++) if (*c == '/' || *c == '\\') slash = c;
    if (slash && slash != p) taut_mkdir_p_slice(p, (size_t)(slash - p));
}
static int64_t taut_os_write_std(FILE* out, int64_t s) {
    if (s == 0) return 0;
    TautObj* hdr = (TautObj*)(uintptr_t)s;
    if (hdr->len > 0) { fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, out); fflush(out); }
    return hdr->len;
}
int64_t taut_sys_write_stdout(int64_t s) { return taut_os_write_std(stdout, s); }
int64_t taut_sys_write_stderr(int64_t s) { return taut_os_write_std(stderr, s); }

int64_t taut_sys_read_line(void) {
    size_t cap = 256, len = 0; char* buf = (char*)malloc(cap); int ch;
    while ((ch = fgetc(stdin)) != EOF && ch != '\n') {
        if (len + 1 >= cap) { cap *= 2; buf = (char*)realloc(buf, cap); }
        buf[len++] = (char)ch;
    }
    if (ch == EOF && len == 0) { g_stdin_eof = 1; free(buf); return taut_text_new(0, 0); }
    g_stdin_eof = 0;
    if (len > 0 && buf[len - 1] == '\r') len--;
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf); return res;
}
int64_t taut_sys_is_eof(void) { return g_stdin_eof ? 1 : 0; }
int64_t taut_sys_file_ok(void) { return g_file_ok ? 1 : 0; }
int64_t taut_sys_env(int64_t key) {
    const char* v = getenv(taut_text_cstr(key));
    return v ? taut_text_new((int64_t)(uintptr_t)v, (int64_t)strlen(v)) : taut_text_new(0, 0);
}
int64_t taut_sys_set_env(int64_t key, int64_t val) {
    if (key == 0) return 0;
    TautObj* kh = (TautObj*)(uintptr_t)key;
    if (kh->len <= 0 || memchr((const void*)kh->fields, 0, (size_t)kh->len)) return 0;
    if (val != 0) { TautObj* vh = (TautObj*)(uintptr_t)val; if (vh->len > 0 && memchr((const void*)vh->fields, 0, (size_t)vh->len)) return 0; }
    const char* k = taut_text_cstr(key), *v = taut_text_cstr(val);
    if (k[0] == '\0' || strchr(k, '=') != NULL) return 0;
#if defined(_WIN32)
    return _putenv_s(k, v) == 0 ? 1 : 0;
#else
    return setenv(k, v, 1) == 0 ? 1 : 0;
#endif
}
int64_t taut_sys_cwd(void) {
    char buf[4096];
    return taut_os_getcwd(buf, sizeof(buf)) ? taut_text_new((int64_t)(uintptr_t)buf, (int64_t)strlen(buf)) : taut_text_new((int64_t)(uintptr_t)".", 1);
}
static int64_t taut_os_write_whole_file(int64_t path, int64_t obj) {
    const char* p = taut_text_cstr(path); taut_ensure_parent_dirs(p);
    FILE* f = fopen(p, "wb");
    if (!f) { g_file_ok = 0; return 0; }
    int ok = 1;
    if (obj != 0) { TautObj* h = (TautObj*)(uintptr_t)obj; if (h->len > 0) ok = fwrite((const void*)h->fields, 1, (size_t)h->len, f) == (size_t)h->len; }
    if (fclose(f) != 0) ok = 0;
    g_file_ok = ok; return ok ? 1 : 0;
}
int64_t taut_sys_write_file(int64_t path, int64_t content) { return taut_os_write_whole_file(path, content); }
int64_t taut_sys_fs_write_file_bytes(int64_t path, int64_t data) { return taut_os_write_whole_file(path, data); }

int64_t taut_sys_read_file(int64_t path) {
    FILE* f = fopen(taut_text_cstr(path), "rb");
    if (!f) {
        g_file_ok = 0;
        const char* m = strerror(errno);
        return taut_text_new((int64_t)(uintptr_t)m, (int64_t)strlen(m));
    }
    size_t len = 0; char* buf = taut_os_read_all_fp(f, &len); fclose(f);
    g_file_ok = 1;
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf); return res;
}
int64_t taut_sys_fs_read_file_bytes(int64_t path) {
    FILE* f = fopen(taut_text_cstr(path), "rb");
    if (!f) { g_file_ok = 0; return taut_os_make_bytes(NULL, 0); }
    size_t len = 0; char* buf = taut_os_read_all_fp(f, &len); fclose(f);
    g_file_ok = 1;
    int64_t res = taut_os_make_bytes((const uint8_t*)buf, len);
    free(buf); return res;
}

int64_t taut_sys_exec(int64_t cmd) {
    const char* c = taut_text_cstr(cmd); size_t clen = strlen(c);
    char ws[512]; char* wrapped = (clen + 16 <= sizeof(ws)) ? ws : (char*)malloc(clen + 16);
    snprintf(wrapped, clen + 16, "%s 2>&1", c);
    TAUT_ENTER_BLOCKING();
    FILE* fp = taut_os_popen(wrapped, "r");
    if (wrapped != ws) free(wrapped);
    if (!fp) { TAUT_EXIT_BLOCKING(); g_exec_exit_code = -1; return taut_text_new(0, 0); }
    size_t len = 0; char* buf = taut_os_read_all_fp(fp, &len);
    int st = taut_os_pclose(fp);
    TAUT_EXIT_BLOCKING();
#if defined(_WIN32)
    g_exec_exit_code = st >= 0 ? (int64_t)st : -1;
#else
    g_exec_exit_code = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
#endif
    int64_t res = taut_text_new((int64_t)(uintptr_t)buf, (int64_t)len);
    free(buf); return res;
}
int64_t taut_sys_exec_exit_code(void) { return g_exec_exit_code; }
int64_t taut_sys_exec_stderr(void) {
    return (g_exec_stderr_buf && g_exec_stderr_len > 0) ? taut_text_new((int64_t)(uintptr_t)g_exec_stderr_buf, (int64_t)g_exec_stderr_len) : taut_text_new(0, 0);
}

int64_t taut_sys_fs_open(int64_t path, int64_t mode) {
    const char* p = taut_text_cstr(path), *m = taut_text_cstr(mode), *cm = NULL;
    if (!strcmp(m, "r") || !strcmp(m, "rb")) cm = "rb";
    else if (!strcmp(m, "w") || !strcmp(m, "wb")) cm = "wb";
    else if (!strcmp(m, "a") || !strcmp(m, "ab")) cm = "ab";
    else if (!strcmp(m, "rw") || !strcmp(m, "r+") || !strcmp(m, "r+b") || !strcmp(m, "rwc")) cm = "r+b";
    else if (!strcmp(m, "c") || !strcmp(m, "w+") || !strcmp(m, "w+b")) cm = "w+b";
    FILE* fp = cm ? fopen(p, cm) : NULL;
    if (!fp && !strcmp(m, "rwc")) fp = fopen(p, "w+b");
    if (!fp) return -1;
    TAUT_OS_FILES_LOCK();
    for (int i = 1; i < TAUT_MAX_OPEN_FILES; i++) {
        if (!g_open_files[i]) { g_open_files[i] = fp; TAUT_OS_FILES_UNLOCK(); return (int64_t)i; }
    }
    TAUT_OS_FILES_UNLOCK(); fclose(fp); return -1;
}
int64_t taut_sys_fs_read_bytes(int64_t fd, int64_t max_bytes) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES || max_bytes <= 0) return taut_os_make_bytes(NULL, 0);
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    if (!fp) { TAUT_OS_FILES_UNLOCK(); return taut_os_make_bytes(NULL, 0); }
    size_t cap = (size_t)(max_bytes > 16777216 ? 16777216 : max_bytes);
    uint8_t* buf = (uint8_t*)malloc(cap);
    size_t n = buf ? fread(buf, 1, cap, fp) : 0;
    TAUT_OS_FILES_UNLOCK();
    int64_t out = taut_os_make_bytes(buf, n); free(buf); return out;
}
int64_t taut_sys_fs_write_bytes(int64_t fd, int64_t data_obj) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES || data_obj == 0) return -1;
    TautObj* hdr = (TautObj*)(uintptr_t)data_obj;
    if (hdr->len <= 0) return 0;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    int64_t n = fp ? (int64_t)fwrite((const void*)hdr->fields, 1, (size_t)hdr->len, fp) : -1;
    TAUT_OS_FILES_UNLOCK();
    return n;
}
int64_t taut_sys_fs_read_ptr(int64_t fd, uint8_t* dst, int64_t max_bytes) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES || max_bytes < 0) return -1;
    if (max_bytes == 0) return 0;
    if (!dst) return -1;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    int64_t n = fp ? (int64_t)fread(dst, 1, (size_t)(max_bytes > 16777216 ? 16777216 : max_bytes), fp) : -1;
    TAUT_OS_FILES_UNLOCK();
    return n;
}
int64_t taut_sys_fs_write_ptr(int64_t fd, const uint8_t* src, int64_t count) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES || count < 0) return -1;
    if (count == 0) return 0;
    if (!src) return -1;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    int64_t n = fp ? (int64_t)fwrite(src, 1, (size_t)count, fp) : -1;
    TAUT_OS_FILES_UNLOCK();
    return n;
}
int64_t taut_sys_fs_seek(int64_t fd, int64_t offset, int64_t whence) {
    int w = whence == 0 ? SEEK_SET : (whence == 1 ? SEEK_CUR : (whence == 2 ? SEEK_END : -1));
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES || w < 0) return -1;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd];
    int64_t pos = -1;
    if (fp) {
#if defined(_WIN32)
        if (_fseeki64(fp, offset, w) == 0) pos = (int64_t)_ftelli64(fp);
#else
        if (fseeko(fp, (off_t)offset, w) == 0) pos = (int64_t)ftello(fp);
#endif
    }
    TAUT_OS_FILES_UNLOCK();
    return pos;
}
int64_t taut_sys_fs_flush(int64_t fd) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES) return 0;
    TAUT_OS_FILES_LOCK();
    int ok = (g_open_files[fd] && fflush(g_open_files[fd]) == 0) ? 1 : 0;
    TAUT_OS_FILES_UNLOCK();
    return ok;
}
int64_t taut_sys_fs_close(int64_t fd) {
    if (fd < 1 || fd >= TAUT_MAX_OPEN_FILES) return 0;
    TAUT_OS_FILES_LOCK();
    FILE* fp = g_open_files[fd]; g_open_files[fd] = NULL;
    TAUT_OS_FILES_UNLOCK();
    return (fp && fclose(fp) == 0) ? 1 : 0;
}

int64_t taut_sys_fs_exists(int64_t p)     { TAUT_STAT_STRUCT st; return TAUT_STAT_FN(taut_text_cstr(p), &st) == 0 ? 1 : 0; }
int64_t taut_sys_fs_is_dir(int64_t p)     { TAUT_STAT_STRUCT st; return (TAUT_STAT_FN(taut_text_cstr(p), &st) == 0 && S_ISDIR(st.st_mode)) ? 1 : 0; }
int64_t taut_sys_fs_is_file(int64_t p)    { TAUT_STAT_STRUCT st; return (TAUT_STAT_FN(taut_text_cstr(p), &st) == 0 && S_ISREG(st.st_mode)) ? 1 : 0; }
int64_t taut_sys_fs_file_size(int64_t p)  { TAUT_STAT_STRUCT st; return TAUT_STAT_FN(taut_text_cstr(p), &st) == 0 ? (int64_t)st.st_size : -1; }
int64_t taut_sys_fs_mtime_ms(int64_t p)   { TAUT_STAT_STRUCT st; return TAUT_STAT_FN(taut_text_cstr(p), &st) == 0 ? ((int64_t)st.st_mtime * 1000LL) : -1; }
int64_t taut_sys_fs_mkdir_all(int64_t p)  { const char* s = taut_text_cstr(p); return taut_mkdir_p_slice(s, strlen(s)) ? 1 : 0; }
int64_t taut_sys_fs_remove_file(int64_t p){ return remove(taut_text_cstr(p)) == 0 ? 1 : 0; }
int64_t taut_sys_fs_rename(int64_t a, int64_t b) { return rename(taut_text_cstr(a), taut_text_cstr(b)) == 0 ? 1 : 0; }

static int taut_rm_rf(const char* path) {
#if !defined(_WIN32)
    struct stat st;
    if (lstat(path, &st) != 0) return 0;
    if (!S_ISDIR(st.st_mode)) return unlink(path) == 0;
    DIR* d = opendir(path); if (!d) return 0;
    struct dirent* ent; int ok = 1;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        size_t cl = strlen(path) + strlen(ent->d_name) + 2;
        char cs[512]; char* ch = cl <= sizeof(cs) ? cs : (char*)malloc(cl);
        snprintf(ch, cl, "%s/%s", path, ent->d_name);
        if (!taut_rm_rf(ch)) ok = 0;
        if (ch != cs) free(ch);
    }
    closedir(d); return rmdir(path) == 0 && ok;
#else
    DWORD attr = GetFileAttributesA(path);
    if (attr == INVALID_FILE_ATTRIBUTES) return 0;
    if (!(attr & FILE_ATTRIBUTE_DIRECTORY)) return DeleteFileA(path) != 0;
    size_t pl = strlen(path); char ps[512]; char* pat = (pl + 4 <= sizeof(ps)) ? ps : (char*)malloc(pl + 4);
    snprintf(pat, pl + 4, "%s\\*", path);
    WIN32_FIND_DATAA fd; HANDLE h = FindFirstFileA(pat, &fd); if (pat != ps) free(pat);
    int ok = 1;
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (!strcmp(fd.cFileName, ".") || !strcmp(fd.cFileName, "..")) continue;
            size_t cl = pl + strlen(fd.cFileName) + 2; char cs[512]; char* ch = cl <= sizeof(cs) ? cs : (char*)malloc(cl);
            snprintf(ch, cl, "%s\\%s", path, fd.cFileName);
            if (!taut_rm_rf(ch)) ok = 0;
            if (ch != cs) free(ch);
        } while (FindNextFileA(h, &fd));
        FindClose(h);
    }
    return RemoveDirectoryA(path) != 0 && ok;
#endif
}
int64_t taut_sys_fs_remove_dir_all(int64_t path) { return taut_rm_rf(taut_text_cstr(path)) ? 1 : 0; }

static int taut_cstr_cmp(const void* a, const void* b) { return strcmp(*(const char* const*)a, *(const char* const*)b); }
static int64_t taut_os_names_to_list(char** names, size_t n) {
    if (n > 1) qsort(names, n, sizeof(char*), taut_cstr_cmp);
    TautObj* list = taut_rc_alloc_raw(4, (int64_t)n, (int64_t)(n > 0 ? n : 1));
    list->rc_mask = UINT64_MAX;
    for (size_t i = 0; i < n; i++) { list->fields[i] = taut_text_new((int64_t)(uintptr_t)names[i], (int64_t)strlen(names[i])); free(names[i]); }
    free(names);
    return (int64_t)(uintptr_t)list;
}
#if !defined(_WIN32)
static int64_t taut_os_read_dir_handle(DIR* d) {
    size_t cap = 16, n = 0; char** names = (char**)malloc(sizeof(char*) * cap);
    if (d) {
        struct dirent* ent;
        while ((ent = readdir(d)) != NULL) {
            if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
            if (n == cap) { cap *= 2; names = (char**)realloc(names, sizeof(char*) * cap); }
            names[n++] = taut_os_strdup(ent->d_name);
        }
        closedir(d);
    }
    return taut_os_names_to_list(names, n);
}
#endif
int64_t taut_sys_fs_read_dir(int64_t path) {
    const char* p = taut_text_cstr(path);
#if !defined(_WIN32)
    return taut_os_read_dir_handle(opendir(p));
#else
    size_t cap = 16, n = 0, pl = strlen(p); char** names = (char**)malloc(sizeof(char*) * cap);
    char ps[512]; char* pat = (pl + 4 <= sizeof(ps)) ? ps : (char*)malloc(pl + 4);
    snprintf(pat, pl + 4, "%s\\*", p);
    WIN32_FIND_DATAA fd; HANDLE h = FindFirstFileA(pat, &fd); if (pat != ps) free(pat);
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (!strcmp(fd.cFileName, ".") || !strcmp(fd.cFileName, "..")) continue;
            if (n == cap) { cap *= 2; names = (char**)realloc(names, sizeof(char*) * cap); }
            names[n++] = taut_os_strdup(fd.cFileName);
        } while (FindNextFileA(h, &fd));
        FindClose(h);
    }
    return taut_os_names_to_list(names, n);
#endif
}

int64_t taut_sys_fs_last_errno(void) { return g_fs_last_errno; }
int64_t taut_sys_fs_errno_kind(int64_t err) {
    switch ((int)err) {
        case 0: return 0;
        case ENOENT: return 1; case EACCES: return 2; case EEXIST: return 3; case EISDIR: return 4;
        case ENOTDIR: return 5; case ENOTEMPTY: return 6;
#ifdef ELOOP
        case ELOOP: return 7;
#endif
        case EINVAL: return 8; case EBADF: return 9; case EPERM: return 10; case ENOSYS: return 11;
        case ENAMETOOLONG: return 12; case EXDEV: return 13; case EROFS: return 14; case ESPIPE: return 15;
        default: return 16;
    }
}

static int64_t taut_os_stat_to_list(int ok, const TAUT_STAT_STRUCT* st) {
    TautObj* list = taut_rc_alloc_raw(4, 10, 10);
    if (!ok || !st) { memset(list->fields, 0, 10 * sizeof(int64_t)); return (int64_t)(uintptr_t)list; }
    int64_t ftype = S_ISREG(st->st_mode) ? 1 : (S_ISDIR(st->st_mode) ? 2 : 0);
#if !defined(_WIN32) && defined(S_ISLNK)
    if (S_ISLNK(st->st_mode)) ftype = 3;
#endif
#if defined(__APPLE__)
    int64_t at = (int64_t)st->st_atimespec.tv_sec * 1000000000LL + (int64_t)st->st_atimespec.tv_nsec;
    int64_t mt = (int64_t)st->st_mtimespec.tv_sec * 1000000000LL + (int64_t)st->st_mtimespec.tv_nsec;
    int64_t ct = (int64_t)st->st_ctimespec.tv_sec * 1000000000LL + (int64_t)st->st_ctimespec.tv_nsec;
#elif defined(_WIN32)
    int64_t at = (int64_t)st->st_atime * 1000000000LL, mt = (int64_t)st->st_mtime * 1000000000LL, ct = (int64_t)st->st_ctime * 1000000000LL;
#else
    int64_t at = (int64_t)st->st_atim.tv_sec * 1000000000LL + (int64_t)st->st_atim.tv_nsec;
    int64_t mt = (int64_t)st->st_mtim.tv_sec * 1000000000LL + (int64_t)st->st_mtim.tv_nsec;
    int64_t ct = (int64_t)st->st_ctim.tv_sec * 1000000000LL + (int64_t)st->st_ctim.tv_nsec;
#endif
    list->fields[0] = 1; list->fields[1] = (int64_t)st->st_dev; list->fields[2] = (int64_t)st->st_ino;
    list->fields[3] = (int64_t)st->st_nlink; list->fields[4] = (int64_t)st->st_mode; list->fields[5] = (int64_t)st->st_size;
    list->fields[6] = at; list->fields[7] = mt; list->fields[8] = ct; list->fields[9] = ftype;
    return (int64_t)(uintptr_t)list;
}

#if !defined(_WIN32)
static inline int taut_decode_dirfd(int64_t dir_fd) { return dir_fd == -100 ? AT_FDCWD : (int)dir_fd; }
#endif

int64_t taut_sys_fs_openat(int64_t dir_fd, int64_t path, int64_t flags, int64_t mode) {
    const char* p = taut_text_cstr(path);
    int64_t acc = flags & 3;
#if !defined(_WIN32)
    int of = (acc == 1 ? O_WRONLY : (acc == 2 ? O_RDWR : O_RDONLY)) | ((flags & 4) ? O_CREAT : 0) | ((flags & 8) ? O_TRUNC : 0)
        | ((flags & 16) ? O_APPEND : 0) | ((flags & 32) ? O_EXCL : 0);
#  ifdef O_DIRECTORY
    if (flags & 64) of |= O_DIRECTORY;
#  endif
#  ifdef O_NOFOLLOW
    if (flags & 128) of |= O_NOFOLLOW;
#  endif
#  ifdef O_NONBLOCK
    if (flags & 256) of |= O_NONBLOCK;
#  endif
    int fd = openat(taut_decode_dirfd(dir_fd), p, of, (mode_t)(mode > 0 ? mode : 0644));
#else
    if (dir_fd != -100 || (flags & (64 | 128))) { TAUT_SET_FS_ERRNO(ENOSYS); return -1; }
    int of = _O_BINARY | (acc == 1 ? _O_WRONLY : (acc == 2 ? _O_RDWR : _O_RDONLY)) | ((flags & 4) ? _O_CREAT : 0)
        | ((flags & 8) ? _O_TRUNC : 0) | ((flags & 16) ? _O_APPEND : 0) | ((flags & 32) ? _O_EXCL : 0);
    int fd = _open(p, of, (mode <= 0 || (mode & 0200)) ? (_S_IREAD | _S_IWRITE) : _S_IREAD);
#endif
    TAUT_SET_FS_ERRNO(fd < 0 ? errno : 0);
    return (int64_t)fd;
}

int64_t taut_sys_fs_close_fd(int64_t fd) {
#if !defined(_WIN32)
    int rc = close((int)fd);
#else
    int rc = _close((int)fd);
#endif
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
}
int64_t taut_sys_fs_read_fd(int64_t fd, int64_t max_bytes) {
    if (fd < 0 || max_bytes <= 0) { g_fs_last_errno = fd < 0 ? EBADF : 0; return taut_os_make_bytes(NULL, 0); }
    size_t cap = (size_t)(max_bytes > 16777216 ? 16777216 : max_bytes);
    uint8_t* buf = (uint8_t*)malloc(cap);
    if (!buf) { g_fs_last_errno = ENOMEM; return taut_os_make_bytes(NULL, 0); }
#if !defined(_WIN32)
    ssize_t n = read((int)fd, buf, cap);
#else
    int n = _read((int)fd, buf, (unsigned int)cap);
#endif
    if (n < 0) { g_fs_last_errno = (int64_t)errno; free(buf); return taut_os_make_bytes(NULL, 0); }
    g_fs_last_errno = 0; int64_t out = taut_os_make_bytes(buf, (size_t)n); free(buf); return out;
}
int64_t taut_sys_fs_write_fd(int64_t fd, int64_t data_obj) {
    if (fd < 0 || data_obj == 0) { g_fs_last_errno = fd < 0 ? EBADF : EINVAL; return -1; }
    TautObj* hdr = (TautObj*)(uintptr_t)data_obj;
    if (hdr->len <= 0) { g_fs_last_errno = 0; return 0; }
#if !defined(_WIN32)
    ssize_t n = write((int)fd, (const void*)hdr->fields, (size_t)hdr->len);
#else
    int n = _write((int)fd, (const void*)hdr->fields, (unsigned int)hdr->len);
#endif
    g_fs_last_errno = n < 0 ? (int64_t)errno : 0; return n < 0 ? -1 : (int64_t)n;
}
int64_t taut_sys_fs_lseek_fd(int64_t fd, int64_t offset, int64_t whence) {
    int w = whence == 0 ? SEEK_SET : (whence == 1 ? SEEK_CUR : (whence == 2 ? SEEK_END : -1));
    if (fd < 0 || w < 0) { g_fs_last_errno = fd < 0 ? EBADF : EINVAL; return -1; }
#if !defined(_WIN32)
    int64_t pos = (int64_t)lseek((int)fd, (off_t)offset, w);
#else
    int64_t pos = _lseeki64((int)fd, offset, w);
#endif
    g_fs_last_errno = pos < 0 ? (int64_t)errno : 0; return pos < 0 ? -1 : pos;
}
int64_t taut_sys_fs_fstatat_raw(int64_t dir_fd, int64_t path, int64_t flags) {
    const char* p = taut_text_cstr(path); TAUT_STAT_STRUCT st; memset(&st, 0, sizeof(st));
#if !defined(_WIN32)
    int rc = fstatat(taut_decode_dirfd(dir_fd), p, &st, (flags & 1) ? AT_SYMLINK_NOFOLLOW : 0);
#else
    (void)flags; int rc = (dir_fd == -100) ? _stat64(p, &st) : (errno = ENOSYS, -1);
#endif
    TAUT_SET_FS_ERRNO(rc < 0 ? errno : 0); return taut_os_stat_to_list(rc == 0, &st);
}
int64_t taut_sys_fs_fstat_raw(int64_t fd) {
    TAUT_STAT_STRUCT st; memset(&st, 0, sizeof(st));
#if !defined(_WIN32)
    int rc = fstat((int)fd, &st);
#else
    int rc = _fstat64((int)fd, &st);
#endif
    TAUT_SET_FS_ERRNO(rc < 0 ? errno : 0); return taut_os_stat_to_list(rc == 0, &st);
}

int64_t taut_sys_fs_symlinkat(int64_t target, int64_t dir_fd, int64_t linkpath) {
#if !defined(_WIN32)
    int rc = symlinkat(taut_text_cstr(target), taut_decode_dirfd(dir_fd), taut_text_cstr(linkpath));
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#else
    (void)target; (void)dir_fd; (void)linkpath; g_fs_last_errno = ENOSYS; return -1;
#endif
}
int64_t taut_sys_fs_readlinkat(int64_t dir_fd, int64_t path) {
#if !defined(_WIN32)
    char buf[4096]; ssize_t n = readlinkat(taut_decode_dirfd(dir_fd), taut_text_cstr(path), buf, sizeof(buf) - 1);
    g_fs_last_errno = n < 0 ? (int64_t)errno : 0;
    return n < 0 ? taut_text_new(0, 0) : taut_text_new((int64_t)(uintptr_t)buf, (int64_t)n);
#else
    (void)dir_fd; (void)path; g_fs_last_errno = ENOSYS; return taut_text_new(0, 0);
#endif
}
int64_t taut_sys_fs_linkat(int64_t od, int64_t op, int64_t nd, int64_t np, int64_t flags) {
#if !defined(_WIN32)
    int rc = linkat(taut_decode_dirfd(od), taut_text_cstr(op), taut_decode_dirfd(nd), taut_text_cstr(np), (flags & 4) ? AT_SYMLINK_FOLLOW : 0);
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#else
    (void)od; (void)op; (void)nd; (void)np; (void)flags; g_fs_last_errno = ENOSYS; return -1;
#endif
}
int64_t taut_sys_fs_unlinkat(int64_t dir_fd, int64_t path, int64_t flags) {
    const char* p = taut_text_cstr(path);
#if !defined(_WIN32)
    int rc = unlinkat(taut_decode_dirfd(dir_fd), p, (flags & 2) ? AT_REMOVEDIR : 0);
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#else
    if (dir_fd != -100) { g_fs_last_errno = ENOSYS; return -1; }
    int rc = (flags & 2) ? _rmdir(p) : _unlink(p);
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#endif
}
int64_t taut_sys_fs_mkdirat(int64_t dir_fd, int64_t path, int64_t mode) {
    const char* p = taut_text_cstr(path);
#if !defined(_WIN32)
    int rc = mkdirat(taut_decode_dirfd(dir_fd), p, (mode_t)(mode > 0 ? mode : 0755));
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#else
    (void)mode;
    if (dir_fd != -100) { g_fs_last_errno = ENOSYS; return -1; }
    int rc = _mkdir(p); g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#endif
}
int64_t taut_sys_fs_renameat(int64_t od, int64_t op, int64_t nd, int64_t np) {
#if !defined(_WIN32)
    int rc = renameat(taut_decode_dirfd(od), taut_text_cstr(op), taut_decode_dirfd(nd), taut_text_cstr(np));
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#else
    if (od != -100 || nd != -100) { g_fs_last_errno = ENOSYS; return -1; }
    int rc = rename(taut_text_cstr(op), taut_text_cstr(np)); g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#endif
}
int64_t taut_sys_fs_utimensat(int64_t dir_fd, int64_t path, int64_t at, int64_t mt, int64_t flags) {
#if !defined(_WIN32)
    struct timespec ts[2];
    int64_t ns[2] = { at, mt };
    for (int i = 0; i < 2; i++) {
        if (ns[i] == -1)      { ts[i].tv_sec = 0; ts[i].tv_nsec = UTIME_OMIT; }
        else if (ns[i] == -2) { ts[i].tv_sec = 0; ts[i].tv_nsec = UTIME_NOW; }
        else                  { ts[i].tv_sec = (time_t)(ns[i] / 1000000000LL); ts[i].tv_nsec = (long)(ns[i] % 1000000000LL); }
    }
    int rc = utimensat(taut_decode_dirfd(dir_fd), taut_text_cstr(path), ts, (flags & 1) ? AT_SYMLINK_NOFOLLOW : 0);
    g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#else
    (void)dir_fd; (void)path; (void)at; (void)mt; (void)flags; g_fs_last_errno = ENOSYS; return -1;
#endif
}
int64_t taut_sys_fs_ftruncate(int64_t fd, int64_t size) {
    if (fd < 0 || size < 0) { g_fs_last_errno = fd < 0 ? EBADF : EINVAL; return -1; }
#if !defined(_WIN32)
    int rc = ftruncate((int)fd, (off_t)size); g_fs_last_errno = rc < 0 ? (int64_t)errno : 0; return (int64_t)rc;
#else
    errno_t rc = _chsize_s((int)fd, size); g_fs_last_errno = rc ? (int64_t)rc : 0; return rc ? -1 : 0;
#endif
}
int64_t taut_sys_fs_readdir_fd(int64_t dir_fd) {
#if !defined(_WIN32)
    int dfd = dup((int)dir_fd);
    if (dfd < 0) { TAUT_SET_FS_ERRNO(errno); return taut_os_empty_text_list(); }
    DIR* d = fdopendir(dfd);
    if (!d) { int e = errno; close(dfd); TAUT_SET_FS_ERRNO(e); return taut_os_empty_text_list(); }
    rewinddir(d); TAUT_SET_FS_ERRNO(0);
    return taut_os_read_dir_handle(d);
#else
    (void)dir_fd; TAUT_SET_FS_ERRNO(ENOSYS); return taut_os_empty_text_list();
#endif
}

int64_t taut_sys_args(void) {
    int argc = g_taut_saved_argc; char** argv = g_taut_saved_argv;
#if defined(__APPLE__)
    if (argc <= 0 || !argv) { int* ap = _NSGetArgc(); char*** av = _NSGetArgv(); if (ap && av && *ap > 0 && *av) { argc = *ap; argv = *av; } }
#elif defined(_WIN32)
    if (argc <= 0 || !argv) { int* ap = __p___argc(); char*** av = __p___argv(); if (ap && av && *ap > 0 && *av) { argc = *ap; argv = *av; } }
#elif defined(__linux__)
    if (argc <= 0 || !argv) {
        FILE* fp = fopen("/proc/self/cmdline", "rb");
        if (fp) {
            size_t len = 0; char* buf = taut_os_read_all_fp(fp, &len); fclose(fp);
            if (buf && len > 0) {
                size_t count = 0;
                for (size_t i = 0; i < len; i++) if (buf[i] == '\0') count++;
                if (buf[len - 1] != '\0') count++;
                TautObj* list = taut_rc_alloc_raw(4, (int64_t)count, (int64_t)(count > 0 ? count : 1));
                list->rc_mask = UINT64_MAX;
                size_t pos = 0, idx = 0;
                while (pos < len && idx < count) {
                    size_t end = pos; while (end < len && buf[end] != '\0') end++;
                    list->fields[idx++] = taut_text_new((int64_t)(uintptr_t)(buf + pos), (int64_t)(end - pos));
                    pos = end + 1;
                }
                free(buf); return (int64_t)(uintptr_t)list;
            }
            free(buf);
        }
    }
#endif
    if (argc <= 0 || !argv) return taut_os_empty_text_list();
    TautObj* list = taut_rc_alloc_raw(4, (int64_t)argc, (int64_t)argc);
    list->rc_mask = UINT64_MAX;
    for (int i = 0; i < argc; i++) {
        const char* s = argv[i] ? argv[i] : "";
        list->fields[i] = taut_text_new((int64_t)(uintptr_t)s, (int64_t)strlen(s));
    }
    return (int64_t)(uintptr_t)list;
}

int64_t taut_sys_random_bytes(int64_t n) {
    if (n < 0 || n > 67108864) { TAUT_SET_FS_ERRNO(EINVAL); return taut_os_make_bytes(NULL, 0); }
    if (n == 0) { TAUT_SET_FS_ERRNO(0); return taut_os_make_bytes(NULL, 0); }
    int64_t words = (n + 7) / 8;
    TautObj* obj = taut_rc_alloc_raw(10, n, words < 1 ? 1 : words);
    if (!obj) { TAUT_SET_FS_ERRNO(ENOMEM); return taut_os_make_bytes(NULL, 0); }
    uint8_t* dst = (uint8_t*)obj->fields;
    int ok = 1, err = 0;
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    arc4random_buf(dst, (size_t)n);
#elif defined(_WIN32)
    if (BCryptGenRandom(NULL, (PUCHAR)dst, (ULONG)n, BCRYPT_USE_SYSTEM_PREFERRED_RNG) != 0) { ok = 0; err = EIO; }
#else
    size_t got = 0;
#  if defined(__linux__)
    int use_urandom = 0;
    while (got < (size_t)n) {
        ssize_t r = getrandom(dst + got, (size_t)n - got, 0);
        if (r > 0) got += (size_t)r;
        else if (r < 0 && errno == EINTR) continue;
        else if (r < 0 && errno == ENOSYS) { use_urandom = 1; break; }
        else { ok = 0; err = r < 0 ? errno : EIO; break; }
    }
    if (use_urandom)
#  endif
    {
        int fd = open("/dev/urandom", O_RDONLY);
        if (fd < 0) { ok = 0; err = errno; }
        else {
            while (got < (size_t)n) {
                ssize_t r = read(fd, dst + got, (size_t)n - got);
                if (r > 0) got += (size_t)r;
                else if (r < 0 && errno == EINTR) continue;
                else { ok = 0; err = r < 0 ? errno : EIO; break; }
            }
            close(fd);
        }
    }
#endif
    if (!ok) { taut_rc_dec((int64_t)(uintptr_t)obj); TAUT_SET_FS_ERRNO(err ? err : EIO); return taut_os_make_bytes(NULL, 0); }
    TAUT_SET_FS_ERRNO(0);
    return (int64_t)(uintptr_t)obj;
}
#endif /* !TAUT_OS_INCLUDED && !TAUT_RT_PURE_TAUT_PAL */

#ifndef TAUT_SHUTDOWN_SIGNALS_INCLUDED
#define TAUT_SHUTDOWN_SIGNALS_INCLUDED 1
#include <signal.h>
#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
static volatile sig_atomic_t g_taut_shutdown_flag = 0;
static BOOL WINAPI taut_win_ctrl_handler(DWORD ctrl_type) {
    if (ctrl_type == CTRL_C_EVENT || ctrl_type == CTRL_BREAK_EVENT || ctrl_type == CTRL_CLOSE_EVENT || ctrl_type == CTRL_SHUTDOWN_EVENT) { g_taut_shutdown_flag = 1; return TRUE; }
    return FALSE;
}
int64_t taut_sys_install_shutdown_signals(void) { return SetConsoleCtrlHandler(taut_win_ctrl_handler, TRUE) ? 1 : 0; }
#else
static volatile sig_atomic_t g_taut_shutdown_flag = 0;
static void taut_posix_shutdown_handler(int signo) { (void)signo; g_taut_shutdown_flag = 1; }
int64_t taut_sys_install_shutdown_signals(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = taut_posix_shutdown_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    return (sigaction(SIGINT, &sa, NULL) == 0 && sigaction(SIGTERM, &sa, NULL) == 0) ? 1 : 0;
}
#endif
int64_t taut_sys_shutdown_requested(void) { return g_taut_shutdown_flag != 0 ? 1 : 0; }
int64_t taut_sys_reset_shutdown_flag(void) { g_taut_shutdown_flag = 0; return 0; }
#endif /* TAUT_SHUTDOWN_SIGNALS_INCLUDED */
