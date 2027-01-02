/* packaging/windows/win_spawn_shim.c
 *
 * Native Windows (MSVC & MinGW, x86_64 & ARM64) PAL shim for Pure-Taut
 * Stage-3 compiler `cli_s1.o` (`tautc.exe`).
 *
 * Provides:
 *   1. `__mir_os_spawn_capture` via Win32 `CreatePipe` + `CreateProcessA` +
 *      concurrent `CreateThread` stdout/stderr draining matching Taut's
 *      16-byte headered Perceus `Text` ABI.
 *   2. `opendir` / `readdir` / `closedir` via Win32 `GetFileAttributesA` +
 *      `FindFirstFileA` / `FindNextFileA` / `FindClose` with `d_name` at
 *      exact byte offset 21 (`_Static_assert`) matching `kbc_os_abi.taut`.
 *   3. `gettimeofday` via `GetSystemTimeAsFileTime` (`int64_t sec` @ +0,
 *      `int32_t usec` @ +8) matching `build_os_now_ms` / `build_os_now_ns`.
 *   4. 64-bit sign-extended `read` / `write` and `close` / `mkdir` / `unlink`
 *      / `getcwd` forwarding cleanly to MSVC UCRT `_read` / `_write` /
 *      `_close` / `_mkdir` / `_unlink` / `_getcwd`.
 *   5. Fail-closed stubs for unreachable POSIX symbols (`pipe`, `fork`,
 *      `dup2`, `execvp`, `waitpid`) if referenced by unpatched objects.
 */

#ifdef _WIN32

#ifdef __MINGW32__
#define NO_OLDNAMES 1
#endif
#define _CRT_DECLARE_NONSTDC_NAMES 0
#define _CRT_NONSTDC_NO_DEPRECATE 1
#define _CRT_SECURE_NO_WARNINGS 1
#define WIN32_LEAN_AND_MEAN

#include <windows.h>
#include <direct.h>
#include <errno.h>
#include <fcntl.h>
#include <io.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Prevent MSVC/UCRT invalid-parameter fast-fail (0xC0000409) on POSIX-style probes like
 * `fopen("", "rb")`, `_close(-1)`, or `_read(-1, ...)` so UCRT returns NULL/-1 + errno. */
#if defined(_MSC_VER) || defined(_UCRT)
static void taut_win_invalid_param_handler(
    const wchar_t *expr,
    const wchar_t *func,
    const wchar_t *file,
    unsigned int line,
    uintptr_t reserved
) {
    (void)expr;
    (void)func;
    (void)file;
    (void)line;
    (void)reserved;
}

static void taut_win_init_crt(void) {
    _set_invalid_parameter_handler(taut_win_invalid_param_handler);
    _set_abort_behavior(0, _WRITE_ABORT_MSG | _CALL_REPORTFAULT);
}

#if defined(__clang__) || defined(__GNUC__)
__attribute__((constructor, used)) static void taut_win_init_crt_ctor(void) {
    taut_win_init_crt();
}
#elif defined(_MSC_VER)
#pragma section(".CRT$XCU", read)
__declspec(allocate(".CRT$XCU")) void (*taut_win_init_crt_ptr)(void) = taut_win_init_crt;
#endif
#endif

extern int64_t __mir_list_len(void *list_ptr);
extern int64_t __mir_list_get(void *list_ptr, int64_t idx);
extern void __mir_text_rc_dec(char *text_ptr);
extern void __mir_rc_stat_alloc(void);

#define KBC_OBJ_META_TEXT 360287970189639680LL

static char *taut_alloc_text(const char *data, size_t len) {
    char *raw = (char *)malloc(len + 17);
    if (!raw) {
        return NULL;
    }
    *(int64_t *)(raw + 0) = 1;
    *(int64_t *)(raw + 8) = KBC_OBJ_META_TEXT;
    __mir_rc_stat_alloc();
    if (len > 0 && data) {
        memcpy(raw + 16, data, len);
    }
    raw[16 + len] = '\0';
    return raw + 16;
}

typedef struct {
    char *buf;
    size_t len;
    size_t cap;
} StrBuf;

static int sb_reserve(StrBuf *sb, size_t extra) {
    if (sb->len + extra + 1 <= sb->cap) {
        return 1;
    }
    size_t ncap = sb->cap ? sb->cap * 2 : 256;
    while (ncap < sb->len + extra + 1) {
        ncap *= 2;
    }
    char *nb = (char *)realloc(sb->buf, ncap);
    if (!nb) {
        return 0;
    }
    sb->buf = nb;
    sb->cap = ncap;
    return 1;
}

static int sb_push_bytes(StrBuf *sb, const char *s, size_t n) {
    if (!sb_reserve(sb, n)) {
        return 0;
    }
    if (n > 0) {
        memcpy(sb->buf + sb->len, s, n);
        sb->len += n;
    }
    sb->buf[sb->len] = '\0';
    return 1;
}

static int sb_push_ch(StrBuf *sb, char c) {
    return sb_push_bytes(sb, &c, 1);
}

/* Quote one argument per Microsoft CommandLineToArgvW rules. */
static int sb_push_win_arg(StrBuf *sb, const char *arg) {
    if (!arg) {
        arg = "";
    }
    int need_quotes = (*arg == '\0');
    for (const char *p = arg; *p; ++p) {
        if (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\v' || *p == '"') {
            need_quotes = 1;
            break;
        }
    }
    if (!need_quotes) {
        return sb_push_bytes(sb, arg, strlen(arg));
    }
    if (!sb_push_ch(sb, '"')) {
        return 0;
    }
    size_t bs = 0;
    for (const char *p = arg; *p; ++p) {
        if (*p == '\\') {
            bs++;
        } else if (*p == '"') {
            for (size_t k = 0; k < bs * 2 + 1; ++k) {
                if (!sb_push_ch(sb, '\\')) return 0;
            }
            if (!sb_push_ch(sb, '"')) return 0;
            bs = 0;
        } else {
            for (size_t k = 0; k < bs; ++k) {
                if (!sb_push_ch(sb, '\\')) return 0;
            }
            bs = 0;
            if (!sb_push_ch(sb, *p)) return 0;
        }
    }
    for (size_t k = 0; k < bs * 2; ++k) {
        if (!sb_push_ch(sb, '\\')) return 0;
    }
    return sb_push_ch(sb, '"');
}

typedef struct {
    HANDLE pipe_read;
    StrBuf out;
} DrainCtx;

static DWORD WINAPI drain_pipe_thread(LPVOID param) {
    DrainCtx *ctx = (DrainCtx *)param;
    char tmp[4096];
    DWORD nread = 0;
    while (ReadFile(ctx->pipe_read, tmp, (DWORD)sizeof(tmp), &nread, NULL) && nread > 0) {
        if (!sb_push_bytes(&ctx->out, tmp, (size_t)nread)) {
            break;
        }
    }
    CloseHandle(ctx->pipe_read);
    return 0;
}

int64_t __mir_os_spawn_capture(
    const char *prog,
    void *args_list,
    char **out_slot,
    char **err_slot
) {
    if (!prog || !prog[0]) {
        return -1;
    }

    int64_t nargs = args_list ? __mir_list_len(args_list) : 0;
    StrBuf cmd = {0};

    /* Map POSIX `/bin/sh -c <cmd>` fallback to `cmd.exe /c <cmd>` on Windows. */
    int use_cmd_shell = 0;
    if (strcmp(prog, "/bin/sh") == 0 && nargs >= 2) {
        const char *a0 = (const char *)(uintptr_t)__mir_list_get(args_list, 0);
        if (a0 && strcmp(a0, "-c") == 0) {
            use_cmd_shell = 1;
        }
    }

    if (use_cmd_shell) {
        const char *shell_cmd = (const char *)(uintptr_t)__mir_list_get(args_list, 1);
        if (!sb_push_bytes(&cmd, "cmd.exe /c ", 11) ||
            !sb_push_bytes(&cmd, shell_cmd ? shell_cmd : "", shell_cmd ? strlen(shell_cmd) : 0)) {
            free(cmd.buf);
            return -1;
        }
    } else {
        if (!sb_push_win_arg(&cmd, prog)) {
            free(cmd.buf);
            return -1;
        }
        for (int64_t i = 0; i < nargs; ++i) {
            const char *arg = (const char *)(uintptr_t)__mir_list_get(args_list, i);
            if (!sb_push_ch(&cmd, ' ') || !sb_push_win_arg(&cmd, arg ? arg : "")) {
                free(cmd.buf);
                return -1;
            }
        }
    }

    SECURITY_ATTRIBUTES sa;
    ZeroMemory(&sa, sizeof(sa));
    sa.nLength = sizeof(sa);
    sa.bInheritHandle = TRUE;

    HANDLE out_r = NULL, out_w = NULL;
    HANDLE err_r = NULL, err_w = NULL;
    if (!CreatePipe(&out_r, &out_w, &sa, 0)) {
        free(cmd.buf);
        return -1;
    }
    SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0);

    if (!CreatePipe(&err_r, &err_w, &sa, 0)) {
        CloseHandle(out_r);
        CloseHandle(out_w);
        free(cmd.buf);
        return -1;
    }
    SetHandleInformation(err_r, HANDLE_FLAG_INHERIT, 0);

    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    ZeroMemory(&si, sizeof(si));
    ZeroMemory(&pi, sizeof(pi));
    si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
    si.hStdOutput = out_w;
    si.hStdError = err_w;

    BOOL ok = CreateProcessA(
        NULL,
        cmd.buf,
        NULL,
        NULL,
        TRUE,
        0,
        NULL,
        NULL,
        &si,
        &pi
    );

    CloseHandle(out_w);
    CloseHandle(err_w);
    free(cmd.buf);

    if (!ok) {
        CloseHandle(out_r);
        CloseHandle(err_r);
        return -1;
    }

    DrainCtx out_ctx;
    DrainCtx err_ctx;
    ZeroMemory(&out_ctx, sizeof(out_ctx));
    ZeroMemory(&err_ctx, sizeof(err_ctx));
    out_ctx.pipe_read = out_r;
    err_ctx.pipe_read = err_r;

    HANDLE t_out = CreateThread(NULL, 0, drain_pipe_thread, &out_ctx, 0, NULL);
    HANDLE t_err = CreateThread(NULL, 0, drain_pipe_thread, &err_ctx, 0, NULL);

    WaitForSingleObject(pi.hProcess, INFINITE);
    if (t_out) {
        WaitForSingleObject(t_out, INFINITE);
        CloseHandle(t_out);
    } else {
        drain_pipe_thread(&out_ctx);
    }
    if (t_err) {
        WaitForSingleObject(t_err, INFINITE);
        CloseHandle(t_err);
    } else {
        drain_pipe_thread(&err_ctx);
    }

    DWORD exit_code = 1;
    GetExitCodeProcess(pi.hProcess, &exit_code);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);

    char *new_out = taut_alloc_text(out_ctx.out.buf, out_ctx.out.len);
    char *new_err = taut_alloc_text(err_ctx.out.buf, err_ctx.out.len);
    free(out_ctx.out.buf);
    free(err_ctx.out.buf);

    if (out_slot && new_out) {
        char *old_out = *out_slot;
        *out_slot = new_out;
        if (old_out) {
            __mir_text_rc_dec(old_out);
        }
    }
    if (err_slot && new_err) {
        char *old_err = *err_slot;
        *err_slot = new_err;
        if (old_err) {
            __mir_text_rc_dec(old_err);
        }
    }

    return (int64_t)exit_code;
}

/* Directory traversal matching `kbc_os_abi.taut` (`dirent_name_off == 21`). */
struct taut_win_dirent {
    uint8_t pad[21];
    char d_name[MAX_PATH];
};

_Static_assert(offsetof(struct taut_win_dirent, d_name) == 21,
               "taut_win_dirent.d_name offset must equal 21");

typedef struct {
    HANDLE handle;
    int first;
    int done;
    WIN32_FIND_DATAA data;
    struct taut_win_dirent ent;
} TautWinDir;

void *opendir(const char *path) {
    if (!path || !path[0]) {
        return NULL;
    }
    DWORD attrs = GetFileAttributesA(path);
    if (attrs == INVALID_FILE_ATTRIBUTES || !(attrs & FILE_ATTRIBUTE_DIRECTORY)) {
        return NULL;
    }
    size_t len = strlen(path);
    char *pattern = (char *)malloc(len + 4);
    if (!pattern) {
        return NULL;
    }
    memcpy(pattern, path, len);
    if (len > 0 && pattern[len - 1] != '\\' && pattern[len - 1] != '/') {
        pattern[len++] = '\\';
    }
    pattern[len++] = '*';
    pattern[len] = '\0';

    TautWinDir *d = (TautWinDir *)calloc(1, sizeof(TautWinDir));
    if (!d) {
        free(pattern);
        return NULL;
    }
    d->handle = FindFirstFileA(pattern, &d->data);
    free(pattern);
    if (d->handle == INVALID_HANDLE_VALUE) {
        if (GetLastError() == ERROR_FILE_NOT_FOUND) {
            d->done = 1;
            return d;
        }
        free(d);
        return NULL;
    }
    d->first = 1;
    d->done = 0;
    return d;
}

void *readdir(void *dir_raw) {
    TautWinDir *d = (TautWinDir *)dir_raw;
    if (!d || d->done) {
        return NULL;
    }
    if (d->first) {
        d->first = 0;
    } else if (!FindNextFileA(d->handle, &d->data)) {
        d->done = 1;
        return NULL;
    }
    strncpy(d->ent.d_name, d->data.cFileName, MAX_PATH - 1);
    d->ent.d_name[MAX_PATH - 1] = '\0';
    return &d->ent;
}

int closedir(void *dir_raw) {
    TautWinDir *d = (TautWinDir *)dir_raw;
    if (!d) {
        return -1;
    }
    if (d->handle != INVALID_HANDLE_VALUE) {
        FindClose(d->handle);
    }
    free(d);
    return 0;
}

/* Wall-clock time matching `build_os_now_ms`/`build_os_now_ns` (`int64_t sec` @ +0, `int32_t usec` @ +8). */
int gettimeofday(void *tv_raw, void *tz) {
    (void)tz;
    if (!tv_raw) {
        return -1;
    }
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    uint64_t t100ns = ((uint64_t)ft.dwHighDateTime << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t epoch_delta = 116444736000000000ULL;
    uint64_t unix_100ns = (t100ns >= epoch_delta) ? (t100ns - epoch_delta) : 0ULL;
    *(int64_t *)((char *)tv_raw + 0) = (int64_t)(unix_100ns / 10000000ULL);
    *(int32_t *)((char *)tv_raw + 8) = (int32_t)((unix_100ns % 10000000ULL) / 10ULL);
    return 0;
}

/* 64-bit sign-extended I/O & filesystem wrappers over MSVC UCRT. */
int64_t read(int fd, void *buf, size_t n) {
    if (fd < 0 || (!buf && n > 0)) {
        errno = EBADF;
        return -1;
    }
    unsigned int chunk = (n > (size_t)INT_MAX) ? (unsigned int)INT_MAX : (unsigned int)n;
    return (int64_t)_read(fd, buf, chunk);
}

int64_t write(int fd, const void *buf, size_t n) {
    if (fd < 0 || (!buf && n > 0)) {
        errno = EBADF;
        return -1;
    }
    unsigned int chunk = (n > (size_t)INT_MAX) ? (unsigned int)INT_MAX : (unsigned int)n;
    return (int64_t)_write(fd, buf, chunk);
}

int close(int fd) {
    if (fd < 0) {
        errno = EBADF;
        return -1;
    }
    return _close(fd);
}

int mkdir(const char *path, int mode) {
    (void)mode;
    if (!path || !path[0]) {
        errno = ENOENT;
        return -1;
    }
    return _mkdir(path);
}

int unlink(const char *path) {
    if (!path || !path[0]) {
        errno = ENOENT;
        return -1;
    }
    return _unlink(path);
}

char *getcwd(char *buf, size_t size) {
    int cap = (size > (size_t)INT_MAX) ? INT_MAX : (int)size;
    return _getcwd(buf, cap);
}

/* Fail-closed stubs for unreachable POSIX symbols in unpatched objects. */
int pipe(int fds[2]) {
    (void)fds;
    return -1;
}

int fork(void) {
    return -1;
}

int dup2(int oldfd, int newfd) {
    (void)oldfd;
    (void)newfd;
    return -1;
}

int execvp(const char *file, char *const argv[]) {
    (void)file;
    (void)argv;
    return -1;
}

int waitpid(int pid, int *status, int options) {
    (void)pid;
    (void)status;
    (void)options;
    return -1;
}

int fchmod(int fd, int mode) {
    (void)fd;
    (void)mode;
    return 0;
}

int lstat(const char *path, void *buf) {
    if (!path || !path[0] || !buf) {
        errno = ENOENT;
        return -1;
    }
    DWORD attrs = GetFileAttributesA(path);
    if (attrs == INVALID_FILE_ATTRIBUTES) {
        errno = ENOENT;
        return -1;
    }
    memset(buf, 0, 256);
    uint16_t mode = 0100644; /* S_IFREG | 0644 */
    if ((attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0) {
        mode = 0120777; /* S_IFLNK | 0777 */
    } else if ((attrs & FILE_ATTRIBUTE_DIRECTORY) != 0) {
        mode = 0040755; /* S_IFDIR | 0755 */
    }
    /* Matches kbc_os_abi.taut non-Linux layout: lstat_mode_off = 4, lstat_mode_u16 = true. */
    *(uint16_t *)((char *)buf + 4) = mode;
    return 0;
}

/* Unreachable extern stubs emitted in COFF symtab for unused KBC runtime slots. */
void *__mir_os_getenv_unused(const char *name) {
    (void)name;
    return NULL;
}

int __mir_os_setenv_unused(const char *name, const char *val) {
    (void)name;
    (void)val;
    return -1;
}

int __mir_os_utimensat_unused(int dirfd, const char *path, const void *times, int flags) {
    (void)dirfd;
    (void)path;
    (void)times;
    (void)flags;
    return 0;
}

void __mir_os_drain_fd_stub(int out_fd, int err_fd, void *out_res, void *err_res) {
    (void)out_fd;
    (void)err_fd;
    (void)out_res;
    (void)err_res;
}

int __mir_os_poll_unused(void *fds, int nfds, int timeout) {
    (void)fds;
    (void)nfds;
    (void)timeout;
    return -1;
}

void *__mir_os_vmem_alloc_unused(void *p, int64_t n) {
    (void)p;
    (void)n;
    return NULL;
}

int __mir_os_vmem_protect_unused(void *p, int64_t n, int prot) {
    (void)p;
    (void)n;
    (void)prot;
    return -1;
}

int __mir_os_vmem_free_unused(void *p, int64_t n) {
    (void)p;
    (void)n;
    return -1;
}

void __mir_os_vmem_jit_wp_unused(int enable) {
    (void)enable;
}

void __mir_os_vmem_icache_unused(void *p, int64_t n) {
    (void)p;
    (void)n;
}

void *__mir_unit_enum_at(int64_t idx) {
    (void)idx;
    return NULL;
}

int64_t __mir_ptr_read8(const void *p, int64_t off) {
    (void)p;
    (void)off;
    return 0;
}

int64_t __mir_ptr_read16(const void *p, int64_t off) {
    (void)p;
    (void)off;
    return 0;
}

int64_t __mir_ptr_read32(const void *p, int64_t off) {
    (void)p;
    (void)off;
    return 0;
}

int64_t __mir_ptr_read64(const void *p, int64_t off) {
    (void)p;
    (void)off;
    return 0;
}

void __mir_ptr_write8(void *p, int64_t off, int64_t v) {
    (void)p;
    (void)off;
    (void)v;
}

void __mir_ptr_write16(void *p, int64_t off, int64_t v) {
    (void)p;
    (void)off;
    (void)v;
}

void __mir_ptr_write32(void *p, int64_t off, int64_t v) {
    (void)p;
    (void)off;
    (void)v;
}

void __mir_ptr_write64(void *p, int64_t off, int64_t v) {
    (void)p;
    (void)off;
    (void)v;
}

int64_t __mir_mmio_read8(const void *p) {
    (void)p;
    return 0;
}

int64_t __mir_mmio_read16(const void *p) {
    (void)p;
    return 0;
}

int64_t __mir_mmio_read32(const void *p) {
    (void)p;
    return 0;
}

int64_t __mir_mmio_read64(const void *p) {
    (void)p;
    return 0;
}

void __mir_mmio_write8(void *p, int64_t v) {
    (void)p;
    (void)v;
}

void __mir_mmio_write16(void *p, int64_t v) {
    (void)p;
    (void)v;
}

void __mir_mmio_write32(void *p, int64_t v) {
    (void)p;
    (void)v;
}

void __mir_mmio_write64(void *p, int64_t v) {
    (void)p;
    (void)v;
}

void __mir_atomic_fence(void) {}

int64_t __mir_atomic_load64(const void *p) {
    (void)p;
    return 0;
}

void __mir_atomic_store64(void *p, int64_t v) {
    (void)p;
    (void)v;
}

int64_t __mir_atomic_xchg64(void *p, int64_t v) {
    (void)p;
    (void)v;
    return 0;
}

int64_t __mir_atomic_add64(void *p, int64_t v) {
    (void)p;
    (void)v;
    return 0;
}

int64_t __mir_atomic_cas64(void *p, int64_t expected, int64_t desired) {
    (void)p;
    (void)expected;
    (void)desired;
    return 0;
}

void *__mir_ptr_add(void *p, int64_t off) {
    return (char *)p + off;
}

/* Native Windows PAL implementations / fail-closed stubs for `std.os.fs` POSIX `*at` ABI. */
static void taut_win_fill_stat_from_attrs(
    void *buf,
    DWORD attrs,
    uint64_t size,
    uint64_t nlink,
    uint64_t ino,
    FILETIME atime,
    FILETIME mtime,
    FILETIME ctime
) {
    memset(buf, 0, 256);
    uint16_t mode = 0100644;
    if ((attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0) {
        mode = 0120777;
    } else if ((attrs & FILE_ATTRIBUTE_DIRECTORY) != 0) {
        mode = 0040755;
    }
    const uint64_t epoch_delta = 116444736000000000ULL;
    uint64_t a100 = ((uint64_t)atime.dwHighDateTime << 32) | (uint64_t)atime.dwLowDateTime;
    uint64_t m100 = ((uint64_t)mtime.dwHighDateTime << 32) | (uint64_t)mtime.dwLowDateTime;
    uint64_t c100 = ((uint64_t)ctime.dwHighDateTime << 32) | (uint64_t)ctime.dwLowDateTime;
    uint64_t au = (a100 >= epoch_delta) ? (a100 - epoch_delta) : 0ULL;
    uint64_t mu = (m100 >= epoch_delta) ? (m100 - epoch_delta) : 0ULL;
    uint64_t cu = (c100 >= epoch_delta) ? (c100 - epoch_delta) : 0ULL;
    /* Matches `kbc_os_fs_abi.taut` non-Linux 144-byte `struct stat` layout. */
    *(uint16_t *)((char *)buf + 4) = mode;
    *(uint16_t *)((char *)buf + 6) = (uint16_t)(nlink > 65535ULL ? 65535ULL : (nlink ? nlink : 1ULL));
    *(uint64_t *)((char *)buf + 8) = ino;
    *(int64_t *)((char *)buf + 32) = (int64_t)(au / 10000000ULL);
    *(int64_t *)((char *)buf + 40) = (int64_t)((au % 10000000ULL) * 100ULL);
    *(int64_t *)((char *)buf + 48) = (int64_t)(mu / 10000000ULL);
    *(int64_t *)((char *)buf + 56) = (int64_t)((mu % 10000000ULL) * 100ULL);
    *(int64_t *)((char *)buf + 64) = (int64_t)(cu / 10000000ULL);
    *(int64_t *)((char *)buf + 72) = (int64_t)((cu % 10000000ULL) * 100ULL);
    *(int64_t *)((char *)buf + 96) = (int64_t)size;
}

int taut_win_openat(int dirfd, const char *path, int flags, int mode) {
    (void)mode;
    if (dirfd != -100 || !path || !path[0]) {
        errno = (dirfd != -100) ? ENOSYS : ENOENT;
        return -1;
    }
    int acc = flags & 3;
    int of = _O_BINARY | ((acc == 1) ? _O_WRONLY : (acc == 2 ? _O_RDWR : _O_RDONLY));
    if (flags & 4) of |= _O_CREAT;
    if (flags & 8) of |= _O_TRUNC;
    if (flags & 16) of |= _O_APPEND;
    if (flags & 32) of |= _O_EXCL;
    return _open(path, of, 0600);
}

int taut_win_fstat(int fd, void *buf) {
    if (fd < 0 || !buf) {
        errno = EBADF;
        return -1;
    }
    intptr_t osfh = _get_osfhandle(fd);
    if (osfh == -1) {
        errno = EBADF;
        return -1;
    }
    BY_HANDLE_FILE_INFORMATION info;
    if (!GetFileInformationByHandle((HANDLE)osfh, &info)) {
        errno = EBADF;
        return -1;
    }
    uint64_t sz = ((uint64_t)info.nFileSizeHigh << 32) | (uint64_t)info.nFileSizeLow;
    uint64_t ino = ((uint64_t)info.nFileIndexHigh << 32) | (uint64_t)info.nFileIndexLow;
    taut_win_fill_stat_from_attrs(
        buf, info.dwFileAttributes, sz, (uint64_t)info.nNumberOfLinks, ino,
        info.ftLastAccessTime, info.ftLastWriteTime, info.ftCreationTime
    );
    return 0;
}

int taut_win_fstatat(int dirfd, const char *path, void *buf, int flags) {
    (void)flags;
    if (dirfd != -100 || !path || !path[0] || !buf) {
        errno = (dirfd != -100) ? ENOSYS : ENOENT;
        return -1;
    }
    WIN32_FILE_ATTRIBUTE_DATA fad;
    if (!GetFileAttributesExA(path, GetFileExInfoStandard, &fad)) {
        errno = ENOENT;
        return -1;
    }
    uint64_t sz = ((uint64_t)fad.nFileSizeHigh << 32) | (uint64_t)fad.nFileSizeLow;
    taut_win_fill_stat_from_attrs(
        buf, fad.dwFileAttributes, sz, 1ULL, 0ULL,
        fad.ftLastAccessTime, fad.ftLastWriteTime, fad.ftCreationTime
    );
    return 0;
}

int64_t taut_win_lseek(int fd, int64_t offset, int whence) {
    if (fd < 0) {
        errno = EBADF;
        return -1;
    }
    return _lseeki64(fd, offset, whence);
}

int taut_win_linkat(int old_dirfd, const char *old_path, int new_dirfd, const char *new_path, int flags) {
    (void)old_dirfd;
    (void)old_path;
    (void)new_dirfd;
    (void)new_path;
    (void)flags;
    errno = ENOSYS;
    return -1;
}

int taut_win_mkdirat(int dirfd, const char *path, int mode) {
    (void)mode;
    if (dirfd != -100 || !path || !path[0]) {
        errno = (dirfd != -100) ? ENOSYS : ENOENT;
        return -1;
    }
    return _mkdir(path);
}

int taut_win_symlinkat(const char *target, int dirfd, const char *linkpath) {
    (void)target;
    (void)dirfd;
    (void)linkpath;
    errno = ENOSYS;
    return -1;
}

int64_t taut_win_readlinkat(int dirfd, const char *path, void *buf, int64_t bufsiz) {
    (void)dirfd;
    (void)path;
    (void)buf;
    (void)bufsiz;
    errno = ENOSYS;
    return -1;
}

int taut_win_renameat(int old_dirfd, const char *old_path, int new_dirfd, const char *new_path) {
    if (old_dirfd != -100 || new_dirfd != -100 || !old_path || !new_path) {
        errno = (old_dirfd != -100 || new_dirfd != -100) ? ENOSYS : EINVAL;
        return -1;
    }
    if (MoveFileExA(old_path, new_path, MOVEFILE_REPLACE_EXISTING)) {
        return 0;
    }
    errno = ENOENT;
    return -1;
}

int taut_win_unlinkat(int dirfd, const char *path, int flags) {
    if (dirfd != -100 || !path || !path[0]) {
        errno = (dirfd != -100) ? ENOSYS : ENOENT;
        return -1;
    }
    if ((flags & 2) != 0) {
        return _rmdir(path);
    }
    return _unlink(path);
}

int taut_win_ftruncate(int fd, int64_t size) {
    if (fd < 0 || size < 0) {
        errno = (fd < 0) ? EBADF : EINVAL;
        return -1;
    }
    return (_chsize_s(fd, size) == 0) ? 0 : -1;
}

int taut_win_dup(int fd) {
    if (fd < 0) {
        errno = EBADF;
        return -1;
    }
    return _dup(fd);
}

void *taut_win_fdopendir(int fd) {
    (void)fd;
    errno = ENOSYS;
    return NULL;
}

void taut_win_rewinddir(void *d) {
    (void)d;
}

#endif /* _WIN32 */
