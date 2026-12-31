/* packaging/windows/win_spawn_shim.c
 *
 * MinGW / Windows native shim for Pure-Taut Stage-3 compiler `cli_s1.o`.
 * Linked on Windows x86_64 & ARM64 with:
 *   -Wl,--wrap=__mir_os_spawn_capture
 *
 * Replaces the POSIX fork/pipe/execvp/waitpid implementation of
 * `__mir_os_spawn_capture` inside `cli_s1.o` with a real Win32
 * CreatePipe + CreateProcessA + concurrent CreateThread pipe-draining
 * implementation matching Taut's 16-byte headered Perceus Text ABI.
 *
 * Also supplies fail-closed POSIX stubs for `pipe`/`fork`/`waitpid`
 * referenced only by the unreachable `__real___mir_os_spawn_capture` body.
 */

#ifdef _WIN32

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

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

int64_t __wrap___mir_os_spawn_capture(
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

/* Unreachable POSIX stubs referenced only by wrapped `__real___mir_os_spawn_capture`. */
int pipe(int fds[2]) {
    (void)fds;
    return -1;
}

int fork(void) {
    return -1;
}

int waitpid(int pid, int *status, int options) {
    (void)pid;
    (void)status;
    (void)options;
    return -1;
}

#endif /* _WIN32 */
