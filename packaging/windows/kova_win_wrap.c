/* packaging/windows/kova_win_wrap.c
 *
 * Transitional 1-hop v0.9.0-seed Windows Kova wrapper (retired once
 * `v0.9.0-next.1` replaces `v0.9.0-seed`). Patches `__mir_os_spawn_capture`
 * to `extern` in-flight on `kova compile <kbc>` before delegating to the real
 * `kova.exe` (`TAUT_REAL_KOVA_BIN`) in a single compile pass.
 */

#ifdef _WIN32

#define _CRT_SECURE_NO_WARNINGS 1
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    const char *real_kova = getenv("TAUT_REAL_KOVA_BIN");
    const char *patch_py = getenv("TAUT_PATCH_WIN_KBC_PY");
    if (!real_kova || !real_kova[0]) {
        return 91;
    }
    if (argc >= 3 && strcmp(argv[1], "compile") == 0 && patch_py && patch_py[0]) {
        char pcmd[4096];
        snprintf(pcmd, sizeof(pcmd), "python %s \"%s\"", patch_py, argv[2]);
        int prc = system(pcmd);
        if (prc != 0) {
            return prc;
        }
    }
    const char *orig = GetCommandLineA();
    char *cmd = _strdup(orig ? orig : "");
    if (!cmd) {
        return 92;
    }
    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    ZeroMemory(&si, sizeof(si));
    ZeroMemory(&pi, sizeof(pi));
    si.cb = sizeof(si);
    if (!CreateProcessA(real_kova, cmd, NULL, NULL, TRUE, 0, NULL, NULL, &si, &pi)) {
        free(cmd);
        return 93;
    }
    WaitForSingleObject(pi.hProcess, INFINITE);
    DWORD ec = 1;
    GetExitCodeProcess(pi.hProcess, &ec);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);
    free(cmd);
    return (int)ec;
}

#endif /* _WIN32 */
