#!/usr/bin/env python3
"""Real Windows 11 MSVC Verification Harness over Parallels Desktop SSH (D-40).

Cross-compiles Taut AOT bundles (`windows-arm64` & `windows-x86_64`), C11 runtime +
Win32 M:N thread compat (`09_mpmc_threads`), Windows IOCP IO HAL (`taut_io_hal.h`),
GPU Windows shims (`cuda_hal.c`, `rocm_stream_shim.c`), and Kova PE-COFF `.obj`,
copies them to a live Windows 11 host via SSH/SCP, compiles & links using REAL
Microsoft Visual Studio Build Tools (`cl.exe` / `link.exe`), executes every binary
on real Windows 11, and checks bit-exact parity against the local host oracle!

Usage:
  python3 scripts/verify_windows_msvc_ssh.py [--host lijie@10.211.55.3]
"""
from __future__ import annotations

import argparse
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def find_taut_bin() -> Path:
    env = os.environ.get("TAUT_BIN")
    if env:
        return Path(env).resolve()
    p = Path.home() / ".local" / "bin" / "taut"
    if p.is_file():
        return p
    rel = ROOT / "target" / "release" / "taut"
    if rel.is_file():
        return rel
    return Path("taut")


def detect_parallels_ip() -> str:
    try:
        out = subprocess.check_output(["prlctl", "list", "-f"], text=True, stderr=subprocess.DEVNULL)
        for line in out.splitlines():
            if "running" in line and "Windows" in line:
                parts = line.split()
                if len(parts) >= 3 and parts[2] != "-":
                    return parts[2]
    except Exception:
        pass
    return "10.211.55.3"


def ssh_run(host: str, cmd: str, check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", host, cmd],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"SSH command failed (rc={proc.returncode}): {cmd}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def scp_dir(src_dir: Path, host: str, remote_dir: str) -> None:
    ssh_run(host, f'cmd /c "(if exist {remote_dir} rmdir /s /q {remote_dir}) & mkdir {remote_dir}"')
    # Stream tarball over SSH directly into Windows built-in `tar.exe` (immune to SFTP drive-letter quirks)
    tar_bytes = subprocess.check_output(["tar", "-cf", "-", "-C", str(src_dir), "."])
    proc = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", host, f'cmd /c "cd /d {remote_dir} && tar -xf -"'],
        input=tar_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"SSH tar upload failed (rc={proc.returncode}):\n{proc.stdout.decode(errors='replace')}\n{proc.stderr.decode(errors='replace')}"
        )


IOCP_STRESS_C = r"""
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "taut_io_hal.h"

typedef struct {
    TnIoEngine* io;
    const char* path;
    int tid;
    int iters;
    int errors;
    uint64_t bytes_checked;
} WorkerCtx;

static DWORD WINAPI iocp_worker(LPVOID arg) {
    WorkerCtx* c = (WorkerCtx*)arg;
    uint8_t* buf = (uint8_t*)VirtualAlloc(NULL, 65536, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    if (!buf) { c->errors++; return 1; }
    for (int it = 0; it < c->iters; it++) {
        int attach = ((c->tid + it) % 2 == 0);
        HANDLE h = tn_io_win_open_overlapped(c->path, 0);
        if (h == INVALID_HANDLE_VALUE) { c->errors++; break; }
        if (attach) {
            if (!tn_io_win_attach_iocp(c->io, h)) {
                CloseHandle(h);
                c->errors++;
                break;
            }
        }
        TnIoReq reqs[4];
        memset(reqs, 0, sizeof(reqs));
        for (int k = 0; k < 4; k++) {
            reqs[k].fd = -1;
            reqs[k].hfile = h;
            reqs[k].off = (uint64_t)((it * 4 + k) % 16) * 4096u;
            reqs[k].len = 4096u;
            reqs[k].dst = buf + (size_t)k * 4096u;
        }
        size_t got = tn_io_read_batch(c->io, reqs, 4);
        if (got != 16384u) {
            c->errors++;
        } else {
            for (int k = 0; k < 4; k++) {
                size_t page = ((size_t)(it * 4 + k)) % 16u;
                uint8_t expect = (uint8_t)((page * 37u + 11u) & 0xFFu);
                if (buf[(size_t)k * 4096u] != expect || buf[(size_t)k * 4096u + 4095u] != expect) {
                    c->errors++;
                }
            }
            c->bytes_checked += got;
        }
        if (attach) {
            tn_io_win_close_overlapped(c->io, &h);
        } else {
            CloseHandle(h);
        }
    }
    VirtualFree(buf, 0, MEM_RELEASE);
    return 0;
}

int main(void) {
    printf("[1/2] Running built-in tn_io_self_test()...\n");
    int st = tn_io_self_test();
    if (!st) {
        fprintf(stderr, "FAIL: tn_io_self_test() returned 0\n");
        return 1;
    }
    printf("  tn_io_self_test(): PASS\n");

    char tmp_dir[MAX_PATH], fpath[MAX_PATH];
    GetTempPathA(MAX_PATH, tmp_dir);
    snprintf(fpath, sizeof(fpath), "%staut_iocp_stress_%lu.bin", tmp_dir, (unsigned long)GetCurrentProcessId());
    FILE* f = fopen(fpath, "wb");
    if (!f) { fprintf(stderr, "FAIL: create test file\n"); return 2; }
    uint8_t page_buf[4096];
    for (size_t p = 0; p < 16; p++) {
        memset(page_buf, (int)((p * 37u + 11u) & 0xFFu), sizeof(page_buf));
        fwrite(page_buf, 1, sizeof(page_buf), f);
    }
    fclose(f);

    TnIoEngine io;
    if (!tn_io_init(&io, 0)) {
        fprintf(stderr, "FAIL: tn_io_init failed\n");
        DeleteFileA(fpath);
        return 3;
    }
    printf("[2/2] Running 8-thread concurrent mixed IOCP + handle-reuse stress (backend=%s)...\n",
           tn_io_backend_name(io.backend_id));

    WorkerCtx ctxs[8];
    HANDLE ths[8];
    for (int i = 0; i < 8; i++) {
        ctxs[i].io = &io;
        ctxs[i].path = fpath;
        ctxs[i].tid = i;
        ctxs[i].iters = 40;
        ctxs[i].errors = 0;
        ctxs[i].bytes_checked = 0;
        ths[i] = CreateThread(NULL, 0, iocp_worker, &ctxs[i], 0, NULL);
    }
    WaitForMultipleObjects(8, ths, TRUE, INFINITE);
    int total_err = 0;
    uint64_t total_bytes = 0;
    for (int i = 0; i < 8; i++) {
        CloseHandle(ths[i]);
        total_err += ctxs[i].errors;
        total_bytes += ctxs[i].bytes_checked;
    }
    uint64_t iocp_batches = (uint64_t)io.iocp_batches;
    uint64_t total_batches = (uint64_t)io.total_batches;
    tn_io_destroy(&io);
    DeleteFileA(fpath);

    printf("  checked=%llu bytes, total_batches=%llu, iocp_batches=%llu, errors=%d\n",
           (unsigned long long)total_bytes,
           (unsigned long long)total_batches,
           (unsigned long long)iocp_batches,
           total_err);
    if (total_err != 0 || iocp_batches == 0 || total_bytes != 8ULL * 40ULL * 16384ULL) {
        fprintf(stderr, "FAIL: IOCP stress verification failed\n");
        return 4;
    }
    printf("WINDOWS_IOCP_STRESS_PASS\n");
    return 0;
}
"""


KOVA_WIN_LIB_TAUT = r"""
import std.ffi

@ffi.export("kova_win_fib")
pub fn kova_win_fib(n Int) Int {
    if n <= 1 { n } else { kova_win_fib(n - 1) + kova_win_fib(n - 2) }
}

@ffi.export("kova_win_sum6")
pub fn kova_win_sum6(a Int, b Int, c Int, d Int, e Int, f Int) Int {
    a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6
}
"""

KOVA_WIN_MAIN_C = r"""
#include <stdio.h>
#include <stdint.h>
extern int64_t kova_win_fib(int64_t n);
extern int64_t kova_win_sum6(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f);
int main(void) {
    int64_t f = kova_win_fib(40);
    int64_t s = kova_win_sum6(10, 20, 30, 40, 50, 60);
    printf("fib40=%lld sum6=%lld\n", (long long)f, (long long)s);
    if (f != 102334155LL || s != 910LL) return 1;
    return 0;
}
"""


def local_oracle_stdout(taut: Path, src: Path, extra_flags: list[str] | None = None) -> str:
    with tempfile.TemporaryDirectory(prefix="taut_win_oracle_") as td:
        out_bin = Path(td) / "oracle"
        cmd = [str(taut), "build", str(src), "--backend", "llvm", "--opt", "O2", "-o", str(out_bin)]
        if extra_flags:
            cmd.extend(extra_flags)
        subprocess.check_call(
            cmd,
            cwd=ROOT,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            env={**os.environ, "TAUT_NO_CACHE": "1"},
        )
        p = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True)
        # First line is the benchmark checksum (skip Perceus stats line differences if any)
        lines = [ln.strip() for ln in p.stdout.splitlines() if ln.strip() and not ln.startswith("Perceus")]
        return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--host", default=f"lijie@{detect_parallels_ip()}")
    ap.add_argument("--vcvars", default=r"C:\BuildTools\VC\Auxiliary\Build\vcvarsall.bat")
    ap.add_argument("--remote-dir", default=r"C:\Users\lijie\taut_msvc_verify")
    args = ap.parse_args()

    taut = find_taut_bin()
    print(f"=== Windows 11 MSVC Real-Machine Verification via Parallels SSH ===")
    print(f"Host: {args.host} | Taut: {taut}")
    ver = ssh_run(args.host, 'cmd /c "hostname & ver & echo ARCH=%PROCESSOR_ARCHITECTURE%"').stdout.strip()
    print("Remote machine:\n  " + ver.replace("\r\n", "\n  ").replace("\n\n", "\n"))

    with tempfile.TemporaryDirectory(prefix="taut_win_stage_") as td:
        stage = Path(td)

        # 1. Stage Taut AOT bundles for Windows ARM64 (native) & Windows x86_64
        aot_cases = [
            ("01_fib_arm64", ROOT / "benchmarks/taut/01_fib.taut", "windows-arm64", "arm64", []),
            ("01_fib_x64", ROOT / "benchmarks/taut/01_fib.taut", "windows-x86_64", "amd64", []),
            ("11_hashmap_arm64", ROOT / "benchmarks/taut/11_int_hashmap.taut", "windows-arm64", "arm64", []),
            ("12_sort_arm64", ROOT / "benchmarks/taut/12_list_sort.taut", "windows-arm64", "arm64", []),
            ("16_pod_arm64", ROOT / "benchmarks/taut/16_pod_record_vec.taut", "windows-arm64", "arm64", []),
            ("09_mpmc_arm64", ROOT / "benchmarks/taut/09_mpmc_threads.taut", "windows-arm64", "arm64", ["--unchecked-overflow"]),
        ]
        oracles: dict[str, str] = {}
        print("\n[Stage 1] Cross-compiling Taut AOT bundles & collecting macOS oracle outputs...")
        for name, src, target, _arch, extra_flags in aot_cases:
            cdir = stage / name
            cdir.mkdir(parents=True)
            if str(src) not in oracles:
                oracles[str(src)] = local_oracle_stdout(taut, src, extra_flags)
            out_prefix = cdir / name
            p = subprocess.run(
                [str(taut), "build", str(src), "--backend", "llvm", "--opt", "O2", "--target", target, "-o", str(out_prefix), *extra_flags],
                cwd=ROOT,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                env={**os.environ, "TAUT_NO_CACHE": "1"},
            )
            if p.returncode != 0:
                print(f"FAIL cross-build {name} ({target}):\n{p.stdout}\n{p.stderr}")
                return 1
            produced = sorted(f.name for f in cdir.iterdir())
            print(f"  staged {name} ({target}): {produced}")

        # 2. Stage Kova PE-COFF x86_64 .obj (testing Win64 ABI 6-arg + recursion) + MSVC host wrapper
        kova_dir = stage / "kova_fib_x64"
        kova_dir.mkdir(parents=True)
        kova_src = kova_dir / "kova_win_lib.taut"
        kova_src.write_text(KOVA_WIN_LIB_TAUT, encoding="utf-8")
        kp = subprocess.run(
            [
                str(taut), "build", str(kova_src),
                "--backend", "kova", "--opt", "O2", "--target", "windows-x86_64",
                "--lib", "obj", "-o", str(kova_dir / "fib_kova.obj"),
            ],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env={**os.environ, "TAUT_NO_CACHE": "1"},
        )
        if kp.returncode != 0:
            print(f"FAIL kova PE-COFF build:\n{kp.stdout}\n{kp.stderr}")
            return 1
        (kova_dir / "host_main.c").write_text(KOVA_WIN_MAIN_C, encoding="utf-8")
        print(f"  staged kova_fib_x64 (PE-COFF .obj: {(kova_dir / 'fib_kova.obj').stat().st_size} B)")

        # 3. Stage Windows IOCP IO HAL stress harness + GPU Windows C shims (preserving ../common include layout)
        hal_dir = stage / "win_hal"
        (hal_dir / "common").mkdir(parents=True)
        (hal_dir / "cuda").mkdir(parents=True)
        (hal_dir / "rocm").mkdir(parents=True)
        shutil.copy2(ROOT / "packages/taut-gpu/common/taut_io_hal.h", hal_dir / "common/taut_io_hal.h")
        shutil.copy2(ROOT / "packages/taut-gpu/cuda/cuda_hal.c", hal_dir / "cuda/cuda_hal.c")
        shutil.copy2(ROOT / "packages/taut-gpu/rocm/rocm_stream_shim.c", hal_dir / "rocm/rocm_stream_shim.c")
        (hal_dir / "iocp_stress.c").write_text(IOCP_STRESS_C, encoding="utf-8")
        print("  staged win_hal (common/taut_io_hal.h, iocp_stress.c, cuda/cuda_hal.c, rocm/rocm_stream_shim.c)")

        print(f"\n[Stage 2] Uploading staged artifacts to {args.host}:{args.remote_dir}...")
        scp_dir(stage, args.host, args.remote_dir)

        # 4. Link and run every Taut AOT bundle using REAL MSVC cl.exe / link.exe
        print("\n[Stage 3] Linking & executing Taut AOT bundles on REAL Windows 11 MSVC...")
        results = []
        for name, src, target, arch, _extra_flags in aot_cases:
            rdir = f"{args.remote_dir}\\{name}"
            # Inspect generated files and link via MSVC cl.exe
            link_cmd = (
                f'cmd /c "call {args.vcvars} {arch} >nul && cd /d {rdir} && '
                f'cl /nologo /O2 /Fe:{name}.exe {name}.obj {name}_rt.c ws2_32.lib bcrypt.lib advapi32.lib && '
                f'{name}.exe"'
            )
            t0 = time.perf_counter()
            proc = ssh_run(args.host, link_cmd, check=False)
            dt_ms = (time.perf_counter() - t0) * 1000.0
            if proc.returncode != 0:
                print(f"  FAIL {name} ({target}): rc={proc.returncode}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
                return 1
            win_lines = [
                ln.strip()
                for ln in proc.stdout.splitlines()
                if ln.strip()
                and not ln.startswith("Perceus")
                and not ln.endswith(".c")
                and not ln.startswith("Creating library")
            ]
            win_out = "\n".join(win_lines)
            exp_out = oracles[str(src)]
            # Also check live_objects=0 if Perceus line appeared
            if "live_objects=" in proc.stdout and "live_objects=0" not in proc.stdout:
                print(f"  FAIL {name}: non-zero Perceus live_objects:\n{proc.stdout}")
                return 1
            if win_out != exp_out:
                print(f"  FAIL {name}: parity mismatch!\n  expected: {exp_out!r}\n  windows : {win_out!r}")
                return 1
            print(f"  PASS {name:<18} ({target:<14}, MSVC {arch:<5}): output matches macOS oracle ({win_out.splitlines()[0]}) [{dt_ms:.0f} ms]")
            results.append((name, "PASS"))

        # 5. Link & execute Kova PE-COFF x86_64 .obj with REAL MSVC x64!
        print("\n[Stage 4] Linking & executing Kova PE-COFF .obj on REAL Windows 11 MSVC x64...")
        krdir = f"{args.remote_dir}\\kova_fib_x64"
        kcmd = (
            f'cmd /c "call {args.vcvars} amd64 >nul && cd /d {krdir} && '
            f'cl /nologo /O2 /Fe:kova_fib.exe fib_kova.obj host_main.c && kova_fib.exe"'
        )
        kproc = ssh_run(args.host, kcmd, check=False)
        if kproc.returncode != 0:
            print(f"  FAIL kova_fib_x64:\n{kproc.stdout}\n{kproc.stderr}")
            return 1
        k_lines = [ln.strip() for ln in kproc.stdout.splitlines() if ln.strip() and not ln.endswith(".c")]
        if "fib40=102334155 sum6=910" not in "\n".join(k_lines):
            print(f"  FAIL kova_fib_x64 output mismatch: {k_lines}")
            return 1
        print(f"  PASS kova_fib_x64 (Kova PE-COFF Win64 ABI + MSVC link.exe): {k_lines[-1]}")

        # 6. Compile & execute Windows IOCP stress harness (ARM64 native + x64) & compile GPU shims with real MSVC!
        print("\n[Stage 5] Compiling & executing Windows IOCP multi-thread stress + GPU shims with REAL MSVC...")
        hrdir = f"{args.remote_dir}\\win_hal"
        for arch in ("arm64", "amd64"):
            icmd = (
                f'cmd /c "call {args.vcvars} {arch} >nul && cd /d {hrdir} && '
                f'cl /nologo /O2 /W3 /Icommon /Fe:iocp_stress_{arch}.exe iocp_stress.c && '
                f'iocp_stress_{arch}.exe"'
            )
            iproc = ssh_run(args.host, icmd, check=False)
            if iproc.returncode != 0 or "WINDOWS_IOCP_STRESS_PASS" not in iproc.stdout:
                print(f"  FAIL iocp_stress ({arch}): rc={iproc.returncode}\n{iproc.stdout}\n{iproc.stderr}")
                return 1
            summary = [ln.strip() for ln in iproc.stdout.splitlines() if "checked=" in ln or "backend=" in ln]
            print(f"  PASS iocp_stress ({arch:<5}): {' | '.join(summary)}")

        # Compile cuda_hal.c and rocm_stream_shim.c under real MSVC amd64
        for subdir, shim in (("cuda", "cuda_hal.c"), ("rocm", "rocm_stream_shim.c")):
            scmd = (
                f'cmd /c "call {args.vcvars} amd64 >nul && cd /d {hrdir}\\{subdir} && '
                f'cl /nologo /c /O2 {shim}"'
            )
            sproc = ssh_run(args.host, scmd, check=False)
            if sproc.returncode != 0:
                print(f"  FAIL MSVC compile {shim}:\n{sproc.stdout}\n{sproc.stderr}")
                return 1
            print(f"  PASS MSVC amd64 compile {shim}: 0 errors")

        # Cleanup remote temp dir
        ssh_run(args.host, f'cmd /c "rmdir /s /q {args.remote_dir}"', check=False)

    print("\n=== ALL REAL WINDOWS 11 MSVC CHECKS PASSED (100%) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
