#!/usr/bin/env python3
"""Real Linux Native `io_uring` + `epoll` Verification via OrbStack Docker Container (D-41).

Runs on a REAL Linux kernel inside an OrbStack container (`--security-opt seccomp=unconfined`)
with ZERO mocking:
  1. Compiles and executes a comprehensive C stress harness against `packages/taut-gpu/common/taut_io_hal.h`:
     - `tn_io_self_test()`
     - Raw Linux `SYS_io_uring_setup` / `SYS_io_uring_enter` / `SYS_io_uring_register`
     - `IORING_REGISTER_BUFFERS` (`IORING_OP_READ_FIXED` zero-pin reads)
     - `IORING_REGISTER_FILES` (`IOSQE_FIXED_FILE`)
     - `TAUT_IO_URING_SQPOLL=1` (`IORING_SETUP_SQPOLL` kernel poller thread)
     - 4-thread concurrent `tn_io_read_batch` stress verifying byte-exact data integrity
  2. Cross-compiles Taut `linux-x86_64` AOT bundles (including `09_mpmc_threads`, `11_int_hashmap`,
     `16_pod_record_vec`, and a live Linux `epoll` TCP loopback reactor test) AND Kova ELF64
     `x86_64-linux` `.o`, links with real Linux `gcc`, executes inside the container, and verifies
     bit-exact parity against the local macOS host oracle + `live_objects=0`!

Usage:
  python3 scripts/verify_linux_iouring_container.py [--image rust:1.100-bookworm]
"""
from __future__ import annotations

import argparse
import os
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
    return ROOT / "target" / "release" / "taut"


IO_URING_TEST_C = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <unistd.h>
#include "taut_io_hal.h"

typedef struct {
    TnIoEngine* io;
    int fd;
    int tid;
    int iters;
    int errors;
    uint64_t bytes_checked;
} ThreadArg;

static void* uring_worker(void* p) {
    ThreadArg* a = (ThreadArg*)p;
    uint8_t* buf = NULL;
    if (posix_memalign((void**)&buf, 4096, 16384) != 0 || !buf) {
        a->errors++;
        return NULL;
    }
    for (int it = 0; it < a->iters; it++) {
        TnIoReq reqs[4];
        memset(reqs, 0, sizeof(reqs));
        for (int k = 0; k < 4; k++) {
            size_t page = (size_t)((a->tid * 7 + it * 4 + k) % 16);
            reqs[k].fd = a->fd;
            reqs[k].dst = buf + (size_t)k * 4096u;
            reqs[k].len = 4096u;
            reqs[k].off = (uint64_t)page * 4096u;
        }
        size_t got = tn_io_read_batch(a->io, reqs, 4);
        if (got != 16384u) {
            a->errors++;
            continue;
        }
        for (int k = 0; k < 4; k++) {
            size_t page = (size_t)((a->tid * 7 + it * 4 + k) % 16);
            uint8_t expect = (uint8_t)((page * 29u + 7u) & 0xFFu);
            if (buf[(size_t)k * 4096u] != expect || buf[(size_t)k * 4096u + 4095u] != expect) {
                a->errors++;
            }
        }
        a->bytes_checked += got;
    }
    free(buf);
    return NULL;
}

static int create_pattern_file(const char* path, uint8_t seed_mul, uint8_t seed_add) {
    int fd = open(path, O_CREAT | O_RDWR | O_TRUNC, 0600);
    if (fd < 0) return -1;
    uint8_t page[4096];
    for (size_t p = 0; p < 16; p++) {
        memset(page, (int)((p * seed_mul + seed_add) & 0xFFu), sizeof(page));
        if (write(fd, page, sizeof(page)) != (ssize_t)sizeof(page)) {
            close(fd);
            return -1;
        }
    }
    return fd;
}

static int run_mode(const char* label, int want_sqpoll) {
    if (want_sqpoll) {
        setenv("TAUT_IO_URING_SQPOLL", "1", 1);
    } else {
        unsetenv("TAUT_IO_URING_SQPOLL");
    }
    TnIoEngine io;
    if (!tn_io_init(&io, 0)) {
        fprintf(stderr, "FAIL [%s]: tn_io_init failed\n", label);
        return 1;
    }
    if (io.backend_id != TN_IO_BACKEND_LINUX_IOURING) {
        fprintf(stderr, "FAIL [%s]: expected TN_IO_BACKEND_LINUX_IOURING (%d), got %d (%s)\n",
                label, TN_IO_BACKEND_LINUX_IOURING, io.backend_id, tn_io_backend_name(io.backend_id));
        tn_io_destroy(&io);
        return 2;
    }

    int fd0 = create_pattern_file("/tmp/taut_uring_f0.bin", 29u, 7u);
    int fd1 = create_pattern_file("/tmp/taut_uring_f1.bin", 53u, 13u);
    if (fd0 < 0 || fd1 < 0) {
        fprintf(stderr, "FAIL [%s]: create pattern files\n", label);
        tn_io_destroy(&io);
        return 3;
    }

    void* slabs[2] = { NULL, NULL };
    size_t lens[2] = { 32768u, 32768u };
    if (posix_memalign(&slabs[0], 4096, lens[0]) != 0 || posix_memalign(&slabs[1], 4096, lens[1]) != 0) {
        fprintf(stderr, "FAIL [%s]: posix_memalign\n", label);
        return 4;
    }
    int n_bufs = tn_io_register_buffers(&io, slabs, lens, 2);
    int fds[2] = { fd0, fd1 };
    int n_files = tn_io_register_files(&io, fds, 2);
    if (n_bufs != 2 || n_files != 2) {
        fprintf(stderr, "FAIL [%s]: register_buffers=%d register_files=%d (errno=%d)\n",
                label, n_bufs, n_files, errno);
        return 5;
    }

    // Batched fixed-buffer + fixed-file reads across both files
    TnIoReq reqs[8];
    memset(reqs, 0, sizeof(reqs));
    for (int i = 0; i < 4; i++) {
        reqs[i].fd = fd0;
        reqs[i].dst = (uint8_t*)slabs[0] + (size_t)i * 4096u;
        reqs[i].len = 4096u;
        reqs[i].off = (uint64_t)(i * 3) * 4096u;
    }
    for (int i = 0; i < 4; i++) {
        reqs[4 + i].fd = fd1;
        reqs[4 + i].dst = (uint8_t*)slabs[1] + (size_t)i * 4096u;
        reqs[4 + i].len = 4096u;
        reqs[4 + i].off = (uint64_t)(i * 2 + 1) * 4096u;
    }
    size_t got = tn_io_read_batch(&io, reqs, 8);
    if (got != 8u * 4096u) {
        fprintf(stderr, "FAIL [%s]: fixed batch read got %zu expected %zu\n", label, got, (size_t)(8u * 4096u));
        return 6;
    }
    for (int i = 0; i < 4; i++) {
        uint8_t e0 = (uint8_t)(((size_t)(i * 3) * 29u + 7u) & 0xFFu);
        uint8_t* p0 = (uint8_t*)slabs[0] + (size_t)i * 4096u;
        if (p0[0] != e0 || p0[4095] != e0) {
            fprintf(stderr, "FAIL [%s]: data mismatch f0 slot %d\n", label, i);
            return 7;
        }
        uint8_t e1 = (uint8_t)(((size_t)(i * 2 + 1) * 53u + 13u) & 0xFFu);
        uint8_t* p1 = (uint8_t*)slabs[1] + (size_t)i * 4096u;
        if (p1[0] != e1 || p1[4095] != e1) {
            fprintf(stderr, "FAIL [%s]: data mismatch f1 slot %d\n", label, i);
            return 8;
        }
    }

    // 4-thread concurrent stress
    pthread_t ths[4];
    ThreadArg args[4];
    for (int t = 0; t < 4; t++) {
        args[t].io = &io;
        args[t].fd = fd0;
        args[t].tid = t;
        args[t].iters = 40;
        args[t].errors = 0;
        args[t].bytes_checked = 0;
        pthread_create(&ths[t], NULL, uring_worker, &args[t]);
    }
    int total_err = 0;
    uint64_t total_mt_bytes = 0;
    for (int t = 0; t < 4; t++) {
        pthread_join(ths[t], NULL);
        total_err += args[t].errors;
        total_mt_bytes += args[t].bytes_checked;
    }

    int64_t sqes = tn_io_info(&io, 3);
    int64_t fixed_reads = tn_io_info(&io, 7);
    int64_t sqpoll = tn_io_info(&io, 8);
    int64_t batches = tn_io_info(&io, 2);
    printf("  PASS [%s]: backend=%s sqpoll=%lld reg_bufs=%d reg_files=%d sqes=%lld fixed_reads=%lld batches=%lld mt_bytes=%llu errs=%d\n",
           label, tn_io_backend_name(io.backend_id), (long long)sqpoll, n_bufs, n_files,
           (long long)sqes, (long long)fixed_reads, (long long)batches,
           (unsigned long long)total_mt_bytes, total_err);

    tn_io_destroy(&io);
    free(slabs[0]);
    free(slabs[1]);
    close(fd0);
    close(fd1);
    unlink("/tmp/taut_uring_f0.bin");
    unlink("/tmp/taut_uring_f1.bin");

    if (total_err != 0 || sqes < 640 || fixed_reads < 8 || total_mt_bytes != 4ULL * 40ULL * 16384ULL) {
        fprintf(stderr, "FAIL [%s]: counter assertion failed\n", label);
        return 9;
    }
    return 0;
}

int main(void) {
    struct utsname u;
    uname(&u);
    printf("Linux kernel: %s %s (%s)\n", u.sysname, u.release, u.machine);
    if (!tn_io_self_test()) {
        fprintf(stderr, "FAIL: tn_io_self_test() returned 0\n");
        return 1;
    }
    printf("  PASS [self_test]: tn_io_self_test() == 1\n");
    int r1 = run_mode("io_uring_standard", 0);
    if (r1 != 0) return r1;
    int r2 = run_mode("io_uring_sqpoll", 1);
    if (r2 != 0) return r2;
    printf("LINUX_IOURING_VERIFY_PASS\n");
    return 0;
}
"""


LINUX_EPOLL_TAUT = r"""
import std.net.http.*
import std.net.reactor.*
import std.text
import std.sync

pub fn main() Int {
    // 1. Direct OS epoll/kqueue reactor lifecycle check
    let r = match reactor_open() {
        Ok(x) => x
        Err(_) => { return 12 }
    }
    let empty_evs = r.wait(1, 4)
    let reactor_ok = r.is_open() && len(empty_evs) == 0
    r.close()

    // 2. Multi-threaded OS epoll reactor HTTP/1.1 Keep-Alive server + 10 requests + POST
    let port_box = AtomicInt.new(0)
    let stop_flag = AtomicInt.new(0)
    let srv = sync.thread_start(|| {
        http_serve_reactor("127.0.0.1:0", 2, port_box, stop_flag, |req| {
            if req.path == "/ping" {
                http_ok("pong")
            } else if req.method == "POST" && req.path == "/echo" {
                http_json(201, "{\"echo\":\"" ++ req.body ++ "\"}")
            } else {
                http_not_found("missing")
            }
        })
    })
    var port = 0
    while port == 0 {
        port = port_box.load(sync.ORDER_SEQ_CST)
        if port == 0 { sync.sleep_ms(2) }
    }
    let host = f"127.0.0.1:{text.from_int(port)}"
    var conn = match http_connect(host) {
        Ok(c) => c
        Err(_) => {
            stop_flag.store(1, sync.ORDER_SEQ_CST)
            discard srv.join()
            return 15
        }
    }
    var ok_pings = 0
    var k = 0
    while k < 10 {
        match conn.get("/ping") {
            Ok(res) => {
                if res.status == 200 && res.body == "pong" { ok_pings += 1 }
            }
            Err(_) => {}
        }
        k += 1
    }
    conn.close()
    let post_ok = match http_post(host, "/echo", "text/plain", "linux_epoll") {
        Ok(res) => res.status == 201 && res.body == "{\"echo\":\"linux_epoll\"}"
        Err(_) => false
    }
    stop_flag.store(1, sync.ORDER_SEQ_CST)
    let served = srv.join()
    print(f"EPOLL_HTTP_OK reactor={reactor_ok} pings={ok_pings} post={post_ok} served={served}")
    if reactor_ok && ok_pings == 10 && post_ok && served == 11 { 0 } else { 16 }
}
"""

KOVA_LINUX_LIB_TAUT = r"""
import std.ffi

@ffi.export("kova_lnx_fib")
pub fn kova_lnx_fib(n Int) Int {
    if n <= 1 { n } else { kova_lnx_fib(n - 1) + kova_lnx_fib(n - 2) }
}

@ffi.export("kova_lnx_sum6")
pub fn kova_lnx_sum6(a Int, b Int, c Int, d Int, e Int, f Int) Int {
    a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6
}
"""

KOVA_LINUX_MAIN_C = r"""
#include <stdio.h>
#include <stdint.h>
extern int64_t kova_lnx_fib(int64_t n);
extern int64_t kova_lnx_sum6(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f);
int main(void) {
    int64_t f = kova_lnx_fib(40);
    int64_t s = kova_lnx_sum6(10, 20, 30, 40, 50, 60);
    printf("fib40=%lld sum6=%lld\n", (long long)f, (long long)s);
    if (f != 102334155LL || s != 910LL) return 1;
    return 0;
}
"""


def local_oracle_stdout(taut: Path, src: Path, extra_flags: list[str]) -> str:
    with tempfile.TemporaryDirectory(prefix="taut_lnx_oracle_") as td:
        out_bin = Path(td) / "oracle"
        subprocess.check_call(
            [str(taut), "build", str(src), "--backend", "llvm", "--opt", "O2", "-o", str(out_bin), *extra_flags],
            cwd=ROOT,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            env={**os.environ, "TAUT_NO_CACHE": "1"},
        )
        p = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True)
        lines = [ln.strip() for ln in p.stdout.splitlines() if ln.strip() and not ln.startswith("Perceus")]
        return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--image", default="python:3.14-bookworm")
    ap.add_argument("--arch", default="arm64", choices=["arm64", "amd64"])
    args = ap.parse_args()

    taut_target = "linux-arm64" if args.arch == "arm64" else "linux-x86_64"
    kova_target = "aarch64-linux" if args.arch == "arm64" else "x86_64-linux"
    docker_platform = "linux/arm64" if args.arch == "arm64" else "linux/amd64"

    taut = find_taut_bin()
    print("=== Real Linux Native io_uring + epoll Container Verification ===")
    print(f"Docker image: {args.image} ({docker_platform}) | Taut: {taut}")

    with tempfile.TemporaryDirectory(prefix="taut_linux_stage_") as td:
        stage = Path(td)

        # 1. Stage Linux io_uring C harness
        io_dir = stage / "iouring"
        io_dir.mkdir(parents=True)
        shutil.copy2(ROOT / "packages/taut-gpu/common/taut_io_hal.h", io_dir / "taut_io_hal.h")
        (io_dir / "iouring_test.c").write_text(IO_URING_TEST_C, encoding="utf-8")

        # 2. Stage Linux x86_64 Taut AOT bundles
        epoll_src = stage / "linux_epoll_tcp.taut"
        epoll_src.write_text(LINUX_EPOLL_TAUT, encoding="utf-8")
        aot_cases = [
            ("01_fib_lnx", ROOT / "benchmarks/taut/01_fib.taut", []),
            ("11_hashmap_lnx", ROOT / "benchmarks/taut/11_int_hashmap.taut", []),
            ("12_sort_lnx", ROOT / "benchmarks/taut/12_list_sort.taut", []),
            ("16_pod_lnx", ROOT / "benchmarks/taut/16_pod_record_vec.taut", []),
            ("09_mpmc_lnx", ROOT / "benchmarks/taut/09_mpmc_threads.taut", ["--unchecked-overflow"]),
            ("epoll_tcp_lnx", epoll_src, []),
        ]
        oracles: dict[str, str] = {}
        print(f"\n[Stage 1] Cross-compiling {taut_target} Taut AOT bundles & collecting host oracles...")
        for name, src, extra in aot_cases:
            cdir = stage / name
            cdir.mkdir(parents=True)
            oracles[name] = local_oracle_stdout(taut, src, extra)
            out_prefix = cdir / name
            p = subprocess.run(
                [str(taut), "build", str(src), "--backend", "llvm", "--opt", "O2", "--target", taut_target, "-o", str(out_prefix), *extra],
                cwd=ROOT,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                env={**os.environ, "TAUT_NO_CACHE": "1"},
            )
            if p.returncode != 0:
                print(f"FAIL cross-build {name}:\n{p.stdout}\n{p.stderr}")
                return 1
            print(f"  staged {name}: {sorted(f.name for f in cdir.iterdir())}")

        # 3. Stage Kova ELF64 .o (testing SysV ABI 6-arg + recursion)
        kdir = stage / "kova_fib_lnx"
        kdir.mkdir(parents=True)
        ksrc = kdir / "kova_lnx_lib.taut"
        ksrc.write_text(KOVA_LINUX_LIB_TAUT, encoding="utf-8")
        kp = subprocess.run(
            [
                str(taut), "build", str(ksrc),
                "--backend", "kova", "--opt", "O2", "--target", kova_target,
                "--lib", "obj", "-o", str(kdir / "fib_kova.o"),
            ],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env={**os.environ, "TAUT_NO_CACHE": "1"},
        )
        if kp.returncode != 0:
            print(f"FAIL kova {kova_target} build:\n{kp.stdout}\n{kp.stderr}")
            return 1
        (kdir / "host_main.c").write_text(KOVA_LINUX_MAIN_C, encoding="utf-8")
        print(f"  staged kova_fib_lnx ({kova_target} ELF64 .o: {(kdir / 'fib_kova.o').stat().st_size} B)")

        # 4. Run inside real Linux container with seccomp=unconfined (allows io_uring syscalls!)
        print("\n[Stage 2] Executing native Linux io_uring + GCC-linked Taut AOT + epoll + Kova ELF64 inside container...")
        in_container_sh = """
set -eu
echo "--- [A] Real Linux Native io_uring (fixed buffers + fixed files + SQPOLL + 4T stress) ---"
gcc -O2 -Wall -Wextra -I/work/iouring /work/iouring/iouring_test.c -lpthread -ldl -o /tmp/iouring_test
/tmp/iouring_test

echo "--- [B] Native Linux GCC-linked Taut AOT bundles + epoll TCP reactor ---"
for name in 01_fib_lnx 11_hashmap_lnx 12_sort_lnx 16_pod_lnx 09_mpmc_lnx epoll_tcp_lnx; do
    gcc -O2 "/work/$name/$name.o" "/work/$name/${name}_rt.c" -lm -ldl -lpthread -lrt -o "/tmp/$name"
    OUT="$("/tmp/$name")"
    echo "CASE_BEGIN:$name"
    printf '%s\n' "$OUT"
    echo "CASE_END:$name"
done

echo "--- [C] Native Linux Kova ELF64 x86_64-linux .o ---"
gcc -O2 /work/kova_fib_lnx/fib_kova.o /work/kova_fib_lnx/host_main.c -o /tmp/kova_fib_lnx
OUT="$(/tmp/kova_fib_lnx)"
echo "CASE_BEGIN:kova_fib_lnx"
printf '%s\n' "$OUT"
echo "CASE_END:kova_fib_lnx"
"""
        t0 = time.perf_counter()
        proc = subprocess.run(
            [
                "docker", "run", "--rm",
                "--platform", docker_platform,
                "--security-opt", "seccomp=unconfined",
                "-v", f"{stage}:/work:ro",
                args.image,
                "sh", "-c", in_container_sh,
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        dt_ms = (time.perf_counter() - t0) * 1000.0
        if proc.returncode != 0:
            print(f"FAIL container execution (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
            return 1

        if "LINUX_IOURING_VERIFY_PASS" not in proc.stdout:
            print(f"FAIL: missing LINUX_IOURING_VERIFY_PASS:\n{proc.stdout}")
            return 1

        # Parse & verify bit-exact parity for every case
        for ln in proc.stdout.splitlines():
            if ln.startswith("Linux kernel:") or ln.strip().startswith("PASS ["):
                print(ln)

        oracles["kova_fib_lnx"] = "fib40=102334155 sum6=910"
        lines = proc.stdout.splitlines()
        idx = 0
        checked = 0
        while idx < len(lines):
            if lines[idx].startswith("CASE_BEGIN:"):
                cname = lines[idx].split(":", 1)[1].strip()
                idx += 1
                body = []
                while idx < len(lines) and lines[idx] != f"CASE_END:{cname}":
                    body.append(lines[idx])
                    idx += 1
                raw_out = "\n".join(body)
                if "live_objects=" in raw_out and "live_objects=0" not in raw_out:
                    print(f"  FAIL {cname}: non-zero Perceus live_objects:\n{raw_out}")
                    return 1
                got = "\n".join(
                    ln.strip() for ln in body if ln.strip() and not ln.strip().startswith("Perceus")
                )
                exp = oracles[cname]
                if got != exp:
                    print(f"  FAIL {cname}: parity mismatch!\n  expected: {exp!r}\n  linux   : {got!r}")
                    return 1
                print(f"  PASS {cname:<16} ({taut_target}): bit-exact parity ({got.splitlines()[0]})")
                checked += 1
            idx += 1

        if checked != len(oracles):
            print(f"FAIL: expected {len(oracles)} checked cases, got {checked}")
            return 1

    print(f"\n=== ALL REAL LINUX IO_URING + EPOLL + AOT/KOVA CHECKS PASSED ({checked + 3} checks in {dt_ms:.0f} ms) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
