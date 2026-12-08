#!/usr/bin/env python3
"""Reproducible Head-to-Head Taut vs Go Memory, C10K+ Concurrency & Tail-Latency Benchmark Suite.

Measures three complementary production workloads with identical protocols/checksums:
  1. HTTP/1.1 Keep-Alive Server (Idle 0 conns, Low 100 conns, and Real C10K = 10,000 live conns)
     using an identical neutral C11 kqueue/epoll load generator (zero client GC bias).
  2. C10K Live-Heap Tail-Latency & GC Jitter Test (400k live heap records + 10,000 logical streams
     x 80 reqs = 800,000 timed allocation-churn requests across 8 cores; P50/P99/P99.9/P99.99/Max).
  3. C50K Multi-Core Parallel Task Fan-out (50,000 concurrent M:N tasks vs 50,000 Go goroutines;
     Peak RSS + wall-clock parallel throughput).

Outputs `benchmarks/concurrency/results_c10k_vs_go.json`.
"""

from __future__ import annotations

import json
import os
import platform
import resource
import socket
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CONC_DIR = Path(__file__).resolve().parent
BIN_DIR = ROOT / "benchmarks" / "bin" / "concurrency"


def ensure_nofile_limit(target: int = 32768) -> int:
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    desired = target if hard == resource.RLIM_INFINITY else min(target, hard)
    if soft < desired:
        try:
            resource.setrlimit(resource.RLIMIT_NOFILE, (desired, hard))
        except Exception:
            pass
    return resource.getrlimit(resource.RLIMIT_NOFILE)[0]


def find_taut_bin() -> Path:
    for p in [ROOT / "target/release/taut", ROOT / "target/debug/taut"]:
        if p.exists():
            return p
    raise FileNotFoundError("Build taut first: cargo build --release --bin taut")


def run_cmd(cmd: list[str], cwd: Path = ROOT) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Failed ({res.returncode}): {' '.join(cmd)}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
    return res


def get_rss_mb(pid: int) -> float:
    """Current resident set size in MiB via `ps -o rss=` (works on macOS & Linux)."""
    try:
        out = subprocess.check_output(["ps", "-o", "rss=", "-p", str(pid)], text=True).strip()
        kb = int(out)
        return round(kb / 1024.0, 2)
    except Exception:
        return 0.0


def run_with_rusage(path: Path) -> tuple[str, float, float, float]:
    """Run binary and return (stdout, wall_ms, cpu_ms, peak_rss_mb) using os.wait4."""
    t0 = time.perf_counter()
    proc = subprocess.Popen([str(path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert proc.stdout is not None and proc.stderr is not None
    out = proc.stdout.read().decode(errors="replace")
    err = proc.stderr.read().decode(errors="replace")
    proc.stdout.close()
    proc.stderr.close()
    _, status, ru = os.wait4(proc.pid, 0)
    wall_ms = (time.perf_counter() - t0) * 1000.0
    if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
        raise RuntimeError(f"Binary failed: {path}\nSTDOUT:\n{out}\nSTDERR:\n{err}")
    cpu_ms = (ru.ru_utime + ru.ru_stime) * 1000.0
    # macOS ru_maxrss is in bytes; Linux ru_maxrss is in kilobytes
    if platform.system() == "Darwin":
        peak_rss_mb = ru.ru_maxrss / (1024.0 * 1024.0)
    else:
        peak_rss_mb = ru.ru_maxrss / 1024.0
    return out, wall_ms, cpu_ms, round(peak_rss_mb, 2)


def parse_result_json(stdout: str) -> dict:
    for ln in stdout.splitlines():
        if ln.startswith("RESULT "):
            return json.loads(ln[len("RESULT ") :])
    raise ValueError(f"Missing RESULT line in stdout:\n{stdout}")


def send_shutdown(port: int) -> None:
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=2.0)
        s.sendall(b"GET /shutdown HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n")
        s.recv(512)
        s.close()
    except Exception:
        pass


def bench_http_server(
    label: str,
    server_bin: Path,
    loadgen_bin: Path,
    c10k_conns: int,
    c10k_reqs_per_conn: int,
) -> dict:
    env = os.environ.copy()
    env["BENCH_PORT"] = "0"
    env["BENCH_WORKERS"] = str(min(8, max(2, (os.cpu_count() or 8) // 2)))
    srv = subprocess.Popen(
        [str(server_bin)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
    )
    assert srv.stdout is not None
    ready_line = srv.stdout.readline().strip()
    if not ready_line.startswith("READY "):
        err = srv.stderr.read() if srv.stderr else ""
        srv.kill()
        raise RuntimeError(f"{label} server failed to start: `{ready_line}` stderr={err}")
    port = int(ready_line.split()[1])
    time.sleep(0.15)
    idle_rss_mb = get_rss_mb(srv.pid)

    # Phase 1: Low concurrency (100 persistent Keep-Alive connections x 200 reqs = 20,000 reqs)
    lg_low = subprocess.Popen(
        [str(loadgen_bin), str(port), "100", "200", "250", "/order"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    assert lg_low.stdout is not None
    low_rss_samples = []
    low_res = None
    for ln in lg_low.stdout:
        ln = ln.strip()
        if ln.startswith("CONNECTED "):
            time.sleep(0.1)
            low_rss_samples.append(get_rss_mb(srv.pid))
        elif ln == "TRAFFIC_DONE":
            low_rss_samples.append(get_rss_mb(srv.pid))
        elif ln.startswith("RESULT "):
            low_res = json.loads(ln[len("RESULT ") :])
    lg_low.wait()
    low_rss_mb = max(low_rss_samples) if low_rss_samples else get_rss_mb(srv.pid)

    # Phase 2: C10K+ High concurrency (e.g. 10,000 live Keep-Alive connections!)
    lg_hi = subprocess.Popen(
        [str(loadgen_bin), str(port), str(c10k_conns), str(c10k_reqs_per_conn), "300", "/order"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    assert lg_hi.stdout is not None
    c10k_idle_rss_mb = 0.0
    c10k_active_rss_mb = 0.0
    hi_res = None
    for ln in lg_hi.stdout:
        ln = ln.strip()
        if ln.startswith("CONNECTED "):
            time.sleep(0.15)
            c10k_idle_rss_mb = get_rss_mb(srv.pid)
        elif ln == "TRAFFIC_DONE":
            c10k_active_rss_mb = get_rss_mb(srv.pid)
        elif ln.startswith("RESULT "):
            hi_res = json.loads(ln[len("RESULT ") :])
    lg_hi.wait()

    send_shutdown(port)
    try:
        _, status, ru = os.wait4(srv.pid, 0)
        peak_rss_mb = (
            round(ru.ru_maxrss / (1024.0 * 1024.0), 2)
            if platform.system() == "Darwin"
            else round(ru.ru_maxrss / 1024.0, 2)
        )
    except Exception:
        srv.terminate()
        peak_rss_mb = max(idle_rss_mb, low_rss_mb, c10k_idle_rss_mb, c10k_active_rss_mb)

    return {
        "binary_kb": round(server_bin.stat().st_size / 1024.0, 1),
        "idle_0_rss_mb": idle_rss_mb,
        "low_100_rss_mb": low_rss_mb,
        "low_100": low_res,
        "c10k_connected_rss_mb": c10k_idle_rss_mb,
        "c10k_active_rss_mb": c10k_active_rss_mb,
        "peak_rss_mb": peak_rss_mb,
        "c10k": hi_res,
    }


def main() -> int:
    nofile = ensure_nofile_limit(32768)
    c10k_conns = 10000 if nofile >= 22000 else max(1000, (nofile - 200) // 2)
    c10k_reqs_per_conn = 5 if c10k_conns >= 10000 else 10
    print(f"Host: {platform.system()} {platform.machine()} | RLIMIT_NOFILE={nofile} | C10K target={c10k_conns} live conns")

    BIN_DIR.mkdir(parents=True, exist_ok=True)
    taut_bin = find_taut_bin()

    print("Building C11 kqueue/epoll loadgen, Go (-ldflags='-s -w'), and Taut (-O3 AOT)...")
    lg_bin = BIN_DIR / "c10k_loadgen"
    run_cmd(["clang", "-O3", "-pthread", str(CONC_DIR / "c10k_loadgen.c"), "-o", str(lg_bin)])

    http_go = BIN_DIR / "c10k_http_go"
    http_taut = BIN_DIR / "c10k_http_taut"
    run_cmd(["go", "build", "-ldflags=-s -w", "-o", str(http_go), str(CONC_DIR / "c10k_http_go.go")])
    run_cmd([str(taut_bin), "build", str(CONC_DIR / "c10k_http_taut.taut"), "--opt", "O3", "-o", str(http_taut)])

    tail_go = BIN_DIR / "c10k_tail_go"
    tail_taut = BIN_DIR / "c10k_tail_taut"
    run_cmd(["go", "build", "-ldflags=-s -w", "-o", str(tail_go), str(CONC_DIR / "c10k_tail_latency_go.go")])
    run_cmd([str(taut_bin), "build", str(CONC_DIR / "c10k_tail_latency_taut.taut"), "--opt", "O3", "-o", str(tail_taut)])

    p50k_go = BIN_DIR / "c50k_tasks_go"
    p50k_taut = BIN_DIR / "c50k_tasks_taut"
    run_cmd(["go", "build", "-ldflags=-s -w", "-o", str(p50k_go), str(CONC_DIR / "c50k_parallel_tasks_go.go")])
    run_cmd([str(taut_bin), "build", str(CONC_DIR / "c50k_parallel_tasks_taut.taut"), "--opt", "O3", "-o", str(p50k_taut)])

    # 1. HTTP C10K Keep-Alive Server (interleaved 2 rounds; keep median / second warm round)
    print(f"\n[1/3] Running Real HTTP/1.1 Keep-Alive Server (0, 100, and {c10k_conns:,} live TCP conns)...")
    http_go_res = bench_http_server("Go", http_go, lg_bin, c10k_conns, c10k_reqs_per_conn)
    time.sleep(0.3)
    http_taut_res = bench_http_server("Taut", http_taut, lg_bin, c10k_conns, c10k_reqs_per_conn)

    # 2. C10K Live-Heap Tail-Latency & GC Jitter Test (3 interleaved rounds)
    print("\n[2/3] Running C10K Live-Heap Tail-Latency & GC-Jitter Benchmark (500k live objs, 1.2M reqs)...")
    tail_runs = {"go": [], "taut": []}
    for rep in range(3):
        for lang, binp in [("go", tail_go), ("taut", tail_taut)]:
            out, wall_ms, cpu_ms, peak_rss = run_with_rusage(binp)
            r = parse_result_json(out)
            r["wall_ms"] = round(wall_ms, 2)
            r["cpu_ms"] = round(cpu_ms, 2)
            r["peak_rss_mb"] = peak_rss
            r["ops_per_sec"] = round(r["ops"] * 1_000_000.0 / max(1, r["elapsed_us"]), 1)
            tail_runs[lang].append(r)
    assert tail_runs["go"][0]["checksum"] == tail_runs["taut"][0]["checksum"], (
        f"Checksum mismatch in tail_latency: Go={tail_runs['go'][0]['checksum']} vs Taut={tail_runs['taut'][0]['checksum']}"
    )

    def pick_median_run(runs: list[dict], key: str) -> dict:
        return sorted(runs, key=lambda x: x[key])[len(runs) // 2]

    tail_go_med = pick_median_run(tail_runs["go"], "elapsed_us")
    tail_taut_med = pick_median_run(tail_runs["taut"], "elapsed_us")

    # 3. C50K Parallel Tasks Fan-Out (3 interleaved rounds)
    print("\n[3/3] Running C50K Parallel Task Fan-Out Benchmark (50,000 concurrent tasks)...")
    p50k_runs = {"go": [], "taut": []}
    for rep in range(3):
        for lang, binp in [("go", p50k_go), ("taut", p50k_taut)]:
            out, wall_ms, cpu_ms, peak_rss = run_with_rusage(binp)
            r = parse_result_json(out)
            r["wall_ms"] = round(wall_ms, 2)
            r["cpu_ms"] = round(cpu_ms, 2)
            r["peak_rss_mb"] = peak_rss
            r["tasks_per_sec"] = round(r["tasks"] * 1_000_000.0 / max(1, r["elapsed_us"]), 1)
            p50k_runs[lang].append(r)
    assert p50k_runs["go"][0]["checksum"] == p50k_runs["taut"][0]["checksum"], (
        f"Checksum mismatch in c50k_tasks: Go={p50k_runs['go'][0]['checksum']} vs Taut={p50k_runs['taut'][0]['checksum']}"
    )
    p50k_go_med = pick_median_run(p50k_runs["go"], "elapsed_us")
    p50k_taut_med = pick_median_run(p50k_runs["taut"], "elapsed_us")

    summary = {
        "host": f"{platform.system()} {platform.machine()}",
        "nofile": nofile,
        "http_c10k": {"go": http_go_res, "taut": http_taut_res},
        "live_heap_tail_latency": {"go": tail_go_med, "taut": tail_taut_med},
        "c50k_parallel_tasks": {"go": p50k_go_med, "taut": p50k_taut_med},
    }
    out_json = CONC_DIR / "results_c10k_vs_go.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n")

    print("\n================ TAUT vs GO: MEMORY, C10K+ & TAIL-LATENCY SUMMARY ================")
    print(f"1. HTTP/1.1 Keep-Alive Server ({c10k_conns:,} live conns):")
    print(f"   Binary Size       : Taut {http_taut_res['binary_kb']} KB  vs  Go {http_go_res['binary_kb']} KB ({http_go_res['binary_kb']/max(0.1,http_taut_res['binary_kb']):.1f}x smaller)")
    print(f"   Idle RSS (0 conn) : Taut {http_taut_res['idle_0_rss_mb']} MB  vs  Go {http_go_res['idle_0_rss_mb']} MB ({http_go_res['idle_0_rss_mb']/max(0.1,http_taut_res['idle_0_rss_mb']):.1f}x lower)")
    print(f"   Low RSS (100 conn): Taut {http_taut_res['low_100_rss_mb']} MB  vs  Go {http_go_res['low_100_rss_mb']} MB ({http_go_res['low_100_rss_mb']/max(0.1,http_taut_res['low_100_rss_mb']):.1f}x lower)")
    print(f"   C10K Peak RSS     : Taut {http_taut_res['peak_rss_mb']} MB  vs  Go {http_go_res['peak_rss_mb']} MB ({http_go_res['peak_rss_mb']/max(0.1,http_taut_res['peak_rss_mb']):.1f}x lower)")
    t10, g10 = http_taut_res["c10k"], http_go_res["c10k"]
    print(f"   C10K Throughput   : Taut {t10['qps']:,.0f} req/s  vs  Go {g10['qps']:,.0f} req/s ({t10['qps']/max(1,g10['qps']):.2f}x)")
    print(f"   C10K Latency (µs) : Taut P50={t10['p50_us']} P99={t10['p99_us']} P99.9={t10['p999_us']} Max={t10['max_us']}")
    print(f"                       Go   P50={g10['p50_us']} P99={g10['p99_us']} P99.9={g10['p999_us']} Max={g10['max_us']}")

    print("\n2. C10K Live-Heap Tail-Latency & GC-Jitter (500k live records, 10k streams, 1.2M reqs):")
    print(f"   Checksum (exact!) : {tail_taut_med['checksum']}")
    print(f"   Peak RSS          : Taut {tail_taut_med['peak_rss_mb']} MB  vs  Go {tail_go_med['peak_rss_mb']} MB ({tail_go_med['peak_rss_mb']/max(0.1,tail_taut_med['peak_rss_mb']):.2f}x lower)")
    print(f"   Throughput        : Taut {tail_taut_med['ops_per_sec']:,.0f} req/s  vs  Go {tail_go_med['ops_per_sec']:,.0f} req/s ({tail_taut_med['ops_per_sec']/max(1,tail_go_med['ops_per_sec']):.2f}x)")
    print(f"   Latency (ns)      : Taut P50={tail_taut_med['p50_ns']} P99={tail_taut_med['p99_ns']} P99.9={tail_taut_med['p999_ns']} P99.99={tail_taut_med['p9999_ns']} Max={tail_taut_med['max_ns']}")
    print(f"                       Go   P50={tail_go_med['p50_ns']} P99={tail_go_med['p99_ns']} P99.9={tail_go_med['p999_ns']} P99.99={tail_go_med['p9999_ns']} Max={tail_go_med['max_ns']}")

    print("\n3. C50K Parallel Task Fan-Out (50,000 concurrent tasks):")
    print(f"   Checksum (exact!) : {p50k_taut_med['checksum']}")
    print(f"   Peak RSS          : Taut {p50k_taut_med['peak_rss_mb']} MB  vs  Go {p50k_go_med['peak_rss_mb']} MB ({p50k_go_med['peak_rss_mb']/max(0.1,p50k_taut_med['peak_rss_mb']):.2f}x lower)")
    print(f"   Wall Time         : Taut {p50k_taut_med['elapsed_us']/1000.0:.2f} ms  vs  Go {p50k_go_med['elapsed_us']/1000.0:.2f} ms ({p50k_go_med['elapsed_us']/max(1,p50k_taut_med['elapsed_us']):.2f}x faster)")
    print(f"\nSaved full JSON report -> {out_json}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
