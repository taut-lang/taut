#!/usr/bin/env python3
"""C11 Runtime Sanitizer Gate: ASan + UBSan + TSan (D-31).

Verifies Taut's compiled C11 runtime (`crates/taut-rt-src/c/`) under Clang's
AddressSanitizer, UndefinedBehaviorSanitizer (`-fno-sanitize-recover=all`), and
ThreadSanitizer across Perceus RC/CoW workloads and real multi-core M:N concurrency
(AtomicInt CAS, MPMC Channel, Mutex ledger, async + spawn_blocking, sysmon detach M).

Includes mandatory negative controls proving ASan/UBSan/TSan actually fire on real
heap-OOB and data-race bugs so the gate can never silently pass as a no-op.

Usage:
  python3 scripts/audit_rt_sanitizers.py
  python3 scripts/audit_rt_sanitizers.py --taut-bin target/release/taut
"""
from __future__ import annotations

import argparse
import os
import platform
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

MULTICORE_STRESS_TAUT = r"""
import std.sync as sync
import std.net.async_net as anet

async fn mn_async_worker(id Int) Int {
    let v = await sync.spawn_blocking(|| {
        id * 5 + 3
    })
    v
}

pub fn run_san_stress() Int {
    // 1. 8-worker lock-free AtomicInt CAS retry loop: 8 * 150 = 1200
    let cas_counter = AtomicInt.new(0)
    var cas_scope = sync.LinearTaskScope.new()
    var w = 0
    while w < 8 {
        cas_scope.spawn(|| {
            var it = 0
            while it < 150 {
                let cur = cas_counter.load(sync.ORDER_ACQUIRE)
                if cas_counter.cas(cur, cur + 1, sync.ORDER_SEQ_CST) {
                    it += 1
                }
            }
            150
        })
        w += 1
    }
    discard cas_scope.join_all()
    let cas_total = cas_counter.load(sync.ORDER_SEQ_CST)
    assert cas_total == 1200

    // 2. 4-producer x 2-consumer MPMC Channel exact sum conservation: 4 * 1275 = 5100
    let ch Channel[Int] = Channel.new()
    let prod_done = AtomicInt.new(0)
    var p_scope = sync.LinearTaskScope.new()
    var p = 0
    while p < 4 {
        p_scope.spawn(|| {
            var k = 1
            while k <= 50 {
                assert ch.send(k)
                k += 1
            }
            let finished = prod_done.fetch_add(1, sync.ORDER_SEQ_CST) + 1
            if finished == 4 {
                ch.close()
            }
            50
        })
        p += 1
    }
    var c_scope = sync.LinearTaskScope.new()
    var c = 0
    while c < 2 {
        c_scope.spawn(|| {
            var local_sum = 0
            var running = true
            while running {
                match ch.recv() {
                    Some(v) => {
                        local_sum += v
                    }
                    None => {
                        running = false
                    }
                }
            }
            local_sum
        })
        c += 1
    }
    discard p_scope.join_all()
    let c_sums = c_scope.join_all()
    let chan_total = c_sums[0] + c_sums[1]
    assert chan_total == 5100

    // 3. 4-worker Mutex-guarded double-entry conservation + List/Text Perceus RC churn
    let acct_a Mutex[Int] = Mutex.new(5000)
    let acct_b Mutex[Int] = Mutex.new(5000)
    let guard_m Mutex[Int] = Mutex.new(0)
    var m_scope = sync.LinearTaskScope.new()
    var mw = 0
    while mw < 4 {
        let dir = if mw % 2 == 0 { 1 } else { -1 }
        m_scope.spawn(|| {
            var step = 0
            while step < 80 {
                guard_m.lock()
                let a = acct_a.get()
                let b = acct_b.get()
                acct_a.set(a - dir)
                acct_b.set(b + dir)
                guard_m.set(guard_m.get() + 1)
                guard_m.unlock()
                step += 1
            }
            80
        })
        mw += 1
    }
    discard m_scope.join_all()
    assert guard_m.get() == 320
    assert acct_a.get() == 5000 && acct_b.get() == 5000

    // 4. 12-coroutine M:N Async + Blocking Pool fan-out: sum_{i=0..11} (5*i + 3) = 366
    var futs List[Future[Int]] = []
    var fi = 0
    while fi < 12 {
        futs = push(futs, async_task(mn_async_worker(fi)))
        fi += 1
    }
    let async_res = anet.spawn_all_mn(futs)
    var async_sum = 0
    var ai = 0
    while ai < len(async_res) {
        async_sum += async_res[ai]
        ai += 1
    }
    assert async_sum == 366

    // 5. Biased-RC cross-thread promotion + sysmon `detach M` blocking-channel recovery
    let shared_txt = "taut_tsan_shared_payload"
    let shared_list = [10, 20, 30, 40]
    let n_w = sync.workers()
    let n_ch = if n_w + 3 > 16 { 16 } else { n_w + 3 }
    let dch Channel[Int] = Channel.new()
    let entered = AtomicInt.new(0)
    var c_hs List[Int] = []
    var ci = 0
    while ci < n_ch {
        let t_copy = shared_txt
        let l_copy = shared_list
        c_hs = push(c_hs, sync.spawn(|| {
            discard entered.fetch_add(1, sync.ORDER_SEQ_CST)
            let bonus = len(t_copy) + l_copy[0]
            match dch.recv() {
                Some(v) => v + bonus
                None => 0
            }
        }))
        ci += 1
    }
    var waits = 0
    while entered.load(sync.ORDER_SEQ_CST) < n_w && waits < 60 {
        sync.sleep_ms(1)
        waits += 1
    }
    var p_hs List[Int] = []
    var pi = 0
    while pi < n_ch {
        let val = pi + 1
        p_hs = push(p_hs, sync.spawn(|| {
            if dch.send(val) { 1 } else { 0 }
        }))
        pi += 1
    }
    var det_sum = 0
    var j = 0
    while j < n_ch {
        discard sync.join(p_hs[j])
        det_sum += sync.join(c_hs[j])
        j += 1
    }
    let expected_det = (n_ch * (n_ch + 1)) / 2 + n_ch * 34
    assert det_sum == expected_det

    cas_total + chan_total + acct_a.get() + acct_b.get() + async_sum
}

pub fn main() Int {
    let total = run_san_stress()
    print("SAN_STRESS_OK=" ++ Text.from_int(total))
    0
}
"""


def find_taut_bin(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit).resolve()
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        return Path(env_bin).resolve()
    rel = ROOT / "target" / "release" / "taut"
    if rel.is_file():
        return rel
    dbg = ROOT / "target" / "debug" / "taut"
    if dbg.is_file():
        return dbg
    return Path("taut")


def run_negative_controls(td: Path) -> None:
    """Prove ASan+UBSan and TSan actively detect real memory/UB/race bugs."""
    # 1. ASan heap buffer overflow negative control
    oob_c = td / "neg_asan_oob.c"
    oob_bin = td / "neg_asan_oob"
    oob_c.write_text(
        "#include <stdlib.h>\n"
        "int main(void) {\n"
        "  volatile char *p = (volatile char*)malloc(4);\n"
        "  p[8] = 1;\n"
        "  free((void*)p);\n"
        "  return 0;\n"
        "}\n",
        encoding="utf-8",
    )
    r = subprocess.run(
        ["clang", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", str(oob_c), "-o", str(oob_bin)],
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"Failed to compile ASan negative control:\n{r.stderr}")
    run_oob = subprocess.run(
        [str(oob_bin)],
        env={**os.environ, "ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1"},
        capture_output=True,
        text=True,
    )
    if run_oob.returncode == 0 or "AddressSanitizer" not in (run_oob.stdout + run_oob.stderr):
        raise RuntimeError(f"ASan negative control FAILED to catch heap OOB! rc={run_oob.returncode}")

    # 2. TSan data-race negative control
    race_c = td / "neg_tsan_race.c"
    race_bin = td / "neg_tsan_race"
    race_c.write_text(
        "#include <pthread.h>\n"
        "static int g_shared = 0;\n"
        "static void* worker(void* arg) {\n"
        "  (void)arg;\n"
        "  for (int i = 0; i < 10000; i++) g_shared++;\n"
        "  return 0;\n"
        "}\n"
        "int main(void) {\n"
        "  pthread_t t1, t2;\n"
        "  pthread_create(&t1, 0, worker, 0);\n"
        "  pthread_create(&t2, 0, worker, 0);\n"
        "  pthread_join(t1, 0);\n"
        "  pthread_join(t2, 0);\n"
        "  return g_shared == 0;\n"
        "}\n",
        encoding="utf-8",
    )
    r2 = subprocess.run(
        ["clang", "-O1", "-g", "-fsanitize=thread", "-pthread", str(race_c), "-o", str(race_bin)],
        capture_output=True,
        text=True,
    )
    if r2.returncode != 0:
        raise RuntimeError(f"Failed to compile TSan negative control:\n{r2.stderr}")
    run_race = subprocess.run(
        [str(race_bin)],
        env={**os.environ, "TSAN_OPTIONS": "halt_on_error=1"},
        capture_output=True,
        text=True,
    )
    if run_race.returncode == 0 or "ThreadSanitizer" not in (run_race.stdout + run_race.stderr):
        raise RuntimeError(f"TSan negative control FAILED to catch data race! rc={run_race.returncode}")


def build_and_run_sanitized(
    taut_bin: Path,
    src_path: Path,
    out_bin: Path,
    sanitize: str,
    expected_substr: str,
    runs: int = 1,
) -> float:
    build_env = {
        **os.environ,
        "TAUT_SANITIZE": sanitize,
        "TAUT_NO_CACHE": "1",
        "TAUT_NO_DISK_CACHE": "1",
    }
    b = subprocess.run(
        [str(taut_bin), "build", "--opt", "O1", "-o", str(out_bin), str(src_path)],
        cwd=str(ROOT),
        env=build_env,
        capture_output=True,
        text=True,
    )
    if b.returncode != 0:
        raise RuntimeError(
            f"Sanitized build ({sanitize}) failed for {src_path}:\nstdout:\n{b.stdout}\nstderr:\n{b.stderr}"
        )

    is_linux = platform.system() == "Linux"
    run_env = {
        **os.environ,
        "TAUT_PRINT_STATS": "1",
        "ASAN_OPTIONS": f"detect_leaks={'1' if is_linux else '0'}:halt_on_error=1",
        "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
        "TSAN_OPTIONS": "halt_on_error=1:second_deadlock_stack=1",
    }
    t0 = time.perf_counter()
    for i in range(runs):
        r = subprocess.run(
            [str(out_bin)],
            cwd=str(ROOT),
            env=run_env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        combined = r.stdout + "\n" + r.stderr
        if r.returncode != 0:
            raise RuntimeError(
                f"Sanitizer ({sanitize}) FAILED on {src_path.name} (run {i+1}/{runs}, rc={r.returncode}):\n{combined}"
            )
        if expected_substr not in combined:
            raise RuntimeError(
                f"Sanitizer ({sanitize}) missing expected `{expected_substr}` on {src_path.name}:\n{combined}"
            )
        if "live_objects=0" not in combined:
            raise RuntimeError(
                f"Sanitizer ({sanitize}) Perceus leak detected on {src_path.name}:\n{combined}"
            )
        for bad in ("AddressSanitizer", "UndefinedBehaviorSanitizer", "ThreadSanitizer", "runtime error:"):
            if bad in combined:
                raise RuntimeError(f"Sanitizer warning `{bad}` in {src_path.name}:\n{combined}")
    return (time.perf_counter() - t0) * 1000.0


def main() -> int:
    ap = argparse.ArgumentParser(description="C11 Runtime ASan + UBSan + TSan Gate (D-31).")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--tsan-runs", type=int, default=2, help="Consecutive TSan stress runs")
    args = ap.parse_args()

    taut_bin = find_taut_bin(args.taut_bin)
    with tempfile.TemporaryDirectory(prefix="taut_rt_san_") as td_s:
        td = Path(td_s)
        run_negative_controls(td)

        stress_taut = td / "multicore_san_stress.taut"
        stress_taut.write_text(MULTICORE_STRESS_TAUT, encoding="utf-8")

        # 1. ASan + UBSan across Perceus collections, CoW snapshots, and multi-core concurrency
        t_coll = build_and_run_sanitized(
            taut_bin,
            ROOT / "tests" / "stdlib" / "stdlib_collections_test.taut",
            td / "coll_asan",
            "address,undefined",
            "main() => 6",
        )
        t_snap = build_and_run_sanitized(
            taut_bin,
            ROOT / "benchmarks" / "snapshots" / "update.taut",
            td / "snap_asan",
            "address,undefined",
            "262144\n",
        )
        t_mc_asan = build_and_run_sanitized(
            taut_bin,
            stress_taut,
            td / "mc_asan",
            "address,undefined",
            "SAN_STRESS_OK=16666",
        )

        # 2. TSan across multi-core concurrency (multiple consecutive runs)
        t_mc_tsan = build_and_run_sanitized(
            taut_bin,
            stress_taut,
            td / "mc_tsan",
            "thread",
            "SAN_STRESS_OK=16666",
            runs=args.tsan_runs,
        )

    print(
        f"C11 Runtime Sanitizer Audit PASS: neg_controls=2/2 (ASan+TSan) | "
        f"ASan+UBSan=3/3 (coll={t_coll:.0f}ms, snap={t_snap:.0f}ms, multicore={t_mc_asan:.0f}ms) | "
        f"TSan={args.tsan_runs}/{args.tsan_runs} ({t_mc_tsan:.0f}ms) | live_objects=0"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
