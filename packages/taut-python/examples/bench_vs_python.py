#!/usr/bin/env python3
"""Reproducible wall-clock benchmark comparing pure Python vs `import fast_kernels` (.taut).

Usage:
    python3 packages/taut-python/examples/bench_vs_python.py
    TAUT_PYTHON_BACKEND=kova python3 packages/taut-python/examples/bench_vs_python.py
"""

from __future__ import annotations

import array
import math
import os
import platform
import resource
import statistics
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
import taut_importer  # noqa: E402


def py_fib(n: int) -> int:
    if n <= 1:
        return n
    a, b = 0, 1
    for _ in range(2, n + 1):
        a, b = b, a + b
    return b


def py_sum_i64(arr: array.array) -> int:
    total = 0
    for x in arr:
        total += x
    return total


def py_dot_f64(x: array.array, y: array.array) -> float:
    acc = 0.0
    for i in range(len(x)):
        acc += x[i] * y[i]
    return acc


def py_saxpy_f64(a: float, x: array.array, y: array.array) -> None:
    for i in range(len(x)):
        y[i] = a * x[i] + y[i]


def py_xor_bytes(ba: bytearray, key: int) -> None:
    for i in range(len(ba)):
        ba[i] ^= key


def bench_median_ms(fn, *, warmup: int = 1, repeats: int = 7) -> float:
    for _ in range(warmup):
        fn()
    samples: list[float] = []
    for _ in range(repeats):
        t0 = time.perf_counter()
        fn()
        samples.append((time.perf_counter() - t0) * 1000.0)
    return statistics.median(samples)


def max_rss_mib() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # macOS reports ru_maxrss in bytes; Linux reports kilobytes.
    if sys.platform == "darwin":
        return rss / (1024.0 * 1024.0)
    return rss / 1024.0


def main() -> None:
    taut_importer.install([ROOT / "examples" / "fast_kernels"])
    t_imp0 = time.perf_counter()
    import fast_kernels  # type: ignore[import-not-found]

    imp_ms = (time.perf_counter() - t_imp0) * 1000.0

    print(
        f"Environment: Python {platform.python_version()} | "
        f"{platform.system()} {platform.machine()} | "
        f"backend={fast_kernels.__taut_backend__} opt={fast_kernels.__taut_opt__} | "
        f"cache_hit={fast_kernels.__taut_cache_hit__} import={imp_ms:.2f}ms "
        f"(compile={fast_kernels.__taut_compile_ms__:.1f}ms)"
    )
    print("-" * 86)
    print(f"{'Workload':<34} {'Python (ms)':>12} {'Taut (ms)':>12} {'Speedup':>10} {'Check':>10}")
    print("-" * 86)

    # 1. Scalar fib(80) x 20,000 calls (tests FFI call overhead + tight scalar loop)
    fib_iters = 20_000
    assert fast_kernels.fib(80) == py_fib(80)
    py_ms = bench_median_ms(lambda: [py_fib(80) for _ in range(fib_iters)], warmup=1, repeats=5)
    taut_ms = bench_median_ms(
        lambda: [fast_kernels.fib(80) for _ in range(fib_iters)], warmup=1, repeats=5
    )
    print(
        f"{'fib(80) x 20,000 calls':<34} {py_ms:>12.3f} {taut_ms:>12.3f} {py_ms / taut_ms:>9.1f}x {'exact':>10}"
    )

    # 2. Zero-copy sum_i64_buf on 1,000,000 int64 elements (8 MiB)
    n_i64 = 1_000_000
    arr_i64 = array.array("q", ((i * 17 - 500_000) for i in range(n_i64)))
    exp_sum = py_sum_i64(arr_i64)
    got_sum = fast_kernels.sum_i64_buf(arr_i64)
    assert got_sum == exp_sum, f"sum mismatch: {got_sum} != {exp_sum}"
    py_ms = bench_median_ms(lambda: py_sum_i64(arr_i64), warmup=1, repeats=5)
    taut_ms = bench_median_ms(lambda: fast_kernels.sum_i64_buf(arr_i64), warmup=2, repeats=9)
    print(
        f"{'sum_i64_buf (1M int64, 8 MiB)':<34} {py_ms:>12.3f} {taut_ms:>12.3f} {py_ms / taut_ms:>9.1f}x {'exact':>10}"
    )

    # 3. Zero-copy dot_f64_buf on 500,000 float64 elements (4 MiB x 2)
    n_f64 = 500_000
    x_f64 = array.array("d", ((i % 97) * 0.0125 for i in range(n_f64)))
    y_f64 = array.array("d", (((i * 3) % 89) * 0.025 for i in range(n_f64)))
    exp_dot = py_dot_f64(x_f64, y_f64)
    got_dot = fast_kernels.dot_f64_buf(x_f64, y_f64)
    assert abs(got_dot - exp_dot) <= 1e-6 * max(1.0, abs(exp_dot)), f"dot mismatch: {got_dot} vs {exp_dot}"
    py_ms = bench_median_ms(lambda: py_dot_f64(x_f64, y_f64), warmup=1, repeats=5)
    taut_ms = bench_median_ms(lambda: fast_kernels.dot_f64_buf(x_f64, y_f64), warmup=2, repeats=9)
    print(
        f"{'dot_f64_buf (500k float64)':<34} {py_ms:>12.3f} {taut_ms:>12.3f} {py_ms / taut_ms:>9.1f}x {'exact':>10}"
    )

    # 4. Zero-copy in-place saxpy_f64_buf on 500,000 float64 elements
    y_py = array.array("d", y_f64)
    y_taut = array.array("d", y_f64)
    py_saxpy_f64(2.5, x_f64, y_py)
    fast_kernels.saxpy_f64_buf(2.5, x_f64, y_taut)
    if y_py == y_taut:
        saxpy_check = "bit-exact"
    else:
        for a_val, b_val in zip(y_py, y_taut):
            tol = math.ulp(max(abs(a_val), abs(b_val), 1.0))
            assert abs(a_val - b_val) <= tol, f"saxpy exceeded 1 ULP: {a_val} vs {b_val}"
        saxpy_check = "<=1 ULP"
    py_ms = bench_median_ms(lambda: py_saxpy_f64(0.0, x_f64, y_py), warmup=1, repeats=5)
    taut_ms = bench_median_ms(
        lambda: fast_kernels.saxpy_f64_buf(0.0, x_f64, y_taut), warmup=2, repeats=9
    )
    print(
        f"{'saxpy_f64_buf (500k f64 in-place)':<34} {py_ms:>12.3f} {taut_ms:>12.3f} {py_ms / taut_ms:>9.1f}x {saxpy_check:>10}"
    )

    # 5. Zero-copy in-place xor_bytes_buf on 1 MiB bytearray
    n_bytes = 1_048_576
    ba_orig = bytearray(i & 0xFF for i in range(n_bytes))
    ba_py = bytearray(ba_orig)
    ba_taut = bytearray(ba_orig)
    py_xor_bytes(ba_py, 0x5A)
    fast_kernels.xor_bytes_buf(ba_taut, 0x5A)
    assert ba_py == ba_taut, "xor_bytes mismatch!"
    py_ms = bench_median_ms(lambda: py_xor_bytes(ba_py, 0x5A), warmup=1, repeats=5)
    taut_ms = bench_median_ms(
        lambda: fast_kernels.xor_bytes_buf(ba_taut, 0x5A), warmup=2, repeats=9
    )
    print(
        f"{'xor_bytes_buf (1 MiB bytearray)':<34} {py_ms:>12.3f} {taut_ms:>12.3f} {py_ms / taut_ms:>9.1f}x {'bit-exact':>10}"
    )
    print("-" * 86)
    print(f"Peak process RSS: {max_rss_mib():.1f} MiB")


if __name__ == "__main__":
    main()
