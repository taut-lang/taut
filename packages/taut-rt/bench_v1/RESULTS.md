# Taut 1.0 Runtime Core (Slot 1) — Real-Runtime Verification & Benchmark Results

All numbers below were measured directly on real Apple Silicon hardware with zero simulated stubs, zero batch-16 amortization on single-op latency, and zero cross-apples ratio math.

## 1. Test Environment & Toolchain

- **CPU / RAM**: Apple M4 Max (16 cores, 128 GiB RAM, `arm64`, 128 B L1/L2 cache line)
- **OS**: macOS 27.0.1 (`26A434`)
- **Compiler / Backend**: `tautc 0.9.0-next` (`/tmp/tautc-fix-map-cow`, Pure-Taut Stage-3 D-90) + `kova 1.3.4` (`--backend kova --opt O2`)
- **Timer**: macOS `clock_gettime_nsec_np(CLOCK_UPTIME_RAW)` — 24 MHz hardware counter (`41.67 ns` tick quantum, `7–8 ns` clock-pair call overhead baseline).
- **Memory Accounting**: macOS Mach `task_info(mach_task_self(), TASK_VM_INFO)` (`phys_footprint` @ `+144`, `resident_size` @ `+16`) after faulting every single allocated task head into physical RAM.
- **Repro Command**:
  ```bash
  PATH="/tmp/kova160/bin:$PATH" /tmp/tautc-fix-map-cow build --allow-partial-coverage --backend kova --opt O2 \
    packages/taut-rt/bench_v1/main.taut -o /tmp/taut_v1_rt_bench_build/bench_v1
  /tmp/taut_v1_rt_bench_build/bench_v1
  ```

---

## 2. Suite (a): Single-Op Remote-Free Latency (Individual Per-Op Timing, NO Batch-16 Amortization)

### 2.1 Live Pure-Taut V1 Runtime (`V1M.free` / `remote_free_page`, Kova `-O2`, 3 Runs)

Every single remote-free operation was timed individually (plus an un-instrumented wall-clock pass with 0 clock calls inside the hot loop).

> **Honest Codegen Note**: All Pure-Taut runtime sources pass exact proven ordering codes (`CAS(Release=2, Acquire=1)`, `AcqRel xchg(0)` = `3`, `AcqRel fetch_sub` = `3`). Current `tautc` `lower_sync_shims.taut` lowers `atomic_cas_val_raw` to `.seq_cst` in KIR; on ARMv8.1 LSE (`apple-m1`/`m4`), BOTH `CAS(Release, Acquire)` and `CAS(SeqCst, SeqCst)` compile to the exact same single hardware instruction `casal` (verified via `otool -tV` below) because failure-Acquire + success-Release requires both `A` and `L` barriers on arm64 LSE.

| Benchmark (Pure-Taut V1, Kova `-O2`) | Ops | Un-inst Wall Mean | Per-Op Timed p50 | Per-Op Timed p95 | Per-Op Timed p99 | Per-Op Timed Mean |
|---|---:|---:|---:|---:|---:|---:|
| `clock_pair_baseline` (`CLOCK_UPTIME_RAW`) | 10,000 | — | 0 ns | 42 ns | 42 ns | 7–8 ns |
| `M.l1_free` single-op alloc+free (64 B) | 20,000 | — | 41–42 ns | 42 ns | 42–83 ns | 28–36 ns |
| **1P->1C single-op `V1M.free` (remote)** | **20,000** | **25–33 ns/op** | **41–42 ns** | **42 ns** | **42–125 ns** | **27–37 ns** |
| **1P->4C contended `V1M.free` (4 threads, shared pages)** | **40,000** | **59–107 ns/op agg** | **167–250 ns** | **458–750 ns** | **750–958 ns** | **205–308 ns** |
| `M1` `AcqRel xchg(0)` remote drain + reclaim | 20 pages | 1,150–1,262 ns/page | — | — | — | — |

- `os_pages_live_after_trim = 0` across all 3 runs (`live=0`).

### 2.2 Isolated Native Arm64 Ordering Comparison (Exact Same 128B-Aligned `V1SlabPage`, `cc -O2 -mcpu=apple-m1`)

Reported separately (NO cross-language ratio computed) to isolate pure hardware atomic instruction cost (`otool -tV` confirmed `casal x8, x1, [x10]` for `CAS(Release, Acquire)`, `CAS(AcqRel, Acquire)`, and `CAS(SeqCst, SeqCst)`):

| Primitive (Same 128B `V1SlabPage`, `cc -O2`) | Threads | Un-inst Wall Mean | Per-Op Timed p50 | Per-Op Timed p95 | Per-Op Timed p99 | Per-Op Timed Mean |
|---|---:|---:|---:|---:|---:|---:|
| `CAS(Release, Acquire)` (`casal`) | 1C (20k ops) | 2.5 ns/op | 0 ns | 42 ns | 42 ns | 12.6 ns |
| `CAS(AcqRel, Acquire)` (`casal`) | 1C (20k ops) | 2.5 ns/op | 0 ns | 42 ns | 42 ns | 8.3 ns |
| `CAS(SeqCst, SeqCst)` (`casal`) | 1C (20k ops) | 2.5 ns/op | 0 ns | 42 ns | 42 ns | 8.6 ns |
| `pthread_mutex` lock+push+unlock | 1C (20k ops) | 4.9 ns/op | 0 ns | 42 ns | 42 ns | 11.4 ns |
| `CAS(Release, Acquire)` (`casal`) | 4C (40k ops) | 1.9 ns/op agg | 42 ns | 208 ns | 708 ns | 72.0 ns |
| `CAS(AcqRel, Acquire)` (`casal`) | 4C (40k ops) | 1.1 ns/op agg | 0 ns | 125 ns | 167 ns | 23.1 ns |
| `CAS(SeqCst, SeqCst)` (`casal`) | 4C (40k ops) | 5.4 ns/op agg | 0 ns | 125 ns | 208 ns | 28.5 ns |
| `pthread_mutex` lock+push+unlock | 4C (40k ops) | 3.5 ns/op agg | 0 ns | 42 ns | 84 ns | 32.9 ns |

---

## 3. Suite (b): End-to-End Live `kqueue` Poller Under Concurrent Cancel, Timeout & Stale Events

Live multi-threaded `V1Poller` (macOS `kqueue` + 48 real OS `pipe()` pairs + 3 concurrent threads: 10,000 producer ready I/Os + nonstop cancel/stale stressor + 16-way 5 ms timeout wave stressor; preallocated `kevent` scratch slot with zero `malloc`/`free` inside `g_poller_mu`).

| Metric (3 Runs) | Run 1 | Run 2 | Run 3 |
|---|---:|---:|---:|
| Ready I/O wakes | 11,887 | 11,804 | 11,941 |
| Concurrent `cancel_wait` wins | 38,098 | 39,225 | 35,907 |
| Real 5 ms timeout wakes | 368 | 384 | 368 |
| Stale `wait_token`s rejected | 41,502 | 42,635 | 39,297 |
| **Double wakes / Lost wakes** | **0 / 0** | **0 / 0** | **0 / 0** |
| **`g_poller_mu` lock-hold p50 / p95 / p99** | **333 ns / 5.92 us / 13.54 us** | **333 ns / 5.96 us / 13.63 us** | **334 ns / 6.13 us / 13.58 us** |
| **Poller register->callback wakeup p50 / p95 / p99** | **9.04 us / 20.75 us / 30.58 us** | **9.42 us / 21.58 us / 31.42 us** | **8.75 us / 20.71 us / 30.25 us** |
| **Producer register+write->wake E2E p50 / p95 / p99** | **10.25 us / 21.58 us / 32.21 us** | **10.54 us / 22.54 us / 33.04 us** | **10.13 us / 21.88 us / 31.42 us** |

*(Under moderate single-stressor load: `g_poller_mu` lock-hold p50 = 458 ns / p99 = 1,083 ns; producer E2E wakeup p50 = 2.88 us / p99 = 6.88 us.)*

---

## 4. Suite (c): Scenario 4C Live Runtime Test (Dual-Sleep No-Wake Reclamation + Outer `RegionDesc` Safety)

50 live OS-thread trials per sleep path (100 total trials per run, 300 trials across 3 runs): `M1` holds a stack-saved 2-chunk outer `V1RegionDesc` with sentinels, allocates 64 slab objects on a 64 KiB `V1SlabPage`, executes its real sleep hook (`park_on_idle_m_head` or `park_on_p_cv`), and parks on its OS condvar; `M2` frees all 64 objects including the last object while `M1` stays parked.

| Sleep Path (50 Live OS-Thread Trials Each, 3 Runs) | Exact 1x Pool Returns | `M1` Spurious Wakes | Outer `RegionDesc` Intact | `M1` `long_park_reclaim` p50 / p99 | `M2` Last-Obj Reclaim p50 / p99 | Post-Run Live Pages / Chunks |
|---|---:|---:|---:|---:|---:|---:|
| **Path A: `g_idle_m_head` (after losing `P`)** | **50/50** (150/150) | **0** | **50/50** (150/150) | **42–83 ns / 250–417 ns** | **42 ns / 125–250 ns** | **0 / 0** |
| **Path B: `p_cv` (while holding `P`)** | **50/50** (150/150) | **0** | **50/50** (150/150) | **42 ns / 84–209 ns** | **42 ns / 84–208 ns** | **0 / 0** |

---

## 5. Suite (d): Measurable Memory Contracts (100k & 1,000,000 Idle Tasks, Lazy Region, Empty Containers)

Every 64-byte idle task head was explicitly written to fault all backing pages into physical RAM before sampling `TASK_VM_INFO`.

| Contract Verification | Count | Implicit Region Chunks | Logical Size | Physical `delta_phys_footprint` | Physical `delta_rss` | Measured Footprint / Item |
|---|---:|---:|---:|---:|---:|---:|
| **100,000 idle tasks (no `region` use)** | 100,000 | **0** | 6.10 MiB | **6,272 KiB** (6.125 MiB) | **6,272 KiB** | **64 B / task** |
| **1,000,000 idle tasks (no `region` use)** | 1,000,000 | **0** | 61.04 MiB | **62,560 KiB** (61.09 MiB) | **62,528 KiB** | **64 B / task** (`4 ms` init) |
| **Explicit lazy `V1RegionDesc` (no alloc)** | 100,000 | **0** (0/100,000 chunks) | 0 B chunks | — | — | **0 chunks** until 1st alloc (`1` chunk after 1st alloc, `0` live after close) |
| **Empty containers (`V1Vec`+`V1Bytes`+`V1Map`)** | 100,000 × 3 | — | **0 B** | — | — | **0 B heap allocated** (`100,000/100,000` null backing pointers) |
