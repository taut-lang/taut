# Taut Continuous Performance, Compile Speed, Binary Size, Formal Verification & GPU/AI Dashboard

> Auto-generated from reproducible in-repo benchmarks via `python3 benchmarks/track.py`. Live tracking issue: **#86**.

## Latest Snapshot Metadata

- **Commit**: `e899f5c` (`main`)
- **Measured At (UTC)**: `2026-12-08T06:23:51Z`
- **Host**: `Apple M4 Max` (16 cores, 128.0 GB RAM) · `macOS-27.0.1-arm64-arm-64bit-Mach-O`
- **C Toolchain**: `Homebrew clang version 22.1.8` (`clang -O3`)
- **Rust Toolchain**: `rustc 1.100.0 (0ef1bc386 2026-11-09)` (`rustc -C opt-level=3`)
- **Go Toolchain**: `go version go1.27.4 darwin/arm64` (`go build`)
- **Taut Toolchain**: `Taut LLVM 22 -O3 ThinLTO AOT (taut)` (L0/L1 verified + LLVM 22 `-O3` ThinLTO)

## Executive Summary

| Dimension | Latest Measured Result | Reference / Comparison |
| --- | --- | --- |
| **Core Language Runtime (9 benchmarks geomean)** | **`1.01×` faster than C (`-O3`, `0.99×` time)** | `1.02×` faster than Rust · **`1.32×` faster than Go** (`0.76×` time) |
| **Stdlib Containers & Cyclic Graph Runtime (7 benchmarks geomean)** | **`1.28×` faster than C (`-O3`, `0.78×` time)** | `1.30×` faster than Rust · **`3.26×` faster than Go** (`0.31×` time) |
| **Full 16-Benchmark Runtime Geomean** | **`1.12×` faster than C (`-O3`, `0.89×` time)** | `1.13×` faster than Rust · **`1.96×` faster than Go** (`0.51×` time) |
| **Compiled Binary Size (16 workloads)** | **`32.8 KB – 51.5 KB`** (median `33.8 KB`) | C: `32.7 KB–49.1 KB` · Rust: `460.7 KB–557.6 KB` · Go: `2.32 MB–3.59 MB` |
| **Cold Compile Time (16 benchmarks median)** | Taut check **`32.2 ms`** · AOT `-O3` (incl. formal verify) **`239.1 ms`** | C `-O3`: `132.6 ms` · Rust `-O3`: `127.0 ms` · Go: `110.2 ms` |
| **Compiler Verification Throughput (10,675 LOC, 4,151 L0/L1 proofs)** | **`495.3 ms` cold parallel** (21,552 LOC/s) | `197.8 ms` 1-fn edit · **`86.4 ms` warm cache** |
| **Compiler Native AOT Build (10,675 LOC, `-O2`)** | **`912.7 ms` cold** (11,696 LOC/s) | **`129.1 ms` warm `fastbin_v1`** (7.1× faster) |
| **Zero-Annotation Formal Verification** | Benchmarks (16 files, `0.00%` annot): **`1778` auto-proved** (`618` bounds, `1058` nsw) | Stdlib (5 files): **`1139` auto + `1027` contract** (`906` Farkas kernel-audited) |
| **GPU / AI Tile-IR Utilization (Apple M4 Max)** | FP16 GEMM **`14.50 TFLOPS`** (`98.6%` MPS) · FlashAttn-2 `D=128` **`9.54 TFLOPS`** | RMSNorm `456.5 GB/s` (`83.6%` of 546 GB/s M4 Max peak) · Q4_0 GEMV `618.8 GB/s` |
| **Single-File Dev Loop (`01_fib.taut`)** | check `7.2 ms` cold / `6.8 ms` warm · JIT `6.9 ms` | AOT `-O2`: `135.6 ms` · `-O3`: `132.0 ms` |
| **Memory & C10K+ Concurrency vs Go (`benchmarks/concurrency/`)** | Idle **`2.23 MB`** (`4.6×` lower) · C10K Peak **`6.11 MB`** (`44.5×` lower vs Go `272.1 MB`) | C10K HTTP **`1.07×` QPS** & **`1.2×` lower P99** · Live-heap P99.99 **`25.8×` lower** (`15.9 µs` vs `366.0 µs` max) · C50K **`2.05×` faster** |
| **Taut Compiler Binary (`target/release/taut`)** | **`25.18 MB`** | Includes parser, verifier, Z3 bridge, Farkas kernel, Cranelift JIT, LLVM 22 AOT, GPU Tile IR & LSP |

## 1. Cross-Language Runtime & Binary Size (C vs Rust vs Go vs Taut)

Metric: median process CPU time (`os.wait4` user+sys, ms), interleaved rounds (`warmup=1`, `reps=5`). Exact 64-bit checksums match across all 4 languages; Taut verifies L0/L1 proofs and `live_objects == 0` on exit.

| Benchmark | C (`-O3`) | Rust (`-O3`) | Go | Taut (`-O3`) | Taut / C | Taut / Rust | Taut / Go | C Size | Rust Size | Go Size | **Taut Size** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `01_fib` | 181.57 ms | 180.67 ms | 229.07 ms | **177.36 ms** | `0.98×` | `0.98×` | `0.77×` | 32.7 KB | 461.1 KB | 2.32 MB | **32.8 KB** |
| `02_compute_loop` | 65.27 ms | 66.20 ms | 91.98 ms | **65.25 ms** | `1.00×` | `0.99×` | `0.71×` | 32.7 KB | 460.7 KB | 2.32 MB | **32.8 KB** |
| `03_sieve` | 8.12 ms | 8.20 ms | 12.97 ms | **8.02 ms** | `0.99×` | `0.98×` | `0.62×` | 32.8 KB | 477.3 KB | 2.32 MB | **33.5 KB** |
| `04_hashmap` | 15.85 ms | 15.23 ms | 15.62 ms | **14.32 ms** | `0.90×` | `0.94×` | `0.92×` | 33.1 KB | 480.8 KB | 2.32 MB | **50.8 KB** |
| `05_json` | 6.11 ms | 6.15 ms | 14.94 ms | **6.16 ms** | `1.01×` | `1.00×` | `0.41×` | 33.2 KB | 479.4 KB | 3.59 MB | **51.3 KB** |
| `06_dyn_dispatch` | 5.52 ms | 5.62 ms | 7.72 ms | **5.57 ms** | `1.01×` | `0.99×` | `0.72×` | 32.9 KB | 461.9 KB | 2.32 MB | **33.7 KB** |
| `07_simd_dot` | 36.91 ms | 37.82 ms | 38.20 ms | **37.07 ms** | `1.00×` | `0.98×` | `0.97×` | 32.7 KB | 461.2 KB | 2.32 MB | **33.5 KB** |
| `08_packet_codec` | 37.73 ms | 37.68 ms | 28.20 ms | **37.47 ms** | `0.99×` | `0.99×` | `1.33×` | 32.7 KB | 460.7 KB | 2.32 MB | **32.8 KB** |
| `09_mpmc_threads` | 65.97 ms | 66.10 ms | 92.47 ms | **65.67 ms** | `1.00×` | `0.99×` | `0.71×` | 32.9 KB | 557.6 KB | 2.32 MB | **51.5 KB** |
| `11_int_hashmap` | 13.44 ms | 13.86 ms | 20.73 ms | **12.27 ms** | `0.91×` | `0.89×` | `0.59×` | 49.0 KB | 479.8 KB | 2.32 MB | **34.4 KB** |
| `12_list_sort` | 13.28 ms | 5.28 ms | 19.84 ms | **5.84 ms** | `0.44×` | `1.11×` | `0.29×` | 49.0 KB | 478.2 KB | 2.32 MB | **33.9 KB** |
| `13_deque_queue` | 2.20 ms | 4.81 ms | 6.54 ms | **2.27 ms** | `1.03×` | `0.47×` | `0.35×` | 32.7 KB | 461.7 KB | 2.32 MB | **34.4 KB** |
| `14_binary_heap` | 13.99 ms | 17.09 ms | 45.28 ms | **10.68 ms** | `0.76×` | `0.62×` | `0.24×` | 48.9 KB | 461.6 KB | 2.32 MB | **33.8 KB** |
| `15_ordered_map` | 18.03 ms | 13.71 ms | 31.00 ms | **11.58 ms** | `0.64×` | `0.84×` | `0.37×` | 49.1 KB | 478.6 KB | 2.32 MB | **50.6 KB** |
| `16_pod_record_vec` | 4.22 ms | 4.78 ms | 16.00 ms | **4.16 ms** | `0.99×` | `0.87×` | `0.26×` | 48.9 KB | 461.6 KB | 2.32 MB | **33.4 KB** |
| `17_cyclic_graph_churn` | 6.79 ms | 8.12 ms | 33.47 ms | **6.14 ms** | `0.90×` | `0.76×` | `0.18×` | 32.8 KB | 478.3 KB | 2.32 MB | **33.8 KB** |
| **Summary (16 benchmarks: Geomean / Median Size)** | — | — | — | — | **`0.89×`** | **`0.88×`** | **`0.51×`** | `32.9 KB` | `469.6 KB` | `2.32 MB` | **`33.8 KB`** |

### 1B. Memory Footprint, C10K+ Concurrency & Tail-Latency Jitter (Taut vs Go)

Reproducible head-to-head suite (`python3 benchmarks/concurrency/run_c10k_vs_go.py`, `Darwin arm64`): (1) Real HTTP/1.1 Keep-Alive server (`std.net.http.http_serve_sharded` vs Go `net/http`) driven by an identical C11 `kqueue`/`epoll` client across 0, 100, and 10,000 live TCP connections (`0` connection/request errors); (2) C10K in-flight request window over a 500k live-heap session store (1.2M escaping heap reqs, exact 64-bit checksum `4484337443944960173`); (3) C50K parallel task fan-out (50,000 concurrent M:N tasks vs 50,000 Go goroutines, exact checksum `-2105416542988571402`).

| Workload / Metric | **Taut (`-O3` AOT)** | Go (`-ldflags='-s -w'`) | **Taut Advantage** |
| --- | ---: | ---: | --- |
| HTTP Server Binary Size | **`105.3 KB`** | `5463.5 KB` | **`51.9×` smaller** |
| Low Concurrency · Idle RSS (0 conns) | **`2.23 MB`** | `10.20 MB` | **`4.6×` lower RSS** |
| Low Concurrency · 100 Keep-Alive Conns RSS / QPS | **`4.36 MB`** · `126,687 req/s` | `21.62 MB` · `116,502 req/s` | **`5.0×` lower RSS** · **`1.09×` faster** |
| C10K (10,000 Live Conns) · Connected Idle RSS | **`4.36 MB`** | `144.86 MB` | **`33.2×` lower RSS** |
| C10K (10,000 Live Conns) · Peak Active RSS | **`6.11 MB`** | `272.14 MB` | **`44.5×` lower RSS** |
| C10K (10,000 Live Conns) · Throughput (50k reqs, 0 err) | **`119,676 req/s`** | `112,161 req/s` | **`1.07×` higher QPS** |
| C10K (10,000 Live Conns) · Tail Latency (P50 / P99 / Max) | **`8.05 / 16.20 / 19.08 ms`** | `8.38 / 19.62 / 25.15 ms` | **`1.2×` lower P99 & Max spike** |
| C10K Live-Heap (500k objs, 1.2M reqs) · Peak RSS | **`104.77 MB`** | `143.62 MB` | **`1.37×` lower RSS** |
| C10K Live-Heap · GC-Jitter Tail (P99 / P99.9 / P99.99 / Max) | **`375 ns / 583 ns / 2.83 µs / 15.9 µs`** | `1125 ns / 3500 ns / 73.21 µs / 366.0 µs` | **`25.8×` lower P99.99 · `23.0×` lower Max GC spike** |
| C50K Parallel Tasks (50,000 tasks) · Wall Time & Peak RSS | **`6.26 ms`** (`7.99M/s`) · **`7.59 MB`** | `12.80 ms` (`3.91M/s`) · `11.97 MB` | **`2.05×` faster** · **`1.58×` lower RSS** |

## 2. Compile-Time Comparison, Scalability & Artifacts

### 2A. Per-Benchmark Cold Compile Time (C vs Rust vs Go vs Taut)

Cold single-file compile times measured end-to-end (`TAUT_NO_CACHE=1`). Note that Taut's `taut build --opt O3` includes **Fail-Closed L0/L1 formal verification** + LLVM 22 `-O3` ThinLTO codegen + native linking; `taut check` shows pure parse + typecheck + formal verification latency.

| Benchmark | C (`clang -O3`) | Rust (`rustc -O3`) | Go (`go build`) | Taut (`taut check`) | **Taut (`build -O3`)** | Build vs C | Build vs Rust | Build vs Go |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `01_fib` | 125.6 ms | 96.0 ms | 107.1 ms | `7.1 ms` | **134.3 ms** | `1.07×` | `1.40×` | `1.25×` |
| `02_compute_loop` | 117.0 ms | 92.8 ms | 103.3 ms | `7.0 ms` | **132.0 ms** | `1.13×` | `1.42×` | `1.28×` |
| `03_sieve` | 144.2 ms | 126.9 ms | 110.7 ms | `22.1 ms` | **198.3 ms** | `1.38×` | `1.56×` | `1.79×` |
| `04_hashmap` | 144.3 ms | 193.5 ms | 111.9 ms | `44.8 ms` | **361.0 ms** | `2.50×` | `1.87×` | `3.23×` |
| `05_json` | 163.0 ms | 181.9 ms | 126.3 ms | `56.9 ms` | **412.9 ms** | `2.53×` | `2.27×` | `3.27×` |
| `06_dyn_dispatch` | 121.1 ms | 103.3 ms | 104.6 ms | `6.8 ms` | **167.3 ms** | `1.38×` | `1.62×` | `1.60×` |
| `07_simd_dot` | 124.2 ms | 112.7 ms | 117.6 ms | `10.2 ms` | **188.5 ms** | `1.52×` | `1.67×` | `1.60×` |
| `08_packet_codec` | 117.6 ms | 91.6 ms | 104.5 ms | `7.0 ms` | **132.5 ms** | `1.13×` | `1.45×` | `1.27×` |
| `09_mpmc_threads` | 118.7 ms | 222.4 ms | 111.2 ms | `14.8 ms` | **315.6 ms** | `2.66×` | `1.42×` | `2.84×` |
| `11_int_hashmap` | 154.3 ms | 208.9 ms | 109.7 ms | `47.8 ms` | **313.3 ms** | `2.03×` | `1.50×` | `2.86×` |
| `12_list_sort` | 159.1 ms | 171.8 ms | 115.6 ms | `100.9 ms` | **352.3 ms** | `2.21×` | `2.05×` | `3.05×` |
| `13_deque_queue` | 133.3 ms | 113.7 ms | 107.2 ms | `54.2 ms` | **235.7 ms** | `1.77×` | `2.07×` | `2.20×` |
| `14_binary_heap` | 131.8 ms | 127.0 ms | 104.6 ms | `42.5 ms` | **242.5 ms** | `1.84×` | `1.91×` | `2.32×` |
| `15_ordered_map` | 150.7 ms | 242.2 ms | 111.3 ms | `76.3 ms` | **473.6 ms** | `3.14×` | `1.96×` | `4.26×` |
| `16_pod_record_vec` | 127.5 ms | 121.9 ms | 111.6 ms | `19.4 ms` | **198.2 ms** | `1.55×` | `1.63×` | `1.78×` |
| `17_cyclic_graph_churn` | 155.2 ms | 148.9 ms | 103.2 ms | `42.4 ms` | **254.5 ms** | `1.64×` | `1.71×` | `2.47×` |
| **Median (16 files)** | `132.6 ms` | `127.0 ms` | `110.2 ms` | **`32.2 ms`** | **`239.1 ms`** | `1.75×` (geo) | `1.70×` (geo) | `2.16×` (geo) |
| **Total (16 files)** | `2188 ms` | `2355 ms` | `1760 ms` | **`560 ms`** | **`4113 ms`** | — | — | — |

### 2B. Compiler Scalability (10,675 LOC · 21 Files · 642 Functions · 4,151 Proofs)

| Phase | Mode / Cache State | Wall Time | Throughput / Speedup |
| --- | --- | ---: | ---: |
| 1. Cold serial `taut check` | No cache, single-thread Z3 | `2862.8 ms` | 3,728 LOC/s (`1.00×`) |
| 2. Cold parallel `taut check` | Multi-core LPT work-stealing + persistent Z3 | **`495.3 ms`** | 21,552 LOC/s (**`5.78×`**) |
| 3. 1-fn edit incremental `taut check` | Span-shifting edit in 1/20 modules (`fn_v1`) | **`197.8 ms`** | **`14.47×`** vs serial (`2.50×` vs cold parallel) |
| 4. Full warm unchanged `taut check` | Module-level cache hit (median of 3) | **`86.4 ms`** | **`33.15×`** vs cold serial |
| 5. Cold `taut build --opt O2` | Full IR emission + LLVM `-O2` + link | `912.7 ms` | 11,696 LOC/s (`1.00×`) |
| 6. Warm `fastbin_v1` `taut build --opt O2` | Whole-build AOT fast cache hit (checksum `142041`) | **`129.1 ms`** | **`7.07×`** vs cold build |

### 2C. Single-File Dev Loop, Real Application Artifacts & Self-Host Bootstrap

| Target / Workload | Metric | Measured Result |
| --- | --- | ---: |
| `target/release/taut` | Compiler release binary size | **25.18 MB** |
| `benchmarks/taut/01_fib.taut` | Cold / Warm `taut check` | `7.2 ms` / `6.8 ms` |
| `jit_smoke.taut` (`fib(10)`) | Cold Cranelift JIT compile + run (`taut run`) | `6.9 ms` |
| `benchmarks/taut/01_fib.taut` | Cold LLVM AOT `-O2` / `-O3` build | `135.6 ms` / `132.0 ms` |
| `benchmarks/taut/01_fib.taut` | Standalone `-O3` native binary size | **32.8 KB** (stripped `32.8 KB`) |
| `examples/stdlib_test.taut` (Full standard-library regression suite) | Cold `-O3` build / binary size | `2595.0 ms` / **252.0 KB** |
| `benchmarks/taut/http_rps_bench.taut` (4-worker native HTTP/1.1 loopback server) | Cold `-O3` build / binary size | `783.8 ms` / **105.0 KB** |
| `examples/agent/cli_agent.taut` (HTTPS/SSE LLM CLI agent) | Cold `-O3` build / binary size | `1593.9 ms` / **220.4 KB** |
| Stage-3 0%-Rust Self-Host Fixed Point (`verify_fixed_point.sh`) | Full Stage-3 == Stage-4 bit-exact SHA-256 build + verify | **`4771.7 ms`** (PASS) |

## 3. Formal Verification Coverage, Zero-Annotation Burden & Competitor Comparison

**Design Philosophy — Zero-Annotation Automatic Verification First**: Taut automatically proves array/list bounds (forward, countdown, and offset loops), overflow-free integer arithmetic (`nsw` on `+`, `-`, `*`, `+=`, `-=`), non-zero divisors, and infallible casts on **ordinary code with zero annotations**, while offering opt-in progressive contracts (`where`, `requires`/`ensures`/`old()`, `invariant`/`decreases`, `@verify.model_check`, `@evolve.migration`) only where domain invariants matter.

### 3A. Measured Live Verification Telemetry (`taut check --json`, Cold `TAUT_NO_CACHE=1`)

| Target Suite / Module | LOC | Explicit Annot. | Annot. Density | Cold `check` | L0-Fast | L1-Z3 | **Zero-Annot. Auto** | Bounds Elided | `nsw` No-Ov | Div != 0 | Contracts | Farkas Kernel |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **All 16 Benchmarks (Ordinary Code)** | 621 | 0 | **`0.00%`** | `32.8 ms` med (`600 ms` tot) | 2243 | 208 | **1778** | 618 | 1058 | 102 | 1734 | 1402 |
| **Core Stdlib Collections (5 modules)** | 3,449 | 39 | `1.13%` | `61.5 ms` med (`305 ms` tot) | 1353 | 166 | **1139** | 441 | 647 | 51 | 1027 | **906** |
| &nbsp;&nbsp;`std/collections/deque.taut` | 339 | 5 | `1.47%` | `61.5 ms` | 364 | 33 | **201** | 48 | 138 | 15 | 334 | 177 |
| &nbsp;&nbsp;`std/collections/algo.taut` | 983 | 9 | `0.92%` | `74.9 ms` | 258 | 17 | **325** | 131 | 180 | 14 | 130 | 258 |
| &nbsp;&nbsp;`std/collections/map.taut` | 617 | 1 | `0.16%` | `44.8 ms` | 273 | 3 | **146** | 28 | 105 | 13 | 235 | 128 |
| &nbsp;&nbsp;`std/collections/ordered_map.taut` | 986 | 16 | `1.62%` | `81.0 ms` | 286 | 72 | **340** | 158 | 180 | 2 | 198 | 254 |
| &nbsp;&nbsp;`std/collections/heap.taut` | 524 | 8 | `1.53%` | `43.2 ms` | 172 | 41 | **127** | 76 | 44 | 7 | 130 | 89 |

### 3B. Formal Verification Scope & Developer Burden vs Industry Tools

| Capability / Trade-Off | **Taut** | **Rust** | **Verus (Rust)** | **Flux (Rust)** | **Lean 4** | **Dafny** | **Ada / SPARK** | **Zig / Go / Mojo** |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **Zero-Annotation Safety on Ordinary Code** | **Built-in L0+L1** (auto bounds elision on forward/countdown/offset loops, `nsw` overflow proofs, div!=0, directly feeds LLVM AOT) | Ownership/memory safety only; bounds/overflow runtime checks (LLVM opt best-effort) | Needs `requires`/loop invariants for most code | Refinement types on signatures; lightweight | Manual tactics/proofs for indexing | Needs loop invariants | Strong auto-VC (AoRTE) in SPARK subset | Runtime panics / UB (Zig debug) |
| **Type & Record Invariants (`where` / `mutate`)** | **First-class in language**: `type Port = Int where ...`, cross-field `record ... where`, transactional `mutate` + subtype `refine_cast` | Newtype runtime validation | Spec functions + `invariant` | First-class liquid refinements (`#[flux::sig]`) | Dependent types (`Subtype`, Sigma) | Subset types + class invariants | Dynamic/static `Type_Invariant` & `Dynamic_Predicate` | None |
| **Contracts, Termination & Ghost Code** | **Native** `requires`/`ensures`/`old()`, loop `invariant`/`decreases`, `@ghost` (0-byte erasure + `E0703` non-interference) | None built-in | **Very strong** (full ghost/tracked/proof modes + quantifiers) | Pre/post refinements (no general ghost proofs) | **Strongest** (full dependent type theory + mathlib) | **Very strong** (full Hoare logic + ghost + lemmas) | **Strong** (`Pre`/`Post`/`Ghost`/`Loop_Variant`) | None |
| **Failure Semantics & Soundness** | **Fail-Closed** (unproved obligation blocks AOT build; MIR + AST hybrid verifier) | Type/borrow errors fail compile; arithmetic/bounds checked at runtime | Fail-Closed (Z3) | Fail-Closed (Fixpoint/Z3) | Fail-Closed (kernel) | Fail-Closed (Boogie/Z3) | Fail-Closed in GOLD/PLATINUM SPARK | Runtime checks only |
| **Independent Proof Kernel / TCB** | **In-process zero-dep `FarkasUnsat` kernel** + `.smt2` certificate export & replay (`taut verify-proofs`) | N/A | Trusts Z3 + Verus encoder | Trusts Fixpoint/Z3 | **Gold standard** tiny dependent kernel | Trusts Boogie + Z3 | Trusts Why3 + Alt-Ergo/Z3/CVC5 | N/A |
| **Counterexample & IDE Ergonomics** | **Sanitized Z3 counterexamples** (user vars only), structured LSP `data.counterexample`, 1-click `@test` repro synthesis, per-fn hover/inlay/codelens | Top-tier borrow-checker diagnostics | Improving; SMT timeouts/triggers require expertise | Good liquid type error spans | Interactive tactic state (best for math/proofs) | Good VS Code counterexamples | GNATprove IDE integration | Standard IDE diagnostics |
| **Protocol Model Checking & Concurrency** | **Built-in** `impl StateMachine` + `@verify.model_check` (BFS + Tarjan-SCC liveness + Quint/TLA+ export) + `@lock.lattice` deadlock freedom | `Send`/`Sync` race freedom; no built-in model checker | Ghost concurrency tokens (very expressive, high effort) | None | External | None built-in | Ravenscar tasking analysis | Go race detector (runtime) |
| **GPU Kernel & Schema Evolution Proofs** | **Built-in** `@gpu.kernel` `E0842` barrier uniformity + `E0843` disjoint-write proofs; `@evolve.migration` SMT bidirectional lenses | None | None | None | None | None | None | None |
| **Developer Burden & Compile-Time Cost** | **Low (progressive)**: ~0% annotations for safety; `7.2 ms` single-file / `495 ms` 10k-LOC parallel (L0 handles majority before Z3) | Medium (`'a` lifetimes), slow release builds | **High** (2–5× proof-to-code ratio, trigger tuning) | **Low–Medium** (lightweight annotations, Rust-only) | **High** for systems code (proof engineering) | **Medium–High** (verification-first language, GC/slow runtime) | **Medium** (restricted SPARK Ada subset) | **Very Low** (no formal proofs) |
| **Intentional Formal Boundary (vs Lean/Mathlib)** | Covers 100% of Taut programming constructs (incl. user-ADT structural induction for compilers/sorts, `√2` irrationality, zero-`sorry` Lean 4.36 export); intentionally omits higher-order Mathlib universes/quotient types (see `docs/formal-verification-best-practices.md`) | No contract prover | High proof burden, Rust ecosystem coupling | Limited to linear refinements | Systems runtime/FFI ergonomics | Runtime perf lags C/Rust/Taut | Niche Ada ecosystem | No formal guarantees |

## 4. AI Capability, GPU Utilization (% Roofline) & GPU Efficiency Comparison

### 4A. Apple Silicon Metal Tile-IR Kernels — Roofline Utilization & Efficiency (Apple M4 Max)

Compiler-generated Tile-IR headers (`crates/taut-gpu/src/tile_ir/emit_metal.rs` -> `std/gpu/metal/tile_*_generated.h`, zero hand edits, CI drift-guarded) autotuned on physical hardware with persistent hardware cache (`~/.cache/taut/gpu_autotune_v1.json`) and steady-state GPU DVFS pre-heat. Apple M4 Max unified memory bandwidth ceiling = **`546 GB/s`**.

| Kernel (Tile-IR Compiler Output) | Shape | Taut Latency | Baseline / Ref | Measured Throughput | GPU Utilization / Efficiency |
| --- | --- | ---: | ---: | ---: | ---: |
| FP16 `simdgroup_float8x8` Autotuned GEMM (`tile_gemm_f16_generated.h`) | `1024×1024×1024` | `0.1659 ms` | Apple MPS `0.1529 ms` | **`12.94 TFLOPS`** (MPS `14.05`) | **`92.1%` of Apple MPS** (err `0.0000`) |
| FP16 `simdgroup_float8x8` Autotuned GEMM (`tile_gemm_f16_generated.h`) | `2048×2048×2048` | `1.1849 ms` | Apple MPS `1.1686 ms` | **`14.50 TFLOPS`** (MPS `14.70`) | **`98.6%` of Apple MPS** (err `0.0000`) |
| FP16 Causal FlashAttention-2 (`tile_flash_attn_generated.h`) | `16x2048x64` | `0.8640 ms` | FP64 CPU exact ref | **`9.94 TFLOPS`** | **`67.6%` of dense MPS GEMM peak** (err `0.00003`) |
| FP16 Causal FlashAttention-2 (`tile_flash_attn_generated.h`) | `16x2048x128` | `1.8004 ms` | FP64 CPU exact ref | **`9.54 TFLOPS`** | **`64.9%` of dense MPS GEMM peak** (err `0.00002`) |
| FP16 FlashAttention-2 Backward `dQ/dK/dV` (`tile_flash_attn_bwd_generated.h`) | `8x512x128` | `0.5424 ms` | FP64 CPU analytical grad | **`2.47 TFLOPS`** | zero-atomic exact grad (err `0.00006`) |
| FP16 GQA KV-Cache FlashDecoding (`tile_gqa_decode_generated.h`) | `32q_8kv_x4096x128` | `0.0429 ms` | FP64 CPU exact ref | **`391.7 GB/s`** | **`71.7%` of 546 GB/s M4 Max BW** (err `0.00000`) |
| FP16 Fused SwiGLU + Sparse MoE Top-K (`tile_moe_swiglu_generated.h`) | `E8_top2_4096x2048` | `0.1400 ms` | FP64 CPU exact ref | **`479.5 GB/s`** | **`87.8%` of 546 GB/s M4 Max BW** (err `0.00000`) |
| Fused FP32 `float4` SIMD RMSNorm (`tile_rmsnorm_generated.h`) | `4096x4096` | `0.2940 ms` | FP64 CPU exact ref | **`456.5 GB/s`** | **`83.6%` of 546 GB/s M4 Max BW** (err `0.000000`) |
| Quantized `Q4_0` GEMV (`tile_q4_0_gemv_generated.h`) | `8192x4096` | `0.0306 ms` | M4 Max DRAM/SLC BW | **`618.8 GB/s`** | **`113.3%` of DRAM peak (SLC-assisted)** |

### 4B. Multi-Vendor Physical GPU Receipts, Pure-Taut LLM Inference & Backend Matrix

End-to-end hosted Float32 2-layer MLP (`256×256`, including host packing, H2D/D2H transfers, compute & exact output verification; see [`docs/gpu-bounded-execution.md`](../docs/gpu-bounded-execution.md) and [`benchmarks/gpu/hosted_mlp/`](../benchmarks/gpu/hosted_mlp/)):

| Physical Device / Workload | Backend | Warm CPU / Ref | Warm GPU / Taut | Speedup / Utilization | Verification Receipt |
| --- | --- | ---: | ---: | ---: | --- |
| Apple M4 Max (2-layer FP32 MLP `256×256`) | Metal | `20.364 ms` | **`1.057 ms`** | **`19.3×` vs CPU** | `benchmarks/gpu/hosted_mlp/results_m4_max.json` |
| Apple M4 Max (`Llama-3.2-1B` 100% Pure-Taut LLM) | Metal (`std/ai/llm`) | Legacy 20k-LOC ObjC engine | **`415+ tok/s` Q4_0 · `290 tok/s` Q8_0** | `5.4 ms` TTFT · `157 ms` load (0 AI C/ObjC shims) | `std/ai/llm.taut` + `std/ai/kernels.taut` |
| NVIDIA Tesla T4 (SM 7.5, 2-layer FP32 MLP) | CUDA PTX | `42.220 ms` | **`1.200 ms`** | **`35.2×` vs CPU** (`live_objects == 0`) | `benchmarks/gpu/hosted_mlp/results_colab_t4.json` |
| NVIDIA L4 (Ada SM 8.9, 2-layer FP32 MLP + QKV) | CUDA PTX | `44.693 ms` | **`1.118 ms`** | **`40.0×` vs CPU** + 12/12 QKV readback | `benchmarks/gpu/hosted_mlp/results_gce_l4.json` |
| NVIDIA RTX PRO 6000 Blackwell (SM 12.0, MLP) | CUDA PTX | `27.412 ms` | **`0.369 ms`** | **`74.3×` vs CPU** (`live_objects == 0`) | `benchmarks/gpu/hosted_mlp/results_colab_blackwell.json` |
| CUDA Tile-IR LLM Suite (GEMM SM90/120, GQA Decode, MoE SwiGLU, FlashAttn-2 Bwd) | CUDA (`tile_*_generated.cuh`) | `nvcc`/cuBLASLt | 4 headers byte-exact + CI verified | Hardware-gated (pending SM90/SM120 runner) | `std/gpu/cuda/tile_*_generated.cuh` |
| AMD ROCm / Google TPU StableHLO & MLIR | HIPRTC / StableHLO / MLIR | IREE CPU / 4-arch HIPRTC | CI compile & IREE numeric PASS | Hardware-gated (pending physical ROCm/TPU) | `benchmarks/gpu/compare_tpu.py` + CI HIPRTC job |

### 4C. AI Capability, GPU Utilization & Efficiency Comparison vs Industry Frameworks

| Dimension | **Taut** | **Apple MPS / MLX** | **PyTorch + Triton** | **Mojo / MAX** | **CUDA / cuBLASLt** | **llama.cpp** | **JAX / XLA** |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **Single-Source CPU + GPU + Autograd** | **Native single language**: `@gpu.kernel`, `@gpu.graph`, `std/nn` AMP/VJP, `std/ai/llm`, CPU+GPU same syntax | C++/ObjC/Python + separate MSL shaders | Python host + Triton DSL / C++ CUDA extensions | Single-source Mojo + MAX engine | C++ host + CUDA C++ | C/C++ + hand-tuned Metal/CUDA/CPU backends | Python + XLA HLO compiler |
| **Compile-Time Shape & GPU Safety Proofs** | **Built-in Fail-Closed**: dependent `Matrix[M, K]`/`Tensor` shape proofs, `E0842` barrier uniformity, `E0843` disjoint-write race proofs | Runtime shape checks | Runtime shape errors (some `torch.compile` guards) | Compile-time parameterized shapes (no SMT race/barrier proofs) | None (manual synchronization) | None | Static trace-time shape check (no kernel race proofs) |
| **Apple M4 Max GPU Utilization (Measured)** | **98.6% of MPS** FP16 GEMM (`14.50 TFLOPS`), **64.9% dense peak** Causal FlashAttn-2 (`9.54 TFLOPS`), **83.6% BW** RMSNorm (`456.5 GB/s`), **618.8 GB/s** Q4_0 GEMV | 100% MPS baseline (`14.70 TFLOPS` GEMM); MLX ~90–98% MPS | MPS backend lags native Metal on fused kernels; no Triton Metal | Metal GPU support early/evolving | N/A (NVIDIA only) | Top-tier hand-written Metal Q4_0/FlashAttn | CPU/limited Metal plugin |
| **Automated Kernel Closed Loop (Tile-IR + Autotune)** | **Compiler-generated Tile-IR** (Metal + CUDA SM89/90/120) + physical-hardware autotuner + persistent JSON cache + FP64 ref check | Closed-source vendor kernels (MPS) / hand-written (MLX) | Triton autotuner (excellent on CUDA/ROCm) | MAX Graph + Mojo autotuning | CUTLASS / cuBLASLt heuristics (NVIDIA ceiling) | Hand-tuned per-arch C++/Metal/CUDA | XLA autotuner (strongest on TPU/CUDA) |
| **LLM Inference & Training** | **415+ tok/s** Q4_0 `Llama-3.2-1B` pure-Taut Metal + AMP/VJP/AdamW + multi-rank AllReduce (small model coverage so far) | Strong Apple Silicon LLM inference & LoRA (MLX) | **Industry #1** for training & model breadth | Strong MAX serving engine | **Industry #1** peak NVIDIA kernel perf | **Industry #1** local quantized LLM breadth | **Industry #1** TPU & large-scale SPMD training |
| **Python Ecosystem Bridge** | **Native PEP 703 No-GIL `.so` + PEP 517 `.whl` + `.pyi` + PEP 3118 & DLPack zero-copy** (`taut build --export python`) | MLX native Python bindings | Native Python | Python interop via MAX/Mojo | PyCUDA / CuPy / PyTorch bindings | `llama-cpp-python` bindings | Native Python |
| **Honest Remaining AI/GPU Gaps in Taut** | Physical SM90/SM120 CUDA dense sweeps, physical ROCm/TPU runs, and broader model/operator catalog still maturing | Apple-only | Python overhead, GIL (outside 3.14t), weak static safety | Closed compiler/runtime pieces, slow compile times | Vendor-locked, manual C++ complexity | Inference-focused (no general compiler/training) | TPU/XLA compile latency, Python-bound |

## 5. PEP 703 Free-Threaded Python 3.14t No-GIL Extension & PEP 517 Wheel Packaging

- **Python**: `3.14.7 free-threading build (main, Aug 25 2026, 13:50:14) [Clang 22.1.3 ]` · `Py_GIL_DISABLED=True` · `gil_after_import=False` · `mod.gil_not_used()=True`
- **Extension & Wheel**: `93.4 KB` native `.so` · self-contained PEP 517 package (`pyproject.toml`, `setup.py`, `MANIFEST.in`, `.pyi`) verified with `uv pip install --no-build-isolation` on Python 3.14t · `live_objects=0`
- **Single-Thread & Zero-Copy Speedups**: 1T Compute **`219.7×` faster than Pure Python** (`1886.9 ms` -> `8.59 ms`) · Zero-Copy Dot Product **`44.8×` faster** (`f64 0.155 ms` / `f32 0.161 ms`)

| Threads | Compute Wall | Throughput | Scaling vs 1T | Shared RC + Tensor Stress |
| ---: | ---: | ---: | ---: | ---: |
| 1 | `8.59 ms` | `1746.2 Mops/s` | **`1.00×`** | `6.42 ms` |
| 2 | `8.65 ms` | `3468.2 Mops/s` | **`1.99×`** | `5.97 ms` |
| 4 | `8.65 ms` | `6936.4 Mops/s` | **`3.97×`** | `6.54 ms` |
| 8 | `8.85 ms` | `13559.3 Mops/s` | **`7.76×`** | `7.13 ms` |

## 6. Overall Language Capabilities & Ergonomics Comparison

| Dimension | **Taut** | **Rust** | **Go** | **Swift** | **Zig / C** | **MoonBit / Verus / Lean 4** | **Python / Mojo** |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **Memory Model** | **MVS + Perceus RC + FBIP + `@mem.arena` + Generational `Store`/`Handle` + `phase(store)`** (zero GC, zero `'a`, `live_objects == 0` verified) | Borrow checker + explicit `'a` lifetimes (zero GC) | Concurrent tri-color GC | ARC (shared mutable reference types) | Manual / explicit allocators | MoonBit: GC; Verus: Rust borrows; Lean 4: Perceus RC | Python: GC; Mojo: Origin ownership |
| **Refinements & Formal Contracts** | **Zero-annotation auto safety + first-class opt-in** (`where`, `requires`/`ensures`/`old()`, loop `invariant`/`decreases`, **Fail-Closed**) | External only (Verus / Flux) | None | None | None | Lean 4 / Verus strongest (high proof burden); MoonBit via Why3 | None |
| **Proof Kernel & Protocol Checking** | **L0 fast + L1 Z3 + zero-dep `FarkasUnsat` proof kernel** + **first-class Quint/TLA+ export** | External tools | None | None | None | Lean 4 has minimal kernel; Quint is spec-only | None |
| **Effects & Capability Security** | **Explicit `pure` + fine-grained `io[Cap]`** + lexical `phase(store)` | None | None | None | None | Koka/Lean effects; Verus/MoonBit lack `io[Cap]` | None |
| **Schema / SemVer Evolution** | **Built-in `taut evolve` & `taut pkg` SemVer gate** + SMT-proved bidirectional lenses | Manual | Manual | Manual | Manual | None | None |
| **Hardware SIMD & Vectorization** | **First-class `Float32x4`/`Float32x8`/`Float64x4`/`Int32x4`/`Int64x4`/`UInt8x16` + 16B zero-alloc bitmasks** across **LLVM AOT, Cranelift JIT & Wasm32 `v128`**; powers 16-way SwissTable `Map` & SIMD JSON/Text | `std::arch` stable; portable `std::simd` nightly | Experimental `simd/archsimd` (`swissmap` in 1.24+) | `SIMD4`/`SIMD16` in stdlib | Zig `@Vector` first-class; C intrinsics | Wasm `v128` (MoonBit) | Mojo `SIMD[DType, width]` first-class |
| **Single-Source CPU + GPU / AI** | **`@gpu.kernel` / `@gpu.graph` + Tile-IR Autotuner** with E0842/E0843 proofs → Metal (98.4% MPS GEMM, 10 TFLOPS FlashAttn-2) / CUDA / ROCm / WGSL / SPIR-V / StableHLO / MLIR | External (`rust-gpu` / `cudarc`) | CGO only | Separate MSL shader language | Manual bindings | Limited | Mojo strong on MLIR GPU/MAX |
| **Typical Binary Size** | **`32.8 KB–51.5 KB`** (matches C `-O3`) | `460.7 KB–557.6 KB` | `2.32 MB–3.59 MB` | `~1–5 MB` (runtime libs) | `32.7 KB–49.1 KB` | Varies (WASM/native) | Interpreter / large MAX runtime |
| **Dev Ergonomics & Feedback** | Go/TS-like syntax, per-fn LSP proof hover/inlay/codelens + sanitized Z3 counterexamples, `7.2 ms` check/JIT, `495 ms` 10k-LOC parallel verify | High borrow-checker learning curve; slower builds | Very fast builds, simple syntax, GC | Clean syntax, Apple-centric tooling | Fast compile, manual memory | High proof syntax overhead (Lean/Verus) | Python: top UX; Mojo: >1s compiles |
| **Ecosystem Maturity (Honest Trade-off)** | **Early** (pure-Taut stdlib + PEP 517 Python 3.14t No-GIL wheels + C/Node/Swift/Java/Rust/Zig FFI; small 3P registry) | Very mature | Very mature | Mature (Apple) | Very mature (C) / growing (Zig) | Academic (Lean) / growing (MoonBit) | Python: #1 ecosystem |

## 7. How to Reproduce & Update This Tracker

```sh
# 1. Build release compiler
cargo build --release --bin taut --locked

# 2. Run the full reproducible suite (updates benchmarks/latest_perf.json + benchmarks/PERFORMANCE.md)
TAUT_NO_CACHE=1 python3 benchmarks/track.py --reps 5 --include-stage3

# 3. Optional: sync the latest dashboard to GitHub Issue #86 and append a commit snapshot comment
TAUT_NO_CACHE=1 python3 benchmarks/track.py --reps 5 --include-stage3 --sync-issue 86 --comment-issue
```

CI workflow: [`.github/workflows/perf-tracker.yml`](../.github/workflows/perf-tracker.yml) (runs on `workflow_dispatch` and weekly schedule).
