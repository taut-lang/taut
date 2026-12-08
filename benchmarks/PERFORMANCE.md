# Taut Continuous Performance, Compile Speed, Binary Size, Formal Verification & GPU/AI Dashboard

> Auto-generated from reproducible in-repo benchmarks via `python3 benchmarks/track.py`. Live tracking issue: **#86**.

## Latest Snapshot Metadata

- **Commit**: `a6d72ce` (`feat/perf-c10k-and-showcase-v2`)
- **Measured At (UTC)**: `2026-12-08T04:31:42Z`
- **Host**: `Apple M4 Max` (16 cores, 128.0 GB RAM) · `macOS-27.0.1-arm64-arm-64bit-Mach-O`
- **C Toolchain**: `Homebrew clang version 22.1.8` (`clang -O3`)
- **Rust Toolchain**: `rustc 1.100.0 (0ef1bc386 2026-11-09)` (`rustc -C opt-level=3`)
- **Go Toolchain**: `go version go1.27.4 darwin/arm64` (`go build`)
- **Taut Toolchain**: `Taut LLVM 22 -O3 ThinLTO AOT (taut)` (L0/L1 verified + LLVM 22 `-O3` ThinLTO)

## Executive Summary

| Dimension | Latest Measured Result | Reference / Comparison |
| --- | --- | --- |
| **Core Language Runtime (9 benchmarks geomean)** | **`1.02×` faster than C (`-O3`, `0.98×` time)** | `1.03×` faster than Rust · **`1.31×` faster than Go** (`0.77×` time) |
| **Stdlib Containers & Cyclic Graph Runtime (7 benchmarks geomean)** | **`1.26×` faster than C (`-O3`, `0.79×` time)** | `1.28×` faster than Rust · **`3.13×` faster than Go** (`0.32×` time) |
| **Full 16-Benchmark Runtime Geomean** | **`1.12×` faster than C (`-O3`, `0.90×` time)** | `1.13×` faster than Rust · **`1.92×` faster than Go** (`0.52×` time) |
| **Compiled Binary Size (16 workloads)** | **`32.8 KB – 51.5 KB`** (median `33.8 KB`) | C: `32.7 KB–49.1 KB` · Rust: `460.7 KB–557.6 KB` · Go: `2.32 MB–3.59 MB` |
| **Cold Compile Time (16 benchmarks median)** | Taut check **`32.5 ms`** · AOT `-O3` (incl. formal verify) **`261.5 ms`** | C `-O3`: `154.5 ms` · Rust `-O3`: `157.4 ms` · Go: `48.8 ms` |
| **Compiler Verification Throughput (10,675 LOC, 4,151 L0/L1 proofs)** | **`517.2 ms` cold parallel** (20,641 LOC/s) | `200.2 ms` 1-fn edit · **`89.6 ms` warm cache** |
| **Compiler Native AOT Build (10,675 LOC, `-O2`)** | **`949.1 ms` cold** (11,247 LOC/s) | **`123.6 ms` warm `fastbin_v1`** (7.7× faster) |
| **Zero-Annotation Formal Verification** | Benchmarks (16 files, `0.00%` annot): **`1772` auto-proved** (`613` bounds, `1057` nsw) | Stdlib (5 files): **`1135` auto + `1027` contract** (`904` Farkas kernel-audited) |
| **GPU / AI Tile-IR Utilization (Apple M4 Max)** | FP16 GEMM **`14.69 TFLOPS`** (`100.5%` MPS) · FlashAttn-2 `D=128` **`9.57 TFLOPS`** | RMSNorm `451.9 GB/s` (`82.8%` of 546 GB/s M4 Max peak) · Q4_0 GEMV `630.8 GB/s` |
| **Single-File Dev Loop (`01_fib.taut`)** | check `8.4 ms` cold / `7.4 ms` warm · JIT `8.4 ms` | AOT `-O2`: `147.9 ms` · `-O3`: `153.4 ms` |
| **Memory & C10K+ Concurrency vs Go (`benchmarks/concurrency/`)** | Idle **`2.28 MB`** (`4.6×` lower) · C10K Peak **`6.31 MB`** (`43.9×` lower vs Go `277.1 MB`) | C10K HTTP **`1.21×` QPS** & **`4.1×` lower P99** · Live-heap P99.99 **`29.9×` lower** (`16.8 µs` vs `527.3 µs` max) · C50K **`2.02×` faster** |
| **Taut Compiler Binary (`target/release/taut`)** | **`25.08 MB`** | Includes parser, verifier, Z3 bridge, Farkas kernel, Cranelift JIT, LLVM 22 AOT, GPU Tile IR & LSP |

## 1. Cross-Language Runtime & Binary Size (C vs Rust vs Go vs Taut)

Metric: median process CPU time (`os.wait4` user+sys, ms), interleaved rounds (`warmup=1`, `reps=5`). Exact 64-bit checksums match across all 4 languages; Taut verifies L0/L1 proofs and `live_objects == 0` on exit.

| Benchmark | C (`-O3`) | Rust (`-O3`) | Go | Taut (`-O3`) | Taut / C | Taut / Rust | Taut / Go | C Size | Rust Size | Go Size | **Taut Size** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `01_fib` | 184.78 ms | 182.84 ms | 231.98 ms | **179.83 ms** | `0.97×` | `0.98×` | `0.78×` | 32.7 KB | 461.1 KB | 2.32 MB | **32.8 KB** |
| `02_compute_loop` | 66.17 ms | 67.17 ms | 93.71 ms | **66.52 ms** | `1.01×` | `0.99×` | `0.71×` | 32.7 KB | 460.7 KB | 2.32 MB | **32.8 KB** |
| `03_sieve` | 8.21 ms | 8.44 ms | 13.26 ms | **8.37 ms** | `1.02×` | `0.99×` | `0.63×` | 32.8 KB | 477.3 KB | 2.32 MB | **33.5 KB** |
| `04_hashmap` | 16.37 ms | 16.38 ms | 15.01 ms | **14.53 ms** | `0.89×` | `0.89×` | `0.97×` | 33.1 KB | 480.8 KB | 2.32 MB | **50.8 KB** |
| `05_json` | 6.41 ms | 6.27 ms | 14.83 ms | **6.14 ms** | `0.96×` | `0.98×` | `0.41×` | 33.2 KB | 479.4 KB | 3.59 MB | **51.3 KB** |
| `06_dyn_dispatch` | 5.59 ms | 5.84 ms | 7.84 ms | **5.56 ms** | `0.99×` | `0.95×` | `0.71×` | 32.9 KB | 461.9 KB | 2.32 MB | **33.7 KB** |
| `07_simd_dot` | 37.24 ms | 38.34 ms | 38.76 ms | **37.52 ms** | `1.01×` | `0.98×` | `0.97×` | 32.7 KB | 461.2 KB | 2.32 MB | **33.5 KB** |
| `08_packet_codec` | 38.25 ms | 38.39 ms | 28.61 ms | **38.24 ms** | `1.00×` | `1.00×` | `1.34×` | 32.7 KB | 460.7 KB | 2.32 MB | **32.8 KB** |
| `09_mpmc_threads` | 66.65 ms | 66.83 ms | 93.54 ms | **66.84 ms** | `1.00×` | `1.00×` | `0.71×` | 32.9 KB | 557.6 KB | 2.32 MB | **51.5 KB** |
| `11_int_hashmap` | 13.31 ms | 14.19 ms | 20.54 ms | **12.25 ms** | `0.92×` | `0.86×` | `0.60×` | 49.0 KB | 479.8 KB | 2.32 MB | **34.4 KB** |
| `12_list_sort` | 13.89 ms | 5.44 ms | 20.26 ms | **6.12 ms** | `0.44×` | `1.12×` | `0.30×` | 49.0 KB | 478.2 KB | 2.32 MB | **33.9 KB** |
| `13_deque_queue` | 2.32 ms | 4.93 ms | 6.85 ms | **2.47 ms** | `1.06×` | `0.50×` | `0.36×` | 32.7 KB | 461.7 KB | 2.32 MB | **34.4 KB** |
| `14_binary_heap` | 14.56 ms | 17.52 ms | 45.50 ms | **11.22 ms** | `0.77×` | `0.64×` | `0.25×` | 48.9 KB | 461.6 KB | 2.32 MB | **33.8 KB** |
| `15_ordered_map` | 18.15 ms | 13.73 ms | 31.35 ms | **11.65 ms** | `0.64×` | `0.85×` | `0.37×` | 49.1 KB | 478.6 KB | 2.32 MB | **50.6 KB** |
| `16_pod_record_vec` | 4.37 ms | 4.85 ms | 14.46 ms | **4.23 ms** | `0.97×` | `0.87×` | `0.29×` | 48.9 KB | 461.6 KB | 2.32 MB | **33.4 KB** |
| `17_cyclic_graph_churn` | 7.11 ms | 8.60 ms | 35.22 ms | **6.80 ms** | `0.96×` | `0.79×` | `0.19×` | 32.8 KB | 478.3 KB | 2.32 MB | **33.8 KB** |
| **Summary (16 benchmarks: Geomean / Median Size)** | — | — | — | — | **`0.90×`** | **`0.89×`** | **`0.52×`** | `32.9 KB` | `469.6 KB` | `2.32 MB` | **`33.8 KB`** |

### 1B. Memory Footprint, C10K+ Concurrency & Tail-Latency Jitter (Taut vs Go)

Reproducible head-to-head suite (`python3 benchmarks/concurrency/run_c10k_vs_go.py`, `Darwin arm64`): (1) Real HTTP/1.1 Keep-Alive server (`std.net.http.http_serve_sharded` vs Go `net/http`) driven by an identical C11 `kqueue`/`epoll` client across 0, 100, and 10,000 live TCP connections (`0` connection/request errors); (2) C10K in-flight request window over a 500k live-heap session store (1.2M escaping heap reqs, exact 64-bit checksum `4484337443944960173`); (3) C50K parallel task fan-out (50,000 concurrent M:N tasks vs 50,000 Go goroutines, exact checksum `-2105416542988571402`).

| Workload / Metric | **Taut (`-O3` AOT)** | Go (`-ldflags='-s -w'`) | **Taut Advantage** |
| --- | ---: | ---: | --- |
| HTTP Server Binary Size | **`105.0 KB`** | `5463.5 KB` | **`52.0×` smaller** |
| Low Concurrency · Idle RSS (0 conns) | **`2.28 MB`** | `10.52 MB` | **`4.6×` lower RSS** |
| Low Concurrency · 100 Keep-Alive Conns RSS / QPS | **`4.39 MB`** · `121,138 req/s` | `21.52 MB` · `105,321 req/s` | **`4.9×` lower RSS** · **`1.15×` faster** |
| C10K (10,000 Live Conns) · Connected Idle RSS | **`4.39 MB`** | `138.14 MB` | **`31.5×` lower RSS** |
| C10K (10,000 Live Conns) · Peak Active RSS | **`6.31 MB`** | `277.08 MB` | **`43.9×` lower RSS** |
| C10K (10,000 Live Conns) · Throughput (50k reqs, 0 err) | **`114,260 req/s`** | `94,293 req/s` | **`1.21×` higher QPS** |
| C10K (10,000 Live Conns) · Tail Latency (P50 / P99 / Max) | **`8.16 / 18.97 / 19.50 ms`** | `8.90 / 77.67 / 77.82 ms` | **`4.1×` lower P99 & Max spike** |
| C10K Live-Heap (500k objs, 1.2M reqs) · Peak RSS | **`104.88 MB`** | `141.03 MB` | **`1.34×` lower RSS** |
| C10K Live-Heap · GC-Jitter Tail (P99 / P99.9 / P99.99 / Max) | **`500 ns / 667 ns / 2.75 µs / 16.8 µs`** | `1167 ns / 3625 ns / 82.21 µs / 527.3 µs` | **`29.9×` lower P99.99 · `31.5×` lower Max GC spike** |
| C50K Parallel Tasks (50,000 tasks) · Wall Time & Peak RSS | **`6.16 ms`** (`8.12M/s`) · **`7.62 MB`** | `12.46 ms` (`4.01M/s`) · `11.83 MB` | **`2.02×` faster** · **`1.55×` lower RSS** |

## 2. Compile-Time Comparison, Scalability & Artifacts

### 2A. Per-Benchmark Cold Compile Time (C vs Rust vs Go vs Taut)

Cold single-file compile times measured end-to-end (`TAUT_NO_CACHE=1`). Note that Taut's `taut build --opt O3` includes **Fail-Closed L0/L1 formal verification** + LLVM 22 `-O3` ThinLTO codegen + native linking; `taut check` shows pure parse + typecheck + formal verification latency.

| Benchmark | C (`clang -O3`) | Rust (`rustc -O3`) | Go (`go build`) | Taut (`taut check`) | **Taut (`build -O3`)** | Build vs C | Build vs Rust | Build vs Go |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `01_fib` | 147.6 ms | 123.0 ms | 47.1 ms | `7.9 ms` | **143.8 ms** | `0.97×` | `1.17×` | `3.05×` |
| `02_compute_loop` | 136.1 ms | 129.9 ms | 48.2 ms | `8.4 ms` | **153.6 ms** | `1.13×` | `1.18×` | `3.19×` |
| `03_sieve` | 167.3 ms | 160.1 ms | 51.3 ms | `20.1 ms` | **215.6 ms** | `1.29×` | `1.35×` | `4.20×` |
| `04_hashmap` | 166.3 ms | 228.6 ms | 48.7 ms | `49.8 ms` | **378.0 ms** | `2.27×` | `1.65×` | `7.77×` |
| `05_json` | 180.9 ms | 213.4 ms | 49.4 ms | `62.3 ms` | **440.9 ms** | `2.44×` | `2.07×` | `8.92×` |
| `06_dyn_dispatch` | 141.1 ms | 138.8 ms | 49.2 ms | `7.9 ms` | **192.1 ms** | `1.36×` | `1.38×` | `3.91×` |
| `07_simd_dot` | 147.9 ms | 144.6 ms | 46.0 ms | `8.5 ms` | **196.9 ms** | `1.33×` | `1.36×` | `4.27×` |
| `08_packet_codec` | 139.0 ms | 131.1 ms | 47.0 ms | `7.7 ms` | **150.2 ms** | `1.08×` | `1.15×` | `3.20×` |
| `09_mpmc_threads` | 143.0 ms | 253.8 ms | 50.9 ms | `19.9 ms` | **271.9 ms** | `1.90×` | `1.07×` | `5.34×` |
| `11_int_hashmap` | 170.8 ms | 240.4 ms | 49.2 ms | `50.3 ms` | **327.0 ms** | `1.92×` | `1.36×` | `6.64×` |
| `12_list_sort` | 160.4 ms | 195.7 ms | 47.5 ms | `103.5 ms` | **366.8 ms** | `2.29×` | `1.87×` | `7.73×` |
| `13_deque_queue` | 147.0 ms | 145.0 ms | 50.8 ms | `81.9 ms` | **275.0 ms** | `1.87×` | `1.90×` | `5.42×` |
| `14_binary_heap` | 150.8 ms | 154.6 ms | 49.8 ms | `44.1 ms` | **252.3 ms** | `1.67×` | `1.63×` | `5.07×` |
| `15_ordered_map` | 175.5 ms | 268.3 ms | 48.0 ms | `82.3 ms` | **502.0 ms** | `2.86×` | `1.87×` | `10.46×` |
| `16_pod_record_vec` | 158.2 ms | 144.4 ms | 48.9 ms | `21.0 ms` | **216.3 ms** | `1.37×` | `1.50×` | `4.42×` |
| `17_cyclic_graph_churn` | 178.4 ms | 176.2 ms | 47.5 ms | `45.1 ms` | **270.8 ms** | `1.52×` | `1.54×` | `5.70×` |
| **Median (16 files)** | `154.5 ms` | `157.4 ms` | `48.8 ms` | **`32.5 ms`** | **`261.5 ms`** | `1.63×` (geo) | `1.48×` (geo) | `5.21×` (geo) |
| **Total (16 files)** | `2510 ms` | `2848 ms` | `780 ms` | **`621 ms`** | **`4353 ms`** | — | — | — |

### 2B. Compiler Scalability (10,675 LOC · 21 Files · 642 Functions · 4,151 Proofs)

| Phase | Mode / Cache State | Wall Time | Throughput / Speedup |
| --- | --- | ---: | ---: |
| 1. Cold serial `taut check` | No cache, single-thread Z3 | `2977.0 ms` | 3,585 LOC/s (`1.00×`) |
| 2. Cold parallel `taut check` | Multi-core LPT work-stealing + persistent Z3 | **`517.2 ms`** | 20,641 LOC/s (**`5.76×`**) |
| 3. 1-fn edit incremental `taut check` | Span-shifting edit in 1/20 modules (`fn_v1`) | **`200.2 ms`** | **`14.87×`** vs serial (`2.58×` vs cold parallel) |
| 4. Full warm unchanged `taut check` | Module-level cache hit (median of 3) | **`89.6 ms`** | **`33.22×`** vs cold serial |
| 5. Cold `taut build --opt O2` | Full IR emission + LLVM `-O2` + link | `949.1 ms` | 11,247 LOC/s (`1.00×`) |
| 6. Warm `fastbin_v1` `taut build --opt O2` | Whole-build AOT fast cache hit (checksum `142041`) | **`123.6 ms`** | **`7.68×`** vs cold build |

### 2C. Single-File Dev Loop, Real Application Artifacts & Self-Host Bootstrap

| Target / Workload | Metric | Measured Result |
| --- | --- | ---: |
| `target/release/taut` | Compiler release binary size | **25.08 MB** |
| `benchmarks/taut/01_fib.taut` | Cold / Warm `taut check` | `8.4 ms` / `7.4 ms` |
| `jit_smoke.taut` (`fib(10)`) | Cold Cranelift JIT compile + run (`taut run`) | `8.4 ms` |
| `benchmarks/taut/01_fib.taut` | Cold LLVM AOT `-O2` / `-O3` build | `147.9 ms` / `153.4 ms` |
| `benchmarks/taut/01_fib.taut` | Standalone `-O3` native binary size | **32.8 KB** (stripped `32.8 KB`) |
| `examples/stdlib_test.taut` (Full standard-library regression suite) | Cold `-O3` build / binary size | `2675.9 ms` / **268.1 KB** |
| `benchmarks/taut/http_rps_bench.taut` (4-worker native HTTP/1.1 loopback server) | Cold `-O3` build / binary size | `832.1 ms` / **104.9 KB** |
| `examples/agent/cli_agent.taut` (HTTPS/SSE LLM CLI agent) | Cold `-O3` build / binary size | `1689.0 ms` / **236.5 KB** |
| Stage-3 0%-Rust Self-Host Fixed Point (`verify_fixed_point.sh`) | Full Stage-3 == Stage-4 bit-exact SHA-256 build + verify | **`4771.7 ms`** (PASS) |

## 3. Formal Verification Coverage, Zero-Annotation Burden & Competitor Comparison

**Design Philosophy — Zero-Annotation Automatic Verification First**: Taut automatically proves array/list bounds (forward, countdown, and offset loops), overflow-free integer arithmetic (`nsw` on `+`, `-`, `*`, `+=`, `-=`), non-zero divisors, and infallible casts on **ordinary code with zero annotations**, while offering opt-in progressive contracts (`where`, `requires`/`ensures`/`old()`, `invariant`/`decreases`, `@verify.model_check`, `@evolve.migration`) only where domain invariants matter.

### 3A. Measured Live Verification Telemetry (`taut check --json`, Cold `TAUT_NO_CACHE=1`)

| Target Suite / Module | LOC | Explicit Annot. | Annot. Density | Cold `check` | L0-Fast | L1-Z3 | **Zero-Annot. Auto** | Bounds Elided | `nsw` No-Ov | Div != 0 | Contracts | Farkas Kernel |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **All 16 Benchmarks (Ordinary Code)** | 621 | 0 | **`0.00%`** | `33.5 ms` med (`687 ms` tot) | 2092 | 354 | **1772** | 613 | 1057 | 102 | 1734 | 1400 |
| **Core Stdlib Collections (5 modules)** | 3,449 | 39 | `1.13%` | `74.4 ms` med (`340 ms` tot) | 1233 | 283 | **1135** | 438 | 646 | 51 | 1027 | **904** |
| &nbsp;&nbsp;`std/collections/deque.taut` | 339 | 5 | `1.47%` | `80.5 ms` | 292 | 105 | **201** | 48 | 138 | 15 | 334 | 177 |
| &nbsp;&nbsp;`std/collections/algo.taut` | 983 | 9 | `0.92%` | `74.4 ms` | 258 | 17 | **324** | 131 | 179 | 14 | 130 | 256 |
| &nbsp;&nbsp;`std/collections/map.taut` | 617 | 1 | `0.16%` | `54.7 ms` | 245 | 31 | **146** | 28 | 105 | 13 | 235 | 128 |
| &nbsp;&nbsp;`std/collections/ordered_map.taut` | 986 | 16 | `1.62%` | `84.6 ms` | 266 | 89 | **337** | 155 | 180 | 2 | 198 | 254 |
| &nbsp;&nbsp;`std/collections/heap.taut` | 524 | 8 | `1.53%` | `45.3 ms` | 172 | 41 | **127** | 76 | 44 | 7 | 130 | 89 |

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
| **Developer Burden & Compile-Time Cost** | **Low (progressive)**: ~0% annotations for safety; `8.4 ms` single-file / `517 ms` 10k-LOC parallel (L0 handles majority before Z3) | Medium (`'a` lifetimes), slow release builds | **High** (2–5× proof-to-code ratio, trigger tuning) | **Low–Medium** (lightweight annotations, Rust-only) | **High** for systems code (proof engineering) | **Medium–High** (verification-first language, GC/slow runtime) | **Medium** (restricted SPARK Ada subset) | **Very Low** (no formal proofs) |
| **Intentional Formal Boundary (vs Lean/Mathlib)** | Covers 100% of Taut programming constructs (incl. user-ADT structural induction for compilers/sorts, `√2` irrationality, zero-`sorry` Lean 4.36 export); intentionally omits higher-order Mathlib universes/quotient types (see `docs/formal-verification-best-practices.md`) | No contract prover | High proof burden, Rust ecosystem coupling | Limited to linear refinements | Systems runtime/FFI ergonomics | Runtime perf lags C/Rust/Taut | Niche Ada ecosystem | No formal guarantees |

## 4. AI Capability, GPU Utilization (% Roofline) & GPU Efficiency Comparison

### 4A. Apple Silicon Metal Tile-IR Kernels — Roofline Utilization & Efficiency (Apple M4 Max)

Compiler-generated Tile-IR headers (`crates/taut-gpu/src/tile_ir/emit_metal.rs` -> `std/gpu/metal/tile_*_generated.h`, zero hand edits, CI drift-guarded) autotuned on physical hardware with persistent hardware cache (`~/.cache/taut/gpu_autotune_v1.json`) and steady-state GPU DVFS pre-heat. Apple M4 Max unified memory bandwidth ceiling = **`546 GB/s`**.

| Kernel (Tile-IR Compiler Output) | Shape | Taut Latency | Baseline / Ref | Measured Throughput | GPU Utilization / Efficiency |
| --- | --- | ---: | ---: | ---: | ---: |
| FP16 `simdgroup_float8x8` Autotuned GEMM (`tile_gemm_f16_generated.h`) | `1024×1024×1024` | `0.1659 ms` | Apple MPS `0.1527 ms` | **`12.94 TFLOPS`** (MPS `14.07`) | **`92.0%` of Apple MPS** (err `0.0000`) |
| FP16 `simdgroup_float8x8` Autotuned GEMM (`tile_gemm_f16_generated.h`) | `2048×2048×2048` | `1.1691 ms` | Apple MPS `1.1746 ms` | **`14.69 TFLOPS`** (MPS `14.63`) | **`100.5%` of Apple MPS** (err `0.0000`) |
| FP16 Causal FlashAttention-2 (`tile_flash_attn_generated.h`) | `16x2048x64` | `0.8685 ms` | FP64 CPU exact ref | **`9.89 TFLOPS`** | **`67.6%` of dense MPS GEMM peak** (err `0.00003`) |
| FP16 Causal FlashAttention-2 (`tile_flash_attn_generated.h`) | `16x2048x128` | `1.7944 ms` | FP64 CPU exact ref | **`9.57 TFLOPS`** | **`65.4%` of dense MPS GEMM peak** (err `0.00002`) |
| FP16 FlashAttention-2 Backward `dQ/dK/dV` (`tile_flash_attn_bwd_generated.h`) | `8x512x128` | `0.5430 ms` | FP64 CPU analytical grad | **`2.47 TFLOPS`** | zero-atomic exact grad (err `0.00006`) |
| FP16 GQA KV-Cache FlashDecoding (`tile_gqa_decode_generated.h`) | `32q_8kv_x4096x128` | `0.0448 ms` | FP64 CPU exact ref | **`374.9 GB/s`** | **`68.7%` of 546 GB/s M4 Max BW** (err `0.00000`) |
| FP16 Fused SwiGLU + Sparse MoE Top-K (`tile_moe_swiglu_generated.h`) | `E8_top2_4096x2048` | `0.1443 ms` | FP64 CPU exact ref | **`465.2 GB/s`** | **`85.2%` of 546 GB/s M4 Max BW** (err `0.00000`) |
| Fused FP32 `float4` SIMD RMSNorm (`tile_rmsnorm_generated.h`) | `4096x4096` | `0.2970 ms` | FP64 CPU exact ref | **`451.9 GB/s`** | **`82.8%` of 546 GB/s M4 Max BW** (err `0.000000`) |
| Quantized `Q4_0` GEMV (`tile_q4_0_gemv_generated.h`) | `8192x4096` | `0.0300 ms` | M4 Max DRAM/SLC BW | **`630.8 GB/s`** | **`115.5%` of DRAM peak (SLC-assisted)** |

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
| **Apple M4 Max GPU Utilization (Measured)** | **100.5% of MPS** FP16 GEMM (`14.69 TFLOPS`), **65.4% dense peak** Causal FlashAttn-2 (`9.57 TFLOPS`), **82.8% BW** RMSNorm (`451.9 GB/s`), **630.8 GB/s** Q4_0 GEMV | 100% MPS baseline (`14.63 TFLOPS` GEMM); MLX ~90–98% MPS | MPS backend lags native Metal on fused kernels; no Triton Metal | Metal GPU support early/evolving | N/A (NVIDIA only) | Top-tier hand-written Metal Q4_0/FlashAttn | CPU/limited Metal plugin |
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
| **Dev Ergonomics & Feedback** | Go/TS-like syntax, per-fn LSP proof hover/inlay/codelens + sanitized Z3 counterexamples, `8.4 ms` check/JIT, `517 ms` 10k-LOC parallel verify | High borrow-checker learning curve; slower builds | Very fast builds, simple syntax, GC | Clean syntax, Apple-centric tooling | Fast compile, manual memory | High proof syntax overhead (Lean/Verus) | Python: top UX; Mojo: >1s compiles |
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
