# Taut vs Go: Low-Concurrency RSS, C10K+ Networking & Tail-Latency Benchmark Suite

Reproducible head-to-head comparison between **Taut (`-O3` LLVM ThinLTO AOT, Perceus zero-GC RC, multi-core sharded `kqueue`/`epoll`)** and **Go (`go build -ldflags="-s -w"`, `net/http` + goroutines + concurrent GC)**.

## One-Command Reproduction

```bash
cargo build --release --bin taut
python3 benchmarks/concurrency/run_c10k_vs_go.py
```

The harness writes full structured JSON telemetry to `benchmarks/concurrency/results_c10k_vs_go.json`.

## Three Complementary Workloads

1. **Real HTTP/1.1 Keep-Alive Server (`c10k_http_taut.taut` vs `c10k_http_go.go`)**
   - Driven by an identical neutral multi-threaded C11 `kqueue`/`epoll` load generator (`c10k_loadgen.c`) with zero client GC bias and `SO_LINGER{1,0}` clean teardown.
   - Measures binary size, **Idle RSS (0 conns)**, **Low-Concurrency RSS & QPS (100 persistent Keep-Alive conns × 200 reqs)**, and **C10K (10,000 real live TCP connections × 5 reqs = 50,000 reqs, 0 errors)** Peak RSS, QPS, and P50/P99/P99.9/Max latency.
   - Taut uses `std.net.http.http_serve_sharded` (thread-per-core sharded OS reactors + O(1) fd slot tables + zero retained idle connection buffers).

2. **C10K Live-Heap Tail-Latency & GC-Jitter (`c10k_tail_latency_taut.taut` vs `c10k_tail_latency_go.go`)**
   - Holds **500,000 pointer-rich `SessionNode` records** live in heap memory while 8 workers rotate **10,000 concurrent in-flight response envelopes** across 120 waves (**1,200,000 real escaping heap allocations/evictions**).
   - Verifies exact bit-identical 64-bit SplitMix64 checksum (`4484337443944960173`) across both languages and reports P50, P99, P99.9, P99.99, and worst-case Max latency spikes alongside Peak RSS.
   - Because Perceus RC reclaims evicted envelopes immediately in O(1) via thread-local freelists without ever tracing the 500k live session store, Taut eliminates GC mark-assist and STW tail spikes.

3. **C50K Multi-Core Parallel Task Fan-Out (`c50k_parallel_tasks_taut.taut` vs `c50k_parallel_tasks_go.go`)**
   - Spawns **50,000 concurrent tasks** (`std.sync.scheduler` M:N work-stealing pool vs 50,000 Go goroutines), verifying exact bit-identical checksum (`-2105416542988571402`) while measuring wall-clock completion time and Peak RSS.
