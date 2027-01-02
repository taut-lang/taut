# Taut 1.0 (`V1`: `let`/`var`/`ref`/`own` + `region` + 0-RC) — End-to-End Apple M4 Max Hardware A/B Benchmark Report

*Measured live on **Apple M4 Max** (16 cores, 128 GiB unified memory, macOS `27.0.1`, `arm64`).*
*Workload source: [`suite_v1.taut`](suite_v1.taut) — 100% pure Taut 1.0 V1 syntax (`let`/`var`/`ref`/`own` + `region`), `0 unsafe{}`, formal `requires`/`ensures` supply-conservation verified (`l0_proofs=227, farkas=159, bv=63, clauses_proved=7`).*

---

## 1. Executive Summary

Wiring Taut 1.0 (`let`/`var`/`ref`/`own` + `region` + 0-RC deterministic drop + 4-byte packed `List[f32]`) end-to-end through the Pure-Taut compiler driver (`tautc-v1` + Kova `-O3`) delivers **8/8 bit-exact Case-5 parity** (plus bit-exact 9th `ast_region_stress` workload) while eliminating **100% of reference counting and CoW checks** (`0 rc_inc`, `0 rc_dec`, `0 cow_unique` in KIR and ARM64 disassembly):

| Headline Metric | Old Taut (Perceus RC) | Taut V1 (0-RC) | Taut V1 (0-RC + `region`) | Delta vs Old Taut |
|---|---:|---:|---:|---:|
| **Case-5 Total (8 workloads)** | `611.505 ms` | **`440.621 ms`** (`1.39×`) | **`418.039 ms`** (**#1 of 10!**) | **`1.46×` faster** |
| **Case-5 Geomean** | `64.219 ms` | **`42.695 ms`** (`1.50×`) | **`39.938 ms`** | **`1.61×` faster** |
| **`binary_trees` (7.45M nodes)** | `165.265 ms` | **`52.183 ms`** (`3.17×`) | **`30.760 ms`** (**#1 of 10!**) | **`5.37×` faster** |
| **`matmul_f32` (512×512 GEMM)** | `40.433 ms` | **`9.714 ms`** (`4.16×`) | **`9.762 ms`** | **`4.16×` faster** |
| **`hashmap` (500k ops)** | `51.981 ms` | **`31.850 ms`** (`1.63×`) | **`31.768 ms`** | **`1.64×` faster** |
| **`ast_region_stress` (5.12M AST nodes)** | `101.199 ms` | **`22.520 ms`** (`4.49×`) | **`16.800 ms`** (`1.15×` of C bump arena!) | **`6.02×` faster** |
| **KIR `rc_inc` / `rc_dec` / `cow_unique`** | `290 / 395 / 204` | **`0 / 0 / 0`** | **`0 / 0 / 0`** | **-100%** |
| **ARM64 `bl rc_dec` / `bl cow_unique`** | `495 / 182` | **`0 / 0`** | **`0 / 0`** | **-100%** |
| **Stripped Binary Size** | `156.7 KiB` | **`107.9 KiB`** | **`107.9 KiB`** | **-31.1%** |
| **Peak RSS (`all` / `all_region`)** | `69.62 MiB` | **`43.84 MiB`** | **`40.55 MiB`** | **-37.0% / -41.8%** |

**Head-to-head vs latest `blood 0.0.30 (#76630ce8)` (`--release --opt 3`)**:
- **Case-5 Total**: Taut V1 + `region` **`418.039 ms`** vs Blood 0.0.30 **`421.124 ms`** (Taut V1+region is #1 fastest total; Blood 0.0.30 leads Case-5 geomean `37.641 ms` vs `39.938 ms` due to `hashmap` `14.3 ms` vs `31.8 ms`).
- **Allocation-heavy tree/AST workloads**: Taut V1+`region` beats Blood 0.0.30 by **`1.69×`** on `binary_trees` (`30.76 ms` vs `52.03 ms`) and **`3.09×`** on `ast_region_stress` (`16.80 ms` vs `51.91 ms`); even fair-play Taut V1 (0-RC, NO `region`) matches Blood on `binary_trees` (`52.18 ms` vs `52.03 ms`) and beats Blood by **`2.30×`** on `ast_region_stress` (`22.52 ms` vs `51.91 ms`).
- **Footprint**: Taut V1 is **`1.83×` smaller** (`107.9 KiB` vs `197.5 KiB`) and uses **`1.68×` less peak RSS** (`40.55 MiB` vs `67.94 MiB`) than Blood 0.0.30.

---

## 2. Testbed, Methodology & Exact Compiler Versions

- **Hardware**: `Apple M4 Max`, 16 CPU cores, 128 GiB unified RAM, macOS `27.0.1` (`arm64`).
- **Execution Discipline**: Every single build and benchmark run executed under `run_guarded.py --slots 5 --timeout 360 --max-threads 256 --max-procs 64 --max-rss-mb 6144 --nice 10` on an idle machine (zero competing builds).
- **Interleaved Measurement**: `1 warmup + 5 timed` interleaved rounds — each round ran all 10 Case-5 configs back-to-back (then all 7 `ast_region_stress` configs back-to-back) to cancel thermal and frequency drift. Reported runtimes are **medians of the 5 timed rounds**; every single timed invocation validated bit-exact golden checksums.

| Config ID | Language & Exact Compiler Version | Build Flags / Backend |
|---|---|---|
| `taut_old` | `tautc 0.9.0-next` (`/tmp/taut-v090-next5-release/bin/taut`) + `kova 1.3.4` (`/tmp/kova160/bin/kova`) | `--backend kova --opt O3` (Perceus RC + CoW) |
| `taut_v1` | Fresh standalone `tautc-v1` (built from `packages/taut-compiler/driver/cli.taut`) + `kova 1.3.4` | `build --v1 --opt O3` (0-RC, NO `region` on `binary_trees`) |
| `taut_v1_region` | Same `tautc-v1` binary (`all_region` dispatch mode) + `kova 1.3.4` | `build --v1 --opt O3` (0-RC + explicit `region` on `binary_trees`) |
| `blood` | `blood 0.0.30 (#76630ce8, store vintage #0a10e4f8)` (`/tmp/blood-0.0.30/blood`) | `build --release --opt 3` (LLVM) |
| `rust` | `rustc 1.100.1 (20ddd0171 2026-11-25) (Homebrew)` | `-C opt-level=3` (LLVM) |
| `c` | `Homebrew clang version 22.1.8` | `-O3 -lm` (LLVM) |
| `cpp` | `Homebrew clang++ version 22.1.8` | `-O3 -std=c++23` (LLVM) |
| `zig` | `zig 0.16.0` | `build-exe -OReleaseFast` (LLVM) |
| `go` | `go version go1.27.4 darwin/arm64` | `go build` (gc) |
| `llgo` | `llgo v1.0.9 darwin/arm64` | `llgo build` (LLVM) |

> **Honest Toolchain Notes**:
> 1. `/tmp/kova160/bin/kova --version` reports `kova 1.3.4` (that exact binary was used identically for both `taut_old` and `taut_v1` so the A/B comparison isolates Taut V1 0-RC + `region` + packed `f32` with zero backend skew).
> 2. `gantry` was not installed on this machine and has no workload directory in `taut-arena/benchmarks/peer-languages-arena/workloads/`, so it is omitted rather than extrapolated.
> 3. `taut_old` (`0.9.0-next`) already runs `hashmap` in `51.981 ms` (unlike historical `O(N²)` CoW clones in earlier releases); Taut V1 eliminates the remaining `182` CoW/RC runtime checks and drops `hashmap` further to `31.850 ms` (`1.63×`).

---

## 3. Case-5 Head-to-Head Interleaved Results (Median of 5 Timed Runs, ms)

*Lower is better. All 10 configs passed 8/8 bit-exact checksums on every round (`80/80` cells).*

| Language / Config | `sieve` | `sort` | `binary_trees` | `hashmap` | `nbody` | `spectralnorm` | `ledger_verified` | `matmul_f32` | **Total (ms)** | **Geomean (ms)** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Taut V1 (0-RC + `region`)** | 29.837 | 114.037 | **30.760** | 31.768 | 75.508 | **99.943** | 26.424 | 9.762 | **418.039** | 39.938 |
| **Blood 0.0.30 (`-O3`)** | 28.837 | 122.363 | 52.030 | **14.337** | 68.794 | 101.688 | 23.928 | **9.147** | 421.124 | 37.641 |
| **Taut V1 (0-RC, fair-play)** | 29.818 | 114.657 | 52.183 | 31.850 | 75.659 | 100.412 | 26.328 | 9.714 | 440.621 | 42.695 |
| **Rust 1.100.1 (`-O3`)** | **18.846** | **23.933** | 178.399 | 18.844 | 68.704 | 101.114 | 23.322 | 9.388 | 442.550 | **35.105** |
| **C++23 (Clang 22 `-O3`)** | 21.051 | 36.137 | 208.635 | 42.296 | 42.626 | 128.157 | 23.213 | 9.278 | 511.393 | 40.944 |
| **C (Clang 22 `-O3`)** | 21.116 | 96.658 | 164.623 | 39.319 | **38.560** | 128.106 | **23.209** | 9.488 | 521.079 | 44.125 |
| **Zig 0.16.0 (`ReleaseFast`)** | 23.803 | 130.709 | 162.403 | 25.547 | 47.001 | 100.085 | 23.265 | 37.201 | 550.014 | 51.889 |
| **Go 1.27.4** | 34.281 | 124.023 | 119.241 | 25.696 | 64.466 | 140.550 | 25.093 | 37.497 | 570.847 | 56.976 |
| **Taut Old (Perceus RC)** | 36.063 | 110.006 | 165.265 | 51.981 | 75.121 | 106.362 | 26.274 | 40.433 | 611.505 | 64.219 |
| **LLGo 1.0.9** | 32.525 | 188.727 | 162.742 | 43.747 | 1055.883 | 110.899 | 24.243 | 53.678 | 1672.444 | 95.045 |

### Exact Speedup Ratios (Ratio `> 1.00×` = Taut V1 is Faster)

| Comparison Baseline | Taut V1 (0-RC) Total Speedup | Taut V1 (0-RC + `region`) Total Speedup | Taut V1 (0-RC) Geomean Speedup | Taut V1 (0-RC + `region`) Geomean Speedup |
|---|---:|---:|---:|---:|
| vs **Taut Old (Perceus RC)** | **1.39×** | **1.46×** | **1.50×** | **1.61×** |
| vs **Blood 0.0.30 (`-O3`)** | 0.96× | **1.01×** | 0.88× | 0.94× |
| vs **Rust 1.100.1 (`-O3`)** | **1.00×** | **1.06×** | 0.82× | 0.88× |
| vs **C++23 (Clang 22 `-O3`)** | **1.16×** | **1.22×** | 0.96× | **1.03×** |
| vs **C (Clang 22 `-O3`)** | **1.18×** | **1.25×** | **1.03×** | **1.10×** |
| vs **Zig 0.16.0 (`ReleaseFast`)** | **1.25×** | **1.32×** | **1.22×** | **1.30×** |
| vs **Go 1.27.4** | **1.30×** | **1.37×** | **1.33×** | **1.43×** |
| vs **LLGo 1.0.9** | **3.80×** | **4.00×** | **2.23×** | **2.38×** |

---

## 4. 9th Workload — Region AST/Tree Stress (`ast_region_stress`)

Build, evaluate, and discard **10,000 recursive AST trees of 512 nodes each (`5,120,000` nodes total; `AstNode` 4-variant enum `Lit`/`Add`/`Sub`/`Mul`, golden checksum `14854989580`)**. Interleaved `1 warmup + 5 timed` rounds:

| Config | Median (ms) | All 5 Timed Runs (ms) | vs Old Taut | vs Taut V1+`region` | Checksum |
|---|---:|---|---:|---:|---|
| **C (Clang 22 `-O3`, unsafe bump arena)** | **14.586** | `14.646, 14.586, 14.595, 14.533, 14.511` | `6.94×` | `0.87×` (baseline) | `14854989580` |
| **Taut V1 (0-RC + `region`, `0 unsafe{}`)** | **16.800** | `16.711, 17.059, 17.067, 16.700, 16.800` | **`6.02×`** | `1.00×` | `14854989580` |
| **Taut V1 (0-RC per-node, NO `region`)** | **22.520** | `23.447, 22.054, 22.658, 22.207, 22.520` | **`4.49×`** | `1.34×` | `14854989580` |
| **C (Clang 22 `-O3`, `malloc`/`free`)** | 50.907 | `50.947, 50.907, 49.925, 52.181, 50.902` | `1.99×` | `3.03×` slower | `14854989580` |
| **Blood 0.0.30 (`-O3`, per-node)** | 51.907 | `51.907, 53.280, 50.951, 48.795, 52.812` | `1.95×` | `3.09×` slower | `14854989580` |
| **Rust 1.100.1 (`-O3`, `Box<AstNode>`)** | 59.959 | `60.270, 60.731, 59.532, 59.924, 59.959` | `1.69×` | `3.57×` slower | `14854989580` |
| **Taut Old (Perceus RC)** | 101.199 | `101.791, 101.199, 98.877, 103.365, 98.224` | `1.00×` | `6.02×` slower | `14854989580` |

**Takeaway**: Memory-safe Taut V1 `region` (`0 unsafe{}`) runs within **`1.15×`** of hand-written unsafe C pointer-bump arena (`16.80 ms` vs `14.59 ms`), while beating Old Perceus-RC Taut by **`6.02×`**, Rust `Box` by **`3.57×`**, Blood 0.0.30 by **`3.09×`**, and C `malloc/free` by **`3.03×`**. Even without `region`, Taut V1's 0-RC + M-private L1 slab allocator (`22.52 ms`) beats C `malloc/free` by **`2.26×`** and Blood 0.0.30 by **`2.30×`**.

---

## 5. Golden Checksum Verification (87 / 87 Bit-Exact)

| Workload | Exact Parameters | Golden Checksum | Verified Across |
|---|---|---:|---|
| `sieve` | `LIMIT=5,000,000`, 4 rounds | `3354388166484` | 10 / 10 configs |
| `sort` | `N=2,000,000` LCG `i64` | `2117326959765` | 10 / 10 configs |
| `binary_trees` | `min_depth=4`, `max_depth=16` | `14985902` | 10 / 10 configs |
| `hashmap` | `500k` ins, `1M` get, `250k` del, `500k` get | `3893898588709` | 10 / 10 configs |
| `nbody` | 5 bodies, `2,000,000` steps (`f64`) | `-169026286` | 10 / 10 configs |
| `spectralnorm` | `N=2,000`, 10 power iterations (`f64`) | `1274224152` | 10 / 10 configs |
| `ledger_verified` | `4,096` accounts, `4,000,000` txs | `42539121337` | 10 / 10 configs |
| `matmul_f32` | `512×512` `f32` GEMM + row-wise softmax | `36956` | 10 / 10 configs |
| `ast_region_stress` | `10,000` trees × `512` AST nodes (`5.12M` nodes) | `14854989580` | 7 / 7 configs |

---

## 6. Binary Size & Peak RSS Footprint

Measured via `strip -x` (stripped executable size) and `/usr/bin/time -l` (`maximum resident set size` in bytes divided by `1024^2`):

| Config | Stripped Binary Size (KiB) | Exact Bytes | Peak RSS (MiB) |
|---|---:|---:|---:|
| **C (Clang 22 `-O3`)** | **33.2** | `34,040` | 62.05 |
| **C++23 (Clang 22 `-O3`)** | 50.7 | `51,872` | 45.08 |
| **Taut V1 (0-RC + `region`)** | **107.9** | `110,512` | **40.55** |
| **Taut V1 (0-RC)** | **107.9** | `110,512` | 43.84 |
| **Taut Old (Perceus RC)** | 156.7 | `160,416` | 69.62 |
| **Blood 0.0.30 (`-O3`)** | 197.5 | `202,240` | 67.94 |
| **Zig 0.16.0 (`ReleaseFast`)** | 409.1 | `418,960` | 46.19 |
| **Rust 1.100.1 (`-O3`)** | 419.9 | `429,936` | 46.25 |
| **LLGo 1.0.9** | 1321.6 | `1,353,328` | 73.56 |
| **Go 1.27.4** | 2324.9 | `2,380,704` | **38.53** |

Taut V1 cuts binary size by **31.1%** (`156.7 KiB -> 107.9 KiB`) and peak RSS by **41.8%** (`69.62 MiB -> 40.55 MiB`, #2 lowest RSS overall behind Go's `38.53 MiB` and lower than Rust, C++, C, Zig, and Blood!).

---

## 7. Forensic Verification of 0-RC, `region`, `own`, and NEON Claims

### 7.1 Global KIR & Linked ARM64 Disassembly (`objdump -d`) Counts

| Forensic Counter | `suite_taut_old` (Perceus RC) | `suite_taut_v1` (0-RC + `region`) |
|---|---:|---:|
| KIR `rc_inc` calls | `290` (+ `30` inline refcnt bumps) | **`0`** |
| KIR `rc_dec` calls | `395` | **`0`** |
| KIR `cow_unique` calls | `204` | **`0`** |
| ARM64 `bl *rc_inc*` | `0` (inlined) | **`0`** |
| ARM64 `bl *rc_dec*` | `495` | **`0`** |
| ARM64 `bl *cow_unique*` | `182` | **`0`** |
| ARM64 `_bench_matmul_f32` `.4s` NEON ops | `0` (`12` RC/CoW calls) | **`10`** (`5× fmul.4s + 5× fadd.4s`, `0` RC/CoW) |
| ARM64 `_bench_matmul_f32` `fmla` ops | `0` | `0` *(strict IEEE-754 non-contracted rounding)* |
| ARM64 `_mul_av` (`spectralnorm`) | `76` insts, `10` `x20`, `2` `bl rc/cow` | **`40` insts, `0` `x20` (pure leaf!), `0` `bl rc/cow`** |
| ARM64 `_Tree__build` / `_Tree__build_in` | `132` insts (`4` `bl rc/cow`) / N/A | **`36` insts (`0` RC) / `48` insts (`0` RC, 2-hop `x20` bump)** |
| ARM64 `_check_owned_tree` (`own t Tree`) | `4` insts (no `own` drop) | **`16` insts (`bl _Tree__check` + deterministic `bl ___v1_drop_enum_Tree`)** |
| ARM64 `_bench_binary_trees_region` | N/A | **`136` insts, `0` `bl rc/cow`, `0` `bl __v1_drop_`** |
| ARM64 `_bench_hashmap` | `884` insts (`49` `bl rc/cow`) | **`504` insts (`0` `bl rc/cow`, `4` deterministic drops)** |

### 7.2 Live `--v1-stats` Allocation & Leak-Conservation Audit

Compiled with `tautc-v1 build --v1 --v1-stats --opt O3` and executed live:

| Workload | Mode | `heap_allocs` | `region_bumps` | `drops` | Exact Conservation (`allocs == drops` / `O(1)` Rewind) |
|---|---|---:|---:|---:|---|
| `binary_trees` | 0-RC fair-play | `7,449,264` | `0` | `7,449,264` | **0 leaks** (`7,449,264 == 7,449,264`) |
| `binary_trees_region` | 0-RC + `region` | **`2`** | **`7,449,262`** | **`2`** | **99.99997% region-bumped**, 2 buffers freed in O(1) |
| `ast_region_stress` | 0-RC fair-play | `5,120,002` | `0` | `5,120,002` | **0 leaks** (`5,120,002 == 5,120,002`) |
| `ast_region_stress_region` | 0-RC + `region` | **`2`** | **`5,120,000`** | **`2`** | **99.99996% region-bumped**, 2 buffers freed in O(1) |

### 7.3 Exact ARM64 Disassembly Snippets from Benchmarked `suite_taut_v1`

**1. 6-instruction 2-hop inline region bump in `_Tree__build_in`** (`x20` = pinned `ctx(0)` = `&M`):
```asm
100006c8c: f940028a    ldr   x10, [x20]         ; M.active_region (1st hop)
100006c90: a9403140    ldp   x0, x12, [x10]     ; (cur, end) paired load (2nd hop)
100006c94: 9100600d    add   x13, x0, #0x18     ; bump 24 bytes for Tree.Node
100006c98: eb0c01bf    cmp   x13, x12           ; bounds check against chunk end
100006c9c: 54000068    b.hi  slow_chunk_alloc   ; cold path on chunk overflow
100006ca0: f900014d    str   x13, [x10]         ; commit bump
```

**2. 4× unrolled 128-bit ARM64 NEON `.4s` inner GEMM loop in `_bench_matmul_f32`** (packed 4-byte `List[f32]`):
```asm
100008f50: 4f8290a1    fmul.4s  v1, v5, v2[0]
100008f54: 4e21d685    fadd.4s  v5, v20, v1
100008f58: 4f8290d4    fmul.4s  v20, v6, v2[0]
100008f5c: 4e34d661    fadd.4s  v1, v19, v20
100008f60: 4f8290f3    fmul.4s  v19, v7, v2[0]
100008f64: 4e33d474    fadd.4s  v20, v3, v19
100008f68: 4f829013    fmul.4s  v19, v0, v2[0]
100008f6c: 4e33d486    fadd.4s  v6, v4, v19
...
100008fa8: 4f829267    fmul.4s  v7, v19, v2[0]  ; 4-wide tail loop
100008fac: 4e27d693    fadd.4s  v19, v20, v7
```
*(Honest note: `fmla.4s` count is `0` because Taut enforces strict IEEE-754 non-contracted `fmul.4s` + `fadd.4s` to guarantee bit-exact `36956` parity across platforms without FMA rounding drift.)*

**3. Deterministic `own` parameter drop in `_check_owned_tree(own t Tree)`**:
```asm
100006d68: 97ffffe2    bl    _Tree__check
100006d6c: aa0003f5    mov   x21, x0
100006d70: aa1303e0    mov   x0, x19
100006d74: 940021df    bl    ___v1_drop_enum_Tree   ; single deterministic drop
```

---

## 8. Honest Bottlenecks & Next Optimization Opportunities

1. **`sort` (`114.0 ms` vs Rust `23.9 ms` / C++23 `36.1 ms`)**: Taut V1 uses Pure-Taut `std.collections.sort` (heapsort/quicksort without branchless Lomuto/pdqsort partitioning or small-array insertion sort networks). Upgrading `std.collections.sort` to branchless pdqsort is the single largest remaining Case-5 geomean opportunity (~90 ms total reduction!).
2. **`hashmap` (`31.8 ms` vs Blood `14.3 ms` / Rust `18.8 ms`)**: Taut V1's `1.64×` win over Old Taut (`52.0 ms`) came entirely from eliminating CoW/RC checks; the remaining gap vs Blood/Rust is `std.collections.Map`'s separate 3-array (`keys`/`vals`/`states`) layout instead of a cache-line-packed SwissTable / flat robin-hood bucket array.
3. **`nbody` (`75.5 ms` vs C `38.6 ms` / C++23 `42.6 ms` / Zig `47.0 ms`)**: Clang/LLVM auto-vectorizes paired `f64` distance updates with `fmadd` contraction and aggressive SROA of the 5-body array into scalar registers (`d0..d31`), whereas Kova 1.3.4 keeps strict IEEE-754 scalar `fmul`/`fadd`/`fsqrt` and memory-backed `List[f64]` indexing.
4. **`sieve` (`29.8 ms` vs Rust `18.8 ms` / C `21.1 ms`)**: Replacing `Bytes` initialization with `calloc` cut `sieve` from `36.1 ms` to `29.8 ms` (`1.21×`); remaining gap is Kova loop unrolling and induction-variable strength reduction on the inner marking loop (`j += p`).
