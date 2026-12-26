# Changelog

All notable changes to **Taut** are documented in this file.

## [v0.8.0] — 2026-12-25

Zero-Rust Pure-Taut self-hosting compiler (`tautc`, `D-79`), **100.0% genuine formal verification coverage across all 7 core compiler, proof-kernel, and verified microkernel packages (`4,269/4,269`, `0 NeedsProofOrSpec`, `0 sorryAx`)**, algebraic modular/saturating numeric types (`Wrapping[T]` / `Saturating[T]` / `ModInt[P]`), unified Pure-Taut verification syntax & `taut skill` command, and `A-08`/`A-09` typed-pointer & lock-CFG hardened Pure-Taut runtime (`packages/taut-rt`).

### Highlights
- **100% Zero-Rust Pure-Taut Repository & Rolling Self-Hosting (`D-79`, `H23`)**:
  - Removed all Rust compiler/workspace sources (`crates/`, `Cargo.toml`, `*.rs`), archiving the frozen Stage-0 bootstrap seed exclusively in `taut-lang/taut-stage0`.
  - Delivered genuine Pure-Taut `tautc` (`S2 -> S3` DDC fixed point) and 6-platform Rolling Nightly / Release distribution.
- **100.0% Core Formal Verification Coverage (`#462`, `H25`)**:
  - Achieved `4,269/4,269` (`100.0%`, `0 NeedsProofOrSpec`, `0` vacuous contracts) under `--require-full-coverage` across all 7 core packages (`syntax`, `comptime`, `loader`, `verify`, `mir`, `driver`, `taut-kernel`, `taut-rt-core`), enforced permanently by `H25` and live Lean 4.36.0 `audit_lean4_soundness.py` (6/6 gates, `0 sorryAx`).
- **Typed-Pointer & `A-08`/`A-09` Hardened Pure-Taut Runtime**:
  - Replaced bare `Int` pointers across `packages/taut-rt`, `std/os/vmem`, `taut-gpu`, `taut-db`, and `taut-python` with typed `Ptr`/`MutPtr` and zero-cost nominal handles.
  - Added 5-color runtime effect/KIR audit + CFG lock-held analysis (`@mem.no_heap`) fixing 10 lock-held allocation/reentrancy bugs.
- **Language & Ecosystem Ergonomics**:
  - Shipped `taut skill` / `taut skills` single-source-of-truth CLI documentation, `D-80` parameterized refinements (`NonNegative[T]`, `Finite[T]`), `Wrapping[T]` / `Saturating[T]` / `ModInt[P]`, and `taut api check` frozen Tier-0/Tier-1 ABI parity (`2,288/2,288` symbols).

## [v0.6.1] — 2026-12-11

Multi-platform release fix, Pure-Taut runtime Phase 5 expansion (`D-40`), 4-way Wasm32 memory MIR convergence & `H15 <= 2,400` ratchet (`D-41`), 11-theorem Lean 4 Core Taut metatheory (`D-42`), O(Δ) SMT cache speedup, and full 9-target PR release gate (PR #219).

### Highlights
- **Pure-Taut Verified Runtime Phase 5 (`D-40`, 176 → 211+ Exports) & Shared Kova Runtime**:
  - Added 35 verified Pure-Taut C-ABI exports (`perceus_core.taut` +4 FIP reuse/CoW, `async_core.taut` 5 Stackless AsyncFrame exports, `gpu_host_core.taut` 26 GPU host & O(1) F16/FMA codecs) for **211+ Pure-Taut runtime functions** (12/12 cross-arch compiles, ASan+UBSan+TSan `live=0`, `1.02×` latency / `1.01×` size).
  - Unified `--backend kova` (`crates/taut-llvm/src/kova/driver.rs`) to link the exact same verified `taut_rt_core_abi.ll` + `taut_rt_pal_<os>.ll` as LLVM AOT.
- **Single-Source MIR Convergence & `H15 <= 2,400` Ratchet (`D-41`)**:
  - Implemented `MirInst::{AddrOfLocal, MemLoad, MemStore}` directly in `crates/taut-wasm/src/wasm_general/mir_lower.rs` for 4-way bit-exact parity across MIR, Cranelift JIT, LLVM AOT `-O2`, and Standalone Wasm32 Direct on V8 (`0` AST fallback).
  - Promoted `Stmt::Phase` to full MIR + M5 (`Stmt` 100%, `Wasm Direct` 93.8%, `PARTIAL` reduced `120 → 115`).
  - Decomposed all 11 workspace `.rs` files exceeding 2,400 lines into cohesive submodules and tightened `H15:arch-monolith` to **`<= 2,400`** LOC.
- **Extended Lean 4 Core Taut Metatheory (`D-42`, 9 → 11 Theorems, 0 `sorry`) & Upgraded `taut skill`**:
  - Added mechanized `StateMachine` inductive invariant + zero-byte ghost-erasure bisimulation (`0` axioms) and `Biased-RC` ownership, irreversible promotion & exact-once-free soundness in `proofs/lean4/CoreTautSoundness.lean` (11/11 live Lean 4.36.0 machine-checked).
  - Upgraded all 4 embedded Vericoding agent skills (`taut skill`) to `v0.6.1` (`D-26`–`D-42`, `--strict-overflow --mir-verify`, `--export-lean4`, `--backend kova`, `taut receipt`).
- **Multi-Platform Release, CI & Performance Fixes**:
  - Fixed 32-bit Windows x86 (`i686-pc-windows-msvc`) unresolved `_Interlocked*64` externals in `crates/taut-rt-src/c/taut_systems_core.c`, restoring 9/9 green multi-platform release builds (`.tar.gz`, `.zip`, `.deb`, `.rpm`).
  - Enabled full 9-target Release build verification on every PR in `.github/workflows/release.yml`.
  - Converted SMT VC disk cache persistence (`crates/taut-prove/src/smt/mod.rs`) from O(N²) full-file rewrites to O(Δ) append-only persistence (7.6× speedup on `ast_mir_lowering_audit`).
  - Added once-per-process macOS ThinLTO linker compatibility probing in `crates/taut-llvm/src/llvm_aot/driver.rs`, aligned SplitMix64/FNV wrapping arithmetic in 4 CPU benchmarks, and refreshed `benchmarks/latest_perf.json` (**0.942× vs C, 0.936× vs Rust, 0.552× vs Go, 34.7 KB median**) & website charts.

## [v0.6.0] — 2026-12-11

Major formal-verification, pure-Taut runtime, language ergonomics, single-source MIR, and multi-backend codegen release spanning **41 merged PRs (#178–#218)** plus **full-language Kova native backend integration**: **176 verified Pure-Taut runtime C-ABI functions (`D-32`–`D-36c`)** replacing legacy C11 glue at **0.90×–0.97× latency** and **2.16× faster Float16**, **zero-split-brain Lean 4 live proof export + 9-theorem mechanized Core Taut metatheory (`0 sorry`, `0 custom axioms`, `D-32`/`D-33`/`D-38`)**, **150-task Industry Verification Corpus (`253/253 = 100%` SV-COMP score, `0 WrongTrue`) + Official SV-COMP 2,027-task evaluator (`+254`, `100.00%` precision)**, **Anneal-inspired Two-Surface Verification Receipts & TCB Boundary (`H16`, `D-24`)**, **Go-style Pure Directory-as-Package (`D-26`)**, **`pack_bits` + `quote match_arms` + `@derive(FromRepr, Name)` + `@ffi.repr(IntTy)` + complete `const`-pattern `match` (`D-27`)**, **4-backend Single-Source `taut-mir` convergence + width-typed raw memory MIR (`D-25`/`D-37`)**, **11-family 5/6-way deep differential & `abi-cafe` C-ABI fuzzing (`D-29`–`D-31`/`D-38`/`D-39`)**, **3-node k3s Jepsen Raft chaos / Windows MSVC / Linux `io_uring` validation**, and **optional full-language Kova backend (`--backend kova` / `--emit-kir` / static `libkova.a`) with compile-time KIR MVS/RC soundness validation**.

### Highlights
- **Verified Pure-Taut Runtime Self-Hosting (`D-32`, `D-34`, `D-35`, `D-36a/b/c`, PR #205, #209–#212, #214, #216)**:
  - Added minimal verified runtime language primitives (`D-35`): restricted `@static_global var` / `@thread_local var` (`E0825`/`E0800`), L0/L1-proved raw-pointer atomics (`atomic_*_raw`, `atomic_fence`, `E0415`), cross-target `@target(os = ..., arch = ...)`, and native `unsafe` indirect C-ABI function-pointer calls (`c_call_ptr`, `c_call_ptr_pair`, PR #214).
  - Replaced legacy C11 runtime glue in native LLVM AOT with **176 verified Pure-Taut functions** across 3 layers: **24 zero-trap microkernel functions** (`packages/taut-rt-core/`, ThinLTO-inlined, **31/31 live Lean 4 theorems**, exhaustive 65,536-pattern Float16/BFloat16 parity at **2.16× faster** than legacy C11), **52 cross-OS PAL exports** (`packages/taut-rt/`, macOS/Linux/Windows direct OS ABI, lock-free 1,024-slot CAS file handle table), and **100 target-neutral core ABI exports** (100% `AtomicInt`, Perceus `TautObj`/Text/Cell, `Bytes`/`BytesSlice`, `List`/Flat-List/Flat-POD-List, `TautBuf`, Bitops, and zero-heap formatting) — achieving **0.90×–0.97× latency** and **1.00×–1.01× binary size** parity under ASan+UBSan+TSan.
- **Industry-Grade Formal Verification, Live Lean 4 Sync & Trust Boundary (`D-24`, `D-28`–`D-33`, `D-38`, `D-39`, PR #192, #201–#205, #208, #213, #217–#218)**:
  - **Two-Surface Verification Receipts & TCB Governance (`D-24`, `docs/THREAT_MODEL.md`)**: Added SHA-256-sealed `taut check --receipt-out` / `taut receipt inspect|diff --fail-on-spec-or-assumption-change` with transitive `spec_cone_sha256` & `unsafe`/`extern`/Z3 assumption propagation, built-in `taut skill` agent skills, `H16:tcb-boundary` hygiene gate, adversarial red-team harness (`redteam_adversarial_e2e`), and 8/8 guard-mutation auditing (`audit_guard_mutation.py`).
  - **Zero-Split-Brain Live Lean 4 Export & Core Metatheory (`proofs/lean4/CoreTautSoundness.lean`)**: Expanded Core Taut's 0-`sorry`, 0-custom-axiom Lean 4 metatheory to **9 mechanized theorems** (adding monomorphizing generics `subst_type_preservation` and exclusive `inout_frame_preservation`); upgraded `taut check --export-lean4` with 0-`sorry` Hoare loop-invariant VC synthesis (8/8 VerifyThis loops, 26 VCs), N-field `bitpack`/`sext` synthesis, refined alias `self` binding, and `Bytes` prelude (`4` live Lean 4 CI gates).
  - **Industry Benchmark Scoreboard & Official SV-COMP (`benchmarks/verification/SCOREBOARD.md`, `SVCOMP_OFFICIAL_REPORT.md`)**: Expanded clean-room MIT corpus to **150 tasks** across 7 tracks (VerifyThis 2011–2025 archive, SV-COMP + Heap/WMM, SEI CERT-C / NIST CWE, IEEE-754-2019, Raft/Seqlock/Peterson/ARMv8/Biased-RC, Systems) scoring **253/253 (100.0%, `0 WrongTrue`, `0 WrongFalse`, 71.5% L0Fast, 2,498 Dual-Kernel certs, 0 Mariposa instability)**; added permissive-licensed (Apache-2.0/BSD only, 0 GPL) **Official SV-COMP (`sosy-lab/sv-benchmarks`) evaluator** scanning **2,027 official tasks (2,434 obligations)** at **+254 score / 100.00% precision (`0 WrongTrue`, `0 WrongFalse`)**.
  - **Continuous Multi-Oracle Fuzzing & C11 Sanitizer Gate (`nightly-fuzz.yml`)**: Live `cvc5` Alethe 2.0 proof export & dual-kernel replay across corpus slices; `TAUT_SANITIZE=address,undefined|thread` CI gate with cache isolation (PR #206) & negative controls; 11-family 5/6-way differential compiler fuzzer (`fuzz_deep_compiler_5way.py`), random-AST fuzzer, 1,035-case malformed/deep-nesting robustness fuzzer (iterative Pratt parser), `abi-cafe` host-C C-ABI layout/callback fuzzer, `cargo-fuzz` libFuzzer target, and 3-tier cache×options soundness matrix.
- **Directory-as-Package, Complete `match`, Metaprogramming & Ergonomics (`D-26`, `D-27`, PR #178, #185–#191, #198–#200)**:
  - **Go-Style Pure Directory-as-Package (`D-26`)**: Every directory is one package with default package-private sharing across sibling files, `pub(pkg)` manifest-root visibility, fail-closed file-import rejection (`E0110`), cross-package `pub fn` overload isolation, unified `std.collections` & `std.nn`, and `29` pure-Taut stdlib namespaces (`126` modules).
  - **Complete `match` & Systems Metaprogramming (`D-27`)**: Const patterns & LLVM `switch` jump tables (`E0303` typo guard), zero-alloc `@ffi.repr(UInt8|Int32|...)` unit enums, `@derive(FromRepr, Name)`, declarative `pack_bits[UInt32](hi..lo: expr, ...)` with automatic L0Fast mutual-inverse proofs, `quote match_arms` / `comptime for` match-arm splicing, `unquote_ident(expr)` declaration naming, Stage-1 cross-module `comptime { ... }` pub exports, formal `let ... else` / `if let` record narrowing, dedented closing-indent `"""..."""` text blocks, and `taut fmt` auto-wrapping & clause indentation.
- **Single-Source MIR Unification, Compiler Speedup & Modularity (`D-25`, `D-37`, PR #181, #193–#197, #207)**:
  - Unified Cranelift JIT, LLVM AOT, Standalone Wasm32, and Kova onto single-source `taut-mir` with O(1)-stack tail-call trampoline (PR #181) and width-typed raw memory MIR (`AddrOfLocal`, `MemLoad`, `MemStore`, `D-37`); added standalone closed-world resolver (`resolve.rs`, PR #193–#194); split `taut-polyglot` & `taut-wasm` leaf crates and tightened `H15` file ceiling to **`<= 2,500 LOC`** (`PR #195`).
  - Phase-1 cached & wave-parallel verification, package-cone early cutoff, and O(|IR|) parallel LLVM IR emission (`PR #207`).
- **Optional Full-Language Kova Backend & Cross-OS / Distributed Verification (`--backend kova`, PR #179–#180, #182–#184)**:
  - Full-language `taut-mir` → KIR v0.1 lowering (`--emit-kir`), `.kbc` binary wire, optional static `libkova.a` / `dlopen` FFI (`--backend auto|llvm|kova`, cleanly defaulting to LLVM when Kova is not installed), inline flat-POD & 4B `List[Int32]` microkernels, Biased-RC fast paths, and Fail-Closed compile-time KIR Translation Validator (`validate.rs`) enforcing MVS CoW `rc_inc` conservation & `load.invariant` aliasing soundness across all Phi/`BlockParam` and `tailcall` edges (reaching **0.96×–1.15× LLVM `-O2`** and bit-exact Kova self-hosting).
  - Hardened `taut-dist` with fail-closed Raft disk WAL/snapshot persistence & RAII lease heartbeats (PR #179–#184), validated on a **3-node k3s Jepsen chaos suite** (0 lost writes, 0 split-brain commits, 0 stale reads across partitions & `SIGKILL` PVC recovery), alongside native **Linux `io_uring`** and **Windows 11 MSVC** verification.

---

## [v0.5.0] — 2026-12-09

Major formal-verification, runtime, multi-backend GPU/Wasm, and compiler ergonomics release spanning **59 PRs (#114–#172)**: **4-pillar meta-verification & Layered Completeness Auditor v2** (`0` GAPs across all 13 compiler dimensions; open PARTIALs cut from `217 -> 110`), **6-backend GPU 100.0% FULL parity** (Metal, CUDA, WebGPU WGSL, Vulkan SPIR-V, ROCm HIP, StableHLO), **Standalone Wasm 1.0 MVP Direct Backend (`93.0% FULL`)**, **unified stackless `async` + M:N work-stealing scheduler with 64-poll loop preemption (`D-18`)**, **zero-alloc OOP `List[Pod].push`, `--lib` symbol isolation, cross-program `std/` proof cache & file-private scoping (`D-19`–`D-20`)**, **known-bits `BvBoundsUnsat` + 3-way `KernelBvOp::Sext` + Alethe 2.0 + `linear record` `inout self` (`D-21`)**, **Stage-3 bit-exact fixed-point self-hosting**, and **5 real compiler soundness bugs caught and fixed**.

### Highlights
- **4-Pillar Meta-Verification, Completeness Auditor v2 & Formal Soundness Hardening (PR #147–#160, #166, #169–#170)**:
  - Unified single-source `docs/DECISIONS.md` (`H14` CI gate) and Layered Completeness Auditor v2 (`taut audit-completeness --check-doc docs/completeness-matrix.md --deep`), driving open items from **`217 -> 110` (`0 GAP`)**: `GPU × 6 Backends 100.0%`, `Cranelift JIT 100.0%`, `Overflow Guard 100.0%`, `L0 Kernel Cert 99.1%`, `AST Verify 98.6%`, `LLVM AOT 98.6%`, `Wasm Direct 93.0%`, `LLVM TV 90.1%`, `MIR Lower 87.1%`, `MIR M5 Verify 87.1%`.
  - Built 3-way lockstep self-hosted proof kernel (`Rust` / `Python` / `Pure-Taut`) with `KernelBvOp::Shl` & `KernelBvOp::Sext`, known-bits disjoint bitfield OR & narrowing proofs, bitfield pack/unpack invertibility (`((a << k) | b) >> k == a`, `& ((1 << k) - 1) == b`) with sound mutation invalidation, signed-immediate `(x << s) >> s` roundtrips, IEEE-754 finite float order-key certification, expanded zero-solver Alethe 2.0 replay (14 rules), and Post-O2 LLVM Translation Validation (including narrow-integer Alive2 checks and unbounded loop TV).
  - Added `linear record` + `inout self` in-place mutation ergonomics (`E0821` fail-closed across AST linear checker and MIR CFG auditor).
  - Caught and fixed 5 real compiler soundness bugs: MIR `__mir_assert` assumption ordering, MIR M5 record field type-alias refinements, signed `Shl`/`Shr` two's-complement SMT encoding, Stage-3 `UnsealedHandle.seal` overflow trap, and narrow integer `as? UInt8`/`Int16`/`UInt32`/`UInt64` silent truncation.
- **Unified Stackless `async` + M:N Preemptive Scheduler & Single-Source C11 Runtime (PR #142, #161–#163)**:
  - Unified single-source C11 runtime across JIT, LLVM AOT, and Wasm32 (`H11` gate) with zero duplicate codecs or runtime tables.
  - Fused stackless `async` with M:N work-stealing scheduler featuring 64-poll loop preemption (`D-18`), P/M detach for blocking OS/C calls, OS Netpoller, blocking thread pool, sharded `sched_join`, unified `block_on`/`AsyncScope`, and blocking-call static guards.
- **6-Backend GPU 100.0% FULL Parity & Standalone Wasm 1.0 MVP Direct Backend (PR #137, #171)**:
  - Achieved **100.0% FULL parity (`0` open GPU items)** across Apple Metal MSL, NVIDIA CUDA, WebGPU WGSL, Vulkan SPIR-V GLSL 460, AMD ROCm HIP, and Google TPU StableHLO: exact 2-byte packed `BFloat16` in WGSL (`array<u32>`, race-free `array<atomic<u32>>` CAS writes, packed `_bf16_words` `@gpu.struct`, `naga`-validated), WGSL & SPIR-V `@gpu.graph` Horizontal/Vertical SRAM Tile Fusion, SPIR-V subgroup arithmetic (`GL_KHR_shader_subgroup_arithmetic`), and WebGPU `"subgroups"` capability negotiation with `gpu_target_has_subgroups()` fallback.
  - Expanded Standalone Wasm 1.0 MVP direct backend (`taut build-wasm` / `wasm_general`) from `58.8% -> 93.0% FULL (106/114)` with zero external toolchain dependencies: Section 6 mutable `$heap_ptr` bump allocator (auto `memory.grow`), Section 11 interned `Text` data segment, pure-Wasm runtime helpers (including IEEE-754 RNE `Float16`/`BFloat16`), full ADTs/Match (all 11 patterns)/`For`/`Defer`/`Mutate`/`Phase`/`?`/`as?`/`inout`/`Bitfield`/`GenericInst` verified in Node V8.
- **Systems Performance, FFI Isolation, Ergonomics & Cross-Program Proof Cache (PR #125–#141, #164–#165, #167–#168)**:
  - Zero-alloc OOP `List[Pod].push` with compact scalar layout, `--lib static --no-runtime` / `--lib shared` symbol isolation, and lexical-scoped zero-copy `std.ffi` slice bridges (`with_bytes_slice`, `with_text_cstr`, `with_list_*_slice`; `E0808` escape guard) (`D-19`).
  - Cross-program `std/` proof cache (`taut cache warmup-std`), `--profile-compile`, quiet `taut check` with multi-file support and clean Unix `SIGPIPE` exit, universal subcommand `-h`/`--help`, file-private `fn`/`const` package scoping (`E0202`), L0 push-only loop `len(xs) >= l0` & counting-loop `len(xs) == n` inference, and fail-closed `taut.toml` `min_taut_version`/`taut_version` SemVer locking (`D-20`).
  - Syntax & stdlib ergonomics: `pub(pkg)`, range/`@` patterns, labeled loops, supertraits, `From`/`?`, `IndexMut`, nested mutation, f-string specs, record spread, `let-else`/`??`, `b'...'` byte literals, immortal `.rodata` const tables, 100% Taut-compiled Browser AI Demo (`site/ai-demo/`), and `28` stdlib namespaces (`120` modules).
- **Stage-3 Verified Core MIR & Self-Hosting Fixed Point (PR #153, #157, #172)**:
  - Verified `examples/bootstrap/stage3/verified_core_mir.taut` exercising `linear record` + `inout self`, MIR CFG well-formedness, ghost termination gate, refined container store gate, and known-bits disjoint bitfield pack/unpack + signed-immediate roundtrip in `L0Fast` (`allocs=8, live=0`) alongside bit-exact SHA-256 Stage-3 == Stage-4 `.ll` & `.o` self-hosting fixed point.

---

## [v0.4.0] — 2026-12-06

Major milestone release spanning **45 PRs (#65–#110)**: **`0.91× C (-O3)`** / **`0.90× Rust (-O3)`** / **`0.52× Go`** across all 16 CPU, container & zero-GC cyclic-graph benchmarks (with **33.9 KB** median native binaries), **zero-annotation L0 DBM + minimal-TCB `FarkasUnsat` proof kernel** (`26×` cold-check speedup, `37.3 ms` median), **hardware-ceiling Metal & CUDA Tile-IR LLM operators** (GEMM `98.4%` MPS, FlashAttention-2 Fwd/Bwd, GQA FlashDecoding, MoE SwiGLU, RMSNorm, Q4_0 GEMV), **first-class SIMD across LLVM/JIT/Wasm32**, **PEP 703 Python 3.14t No-GIL wheels**, **Go-style shared global cache with per-package LRU GC**, and **auto-synced documentation website & browser WASM Playground**.

### Highlights
- **Zero-Annotation Formal Verification Depth, Minimal-TCB `FarkasUnsat` Kernel & 26× Cold-Check Speedup (PR #80, #81, #98, #101, #108)**:
  - Added fine-grained capability effect sets `io[Fs, Net, Clock, Db, Env, Process, Stdio, Gpu]` (`E0860`) and lexical `phase(store)` access blocks (`E0861`–`E0863`).
  - Built zero-external-dependency, WASM-compatible `crates/taut-prove/src/proof_kernel.rs` (`taut verify-proofs --solver kernel|all`) with in-process `FarkasUnsat` proof auditing across offset-indexed multi-hop list bounds, `nsw` overflow freedom (`+`/`-`/`*`), and NonZero divisors (`811` stdlib kernel-audited proofs; `1,599` zero-annotation auto-proofs across all 16 benchmarks at `0.00%` annotation density).
  - Added 4-hop L0 DBM relational bounds, difference-alias tracking (`m = hi - lo + 1`) with sound mutation invalidation, binary-search midpoint synthesis, exact pure-LIA shift encoding (`(mod (* x 2^k) 2^64)`), and speculative fast-budget bounds elision — cutting `12_list_sort` cold check `26.7×` (`1,650 ms -> 61.8 ms`) and median benchmark cold check to **`37.3 ms`**.
  - Added first-class Quint (`.qnt` + `.scope.json`) protocol export (`taut modelcheck --export-quint`) and per-function LSP proof/counterexample diagnostics (PR #103).
- **C-Class Native Performance & Zero-GC Stdlib Containers — `0.91× C (-O3)` Geomean (PR #90, #92–#97, #99, #101, #110)**:
  - **First-Class Hardware SIMD**: Added `Float32x8`, zero-alloc 16B bitmask probes, vector load/select/shuffle, first-class SIMD operators, and hardware FMA (`@llvm.fma.v2f64` / `mul_add`) across **LLVM 22 AOT, Cranelift JIT, and Wasm32 `v128` (`-msimd128`)** (`07_simd_dot` at `1.01× C`, `0.98× Rust`).
  - **LLVM AOT & Memory Optimizations**: Interprocedural uniqueness, stack-promoted `@ffi.packed` SROA, mutable record SROA, 64B-aligned Flat POD `List[Pod]` with loop-level `(len, cap)` register caching (`16_pod_record_vec` at `1.02× C`, `0.90× Rust`, `cow_clones=0`, `live_objects=0`), Apple Silicon ThinLTO `-mcpu=native`, and `cold noreturn` trap declarations (`@taut_rt_panic`/`@taut_rt_assert_fail`/`@taut_rt_overflow_trap`).
  - **High-Performance Stdlib**: 16-way SwissTable `Map` (`0.90× C`), 32-way flat-arena B-Tree `OrderedMap` (`0.64× C`), 4-ary `MinHeap` (`0.77× C`), branchless Lomuto `pdqsort` (`0.44× C`), SIMD JSON/Text scanners, zero-GC generational `CyclicGraph` (`0.98× C`, `5.5×` faster than Go GC), and Slowloris-hardened C10K HTTP server.
- **GPU / AI Tile-IR Closed Loop Across Apple Metal & NVIDIA CUDA (PR #78, #85, #91, #100, #102, #109)**:
  - Added compiler-generated zero-hand-edit Metal & CUDA Tile-IR headers (7 Metal + 4 CUDA headers guarded by byte-exact CI drift checks) plus persistent hardware autotuning cache & pluggable Linalg+GPU MLIR dialect export.
  - Physical Apple M4 Max parity: FP16 `simdgroup_float8x8` GEMM **`14.72 TFLOPS` (`98.4%` of Apple MPS)**, Causal FlashAttention-2 Fwd **`10.06 TFLOPS`**, zero-atomic FlashAttention-2 Bwd `dQ/dK/dV` **`2.48 TFLOPS`**, register-promoted GQA KV-Cache FlashDecoding **`393.6 GB/s`**, fused SwiGLU + Sparse MoE Top-K **`476.1 GB/s`**, fused FP32 RMSNorm **`463.7 GB/s`**, and quantized `Q4_0` GEMV **`634.3 GB/s`**.
  - Added multi-device SPMD collectives (Ring-AllReduce/AllGather, DP/TP) and BF16 checkpoint parity verification.
- **PEP 703 Free-Threaded Python 3.14t No-GIL & Self-Contained PEP 517 Wheels (PR #89, #103)**:
  - Added `taut build --export python` producing self-contained PEP 517 wheels and PEP 703 No-GIL extensions with atomic shared RC and zero-copy Buffer/DLPack tensors (**`219.7×`** 1T speedup vs pure Python, **`7.76×`** 8-thread weak scaling, **`44.8×`** zero-copy dot product, `live_objects=0`).
- **Go-Style Unified Global Cache & Auto-Synced Website / Playground (PR #87, #88, #104–#107)**:
  - Added unified global cache root (`taut cache dir|status|gc|clean`) with two-tier per-package version LRU, variant buckets (`rt_mask` + monomorphized symbols) to prevent multi-repo thrashing, 24h working-set grace window, and detached async background GC.
  - Added `scripts/sync_site.py` + `scripts/verify_site_and_examples.py` keeping `site/` (27 stdlib namespaces / 107 modules, 36 keywords, 48 domain attrs, 20 CLI commands, 83 error codes, 16 benchmarks), `README.md`, and the browser WASM Playground automatically synced and verified on every CI run.
- **Compiler Architecture, Unified SSA-IR, Stage-3 Self-Hosting & Ecosystem Tooling (PR #65–#77, #79, #82–#84)**:
  - Unified Perceus RC core (`taut_perceus_core.c`) and Typed SSA Lowered-IR (`taut-lower::ssa_ir`) with FIP drop-reuse across Cranelift JIT and LLVM AOT, split `taut-prove` / `taut-lower` / `taut-cli` modules, and added TSan-verified async OS reactor (`select2`/`select_n_timeout`, `AsyncIterator`).
  - Expanded 0%-Rust Stage-3 self-hosting compiler (`ADTs`, monomorphized generics, closures, `mutate`, `phase(store)`, LIFO `defer`, L0 checks) maintaining bit-exact SHA-256 Stage-3 == Stage-4 fixed point (`4.8s`).
  - Added MIR Verifier Milestone 4–5, fault-tolerant LSP parser recovery & `SemanticIndex`, contract-aware `taut doc`, `taut pkg verify --evolve-against` SemVer gate, Raft-KV substrate, Seatbelt/rlimit OS sandbox, and native Windows CI.

---

## [v0.3.0] — 2026-12-05

Major compiler throughput, multi-core async structured concurrency, unlimited >64-field overflow Perceus RC, LSP IDE ergonomics, and standalone ecosystem repository launch.

### Highlights
- **Compiler Architecture Split & Build Acceleration (PR #56, #58, #59)**:
  - Split `crates/taut-evolve` (19.3k LOC), `crates/taut-gpu` (16k LOC + `naga`), `crates/taut-llvm` (36k LOC, zero Cranelift deps), and `crates/taut-wasm-client` (zero external deps, decoupling `taut-dist` from `taut-codegen`/`cranelift-*`).
  - Modularized `taut-verify` (`checker/`, `evolve/`), `taut-codegen` (`jit/`), `taut-llvm` (`llvm_aot/`, `lower_interfaces/`), and externalized `verifier_suite.rs` and `llvm_aot_suite.rs`.
  - Added `[profile.dev]` (`line-tables-only`, unpacked split-debuginfo) and `[profile.dev-opt]` for ~2–7s incremental compiler rebuilds.
- **Verification Scalability: LPT Parallelism, `fn_v2` Transitive Dep-Graph Cache & L0 Float Propagation (PR #54, #61)**:
  - Multi-core LPT parallel per-function verification, sound COI + non-FP SMT fast path (`8.1×–12.8×` cold speedup), and `fastbin_v1` whole-build AOT cache (`18.1×–29.2×` warm O2 rebuilds).
  - Upgraded per-function early-cutoff cache to `fn_v2` transitive call-graph dependency tracking so editing a `pure fn` only invalidates its transitive callers (`10,675 LOC` / 642 fns / 4,118 proofs: `368.8ms` cold parallel, `173.2ms` 1-`pure fn` edit, `81.0ms` warm).
  - Added L0 float `pure fn` summary & bounded non-recursive body unfolding (discharging finite float pipelines with 0 L1 Z3 FP proofs while remaining Fail-Closed on unproved `NaN`).
- **Multi-Core Work-Stealing Async & Unlimited `>64`-Field Overflow RC (PR #55, #60)**:
  - Implemented `RC_MASK_OVERFLOW` (`u64::MAX - 1`) overflow RC bitmap descriptors across both Cranelift JIT and LLVM AOT with zero header bloat (`ObjHeader` stays 40B) and zero overhead for `<=64`-field objects; verified 70-field COW clone + overwrite with `live_objects=0` on both JIT & LLVM AOT.
  - Added static `Send`/`Cell[T]`/`E0611`/`E0810` checks across `thread_spawn`, `task_spawn`, `TaskScope.spawn`, and `AsyncScope.spawn_async`.
  - Added bounded backpressure `Channel[T]`, O(1) persistent-registration `AsyncExecutor`, hierarchical `CancelToken.child()`, `async_sleep_cancellable`, `AsyncExecutor.run_all_cancellable`, multi-core work-stealing `AsyncScope`, `run_all_parallel`, and `TaskScope.cancel_and_join`.
- **Self-Hosting Stage-3, Pure-Taut Comptime, LSP & Debuggers (PR #57, #61, #62)**:
  - Expanded Stage-3 self-hosting compiler (`examples/bootstrap/stage3/taut_selfhost.taut`) with `for ..`/`..=`, `while invariant decreases`, `impl` record methods, and mutable field assignment (`p.field = val`) with bit-exact SHA-256 Stage-3 == Stage-4 `.ll` & `.o` fixed point.
  - Added pure-Taut `@comptime.check` frontends in `std/mem/mem.taut` and `std/ffi/ffi.taut`.
  - Added cross-file LSP Rename/References/Implementation/Call Hierarchy, inferred `let`/`var` type inlay hints, `Debug` & `Emit @test Repro` Code Lenses, `documentHighlight`, and `foldingRange`.
  - Upgraded `editors/lldb_taut.py` and `editors/gdb_taut.py` for `RC_MASK_OVERFLOW` (>64-field bitmaps) and LLDB `TautObjChildrenProvider` synthetic children.
- **Standalone Ecosystem Repos & Packaging (PR #53, #58, #62)**:
  - Published and CI-verified standalone repos [`taut-lang/taut-ai`](https://github.com/taut-lang/taut-ai), [`taut-lang/taut-web`](https://github.com/taut-lang/taut-web), [`taut-lang/taut-desktop`](https://github.com/taut-lang/taut-desktop), and [`taut-lang/taut-game`](https://github.com/taut-lang/taut-game) with portable `taut.lock` (`source = "path:."`).
  - Added Windows Scoop manifest (`packaging/scoop/taut.json`), Arch AUR `PKGBUILD` (`packaging/aur/PKGBUILD`), Git-backed Package Registry index (`packaging/registry/index.json`), and Homebrew tap [`taut-lang/homebrew-tap`](https://github.com/taut-lang/homebrew-tap).

---

## [v0.2.0] — 2026-12-04

Major language convergence, extensible pure-Taut metaprogramming, zero-shim AI/GPU cleanup, and IDE/LSP polish release.

### Highlights & Breaking Changes (Clean Break, Zero Legacy Compat)
- **36-Keyword Core Syntax & Importable `@domain.name` Attributes (PR #44, #45)**:
  - Pruned legacy domain DSL keywords (`gpu_kernel`, `gpu_graph`, `gpu_struct`, `lock_lattice`, `acquires`, `evolution`, `view`, `stream`, `subscriber`, `channel`, `client`, `lemma`, `checkfree`, `no_heap`, `arena`, `fip`, `repr`, `packed`, `align`, `export`, `link`, `c_src`, `test`, `ghost`, `must_use`, `bitfield`, `bits`, `strict_match`, `model_check`).
  - Converged all domain annotations into importable module-qualified attributes:
    - `import std.nn.gpu` (or `import std.gpu.attr as gpu`) → `@gpu.kernel`, `@gpu.graph`, `@gpu.struct`
    - `import std.ffi` → `@ffi.repr(C)`, `@ffi.packed`, `@ffi.align(N)`, `@ffi.export`, `@ffi.link`, `@ffi.c_src`
    - `import std.mem` → `@mem.no_heap`, `@mem.arena`, `@mem.fip`
    - `import std.verify` → `@verify.model_check`, `@verify.lemma`, `@verify.checkfree`, `@verify.strict_match`
    - `import std.evolve` → `@evolve.schema`, `@evolve.field`, `@evolve.migration`, `@evolve.archive`, `@evolve.retain`, `@evolve.allow_loss`, `@evolve.from`, `@evolve.alias`, `@evolve.requires_cap`, `@evolve.supports_cap`
    - `import std.lock` → `@lock.lattice`, `@lock.acquires(...)`
    - `import std.sync.topology as sync` → `@sync.view`, `@sync.stream`, `@sync.subscriber`, `@sync.channel`, `@sync.client`, `@sync.axis`
  - Unimported domain attributes fail closed with `E0216` (with one-click LSP Quick Fix!).
- **Pure-Taut User-Extensible Metaprogramming (`pub attr`, `@comptime.check`, `callees_of`) (PR #45, #48)**:
  - Added first-class `pub attr`, `attr_id(...)`, `@comptime.check`, `callees_of(...)`, `compile_error_at(...)`, and `comptime_emit_artifact(...)`.
  - Replaced hardcoded Rust `@lock.*` and `@sync.*` verifiers with pure-Taut `std/lock/lock.taut` and `std/sync/topology.taut`.
  - Added pure-Taut `@comptime.check` metadata & slot-uniqueness frontends in `std/evolve/evolve.taut` and `std/verify/verify.taut`.
- **`pub import` Module Re-Exports & LSP Attribute UX (PR #47)**:
  - Added `pub import pkg [as alias]`, `pub import pkg.*`, and `pub import pkg.{A, B as C}` re-exporting both symbols and `pub attr`s across project loading and WASM virtual stdlib resolution (private `import`s never leak).
  - Deduplicated `@gpu.*` across `std/gpu/{metal,vulkan}/gpu.taut` and `std/nn/gpu.taut` via `pub import std.gpu.attr as gpu`.
  - Added LSP `E0216` Quick Fix auto-import, context-aware `@` / `@mod.` attribute completion, and exact cross-file `pub attr` Go-to-Definition and Hover.
- **Strict Qualified Imports, Variadics, Function Overloading & Literate Markdown (PR #37–#43)**:
  - Default-qualified dotted imports (`E0108`), removed string-path imports (`E0109`), variadic parameters (`...xs T`), static overloading, implicit discard + `@must_use` (`E0822`), Literate Markdown (`.md` / `.taut.md`) & `taut doctest`.
- **Pure-Taut AI Engine & GPU HAL Consolidation (-58,000+ LOC Native Shims) (PR #38, #40, #46)**:
  - Replaced C/ObjC LLM/ASR/TTS/VLM shims with Pure-Taut `std/ai/` engine + unified Metal/CUDA/ROCm/Vulkan generic HALs (zero embedded AI kernels in any GPU backend).
- **Compiler Throughput, Unified Persistent Caching & Parallel 10-Job CI (PR #49)**:
  - Eliminated O(N²) AST deep-cloning in `L0Env`/`SmtQuery` via `Arc` symbol tables and O(N) `Checker::new()` setup, reset `ssa_counter` per function for position-independent VC hashing, and cached deterministic `:rlimit`-bounded Z3 `unknown` results (dropping 1-line-edit VC-warm `taut check std/nn/nn_test.taut` from **2.91s → 0.11s**, **26.5× faster**).
  - Upgraded verification cache to O(1) sharded `.taut-cache/verify_v16/<hash>.json`, added sharded model-checking cache `.taut-cache/mc_v1/<hash>.json`, added linked-binary cache `bin_<hash>.out` in LLVM AOT, and unified caching across `check`, `run`, `test`, `build`, `build-wasm`, `bench`, `doctest`, and `modelcheck` (**93.7× faster** warm `taut test`, **80.0× faster** warm `taut modelcheck`, **10.4× faster** warm `taut build`).
  - Split serial macOS CI into 4 parallel jobs with compiler-version-keyed `.taut-cache`, cutting CI wall-clock time from **27m24s → ~7m45s** (**3.5× faster** even on cold cache).
- **Verifier, Formatter, Stage-3 Bootstrap & Ecosystem Hardening (PR #48, #50)**:
  - Upgraded `crates/taut-verify` branch merging to sound multi-variable `if / else if` + nested-`if` SSA phi-nodes (proving `examples/dogfood/quant_backtest.taut` loop invariants with zero source changes).
  - Upgraded `taut fmt` for balanced `{} / () / []` indentation, `"""..."""` preservation, and `pub import` / `pub attr` / `@domain.name(...)` normalization.
  - Synced Stage-3 self-hosting bootstrap (`examples/bootstrap/stage3`) for `pub import`, `@domain.attr`, and `unsafe { ... }` while preserving bit-exact SHA-256 Stage-3 == Stage-4 fixed point.
  - Hardened CI & workspace tests to verify every `taut pkg export-repo` standalone package (`taut-ai`, `taut-web`, `taut-desktop`, `taut-game`) independently outside the monorepo (including external consumer imports).

### Migration Guide (`v0.1.0` → `v0.2.0`)
| `v0.1.0` Syntax | `v0.2.0` Replacement | Required Import |
|---|---|---|
| `import "./foo.taut"` | `import pkg.foo` / `import pkg.foo.*` | — |
| `gpu_kernel fn k(...)` | `@gpu.kernel fn k(...)` | `import std.nn.gpu` |
| `lock_lattice L { A < B }` | `@lock.lattice enum L { A, B }` | `import std.lock` |
| `fn f() acquires(A, B)` | `@lock.acquires(A, B) fn f()` | `import std.lock` |
| `@repr(C)` / `@export` | `@ffi.repr(C)` / `@ffi.export` | `import std.ffi` |
| `@no_heap` / `@fip` | `@mem.no_heap` / `@mem.fip` | `import std.mem` |
| `@model_check(...)` / `@checkfree` | `@verify.model_check(...)` / `@verify.checkfree` | `import std.verify` |
| `evolution E from v1 to v2 { ... }` | `@evolve.migration(...) pure fn ...` | `import std.evolve` |
| `view V { ... }` / `stream S { ... }` | `@sync.view record V { ... }` / `@sync.stream` | `import std.sync.topology as sync` |

---

## [v0.1.0] — 2026-12-04

Initial multi-platform stable release (9 targets across macOS, Linux, Windows, Homebrew, WinGet, Gemfury APT/YUM, `setup-taut`, and WASM Playground).
