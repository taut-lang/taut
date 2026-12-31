# Taut Engineering Discussion & Decision Log

> **Note**: This document is the chronological record of engineering reviews, root-cause analyses, trade-off discussions, and rationale leading to finalized architectural decisions.
> **For the sole authoritative list of active normative rules, always follow [`docs/DECISIONS.md`](DECISIONS.md).**

---

## 2026-12-08 · Architectural Review & Formal Completeness Audit (Waves 1–3)

### Context & Questions Raised
- **Review prompt**: Is Taut's compiler architecture and implementation still well-scoped and clean? Is its formal verification stack complete? How can we guarantee systematic, exhaustive completeness coverage instead of discovering gaps ad hoc?

### Key Findings from Full-Repository Inspection
1. **Arithmetic & Ghost/Runtime Alignment**:
   - Identified signed vs unsigned right-shift (`Shr`) discrepancy, Ghost $\mathbb{Z}$ vs runtime fixed-width `i64` overflow trap boundary, and placeholder L0 certificates that inflated reported kernel-audit counts.
   - **Resolution (`#154`, `#155`)**: Unified checked overflow and shift semantics across all 8 integer widths (`Int8`..`UInt64`), removed all fake/placeholder L0 certificates, implemented real 6-theory L0 kernel certification reaching **99.1%** ($\ge 95\%$ enforced floor), and built Exhaustive Completeness Auditor v1 (`taut audit-completeness` + `docs/completeness-matrix.md`, 171 exhaustive enum variants, `0 GAP`).
2. **Backend Single-Sourcing, Post-`O2` TV & Codebase Modularity**:
   - LLVM Translation Validation previously only verified unoptimized (`-O0`) IR, and 10 core compiler source files exceeded 4,000 LOC.
   - **Resolution (`#156`)**: Enabled Post-`O2` LLVM Translation Validation (`opt`/`clang -O2`), enabled progressive single-source `taut-mir -> LLVM AOT` lowering by default (`mir_lower.rs`), and decomposed all 10 source files $> 4,000$ LOC into cohesive $< 2,500$ LOC submodules.
3. **4-Pillar Meta-Verification Closure & GPU Shared-Memory Race Proofs**:
   - Identified remaining formal verification gaps: L1 SMT proofs still trusted Z3 without offline proof checking, M5 MIR verification did not handle generic monomorphized `Record[T]`/`Enum[T]` or nested `List[Record]` SoA, Stage-3 self-hosted IR sealing was not yet wired as a live linear typestate gate, GPU verification lacked intra-workgroup shared-memory race checks, and Layer-3 lacked user-defined `@proof.inductive` + universe-polymorphic `Type[u]`.
   - **Resolution (`#157`)**:
     - Added zero-solver Alethe L1 proof checker (`taut-prove::alethe`, `KernelRule::AletheUnsat`, `--solver alethe`, external auditor, pure-Taut reference kernel).
     - Expanded `mir_verify` M5 with path-sensitive heterogeneous `Enum[T]` tag tracking (`tag_eq`/`tag_ne`), generic `Record[T]`, `List[Record]` SoA, and `Tuple` support.
     - Wired live linear typestate gate (`UnsealedIrModule` -> `seal()` -> `SealedIrModule`) into Stage-3 self-hosting while preserving bit-exact `SHA-256(Stage-3) == SHA-256(Stage-4)`.
     - Implemented GPU shared-memory race-freedom proofs (`E0845`), which immediately caught and fixed **4 real silent WAR barrier races** in production kernels (`std/ai/kernels.taut` `wg_simd_sum_256` and `apps/taut-ai-bench/kernels/ai_kernels.taut` `k_softmax_rows_f16`, `k_adalayernorm_f32`, `k_adain_stats_f32`, plus `k_flash_attn_d64_mma`).
     - Added user-defined `@proof.inductive` and universe-polymorphic `Type[u]` behind `import std.proof` with zero new lexer keywords.

---

## 2026-12-09 · Exhaustive Coverage Strategy, Performance Budget, Syntax Pruning & MIR Chokepoint

### Context & Questions Raised
1. **How can we enumerate and combine every supported capability systematically without missing edge cases?**
2. **What are the trade-offs between full Cartesian enumeration, 2-way pairwise covering arrays, and fuzzing — and how does this affect compile/runtime/CI performance?**
3. **Should we prune the syntax surface to shrink the combinatorial space, and should core verification move to a later IR stage (`taut-mir`)?**
4. **How do we ensure future agents never deviate from finalized decisions?**

### Trade-Off Analysis & Empirical Measurements (`main@debf21b`)
- **Surface AST vs Core MIR Size**:
  - Surface AST (`ast.rs`) has **116 variants** across `Item` (15), `Stmt` (14), `ExprKind` (37), `Pattern` (11), `BinOp` (21), `AssignOp` (10), `TypeExpr` (5), `UnOp` (3); AST verifier `checker/` is 35,326 LOC.
  - Core Typed SSA MIR (`taut-mir`) has only **24 real `MirInst` + 4 `MirTerminator`** (9,288 LOC).
- **Rare/Dead Surface Syntax Audit across all 282 `.taut` files**:
  - `loop { ... }` (`ExprKind::Loop`): **0 / 282** `.taut` files used it (yet it required **62+ Rust match arms** across 15+ compiler files, and `while true { ... }` is 100% equivalent).
  - `Item::Bitfield` (`@ffi.repr(UIntN) record` with `: N` fields): 2 / 282 `.taut` files; already lowered completely away inside `taut-lower` before MIR/LLVM/JIT/Wasm, while preserving C99 header emission and `E0610`/`E0410`/`E0412` checks.
  - `ExprKind::RecordUpdate`: already expanded in `expand_program()`, leaving only provenance tracking and closure enforcement to lock down.
  - User-facing ergonomics (`for`, `?`, `+=`, `match`, `..`, `let (a, b) = ...`) are heavily used across `std/` and applications — pruning them would harm readability, whereas desugaring them cleanly into canonical MIR keeps ergonomics high and backend/verifier combinatorial state tiny.
- **Unlisted Registries Identified Outside v1 Completeness Matrix**:
  - `327` `BuiltinDecl`s (`crates/taut-syntax/src/builtins.rs`);
  - `289` `CoreSyscallSpec`s (`crates/taut-lower/src/common.rs`) vs `crates/taut-rt-src/c/`;
  - `7` `SimdKind`s (`crates/taut-syntax/src/layout.rs`);
  - `61` domain attributes and `98` diagnostic error codes (need live negative-control `compile_fail` probes);
  - `GPU subset × 6 GPU backends` (MSL, CUDA, WGSL, SPIR-V, ROCm HIP, StableHLO);
  - `db.rs` incremental cache invalidation matrix;
  - `taut fmt` AST round-trip idempotence;
  - `120` `std/` modules coverage ledger.
- **Performance Impact Analysis**:
  - Generated native code with default `checked_overflow = true` + static proof elision matches `-O3` C11/Rust (`01_fib`: 177.36ms vs C 181.57ms / Rust 180.67ms).
  - Running full Cartesian combinations through per-case `clang -O2` subprocesses would bloat PR CI to minutes, whereas:
    - **1-way exhaustive registry checks** run in milliseconds (`~16ms`);
    - **2-way pairwise covering array on the MIR core** runs in-process (`AST Verify + MIR M3/M5 + MIR Eval == Cranelift JIT` + mandatory Perceus `live_objects == 0`) plus **1 batched module** compiled once through `LLVM AOT -O2 + Post-O2 TV`, keeping total PR CI overhead **$< 10\text{s}$**;
    - Deep bounded-depth nested fuzzing lives behind `taut audit-completeness --deep` (fast fixed-seed smoke in CI, scalable locally).

### Finalized Decisions (Committed to [`docs/DECISIONS.md`](DECISIONS.md))
1. **Governance (`D-01`–`D-17`, `AGENTS.md` §0, `H14`)**: Establish `docs/DECISIONS.md` as the sole authoritative final-decisions document (strictly normative, zero comparisons/discussions/old proposals), linked at the top of `AGENTS.md` and guarded by `H14:decisions-governance` in `scripts/audit_hygiene.py`. Keep engineering discussions and rationale strictly in `docs/decision-log.md`.
2. **Syntax Pruning & Expansion Closure (`D-02`, `D-03`)**:
   - Permanently retire dead `ExprKind::Loop` (`loop { ... }`) in favor of `while true { ... }`.
   - Enforce `assert_post_expansion_closed()` after `expand_program()` banning leaked macro/comptime/RecordUpdate nodes.
   - Attach structured `DesugarOrigin` provenance to `NodeProvenance` and MIR instructions so diagnostics preserve original surface syntax and source spans.
3. **Typed SSA MIR Chokepoint & Partial Closure (`D-06`, `D-08`, `D-14`)**:
   - Close high-value `PARTIAL` cells: native unsigned 64-bit `UInt64` `/ % >>` in `taut-mir::eval`, narrow-int (`i8/u8/i16/u16/i32/u32`) + cast normalization in LLVM TV, `AllocTuple`/`TupleLoad` & `AllocEnum`/`EnumTagEq`/`EnumFieldLoad` in `mir_lower.rs`, and bitwise ops / `LetTuple` / pure closures in `taut-mir` + `mir_verify` M5.
   - Promote Typed SSA MIR to the unified CFG chokepoint for path-sensitive `linear` leak checking (`E0821`), unsealed `record ... where` escape checks, and `Tot`/`Div` termination checks (`E0433`).
4. **Layered Completeness Auditor v2 (`D-16`, `D-17`)**:
   - Upgrade `completeness.rs` and `taut audit-completeness` to audit all missing registries, `GPU × 6 backends`, `db.rs` cache invalidation, `taut fmt` round-trip, `std/` module ledger, deterministic 2-way pairwise covering array with mutual-exclusion negative controls + 4-way parity + mandatory `live_objects == 0`, and `--deep` seeded differential/metamorphic fuzzing.

### Wave A–C Implementation Notes & Bugs Caught Live
- **Wave A (`#158`)**: Landed `docs/DECISIONS.md` (`D-01`–`D-17`), `AGENTS.md` §0, `H14:decisions-governance`, dead `ExprKind::Loop` removal, `assert_post_expansion_closed()`, and `DesugarOrigin` provenance.
- **Wave B (`#159`)**: Closed 32 `PARTIAL` cells (`234 -> 202`, `0 GAP`). Live `ScalarKind::U64` probing caught missing fixed-width integer range premises (`lo`/`hi`) in `taut-verify`'s L1 SMT encoder (`fn_check_induction.rs` / `contracts.rs`) and `UInt64` match exhaustiveness (`exprs_patterns.rs`); Post-`O2` TV on narrow ints caught missing Alive2-style path-conditioned `no_trap_assumes` when LLVM `-O2` elides redundant `sext(trunc)` after `@taut_rt_overflow_trap`.
- **Wave C (`#160`)**: Implemented Layered Completeness Auditor v2 (`taut-completeness-matrix-v2`, 13 enums / 177 variants, 326 `BUILTIN_DECLS`, 289 `CORE_SYSCALLS`, 11 attr namespaces, 9 live `E01xx`–`E09xx` negative-control probes, 6 GPU backends, `db.rs` upstream invalidation matrix, `taut fmt` round-trip idempotence, `std/` module ledger, 100%-coverage 146/146 2-way MIR pairwise covering array in 37 functions + 10 mutual-exclusion controls, single-batch 4-way parity with Perceus `live_objects == 0` on both Cranelift JIT and LLVM AOT `-O2`, Post-`O2` TV, and `--deep` seeded metamorphic fuzzing — total CI wall-clock `< 2s`). Live 6-backend GPU auditing immediately caught and fixed an unbalanced-parenthesis cast bug (`((int)(x))` -> `int(x))`) in `taut-gpu`'s Vulkan SPIR-V GLSL emitter (`emit_spirv_glsl`), and live `CORE_SYSCALLS` auditing codified the exact C ABI contract for the 3 hidden-`is_rc` constructors (`mutex_new`, `chan_new`, `chan_bounded`) and 3 compiler-internal closure cell hooks (`__cell_new`, `__cell_get`, `__cell_set`).

---

## 2026-12-09 · Runtime Architecture Review, Unified M:N Async + P/M Detach PoC & L2 Formal Protocol Proof (`D-18`)

### Context & Questions Raised
1. **Runtime dependencies**: Does Taut require `setjmp`/`longjmp`, `libc`, or a Rust runtime in generated executables?
   - Verified: Taut does **not** use `setjmp`/`longjmp` and generated native binaries have **zero Rust runtime dependency** (pure C11 runtime + LLVM/Cranelift codegen). Hosted targets retain `libc` for OS/DNS/TLS/FFI interoperability while Wasm32 and Freestanding remain zero-`libc`.
2. **Concurrency & scheduler starvation risk**: Previously, stackless `async`/`await` (`AsyncFrame`) executed on a separate single-threaded polling loop while the M:N work-stealing scheduler (`taut_sync.c`) bound `1 OS thread == 1 fixed worker queue` without `detach M`. Blocking `libc` calls (e.g. `getaddrinfo` DNS, blocking `Channel` ops, unmarked `extern "C"`) could stall all M:N worker threads, and synchronous preemption nested tasks on the OS stack.
3. **Validation methodology**: Before touching production compiler/runtime code, build an isolated worktree PoC to quantify real latency/throughput/memory gains AND formally verify the scheduler concurrency protocol with Taut's own L2 model checker (`taut modelcheck`).

### PoC Quantitative Benchmarks (Apple Silicon 11 P-Cores, `-O2`, TSAN & ASAN 0 Races, `live_objects == 0`)

| Scenario | Baseline (Fixed-Thread M:N + ST Async) | Unified M:N + `P`/`M` Detach + Stackless Preempt | Improvement |
|---|---|---|---|
| **A**: 22×200ms active blocking `libc` + 128 short | `P50=199.66ms` / `P99=402.35ms` | `P50=1.33ms` / `P99=3.92ms` (`detaches=22`) | **150× / 103× faster** |
| **B**: 22×200ms unmarked `extern "C"` + 128 short | `P50=199.81ms` / `P99=402.28ms` | `P50=9.25ms` / `P99=19.46ms` (`detaches=44`) | **21.6× / 20.7× faster** |
| **C**: 22×60ms CPU hogs + 64 short | `P50=17.74ms` / `P99=32.58ms` (`stack_nest=5`) | `P50=0.65ms` / `P99=1.89ms` (`stack_nest=0`, `preempts=527`) | **27× / 17× faster**, 0 stack nesting |
| **D**: 200 async + blocking DNS/`libc` + timer | `1261ms` | `48ms` (`RSS=11.0MB`) | **26.3× faster** |
| **F**: 22 blocking `chan_recv` + 22 producers (same pool) | **Permanent deadlock** | **`2ms` PASS** (zero deadlock) | **Deadlock eliminated** |
| **E**: `c50k` hot-path 3-run median (no blocking) | `8.22ms` (`min 8.13ms`, `6.08M tasks/s`) | `8.41ms` (`min 8.06ms`, `5.94M tasks/s`) | **Zero hot-path regression** |

### Real Protocol Bugs Exposed & Formally Proved via `taut modelcheck`
- The initial PoC v1 exposed two classic scheduler bugs under stress testing (Scenario C P99 `58.3ms` starvation when preempted hogs re-entered the local `P->ring`, and blocking-channel self-deadlock without `detach M`), and raised the P/M ring-ownership safety obligation across `SYSCALL`/`HANDOFF` CAS transitions.
- Modeled all three protocols directly in Taut L2 (`examples/protocols/mn_scheduler_protocol.taut`, **7/7 `taut modelcheck` PASS**):
  1. `PmHandoffState`: exhaustively proves exclusive `P->ring` ownership (`pm_handoff_safe`) + paired negative controls catching sysmon handoff overlap (`pm_handoff_fault_overlap_sysmon`) and dual-M ring races (`pm_handoff_fault_dual_m_ring_race`).
  2. `PreemptFairnessState`: proves Go `globrunqput` fairness (`preempt_globrunqput_fair_liveness`) + automatic Lasso counterexample catching local-ring starvation (`preempt_local_requeue_starvation_lasso`: `[WorkerPick, SysmonPreempt, HogPreemptYield]`).
  3. `ChannelDetachState`: proves blocking-channel progress under `detach M` (`channel_detach_m_deadlock_free`) + stutter counterexample catching same-pool channel deadlock (`channel_without_detach_m_deadlocks`).

### Phased Rollout Notes
- **Phase 1 (`#161`)**: Landed `examples/protocols/mn_scheduler_protocol.taut` (7/7), full cross-OS C11 `TautP`/`TautM` decoupling + `sysmon` + Netpoller/Timer/50ms fd watchdog + bounded `AsyncBlockingPool` + blocking guards (`taut_chan_*`, `taut_net_*`, `taut_http.c`), 12 new `StdIntrinsic` builtins, `std.sync.sched` & `std.net.async_net` APIs, TSAN/ASAN runtime tests, and JIT + LLVM AOT `-O2` E2E integration tests (8/8 CI green across Ubuntu, macOS, Windows MSVC).
- **Phase 2 (`#162`, `D-18`)**: Added compiler-emitted two-level stackless `async fn` loop back-edge preemption (`AsyncCfgTerm::PreemptBackEdge` + unlifted loop latches) in both LLVM AOT and Cranelift JIT, 64-poll Coop Poll Budget on `TautM` (`in_async_task`), zero-bloat single-threaded `async fn` AOT isolation, pure-`.taut` CPU-hog & Coop Poll Budget E2E tests (`live_objects == 0`), and locked `D-18` in `docs/DECISIONS.md`.
- **Boundary Polish**: Unified `taut_async_block_on` with the M:N Netpoller/BlockingPool (8-step inline fast-path -> `taut_sched_block_on_pending_async`, 1ms paced backoff in ST non-sync native builds), upgraded `taut_sched_join` to 16-shard Dekker `SEQ_CST` condvar parking (0 extra bytes on 64B `TautTask`, 0% CPU wait, continuous 2ms active `detach M`), unified `AsyncScope.spawn_async` / `run_all_parallel` / `spawn_async_int` onto the unified M:N scheduler (zero per-task reactor fds), completed active blocking guards (`trylock` fast-path on `taut_mutex_lock`, `taut_thread_join`/`sleep`, blocking `taut_net_*` accept/recv/recvfrom, `taut_os.c` subprocess waits), and verified zero-wrapper direct native C ABI calls (`extern "C" fn llabs`) in LLVM IR. Live boundary testing also caught and fixed three pre-existing compiler/JIT bugs: `block_on(Future[T])` missing `Future[T] -> T` unwrapping across `taut-verify`/JIT/AOT, `async_cfg.rs::infer_ty` missing `__call_closure(f)` return-type inference for RC `Future` locals inside `async fn`, and `tn_sched_run_task` needing `t->jit_ctx` re-capture across JIT async suspends.

---

## 2026-12-09 · Kova Host-Readiness Spike Feedback Rollout (`D-19`–`D-21`, PRs #164–#166)

### Context & Real-World Findings
Real-world compiler engineering probes (Kova Phase 0.5 Host Readiness Spikes 1–4 on Apple Silicon) surfaced 7 concrete high-leverage items across codegen/FFI (P0), verification/CLI ergonomics (P1), and formal bitfield/linear-resource ergonomics (P2):
1. **P0 (`#164`, `D-19`)**:
   - Eliminated temporary `taut_rc_alloc`/`taut_rc_dec` on OOP `List[Pod].push(PodLit)` and introduced compact natural-alignment narrow-scalar layout (`TAG_FLAT_POD_LIST = 21`, cutting `4 × Int32` from 32B/elem `[4 x i64]` to 16B/elem).
   - Isolated internal `taut_*` runtime and `taut_fn_*` symbols under `--lib shared` (exporting only `@ffi.export`) and added `--lib static --no-runtime` for conflict-free co-linking of multiple Taut static libraries.
   - Added H10-compliant lexical-scoped zero-copy slice views in `std/ffi/ffi.taut` (`with_bytes_slice`, `with_text_cstr`, typed `with_list_*_slice`) with static `E0808` pointer-escape rejection and JIT/AOT stride parity.
   - Ubuntu 2-core CI also surfaced a genuine edge case in `crates/taut-rt-src/c/taut_sync.c`: inline async execution inside `sched.join` (`m == NULL`) now binds via `tn_sched_get_or_claim_m()` so the 64-poll Coop Poll Budget enforces uniformly on main/helper threads too.
2. **P1 (`#165`, `D-20`)**:
   - Implemented cross-program persistent `std/` disk proof memoization (`fn_v14`, canonical per-`pkg_id` `std/...` file-set keys, `file_id`-agnostic AST/signature hashing, full `span.file_id` re-anchoring) plus quiet default `taut check` folding (`(+ N std/ proof(s) verified; pass --verbose-std to list)`).
   - Added universal `-h`/`--help` across all 22 CLI subcommands + `taut help <subcommand>`, extended L0 post-loop `len(xs) == n` & straight-line length inference to OOP `xs.push(...)` (`while` & `for i in 0..n`) with dual-verified `FarkasUnsat` kernel auditing, and added fail-closed `taut.toml` `min_taut_version` / `taut_version` SemVer locking.
3. **P2 (`D-21`)**:
   - Added a sound `(must_ones, possible_ones)` known-bits abstract domain in `L0Env` (with bounded non-recursive pure bitwise helper expansion) discharging AArch64 bitfield non-overlap `(lhs & rhs) == 0`, tight bit-OR bounds, and zero-truncation `as UInt32` narrowing in `L0Fast` with genuine `KernelRule::BvBoundsUnsat` certificates (3-way Rust + Python + Taut kernel parity, adding `a_mask`/`b_mask` and `KernelBvOp::Shl`).
   - Completed `linear record` + `inout self` ergonomics across both the AST linear checker and MIR CFG auditor (`crates/taut-mir/src/cfg_audit.rs`), preserving liveness across `inout self` / `inout` / `@mem.borrow` calls and loops while rejecting forgotten `seal()`, post-seal mutation/calls, double-seal, and loop-body consumption with `E0821`.

---

## 2026-12-09 · v0.4.0 Completeness Closure, Round 3 Feedback & 6-Backend GPU / Wasm Direct Expansion (PRs #167–#172, `D-20`–`D-22`)

### Roadmap Waves Shipped (Zero Kova Hooks — Deferred Until Kova v1)
1. **Wave 1 (`#167`)**: Added `taut cache warmup-std`, `--profile-compile` phase timings, and `D-19`–`D-21` completeness matrix rows + live probes (`217` open items, `0 GAP`).
2. **Round 3 User Feedback (`#168`)**:
   - L0 push-only loop `len(xs) >= l0` lower bound preservation (`E0430` `NonZero` without redundant guards);
   - Multi-file package file-private `fn`/`const` scoping (`E0202`);
   - Multi-file positional `taut check a.taut b.taut` support and Unix `SIGPIPE` / `BrokenPipe` clean exit.
3. **Wave 2 (`#169`, `-42 PARTIALs`: `217 -> 175`)**:
   - Closed `AST Verify` (`97.3% -> 98.6%`), `MIR Lower` (`83.0% -> 87.1%`), `MIR M5 Verify` (`77.0% -> 87.1%`, adding `Impl` methods + `Self` substitution + field type-alias refinements + Floyd-Hoare inductive `While`/`For` loops + float casts), and `LLVM TV` (`76.3% -> 90.1%`, 64 KiB handle stride, unboxed `{ i1, i64 }` `Option`, shared heap across branches/callees).
4. **Wave 3 (`#170`)**:
   - Added 3-way lockstep `KernelBvOp::Sext` (Rust + Python + pure-Taut reference kernel), L0Fast bitfield pack/unpack invertibility with mutation invalidation, signed-immediate `(x << s) >> s` roundtrip certification, IEEE-754 finite float interval order-key certification, 14 expanded zero-solver Alethe 2.0 replay rules, composite bitfield/`linear record` `inout self` `--deep` differential fuzz flavors, and `async_mn_scheduler × linear record inout self` zero-leak E2E.
5. **Wave 4 (`#171`, `-65 PARTIALs`: `175 -> 110`, `D-22`)**:
   - **GPU 6-Backend 100% FULL (`0` open GPU items)**: Added exact 2-byte packed `BFloat16` WGSL storage/atomic CAS/packed `@gpu.struct` + zero-extension IEEE-754 RNE helpers (`naga`-validated), WGSL & SPIR-V `@gpu.graph` Horizontal/Vertical SRAM Tile Fusion (`emit_tensor_graph_wgsl` & `emit_tensor_graph_spirv_glsl`), SPIR-V AST fusion & subgroup arithmetic (`GL_KHR_shader_subgroup_arithmetic`), and Apple M4 Max Metal `dense_stages.py --metal` verification.
   - **Wasm Direct (`58.8% -> 93.0% FULL`, `106/114`)**: Decomposed `wasm_general` into `{mod,runtime,emitter,tests}.rs` with Section 6 mutable `$heap_ptr` bump allocator (auto `memory.grow`), Section 11 interned `Text`, full ADTs/Match (all 11 patterns)/`For`/`Defer`/`Mutate`/`?`/`as?`/`inout`/IEEE-754 RNE `Float16`/`BFloat16` verified live in Node V8.
6. **Wave 5 (`#172`, `v0.4.0` Release)**:
   - Expanded self-hosted Stage-3 MIR verifier (`examples/bootstrap/stage3/verified_core_mir.taut`) with `linear record` `inout self` mutation (`UnsealedHandle::adjust`) and known-bits disjoint bitfield pack + `KernelBvOp::Sext` signed-immediate roundtrip chokepoints, preserving bit-exact `SHA-256(Stage3) == SHA-256(Stage4)` fixed point.
   - Updated authoritative `docs/DECISIONS.md` (`D-20`–`D-22`), synced `site/`, rebuilt local toolchain & VS Code extension, and tagged official `v0.4.0`.

### Real Compiler Soundness Bugs Caught & Fixed Along the Way
1. **MIR `__mir_assert` assumption ordering** (`mir_verify_ext.rs`, `m4_m5.rs`): proved `__mir_assert` and loop entry invariants *before* assuming them into SMT context (preventing circular self-proofs).
2. **MIR M5 record field alias refinements** (`m4_m5.rs`): `assume_record_invariants` & `collect_record_obligations` now enforce field type-alias refinements (caught by `apps/taut-forge` `Duration.as_nanos`).
3. **Signed `Shl`/`Shr` SMT bitvector encoding** (`taut-prove/src/smt/encode.rs`): fixed two's-complement signed 64-bit `Shl`/`Shr` encoding for negative signed immediates (`(imm << 52) >> 52`).
4. **Stage-3 `UnsealedHandle.seal` overflow trap** (`verified_core_mir.taut`): rewrote `a + b == target_sum` to overflow-free `self.a <= self.target_sum && self.target_sum - self.a == self.b`.
5. **Narrow integer `as?` silent truncation** (`taut-verify/src/checker/contracts.rs`, `taut-lower/src/lower_interfaces/exprs_generics.rs`): `eval_refinement_cast` and `lower_fallible_refinement_check` now enforce narrow primitive bounds (`UInt8`/`Int16`/`UInt32`/`UInt64`) before eliding runtime checks or returning `Ok(...)` (caught live by Node V8 Wasm test on `300 as? UInt8`).

---

## 2026-12-09 (Part 4): Iteration Velocity, CI Stratification & Architectural Modularity (`D-23`, PRs #174–#177)

### Problem Diagnosis (Measured Before Refactoring)
- Single-PR CI wall-clock time had grown to **8–12 minutes** even on doc/version-only PRs (PR #173: `macos-15` 471s, `rust-tests-linux` 339s, `ecosystem-apps-and-site-linux` 138s, zero path filtering).
- Three mega integration test monoliths (`verifier_suite.rs` 13,451 LOC, `llvm_aot_suite.rs` 13,154 LOC, `evolve_suite.rs` 8,102 LOC) and three >3,250-LOC compiler monoliths (`m4_m5.rs` 3,854, `jit/compile.rs` 3,788, `smt/encode.rs` 3,294) slowed navigation, compilation, and maintenance.
- `ExprKind::` matching had spread to 6,525 sites across 11 crates (including 48 in `taut-cli`), and two protocol model-checking tests (`barrier_and_effect_budget` 136.6s and `ghost_field_ever_settled` 130.4s in CI) dominated >60% of `cargo test --workspace` runtime because `taut-mir` ran unoptimized (`opt-level = 0`) in test builds.
- `v0.5.0` multi-platform release workflow also exposed two 32-bit C runtime build gaps (`i686`/`armv7` Linux cross-compile missing foreign `curl/curl.h`, and `i686-pc-windows-msvc` missing x64-only 64-bit intrinsics).

### Executed Changes & Measured Before/After Impact
1. **Wave A (`#174` — Tiered CI, `cargo-nextest`, `taut-mir` dev-opt, LSP URI isolation & 32-bit runtime fixes)**:
   - `Cargo Workspace & Doc Tests (ubuntu-latest)`: **339s -> 213s (-37%)** via parallel `cargo-nextest` + `[profile.dev.package.taut-mir] opt-level = 2` (`barrier_and_effect_budget`: **38.0s -> 11.4s**, **3.33× faster**; `ghost_field_ever_settled`: **10.65s**).
   - `macOS Metal, Runtime & Native Apps (macos-15)`: **471s -> 268s (-43%)** via de-duplication & conditional Homebrew installs.
   - `Ecosystem, Pure-Taut AI, Polyglot, LSP & Site (ubuntu-latest)` on core compiler PRs: **138s -> 42s (3.3× faster)** via `verify_site_and_examples.py --fast` + gating flagship apps & WASM rebuilds to `apps_and_demo` PRs / `main` / nightly `schedule`.
   - Fixed 18 virtual `file:///tmp/...` LSP unit test URIs (`file:///taut-virtual-lsp/...`) that raced with parallel `cargo-nextest` temp files (19 LSP unit tests pass in **0.63s**).
   - Fixed 32-bit `i686`/`armv7` Linux (`TAUT_HTTP_NO_LIBCURL` target probe + `popen` fallback) and `i686-pc-windows-msvc` (`_M_IX86` bitops & atomic CAS fallbacks).
2. **Wave B (`#175` — Modularize 34.7k-LOC Mega Test Suites)**:
   - Split `verifier_suite.rs` (13,451 LOC -> 6 files), `llvm_aot_suite.rs` (13,154 LOC -> 7 files), and `evolve_suite.rs` (8,102 LOC -> 5 files) with zero dropped tests (272/272) and zero warnings; local `verifier_suite` dropped **17.6s -> 5.05s (3.5× faster)**.
3. **Wave C (`#176` — Single-Source MIR→LLVM Expansion, Shared AST Helpers & Monolith Splits)**:
   - Expanded `taut-llvm/src/llvm_aot/mir_lower.rs` to lower `for` integer range loops, `mutate`, scalar `inout` parameters & nested `call_inout_writebacks`, and scalar `Option`/`Result` enums directly from `MirFunction`.
   - Centralized `expr_brief`, `infer_expr_display_type`, and `collect_call_sites_{expr,block}` in `crates/taut-syntax/src/ast_helpers.rs` (`taut-cli` `ExprKind::` matches **48 -> 2**, **-96%**).
   - Decomposed `m4_m5.rs` (3,854 -> 4 files), `jit/compile.rs` (3,788 -> 3 files), and `smt/encode.rs` (3,294 -> 3 files); largest `.rs` file across the entire 305k-LOC workspace is now **3,223 LOC** (down from 13,451 LOC).
4. **Wave D (`#177` — `D-23` Governance & Permanent `H15` Ratchets)**:
   - Added `H15` in `scripts/audit_hygiene.py` enforcing `<= 3,500 LOC` per `.rs` file under `crates/` and `<= 5` `ExprKind::` matches in `crates/taut-cli/src/`, and recorded finalized normative architecture rules in `docs/DECISIONS.md` (`D-23`).

---

## 2026-12-11 · Native Typed MIR, Unified MIR Perceus, MIR↔KIR TV, 14-Theorem Lean 4 Metatheory & Pure-Taut Runtime Phase 6 (`D-43`)

### Engineering Root-Cause Findings Driving `D-43`
1. **Why `UInt64` wrapping/index bugs slipped into Kova (`wide-arithmetic` 103/109)**:
   - `taut-mir` previously erased `Int8..UInt64` to `MirType::Int` and relied on 4 ad-hoc side tables (`val_int_specs`, `local_int_specs`, `record_field_int_specs`, `fn_ret_int_specs`). Any expression path that forgot to mirror an entry silently degraded `UInt64` `>>` / `<` / `/` into signed `Shr`/`Lt`/`Div`.
   - **Fix**: First-class native scalar `MirType` variants (`UInt64`, `Int8..UInt32`, `Float32`, etc.) + fail-closed `verify_mir_fn` rejection of signed ops on `UInt64` operands eliminates the entire bug class by construction.
2. **Why `wasmvm` Kova `bench-p3` leaked memory on 20k–100k streaming HTTP requests (1.93 GB RSS)**:
   - Four interacting gaps were uncovered via direct KIR inspection of `@taut_main` and `@taut_fn___m__WasiWorldState__handle_http_echo`:
     1. Kova's ad-hoc `reclaim.rs` only handled depth-1 records, missing nested `HttpRequest/HttpResponse -> AsyncByteStream -> Bytes` (depth 2).
     2. `validate.rs` counted `enum_non_ret_loads == 1` globally across mutually exclusive `match Ok(resp) / Err(e)` arms (`count == 2`), marking `HttpResponse` permanently shared (`hdr = 2`) instead of a moving unwrap.
     3. `compute_fresh_enum_return_fns` missed `MirInst::MethodCall` returns.
     4. `taut_mir::perceus` conservatively treated all non-borrowed `BlockParam`s as `unsafe_store_locals`, causing `?`-unwrapped `let chunk = req.body.read_chunk(16384)?` (`Bytes`) to be SSA-promoted and never dropped.
   - **Measured Result on Read-Only `wasmvm` (`cmd/wasmvm`, Kova `-O3`, 809 fns, 9,273 proofs)**:
     * `bench-p3 --payload-bytes 65536 --requests 20000`: Peak RSS dropped **1,929.9 MB → 83.7 MB (-23.0×)**; throughput jumped **123,193 → 200,195 req/s (+62.5%)** (`8,117 → 4,995 ns/req`).
     * `bench-p3 --payload-bytes 65536 --requests 100000` (6.55 GB streamed): Peak RSS stayed flat at **93.8 MB** at **200,522 req/s** (**13.1 GB/s**).
     * `core/memory-load-store` interpreter: **28.4 ns/iter** (1.66× faster than LLVM `-O2` 47.3 ns/iter).
3. **Pure-Taut Runtime Phase 6 C11 Reduction**:
   - Migrated +67 runtime C-ABI exports (`193 → 260` total: 204 target-neutral Core ABI + 56 × 3-OS PAL), including **54/56 functions (92.9% of LOC)** of `taut_simd_rt.c`, `taut_rc_alloc`/`taut_rc_alloc_overflow`, `taut_parse_float`/`taut_parse_f32`, `taut_atomic_mem_fence`, zero-heap `taut_rt_print_{int,bool}*`, `taut_time_unix_secs`, `taut_sys_fs_errno_kind`, and `taut_sys_read_line`/`taut_sys_is_eof`.
   - Active native C11 LOC in `crates/taut-rt-src/c/` dropped by **-808 LOC** (`8,711 → 7,943` active C11; `3,112` C11 LOC now guarded/replaced by `5,428` LOC of formally verified Pure-Taut in `packages/taut-rt/`).
   - Verified via `scripts/audit_rt_pal.py`: 12/12 OS×Arch `.o` compiles, ASan+UBSan+TSan `live=0`, parity runtime latency (`0.95×–1.05×`), and `1.01×` binary size.
4. **Formal Verification Coverage Expansion**:
   - `taut-kova` MIR ↔ KIR `QF_BV`/`QF_FPBV` TV (`--validate-lowering`): proves 5 core + unbounded-loop functions and catches 5/5 injected semantic bugs with concrete Z3 counterexamples.
   - `taut-llvm` invariant-guarded unbounded loop cutpoint TV: verifies base + inductive step in `QF_BV` and proves `sdiv i, 2 == lshr i, 1` under `invariant i >= 0` while rejecting `lshr i, 2`.
   - `CoreTautSoundness.lean`: expanded to **14/14** live machine-checked Lean 4.36.0 metatheorems (`0 sorryAx`, `0` custom axioms).
   - `five_way_differential_fuzz.rs`: deterministic 5-way oracle parity (MIR ↔ Cranelift JIT ↔ LLVM AOT `-O2` ↔ Kova `-O2` + `--validate-lowering` ↔ Wasm32 V8).

---

## 2026-12-11 · Formally Verified Pure-Taut Runtime Core & C11 Runtime Reduction Phases 7–8 (`D-44`)

### Engineering Outcomes & Measured Evidence
1. **Formal Verification Coverage of the Runtime Itself**:
   - Expanded `packages/taut-rt-core/protocols.taut` from 24 → **36** `@mem.no_heap @verify.checkfree @ffi.export` zero-trap kernels and 1 → **4** exhaustive `@verify.model_check` runtime protocols (`PmState`, `ChanState`, `WeakState`, `FipState`).
   - Built `packages/taut-rt/core/verified_math.taut`: 39 pure runtime math/index/growth/bit-packing functions with **0 `unsafe` blocks** and **60/60 live Lean 4.36.0 machine-checked theorems** (`0 sorryAx`, `0` custom axioms) — enforced permanently by `Gate 2c` in `scripts/audit_lean4_soundness.py` (total live Lean 4 theorems: `14 + 49 + 26 + 60 + 15 = 164`).
   - During verification of `packages/taut-rt/sync/chan_core.taut`, Taut's L1 Z3 verifier caught a real signed-wraparound precondition bug in `rt_chan_select_n_timeout` (`rr = -1 => start = -1` violating `0 <= start < n`), demonstrating direct bug prevention in production runtime code.
2. **Modular Optional Sync IR Architecture (`taut_rt_sync_abi.ll`)**:
   - Placing Mutex/Channel/Select/Condvar/Futex/AsyncBlockingPool (29 exports) in a dedicated `RT_SYNC_ABI_LLVM_IR_SRC` module linked only when `uses_sync == true` avoided pulling threading symbols or binary bloat into single-threaded scalar binaries.
   - Kept arch-dependent `struct stat`, `struct dirent`, and `O_DIRECTORY`/`O_NOFOLLOW` flags in thin C11 shims in `taut_os.c`, while migrating all 14 arch-invariant POSIX `*at`/fd syscalls directly onto OS libc/UCRT in `packages/taut-rt/pal_{darwin,linux,windows}.taut`.
3. **Measured C11 Reduction & Performance/Sanitizer Parity**:
   - Hand-written active hosted AOT C11 dropped from **5,471 → 3,779 LOC** (**-1,692 LOC / -30.9%**).
   - `scripts/audit_rt_pal.py`: `3 OS x 70 PAL + 219 Core ABI + 29 Sync ABI = 318` C-ABI exports (`+ 36` `rt_core` = **354 total**), `18/18` cross-arch `.o` compiles, ASan+UBSan+TSan `live=0`, runtime latency **`7.75ms vs 7.72ms (1.00×)`**, binary size **`55,976B vs 54,816B (1.02×)`**.
   - `scripts/audit_rt_core_bootstrap.py`: `36/36` verified kernels, `460,400` differential checks vs C11, `0` residual calls after `llvm-link + opt -O2`, F16 microbenchmark **`2.25ms vs 4.73ms (2.10× faster)`**.

---

## 2026-12-11 · Kova P0/P1 & Cross-Platform Alignment, AST-Sprawl & `H15 <= 2,250`, Compiler-Native Houdini & Parallel LLVM Cold/Edit-1L Acceleration (`D-45`)

### Engineering Outcomes & Measured Evidence
1. **`taut-kova` P0/P1 Lowering & Cross-Platform Alignment**:
   - Implemented KBC opcodes `OP_UITOFP(85)`, `OP_FPTOUI(86)`, `OP_BITCAST(87)`, 6 inline `align 1` `Bytes.{read,write}_u{16,32,64}_le` KIR microkernels, and native KIR `bitcast`/`uitofp` lowering for `f64`/`f32_{to,from}_bits` and `u64_to_f{32,64}`.
   - Implemented P1 loop-body reclamation for 0-COW-field flat heap records (`@__kova_drop_flat_shell`), non-escaping fresh `Option`/`Result` locals (with fail-closed `enum_local_live_copy_escapes` UAF guard), 16-byte `[0, tag]` `.rodata` enum singletons, and stack-promoted `AllocEnum`/`AllocTuple` (`hdr = 5`).
   - Added `aarch64-windows` target, Linux `-ldl`/`-fPIC`, Windows `-Wl,/OPT:REF`, and cross-OS bridge unit tests (`16/16` `taut-kova --lib`, `17/17` `kova_requirements_e2e`, `5-way differential fuzz` PASS).
2. **AST-Sprawl Consolidation & `H15` Ratchet (`2,400 → 2,250` LOC)**:
   - Deduplicated 555 LOC of AST walkers from `taut-llvm/src/llvm_aot/{analysis,analysis_pod}.rs` into `crates/taut-syntax/src/ast_helpers.rs`, dropping `taut-llvm/src` `ExprKind::` `756 → 595` and `Stmt::` `256 → 196`.
   - Split all 18 workspace `.rs` files exceeding `2,250` LOC into cohesive submodules (largest workspace `.rs` file is now `2,245` LOC) and tightened `H15` permanently in `scripts/audit_hygiene.py`.
3. **Compiler-Native Houdini Inductive Loop-Invariant Synthesis & Official SV-COMP**:
   - Built sound Flanagan–Leino greatest-fixpoint Houdini engine directly inside `crates/taut-verify/src/checker/helpers_loops_houdini.rs` (zero user annotations needed for linear/octagonal/affine scalar loops; strict fail-closed on non-convergence or circular assertions).
   - **Bonus Production Win**: Houdini automatically proved an extra `sub nsw` no-signed-overflow subtraction in Taut's own production runtime `taut_rt_core_abi.ll` (`taut_float_to_text`), verified zero-drift by `audit_rt_pal.py`.
   - **Official SV-COMP (`sosy-lab/sv-benchmarks`, 29 Apache-2.0/BSD dirs, 2,027 `.yml` tasks, 2,434 obligations)**: jumped from `197` decided (`CT=57`, `CF=140`, Score `+254`) → **`256` decided (`CT=104`, `CF=152`, Score `+360`, +41.7%)** with **`WrongTrue=0`, `WrongFalse=0`, Precision `100.00%`** in `73.1s`.
   - All formal soundness gates passed 100%: `eval_formal_benchmarks` **253/253 (100.0%)**, `audit_mariposa_stability` **103/103 (515 perturbed runs, 0 unstable)**, `fuzz_verify_soundness` **40/40 + 20/20 faults killed (`WrongTrue=0`)**, `audit_lean4_soundness` **164/164 live Lean 4.36.0 theorems (`0 sorryAx`, `0` custom axioms)**.
4. **LLVM Cold-Compile & Edit-1L Latency Breakthrough**:
   - Root cause profiled: `driver.rs` previously ran a 3-process `clang -O3 -flto=thin` macOS ThinLTO probe (~175 ms) unconditionally on every `-O0`/`-O2` build, and compiled the monolithic 709 KB `taut_rt_core_abi.ll` (including 123 KB unused SIMD) serially.
   - Partitioned `taut_rt_core_abi.ll` in `rt_parallel.rs` into 4 parallel chunks (`core_a..d`) + optional 5th `core_simd` (omitted on non-SIMD builds), gated and disk-cached `host_supports_thin_lto` behind `wants_thin_lto`, and added single-invocation `clang` direct-link for warm-RT 1-unit Edit-1L builds.
   - **Measured Latency (Darwin arm64, 3–5 trials median)**:
     * Single-pkg stdlib app LLVM `-O2`: warm-check cold AOT **`969.7 ms → 257.9 ms (-73.4%, 3.76× faster)`**; Edit-1L **`294.2 ms → 154.7 ms (-47.4%, 1.90× faster)`** (`-O0` cold `174.0 ms`, Edit-1L `152.3 ms`; `-O3` cold `386.0 ms`, Edit-1L `192.3 ms`).
     * Multi-pkg stdlib app (`std.encoding.json` + `std.collections.Map`) LLVM `-O2`: warm-check cold AOT **`383.9 ms`** (`-O0` `302.8 ms`, `-O3` `531.9 ms`).
     * `fib` LLVM build: `-O0` cold **`160.8 ms`**, Edit-1L **`146.4 ms`**; `-O2` cold **`163.9 ms`**, Edit-1L **`146.2 ms`**.
     * `audit_rt_pal.py`: **18/18** cross-arch `.o`, ASan+UBSan+TSan `live=0`, runtime latency **`8.44 ms vs 8.46 ms (1.00×)`**, binary size **`56,184 B vs 54,816 B (1.02×)`**.

---

## 2026-12-13 · Empirical Systems & Verification Study (`D-53`, PR #239)

### Study Context & Archived Reports
Archived in [`docs/research/2026-12-13-taut-verification-study/`](research/2026-12-13-taut-verification-study/) (`taut-study.zh.md`, `cross-language.zh.md`, `taut-vs-lean.zh.md`; baseline `ad1b6cfb` / Taut `0.6.1`).

### Key Engineering Conclusions & Design Rationale
1. **Taut vs Lean 4 Collaboration Boundary**:
   - Taut retains hot-path systems execution, resource/ownership protocols, and sub-second local contract checks directly on production code; Lean 4 complements Taut for deep induction, IR transformation equivalence, semantic preservation metatheorems, and independent kernel replay.
   - Standalone duplicate Lean models silently drift from production code (e.g., Kova's `ir_clamp_u16` audit body vs production definition); production audits must bind directly to the compiled Taut definition via single-source `@verify.lean` obligations or prove explicit equivalence.
2. **Dual-Track Cross-Language Verification**:
   - Post-optimization IR checking (`Clang -O1` erasing signed-overflow UB branches) cannot recover discarded source obligations (`Beh(S) ⊆ Beh(M)` requires pre-optimization source obligations, target layout, and overflow flags; otherwise receipts must declare IR-level scope only).
   - Source-language frontends (Anvil C / Plumb Go) and shared IR validators (Kova KIR / LLVM TV) advance in parallel while sharing one replayable receipt and counterexample format.
3. **Proof-vs-Test Responsibility Split**:
   - Specification coverage matters more than proof volume: on 6 AArch64 encoders × 122 single-fault mutations, original 5-clause contracts admitted 70/122 mutations while 8 strengthened constraints drove admitted mutations to `0/122`.
   - Unit/integration/differential tests remain mandatory for independent specification oracles (e.g., `llvm-mc` instruction vectors), cross-backend ABI/resource lifecycle paths (`live=0`, ASan/UBSan), and non-functional budgets (latency, peak RSS); formal proofs replace exhaustive pure-domain permutation tests only once domain, semantics, and error paths are covered.
4. **Tiered Receipt Transparency & Everyday Ergonomics**:
   - Verification receipts must separate `Proved-Lean4`, `Proved-Z3/L0`, `Unknown`, `Skipped`, and `Refuted` outcomes plus explicit `trust_boundaries` per function and module, never conflating or summing heterogeneous layers.
   - Reducing specification boilerplate (76.7% of sampled `ensures` across 5 repos were bit-extraction equalities) must come from reliable pure-predicate unfolding, refinement types, and span-preserving comptime templates rather than adding new verification keywords (`D-01`).

---

## 2026-12-13 · Systems Ergonomics & Type Safety Wave 1 (`D-54`, `D-55`, `D-56`)

### Problem Statement & Ecosystem Feedback
Building large pure-Taut compilers and runtimes (`kova`, `anvil`, `plumb`, `spindle`, `wasmvm`, `packages/taut-rt`) surfaced three recurring low-level friction points:
1. **Primitive & raw-pointer confusion**: Compilers pass dozens of integer IDs (`BlockId`, `VReg`, `InstrId`) and opaque runtime pointers (`PyObjPtr`, `GoMutexPtr`, `GoRWMutexPtr`). Transparent `type` aliases did not catch argument swaps, while single-field `record` wrappers risked boxing overhead or missed Kova's 4-byte flat scalar list packing (`List[Int32]`).
2. **Heap allocations for constant C-ABI strings & byte signatures**: Calling C/OS APIs (`getenv`, `dlsym`, `dlopen`, magic-header checks) with `Text` allocated or copied NUL-terminated buffers, incompatible with `@mem.no_heap`, `--no-runtime`, and `static var` tables.
3. **Hand-maintained ABI struct offsets**: Runtimes (`spindle`, `plumb`, `taut-rt`) hardcoded byte offsets (`OFF_OB_TYPE = 8`) by hand, risking silent drift across LP64 vs Win64 LLP64 or after struct field edits.

### Design Trade-Offs & Chosen Solutions
1. **`D-54` (`@distinct pub type` with 0 Implicit Inheritance + Explicit `@derive`)**:
   - *Rejected alternative*: Implicitly inheriting all arithmetic operators from `Base` (like Nim `distinct` with `borrow` or automatic propagation) allows invalid operations such as `UserId + UserId` or `Aligned8 + 1` to silently compile, and breaks `where` invariants on `Odd + Odd` or `Positive - Positive`.
   - *Chosen design*: Zero implicit inheritance by default, explicit `.from(x)` / `.raw()` boundary (preserving `where` refinement facts on `.raw()` so `blocks[bb.raw()]` elides bounds checks), and opt-in `@derive(Eq, Ord, Hash, Display, Json, Add, Sub)` where `Add`/`Sub` require automatic L0/L1 universal proof of `P(a) ∧ P(b) => P(a op b)`. Erasing `@distinct` in `taut-lower` Pass 4.4 (after method flattening & monomorphization) guarantees identical codegen to `Base` across all 5 backends, including 4B Kova flat `List[BlockId]` packing and `static var` / `@ffi.export` / `@mem.no_cow` compatibility.
2. **`D-55` (Static `.rodata` `c"..."` & `b"..."` Literals)**:
   - *Architectural choice*: Lowering `b"..."` (`Span[UInt8]`) to `RecordLit(Span { ptr: CStr(rodata), len: N })` inside `taut-lower` keeps every downstream backend (`taut-mir`, `taut-kova`, `taut-llvm`, `taut-codegen`, `taut-wasm`) handling only `ExprKind::CStr(Vec<u8>)`, avoiding AST sprawl (`H15`) while seeding exact static `len` in `taut-verify` for L0 bounds-check elision.
3. **`D-56` (`comptime size_of[T]()` / `offset_of[T, field]()` / `align_of[T]()`)**:
   - Extending `parse_primary_comptime` to accept `comptime <postfix_expr>` and supporting two-type-arg `offset_of[T, field]()` alongside `offset_of[T]("field")` matches ergonomic inline `pub const` usage without adding new lexer keywords (`D-01`), while `LayoutEngine::from_program_for_target` ensures LP64 (`CLong = 8`), Win64 LLP64 (`CLong = 4`), and 32-bit pointer-width accuracy across verifier, comptime, backends, and `--export-lean4`.

---

## 2026-12-13 · Language & Formal Verification Wave 2 (`D-57`–`D-60`, PR #247)

### Problem Statement & Empirical Drivers
1. **Bitvector SMT `Unknown` gap**: Bit-packing contracts in Kova ISA encoders and Spindle `ObMeta` 64-bit object headers fell back to mixed `Int`/`int2bv` LIA queries, producing `Unknown` where pure `QF_BV` decides in ~1 ms with exact counterexamples.
2. **Duplicated ecosystem proof-pin scripts**: Five repositories (`kova`, `anvil`, `plumb`, `spindle`, `taut-kit`) maintained separate `tools/check_pins` and `tools/verify_lean4` scripts with subtle drift in hashing and axiom auditing.
3. **Systems hot-loop & hash-mixer boilerplate**: Counted loops mutating elements (`xs[i] = ...`) required manual `invariant` clauses for `@verify.checkfree`, hash mixers required `.wrapping_add`/`.wrapping_mul` noise at every operator under `--strict-overflow`, 2,085 bare `pub const OP_*` constants lacked type safety/exhaustive `switch` lowering, and constant lookup tables risked heap/stack construction overhead.

### Design Trade-Offs & Key Fixes Caught During Verification
1. **`D-57` (`QF_BV` Bitvector Dispatch) & `D-59` (`wrapping { ... }` Soundness)**:
   - *Soundness invariant*: L0 abstract interpretation and unbounded LIA MUST NOT evaluate `wrapping { ... }` as unbounded integers (which would unsoundly prove `wrapping { i64::MAX + 1 } > 0`). Wrapping arithmetic is widened in L0/LIA, solved bit-exactly in `QF_BV` and M5 MIR verifier (`mod 2^bits`), and lowered to `tautWrapAdd`/`tautWrapSub`/`tautWrapMul` in Lean 4.
   - *Debug stack safety*: Extracting `#[inline(never)] lower_for_stmt`, `lower_wrapping_block`, `try_lower_wrapping_binop`, and `try_lower_wrapping_assign` cut `LowerCtx::lower_block` from `98 KiB` down to `~12 KiB`, keeping deep AST workloads (`examples/web_app`, `@derive(Json)` Wasm32) comfortably inside Rust's default 2 MiB test thread stack.
2. **`D-58` (`@verify.pin` & `taut verify-proofs --pins`)**:
   - Standardizing canonical lexer-token SHA-256 pinning, relative Lean proof path resolution (`root_dir`, source dir, `--scan` paths), `#print axioms` allowlist auditing, and `D-53` non-conflating `--report-json` inside the compiler eliminates duplicated ad-hoc scripts across downstream repos.
3. **`D-60` (`@ffi.repr` Unit Enums, `.rodata` Lookup Tables & Bitfield Parity)**:
   - Forwarding `cur_call_ret_syms` across lossless widening integer casts (`op.tag() as Int`) lets `OP_COSTS[op.tag() as Int]` elide bounds checks in `@verify.checkfree` automatically (and increased Formal Eval `systems` L0Fast offload `81.8% -> 82.8%`, `253/253 100.0%`, `2,507` dual-kernel certs).
   - Preserving `.rodata` `Item::Const` tables through `taut-lower` Pass 3 ensures Kova KIR (`data @__kova_rodata_arr_*`), LLVM IR (`private unnamed_addr constant`), Cranelift JIT, and MIR all share zero-heap static lookup tables.
   - Moving Lean 4 definitional-equality `rfl` synthesis behind `omega` (Pattern 3d) preserved existing multi-file `omega` proofs while auto-proving `wrapping` and bitfield specifications with `0 sorry`.

---

## 2026-12-13 · Language Wave 3: `interface` -> `trait` & 64-Bit Freestanding Micro-OS Targets (`D-61`)

### Design Rationale
1. **Why `trait` (with explicit `dyn Trait`) instead of `interface`**:
   - Taut's abstraction mechanism already uses nominal `impl Trait for Type`, static generic bounds (`T: Trait`), associated types, supertraits, Liskov contracts, and explicit dynamic dispatch (`dyn Trait`), rather than Go-style structural interfaces. Renaming the keyword 1:1 from `interface` to `trait` keeps the exact 36 core hard keywords (`D-01`), aligns syntax directly with semantics, frees `interface` as a regular systems/networking identifier (`nic.interface`), and emits an explicit migration diagnostic when legacy `[pub] interface Name` appears at top-level item position.
2. **Why 64-bit freestanding targets (`riscv64-freestanding`, `aarch64-freestanding`, `x86_64-freestanding`) + `--lib obj --no-runtime` stdlib pruning**:
   - Building 64-bit micro-OS kernels (`taut-lang/keel`) requires ELF64 relocatable objects (`EM_RISCV`, `EM_AARCH64`, `EM_X86_64`, `-mno-red-zone` on x86_64) with zero undefined runtime/libc symbols. Pruning unreachable `std/` helpers during `--lib obj --no-runtime` in both `taut-llvm` and `taut-kova` allows kernels to import zero-heap stdlib modules (`std.mem`, `std.freestanding`) without pulling hosted `taut_rc_*`/`taut_sys_*` symbols into the emitted `.o`.

---

## 2026-12-14 · Standard Library Tiering, Frozen `api/` Liskov Gate & 3-Axis `taut.toml` Compatibility (`D-69`, `D-70`)

### Problem Statement & Ecosystem Drivers
As Taut moves toward `1.0` with a growing pure-Taut ecosystem (`kova`, `anvil`, `plumb`, `pivot`, `wasmvm`, `keel`, `p9ir`, `taut-kit`), two stability gaps needed a permanent mechanical solution:
1. **Unchecked `std/` API & formal-contract drift**: Breaking changes to a public signature, `pub` field visibility, `pure`/`@mem.no_heap` guarantee, or even a tightened `requires` / loosened `ensures` clause silently broke downstream callers' proofs without a CI compatibility gate.
2. **Coupled compiler/stdlib/semantics versioning**: A single `min_taut_version` floor could not distinguish between (a) the maximum `std/` API surface a package is allowed to depend on (`taut = "X.Y"`), (b) which newer compiler toolchain should be invoked automatically (`toolchain = "tautX.Y.Z"`), and (c) opt-in per-package behavioral switches (`[compat]`).

### Design Trade-Offs & Chosen Architecture
1. **Why Go-style `api/` snapshots + Z3 Liskov entailment (`D-70`) instead of pure textual diffing**:
   - Textual signature diffs catch renames and type changes, but cannot distinguish a backwards-compatible contract improvement (relaxing `requires x >= 0` -> `requires x >= -1` or strengthening `ensures result >= 0` -> `ensures result > 0`) from a breaking Liskov violation (tightening `requires` or weakening `ensures`).
   - Extracting canonical AST lines in `taut-pkg::api_spec` (zero regex, normalizing file-local `import ... as alias` prefixes) and pairing `taut-pkg::api_spec_check` with a live Z3 `SmtQuery` entailment oracle in `taut-cli` keeps `taut-pkg` strictly `[taut-syntax]`-only (zero reverse workspace edges) while giving `taut api check` exact semantic Liskov verification.
2. **Why `E0236` lives in `taut-pkg` via `prog.comptime_diagnostics`**:
   - Enforcing per-package `taut = "X.Y"` stdlib API ceilings right after `expand_program` in `taut-pkg` automatically covers `taut check`, `build`, `run`, `test`, and `lsp`, invalidates `.tautmeta` and verification caches automatically via `prog.comptime_diagnostics`, and preserves the strict crate DAG.
3. **Why bundled `~/.taut/toolchains/taut-<ver>/` pairs compiler + `std/` atomically**:
   - Like Go's `GOTOOLCHAIN`, switching to a newer compiler binary without switching `std/` causes subtle runtime/intrinsic skew. Re-executing with `TAUT_TOOLCHAIN_REEXEC=1` and binding `TAUT_STD_DIR` to the switched toolchain's bundled `share/taut/std/` keeps compiler, `std/`, and `api/` locked in lockstep while leaving `TAUT_TOOLCHAIN=local` as the zero-overhead default.
4. **Why `D-69` separates Tier-0 freestanding, Tier-1 frozen hosted `std/`, and Tier-2 `packages/*`**:
   - Freezing domain-specific AI/UI/Web/DB frameworks inside `std/` at `1.0` would either ossify fast-moving frameworks or force breaking `std/` changes. Tiering guarantees Tier-0 stays bare-metal safe (`keel`), Tier-1 stays backwards-compatible forever under `D-70`, and Tier-2 iterates independently in `packages/*`.

---

## 2026-12-14 · Automatic `where` Restoration (`D-65`), Multi-Dialect Assembler Architecture (`D-68`) & `@distinct`/Flat-POD Soundness Closure

### Engineering Rationale
1. **Why retire `mutate x { ... }` (`D-65`, `36 -> 35` hard keywords)**:
   - Milestone M1 already introduced automatic invariant restoration for `inout self` methods on invariant-bearing records, proving that the verifier's SSA tracking + escape chokepoints (`E0502`) can verify multi-field updates without manual `mutate` blocks. Extending `cur_unsealed_records` tracking uniformly to all `var`/`inout` records (with branch-exit speculative sealing, block-local scope-exit sealing, early-return sealing, and automatic MIR CFG multi-field escape windows) eliminated 110 boilerplate `mutate` blocks across `std/`, `packages/`, and `examples/` while preserving 100% fail-closed soundness on every red-team and meta-soundness escape test (`E0421`/`E0502`/`E0412`) and freeing `mutate` as a regular identifier (`36 -> 35` core hard keywords).
2. **Why separate `kova/mod_asm`, `p9ir`, and `p9ir/goabi/` (`D-68`) and retire `kova/mod_coro`**:
   - Keeping assembly parsing and direct object emission in `kova/mod_asm` gives every dialect (`gas`, `intel`/`nasm`/`masm`, `plan9`) direct access to Kova's verified ISA encoders and ELF/Mach-O/COFF validators with zero external assembler dependency. Isolating Go-specific runtime conventions in `p9ir/goabi/` keeps `p9ir`'s `AsmIR -> KIR SSA` semantic lifter and `QF_ABV` equivalence prover reusable across non-Go assembly while guaranteeing graceful fallback to `kova/mod_asm` for unlifted/privileged instructions. Meanwhile, stackless coroutine state-machine lowering belongs cleanly in frontend tooling (`taut-kit/coro_kit`) rather than Kova Ring-2 (`mod_coro`).
3. **Critical Compiler/Verifier Defects Closed Together (`DEF-87`–`DEF-99`)**:
   - `DEF-90`: Made Kova's `compute_borrowed_flat_loads` fail-closed across all instruction/terminator uses so packed narrow-field flat-POD records (`6×Int32 = 24B`) never alias unpacked 48B copy slots in `xs[i] = xs[j]`.
   - `DEF-96`: Preserved concrete pre-lowering types across `.raw()` erasure and restricted `@distinct` primitive operator overloading to explicit trait impls only, stopping inherent `impl A { fn add(...) }` from hijacking `self.raw() + d` into infinite recursion across all 4 backends.
   - `DEF-87/88/91/92/94/95/97/98/99`: Closed every remaining `@distinct` verifier friction point (method-callee substitution in `requires`/`where`, closure-capture type fact propagation, plain-record `@distinct` field escalation, Copy exclusivity `resolve_repr_type`, record `where` & `ensures result.field.raw()` SMT declarations, nominal `@distinct` refinement trust, and inline `T.from(callee(...))` ANF postcondition propagation).
   - `DEF-93`: Kept trailing `|` when wrapping long parenthesized bitwise-OR chains in `taut fmt` and tracked `paren_depth` inside call/macro parens in the parser.

---

## 2026-12-14 · Strict `match` Variant Typing (`DEF-123`), Nominal `@distinct` Sequence Indexing (`DEF-102`) & Verification/Runtime Hardening (`D-71`–`D-74`)

### Engineering Rationale
1. **Why tighten `Pattern::Variant` & built-in `@distinct` indexing (`D-71`, closing `DEF-123` & `DEF-102`)**:
   - Real-world dogfooding in Pivot M10 hit a runtime `SIGTRAP` when `match fs.read_dir(dir) { Ok(ents) => ..., Err(e) => ... }` passed `taut check` despite `read_dir` returning `List[Text]` rather than `Result`: `check_unresolved_const_or_variant_pat` only checked `Pattern::Variant { binding: None }`, completely skipping payload variants (`binding: Some(_)`) and `Pattern::VariantMulti`. Validating every variant pattern (recursively through nested patterns) against the resolved enum type closes this soundness hole with `E0205` while keeping wildcard `_` arms legal alongside `E0301` exhaustiveness (and leaving opt-in `@verify.strict_match` untouched).
   - Separately, `ExprKind::Index` resolved `@distinct` indices through `resolve_base_type` before checking integer type compatibility, allowing bare `@distinct` handles (`BlockId`, `UserId`) to index `List[T]`/`Bytes`/`[T; N]`/`Text` directly and bypassing nominal isolation (`D-54`). Rejecting bare `@distinct` indices on built-in sequences (`E0205`) while allowing `ops.Index` containers (`TypedList[K, V]`) ensures cross-ID indexing bugs are caught at compile time.
2. **Why retain `union` and formalize anti-theatre, strict-overflow `std/`, and zero-`.ll` PAL direction (`D-72`–`D-74`)**:
   - Keeping `union` in the 35-keyword set avoids churn for C-ABI FFI bindings while capability-theatre enforcement pairs `D-63` private fields with static `@linear` provenance checks and `@verify.gate` CFG dominance.
   - Making core `std/` zero-`E0412` under `--strict-overflow` (isolating intentional modular math in `wrapping {}`) removes the last barrier to `strict_overflow_enabled=true` user receipts by default, while retiring generated `.ll` blobs from Git, consolidating redundant Rust crates into Pure-Taut packages, isolating runtime symbols (`DEF-124`), and shrinking C11 to the minimal OS PAL boundary keep the repository auditable and self-hosted.

---

## 2026-12-14 · `D-72` Anti-Mint-and-Consume `@linear` (`E0823`) & `@verify.gate` / `@verify.requires_gate` CFG Dominance (`E0763`)

### Implementation Rationale
1. **Why pair `E0823` with `D-63` private fields**:
   - `D-63` stops cross-package capability forgery, while `E0823` closes same-package/same-function capability theatre (`let tok = AuthedCap { ... }; run_exec(tok)`) without false positives on legitimate RAII factories (`Mem.alloc()` -> `mem.free()`), cross-phase typestate functions, `@verify.gate` functions, or `@test` fixtures.
2. **Why forward must-dominate CFG dataflow (zero Z3) for `@verify.requires_gate` (`E0763`)**:
   - Control-flow gate bypasses (e.g., `KEEL-01`'s `sys_exit -> arch_poweroff` skipping `halt_allowed`, conditional `if cond { if !gate() { return } }; sink()`, ignored `Bool`/`Result` return values, reassigned flag spoofing, 0-trip loops, or `ghost`-only gate calls) are pure structural dominance defects. A deterministic forward must-dominate lattice (set intersection at merge points, De Morgan boolean condition propagation, `?`/`match Ok` fallible tracking, and transitive caller propagation failing closed on entrypoints) catches every bypass instantaneously with zero SMT flakiness while producing `L0Fast` dominance proof records.

---

## 2026-12-14 · Round-2 Red-Team Soundness Hardening (`DEF-130`, `DEF-131`, `DEF-132`)

### Engineering Rationale
1. **Why close `E0763` outcome polarity fail-closed (`DEF-130`)**:
   - Treating arbitrary non-`Bool`, non-`Result` `@verify.gate` return types (`Int`, custom `enum`, aliased `Option[T]`, `Unit`) as unconditional call-presence dominance allowed callers to discard gate results or invoke gated sinks inside denied/error branches (`probes 2f/2g/2h`). Separating `Result` vs `Option` (resolving type aliases & module prefixes), adding explicit `@verify.gate(ok = VariantName)` and `@verify.gate(ok|ok_eq|ok_ne|ok_ge|ok_gt = <Int>)` polarity annotations, permitting `@linear` capability mint gates, and failing closed (`E0763`) on every other unannotated return type eliminates silent call-presence degradation completely.
2. **Why add gate-governed exclusivity + N-hop helper tracking to `E0823` (`DEF-131`)**:
   - Intraprocedural `E0823` caught direct local `Tok { ... }` mint-and-consume, but a 1-hop unauthenticated free helper `fn fake_mint() LocalTok { LocalTok { ... } }` called inline as `consume(fake_mint())` (`probe 3b`) bypassed the check. Enforcing package-wide gate-governed `@linear` exclusivity (forbidding non-gate `T { ... }` construction without a prerequisite `@linear` parameter once any `@verify.gate` mints `T`) alongside N-hop fixed-point detection of unauthenticated free/private minting helpers closes multi-hop theatre bypasses while preserving canonical `pub` OOP RAII constructors (`impl Mem { pub fn alloc(...) }`, `kova`'s `RuleCertBuilder.new()`, SV-COMP linear benchmarks).
3. **Why resolve `@distinct UInt*` `.raw()` through `LayoutEngine` in Lean 4 export (`DEF-132`)**:
   - `expr_is_unsigned_int` previously only recognized bare scalar names and lacked an `ExprKind::Call` arm for `.raw()`, causing `@distinct pub type PhysAddr = UInt64` expressions like `p.raw() >> 12` to emit signed arithmetic `tautShr` instead of unsigned logical `tautUshr`. Resolving type aliases and unsigned-backed bitfields through `LayoutEngine` and propagating `.raw()`/`.from()` types in `pkg_export.rs` (plus unwrapping `.raw()` in `synth_transitive.rs`) restores exact 64-bit unsigned shift semantics with 0-sorry live Lean 4 verification.

---

## 2026-12-14 · 3-Stage De-Rust, Minimal-PAL De-C & DDC Self-Hosting Roadmap (`D-75`)

### Context & Rationale
With Pure-Taut `kova` achieving native-speed AOT/JIT parity, `packages/taut-rt/` proving Pure-Taut runtime viability across macOS/Linux/Windows, and `taut` Waves 1–3 (`D-54`–`D-74`) delivering strong nominal typing (`@distinct`), `@ffi.repr`, `--strict-overflow`, and anti-capability-theatre verification, continuing to maintain ~100k+ LOC of Rust compiler/satellite code alongside 13.4k LOC of C11 runtime glue duplicates engineering effort and widens the unaudited language surface outside Taut's own verifier.

### Why 3 Incremental Stages Instead of a Big-Bang Rewrite
1. **Stage 1 (Satellite De-Rust & Minimal-PAL De-C)**:
   - Migrating decoupled satellite crates first (`taut-polyglot`, `taut-evolve`, `taut-pkg`, `taut-gpu`, `taut-wasm`) removes ~40k+ LOC of Rust incrementally while dogfooding Pure-Taut CLI/JSON/crypto/testing workflows on every PR without disrupting core compiler stability.
   - Shrinking `crates/taut-rt-src/c/` below 1.5k LOC aligns host JIT and AOT onto one Pure-Taut runtime (zero C / zero `libc` raw `syscall` on Linux; minimal OS ABI shims strictly where macOS `libSystem` / Win32 require them), and deferring Cranelift (`taut-codegen`) retirement until Kova Tier-2 JIT reaches full `taut run --backend jit` parity preserves dev-loop edit-1-line latency.
2. **Stage 2 (Formally Verified Pure-Taut TCB & Front-End/Bridge)**:
   - Porting the proof checker (`packages/taut-kernel/`: Farkas/EUF/BV + De Bruijn `dep_kernel`) first and verifying it in Lean 4 (`0 sorry`) shrinks the trusted computing base while keeping external SMT solvers strictly untrusted certificate producers.
   - Building Pure-Taut `packages/taut-compiler/` front-end (`taut-syntax`, `taut-mir`) and connecting directly to `kova` / `taut-kit/kova_sdk` retires Rust `crates/taut-kova` cleanly before tackling the full verifier.
3. **Stage 3 (Full Self-Hosting & 3-Stage DDC Bootstrap)**:
   - Completing `taut-verify` and `taut-cli`/LSP in Pure Taut, demoting `taut-llvm` to an optional external backend plugin, and compiling the Web Playground via `kova --target wasm32` eliminate mandatory Rust and LLVM build dependencies from day-to-day Taut development.
   - Freezing the Rust Stage-0 seed and gating on 3-stage Diverse Double-Compiling (`S1 == S2A == S2B`, bit-exact) defends against Ken Thompson trust-trusting bootstrap backdoors while preserving reproducible builds.

---

## 2026-12-14 · `D-75` Stage 1 Wave 1B — Retire `taut-wasm` & `taut-wasm-client`, Prune Superseded `taut-gpu/tile_ir`, Wire Pure-Taut `taut-pkg` & `taut-gpu/codegen`

### Execution & Architectural Notes
1. **Full Retirement of `crates/taut-wasm-client` & `crates/taut-wasm` (`-7,672` Rust LOC)**:
   - Added zero-dep `crates/taut-mir/src/wasm_json.rs` (`mir_version = 1`, encoding 64-bit integer/float constants via split unsigned 32-bit `lo`/`hi` pairs to preserve exact `i64::MIN`/`u64`/`-0.0`/`NaN` bit patterns across JSON) and Pure-Taut `packages/taut-wasm/{mir_rt.taut, mir_lower.taut}` (`emit-mir` + `emit-client`), compiling 100% of Wasm 1.0 MVP targets (`taut build-wasm` and `taut-codegen` 4-way Node/V8 parity suites) through the cached Pure-Taut `packages/taut-wasm` binary with zero Rust Wasm emitter remaining.
2. **Option A Pruning of `crates/taut-gpu` (`~-3.7k` Rust LOC) & Pure-Taut `--emit-hip` Wiring**:
   - Deleted superseded static-header / auto-tile Rust modules (`tile_ir/auto_tile.rs`, `tile_ir/emit_metal/tile_kernels.rs`, `tile_ir/emit_metal/decode_moe_bwd.rs`, and dead static CUDA/TPU header templates in `tile_ir/emit_cuda_tpu.rs`) while preserving live Metal MSL, Vulkan SPIR-V (`glslc`), and IREE `tensor_graph` CI coverage.
   - Added `crates/taut-syntax/src/gpu_ir_json.rs` + `crates/taut-cli/src/cli/pure_gpu.rs` wiring `--emit-hip` directly onto Pure-Taut `packages/taut-gpu/codegen/` (`completeness_v2_e2e` 6-backend live audit GREEN); full retirement of `crates/taut-gpu` (`tensor_graph` + live `tile_ir` + `@gpu.kernel`) is scoped for dedicated Wave 1C.
3. **Pure-Taut `packages/taut-pkg` CLI Integration & Rust Shrink**:
   - Hardened `packages/taut-pkg/lockfile.taut` (`hash_package_tree` with component-wise path sorting matching Rust `Path::cmp` and manifest `include` file parity) and wired `taut pkg {tree, lock, verify, check, info}` onto cached Pure-Taut `packages/taut-pkg/` via `crates/taut-cli/src/cli/pure_pkg.rs`, deleting superseded Rust `format_dep_tree` and dead wrappers (`http_request`, `sync_git_dependencies`, `fnv_hex_dir`) while keeping the 4 `crates/taut-verify` test imports and git/registry sync intact.

## 2026-12-14 · `D-75` Stage 1 Wave 1D — Complete Retirement of `crates/taut-gpu` Onto Pure-Taut `packages/taut-gpu/{shader,tile,graph}`

### Execution & Architectural Notes
1. **Complete Retirement of `crates/taut-gpu` (`~-19,000+` Net Rust LOC, 5th Retired Workspace Crate)**:
   - Added zero-dep pure-data JSON serializer `crates/taut-syntax/src/gpu_bundle_json.rs` (`bundle_version = 2`) and thin Pure-Taut launcher `crates/taut-lower/src/gpu_bridge.rs` (zero Rust shader emission, zero `taut-verify` dep, instant no-op fast-path when no `gpu_embedded_*` calls exist).
   - Implemented complete Pure-Taut structured GPU shader emission (`packages/taut-gpu/shader/{types,emit_ctx,emit_stmt,emit_fusion,emit_backends,emit_webgpu_hlo}.taut`), Linalg+GPU MLIR emission (`packages/taut-gpu/graph/graph_emit_mlir.taut`), and unified bundle driver (`packages/taut-gpu/graph/bundle_driver.taut`), verified with `--strict-overflow` (`0 E0412`) and `live=0` on AOT and Kova.
   - Routed all 8 GPU CLI flags (`--emit-msl`, `--emit-wgsl`, `--emit-webgpu`, `--emit-cuda`, `--emit-hip`, `--emit-spirv-glsl`, `--emit-stablehlo`, `--emit-mlir`) and all `gpu_embedded_*` / `gpu_embedded_*_opt` intrinsics across `taut-cli`, `taut-llvm`, `taut-kova`, and `taut-codegen` through the cached Pure-Taut GPU compiler (`packages/taut-gpu/graph/main.taut`), and deleted `crates/taut-gpu` completely from the Cargo workspace.

## 2026-12-14 · `D-75` Stage 1 Wave 1E — Wire `taut api` Onto Pure-Taut `packages/taut-pkg/api/` & Retire `crates/taut-pkg/src/api_spec*.rs`

### Execution & Architectural Notes
1. **Retirement of `crates/taut-pkg/src/api_spec{,_parse,_check,_tests}.rs` (`-3,639` net Rust LOC; `-4,255` LOC deleted in `api_spec*.rs` + Rust Z3 CLI glue)**:
   - Wired `crates/taut-cli/src/cli/api.rs` (`taut api {dump, generate, check, diff, next, --self-test}`) onto the cached on-demand Pure-Taut `packages/taut-pkg/api/main.taut` binary via `pure_tools::ensure_pure_tool_bin("taut-pkg/api", "TAUT_API_BIN")` (hashing `packages/taut-pkg/api/` together with `packages/taut-compiler/syntax/`).
   - Replaced the 4,255-LOC Rust `api_spec*.rs` suite with a minimal `crates/taut-pkg/src/api_version_index.rs` retaining only the lightweight `api/taut*.txt` `(pkg, symbol) -> TautVersion` index and `E0236` stdlib ceiling AST walker used during package loading, and migrated the 3 toolchain/manifest unit tests into `crates/taut-pkg/src/toolchain.rs`.

---

## 2026-12-16 · Gate 1 PR-B1 — Unified `D-08` Checked Arithmetic & Casts (Retire `--strict-overflow`), Linear-Across-`await` Ban (`E0862`), and `W0451` Redundant Type-Invariant Check Warning

### Context & Rationale
1. **Unified `D-08` Semantics & Retirement of `--strict-overflow`**:
   - Maintaining a separate `--strict-overflow` / `TAUT_STRICT_OVERFLOW` / `[compat] strict_overflow` compiler mode created split language dialects where unannotated functions silently compiled in one mode and failed with `E0412` in another, while narrowing/sign-changing integer `as` casts (`300 as UInt8`, `(-1) as UInt64`, `u64_val as Int`) still performed silent two's-complement bit truncation at runtime.
   - **Decision**: Retire `--strict-overflow`, `TAUT_STRICT_OVERFLOW`, and `[compat] strict_overflow` permanently. Unify integer arithmetic and narrowing/sign-changing `as` casts under one language semantics across MIR Eval, Cranelift JIT, LLVM AOT, Kova, and Wasm32: statically proved ops/casts (`ProofSet`) elide to zero-cost instructions; statically guaranteed overflows fail with `E0412`; unproved ops/casts trap deterministically at runtime (and fail closed at compile time with `E0622` inside `@verify.checkfree`). Explicit opt-outs are `.wrapping_*` / `wrapping { ... }` (including `wrapping { x as T }`) and fallible `x as? T -> Result[T, Text]`. Lowering unproved narrowing/sign-changing `as` checks directly in `taut-mir` (`lower_cast_expr` -> `MirInst::BinOp` + `MirInst::Trap`) guarantees 5-way backend parity and zero `MirInst` sprawl.
2. **Ban Live `@linear` Resources Across `ExprKind::Await` (`E0862`, `VF-08` / `DEF-156`)**:
   - Stackless async state-machine frames can be dropped/cancelled at any `await` suspension point, silently leaking or skipping finalizers of live `@linear` resources held across `await`.
   - **Decision**: Reject any live `@linear` variable, linear-carrying enum/`Result`/`Option`/tuple, or earlier sibling linear temporary across `ExprKind::Await` with `E0862` in both AST (`crates/taut-verify/src/mir_linear.rs`) and MIR CFG (`crates/taut-mir/src/cfg_audit.rs`), requiring explicit consumption before suspending.
3. **Suppressible `W0451` Warning + Dead-Branch Folding for Redundant Type-Invariant Checks**:
   - Defensive runtime branches checking conditions already guaranteed `true` or `false` solely by a variable's `@distinct` or `type ... where` invariant (e.g., `if p.raw() < 0` on `@distinct type Port = Int where self >= 0 && self <= 65535`) indicate redundant boilerplate.
   - **Decision**: Evaluate branch conditions in an isolated environment seeded ONLY from `@distinct`/`type ... where` invariants (strictly excluding `requires` preconditions) versus a base-type-only environment, emitting non-fatal warning `W0451` (exit `0`, suppressible via `@allow(redundant_check)`) and recording `VerifiedHir.const_if_conds` so `taut-mir` folds the dead check at zero runtime cost. Conditions implied only by `requires`, generics, `comptime`, `unsafe`, `@ffi.export`, `extern "C"`, `ghost`/`assert`, `@verify.model_check`, and `@test` stay 100% silent.

---

## 2026-12-16 · Default-Nominal `type`, Contextual `alias`, Transitional `W0452`, and Opt-In `--warn-redundant-checks` (`W0451`)

### Context & Rationale
1. **Default-Nominal `type` + Contextual `alias` (0 New Lexer Hard Keywords, Locking `D-01` at 35)**:
   - Requiring `@distinct` on every nominal handle/ID type (`@distinct pub type Fd = Int where self >= 0`) made safe nominal modeling verbose while making unsafe transparent aliasing the shortest path (`pub type UserId = Int`).
   - **Decision**: Make `type Name[T...] = Base [where ...]` **nominal distinct by default** (`TypeAliasDecl { is_distinct: true, .. }`, identical zero-cost Pass 4.4 erasure, `.from()`/`.try_from()`/`.raw()`, and `@derive(...)` rules as former `@distinct type`) and introduce **contextual `alias Name[T...] = Target [where ...]`** (`is_distinct: false`) parsed strictly at item position before `<Ident>` + `=`/`[`, keeping `alias` a 100% ordinary identifier everywhere else (`let alias = 1`, `fn alias(...)`, fields, variants, import aliases).
   - **Transitional Migration Path**: `@distinct type Foo = ...` remains accepted as nominal distinct with non-fatal warning **`W0452`** (suppressible via `@allow(redundant_distinct)`), while `@distinct alias Foo = ...` fails closed with **`E0216`**. `taut fmt` formats `alias` cleanly (including `@attr` hoisting) without stripping `@distinct` yet so downstream ecosystem repos pass `taut fmt --check` before their convergence PRs. `api/taut0.6.txt` remains 100% backwards-compatible (`pub alias` extracts as `type`, `pub type` extracts as `distinct type`).
2. **Make `W0451` Opt-In via `taut check --warn-redundant-checks` (Default OFF, Dead-Branch Folding Stays ON)**:
   - Everyday defensive checks can carry intentional business clarity even when already implied by a `where` refinement.
   - **Decision**: Keep zero-cost MIR dead-branch folding (`VerifiedHir.const_if_conds`) active automatically in all modes, cache `W0451` internally across `.tautmeta` and disk caches, and gate surfacing `W0451` behind `CheckConfig.warn_redundant_checks` / `taut check --warn-redundant-checks` (default `false`), still honoring `@allow(redundant_check)` and all exemptions when enabled. `W0452` stays enabled by default.

---

## 2026-12-16 · `D-76` Language Convergence Wave — Cross-File `impl Trait for Type {}`, Postfix `.await`, Chained Cast Quartet, Postfix `.match` Dual Forms & Comptime `.type`

### Context & Rationale
1. **Unifying Left-to-Right Chained Ergonomics Without Keyword or TCB Bloat**:
   - Prefix `await expr`, infix `x as T`, and nested prefix `match` expressions broke left-to-right fluent data pipelines (`fetch(id).await?.as?(UInt16).match { ... }`), while forcing single-file monolithic `impl Trait for Type { ... }` blocks prevented splitting large types cleanly across multiple files in the same package.
   - **Decision**: Land all 5 ergonomics upgrades (`impl XTrait for Type {}`, `.await`, `.as(T)`/`.as?(T)`/`.as!(T)`/`.wrapping_as(T)`, `.match(Pat)`/`.match { ... }`, and `T.type`/`x.type`) in one cohesive wave with **0 new lexer keywords** (`D-01` stays 35) and **0 proof-kernel TCB changes** (`taut-prove::proof_kernel` untouched).
2. **Static Safety Hardening Built Into Each Form**:
   - `x.as(T)` strictly enforces compile-time proof of lossless/in-range conversion (`E0413`), cleanly separating zero-trap proved casts (`.as`), zero-alloc `Option[T]` fallible casts (`.as?`), explicit runtime-checked/lossy casts (`.as!`, rejected under `@verify.checkfree` unless proved trap-free), and strictly two's-complement integer-only bit-truncating casts (`.wrapping_as`, rejecting float operands/targets with `E0413`).
   - `x.match(Pat)` forbids fresh variable bindings (`E0306`) to eliminate the `x.match(local_var)` catch-all footgun, inspects local `@linear` places without moving them (rejecting temporary-rooted projections with `E0821`), and desugars 1:1 to `match x { Pat => true, _ => false }`.
   - `T.type`/`x.type` unifies layout reflection (`size`, `align`, `name`, `offset_of(field)`) and `comptime` `TypeInfo` with zero RTTI, rejecting impure call operands (`E0610`, resolving exact receiver method overloads fail-closed) to prevent the C `sizeof(f())` footgun while preserving `@linear` variables unmoved.
   - `impl XTrait for Type {}` performs two-pass inherent/trait collection in both `taut-verify` and `taut-lower`, enforcing full signature, effect, `D-61` Liskov contract, and `@verify.requires_gate` Liskov checks (`E0501`/`E0502`/`E0503`/`E0504`) and binding `VerifiedHir.trait_impl_method_targets` directly to inherent symbols with zero duplicate symbol emission.
   - Legacy `await expr` (`W0453`) and infix `x as T` / `x as? T` (`W0454`) remain temporarily supported with suppressible transitional warnings plus reusable `scripts/migrate_chained_syntax.py` to support smooth multi-repo migration.

---

## 2026-12-17 · `D-78` Bootstrap Syntax & Compiler Freeze Baseline (Post-Consolidation Wave `#350`–`#357`)

### Context & Verification Snapshot (`eb432586`)
1. **Why Freeze Now**:
   - Consolidation Wave `#350`–`#357` completed architecture right-sizing across Stage-0 Rust crates (`394,539` strict production LOC, net `-16.7k` LOC vs `a5d95186`), unified AST visitors (`AstVisitor<'ast>`/`AstMutVisitor`), MIR Perceus RC/type analysis, `TypeDomainResolver`, C-ABI layout, and closed soundness gaps (`DEF-197`, `DEF-198`, `DEF-200`).
   - Empirical corpus analysis (`1,033` files / `19,220` functions across 9 ecosystem repos) confirmed the 35-keyword surface is clean and ergonomic; Pure-Taut `packages/taut-compiler/syntax/` and all 13 Wasm32 Playground presets now match Stage-0 1:1 (including `?? return` and hard `E0452`–`E0454` rejection).
   - Freezing the grammar before Phase 3A/3C/3D allows Pure-Taut self-hosting and ecosystem compilers to iterate without grammar churn.
2. **Verified Baseline Metrics (`eb432586`, Darwin-arm64)**:
   - `taut api check`: `2,176 / 2,176` symbols PASS; `taut fmt --check std packages`: PASS.
   - `examples/bootstrap/stage3/verify_fixed_point.sh`: bit-exact `.ll` (`628f79e0...`) and `.o` (`d00bb63d...`) Stage-3 == Stage-4 fixed point PASS.
   - `scripts/bench_formal_phase3.py --quick`: `fib` warm `6.93ms` / edit `9.23ms`; `keel` RV64 `kernel/boot.taut` warm `1,792ms` (`285/285` hits) / 1-line edit `2,663ms` (`214` hit / `71` miss), `1,462` traps eliminated / `6` residual (`0.8 / KLOC`); inline `@verify.lean` warm `1,752ms`.

---

## 2026-12-17 · `@verify.*` Consolidation Step C (`E0456`–`E0458`) & M5.3d Live Prebuilt `taut-lean` CI Dual-Oracle Gate

### Context & Rationale
1. **Hard-Retiring Legacy `@verify.*` Aliases Without Breaking `api/taut0.6.txt` or `D-78` Frozen Grammar**:
   - Step A (`400ae0c8`) brought `@verify.lean("proofs/...#thm")` to full parity with `@verify.pin` and introduced core `@deny(wildcard_match)` (on functions and `impl` blocks) replacing `@verify.strict_match`, while automatic well-founded recursion induction already removed any need for `@verify.induct`.
   - **Decision**: Hard-retire `@verify.pin` (`E0456`), `@verify.strict_match` (`E0457`), and `@verify.induct` (`E0458`) fail-closed in `taut-verify::validate_attr_list` (plus `pins.rs::try_parse_pin_binding_attr` for standalone `taut verify-proofs --pins --scan`), delete legacy dual dispatch paths from `taut-prove`, `taut-verify`, `taut-cli`, and `packages/taut-compiler/lsp/analysis.taut`, and bump `VERIFY_CACHE_VERSION = v85` / `FN_VERIFY_CACHE_VERSION = v76`.
   - **ABI Compatibility Trade-Off**: Retaining `pub attr pin`, `pub attr strict_match`, `pub attr induct`, and deprecated `pub attr lemma` (`ghost pure fn` alias) in `std/verify/verify.taut` (already filtered from website reference docs by `RETIRED_DOMAIN_ATTRS` in `scripts/sync_site.py`) keeps `taut api check --require-next` 100% green against frozen `api/taut0.6.txt` (`2,176/2,176` symbols) while ensuring aliased/direct imports (`import std.verify as v; @v.pin(...)`, `import std.verify.{strict_match}`) canonicalize and emit the exact actionable `E0456`–`E0458` diagnostic rather than an opaque `E0216` unknown-attribute error.
   - **Remaining Deprecated / D-72 Surface**: `@verify.lemma` remains documented as a deprecated `api/taut0.6.txt` compatibility alias for `ghost pure fn`; `@verify.gate`, `@verify.requires_gate`, and `@verify.gate_only_raw` remain active `D-72` capability/security-gate attributes.
2. **M5.3d — Live 1-Second Prebuilt `taut-lean` Nightly & Dual-Oracle Gate in `.github/workflows/ci.yml`**:
   - Without `taut-lean` installed on Linux CI runners, `taut_lean_engine_e2e` and `taut_lean_smt_fastpath_e2e` skipped their live real-binary subtests.
   - **Decision**: Download and SHA-256-verify `taut-lean-nightly-x86_64-unknown-linux-gnu.tar.gz` (~1s, fail-closed on checksum mismatch) in both `rust-tests-linux` (all 4 shards) and `formal-eval-audits-linux`, exporting `GITHUB_PATH` and `TAUT_LEAN_BIN`. Also updated pre-M5.1 Lean 4 unit-test helpers (`tests_phase3a2.rs`, `refactoring_invariance.rs`, `phase3a3_inout_and_old.rs`) to honor `TAUT_LEAN4_BIN` and ignore `taut-lean` paths in `TAUT_LEAN_BIN` (matching `worker.rs::official_lean_env_override()`), and wired live `--export-lean4` + `--solver taut-lean` and `TAUT_SMT_ENGINE=both` dual-oracle checks on `std/math` and `std/encoding/json` into `formal-eval-audits-linux`.

---

## 2026-12-19 · `D-79` Stage-0 Hard Freeze (`stage0-v0.6.1-frozen`) & Pure-Taut Cutover

### Context & Rationale
1. **Preventing Dual-Implementation Drift**:
   - With `stage0-v0.6.1-frozen` (`94f99425`) landing unified proof coverage ledgers (`#400`), single-`inout` slice Lean 4 export + `QF_ABV` KIR translation validation (`#401`), and `--audit-specs --probe-degenerate` (`#399`) on top of the frozen `D-78` syntax surface, continuing to add new compiler/verifier features in Rust `crates/` creates a moving target that delays Pure-Taut self-hosting.
   - **Decision**: Hard-freeze `crates/` at `stage0-v0.6.1-frozen` to maintenance-only (only P0 soundness or self-host-blocking fixes; zero new features) and direct all new compiler, verifier, proof-receipt, spec-audit, and backend work exclusively to Pure Taut (`packages/taut-compiler/`, `packages/taut-kernel/`, `taut-lean`, `kova`, `taut-kit`).
2. **Staged Cutover Before Extracting `crates/`**:
   - Removing `crates/` prematurely before `tautc-pure` reaches self-compilation and ecosystem parity would jeopardize bootstrap reproducibility.
   - **Decision**: Sequence the cutover through three verifiable gates (`C1`: `tautc-pure` self-compiles via Kova to a Stage-2 == Stage-3 bit-exact DDC fixed point; `C2`: `tautc-pure` compiles all ecosystem repos; `C3`: Pure-Taut verifier wired end-to-end to `taut-lean` + `taut-kernel`), followed by physical extraction of frozen `crates/` into `taut-lang/taut-stage0`.

---

## 2026-12-19 · `D-80` Formal Law-Carrying Typeclasses, `ISize`/`USize` Completeness & Unified Generic Refinements

### Context & Rationale
1. **IEEE-754 `Float` `Eq`/`Ord` Soundness Defect**:
   - Previously `std/core/ops.taut` implemented `impl Eq for Float` and `impl Ord for Float`, and `crates/taut-verify/src/checker/overload.rs` hardcoded `Float` into an `"Eq"` primitive whitelist.
   - Because IEEE-754 `NaN != NaN` violates reflexivity, claiming `Float: Eq` and `Float: Ord` broke equivalence/total-order invariants for generic containers (`Map`, `OrderedMap`, `Set`) and masked reflexivity bugs in formal verification (where `L0Env` and L1 SMT previously treated generic `x: T` equality as reflexive even when `T` only carried `PartialEq`!).
   - **Decision**: Split `PartialEq` (no reflexivity requirement) from law-carrying `Eq: PartialEq` (reflexive, symmetric, transitive) and `PartialOrd: PartialEq` from `Ord: Eq + PartialOrd`. Remove `impl Eq for Float` and `impl Ord for Float` (plus the hardcoded Rust primitive trait whitelist in `overload.rs`), expose `Floating.total_cmp` (`Float.total_cmp` / `Float32.total_cmp`) for explicit IEEE-754 totalOrder sorting, and reject `@derive(Eq)`/`@derive(Ord)` on float-bearing records/enums while providing `@derive(PartialEq)`/`@derive(PartialOrd)`.
2. **Incomplete Primitive Coverage (`ISize`, `USize`, Fixed-Width Integers) & Hardcoded Trait Checks**:
   - `std/core/ops.taut` previously omitted `ISize`, `USize`, and `Byte` from `comptime` numeric impl generation and lacked `One`, `Bounded`, `Numeric`, `Signed`, `Integer`, `SignedInt`, `UnsignedInt`, `Floating`, `Bitwise`, `Pod`, and `Error`.
   - **Decision**: Define the complete law-carrying hierarchy in Pure Taut (`std/prelude/prelude.taut`) and generate complete primitive trait impls across all 12 integer primitives (`Int`, `Int8`, `Int16`, `Int32`, `Int64`, `ISize`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Byte`) and all 3 float primitives (`Float`, `Float32`, `Float64`) via `comptime` in `std/core/ops.taut`. Seed standalone verifier primitive trait knowledge directly from `std/core/ops.taut` (zero hardcoded Rust primitive trait whitelists).
3. **Unified Generic Refinements Without Default Type Parameters**:
   - Having both non-generic `NonNegative = Int where self >= 0` and `NonNegativeOf[T Zero + PartialOrd] = T where self >= 0` duplicated concepts without covering `Positive[T]`, `NonZero[T]`, `Finite[T]`, or `UnitInterval[T]`.
   - **Decision**: Retire bare `NonNegative` and duplicate `NonNegativeOf` in favor of explicit parameterized aliases (`NonNegative[T PartialOrd + Zero]`, `Positive[T PartialOrd + Zero]`, `NonZero[T PartialEq + Zero]`, `Finite[T Floating]`, `UnitInterval[T Floating]`) with zero default type parameters on `alias` (keeping `D-78` syntax frozen) and migrate all call sites across `std/`, `packages/`, `examples/`, and tests.
4. **Formal Verification Power Upgrades (Stage-0 + Pure-Taut Lockstep)**:
   - Typeclass bounds now directly power formal proof obligations in both Stage-0 (`taut-verify`/`taut-prove`) and Pure-Taut (`packages/taut-compiler/verify/`): `UnsignedInt` injects `x >= 0`, `Bounded`/`Integer` injects machine/symbolic `[min_value, max_value]` bounds, `Eq` vs `PartialEq` enforces reflexivity soundness (`ensures x == x` rejected on unconstrained `Float` and bare `T: PartialEq`, proved on `T: Eq`, `Finite[Float]`, and `!x.is_nan()`), and `Pod` statically rejects any `Drop` or managed RC heap field with `E0505`.
   - Fixed a latent generic refinement alias bug in `contracts.rs::assume_type_facts_readonly` where `alias.base` was assumed uninstantiated instead of `instantiate_alias_base(alias, ty_args)`, and normalized typed zero literals in `lower_fallible_refinement_check` so `x.as?(NonNegative[Float])` and `x.as?(NonNegative[USize])` lower cleanly across all backends.

### Migration Notes
- Replace bare `NonNegative`, `Positive`, `NonZero`, and `NonNegativeOf[T]` with explicit `NonNegative[Int]`, `Positive[Int]`, `NonZero[Int]`, `NonNegative[T]`, etc.
- Types that manually wrote `impl Eq for T { pub pure fn eq(...) ... }` now implement `impl PartialEq for T { pub pure fn eq(...) ... }` plus `impl Eq for T {}`. Types using `@derive(Eq)` or `@derive(Eq, Ord)` continue working unchanged (derives automatically synthesize `PartialEq`/`PartialOrd` supertrait impls when absent and reject float fields under `Eq`/`Ord`).
- Sorting `Float` values uses `Float.total_cmp` / `Float32.total_cmp` rather than `Ord`.

---

## 2026-12-20 · `D-81`–`D-84` Provable Optimality, Auto-Formalization Stack, Cross-Language Boundaries & Unified Execution Governance

### Context & Rationale
1. **Why Formalize `D-81`–`D-84` & `docs/roadmap-tracker.md` Now**:
   - Across December 2026 design reviews (Provable Optimality Lean counterexample & Kova register-move optimality, Rattle/Truss/Bend 2/Rocq4All four-way empirical audit, Go-vs-Rust-vs-Taut formalization study, and earlier approved language/runtime ergonomics), multiple architectural decisions were finalized in engineering reviews and partially implemented across 120+ cross-repo PRs (`#386`–`#422`, `kova#54`–`#60`, `gantry#43`–`#45`, `keel#22`/`#26`), while several follow-up items (`Wrapping[T]`, `*` keyword-only params, `dyn Trait` representation upgrades, 5-tier allocation promotion, Pure-Taut `Reads/Writes` Frame Inference, MVS-to-RC/CoW refinement proof, `taut-lean` website integration) risked slipping between rounds during `D-78`/`D-79` freeze transitions.
   - **Decision**: Codify all finalized architectural principles normatively in `D-81`–`D-84` (`docs/DECISIONS.md`), archive the code-verified Go-vs-Rust-vs-Taut calibration study in `docs/research/2026-12-20-go-rust-taut-formalization-and-roadmap.md`, and maintain `docs/roadmap-tracker.md` as the single living closure ledger so every future round updates explicit status (`LANDED` / `IN_PROGRESS` / `QUEUED_NEXT`) rather than re-discovering uncompleted prior decisions.
2. **Upper/Lower Bound Convergence (`D-81`) Over Naive `Delta = C(P) - L`**:
   - A mechanized Lean 4 counterexample (6 unit tasks in two 3-task barrier layers on 2 processors) proved that naive `L = max(work/p, critical_path) = 3` leaves `Delta = 1` even at true `OPT = 4`. Therefore `D-81` replaces `Delta > 0 => defect` with `L <= OPT <= U <= C_0`, separating lower-bound tightening from implementation improvement and forbidding `min(L, U)` clamping in receipts.
   - Four-way external verification audits (Rattle, Truss, Bend 2, Rocq4All) exposed two concrete production gaps: (a) a build could report green while Lean export emitted `0` obligations and Kova MIR->KIR TV skipped a non-scalar function (`replace_words`), and (b) weak specs passed identity/constant implementations (`Bend 2` parallel sort; `Pivot` 8/15 ABI functions under `@verify.unique_result`). `D-81` makes end-to-end proof terminus reporting and `--audit-specs` degenerate probes mandatory.
3. **Calibrating the Go vs Rust vs Taut Study Against `taut@4ddbd3cc` (`D-82`)**:
   - Independent review confirmed that mutable aliasing is the #1 formalization separator (`write_pair` passes in Go with aliasing bug, fails `E0499` in Rust, fails `E0501` in Taut + proves postconditions via L1-Z3), and highlighted **Frame Inference** and **MVS-to-RC/CoW refinement** as highest-leverage P0 items.
   - Direct source inspection of `taut@4ddbd3cc` showed that Stage-0 Rust `crates/taut-verify/src/checker/modifies.rs` and `contracts_post.rs` ALREADY implement interprocedural field-level `Writes` inference (`ParamModifies::Fields`) + SMT `v.fld == old(v.fld)` frame equalities + incremental digest hashing (`db_fn_index.rs`, `pkg_digest.rs`), AND Slices 1/2/3a (`@verify.law`, `List.push` `View`, `@mem.no_heap`/`@verify.checkfree` local fn-alias tracking) already landed in `#414`, `#417`, `#420`, `#421`.
   - **Real Remaining Gaps**: (1) Pure-Taut `packages/taut-compiler/` has `0` frame inference yet (`D-79` requires landing the unified `Reads/Writes` design directly in Pure-Taut rather than expanding frozen `crates/`), (2) `fn_modifies` is not yet exported into Lean 4 / `VerifiedHir` / Kova IPA, and (3) end-to-end MVS-to-Perceus-RC/CoW refinement remains open.
4. **Direction Pivot After Current Active Round**:
   - Keep all 6 active parallel tracks running to clean completion for the current round (`taut#422` Gate C1 24-module self-hosting, `kova` Track K4 `-O3` autovec/loop codegen, `gantry` Wave 7 cache/perf/compat, `pivot` Tier-2 JIT/SIMD recovery, `taut-lean` `--strict` tactic parity, `llgo2` 5-dim benchmark & Kova-vs-LLVM-LTO optimization).
   - Immediately upon completion of the current round:
     - **Taut next round**: Advance Gate C1 full self-hosting while landing `D-82` Slice 4 (Pure-Taut unified `Reads/Writes` Frame Inference -> `VerifiedHir` -> Lean 4 export) and Slice 5 (MVS-to-RC/CoW refinement theorem) + Slice 3b (`[effect E]` HOF propagation).
     - **Kova next round (Track K5)**: Close remaining `llgo2`-disassembly gaps to surpass `LLVM-LTO`, bind `D-81` optimality witnesses (`emit_parallel_reg_moves` / calling-convention selection + AArch64/RV64 machine-code leaf proof), and consume `D-82` `Reads/Writes` frame facts + MVS/RC lowering refinement.

---

## 2026-12-20 · Wave T2 — FTDD Standard, Total `crates/` Hard Lock (`H23`), Ergonomic 3-Tier Exhaustiveness (`H22`), `D-82` Slice 4b/4c & Next-Wave SSA-MIR Verification

### Context & Root-Cause Reflection (Codex R1–R13 + Live Exhaustiveness Audit)
1. **Why Upgrade From Plain TDD to FTDD (`docs/ftdd-and-formal-engineering.md`)**:
   - Across 13 Codex formal review rounds (R1–R13) and Wave T2's exhaustiveness/self-hosting hardening, the recurring defects were never missed by unit-test formatting — they came from stringly-typed AST fact tables drifting out of sync on mutation, fail-open `_ =>` wildcards silently ignoring new AST/MIR variants, and missing negative controls.
   - **Decision**: Replace plain TDD with **FTDD — Formal + Test Driven Development** (4-step loop: *Red Formal* -> *Green Formal* -> *Executable Regression* -> *3-Question Formal Reflection*), codified normatively in [`docs/ftdd-and-formal-engineering.md`](ftdd-and-formal-engineering.md) and loaded automatically via [`AGENTS.md`](../AGENTS.md) §2.5.
2. **5 Real Compiler Bugs Immediately Caught & Fixed by Ergonomic Exhaustiveness & Gate C1 Self-Hosting**:
   - `packages/taut-compiler/mir/perceus_rc.taut`: missed COW mutation sites for `OpListPop`, `OpBytesPush`, `OpBytesSet`, and `OpTbPushStr` (fixed structurally via centralized total `MirOpKind.is_cow_mutating()` with 0 `_ =>`).
   - `packages/taut-compiler/verify/effects.taut`: `StLet | StVar` never walked `st.else_body` (caught & fixed when replacing `.kind.tag()` chains with exhaustive `match st.kind`).
   - `packages/taut-compiler/verify/l0_contracts.taut` + `l0_eval_stmt.taut`: shadowed `inout` reset missed `remove_finite`/`clear_var_len_bounds`, and `eval_stmt_list` silently skipped `StProof`/`StPhase` (fixed via unified `L0Env.invalidate_var`/`clear_facts_for_key` + exhaustive 16-variant `StmtKind` match).
   - `packages/taut-compiler/verify/resolve_expr.taut`: `check_match_expr` never recursed into `PatOr` (`A | B | C => ...`) for `E0301` coverage or `E0205` variant checks, and `pat_qual_prefix` rejected module-qualified enum variants like `syntax.DeclKind.DkFn` (caught live by Gate C1 self-hosting after converting `packages/taut-compiler/` to exhaustive matches; fixed via exhaustive `check_match_arm_pat`).
   - `packages/taut-compiler/verify/l0_eval_expr.taut`: `ExMethodCall` skipped all `inout` argument invalidation whenever the receiver's nominal type wasn't inferred (e.g., `Option`-unwrapped local or indexed-field receiver like `psum.transitions[ti].rhs.collect_pfield_terms(pf_refs)`), leaving stale facts (`len(pf_refs) == 0`) or unsoundly proving unchanged `inout` values (caught live by Gate C1 after moving `collect_pfield_terms` into `impl LinExpr` per `S020`; fixed via fail-closed `*.<method>` frame-summary invalidation + positive/negative FTDD regression tests).
3. **Why 3-Tier Ergonomic Exhaustiveness (`H22`) Beats a Blunt Global `_ =>` Ban**:
   - Globally banning `_ =>` degrades developer ergonomics (forcing 1-line membership checks or safe optimization matchers to copy-paste 40 enum arms).
   - **Chosen 3-tier design**: (1) centralize total classification methods directly on compiler enums (`impl ExprKind`, `impl StmtKind`, `impl TyKind`, `impl BinOpKind`, `impl MirOpKind` — zero `_ =>`) and use `x.match(A | B)` (`S011`) for short checks; (2) migrate soundness/verification passes onto SSA-MIR `ValueId`s (Next-Wave Pure-Taut SSA-MIR Verification Migration) to eliminate AST string-table aliasing & shadowing by construction; (3) enforce `H22:compiler-enum-exhaustiveness` ONLY on `packages/taut-compiler/{verify,mir}/` production files (strictly 0 `_ =>` in soundness-critical dispatchers; explicit `// @allow(wildcard_match: <reason>)` escape hatch for non-critical fail-closed fallbacks; mirrored into `S049` for `kova`/`carve`/`gantry`).
4. **Why Total `crates/` Hard Lock (`H23:crates-hard-lock`) & Zero-C11 Pure-Taut Runtime Path**:
   - Following the closure of Rust PR `#426`, continuing to patch Rust `crates/` creates dual-compiler churn and delays `C1 -> C2 -> C3` cutover. `H23:crates-hard-lock` in `scripts/audit_hygiene.py` (with explicit human break-glass `TAUT_ALLOW_STAGE0_UNLOCK=1`) enforces **0 lines in `crates/`** across agent PRs; all remaining `#426` soundness items (`receipt.taut` `NoObligations` + split endpoints, `effects.taut` indirect field/HOF/shadowing checks, `mir/` `tag("E.V") == tag("V")` invariant) and all 8 metaprogramming backlog items are tracked exclusively for Pure Taut in `docs/roadmap-tracker.md`.
   - Empirical audit of `crates/taut-rt-src/c/` confirmed that `8,483` raw C11 LOC shrinks to **~385 active C11 lines + `taut_slab.h`** under `TAUT_RT_PURE_TAUT_CORE+PAL+SYNC=1` (**95.5%** already replaced by `packages/taut-rt/`'s `25,578 LOC` / `484` `@ffi.export` / `381` `extern "C"`). Eliminating that final ~385-line C11 glue in Pure Taut (`packages/taut-rt/zero_c/`: TLS Perceus slab/trace/jit-slot bridge, Kova native KIR sub-word atomics + volatile MMIO, Pure-Taut `@ffi.export` `main` + `sigaction` shutdown, `cov_core.taut` + `atexit`, Wasm32 freestanding PAL) using stable OS ABI boundaries (Darwin `libSystem.B.dylib`, Linux `libc` + optional zero-libc direct-syscall, Windows Win32 DLLs) enables 100% zero-Rust, zero-C11, zero-host-`cc` builds on `tautc-pure` and clean extraction of `crates/` (including `crates/taut-rt-src/c/`) into archived `taut-lang/taut-stage0`.
5. **`D-82` Slice 4b + 4c & 53-Module Pure-Taut DDC Fixed Point**:
   - Private non-recursive, non-`@verify.opaque` helpers now synthesize entry preconditions + affine field transitions + Slice 4 frame preservation (`fn_summary_types.taut`, `fn_summary.taut`) and export compositional Lean 4.36.0 call-correspondence lemmas (`lean_compositional.taut`), solving canonical `stock.taut` **2/2 proved + 2/2 official Lean 4.36.0 verified (0 `sorry`, 0 warnings, 0 axioms)** with **0 added contracts on private `take`** while rejecting all 7 negative controls fail-closed.
   - Splitting oversized `verify/*.taut` modules brought 100% of production files in `packages/taut-compiler/verify/` under `<= 1,450 LOC` (max `1,371 LOC`), and expanded Gate C1 `compiler_selfhost_main.taut` from 43 -> **53** production modules while preserving bit-exact `S2A == S2B` `.kbc`/`.o` and `Stage-1 == Stage-2` `.kbc` (`live=0`).

---

## 2026-12-21 · Wave T5 — Gate C1 (81-Module `DdcBitExact`), Gate C2 (`verified_math` + 10-Module `taut-kernel` Native Kova `GatePassed` + Multi-Package Workspace CLI), & Gate C3 (`--export-lean4` + `verify-proofs`)

### FTDD Step 4 Formal Reflection (3 Real Soundness/Type-System Bugs Caught During Wave T5)
1. **Stale `eq_len` After `promote_le_to_lt_on_dec` / `demote_lt_to_le_on_inc` (`packages/taut-compiler/verify/l0_env.taut`, pre-existing on `origin/main`)**:
   - *Why prior formal layers missed it*: `promote_le_to_lt_on_dec` updated `le_len` -> `lt_len` when `idx` was decremented (`idx = idx - 1`) without clearing `eq_len(idx, arr)`. Existing tests exercised decrement-only loops without a subsequent `while idx2 < len(arr)` after the countdown exit `idx <= 0`. When `idx <= 0` met stale `eq_len(idx, arr)`, the loop exit unsoundly forced `len(arr) == 0`, making reachable code after the loop appear unreachable.
   - *Invariant that kills the whole bug class*: Whenever `idx` is decremented or incremented (`promote_le_to_lt_on_dec` / `demote_lt_to_le_on_inc`), `eq_len` for `idx` MUST be invalidated atomically alongside `le_len`/`lt_len` (locked by FTDD negative control in `verify_test.taut`).
   - *Roadmap gap promoted*: Migrate `L0Env` relational length invariants (`lt_len`/`le_len`/`eq_len`) onto SSA-MIR `ValueId`s so variable mutation can never leave stale length equalities across reassignments.
2. **Missing `env.mark_mutated(arr_key)` on Container `.push(...)` (`packages/taut-compiler/verify/l0_eval_expr.taut`)**:
   - *Why prior formal layers missed it*: `apply_mutating_method_len` bumped `len(arr)` on `.push(...)` without calling `env.mark_mutated(arr_key)`. When `ensures self.items.len() == old(self.items.len())` checked `!env.is_path_mutated`, it could falsely pass after `.push(...)`.
   - *Invariant that kills the whole bug class*: Every length-mutating container method MUST call `env.mark_mutated(arr_key)` AND `ensures len(x) == old(len(x))` MUST require an explicit `#old_len:<key>` equality witness in `eq_len` (locked by FTDD negative control in `verify_test.taut`).
   - *Roadmap gap promoted*: Unify container length & content mutation tracking through a single canonical `L0Env.mutate_container_len` helper.
3. **`ExIf` Without `else` Returning Body Type Instead of `Unit` + Unlabeled `StBreak` Name Check (`resolve_expr.taut`, `l0_eval_stmt.taut`)**:
   - *Why prior formal layers missed it*: `StBreak` always stores `"break"` in `node.name` and puts loop labels exclusively in `node.label`; similarly, `if cond { return Ok(x) }` without an `else` arm has type `Unit`, not `Result`, which only surfaced when Gate C1 expanded to 78 modules and `ExIf` checked branch compatibility (`E0205`).
   - *Invariant that kills the whole bug class*: Loop break label checks MUST inspect `!st.label.is_empty()` exclusively; `ExIf` with `!en.rhs.is_some()` MUST always resolve to `Unit`, and diverging branches (`stmt_list_diverges_all_paths` / `expr_diverges_all_paths`, including exhaustive `Option`/`Result` matches) behave as bottom (`Never`).

### Gate C1 / C2 / C3 Verification & Architectural Cleanliness Summary
- **Gate C1**: Expanded `packages/taut-compiler/driver/fixtures/compiler_selfhost_main.taut` from 73 -> **81** production modules (importing all 36 domain-modular `verify/` files including `l0_env_ext`, `l0_bitvec`, `l0_pred_ext`, `l0_div_forall`, `l0_loop_invs`, `l0_call_contracts`, `l0_ast_effects`, `lean_cert_synth`); achieved bit-exact `DdcBitExact` (`S2A == S2B` `.kbc` & `.o`, `skip_verify = false`, `live=0`).
- **Gate C2-A**: BOTH `packages/taut-rt/core/verified_math.taut` (130 fns) AND the full 10-module `packages/taut-kernel/` (9 core modules) + `std/math/bigint` stack (260 fns) now pass FULL FAIL-CLOSED `compile_source_to_kbc(..., skip_verify = false)` (`GatePassed`), compile natively via Kova `-O2`, and execute real self-tests with `exit=0`.
- **Gate C2-B**: Wired fail-closed multi-package `[workspace]` `taut.toml` resolution into `loader/graph.taut` + AST/token-aware bundler in `driver/workspace_cmd.taut` (`tautc-pure check|build|test`), verified read-only `taut-kit/tools/lint_style` and `p9ir` cleanly.
- **Gate C3**: Wired `verify/lean_export.taut` + `verify/lean_cert_synth.taut` + `driver/lean_verify.taut` (`tautc-pure check --export-lean4 <dir>` + `tautc-pure verify-proofs <dir> [--solver kernel|taut-lean|lean4]`), emitting full canonical SHA-256-sealed `manifest.json` (including `files` and per-obligation `proposition_sha256`), `TautSpecDefs.lean`, per-obligation `.lean` proofs, strict `receipt.json` (`taut-receipt-v1`), and real verifier-produced mathematical `kernel_certs.json` (`FarkasUnsat`/`EqualSubst`/`EufUnsat`/`ResolutionUnsat` + `SmtCertIntegrity`). Verified positive pass across all 3 solvers (`kernel`, `taut-lean --strict`, official `lean4` + exact per-theorem `#print axioms`) and fail-closed rejection on all forbidden constructs, tampered SHA-256 digests, `smt_cert_integrity`-only certs, vacuous manifests, and syntactically clean logically invalid proofs — backed by Lean 4 theorems `thm_proof_solver_tag_roundtrip`, `thm_proof_bundle_gate_ok`, and `thm_proof_bundle_gate_rejects_empty_or_tampered` (`0 sorry`).


---

## 2026-12-21 · Step S1–S3 — Physical Extraction of Frozen Rust Stage-0 (`crates/`) & 100% Zero-Rust Pure-Taut Main Repository (`D-79`, `H23`)

- **Context & Milestone Sequence**:
  - **PRs `#436` / `#437` / `#438` (`IR-0C`)**: Closed all Pure-Taut IR/bootstrap soundness gaps prior to physical Rust removal — explicit narrow integer width/signedness/wrapping payloads on MIR ops, MVS value semantics & Perceus CoW write guards, cross-block CFG dominator SSA & edge-arg verification, fail-closed `TermSwitch` + `kbc_buf` bounds errors, isolated per-run temp dirs, strongly typed `TrueS2ToS3Bootstrap` genuine 81-module `S2 -> S3` fixed-point witness, and Pure-Taut runtime OS thread caps (`256` macOS / `1024` Linux/Windows).
  - **Step S1 (`taut-lang/taut-stage0@v0.6.1-stage0-frozen`)**: Extracted the minimal self-contained Rust Stage-0 closure from `taut-lang/taut@e4d03062` into standalone `taut-lang/taut-stage0` and published SHA-256-pinned 6-platform Release tarballs/zips (`aarch64/x86_64` Darwin, Linux, Windows).
  - **Step S2 (`taut#439`, `taut-kit#23`, `kova#70`, downstream pins)**: Migrated all `taut` CI/release/nightly/pages/fuzz/perf workflows and downstream `setup-taut-kova` / `setup-taut` actions to consume SHA-256-pinned `taut-stage0` + live Pure-Taut `std/` and `packages/`, eliminating all local `cargo build` / `dtolnay/rust-toolchain` steps (17/17 CI + 5/5 release packaging green).
  - **Step S3 (this PR)**: Physically removed `crates/`, `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `fuzz/`, `benchmarks/rust/`, `scripts/stage0_input_hash.py`, and `scripts/audit_guard_mutation.py` from `taut-lang/taut`, achieving **0 `.rs` files, 0 `Cargo.toml`, 0 `Cargo.lock`, 0 `crates/`**.
- **Permanent Governance & Tooling Cutover**:
  - Upgraded `H23` in `scripts/audit_hygiene.py` from `H23:crates-hard-lock` to **`H23:zero-rust-pure-taut-repo`** (statically forbidding `crates/`, `.cargo/`, `Cargo.toml`, `Cargo.lock`, `rust-toolchain*`, and any `*.rs` file with zero break-glass override).
  - Re-anchored `scripts/sync_site.py` directly on Pure-Taut `packages/taut-compiler/syntax/lexer.taut`, `docs/cli-usage.txt`, and `packages/` + `std/` + `docs/diagnostic-codes.txt`; moved root version anchor to `VERSION` (`0.6.1`); switched `scripts/gen_rt_core.py` and `scripts/audit_rt_core_bootstrap.py` to on-demand `--emit-h` with zero `crates/` path writes.

---

## 2026-12-23 · `D-85` Unified Formal Verification Syntax Surface & OOP `std.proof` Generics

### Context & Rationale
1. **Eliminating Dual-Arrow (`=>`) & Colon-vs-Brace Quantifier Ambiguity**:
   - Prior to `D-85`, `=>` was overloaded across three unrelated syntactic roles: `match` arms (`Pat => body`), logical implication (`P => Q`), and quantifier bodies (`forall x Int => P`). Similarly, quantifiers accepted four inconsistent forms (`forall x: Int`, `forall x Int`, `: expr`, `=> expr`, `{ expr }`).
   - Reserving `=>` exclusively for `match` arms and introducing dedicated `==>` (`TokKind.Implies`, lexed before `==`) removes every parser ambiguity — including allowing unparenthesized `a ==> b` directly inside `match` guards (`Pat if a ==> b => body`) — while aligning immediately with Dafny/Verus/TLA+/Lean mathematical notation.
   - Standardizing quantifiers onto Taut's universal space-separated `name Type` binder convention and `{ ... }` block bodies (`forall x Type { ... }`, `forall i in lo..hi { ... }`) matches `if`/`while`/`for`/`fn` uniformly and hard-retires colon binders (`x: Type`) and colon bodies (`: expr`) with targeted `E0459` diagnostics.
2. **Retaining `old(x)` & Simplifying `assert`**:
   - `old(x)` is short, universally understood across Dafny/Verus/Eiffel/JML, unambiguous as a contextual call form, and requires zero new keywords or punctuation sigils.
   - Special-case `assert { ... }` (`assert_block`) collided conceptually with `assert` applied to a `Bool`-valued block expression (`assert { let v = f(); v > 0 }`). Retiring `assert_block` normatively leaves a single uniform `assert <expr> [by { ... }]` grammar; explicit 0-byte proof blocks use `ghost { ... }` or `assert P by { ... }`.
3. **Structured Taut AST for `proof { ... }` / `assert P by { ... }` & Direct `taut-lean-core` Roadmap**:
   - Capturing `proof { ... }` and `assert P by { ... }` bodies as unstructured token strings prevented IDE/LSP symbol resolution, macro hygiene, and typechecking inside proof scripts, and forced text-level serialization to external provers.
   - Parsing structured Taut AST statements (`StmtNode.body`: `reveal(f)`, `assert step`, `if`/`match`, structured tactic/lemma calls `intro(n)`, `rewrite(ih)`, `omega()`, `refl()`) as the primary representation gives Lean users clean, familiar structured proof blocks inside ordinary Taut syntax AND directly prepares `packages/taut-compiler/` to invoke `taut-lean-core` as an in-process binary library (passing typed AST/proof terms directly without round-tripping through Lean text syntax).
   - Standalone `by { ... }` duplicated `proof { ... }` and is hard-retired (`E0459`), leaving `by { ... }` strictly as the attached proof clause of `assert P by { ... }`.
4. **Strongly-Typed OOP `std/proof/pcm.taut` Generics & Frozen Stage-0 Transition Hygiene**:
   - Replacing bare `Int` cell/prophecy IDs with generic `@linear pub ghost record` types (`GhostCell[T]`, `Prophecy[T]`, `PcmAuth[T]`, `AtomicInv`) brings `std.proof` into full compliance with `D-02` OOP norms, `D-62` `@linear` must-consume typestates (`E0821`), and `D-63` non-forgeable package-private fields (`E0235`), while preserving frozen `api/taut0.6.txt` procedural shims (`0` breaking changes under `taut api check`).
   - Empirical Stage-0 (`0.6.1-stage0-frozen`) probes confirmed that frozen Stage-0 accepts `forall ... { ... }`, `proof { trivial }`, and `@linear pub ghost record` OOP generics in `std/`, but does NOT lex `==>` and still uses whitespace-tokenized tactics in `std/proof/{nat,logic,algebra}.taut`. Accordingly, `D-85` lands with zero-regression `v0.7.0` transitional parser fallbacks (`=>` implication alias, `=> expr` quantifier body alias for untouched `comptime` test strings, transitional `assert_block` for untouched `verify/l0_eval_stmt.taut`, and legacy whitespace-tactic fallback for Stage-0 `std/proof/`), all tagged `// D-85 v0.8.0 cleanup` for removal upon rolling bootstrap cutover.

---

## 2026-12-23 · `D-86` Algebraic Integer Types (`Wrapping[T]`, `Saturating[T]`, `ModInt[P]`) & Option 2 `FromIntLit` Literal Ergonomics

### Context & Comparative Design Analysis
Prior to `D-86`, intentional modular/wraparound arithmetic relied on lexical `wrapping { ... }` blocks or verbose `.wrapping_add`/`.saturating_add` method chains (`D-08`, `D-84` backlog item #1). Lexical `wrapping { ... }` had three structural weaknesses for a verification-first systems language:
1. **Non-type-checked scope**: a plain `UInt32` variable carried no type-level record that it represented an element of $\mathbb{Z}/2^{32}\mathbb{Z}$, allowing accidental mixing between checked counters and modular hash accumulators across function boundaries.
2. **Scope bleed**: every operator inside a `wrapping { ... }` block silently turned off checked overflow—even accidental index calculations or loop bounds inside the same block.
3. **No prime-field / arbitrary-modulus ring**: cryptography, NTT/FFT, and finite-field protocols had no zero-cost $\mathbb{Z}/P\mathbb{Z}$ / $\mathbb{F}_p$ type with static `0 <= raw < P` invariants and prime-gated division.

We evaluated four language families alongside two literal-ergonomics options for Taut:
- **Zig (`+%`, `+|`, `-%`, `-|`, `*%`, `*|`)**: operator proliferation avoids wrapper types, but forces callers to re-specify arithmetic semantics at every operation site and still allows mixing checked and modular values in the same variable.
- **Rust (`std::num::Wrapping<T>`, `std::num::Saturating<T>`)**: strong type-level separation, but without contextual untyped integer literals (`Wrapping(h) * Wrapping(16777619)`), real-world hashes and DSP loops suffer severe boilerplate; Rust also lacks a built-in prime-gated `ModInt<const P>`.
- **Ada (`type Mod32 is mod 2**32; type Z7 is mod 7;`)**: first-class modular types with clean untyped universal-integer literal coercion, proving that type-driven algebraic arithmetic eliminates lexical scope blocks cleanly.
- **Lean 4 (`ZMod p`, `BitVec w`, `OfNat` typeclass)**: mathematically clean ring/field hierarchy where untyped numeric literals resolve via contextual `OfNat`, while distinct rings (`ZMod 7` vs `ZMod 11` vs `Nat`) never implicitly mix.

### Option 1 vs Option 2 Literal Ergonomics Trade-Off
- **Option 1 (Strict Suffix-Only Literals)**: require explicit `wu*`/`su*` suffixes or `ModInt[P].new(...)` on every single constant (`h = (h ^ b) * 16777619wu32`, `y = x * ModInt[7].new(3) - ModInt[7].new(1)`). Maximally explicit, but noisy for algebraic polynomials (`x * 3 - 1`) and forces repetitive constructors on `ModInt[P]`.
- **Option 2 (Selected — `FromIntLit` Contextual Untyped Literals + Hex-Safe Explicit Suffixes)**:
  - Explicit hex-safe suffixes (`wu8..wint`, `su8..sint`, optional `_` like `0xDEAD_BEEF_wu32`, `255_su8`) anchor literal types wherever no contextual type exists (`let h = 0x811c9dc5wu32`), with zero conflict against hex digits `a-f` or future unit suffixes (`s`, `m`) and zero new hard keywords (`D-01` stays at 35).
  - Untyped integer literals (`0`, `1`, `3`, `16777619`) resolve contextually via `FromIntLit` inside typed algebraic contexts (`h = (h ^ b) * 16777619`, `let y ModInt[7] = x * 3 - 1`) while enforcing a **strict fail-closed compile-time range check (`E0414`)**: `let a Wrapping[UInt8] = 256`, `let b Saturating[UInt8] = 300`, `let c ModInt[7] = 7`, and `let d ModInt[7] = -1` are ALL compile errors (never silently truncated or reduced!).
  - Variables and explicitly suffixed values NEVER implicitly convert (`E0301`): `Wrapping[UInt32] + UInt32`, `Wrapping[UInt32] + Saturating[UInt32]`, and `ModInt[7] + ModInt[11]` fail closed at compile time.

### Implementation & Bootstrap Transition Notes
- **Stage-0 Compatibility & Zero-Circular `std/` Layout**: `std/prelude/prelude.taut` declares Layer-0 `FromIntLit`, `is_prime`, `Wrapping[T Integer]`, `Saturating[T Integer]`, and `ModInt[const P Int]`; `std/core/algebra.taut` re-exports them and provides complete OOP methods & algebraic trait impls without creating a `std.prelude <-> std.core` import cycle (`E0111`). Additive symbols are registered in `api/next/d86-algebraic-nums.txt` with `0` breaking changes to `api/taut0.6.txt`.
- **Zero-Cost Erasure & `@verify.checkfree` Soundness**: In Pure-Taut MIR (`packages/taut-compiler/mir/lower_algebraic.taut`), `Wrapping[T]`, `Saturating[T]`, and `ModInt[P]` erase directly to unboxed `i8`/`i16`/`i32`/`i64` machine scalars (`0` heap allocs, `0` RC, `0` `.ovf.` traps). `Saturating[T]` handles all 8 widths including signed `-MIN -> MAX` and `MIN * -1 -> MAX` without UB; `ModInt[P]` uses overflow-free `mul + srem` for $P \le 3037000499$ and overflow-free Russian-peasant multiplication for larger 64-bit moduli, plus Fermat prime-field inverse $a^{P-2} \bmod P$ gated statically by `comptime is_prime(P)` and L0 non-zero denominator proof.
- **Transitional Deprecation of `wrapping { ... }`**: Lexical `wrapping { ... }` continues parsing cleanly for `v0.8.0` Stage-0 bootstrap compatibility while emitting non-fatal `W0460` (suppressible via `@allow(legacy_wrapping_block)`), targeting hard `E0460` retirement in `v0.9.0`.
- **Mechanized Proof Backing**: [`proofs/lean4/AlgebraicNumsMetatheory.lean`](../proofs/lean4/AlgebraicNumsMetatheory.lean) machine-proves `Wrapping` mod $2^w$ ring axioms, `Saturating` clamp bounds/idempotence/monotonicity/`-MIN = MAX`, and `ModInt` ring axioms + general prime-field inverse soundness (`0 sorry`, standard Lean 4 axioms only).

---

## 2026-12-25 · `D-88` File-Level `@file(...)`, `impl`-Block Propagation & `taut.toml` Directory Policy Gate

### Context & Empirical Pain Point
In zero-heap systems codebases (`keel/` with 47 source files repeating `@mem.no_heap` **726 times** and `@verify.checkfree` **197 times**; `packages/taut-rt-core/` repeating them **50 / 44 times**), per-function manual opt-in created both severe boilerplate and a soundness-leak hazard: adding a new helper, callback, or `@ffi.export` entry point to a zero-heap kernel file while forgetting `@mem.no_heap` or `@mem.no_cow` silently permitted heap allocation or implicit CoW cloning.

### Syntax & Scope Trade-Offs
1. **Why `@file(...)` instead of `@!...`, `@file:...`, or `@module(...)`**:
   - **`@!mem.no_heap` rejected**: In Taut, `!` denotes logical negation (`!flag`) and panicking/trapping casts (`x.as!(T)`). Prefixing `@!` before `mem.no_heap` visually reads like "NOT `no_heap`"—the exact opposite of the intended restriction.
   - **`@file:mem.no_heap` (Kotlin-style) rejected**: Introduces `:` into Taut's attribute grammar (which uses parentheses uniformly: `@derive(...)`, `@deny(...)`, `@mem.max_stack(...)`) and cannot group multiple attributes concisely on one line.
   - **`@module(...)` rejected**: Taut packages follow Go-style multi-file directories; `@module(...)` in one file could mislead readers into thinking sibling files in the same directory inherit it.
   - **`@file(...)` selected**: Zero new lexer tokens or hard keywords (`D-01`), visually self-explanatory, allows compact grouping (`@file(mem.no_heap, mem.no_cow, verify.checkfree)`) as well as multi-line / repeated headers, and mirrors `taut.toml` policy names verbatim.
2. **Why Option A (`taut.toml` Enforcement Gate) over Silent Package-Wide Injection**:
   - Silent attribute injection from `taut.toml` creates hidden action-at-a-distance: reading a single `.taut` file (for humans, auditors, or AI agents) no longer reveals whether a function is `@mem.no_heap`.
   - Combining explicit file-top `@file(...)` with `taut.toml` directory-level `[[policy]]` enforcement gates achieves both guarantees simultaneously: every single `.taut` file stays 100% locally self-documenting, while no newly added file in `keel/core/**` or `keel/hal/**` can accidentally omit the required memory/verification restrictions.
3. **Strict Monotonicity & Safety Firewall**:
   - File/impl propagation is restricted strictly to monotonic tightening policies (`mem.no_heap`, `mem.no_cow`, `mem.max_stack(N)`, `verify.checkfree`, `deny(...)`); weakening/trust attributes (`unsafe`, `verify.trusted`, `verify.assume`) are permanently barred at file/block scope.
   - Expanding `@file(...)` and `impl`-block attributes in a single AST-to-HIR normalization pass keeps effect checking, Perceus CoW checking, stack-budget auditing, proof receipts, LSP hover, and `D-70` `taut api check` strictly consistent.

---

## 2026-12-29 · Sprint A: Stage-3 Verifier Velocity (`.deptautmeta.json` Summary Reuse, `--verify-jobs` Parallel Sharding) & `tautc-s2` Peak RSS Reduction

### Empirical Bottlenecks Uncovered
1. **Eager empty-container heap allocation in Stage-3 KBC runtime ABI (`packages/taut-compiler/mir/kbc_rt_abi.taut`)**: `__mir_list_new` and `__mir_bytes_new` eagerly `malloc`ed backing arrays (`64 B` / `16 B`) on every empty `[]` / `Bytes` / `TextBuilder`, inflating `tautc-s2` peak footprint (`2.13 GiB` -> `1.04–1.08 GiB` after switching to lazy `cap=0, dat=null`) and amplifying `mir_validate` allocation churn (`45.11s -> 14.53s` alongside O(V+E) Tarjan SCC, streaming `PerceusPlanner.run_module_count`, and zero-clone comptime `AstArena`).
2. **Whole-graph flattening & single-threaded verification**: Verifying downstream packages (`verify`, `mir`, `driver`) re-parsed, re-flattened, and re-verified unchanged upstream dependencies sequentially on 1 core.
3. **Why earlier formal layers missed these defects & invariants added**:
   - Stub extraction (`slice_top_decl_full`) initially sliced from `d.span.start` without walking back over preceding `@ffi.repr` / `@verify.lean` attributes, causing attributes on enum/fn declarations after `impl` blocks to drop on stub self-parse; fixed via `walk_back_over_attrs` + fail-closed `Parser.parse_source(stub_out)` validation.
   - Multi-core sharding must preserve byte-for-byte deterministic equivalence with sequential callee-first execution even when a function's `ensures` fails; formalized via a two-phase speculative-prefix merge with a monotonic fail-closed mismatch latch (`prev_mismatch => result.mismatch`).
   - All 21 soundness, tamper-invalidation, DAG-wave independence, deterministic shard equivalence, and Rule A-12 coverage non-interference theorems are mechanized in [`proofs/lean4/Stage3VerifierVelocitySoundness.lean`](../proofs/lean4/Stage3VerifierVelocitySoundness.lean) (`0 sorry`, standard Lean 4 axioms only).
4. **Remaining Hotspot Roadmap (Sprint C Promotion)**:
   - `MirType.is_rc_managed()` still returns `false` for `MtText` (`.rodata`-compatible C strings in Stage-3 KBC are not freed until process exit); adding negative-offset immortal headers on `.rodata` strings so heap `Text` participates in Perceus RC will cut long-lived process RSS another ~3–4×.
   - Binary `.tautmeta` / `.deptautmeta` codecs (replacing JSON parse/stringify), per-function incremental replay without re-parsing unchanged files, and a persistent `tautd` daemon (eliminating per-invocation AST/Kova startup) are the direct path to `<100ms` incremental edit-check-run latency.

---

## 2026-12-29 · Stage-3 `D-85` Canonical Call-Syntax Tactic Engine & Single-Generation Cutover Readiness Audit

### Context & User Mandate (`taut#465`)
- Proof blocks (`proof { ... }` and `assert P by { ... }`) previously permitted whitespace-separated Lean-like tactic commands (`intro n`, `rewrite ih`, `refl`) in 6 legacy files for frozen Stage-0 (`0.6.1-stage0-frozen`) compatibility.
- Confirmed normative direction (`D-85`): unify proof tactics onto 100% canonical Taut call syntax (`intro(n)`, `intros(a, b, h)`, `induction(n)`, `cases(h)`, `rewrite(ih)`, `rewrite_back(ih)`, `apply(f)`, `exact(h)`, `assumption()`, `split()`, `left()`, `right()`, `sym()`, `refl()`, `omega()`, `simp()`, `bv()`, `trivial()`, `contradiction()`, `have(h, P)`, `calc(...)`, `reveal(fn_name)`), with strict `E0459` enforcement gated by `D85_STRICT_TACTICS_DEFAULT = false` during Stage-0 coexistence and ready to flip to `true` at `[P0 Cutover]`.

### Implementation & Mechanized Formal Backing
- **Parser & Strict `E0459` Policy (`packages/taut-compiler/syntax/parser_stmt.taut`)**:
  - Added `D85_STRICT_TACTICS_DEFAULT`, `D85TacticPolicy` (`.coexistence()`, `.strict()`, `.current_default()`, `.check_program()`), `Parser.parse_source_with_d85_policy`, `Parser.parse_source_d85_strict`, canonical hint formatter (`d85_canonical_call_hint`), and dual-syntax raw-line parser (`d85_parse_raw_tactic_lines`).
  - Catches BOTH raw whitespace fallback blocks (`st.body.len() == 0 && !st.name.trim().is_empty()`) AND bare-identifier statements inside structured proof blocks (`proof { refl }`, `proof { trivial }`) with `E0459` + canonical call-syntax fix-it hints.
- **Tactic IR, Goal-Stack Executor & Canonical Goal Suggestions (`packages/taut-compiler/verify/proof_{steps_types,steps,steps_solvers,goals}.taut`, `l0_quantifier_proof.taut`)**:
  - Added closed 24-variant `@ffi.repr(UInt8)` enum `D85TacticOp` (`0` closed-enum `_ =>` wildcards per `H22`), dual-syntax normalizer `D85TacticStep.extract_from_proof_block`, Peano left-recursive definitional normalizer (`ptac_peano_norm`), sound algebraic simplifier (`ptac_simp_term`), capture-free simultaneous pattern rewriter (`ptac_rewrite_term` + `syntax.d85_subst_many`), Farkas linear arithmetic checker (`ptac_omega_proves`), contradiction detector (`ptac_hyps_contradictory`), and goal-stack executor `D85ProofScriptEngine`.
  - Extended `assert P by { ... }` (`L0Verifier.p2_run_proof_stmts_inner`) to accept canonical `D-85` call tactics (`sym()`, `exact(h)`, `assumption()`, `trivial()`, `simp()`, `contradiction()`, `have(h, P)`, `intro(x)`, `intros(...)`) and updated `CursorProofGoals` / `VerifierGoalEngine.suggest_canonical_tactics` to emit canonical call-syntax suggestions (`suggestedTactics` JSON + human output).
  - Maintained **100.0% full proof coverage** (`428/428` in `packages/taut-compiler/syntax`, `2,865/2,865` in `packages/taut-compiler/verify`, `0 NeedsProofOrSpec`, `0 W0466`) and kept every modified file strictly `<= 1,298 LOC` (below both `S062`'s 1,300 shrink-only line and `H15`'s 1,450 ceiling).
- **Lean 4.36.0 Mechanized Metatheory (`proofs/lean4/Stage3ProofTacticsSoundness.lean`)**:
  - Machine-proved **48 `0-sorry` theorems** (standard axioms `[propext, Quot.sound]` / none only, verified via `lake build Stage3ProofTacticsSoundness && lake setup-file Stage3ProofTacticsSoundness.lean`) covering: canonical call-syntax bijection with `KernelStepIR`, legacy/canonical execution parity, strict `E0459` soundness & completeness, Peano normalizer & subterm rewrite soundness, validity preservation for every tactic rule, empty goals => proved, incomplete/failed script => fail-closed `E0751`, `E0750` `import std.proof` gate, and 0-byte / 0-symbol MIR erasure invariance.

### FTDD 4-Step Reflection (Bugs Caught & Killed by Formal/Parity Gates)
1. **Why prior layers missed them**:
   - **Capture bug in multi-parameter lemma rewriting (`peano_add_comm`)**: Sequential `d85_subst_ident` in a loop caused variable capture when instantiating swapped parameter bindings (`a -> b, b -> a` turned `succ(a + b)` into `succ(a + a)` instead of `succ(b + a)`).
   - **Unchecked `Farkas` UNSAT early-exit in `ptac_hles_imply`**: Checking `goal_le = 1 <= 0` without testing if hypothesis sums already derived `c > 0` missed linear contradictions.
   - **Bare-identifier single-word tactics**: `proof { refl }` parsed into `StExpr(ExIdent("refl"))` inside `st.body` instead of hitting raw fallback capture, which would have slipped past a raw-only `E0459` check.
   - **Caller-only arity guards (`E0410`)**: Checking `st.args.len()` only in `execute_script` left `st.args[0]`/`cargs[0]` unproved locally inside `step_tactic` and `p2_run_proof_stmts_inner` under Stage-3 `--require-full-coverage`.
2. **Invariants that kill each bug class permanently**:
   - Replaced sequential substitution with single-pass capture-free simultaneous substitution (`syntax.d85_subst_many`), locked by `peano_add_comm` canonical/legacy parity regression.
   - Checked `hyp_le.terms.len() == 0 && hyp_le.const_val > 0` uniformly in `ptac_lin_implies_le` for all single, pairwise, and triple linear combinations.
   - Audited BOTH raw fallback blocks AND structured `StExpr(ExIdent)` tactic statements in `D85TacticPolicy.check_proof_block`, backed by `thm_e0459_strict_sound_and_complete` in Lean 4.
   - Added local bounds-safe bindings (`a0`/`a1`, `cargs.len()` guards) and explicit loop invariants, verified by Stage-3 `--require-full-coverage` (`3,293/3,293 = 100.0%`).
3. **Roadmap gaps promoted for `[P0 Cutover]`**:
   - Recorded empirically by `scripts/verify_stage3_cutover_readiness.py` below.

### Empirical Stage-3 Single-Generation Cutover Readiness Matrix (`scripts/verify_stage3_cutover_readiness.py`)
Measured live against freshly built Stage-3 `tautc` (`packages/taut-compiler/driver/cli.taut`, `57,984` proofs verified):

1. **Probe A · `@gpu.graph` Host Fusion (`tests/gpu/check_mlp.py --taut <stage3_tautc> --expect auto`)**:
   - **Status**: `BLOCKED` (exit `1`, `0.181s`).
   - **Verifier blockers on `examples/gpu/linear_relu.taut`**: `E0201` (unqualified enum variants `CpuOnly`/`RequireGpu`), 4× `E0411` (`tensor2d_from_data` lacks postconditions discharging `layer` `requires` on `a.cols == b.rows` and `len(a.data) == a.rows * a.cols`), 2× `E0410` (unguarded `output.data[i]`/`cpu.output.data[i]` indexing).
   - **MIR lowering blocker (`--skip-verify` build)**: `linear_relu` and `two_layer_mlp` both fail `tautc build --skip-verify` with `MIR lowering failed: undefined identifier 'tensor' in 'layer'` / `'model'` (package-qualified module call lowering for `import taut_gpu.tensor`).
2. **Probe B · 6 Legacy Whitespace Tactic Files (Current Coexistence vs Canonical `D-85` Temp Copy)**:

| File | Current (Coexistence) | Current Diags | Canonical `D-85` Copy | `D-85` Diags | Cutover Action Required |
|---|---|---|---|---|---|
| `std/proof/nat.taut` | **PASS** | `none` | **PASS** | `none` | Flip to canonical `D-85` syntax at `[P0 Cutover]` |
| `std/proof/logic.taut` | **PASS** | `none` | **PASS** | `none` | Flip to canonical `D-85` syntax at `[P0 Cutover]` |
| `std/proof/algebra.taut` | **PASS** | `none` | **PASS** | `none` | Flip to canonical `D-85` syntax at `[P0 Cutover]` |
| `std/proof/proof.taut` | FAIL | `E0750` | FAIL | `E0750` | Exempt `std/proof` package itself from `import std.proof` gate when checked standalone |
| `packages/taut-math-proofs/peano_ring.taut` | FAIL | `E0411` | FAIL | `E0411` | Bridge discharged `D85ProofScriptEngine` `proof fn` verdicts into L0 `ensures` accounting (0 `E0751` from tactic engine!) |
| `examples/formal_proofs/math_and_compiler_proofs.taut` | FAIL | `E0459` | FAIL | `E0411` | Replace retired standalone `by { ... }` with `proof { ... }` + bridge `proof fn` script discharge into L0 |

3. **Probe C · Final 42 Allowlist Entries (`packages/taut-gpu/{runtime,tensor}`, `--require-full-coverage --proof-coverage`)**:

| Package | Total Fns | AutoProved | FFI/Unsafe (Cap) | Safe Gaps | Allowlisted | Unlisted Gaps |
|---|---|---|---|---|---|---|
| `packages/taut-gpu/runtime` | 14 | 1 | 8 (`ffi_max=8`) | 5 | 5 | 0 |
| `packages/taut-gpu/tensor` | 60 | 20 | 0 (`ffi_max=0`) | 37 | 37 | 0 |
| **Total** | **74** | **21** | **8** | **42** | **42** | **0** |

- **Exact 3-item `[P0 Cutover]` checklist to reach `0 ALLOWLIST` & single-generation Stage-3 CI**:
  1. Fix package-qualified import lowering in Stage-3 MIR (`import taut_gpu.tensor` -> `tensor.*`) and add `Tensor2D` shape postconditions + qualified enum paths in `examples/gpu/{linear_relu,two_layer_mlp}.taut` so `tests/gpu/check_mlp.py` runs natively on Stage-3 `tautc`.
  2. Discharge the final 42 safe coverage gaps in `packages/taut-gpu/{runtime,tensor}` (5 in `runtime`, 37 in `tensor`) once Stage-3 replaces Stage-0 in GPU CI.
  3. Convert the 6 legacy whitespace tactic files to canonical `D-85` call syntax, exempt `std/proof/proof.taut` from self-import `E0750`, bridge `D85ProofScriptEngine` proof-fn discharges into L0 `ensures`, and flip `D85_STRICT_TACTICS_DEFAULT = true`.

---

## 2026-12-29 · P0 Sprint C2: Extreme Velocity `< 100–200 ms` Incremental Loop (Binary `.tautmeta.bin` + Per-Package `.o` Cache + Immortal `MtText` Perceus RC + `tautd` Warm Daemon)

### 4-Pillar Architecture
1. **Pillar 1 — Compact Binary `.tautmeta.bin` (`TMBC` v1) & `.tautfn.bin` (`TMBF` v1) + Function-Body Incremental Replay (`packages/taut-compiler/driver/verify_tautmeta_bin.taut`)**:
   - Length-prefixed binary wire format with trailing 32-byte raw SHA-256 seal encoding `TautMetaCacheRecord` plus per-function `ProofCoverageEntry` (`fn_name`, `module`, `coverage_status`, `is_ffi`, `proved_clauses`, `needs_proof_clauses`, `body_sha256`, `callee_iface_sha256`).
   - Strictly fail-closed on bad magic/version/truncation/trailing garbage/SHA-256 mismatch; seamless read-fallback to `.tautmeta.json`; `< 50 ms` warm `--proof-coverage` / `--require-full-coverage` replay with zero AST re-scan; function-body incremental replay re-verifying ONLY functions whose `body_sha256` or `callee_iface_sha256` changed.
2. **Pillar 2 — Content-Addressed Per-Package Incremental Native `.o` Cache & Multi-`.o` Link (`packages/taut-compiler/driver/pkg_obj_cache.taut`)**:
   - Assigns shared runtime/std-shim symbols to a single lowest-index owner `.kbc` unit, namespaces per-unit `.rodata` blobs for macOS/Linux/Windows parity, caches each compiled `.o` + fail-closed `.objmeta` SHA-256 sidecar under `<store>/domains/codegen-obj/obj` (or `$CACHE_DIR/pkg_obj`) keyed by `SHA-256(schema | target_triple | opt_level | kova_ver | pkg_kbc_sha256 | symbol_export_mode)`, and links `[cached_dep_0.o, ..., entry.o]` directly on 1-fn entry edits (fail-closed fallback to merged `.kbc`).
   - Integrated end-to-end with `CowStore` (`tautc cache du`, `tautc cache doctor`, and `check <-> build <-> test <-> build` zero-eviction domain isolation).
3. **Pillar 3 — Immortal `.rodata` Negative-Offset (`ptr - 16`) RC Headers for `MtText` Perceus RC (`packages/taut-compiler/mir/*.taut`)**:
   - Prepends `[rc: i64 = -1 (KBC_RC_IMMORTAL), meta: i64 = KBC_OBJ_META_TEXT]` before `.rodata` string payloads (pointing string literals to `blob_base + 16` for zero-wrapper C ABI compatibility) and allocates `16 + len + 1` bytes with `[rc = 1, meta = KBC_OBJ_META_TEXT]` on all heap `Text` constructors (`__mir_text_cat`, `__mir_text_slice`, `__mir_text_from_int`, `__mir_text_from_float`, `__mir_tb_finish`, and C FFI boundary copies for `argv`/`getenv`/`getcwd`).
   - `__mir_text_rc_inc` / `__mir_text_rc_dec` treat `rc < 0` as an instant fixed-point no-op and `free(ptr - 16)` cleanly at `rc == 0`; paired with immortal `OpConstStr` RC elision (`mir_collect_immortal_str_vals`) and D-84-safe single-block RC local SSA promotion (`mir_find_single_blk_rc_locals`) so `L0Verifier__eval_expr_inner` stays comfortably within Kova's `2048 B` recursive-SCC stack frame limit across full `S1 -> S2` self-rebuild.
4. **Pillar 4 — Persistent Warm Compiler Daemon (`tautc daemon start|stop|status` + `--daemon`, `packages/taut-compiler/driver/daemon.taut`)**:
   - 100% Pure-Taut cross-platform atomic mailbox IPC under `$CACHE_DIR/tautd/` with per-user 256-bit auth nonce, PID liveness checks, fail-closed disk-dominates-RAM coherence (re-stating `(mtime_ns, size)` + SHA-256 on every request before serving any RAM entry), and transparent direct fallback when no daemon is running.

### Formal Verification & Empirical Measurements (BEFORE Sprint A `aad06127` vs AFTER Sprint C2)
- **Lean 4.36.0 Metatheory ([`proofs/lean4/Stage3ExtremeVelocityDaemonSoundness.lean`](../proofs/lean4/Stage3ExtremeVelocityDaemonSoundness.lean))**: **33/33 `0-sorry` theorems** covering binary codec bijectivity & tamper rejection, function-body incremental replay soundness, per-package `.o` key completeness & pairwise-disjoint symbol linking, immortal negative-offset `MtText` Perceus RC fixed-point/deallocation safety, and daemon disk-dominates-RAM coherence (`[propext, Classical.choice, Quot.sound]` ONLY; `lake build` & `lake setup-file` exit `0`).
- **Proof Coverage (`--require-full-coverage --proof-coverage`)**: **1,230/1,230 = 100.0%** across all Sprint C2 modules + full `packages/taut-compiler/mir` (`mir`: 1,121/1,121; `verify_tautmeta_bin.taut`: 46/46; `pkg_obj_cache.taut`: 24/24; `daemon.taut`: 37/37; new functions in `verify_tautmeta.taut`: 2/2; `0 NeedsProofOrSpec`, `0 W0466`).
- **Full `S0 -> S1 -> S2` Self-Rebuild**: `tautc-s1` (`7,567 fns`, `59,426` proofs) built `tautc-s2` (`7,744 fns`, `108.4 MB` KBC, `24.5 MB` Mach-O, compiled with Pillar 3 `MtText` Perceus RC) at `--opt O2`, and `tautc-s2 --self-test` passed (`6/6` driver pins) with bit-identical `kbc_sha256` to `S1`.
- **FTDD Executable Regression Suites (94/94 PASSED, ALL `live=0` under Kova)**: `stage3_extreme_velocity_c2_test.taut` (5/5), `mir_test.taut` (70/70), `stage3_verifier_velocity_test.taut` (4/4), `forge_store_jobserver_test.taut` (4/4), `mvs_cow_semantics_test.taut` (6/6), `driver_cli_parity_test.taut` (5/5).

| Workload | BEFORE (`tautc-base`, Sprint A) | AFTER (`tautc-c2`, Sprint C2) | Improvement |
|---|---|---|---|
| `packages/taut-kernel` warm `--require-full-coverage --proof-coverage` | `821.4 ms` / `795.3 ms` | **`25.6 ms` / `24.9 ms`** | **32.5x faster (`< 50 ms`)** |
| 2-pkg workspace (`bench_ws`) warm `--proof-coverage` (file / dir) | `68.1 ms` / `91.4 ms` | **`6.4 ms` / `7.9 ms`** | **10.6x–11.6x faster** |
| 2-pkg 1-fn edit incremental `check` (direct / `--daemon`) | `52.9 ms` | **`42.5 ms` / `25.9 ms`** | **2.04x faster** |
| 2-pkg 1-fn edit incremental `run --daemon` (re-verify + entry `.o` + multi-`.o` link + exec) | `216.9 ms` (build alone) | **`150.3 ms`** (`check+run = 176.2 ms`) | **Inside `< 100–200 ms` loop!** |
| 2-pkg warm daemon RAM hit (`check` / `--proof-coverage` / `run`) | `52.9–91.4 ms` | **`13.1 ms` / `12.0 ms` / `17.8 ms`** | **4x–7.6x faster** |
| 5-pkg scaling (`600 dep fns + entry`, `-O2`) 1-fn edit build | `497.0 ms` | **`431.0 ms` (5/5 dep `.o` hits)** | **1.15x faster** |
| 100k-iter heap `Text` churn peak memory footprint / Max RSS | `18.27 MiB` / `18.72 MiB` | **`1.44 MiB` / `1.91 MiB`** | **12.70x (-92.1%) / 9.82x (-89.8%)** |

### FTDD 3-Question Formal Reflection
1. **Why prior formal layers missed these defects/bottlenecks**:
   - Prior verification proved functional correctness of JSON `.tautmeta.json` and single-`.o` `ObjCowCache` in isolation, without modeling (a) cross-worktree fallback between `.deptautmeta` and binary `.tautmeta.bin`, (b) recursive-SCC static stack-frame amplification when promoting `MtText` into `PerceusPlanner`'s epilogue-dropped `rc_locals` (`L0Verifier__eval_expr_inner` crossed `2048 B -> 2240 B`), and (c) D-84 stack-promotion interaction with single-block RC local SSA promotion (`OpAllocRecord`/`OpListNew`/`OpDynPack` stack pointers must never receive `OpRcInc`/`OpRcDec`).
2. **What invariants kill the entire bug classes permanently**:
   - `Stage3ExtremeVelocityDaemonSoundness.lean` formalizes binary codec bijectivity + fail-closed tamper rejection, function-body incremental invalidation, pairwise-disjoint multi-`.o` symbol ownership, immortal `rc < 0` fixed points + exact `rc == 0` deallocation for negative-offset `MtText`, and disk-dominates-RAM daemon coherence; in MIR, `mir_find_single_blk_rc_locals` statically excludes D-84 stack-promotable allocations and cross-block borrowed children (`DEF-134`), while `CowStore.verify_artifact_file` audits `.tautmeta.bin`, `.tautfn.bin`, and `.objmeta` seals fail-closed in `tautc cache doctor`.
3. **Roadmap gap promoted next**:
   - Promote in-process Kova / multi-`.o` parallel codegen inside `tautd` (eliminating the remaining `~100 ms` `kova` + `ld` subprocess spawn on entry edits) and migrate `.deptautmeta.json` onto the same `TMBC` binary framing so cold/warm 100k-LOC workspace verification stays strictly sub-second.

---

## 2026-12-30 · `[P0 Cutover]` Item 1: Stage-3 `tautc` Native GPU Cutover & Package-Qualified Import Lowering (Unlocks `59/59 LOCKED_100, 0 ALLOWLIST`)

### Root Cause & Cutover Architecture
1. **Stage-0 Blocker Retired**: Frozen Stage-0 (`taut v0.6.1`, `crates/taut-lower/src/linear_graph.rs`) compared byte-exact `FnDecl::eq` spans on 6 GPU functions during `tests/gpu/check_mlp.py`, blocking commit `1864541d` (`packages/taut-gpu/{runtime,tensor}` `59/59 LOCKED_100, 0 ALLOWLIST`) from merging to `main`.
2. **General Stage-3 Package-Qualified Import Lowering (`packages/taut-compiler/mir/lower_import_qual.taut` & `mir/*.taut`)**:
   - Added fail-closed module import alias table (`register_import_alias`, `find_import_alias`, `require_import_qualifier`) rejecting ambiguous alias collisions, local-shadowed module qualifiers, and unbound qualifiers.
   - Added generic default-type parameter resolution (`Tensor2D[DType = Float32]`), 1-arg refinement alias unwrapping (`Positive[Int]`), qualified enum/field/call resolution (`runtime.GraphBackend.MetalBackend`, `tensor.tensor2d_matmul`), `@gpu.graph` qualified fusion rewriting (`lower_gpu_graph.taut`), `MirIntrinKind.MiListDataPtr` (`list_data_ptr`), CFG-valid inline `OpTrap` lowering (`KbcFnBuf.emit_inline_trap`), `Float16`/`BFloat16` scalar parity in `mir_embed.taut`, `OpListFilled` packed-f32 coercion, and live `TAUT_PRINT_STATS=1` Perceus RC accounting (`allocs`, `cow_clones`, `live_objects`) in hosted `main` (`KBC_RT_HELPER_COUNT = 47`).
   - Added enclosing `[workspace]` bundling for standalone files (`examples/gpu/*.taut`), AST `@ffi.c_src`/`@ffi.link` build & link discovery (`FfiBuildAttrs`, `CompileOptions.with_ffi_attrs`, cross-OS `.m`/`-framework`/`-ldl -lpthread`), fail-closed `@verify.lean` build/check certification (`verify_report_certified_by_lean_pins`, `compute_lean_pins_digest`), and bundled dependency boundary coverage gating (`evaluate_bundled_policy_on_parsed`).
3. **GPU Examples, `tests/gpu/check_mlp.py`, & CI Cutover (`.github/workflows/ci.yml`)**:
   - Strengthened `examples/gpu/{linear_relu,two_layer_mlp}.taut` with full `Tensor2D` shape postconditions, `@verify.lean` theorem pins, qualified enum paths, loop invariants, and `main` `ensures` (0 weakened contracts; both hit **2/2 = 100.0%** `--require-full-coverage`).
   - Added `TAUT_GPU_FORCE_CPU=1` override in `packages/taut-gpu/native/linear_relu.m` for live Apple Silicon Metal + CPU dual-backend verification, updated `tests/gpu/check_mlp.py` to drive Stage-3 `tautc` with an isolated per-run cache dir, and wired all 3 CI GPU jobs (`gpu-and-targets-linux`, `macos-metal-pr`, `metal-and-stdlib-macos`) to run `check_mlp.py` natively on Stage-3 `tautc` (overlapping Linux `tautc` build with IREE/Vulkan/QEMU + cached `taut-cache-tautc`, and reusing macOS `$RUNNER_TEMP/tautc` with zero CI wall-time regression).

### FTDD 4-Step Verification Evidence & 3-Question Formal Reflection
- **Lean 4.36.0 Metatheory ([`proofs/lean4/Stage3GpuImportLoweringSoundness.lean`](../proofs/lean4/Stage3GpuImportLoweringSoundness.lean))**: **38/38 public `0-sorry` theorems** (standard axioms `[propext, Classical.choice, Quot.sound]` ONLY; `lake build` & `lake setup-file` exit `0`) covering alias resolution determinism/idempotence/collision/shadow/unbound negative controls, canonical symbol mangling injectivity, qualified enum variant resolution, `@gpu.graph` fusion equivalence, cross-package `Tensor2D` shape preservation, and Perceus RC `live_objects` conservation.
- **Live Rule `A-12` Proof Coverage Ratchet**: **59/59 LOCKED_100 (0 ALLOWLIST, 0 regressions, 0 unlisted gaps)** (`packages/taut-compiler/mir`: 1,147/1,147 = 100.0%; `packages/taut-compiler/driver`: 1,357/1,357 = 100.0%; `packages/taut-gpu/runtime`: 10/18 safe=100.0%; `packages/taut-gpu/tensor`: 60/60 = 100.0%; `examples/gpu/{linear_relu,two_layer_mlp}.taut`: 2/2 = 100.0% each).
- **192-Module `S1 -> S2` Self-Host Compiler Build & Execution (`compiler_selfhost_main.taut`, `--opt O2`)**: `BUILT` (`fns=5403`, `kbc=74,225,410 B`, `gate=GatePassed`) and executed `SELFHOST_COMPILER_OK fns=50 rc_plans=3 kbc_bytes=49856` (catching & fixing two real self-host edge cases: `Enum.Variant.method()` 3-segment receiver disambiguation and self-contained `ws_text_in_list` in `types.taut`).
- **Live GPU Dual-Backend Execution (`tests/gpu/check_mlp.py` on Stage-3 `tautc`)**: Both `linear_relu` and `two_layer_mlp` PASS JIT + AOT on BOTH **Apple Silicon Metal** (`--expect metal`) and **CPU** (`TAUT_GPU_FORCE_CPU=1 --expect cpu`) with `gate=GatePassed`, `coverage=FullCertified`, identical numerical oracle, strict policy, `main() => 0`, and `live_objects=0`.
- **FTDD 3-Question Formal Reflection**:
  1. *Why prior formal layers missed these defects*: Prior MIR tests exercised single-file unqualified imports and never lowered bundled cross-package `@gpu.graph` + `@ffi.c_src` + `OpTrap` inside non-terminal blocks (`gpu_auto_linear_relu`), `Enum.Variant.method()` 3-segment method calls (`CacheDomain.DomainVerifyMeta.label()`), or parallel-shard speculation over `@verify.lean` functions with `.tautfn.bin` caching.
  2. *What invariants kill the entire bug classes permanently*: `Stage3GpuImportLoweringSoundness.lean` locks alias collision/shadow/unbound rejection, qualified enum resolution, `@gpu.graph` fusion equivalence, and `Tensor2D` shape preservation; `KbcFnBuf.emit_inline_trap` structurally guarantees `K_OP_TRAP` is always a KBC block terminator; `compute_lean_pins_digest` + `verify_report_certified_by_lean_pins` enforce fail-closed live-audited 0-sorry Lean pin discharge with automatic cache invalidation on any 1-byte `.lean` edit; and `test_p0_cutover_pkg_qualified_import_lowering_and_neg_controls` locks positive + 6 negative controls in Kova (`live=0`).
  3. *Roadmap gap promoted next*: Complete `[P0 Cutover]` Item 3 (`D-85` canonical call-syntax tactic cutover across the 6 remaining legacy tactic files + `D85_STRICT_TACTICS_DEFAULT = true`) to reach 100% single-generation Stage-3 CI across all language layers.

---

## 2026-12-30 · Flat `proof fn` Body & Auto-Scoped Signature Context (Strict FTDD 4R)

### Design Summary
- **Flattened `proof fn` body**: Inside `proof fn ... { ... }`, the function body itself is directly a canonical D-85 proof tactic block — no outer `proof { ... }` wrapper is required (`PfbFlatTacticBody`).
- **Auto-scoped signature context**: Signature type parameters, value/prop parameters, and `requires` clauses (`requires h: P`, `requires P as h`, and positional `requires P` auto-named `h0`/`_reqN`) are automatically bound in the proof context at entry via `D85Subgoal.from_decl_auto_scoped` (`D85AutoScopeInit`), eliminating redundant leading `intro(...)` on signature binders while preserving `intro(...)` for explicit `forall` / `==>` goal binders.
- **Smooth backwards compatibility & Stage-0 parity**: Legacy wrapped `proof fn ... { proof { ... } }` (`PfbWrappedProofBlock`) continues to work in both legacy explicit-intro mode and unwrapped auto-scoped style; ordinary runtime `fn` / `pure fn` still requires `proof { ... }` or `assert P by { ... }` for local tactics (bare tactics directly in ordinary `fn` fail closed with `E0751`). `std/proof/*.taut` remains untouched so frozen Stage-0 (`v0.6.1`) `taut api check` and `taut check std/proof/*.taut` stay 100% green.
- **Soundness invariants**:
  - `E0750` (`import std.proof` isolation), `E0751` (incomplete/unsound/unknown/`sorry()` tactic fail-closed), `E0459` (canonical D-85 call syntax in strict mode), `E0703` (runtime non-ghost calls to erased `proof fn` rejected via `SafetyChecker.check_proof_fn_runtime_call`), and 0-byte / 0-symbol runtime erasure are strictly preserved.
  - Alpha-renaming in `apply_intro_one` checks BOTH `d85_ctx_mentions_name` AND `syntax.d85_contains_ident(body, name)` (free and inner-bound occurrences) to block variable-capture / shadowing attacks fail-closed.

### Formal Verification & Test Evidence
- **Lean 4.36.0 Metatheory ([`proofs/lean4/FlatProofFnSoundness.lean`](../proofs/lean4/FlatProofFnSoundness.lean))**: **62 public `0-sorry` theorems** (`42` named `thm_*` theorems + `20` proved supporting lemmas; standard axioms `[propext, Classical.choice, Quot.sound]` ONLY; `lake build FlatProofFnSoundness` and `lake setup-file FlatProofFnSoundness.lean` exit `0`).
- **Stage-3 Proof Coverage (`--proof-coverage --require-full-coverage`)**:
  - `packages/taut-compiler/syntax`: **522/522 (100.0%)** (`512 AutoProvedByKernel + 10 ExternalLeanProved`, `NeedsProofOrSpec: 0`, `W0466: 0`).
  - `packages/taut-compiler/verify`: **2,906/2,906 (100.0%)** (`2,879 AutoProvedByKernel + 27 ExternalLeanProved`, `NeedsProofOrSpec: 0`, `W0466: 0`).
- **Kova Executable Suites (`live=0`)**: `packages/taut-compiler/syntax_test.taut` (28/28, `PURE_PARSER_CORPUS: 814/814`) and `packages/taut-compiler/verify/verify_test.taut` / `d85_tactics_test.taut` (153/153, covering 18 flat positive proofs, wrapped backwards-compat parity, and 12 fail-closed negative controls).

### FTDD 3-Question Formal Reflection
1. **Why prior formal layers missed these defects**:
   - Encoding `stepIntroSafe` in Lean 4 surfaced a subtle capture case where checking only free variables in `ctx` still permitted `intro(y)` on `forall x { forall y { x == y } }` to capture inner-bound `y`; separately, `from_decl` treated non-Unit return types like `Int` on ordinary runtime `fn`s as Curry-Howard proposition targets, and `classify_proof_fn_body_with_fns` initially misclassified module-qualified Lean import calls (`my_arith.add_zero(n)`) as flat tactics.
2. **What invariants kill the entire bug classes permanently**:
   - `FlatProofFnSoundness.lean` formally proves capture-free `stepIntroSafe` (`ctxMentionsName` + `formulaMentionsName`), flat-vs-wrapped normalization equivalence & idempotence, auto-scoped `requires` soundness, `E0750`/`E0751`/`E0703` fail-closed guards, and 0-byte erasure; Pure-Taut mirrors these exact guards (`has_prop_ret` gated on `d.is_proof` and non-scalar return types, `is_qualified` exclusion for `mod.fn(...)` calls, and conjunction-splitting `ptac_collect_conjunct_hles` for `omega()`).
3. **Roadmap gap promoted next**:
   - Once CI cuts over exclusively to Stage-3 `tautc` (retiring frozen Stage-0 `v0.6.1` parsing of `std/proof/`), migrate `std/proof/*.taut` theorems from wrapped `proof { intro(...); ... }` to flat auto-scoped `proof fn` syntax in a dedicated cutover PR.

---

## 2026-12-30 · `[P0 Cutover]` Item 3 (Final Cutover Item): Canonical `D-85` Strict Tactics Default (`D85_STRICT_TACTICS_DEFAULT = true`), Fail-Closed `std/proof` Self-Import Exemption & Sound `D85ProofScriptEngine` -> L0 `ensures` Bridge

### Architectural Summary (Completes All 3/3 `[P0 Cutover]` Items -> 100% Stage-3 Cutover Readiness)
1. **All 6 Legacy Whitespace Tactic Files Migrated to Canonical `D-85` Call Syntax**:
   - `std/proof/nat.taut`, `std/proof/logic.taut` (constructive Curry-Howard `modus_ponens`), `std/proof/algebra.taut`, `std/proof/proof.taut`: migrated to canonical `D-85` call syntax while preserving 100% compatibility with BOTH frozen Stage-0 (`taut api check` 2,288/2,288 baseline symbols + Stage-0 `taut check std/proof/*.taut` 7/7 PASS) AND Stage-3 `tautc`.
   - `packages/taut-math-proofs/peano_ring.taut`: all 9 `proof fn` theorems migrated to canonical `D-85` call syntax (`intros(...)`, `induction(...)`, `rewrite(...)`, `refl()`, `cases(...)`, `split()`, `exact(...)`, `apply(...)`, `assumption()`); 14 non-L0 ghost lemmas in sibling `packages/taut-math-proofs/{algebraic_structures,number_theory,proof_kernel_ref,sequences_and_order}.taut` pinned to `0-sorry` Lean 4.36.0 theorems; CI (`.github/workflows/ci.yml`) cut over to verify and execute `packages/taut-math-proofs` + all 6 `D-85` proof files natively on Stage-3 `tautc` while keeping Stage-0 workspace audit/export/verify (`taut pkg audit --workspace`, `taut pkg export-repo`, `taut pkg verify`) and all other 10 workspace members 100% green.
   - `examples/formal_proofs/math_and_compiler_proofs.taut`: Section 5 migrated from retired standalone `by { ... }` to flat canonical `D-85` `proof fn` bodies (`kernel_add_zero_right`, `kernel_add_succ_right`) and all 7 non-L0 Sections 1/3/4 theorems (`sqrt2_even_step`, Hutton's Razor `lemma_exec_append` / `theorem_compiler_correct`, Insertion Sort `lemma_insert_sorted` / `theorem_isort_sorted` / `lemma_insert_count` / `theorem_isort_permutation`) pinned to genuine `0-sorry` Lean 4.36.0 theorems so BOTH `tautc check` AND `tautc test` pass cleanly end-to-end.
2. **Fail-Closed Defining `std/proof` Package Self-Import Exemption (`E0750`)**:
   - Added `VerifyOptions.is_defining_std_proof_pkg` (default `false`) wired through `Resolver`, `L0Verifier`, `ProofStepGate.check_std_proof_gate_with_verdicts_in_pkg`, `DepP3NatBridge.check_p3_std_proof_gate_in_pkg`, `SorryTaintAnalyzer.analyze_program_in_pkg`, and all driver check/coverage/export/cache entrypoints.
   - Driver identity gate `LeanDepDiskLoader.is_defining_std_proof_path_pure` / `is_defining_std_proof_target` validates canonical `std/` root (`StdDiscovery.find_std_root`), exact directory equality (`<abs_std>/proof`), `.taut` extension, zero `..` segments (`has_dotdot_segment`), zero symlinks (`fs.readlink`), and `proof.taut` presence — failing closed (`E0750`) on spoofed `/tmp/.../std/proof/proof.taut`, sibling prefix `std/proof_evil/`, nested subdirs, `..` traversal, and symlinks.
3. **Sound `D85ProofScriptEngine` -> L0 `ensures` Verdict Bridge & 5 Soundness Defects Fixed**:
   - Introduced `D85VerifiedFnVerdict` with fail-closed `.is_sound_complete_discharge()` (`!fn_name.is_empty() && script_ok && remaining_goals == 0 && !used_sorry && steps_executed > 0 && policy_clean && !has_block_failure`) and `upgrade_proved_proof_fns_verdicts`.
   - Fixed 4 soundness/completeness defects uncovered in `packages/taut-compiler/verify/proof_steps_expr.taut`:
     1. Multi-block partial-pass bypass (block #1 pass bridged even when block #2 failed or used `sorry()`).
     2. `E0459` policy-error bridge bypass (discharged `ensures` even when `d85_errs` flagged retired syntax in the same decl span).
     3. Over-broad `E0411` stripping (previously dropped any `E0411` containing `` `fn` `` instead of strictly `` `ensures` postcondition on `fn` ``) and missing `l0.fn_safety_summaries` synchronization.
     4. Non-`proof fn` single-proof-block completeness gap (`non_proof_fn_eligible_for_bridge` strictly requires `body.len() == 1`, `Unit`/`()` return, and zero `result` mentions in `ensures`).
   - Fixed 1 pre-existing Sprint C2 cross-policy cache-poisoning defect in `packages/taut-compiler/driver/verify_tautmeta_bin.taut` & `verify_fine_cache.taut` (`latest_pkg_pointer_key` upgraded to `tmbin-latest-v2` incorporating `lp_scope = pkg_tautmeta_key(target_key, strict_overflow, max_z3_per_fn, ext_dep_sha, pkg_emb_sha, "")` + bumped `VERIFY_CACHE_COMPILER_VER = "0.8.3"` so cross-policy `strict_overflow` / Lean-pin / `.taut.sig` flips never replay stale seeds).
4. **Default Strict `D-85` Cutover (`D85_STRICT_TACTICS_DEFAULT = true`)**:
   - Flipped `D85_STRICT_TACTICS_DEFAULT = true` in `packages/taut-compiler/syntax/parser_stmt.taut` (updated `docs/DECISIONS.md` `D-85`), rejecting legacy whitespace tactics (`intro n`, `refl`, `rewrite ih`) by default with `[E0459]` across the compiler.

### FTDD 4-Step Verification Evidence & 3-Question Formal Reflection
- **Lean 4.36.0 Metatheory ([`proofs/lean4/P0CutoverD85StrictSoundness.lean`](../proofs/lean4/P0CutoverD85StrictSoundness.lean))**: **67 public `0-sorry` theorems** (69 total incl. 2 private arithmetic helpers; standard axioms `[propext, Classical.choice, Quot.sound]` ONLY; `lake build P0CutoverD85StrictSoundness` & `lake setup-file P0CutoverD85StrictSoundness.lean` exit `0`) covering: 8 Red-Formal constructive counterexamples, 11 `D85_STRICT_TACTICS_DEFAULT = true` (`E0459`) theorems, 11 fail-closed `std/proof` exemption (`E0750`) theorems, 11 `D85VerifiedFnVerdict` bridge soundness & clause-conservation theorems, 5 zero-byte erasure / Curry-Howard theorems, 7 `@verify.lean` proofs for `examples/formal_proofs/math_and_compiler_proofs.taut`, and 14 `@verify.lean` proofs for `packages/taut-math-proofs/*.taut`.
- **Live Rule `A-12` Proof Coverage Ratchet (`tautc` v0.8.3)**: **59/59 LOCKED_100 (0 ALLOWLIST, 0 regressions, 0 unlisted gaps)** (`syntax`: 522/522 = 100.0%; `verify`: 2,914/2,914 = 100.0%; `driver`: 1,386/1,386 = 100.0%; `taut-math-proofs`: 30/30 = 100.0%).
- **Empirical Stage-3 Cutover Readiness Matrix (`scripts/verify_stage3_cutover_readiness.py`)**: Probe A (`@gpu.graph` `check_mlp.py`): **PASS**; Probe B (all 6 migrated files in repo): **6/6 PASS** (with temp out-of-tree copy of `proof.taut` rejected `E0750` fail-closed); Probe C (`taut-gpu/{runtime,tensor}`): **0 safe gaps / 0 allowlisted**.
- **Executable Regression Suites (`live=0`, Kova)**: `syntax_test.taut` (28/28, `PURE_PARSER_CORPUS: 828/828`), `verify/d85_tactics_test.taut` (154/154), `driver/layer3_p1_test.taut` (5/5 incl. `test_p0_cutover_item3_defining_std_proof_path_identity_fail_closed`), `driver/driver_test.taut` (`test_v07_stale_cache_soundness_negative_controls`, `test_c2_pillar1_*`, `test_skill_gold_gate_*`, `test_taut_kernel_all_19_modules_*`, `test_wave_t5_gate_c3_*`), `tautc skill --verify-examples` (23/23), `tautc test` on `math_and_compiler_proofs.taut` (1/1) & `math_proofs_test.taut` (4/4), Stage-0 `taut api check` (2,288/2,288) & `std/proof/*.taut` (7/7), `audit_hygiene.py` (`H1–H25`), `lint_style` (`0` new violations), `sync_site.py --check`.
- **FTDD 3-Question Formal Reflection**:
  1. *Why prior formal layers missed these defects*: Prior `D-85` tests checked single-block `proof fn`s under permissive coexistence (`D85_STRICT_TACTICS_DEFAULT = false`), missing multi-block partial-pass bridging, `E0459` policy-error bridging, over-broad `E0411` stripping, and non-`proof fn` single-block bridging; separately, Sprint C2's `Stage3ExtremeVelocityDaemonSoundness.lean` modeled source edits under a fixed verification policy, missing cross-policy (`strict_overflow` / Lean-pin / `.taut.sig`) replay poisoning through `latest_pkg_pointer_key`.
  2. *What invariants kill the entire bug classes permanently*: `P0CutoverD85StrictSoundness.lean` formally encodes all 8 Red-Formal counterexamples and proves IFF bridge soundness (`D85VerifiedFnVerdict.is_sound_complete_discharge`), canonical path-identity `E0750` fail-closure, and strict `E0459` rejection; in the driver, `tmbin-latest-v2` binds every `latest_*.tautmeta.bin` pointer to `lp_scope = pkg_tautmeta_key(..., "")` (all verification policy & external dependency hashes), permanently blocking cross-policy replay poisoning, verified live by `test_v07_stale_cache_soundness_negative_controls`.
  3. *Roadmap gap promoted next*: With all 3 `[P0 Cutover]` items complete (`59/59 LOCKED_100, 0 ALLOWLIST`, `@gpu.graph` native on Stage-3, and `D85_STRICT_TACTICS_DEFAULT = true`), proceed to full Stage-3 default CI cutover (retiring remaining Stage-0 `check`/`test` steps once Stage-3 `tautc` `test` harness preserves sibling `@verify.lean` attributes natively).

---

## 2026-12-30 · `D-89`: Unified 4-Signature `main()` Return Contract & Inline `for`-Range Bound Hoisting (Strict FTDD 4R)

### Design Summary
- **Closed `@ffi.repr(UInt8)` Classification (`verify/main_return.taut`, `mir/main_return.taut`, `0` `_ =>` wildcards per `H22`)**:
  - Top-level executable `fn main()` return types classify exhaustively into `MainUnit` (`fn main()` / `fn main() Unit` -> `0i32`), `MainInt` (`fn main() Int`/`Int64`/`Int32` -> `code.as(Int32)`), `MainResultUnit` (`fn main() Result[Unit, E]`, hosted only), `MainResultInt` (`fn main() Result[Int|Int32, E]`, hosted only), and `MainInvalid` (compile-time fail-closed `E0205` in both `PureVerifier.check_parsed_all_with_sig_fns` and `PureVerifier.begin_incremental`, plus MIR/KBC fail-closed guards).
  - Hosted `Result[Unit|Int, E]` `main()` renames user `main` to internal `__taut_user_main` (`is_noinline = true`) and synthesizes hosted C `main() -> Int32` BEFORE `PerceusPlanner`, dispatching `Ok` (`0` / `code.as(Int32)`) vs `Err(e)` (`stderr` via `__mir_os_write_fd(2, ...)`: direct `Text`, `to_text`/`display`/`message`/`name`, scalar `Int`/`Float`/`Bool`, or `"error: main returned Err\n"`, exiting `1i32`) with automatic Perceus epilogue drops (`live_objects == 0` on both `Ok` and `Err` paths prior to `TAUT_PRINT_STATS=1`).
  - Freestanding / `--no-runtime` builds accept strictly `Unit` and `Int`/`Int32` and reject `Result[...]` fail-closed (`E0205` + KBC emitter guard); `impl`/`trait` methods named `main`, `extern fn main`, `@test`, `@ffi.export`, and `ghost`/`proof` declarations are exempt.
- **Bonus Ergonomic Synergy (`verify/l0_for_hoist.taut` + `verify/l0_loops.taut`)**:
  - Hoists verified pure callee `ensures` relational bounds (`hi - target <= d`) and container-length bounds (`eq_len`/`le_len`) from `for i in lo..expr.method()` upper bounds into the loop index scope (shifting `d - 1` strictly for exclusive `..`, preserving `d` for `..=`, and invalidating whenever the loop body write set conflicts with `target`), allowing `for i in 0..view.len_u8()` to verify `0 <= i && i < view.byte_len` directly at `--require-full-coverage`.

### Formal Verification & Executable Regression Evidence
- **Red-Formal Baseline Reproduction (`main@84dbca31`)**:
  - `fn main() Result[Unit, Text]` returning `Ok(())` or `Err("boom")` silently compiled and exited with raw truncated pointer code **`208`** (empty stderr, leaking `Result`); `fn main() Float` and `fn main() Text` passed `check` (`rc=0`); inline `for i in 0..v.len_u8()` failed with `E0411`.
- **Lean 4.36.0 Metatheory ([`proofs/lean4/MainReturnContractSoundness.lean`](../proofs/lean4/MainReturnContractSoundness.lean))**: **62/62 `0-sorry` theorems** (`lake build MainReturnContractSoundness` & `lake setup-file` exit `0`; standard axioms `[propext, Classical.choice, Quot.sound]` ONLY) covering exhaustive `MainReturnKind` classification, hosted/freestanding/non-entry isolation, exact wrapper exit-code & stderr semantics, Perceus `live_objects == 0` conservation, `for`-range bound hoisting (+ inclusive/mutation negative controls), and 8 Red-Formal counterexamples.
- **Stage-3 Proof Coverage (`--proof-coverage --require-full-coverage`, `0 NeedsProofOrSpec`, `0 W0466`)**:
  - `packages/taut-compiler/verify`: **2,925/2,925 (100.00%)** (`2,898 AutoProvedByKernel + 27 ExternalLeanProved`).
  - `packages/taut-compiler/mir`: **1,159/1,159 (100.00%)** (`1,145 AutoProvedByKernel + 14 ExternalLeanProved`).
  - `packages/taut-compiler/driver`: **1,384/1,384 (100.00%)** (`1,376 AutoProvedByKernel + 8 ExternalLeanProved`).
- **Live Native Execution (`tautc build` + `TAUT_PRINT_STATS=1`)**: All 10 positive native binaries (`fn main()`, `fn main() Unit { () }`, `fn main() Int`, `Result[Unit, Text]` `Ok`/`Err` via `?`, `Result[Int, MyErr/DispErr/OpaqueErr]` `Ok`/`Err`, and `for i in 0..v.len_u8()`) passed with exact exit codes, exact `stderr`, and **`live_objects=0`**; all 4 compile-time negative controls (`Float`, `Text`, `Result[Text, Text]`, `--no-runtime Result[Unit, Text]`) failed closed with `E0205`.

### FTDD 3-Question Formal Reflection
1. **Why prior formal layers missed these defects**:
   - Three pre-existing compiler/cache defects surfaced directly under live FTDD testing:
     1. `kbc_emit.taut` / `kbc_mcu32_emit.taut` returned hardcoded `vid = 0` for `OpConstUnit`, which aliased `%__mir_ret_epilogue`'s block parameter `vid = 0` in 0-param functions using `?` + `Ok(())` and violated Kova SSA dominance.
     2. `verify/resolve_expr.taut` and `verify/types.taut` lowered 0-arity `()` (`ExTuple`/`TyTuple` with `args.len() == 0`) to `TyTuple` instead of `TyUnit`, rejecting `fn main() Unit { () }`.
     3. `verify_tautmeta_bin.taut`'s `latest_pkg_pointer_key` (`tmbin-latest-v1`) keyed only on `(target_path, target_key)`, replaying `strict_overflow = false` / hosted seeds across `strict_overflow = true` / `--no-runtime` checks and poisoning content-addressed `fns/` + `tautmeta/` entries.
2. **What invariants kill the entire bug classes permanently**:
   - Materializing a fresh `const_int 0` inside the active block for `OpConstUnit` guarantees local SSA dominance (`const_unit_fresh_def_dominates_same_block`); mapping 0-arity `ExTuple`/`TyTuple` to `TyUnit` unifies `()` and `Unit` across expressions and signatures; scoping `latest_pkg_pointer_key` (`tmbin-latest-v2`) to the full policy digest (`strict_overflow`, `max_z3_per_fn`, `ext_dep_sha`, `pkg_emb_sha` incl. `no_runtime` and Lean pins) plus bumping `VERIFY_CACHE_COMPILER_VER` to `"0.8.3"` (`policy_scoped_latest_bundle_isolates_policy`) permanently kills cross-policy cache replay.
3. **Roadmap gap promoted next**:
   - Promote `[P0 Cutover]` Item 3 (`D-85` canonical call-syntax tactic cutover & `D85_STRICT_TACTICS_DEFAULT = true`) and extend `for`-range bound hoisting to chained offset expressions (`0..view.len_u8() - k`) under L0 overflow-free guards.

---

## 2026-12-30 · `D-90`: Short Lowercase Machine Primitives, 4-Rule Machine↔Math Bridge & Default-ON Coherence/Vacuity Guards (Strict FTDD 4R)

### Design Summary
- **Phase-1 Dual-Accept Short Lowercase Machine Primitives (Zero New Lexer Hard Keywords; `D-01` Locked at 35)**:
  - Resolved all 19 lowercase machine scalar spellings (`int`↔`i64`↔`Int`/`Int64`, `i8`..`i32`, `isize`, `u8`↔`byte`↔`UInt8`/`Byte`, `u16`..`u64`, `usize`, `float`↔`f64`↔`Float`/`Float64`, `f16`, `bf16`, `f32`, `bool`, `char`) purely in the type resolver (`verify/`), comptime (`comptime/`), MIR/KBC (`mir/`), model-checker, and header emitter (`driver/`).
  - Because zero hard lexer keywords were added, variable and field identifiers such as `let int = 42` or `pub byte u8` remain completely unambiguous in expression positions; composites (`Text`, `List`, `Map`, `Option`, `Result`, `Bytes`, `Ptr`, `MutPtr`, `Unit`) stay PascalCase; and `D-89` `main()` return validation/wrapping supports `Result[int, Text]` identically to `Result[Int, Text]` with 0-overhead machine lowering (`live_objects == 0`).
- **Uppercase 0-Byte Mathematical Ghost Types (`Nat`, `MathInt`, `Rat`, `Real`, `Prop`) & 4-Rule Machine↔Math Semantics (`verify/math_machine_bridge.taut`)**:
  - **Rule 1**: Automatic exact two's-complement / unsigned range axioms (`i8` in `[-128, 127]` ... `u64` non-negative, `char` in `[0, 1114111]`) seeded into L0 for all lowercase and legacy machine scalars.
  - **Rule 2**: Specification expressions (`requires`/`ensures`/`invariant`/`assert`) evaluate arithmetic in unbounded mathematical $\mathbb{Z}$ (`in_ghost = true`, zero spurious narrow overflow traps on `assert a + b <= 510` for `u8`), while bitwise ops and `wrapping { ... }` / `Wrapping[T]` preserve exact `BitVec w`.
  - **Rule 3**: Runtime arithmetic on `i*`/`u*` emits explicit bounded overflow checks discharged automatically when Rule-1 axioms + `requires` suffice and failing closed with `E0412` when overflow is possible.
  - **Rule 4**: One-way lossless promotion (`u* -> Nat`, `i*/u* -> MathInt`, L0-proved `i* >= 0 -> Nat` failing closed with `E0413` when unproved) in `ghost`/`proof`/contract contexts; runtime signatures, bindings, returns, control flow, records, and non-`@proof.inductive` enums referencing `Nat`/`MathInt`/`Rat`/`Real`/`Prop` fail closed with **`E0703`** and erase to **0 bytes / 0 symbols** in MIR/KBC.
- **Default-ON Anti-Hijacking Coherence Guard (`E0506`, `verify/coherence_guard.taut`)**:
  - Wired ON by default into BOTH `PureVerifier.check_parsed_all_with_sig_fns` and `PureVerifier.begin_incremental` (`run_d90_guards`): rejects fail-closed (`E0506`) any user/local/orphan `impl` redefining core arithmetic/equality/ordering/literal traits (`FromIntLit`, `FromFloatLit`, `Eq`, `PartialEq`, `Ord`, `PartialOrd`, `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `BitAnd`, `BitOr`, `BitXor`, `Bitwise`, `Zero`, `One`) on any built-in scalar (lowercase or legacy), `Text`, `Unit`, or mathematical type (`Nat`/`MathInt`/`Rat`/`Real`/`Prop`), including through transparent `alias` indirection, inherent literal/operator overrides, top-level/local `from_int_lit`/`from_float_lit`/`of_nat`, and built-in limit constant shadowing (`INT64_MAX`, etc.). Nominal `type` wrappers (`pub type Meter = int`) remain allowed.
- **Default-ON Fast `requires` Vacuity / Contradiction Guard (`E0415`, `verify/requires_vacuity.taut`)**:
  - Wired ON by default alongside Coherence Guard: runs a zero-Z3 L0 satisfiability/contradiction pass combining all `requires` clauses with Rule-1 parameter type bounds (using honest open upper bounds for `u64`/`usize(64)`/`Nat`, typed `VacNeConst`/`VacNePair` disequalities, interval intersection, difference-graph bound propagation, Bellman-Ford negative-cycle refutation, and boolean atom polarity checks) across all functions, methods, and `proof fn`s (preventing vacuous `ensures false` proofs).

### Formal Verification & Executable Regression Evidence
- **Lean 4.36.0 Metatheory ([`proofs/lean4/D90PrimitivesCoherenceSoundness.lean`](../proofs/lean4/D90PrimitivesCoherenceSoundness.lean))**: **74 `0-sorry` theorems** (`72` public + `2` private; standard axioms `[propext, Classical.choice, Quot.sound]` ONLY; `lake build D90PrimitivesCoherenceSoundness` & `lake setup-file` exit `0`) covering 4 Red-Formal counterexamples (`0 == 1` local `FromIntLit` hijack, contradictory `requires` proving `ensures False`, unchecked `i8` overflow, ghost `Nat` runtime leakage), canonical 18-scalar bijection, exact Rule-1 bounds, Rule-2/3 wrap-vs-overflow bridging, Rule-4 promotion + `E0703` barrier + 0-byte erasure, Coherence Guard `0 ≠ 1` preservation, and `requires` vacuity / Bellman-Ford negative-cycle soundness.
- **Stage-3 Live Function-Level Proof Coverage (`--proof-coverage-json`, `0 NeedsProofOrSpec`, `0 W0466`)**:
  - `packages/taut-compiler/verify`: **3,008 / 3,008 (100.00%)** (`2,981 AutoProvedByKernel + 27 ExternalLeanProved`).
  - `packages/taut-compiler/mir`: **1,162 / 1,162 (100.00%)** (`1,148 AutoProvedByKernel + 14 ExternalLeanProved`).
  - `packages/taut-compiler/driver`: **1,385 / 1,385 (100.00%)** (`1,377 AutoProvedByKernel + 8 ExternalLeanProved`).
  - **Combined**: **5,555 / 5,555 (100.00%)** (`0 NeedsProofOrSpec`).
- **198-Module Self-Host Verification (`compiler_selfhost_main.taut`, Stage-3 `tautc check`)**: `PASS (l0_proofs=23272, farkas=18993, bv=1373, clauses_proved=3218)` with **0 diagnostics** and **0 false positives** from Default-ON Coherence & Vacuity Guards across all 5,330 functions.
- **Live Native Stage-3 Kova Execution (`FullCertified`, `TAUT_PRINT_STATS=1`)**: `d90_e2e.taut` (`fn main() Result[int, Text]` exercising all 16 lowercase primitives, `let int = 10`, Rule 1/2/3/4 + `ghost { Nat / MathInt }`) compiled & ran with `D90_LIVE_NATIVE_E2E_OK=154`, `main() => 42`, exit `42`, and **`live_objects=0`**; **11/11** Stage-3 adversarial negative controls failed closed with exact expected codes (`E0506`, `E0415`, `E0412`, `E0703`, `E0413`).
- **Pure-Taut Unit Suites (`live=0`, Kova)**: `verify_test.taut` (**155/155**), `mir_test.taut` (**73/73**), `comptime_test.taut` (**62/62**), `layer3_p3_test.taut` (**7/7**), targeted `driver_test.taut` D-90/D-89 (**2/2**).
- **Hygiene, Ratchet & Style Gates**: `audit_hygiene.py` (`H1–H25`) PASSED, `audit_proof_coverage_ratchet.py --self-test --check-ratchet` PASSED (`59/59 LOCKED_100, 0 ALLOWLIST`), `taut api check` PASSED (`2,288/2,288`), `sync_site.py --check` PASSED (`35` lexer keywords), `taut fmt --check` PASSED, `lint_style --changed-since fbe66969 --strict --deny-warnings` PASSED (**0 new/modified violations** across 59 changed files).

### FTDD 3-Question Formal Reflection
1. **Why prior formal layers missed these defects**:
   - Five pre-existing compiler/verifier gaps surfaced directly under live Stage-3 FTDD execution:
     1. `l0_eval_stmt.taut` checked narrow integer overflow without checking `self.in_ghost`, and `StAssert` evaluated predicates with `self.in_ghost == false`, causing `assert a + b <= 510` on `u8` to emit spurious `E0412` traps instead of mathematical $\mathbb{Z}$ (Rule 2).
     2. `l0_checker.taut:889` skipped `ensures` whenever `env.is_unreachable()` and `l0_checker.taut:603` returned early for bodyless `proof fn`s, silently allowing vacuous `requires false; ensures false` proofs to pass.
     3. Stage-3 CLI `tautc check` runs `PureVerifier.begin_incremental` rather than `check_parsed_all_with_sig_fns`; running live CLI adversarial negative controls immediately caught that both entry points must call one shared `run_d90_guards` helper.
     4. `MathMachineBarrierChecker` initially gated `DkEnum` only on `!d.is_ghost` without `!d.is_proof && !attrs_has(d.attrs, "proof.inductive")`, which `layer3_p3_test.taut` immediately caught on `@proof.inductive pub enum Le[m: Nat, n: Nat] : Prop`.
     5. In `L0Verifier.eval_stmt_let_var`, locals bound from tuple projections (`let idx = xs[i].0`) lacked `b_is_int` tagging, causing L0 to miss `if idx >= 0 && idx < xs.len()` narrowing; replacing anonymous `(Int, Int)` tuples with nominal `VacNeConst`/`VacNePair` records eliminated all 4 SMT/E0410 obligations cleanly.
2. **What invariants kill the entire bug classes permanently**:
   - Routing all D-89/D-90 program guards through one canonical `run_d90_guards` invoked by BOTH `check_parsed_all_with_sig_fns` and `begin_incremental` prevents batch-vs-incremental verifier drift; `D90PrimitivesCoherenceSoundness.lean` locks the 18-scalar bijection, 4-rule math↔machine bridge, Coherence Guard `0 ≠ 1` preservation, and Bellman-Ford vacuity soundness with 74 `0-sorry` theorems; and `VERIFY_CACHE_COMPILER_VER` bump (`"0.8.3"` → `"0.8.4"`) invalidates pre-D-90 verification caches.
3. **Roadmap gap promoted next**:
   - Advance `D-90` Phase 2 (rolling `v0.9.1-seed` bootstrap cutover + optional `lint_style` migration rule promoting lowercase machine scalars across `std/` and `packages/` once the frozen Stage-0 seed is upgraded) and add `ExTupleIdx` integer type-tag propagation in `verify_incr.taut` so tuple projections narrow directly in L0.

---

## 2026-12-31 · `D-90` Zero-Legacy `tautc-next` (`v0.9.0-next`) Cutover & Pure-Taut Monorepo Migration (Strict FTDD 4R)

### Design Summary
- **Hard Zero-Legacy Rejection (`E0460`, `verify/zero_legacy_guard.taut` + Pre-Comptime Driver Gate)**:
  - Retired ALL 18 legacy PascalCase machine primitive spellings (`Int8..Int64`, `ISize`, `UInt8..UInt64`, `Byte`, `USize`, `Float`, `Float16`, `BFloat16`, `Float32`, `Float64`, `Bool`, `Char`) everywhere AND runtime `Int` outside mathematical/proof contexts (`proof fn`, `proof { ... }`, `ghost`, `SpecView[...]`, `assert ... by { ... }`, `@proof.inductive`, `std.proof.*`).
  - Wired `ZeroLegacyPrimGuard.check_program` both inside `PureVerifier` AND inside `CompilerPipeline.expand_source_to_parsed_for_target` BEFORE `comptime` folds `.type.size` or `comptime { ... }` blocks, preventing comptime constant folding from erasing legacy type names before verification.
  - Fixed **DEF-395** (static scalar method dispatch for canonical lowercase `f32.from_bits`, `f64.from_bits`, `float.parse_lossy`, `float.sqrt`, `u64.MAX`, `u8.type.size`, etc.), updated `Ty.display_name()` and `comptime/expand.taut` eager macro parameter matching, and updated `tautc --version` to `tautc 0.9.0-next (Pure-Taut Stage-3, D-90 zero-legacy)`.
- **100% Pure-Taut Monorepo Migration & Self-Hosted Tooling**:
  - Migrated all `.taut` files across `std/`, `packages/`, `tools/`, `apps/`, `examples/`, and `tests/` via `lint_style --migrate-d89 --fix` (Pass-2 `0` diffs, `0` `S068` violations across `1,057` files) plus embedded Taut test snippets across compiler tests (preserving explicit `E0460` negative controls).
  - Upgraded Stage-3 MIR stdlib shims (`std.os.path`, `collections.Set`/`sort_text`/`Map.contains_key`, `std.testing`, `text.join_text`, `Text.{find_from, find_byte, count_byte, trim_start, repeat, replace_first}`, `TextBuilder.push_slice`, `fs.symlink`, `Bytes.{filled, zeroed, write_u32_le}`, and RFC-8259 UTF-16 JSON surrogate pair decoding) so `tools/audit_hygiene`, `tools/sync_site`, and `tools/sync_skills` compile and pass natively on Zero-Legacy Stage-3 with zero Stage-0 dependency.
- **Pure-Taut Formal Proofs (`0` Handwritten `.lean` Files)**:
  - Authored `packages/taut-compiler/verify/proofs/d90_zero_legacy_cutover_proofs.taut` (`8/8 AutoProvedByKernel = 100.0%`) encoding Red-Formal dual-accept counterexamples and Green-Formal exhaustive `E0460` partition invariants, replayed via both `taut-kernel` (`--solver kernel`, `16/16`) and `taut-lean --strict` (`--solver taut-lean`, `17` audited files, strict-zero-axiom, `0` open goals).

### Verification Evidence
- **True Zero-Legacy `S1 -> S2 -> S3` Bit-Exact DDC Fixed Point (`FullCertified`, `GatePassed`, `fns=9321`)**:
  - `S2 == S3` `kbc_sha256 = 190ae92c550cde0a90a120a29a159ce0519c93e140dbd95742cab0c4ab8a4300` (`121,809,174 B`)
  - `S2 == S3` `obj_sha256 = 395a6311f230609516f31de8d223000599b139577e8527461250fbcd6a4e5071` (`29,635,596 B`)
  - `S2 == S3` Mach-O `__TEXT,__text` SHA-256 `= 8654f85309912224f27e95fc32c3626e7001429d1d18fb04e1b93f40d20a384d`
  - `S2 --self-test` & `S3 --self-test`: `PASS` (`6/6 driver pins`, `kbc_sha256 = 6cad835609b68a72fa30766642a164216af9d6709c1c5ffdc43b2324b5781c2d`).
- **Adversarial & Regression Gates on Final `S3`**:
  - **25/25 `E0460` Negative Controls PASS** (all 18 retired PascalCase machine primitives, runtime `Int`, `.as(Int64)`, `Int64.MAX`, `Float.parse_lossy`, `UInt8.type.size`, `comptime { let x Int64 = 1 }`, `@ffi.repr(UInt8)`).
  - **DEF-395 + Mathematical `Int`/`Nat`/`Real` + User `Rat` + `TokKind.Int` Positive Control PASS (`100%`)**.
  - **59/59 `LOCKED_100` Ratchet (`audit_proof_coverage_ratchet.py --verify-live`)**: PASS (`0` regressions, `0` `NeedsProofOrSpec`, `0` `ALLOWLIST`).
  - **Pure-Taut Unit Suites (`live_objects=0`)**: `verify_test.taut` (**168/168**), `loader` (**13/13**), targeted `mir_test.taut` D-90 + core MIR (**9/9**), `syntax_test.taut` (`PURE_PARSER_CORPUS` **877/877**, D-85/L1B **3/3**), `taut-kernel` proof/audit/mutate suites (**PASS, `live_objects=0`**).
  - **Repository Gates**: `audit_hygiene.py` (`H1–H26`) PASS, `sync_site.py --check` PASS (`182` error codes incl. `E0460`), `sync_skills --check` PASS (`7` skills, `0` drift), `tautc-next api check --std std` PASS (`2,288/2,480`), `tautc-next skill --verify-examples` PASS (`23/23`), `lint_style --migrate-d89` PASS (`0` violations across `1,057` files).

### FTDD 3-Question Formal Reflection
1. **Why prior formal layers missed these defects**:
   - Four subtle cross-layer interactions surfaced directly under live zero-legacy Stage-3 FTDD verification:
     1. **Comptime folding before `ZeroLegacyPrimGuard`**: `UInt8.type.size` and `comptime { let x Int64 = 1 }` were constant-folded by `comptime` into literal integers BEFORE `PureVerifier` saw the AST, letting legacy primitive names slip past `E0460` under `tautc check`.
     2. **Monolithic bundle AST-depth interaction with `l0_scc_field.taut`**: Extending `std_shim_collections_fast_src()` in `mir/lower_std_extra_shims.taut` created a 167-deep `++` string-concatenation AST chain (`> 128`), tripping `expr_may_mutate_any_field`'s fail-closed `depth > 128` guard inside `prog_has_external_field_mutation` during full-compiler `cli.taut` verification and invalidating all 175 `L0Verifier` methods' cut-set termination proof even though `verify/` and `mir/` each verified 100% independently.
     3. **`effects.taut` 64-depth `++` cap**: Long `++` chains (`> 64`) in MIR shim builders fail closed as `has_io = true`, silently disqualifying private helpers from `TransparentPureDef`.
     4. **Comptime eager macro parameter check (`expand.taut:418,541`)**: Matched only `"Int" | "Bool" | "Float"` rather than `ct_canonical_prim_name(pty)`, risking lazy quoting of lowercase scalar macro arguments.
2. **What invariants kill the entire bug classes permanently**:
   - Running `ZeroLegacyPrimGuard.check_program` in `CompilerPipeline.expand_source_to_parsed_for_target` right before comptime expansion guarantees no legacy primitive can be folded away prior to `E0460` rejection (locked by live `25/25` CLI controls including `.type.size` and `comptime { ... }`); keeping all string-builder `b.push(...)` blocks `<= 46` `++` ops keeps AST depth strictly below both `effects.taut` (`64`) and `l0_scc_field.taut` (`128`); and routing `expand.taut`'s eager macro check through `ct_canonical_prim_name` unifies scalar recognition across comptime.
3. **Roadmap gap promoted next**:
   - Cut over `.github/workflows/{ci,release,nightly-bin,pages,nightly-fuzz,perf-tracker}.yml` from frozen Stage-0 `v0.6.1-stage0-frozen` to a published 5-platform `v0.9.0-next` Pure-Taut Stage-3 seed release, and upgrade `expr_may_mutate_any_field` in `l0_scc_field.taut` to iteratively traverse right/left-leaning `BinConcat` (`++`) chains (matching its existing `ExIf` iterative loop) so pure string concatenation never hits recursion depth caps.
