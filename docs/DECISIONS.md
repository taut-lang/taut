# Taut Architectural & Formal Verification Decisions

> **Sole Authoritative Decisions Document** — Referenced by [`AGENTS.md`](../AGENTS.md).
> Every rule below is an active, finalized, normative engineering decision enforced by the compiler, test suite, and CI hygiene gates. Any agent or contributor modifying Taut MUST conform to every rule in this file.

---

## 1. Language Core & Syntax Surface

### D-01 · Minimal Core Keyword Set & Contextual Domain Syntax
- The lexer reserves **35 core hard keywords** only:
  - Declarations & modules: `import`, `as`, `pub`, `type`, `record`, `enum`, `trait`, `impl`, `fn`, `const`, `extern`, `union` (12)
  - Effects & modifiers: `pure`, `async`, `await`, `unsafe`, `inout`, `comptime`, `dyn` (7)
  - Control flow & bindings: `let`, `var`, `if`, `else`, `while`, `for`, `in`, `break`, `continue`, `match`, `return`, `defer` (12)
  - Contracts & literals: `where`, `assert`, `true`, `false` (4)
- Contracts, transparent aliases, quantifiers, metaprogramming, and Layer-3 proofs use **contextual keywords** (`alias`, `requires`, `ensures`, `invariant`, `decreases`, `old`, `forall`, `exists`, `ghost`, `macro`, `quote`, `attr`, `discard`, `proof`, `by`) and **namespaced/core attributes** (`@linear`, `@must_use`, `@gpu.*`, `@mem.*`, `@ffi.*`, `@verify.*`, `@lock.*`, `@sync.*`, `@evolve.*`, `@proof.*`, `@web.*`, `@db.*`, `@ddl.*`).
- Zero new lexer hard keywords may be added for domain libraries or formal proof extensions (`alias` remains an ordinary identifier outside item declaration position).

### D-02 · Single Orthogonal Syntax & API Style Norm
- **Infinite loops**: `while true { ... }` is the sole canonical form. `loop { ... }` (`ExprKind::Loop`) does not exist in the language AST or parser.
- **Standalone discard**: `discard expr` is the sole canonical discard syntax.
- **Bitfields**: C-style `: N` bit-width fields on `record` (with `@ffi.repr(UInt8|UInt16|UInt32|UInt64)` for register-packed bitfields or `@ffi.repr(C)` for mixed C-ABI records) are the sole syntax.
- **OOP vs Procedural stdlib norm**:
  - Type-owned and stateful APIs live in `impl Type` (`Type.new(...)`, `val.method(...)`). Never expose 1:1 procedural mirrors for types with an `impl` block (`H13`).
  - Stateless pure algorithms (`math.*`, `algo.*`, `crypto.*`, `base64.*`) and cross-type generic entry points (`json.encode[T]`, `json.decode[T]`) stay free functions.
  - Low-level `StdIntrinsic` builtins are restricted exclusively to `std/` (`H10`).
  - `std/` remains minimal and additive-only; high-velocity domain frameworks live in `packages/*`.

### D-03 · Post-Expansion AST Closure & Lossless Desugaring Provenance
- `taut_syntax::expand_program()` is the mandatory single frontend expansion entrypoint (`@cfg` -> `comptime`/macros -> `@derive` -> frontend desugaring -> `assign_node_ids`).
- After `expand_program()`, **post-expansion AST closure** is enforced fail-closed (`assert_post_expansion_closed`):
  - Zero `Item::{Macro, MacroCall, ComptimeBlock}` may remain in `program.items` (definitions move to `program.comptime_items` for IDE/LSP navigation only).
  - Zero `ExprKind::{Comptime, ComptimeIf, ComptimeFor, MacroCall, QuoteExpr, QuoteItems, RecordUpdate}` may remain in any concrete (non-generic) function, `const`, or `record` default.
- Every AST node synthesized by macro expansion, `@derive`, or frontend desugaring carries exact source `Span` and structured `DesugarOrigin` metadata in `NodeProvenance` / MIR metadata so diagnostics always report the user-authored syntax and source location.

---

## 2. Compilation Pipeline & Single Semantic Chokepoint

### D-04 · Strict Acyclic Crate Layering
- Workspace dependency edges strictly flow downward:
  - Roots (zero internal deps): `taut-syntax` (`serde` only), `taut-rt-src` (pure C11 + ABI tags, zero `build.rs`).
  - Front-end & IR: `taut-pkg`, `taut-mir` -> `[taut-syntax]`.
  - Proof & Verification: `taut-prove` -> `[taut-syntax, taut-mir]`; `taut-verify` -> `[taut-syntax, taut-mir, taut-prove]`.
  - Lowering & Targets: `taut-lower` -> `[taut-syntax]`; `taut-rt` -> `[taut-rt-src]`; `taut-codegen` -> `[taut-syntax, taut-mir, taut-rt, taut-lower]`; `taut-kova` -> `[taut-syntax, taut-mir, taut-rt-src, taut-lower, taut-verify]`; `taut-llvm` -> `[taut-syntax, taut-mir, taut-rt-src, taut-lower, taut-verify]`.
  - Tools & Entrypoints: `taut-cli` gates Cranelift behind `default = ["jit", "kova-static"]` so `--no-default-features` always builds cleanly. The browser playground compiles directly from Pure-Taut `packages/taut-compiler/playground/` via `taut build --target wasm32` (`D-75`).
- Reverse edges (`taut-verify` in `taut-lower`/`taut-codegen`, `taut-rt` in `taut-llvm`, filesystem/JSON/SHA2 in `taut-syntax`) are strictly prohibited.

### D-05 · `VerifiedHir` as Frontend Semantic Source of Truth
- `taut-verify` owns all name/method/generic/index/ghost resolution and stores it in `taut_syntax::VerifiedHir`.
- Backends consume verified programs exclusively via `CheckReport::verified_hir()` (`ok == true`); LSP partial-program recovery consumes `CheckReport::semantic.hir`.
- All safety proofs and liveness/ownership optimizations are keyed exclusively by `ProofKey { node_id, inst }` / `NodeId` (`NodeId::DUMMY` always fails closed). Raw `span.start` keys are strictly forbidden.

### D-06 · Typed SSA MIR (`taut-mir`) as the Unified Post-Desugar Semantic Chokepoint
- Frontend verification checks local typing, refinement surfaces, trait/module resolution, and C-ABI layout; path-sensitive CFG safety audits (`linear` resource consumption/leaks, unsealed `record ... where` escape, `Tot`/`Div` loop/call-graph termination), MIR verification (M3/M5), reference evaluation (`eval_mir_fn`), and progressive AOT codegen converge on **Typed SSA MIR** (`taut-mir`).
- Pure syntax sugars (`RecordUpdate`, compound assignments `AssignOp::{AddSet..ShrSet}` with single lvalue subexpression evaluation, `Stmt::LetTuple`, and `Item::Bitfield` lowering) normalize cleanly before downstream MIR verification and codegen while preserving source `Span` and `DesugarOrigin`.
- Progressive single-source **`taut-mir` -> LLVM AOT** lowering (`crates/taut-llvm/src/llvm_aot/mir_lower.rs`) is enabled by default for all supported MIR constructs (scalars, control flow, stack records, local lists, tuples, pure enums) and fails closed to AST lowering only outside that verified subset.

### D-07 · Single-Source C11 Runtime & Cross-Platform Parity
- Target C11 runtime files live exclusively in `crates/taut-rt-src/c/` (`H11`). `taut-rt` (JIT) and `taut-llvm` (AOT) compile and link the exact same C11 sources.
- Native AOT codegen supports macOS, Linux, Windows MSVC (`.exe`, `/LIBPATH:`, `*.lib`, `/OPT:REF`, `ws2_32.lib`/`bcrypt.lib`), and Wasm32 (preserving exported entry points across dead-function pruning).
- Compiled `.wasm` artifacts are never committed to Git (`H12`); CI and Pages build them from source.
- Execution backends (`--backend auto|jit|aot|mir`) must maintain exact semantic parity; `--backend=mir` validates full eligibility upfront before executing any statement.

---

## 3. Arithmetic, Memory & Resource Semantics

### D-08 · Unified Checked Arithmetic, Shifts, Checked Casts & Ghost/Runtime Reconciliation
- Runtime integer arithmetic across all 8 widths (`Int8`, `UInt8`, `Int16`, `UInt16`, `Int32`, `UInt32`, `Int64`/`Int`/`ISize`, `UInt64`/`USize`) unconditionally uses unified **checked overflow semantics** (no `--strict-overflow` mode toggle) across MIR Eval, Cranelift JIT, LLVM AOT, Kova, and Wasm32:
  - Statically guaranteed overflow, division by zero, `MIN / -1`, or out-of-range shifts fail at compile time with `E0412`;
  - Operations statically discharged by L0/Z3 (`ProofKey` / `ProofSet`) elide to zero-cost `.nsw`/unchecked instructions;
  - Unproved operations trap deterministically at runtime (and fail closed at compile time with `E0622` inside `@verify.checkfree`).
  - Explicit wraparound opt-outs use `.wrapping_add`/`.wrapping_sub`/`.wrapping_mul`/`.wrapping_neg` or `wrapping { ... }`; explicit saturating operations use `.saturating_add`/`.saturating_sub`.
- Narrowing, sign-changing, and lossy numeric casts use the `D-76` chained cast quartet under unified **checked / proved semantics**:
  - `x.as(T)` MUST be statically proved lossless/in-range (`infallible_casts` `ProofSet`) or inside `wrapping { ... }` (for two's-complement integer casts), failing closed with `E0413` otherwise (0 runtime traps);
  - `x.as!(T)` traps deterministically at runtime unless statically proved safe (failing closed with `E0622` inside `@verify.checkfree`), never performing silent two's-complement bit truncation;
  - `x.as?(T) -> Option[T]` performs zero-allocation fallible conversion across fixed-width integer/float targets, transparent `alias ... where` refinements, and nominal `type` declarations;
  - `x.wrapping_as(T)` performs explicit two's-complement integer bit-truncation/sign-reinterpretation with zero traps (strictly integer-to-integer only; float source/target rejected with `E0413`); legacy infix `x as T` / `x as? T` are retired and fail closed at parse time with `E0454`.
- Redundant runtime `if` conditions implied (always `true`) or contradicted (always `false`) purely by a variable's nominal `type ... where` or transparent `alias ... where` refinement invariant fold away at MIR/codegen with zero runtime cost by default; opt-in Warning **`W0451`** is enabled via `taut check --warn-redundant-checks` (non-fatal, exit `0`, default OFF, suppressible via `@allow(redundant_check)`), while remaining silent for conditions implied only by `requires`, generics, `comptime`, `unsafe`, `@ffi.export`, `extern "C"`, `ghost`/`assert`, `@verify.model_check`, and `@test`.
- `UInt64` division (`/`), modulo (`%`), and right shift (`>>`) execute with native unsigned 64-bit semantics across all backends including `taut-mir::eval`.
- Specification and `ghost` contexts reason over exact unbounded mathematical integers ($\mathbb{Z}$); runtime fixed-width integer bounds are enforced independently at runtime boundaries.

### D-09 · MVS, Perceus RC & Zero-Leak Verification
- Taut uses Mutable Value Semantics (MVS) with Perceus reference counting, `NodeId`-keyed Last-Use Move optimization, stack promotion / SROA, and FBIP drop-reuse pairing (`@mem.fip`).
- All runtime execution parity suites enforce **zero reference-count leaks (`live_objects == 0`)** at program exit.
- OS/network/database resource handles implement idempotent `ops.Drop` (guarded by `AtomicInt`), `is_open()`, and explicit `.close()`.

### D-10 · Linear Types, Typestate & Stage-3 Linear IR Sealing Gate
- `@linear record` / `@linear pub record` values (`D-62`, including values wrapped inside `enum` variants, `Result`/`Option`, tuples, `?` propagation, and loop `break`/`continue`) MUST be consumed exactly once along every CFG path (`E0821`).
- Live `@linear` values (including linear-carrying enums, `Result`/`Option`, tuples, and sibling expression temporaries) MUST NOT remain live across `await` suspension points (`E0862`); linear resources MUST be consumed/committed/rolled back before suspending.
- Self-hosted Stage-3 IR emission enforces a live linear typestate gate (`UnsealedIrModule` -> `UnsealedIrModule::seal()` -> `SealedIrModule where ...` -> `finish_verified_ir`), maintaining bit-exact Stage-3 $\leftrightarrow$ Stage-4 fixed-point equivalence (`SHA-256(.ll)` and `SHA-256(.o)`).

---

## 4. Formal Verification & 4-Pillar Meta-Verification Stack

### D-11 · Zero-Dep Fail-Closed L0 Proof Kernel (6 Theories, $\ge 95\%$ Certification)
- `taut-prove::proof_kernel` is zero-external-dependency, WASM-compatible, and deterministically re-checkable without Z3 across 6 theories: `FarkasUnsat` (LIA), `EufUnsat` (congruence closure), `BvBoundsUnsat` (exact `i128` BV), `FloatIntervalUnsat` (IEEE-754 affine/interval envelopes), `ArraySelectStoreUnsat` (McCarthy read-over-write), and `AletheUnsat` (L1 proof checker).
- Fake or placeholder proof certificates are strictly prohibited. Every L0 safety proof discharges through real kernel rules with an enforced $\ge 95\%$ real kernel certification floor.
- Unproven obligations always fail closed; bounded model checking (`@verify.model_check`) fails closed with `Unknown` upon hitting `max_depth` or `max_states`.

### D-12 · Zero-Solver L1 Alethe Replay & Self-Hosted Reference Kernel
- L1 SMT proofs export in Alethe format and replay offline through `taut-prove::alethe` (`--solver alethe`) and an independent external auditor with zero Z3 dependency.
- The standalone pure-Taut reference kernel (`packages/taut-math-proofs/proof_kernel_ref.taut`) is continuously differential-tested 3-way (Rust kernel $\equiv$ MIR Eval $\equiv$ AOT binary).
- Completed Lean 4 proof exports (`taut verify-proofs --solver lean4`) reject `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, or tampered SHA-256 fail-closed.

### D-13 · Layer-2 Ghost & Layer-3 Dependent Proof Isolation (0-Byte Runtime Erasure)
- Layer-2 ghost primitives (`GhostSeq`, `GhostMap`, `GhostSet`, `GhostMultiset`, `@linear pub ghost record`, `assert P by { ... }`, `reveal(...)`, bounded/unbounded quantifiers) enforce strict ghost non-interference (`E0703`), scoped `reveal(...)`, and `@verify.opaque` isolation.
- Layer-3 dependent proofs (`proof fn`, `proof { ... }`, `by { ... }` LCF tactics, `@proof.inductive` with strict positivity and auto `<Name>.rec`, universe-polymorphic `Type[u]`, Iris-style concurrent separation logic `E0754`–`E0758`) strictly require `import std.proof` (`E0750`), re-check every tactic output through `taut-prove::dep_kernel`, and erase to **0 bytes / 0 symbols** in every runtime backend.

### D-14 · Pre-`O2` & Post-`O2` LLVM Translation Validation
- `taut build --validate-lowering` validates bit-for-bit `QF_BV` equivalence between MIR and LLVM IR both pre-optimization and post-`O2` (`opt`/`clang -O2`), covering exact 64-bit and narrow integer (`i8`/`u8`/`i16`/`u16`/`i32`/`u32`) casts and operations, failing closed with a concrete counterexample on any mismatch.

### D-15 · GPU Static Safety Proofs
- `@gpu.kernel` functions are statically verified before shader emission for:
  - In-bounds buffer accesses;
  - `E0842`: barrier uniformity (no `gpu_barrier()`/`gpu_simd_barrier()` under thread-divergent conditions);
  - `E0843`: disjoint global writes across threads;
  - `E0845`: intra-workgroup shared-memory race freedom across barrier epochs.
- All host GPU dispatches route through `std/gpu/common/hal.taut` (`gpu_dispatch`); raw `tn_gpu_dispatch` calls outside the HAL are forbidden (`H2`).

---

## 5. Completeness Governance, Cache Soundness & CI Gates

### D-16 · Layered Completeness Auditor v2
- Compiler and formal-verification completeness is governed by a two-layer automated auditor (`taut audit-completeness` + `docs/completeness-matrix.md`):
  1. **Frontend & Registry Layer (1-Way 100% Exhaustive + Positive/Negative Controls)**:
     - Zero-wildcard (`#[deny(unreachable_patterns)]`) exhaustive classification of all core AST/IR/Kernel/SIMD enums (`Item`, `TypeExpr`, `ScalarKind`, `SimdKind`, `Stmt`, `AssignOp`, `ExprKind`, `Pattern`, `BinOp`, `UnOp`, `MirInst`, `MirTerminator`, `KernelRule`) across all compiler/verification layers;
     - Full Cartesian `ScalarKind × Op` integer & float tables;
     - All `BuiltinDecl` entries × backend targets, all `CoreSyscallSpec` entries $\leftrightarrow$ C11 runtime symbols & Perceus `returns_rc` parity, all domain attributes, live negative-control (`compile_fail`) coverage across diagnostic error code families, `GPU subset × 6 GPU backends`, `db.rs` incremental cache invalidation matrix, `taut fmt` AST round-trip idempotence, and the `std/` module coverage ledger.
  2. **MIR Core Layer (2-Way Pairwise Covering Array + 4-Way Parity + Zero-Leak RC)**:
     - Deterministic 2-way pairwise covering array across orthogonal MIR dimensions with an explicit mutual-exclusion table (illegal pairs assert `must_fail(expected_code)`).
     - Legal pairs run in-process `AST Verify + MIR M3/M5 + MIR Eval == Cranelift JIT` with mandatory Perceus `live_objects == 0` plus single-batch `LLVM AOT -O2 + Post-O2 TV`, keeping PR CI overhead under 10 seconds.
     - `taut audit-completeness --deep` provides deterministic seeded nested differential/metamorphic fuzzing.

### D-17 · Fail-Closed Incremental Cache & Mandatory Hygiene Gates
- Any change to serialized `VerifiedHir` or proof cache format MUST bump `VERIFY_CACHE_VERSION` / `FN_VERIFY_CACHE_VERSION` in `crates/taut-verify/src/db.rs`.
- Upstream declaration mutations (`const`, `type ... where`, `record ... where`, `enum`, `trait`, `impl`, `extern fn`, inferred purity, and `modifies` frame summaries) MUST invalidate downstream verification caches.
- Every PR MUST pass `scripts/audit_hygiene.py` (`H1`–`H14`), `scripts/sync_site.py --check`, `scripts/verify_site_and_examples.py`, `cargo check -p taut-cli --no-default-features`, `cargo test --workspace`, `taut check --workspace`, `taut fmt --check std packages`, `taut audit-completeness --check-doc docs/completeness-matrix.md`, and `examples/bootstrap/stage3/verify_fixed_point.sh`.

---

## 6. Runtime Concurrency & Stackless Async Scheduling

### D-18 · Unified M:N Stackless Async, P/M Detach & Per-P Preemptive Concurrency
- **Target `libc` Policy**: Hosted native targets (macOS, Linux, Windows) retain system `libc` for OS/DNS/TLS/FFI interoperability; generated native binaries have zero Rust runtime dependency and zero `setjmp`/`longjmp` usage. Wasm32 and Freestanding targets remain strictly zero-`libc`.
- **Unified M:N Task Model**: The C11 work-stealing runtime (`crates/taut-rt-src/c/taut_sync.c`) executes both synchronous closures (`TN_TASK_SYNC_CLOSURE`) and stackless `async fn` state machines (`TN_TASK_ASYNC_FRAME`) inside a single 64-byte `TautTask` on decoupled logical processors (`TautP`) and OS worker threads (`TautM`). Suspending an `AsyncFrame` unwinds completely with zero OS stack growth.
- **P/M Ownership & Timeout `detach M`**:
  - Each `TautP` obeys a strict 5-state CAS ownership protocol (`IDLE` / `SCHED` / `USER` / `SYSCALL` / `HANDOFF`) guaranteeing exclusive `P->ring` access.
  - The background `sysmon` watchdog enforces a **0.5ms** Per-P preemption quantum (`1ms` on Windows), **2ms** active `detach M` for runtime-guarded blocking calls (`TAUT_ENTER_BLOCKING`/`TAUT_EXIT_BLOCKING` wrapping `taut_chan_*`, contended `taut_mutex_lock` slow-path after zero-cost `trylock`, `taut_sched_join` sharded condvar wait, `taut_thread_join`/`taut_thread_sleep_ms`, `taut_net_*` blocking syscalls, `taut_os.c` subprocess waits, and `taut_http.c`), and **10ms** passive `detach M` for unmarked blocking `extern "C"` calls, handing off the detached `TautP` to a recycled or spawned `TautM`.
- **Sync $\leftrightarrow$ Async Boundary & Direct Native C FFI**:
  - `block_on(fut)` runs an inline fast-path for immediately-ready/pure-compute coroutines and delegates any coroutine parked on Timer, Socket I/O, or BlockingPool directly to the unified M:N scheduler (`taut_sched_block_on_pending_async` + sharded 16-bucket condvar `taut_sched_join`, zero extra bytes on 64B `TautTask`, zero busy-spin). `AsyncScope.spawn_async` and `run_all_parallel` dispatch stackless `AsyncFrame`s directly onto the unified M:N scheduler with cooperative `CancelToken` cancellation and zero per-task reactor fds.
  - `extern "C"` calls execute directly on the native OS stack via a single native C ABI call instruction with zero stack switch and zero per-call `entersyscall` wrapper overhead; known long-blocking C calls opt into `sched.enter_blocking()`/`sched.exit_blocking()` (2ms active detach) or `sched.spawn_blocking` (`AsyncBlockingPool` offload), while unmarked blocking C calls are bounded by 10ms passive `detach M`.
- **Compiler Stackless Loop Preemption, Coop Poll Budget & Global Fairness**:
  - Both LLVM AOT and Cranelift JIT emit a two-level loop back-edge preemption check (`@taut_preempt_flag` relaxed load fast-path -> cold `@taut_async_should_preempt()` slow-path) on every `while` (and pre-lowered `for`) loop in `async fn`. When triggered inside an M:N async task, the frame spills live slots, sets `frame[3] = 0` (`WAIT_KIND_YIELD`) and `frame[0] = resume_state`, and returns `0` (`Pending`) with zero stack nesting.
  - Each `TautM` enforces a **64-poll Coop Poll Budget** (`TN_ASYNC_POLL_BUDGET = 64`) on nested ready-future polls (`taut_async_poll_frame`), triggering stackless preemption when exhausted.
  - Single-threaded `async fn` AOT programs link only `taut_perceus_core.c` (`taut_preempt_flag == 0`, stub `taut_async_should_preempt() -> 0`) with zero `taut_sync.c` / `pthread` bloat.
  - Preempted tasks always re-enter the global queue (`globrunqput`), and workers poll global/injection shards at least once every 16 local dispatches to prevent local-ring starvation.
- **Integrated Netpoller, Timer Wheel & Bounded Blocking Pool**:
  - A lazy shared OS Netpoller (`kqueue`/`epoll`/`WSAPoll`) handles non-blocking sockets (with 50ms fd timeout watchdog) and monotonic timers (`CLOCK_UPTIME_RAW` on macOS, `CLOCK_MONOTONIC` on Linux, `QueryPerformanceCounter` on Windows).
  - Blocking `libc` operations (including DNS `getaddrinfo` via `std.net.async_net.async_dns_lookup` and arbitrary blocking closures via `std.sync.spawn_blocking`) offload to a lazy bounded `AsyncBlockingPool` (max 64 OS threads) driving `WAIT_KIND_BLOCKING` async continuations.
- **Formal & Runtime Verification Gate**:
  - `examples/protocols/mn_scheduler_protocol.taut` (7/7 `taut modelcheck` checks: P/M ownership safety + dual-M/handoff negative controls, `globrunqput` fairness + local-ring starvation Lasso negative control, and channel `detach M` deadlock freedom + stutter negative control), C11 TSAN/ASAN suites, and JIT + LLVM AOT `-O2` `live_objects == 0` E2E tests (`crates/taut-cli/tests/async_mn_scheduler_e2e.rs`) are mandatory CI gates.

---

## 7. Systems-Compiler Ergonomics, Library Isolation & Bitfield Verification

### D-19 · Compact POD Lists, Library Symbol Isolation & Lexical Scoped FFI Views
- **Compact Narrow-Scalar `List[Pod]` & Zero-Alloc OOP Push**:
  - Value-only POD records whose fields are fixed-width scalars (`Int8`/`UInt8`/`Int16`/`UInt16`/`Int32`/`UInt32`/`Float32`/`Int64`/`UInt64`/`Float64`/`Int`/`Bool`) store contiguously in `TAG_FLAT_POD_LIST = 21` using natural C alignment and compact byte stride (e.g. `4 × Int32` occupies `16 B/elem`).
  - Direct OOP `xs.push(PodRec { ... })` constructs the POD literal directly in stack/inline storage with zero temporary heap RC allocation.
- **Library Export Symbol Visibility**:
  - `taut build --lib shared` exports only `@ffi.export` symbols and hides internal `taut_*` runtime and non-exported `taut_fn_*` symbols (via `-fvisibility=hidden` + platform export lists / version scripts).
  - `taut build --lib static --no-runtime` omits `taut_rt_*.o` so multiple Taut static libraries link cleanly against a single host runtime archive without duplicate symbol collisions.
- **Lexical-Scoped Zero-Copy `std.ffi` Views**:
  - `std/ffi/ffi.taut` exposes lexical-scoped zero-copy slice bridges (`with_bytes_slice`, `with_text_cstr`, and typed `with_list_*_slice`) yielding `(Ptr[T], Int)` strictly inside the callback body.
  - Returning or capturing the raw pointer outside the lexical scope is statically rejected at compile time with `E0808` (preserving `H10` firewall and MVS invariants), with identical element strides across Cranelift JIT and LLVM AOT.

### D-20 · Cross-Program `std/` Proof Cache, Quiet CLI Check & Toolchain Locking
- **Cross-Program `std/` Verification Cache & Quiet `taut check`**:
  - `crates/taut-verify/src/db.rs` caches `std/` items under program-independent `std_` keys derived from canonical per-package `std/...` file sets and `file_id`-agnostic AST/signature digests, re-anchoring `span.file_id` on cache hit across distinct user projects.
  - `taut cache warmup-std` pre-warms the persistent `std/` proof cache; `--profile-compile` prints per-phase compile timings (`parse/expand`, `verify`, `codegen`).
  - `taut check` accepts multiple positional `.taut` files, folds `std/` proof lines into a single summary line (`(+ N std/ proof(s) verified; pass --verbose-std to list)`), filters `std/` entries from `--profile-proofs` unless `--verbose-std` is passed or the target resides under `std/`, and handles Unix `SIGPIPE` / `BrokenPipe` cleanly with zero panic.
- **Universal CLI Help & L0 Loop Length Inference**:
  - Every `taut` subcommand accepts `-h` / `--help` and `taut help <subcommand>` (while preserving `taut run <file> --help` forwarding to user `os.args()`).
  - `taut-verify` and `taut-prove` discharge post-loop `len(xs) == n` in `L0Fast` (with dual-verified `KernelRule::FarkasUnsat` auditing) for canonical counting loops (`while i < n { xs.push(...); i += 1 }` and `for i in 0..n { xs.push(...) }`), monotonic lower bounds `len(xs) >= l0` inside push-only loops (discharging `NonZero` `E0430` without redundant guards), and straight-line OOP `xs.push(...)` on `List[T]` and `Bytes`.
- **Fail-Closed `taut.toml` Toolchain Version Locking**:
  - `crates/taut-pkg` enforces `min_taut_version` and exact `taut_version` SemVer constraints declared under `[package]`, `[module]`, or `[toolchain]` fail-closed on manifest load.

### D-21 · Known-Bits `BvBoundsUnsat`, 3-Way `KernelBvOp::Sext`, Float Certs, Alethe 2.0 & `linear record` `inout self`
- **Known-Bits Bitfield Disjointness, Pack/Unpack Invertibility & Narrowing Proofs**:
  - `L0Env` tracks a sound `(must_ones, possible_ones)` known-bits abstract domain across integer constants, bounded non-negative refinements, `<<`, `>>`, `&`, `|`, `^`, `let`/assignment bindings, and non-recursive pure bitwise helpers.
  - Disjoint bitfield checks `(lhs & rhs) == 0`, pack/unpack invertibility (`((a << k) | b) >> k == a`, `((a << k) | b) & ((1 << k) - 1) == b` with sound mutation invalidation), tight bit-OR bounds, two's-complement signed-immediate roundtrips `(x << s) >> s`, and zero-truncation narrowing casts discharge in `L0Fast` and certify through `KernelRule::BvBoundsUnsat` (including `a_mask`/`b_mask`, `KernelBvOp::Shl`, and `KernelBvOp::Sext`, verified in lockstep across Rust, Python, and pure Taut proof kernels).
  - Fallible narrow integer casts (`as? UInt8`/`Int16`/`UInt32`/`UInt64`) enforce target scalar range bounds in both `taut-verify::eval_refinement_cast` and `taut-lower::lower_fallible_refinement_check`.
- **IEEE-754 Finite Float Order-Key Certs & Expanded Zero-Solver Alethe 2.0 Replay**:
  - Finite IEEE-754 binary64 interval comparisons certify via exact order-preserving total-order key `KernelRule::IntervalContains`.
  - Zero-solver Alethe 2.0 replay (`taut-prove::alethe`) covers core propositional, equality/congruence (`eq_reflexive`, `eq_transitive`, `eq_congruent`), linear arithmetic (`la_generic`, `la_disequality`), implication (`implies*`), conjunction (`and`/`not_and`), and `ite` (`ite_pos1`/`ite_pos2`) rules.
- **`linear record` + `inout self` In-Place Mutation Ergonomics**:
  - Calling an `inout self` method or `@mem.borrow` / `inout` helper on a `linear record` mutates the binding in place while keeping the resource live in both the AST linear checker and MIR CFG auditor (`crates/taut-mir/src/cfg_audit.rs`), requiring an explicit consuming call (e.g. `seal(self)`) on all exit paths.
  - Dropping an unconsumed linear resource, using/mutating it after consumption, double-consuming it, or consuming an outer linear resource inside a loop fails closed with `E0821`.

### D-22 · Universal 6-Backend GPU Parity & Standalone Wasm 1.0 MVP Direct Backend
- **6-Backend GPU Parity**:
  - All 6 GPU shader backends (Apple Metal MSL, NVIDIA CUDA, WebGPU WGSL, Vulkan SPIR-V GLSL 460, AMD ROCm HIP, Google TPU StableHLO) provide full parity across `@gpu.kernel` compute emission, `@gpu.struct` layouts, workgroup shared memory & barriers, mixed/half precision (`Float16`, `BFloat16`, `Float32`), subgroup/warp reductions (with `gpu_target_has_subgroups()` portable shared-memory fallback), and `@gpu.graph` Horizontal/Vertical SRAM Tile Fusion.
  - WGSL preserves exact 2-byte `BFloat16` memory representation via packed `array<u32>` (readonly), race-free `array<atomic<u32>>` CAS writes (`inout`), packed `_bf16_words` `@gpu.struct` fields, and zero-extension IEEE-754 RNE conversion helpers validated by `naga`.
- **Standalone Wasm 1.0 MVP Direct Backend (`taut build-wasm` / `wasm_general`)**:
  - Emits self-contained `.wasm` 1.0 MVP binaries with zero external toolchain dependencies using a Section 6 mutable `$heap_ptr` bump allocator (auto `memory.grow`) and Section 11 interned `Text` data segment.
  - Supports all 12 scalar types (including IEEE-754 RNE `Float16` and `BFloat16`), `Record`/`RecordUpdate`/`Mutate`/`impl`/`inout`/`Bitfield`/`GenericInst`, `Enum`/`Option`/`Result`/`?`/`as?`, `Tuple`/`LetTuple`, `List`/`ArrayRepeat`/`Index`/`push`/`pop`/`len`, `Text`/`++`/`==`, exhaustive `Match` across all 11 `Pattern` forms + guards, `For` (ranges, `step`, lists, `break`/`continue`), `Defer` (LIFO), and `Phase`.

### D-23 · Tiered Path-Aware CI, Modular Test Suites, Single-Source MIR Convergence & Hygiene Ratchets (`H15`)
- **Tiered Path-Aware CI & Peripheral Hot-Path Decoupling (`.github/workflows/ci.yml`)**:
  - A pure-bash `changes` classifier job gates PR jobs to affected subsystems (`compiler`, `gpu_rocm`, `apps_and_demo`, `macos_native`, `windows_native`, `docs_or_site`), running a lightweight `docs-and-hygiene` gate for doc-only PRs and skipping untouched ROCm/flagship-app/WASM rebuilds (`verify_site_and_examples.py --fast`) on core compiler PRs.
  - `push` to `main`, nightly `schedule` (`0 3 * * *`), and `workflow_dispatch` unconditionally enable all tiers (full 4-job macOS mirror, Windows, Linux, ROCm, flagship apps, Playground WASM, and Browser AI Demo WASM).
  - `rust-tests-linux` and `rust-tests-macos` execute workspace test binaries in parallel via `cargo-nextest`; `Cargo.toml` sets `[profile.dev.package.taut-mir] opt-level = 2` so MIR protocol model-checking tests run at optimized speed in dev/test builds.
  - `macos-metal-pr` covers strictly macOS/ARM64/Metal-exclusive paths (avoiding Linux-duplicated verification steps) and installs only missing Homebrew formulae.
  - Virtual LSP unit test URIs use isolated `file:///taut-virtual-lsp/...` paths rather than `/tmp/` so parallel test processes never cross-contaminate package loading.
- **Single-Source Typed MIR Convergence & Shared Frontend AST Helpers**:
  - `crates/taut-llvm/src/llvm_aot/mir_lower.rs` progressively converges backend emission onto `taut-mir::MirFunction` (covering pure scalars, `for` range loops, `mutate`, scalar `inout` parameters & nested `call_inout_writebacks`, stack-allocated scalar `Option`/`Result`/enums, tuples, records, and non-escaping local `List[Int]`) while remaining strictly fail-closed outside the verified subset.
  - Reusable AST traversal queries (`expr_brief`, `infer_expr_display_type`, `collect_call_sites_{expr,block}`) reside in `crates/taut-syntax/src/ast_helpers.rs` rather than being duplicated in `taut-cli` or downstream crates.
- **Architectural Modularity Ratchets (`H15`)**:
  - `scripts/audit_hygiene.py` enforces permanent anti-regression ratchets: every `.rs` source and test file under `crates/` stays `<= 2,500` lines, crate DAG boundaries stay decoupled (`H15:crate-dag`), and CLI/backend `ExprKind::` / `Stmt::` counts stay locked under tight `H15:ast-sprawl` ceilings.
- **Cross-Platform 32-Bit C Runtime Portability**:
  - `crates/taut-rt/build.rs` probes the target C compiler for `<curl/curl.h>` on Linux cross-compilation targets (`i686`/`armv7`), falling back cleanly to `TAUT_HTTP_NO_LIBCURL` (`popen("curl ...")`) when foreign libcurl development headers are absent.
  - `crates/taut-rt-src/c/{taut_portable_core.c,taut_sync.c}` guard 64-bit-only MSVC intrinsics behind `_M_X64 || _M_ARM64` with exact 32-bit `_M_IX86` fallbacks.

---

## 8. Adversarial Vericoding Trust Boundary, Receipts, Red-Teaming & CLI Skills

### D-24 · Bounded Two-Surface Review Receipts, TCB Boundary (`H16`), Red-Team Harness & Built-in Skills
- **Threat Model & Two-Surface Bounded Human Review (`docs/THREAT_MODEL.md`)**:
  - Verification outputs support SHA-256-sealed **Verification Receipts** (`taut-receipt-v1`) via `taut check --receipt-out <path>`, inspected via `taut receipt inspect <path>` and compared via `taut receipt diff <old> <new> [--fail-on-spec-or-assumption-change]`.
  - Every verified item records a span/NodeId-invariant `spec_sha256` (direct signature and contracts) and `spec_cone_sha256` (full transitive closure of every helper `fn`, `const`, `type`, `record`, and `enum` referenced by specifications), surfacing indirect specification tampering deterministically while keeping pure implementation/proof body edits noise-free.
  - All unverified boundaries (`unsafe` blocks, `unsafe fn`, `extern "C"`, `@ffi.c_src`, `@verify.opaque`, and Z3-only uncertified L1 obligations) propagate transitively across the call graph into top-level receipt `assumptions`; tainted or failed runs never emit `PROVED_CLEAN`.
- **TCB Governance (`H16`), Adversarial Red-Teaming & Guard-Mutation Auditing**:
  - `scripts/audit_hygiene.py` (`H16:tcb-boundary`) enforces TCB manifest integrity and zero unauthorized dependencies in `taut-prove` kernel modules and `taut-syntax`.
  - `crates/taut-cli/tests/redteam_adversarial_e2e.rs` continuously tests adversarial bypass vectors fail-closed (indirect spec tampering, hidden transitive FFI/`unsafe`, fail-open test omission, `unquote_ident` AST injection, cache invalidation, ghost escape, linear leaks, and forged proof certificates).
  - `scripts/audit_guard_mutation.py` mutates critical fail-closed security guards in temporary sandboxes and fails if negative-control tests still pass.
- **Exact Trap-Kind Multi-Backend Parity**:
  - Runtime traps (`IntOverflow`, `AssertionFailed`, `Panic`, `IndexOutOfBounds`) maintain exact trap-kind and pre-trap observable `stdout` parity across MIR Eval, Cranelift JIT, and LLVM AOT (`crates/taut-cli/tests/trap_parity_e2e.rs`).
- **Built-in CLI Agent Skills (`taut skill`)**:
  - `taut skill [list|show <name>]` distributes authoritative embedded Markdown skills (`taut-core`, `taut-vericoding`, `taut-metaprogramming`, `taut-boundary-audit`) directly from the `taut` binary.

### D-25 · Closed-World Resolution, Decoupled Backend Crate DAG, 4-Backend Single-Source MIR Convergence & Cross-Module Overload Isolation
- **Closed-World Frontend Resolution Pass (`crates/taut-verify/src/resolve.rs`)**:
  - A standalone, zero-I/O TCB pass (`H16`) runs before `check_program` to verify lexical scope, sibling-loop variable isolation (`E0201`), record field validity on compound assignments (`E0204`), and `Unit`-vs-`"Any"` type-check precision without mutating ASTs.
  - Guard-mutation auditing (`scripts/audit_guard_mutation.py`) enforces 8/8 fail-closed security guards (including `G6` resolution scope/field checks and `G8` TCB integrity).
- **Decoupled Backend Crate DAG & 2,500-LOC Modularity Ceiling (`H15`)**:
  - `crates/taut-kova` (independent of `taut-llvm` and `taut-codegen`) is an isolated leaf crate enforced by `H15:crate-dag`; standalone Wasm 1.0 MVP direct compilation (`taut build-wasm` + client stores), polyglot binding emission, schema evolution, local package tree/lock/verify, and ROCm HIP shader emission run on Pure-Taut `packages/taut-{wasm,polyglot,evolve,pkg,gpu/codegen}` (`D-75`).
  - The standalone browser playground compiles directly from Pure-Taut `packages/taut-compiler/playground/` via `taut build --target wasm32` (`scripts/build_wasm_playground.sh`), retiring the Rust `taut-wasm-playground` crate (`D-75`).
  - Every `.rs` file under `crates/` is capped at `<= 2,500` lines (`H15:arch-monolith`), and CLI/backend `ExprKind::` / `Stmt::` match counts are locked by `H15:ast-sprawl` ceilings so new codegen lands in single-source `taut-mir` lowering.
- **4-Backend Single-Source `taut-mir` Convergence**:
  - `taut-mir` carries first-class `MirInst::Trap`, per-value exact integer widths (`MirFunction::val_int_widths`), `as Bool` lowering, and full 8-width (`Int8..UInt64`) checked-overflow semantics in `eval_mir_fn`.
  - All three compiled backends — **Cranelift JIT** (`crates/taut-codegen/src/jit/mir_codegen/`), **LLVM AOT** (`crates/taut-llvm/src/llvm_aot/mir_codegen/`), and **Standalone Wasm32 Direct** (`packages/taut-wasm/mir_lower.taut` via `taut-mir::wasm_json`) — compile directly from `taut-mir`, maintaining 4-way value, checked-trap, and `live_objects == 0` parity (`crates/taut-codegen/tests/mir_primary_parity.rs`).
- **Cross-Package `pub fn` Overload Isolation (`taut-pkg`)**:
  - `crates/taut-pkg/src/loader.rs` computes canonical erased parameter signatures after namespace type-binding resolution before detecting cross-package function collisions, isolating colliding functions across distinct directory packages under `__p{pkg_id}__{name}` while allowing complementary cross-package overloads (`abs(Int)` + `abs(Float)`) to merge cleanly.

### D-26 · Pure Directory-as-Package Model (Go-Style)
- **1 Directory = 1 Package**:
  - Every non-test `.taut` / `.taut.md` file in the same directory belongs to a single package whose default namespace name is the directory name (zero per-file `package` header boilerplate).
  - Files in the same directory share package-private (non-`pub`) declarations directly with zero intra-package `import`s, allowing large modules (e.g. `std/ai/kernels/*.taut`) to split freely across cohesive files without breaking callers or inflating visibility.
  - Duplicate function/const signatures inside the same directory package fail closed with `E0202`; independent modules requiring separate namespaces live in separate subdirectories.
- **Strict Directory-Only Imports (`E0110`) & Standalone Scripts**:
  - All `import` statements resolve exclusively to directory packages (`import pkg.subpkg`, `import pkg.subpkg as alias`, `import pkg.subpkg.{A, B}`, `import pkg.subpkg.*`) or exported items within a directory package (`import std.text.contains`).
  - File-level imports (`import dir.file` where `dir/file.taut` is a source file rather than a directory package) fail closed with **`E0110`** and actionable directory guidance.
  - Standalone single-file CLI scripts outside `taut.toml`-governed packages (e.g. `examples/*.taut`, scratch scripts) remain directly runnable via `taut run/check/build file.taut`.
- **3-Level Orthogonal Visibility**:
  - Default (no modifier): **directory package-private** (shared across all `.taut` and `*_test.taut` files in the same directory; invisible outside).
  - `pub(pkg)`: **manifest-root private** (visible across sibling subdirectories under the same `taut.toml` or `std/` root; rejected externally with `E0105`).
  - `pub`: **publicly exported**.
- **Canonical `std/` Package Hierarchy**:
  - Cohesive packages live in single directories (`std.core`, unified `std.collections`, unified `std.nn`, `std.text`, `std.math`, `std.sync`, `std.proof`, `std.testing`, `std.web`, `std.freestanding`, `std.crypto`, `std.ffi`, `std.lock`, `std.log`, `std.mem`, `std.random`, `std.regex`, `std.simd`, `std.time`, `std.verify`, `std.evolve`), eliminating `<dir>/<dir>.taut` stutter imports.
  - Independent FFI/domain sub-packages live in Go-style subdirectories (`std.encoding.*`, `std.net.*`, `std.os.*`, `std.db.*`, `std.ai.{bpe,cli,gguf,hal,kernels,llm,server}`, `std.gpu.*`, `std.math.{decimal,fft,linalg,numerics}`, `std.nn.gpu*`, `std.ui.*`, `std.interop.*`, `std.web.static`).

### D-27 · Comptime Match-Arm Splicing, Unit-Enum `@derive(FromRepr, Name)`, Declarative `pack_bits` & Formal `let ... else` Narrowing
- **Expression-Level Match-Arm Metaprogramming (`quote match_arms`, `comptime` / `comptime for` / `comptime if` / `macro!` inside `match`)**:
  - `quote match_arms { ... }` (and alias `quote arms { ... }`) builds typed compile-time match-arm lists supporting `unquote(<expr>)` and `unquote_ident(<expr>)` in pattern positions (including dotted paths with inner field/tuple expressions such as `ir.KirOp.unquote_ident(row.0)`).
  - `match` blocks accept `comptime { ... }`, `comptime for ident / (a, b) in iter { ... }`, `comptime if ... { ... }`, and `macro!(...)` splices directly as arm producers; all splices expand before verification and codegen (`D-03`), with fail-closed post-expansion closure checks in `crates/taut-syntax/src/desugar.rs` (`G10`).
  - Expanded arms receive full Maranget exhaustiveness (`E0301`), `@deny(wildcard_match)` (`E0302`), `ensures` verification, and LLVM `switch` jump-table codegen with zero runtime table-lookup overhead.
- **Unit-Enum `@derive(FromRepr, Name)` & Discriminant Reflection**:
  - `TypeInfo` exposes `is_unit_enum`, `repr_ty`, and per-variant `discriminant` / `has_explicit_discriminant` fields.
  - `@derive(FromRepr)` generates `pub pure fn from_int(v Int) Option[Self]` for non-generic unit enums (failing closed with `E0216` on payload enums, generic enums, or records); `@derive(Name)` generates `pub pure fn name(self) Text` for all enums; explicit manual inherent methods override derived definitions without duplication.
- **Declarative Bitfield Packing (`pack_bits[IntTy](hi..lo: expr, ...)`) & `L0Fast` Mutual-Inverse Proofs**:
  - `pack_bits[UInt8|UInt16|UInt32|UInt64|Int8..Int64|Int](hi..lo: expr, bit: expr, ...)` validates target width, MSB-to-LSB ordering (`hi >= lo`), bit-index bounds, pairwise non-overlapping masks (`G9`), and constant-literal fit at parse time, desugaring strictly to shift/mask/OR + lossless casts (zero new backend/IR nodes).
  - `L0Fast` seeds exact known-bits for `Bool` (`(0, 1)`) and `@ffi.repr(IntTy)` unit-enum discriminants (`(must_ones, possible_ones)`), discharging mutual-inverse `ensures` proofs for unsigned fields, signed wrap-masked immediates, `Bool` flags, and `@ffi.repr` unit enums in 100% `L0Fast` (`KernelRule::BvBoundsUnsat`, 0 Z3) while failing closed on bit-width truncation.
- **Hardened `if let` / `let ... else` & Formal Branch Narrowing**:
  - Refutable record patterns (`let Pair { tag = 7, val } = p else { return ... }`), multiline `else`, and uppercase-constant `for` iterables (`for row in CONST_TABLE { ... }`) parse unambiguously with compile-time divergence enforcement on `else`.
  - `taut-verify` propagates `Pattern::Record` field narrowing (`p.tag == 7`, `val == p.val`) and unique-surviving-arm outer-variable facts across `let ... else` boundaries into both `L0Fast` and L1 SMT.

### D-28 · Industry-Standard Formal Verification Evaluation Suite (SV-COMP, Differential Fuzzing & Mariposa Stability)
- **Clean-Room Industry Benchmark Corpus & SV-COMP Scoreboard (`benchmarks/verification/` + `scripts/eval_formal_benchmarks.py`)**:
  - Evaluates **42 clean-room MIT benchmark tasks** (26 `SAFE` / 16 `UNSAFE`) spanning three industry tracks — **VerifyThis / VSTTE** (binary search, Dutch National Flag, Kadane, LCP, ring buffer, Boyer–Moore, 2D bounds, balanced parens), **SV-COMP** (Apache-2.0 inspired `NoOverflows`, `ReachSafety-Loops`, `ReachSafety-Arrays`, `Termination`, `BitVectors`, `Recursive`), and **Rust-Systems / D-27** (slice bounds, linear typestate, `pack_bits` ISA codecs, `comptime for` match exhaustiveness, conservation, `let ... else` protocol parsing) — with explicit provenance and zero GPL/proprietary source contamination (`benchmarks/verification/LICENSE_AND_PROVENANCE.md`).
  - Scores using official **SV-COMP penalties** (`Correct True: +2`, `Correct False: +1`, `Wrong False: -16`, `Wrong True: -32`) under unified `D-08` checked overflow semantics (with `@verify.checkfree` on overflow/bounds benchmarks), paired with **Dual-Kernel proof replay** (Rust minimal kernel + independent Python auditor), **MIR reference execution parity**, `L0Fast` offload %, and **Proof-to-Code annotation ratio** (`benchmarks/verification/SCOREBOARD.md`). Hard CI gate: **`WrongTrue == 0`**, **100% score**, **100% dual-kernel replay**.
- **Grammar-Based Differential & Metamorphic Soundness Fuzzer (`scripts/fuzz_verify_soundness.py`)**:
  - Procedurally generates multi-feature programs across 6 interaction families (multi-width arithmetic, `let ... else` record narrowing, loops with invariants & `decreases`, `List` bounds, `pack_bits` mutual-inverse bitfields, and nested `else if` early-exit guards), injecting semantic faults on 1/3 of cases and validating every `Verify = PASS` program against concrete boundary/random execution on MIR (and optionally LLVM AOT). Hard gate: **`WrongTrue == 0`** and **100% injected-fault kill rate**.
- **Mariposa-Style Verification Stability Auditor (`scripts/audit_mariposa_stability.py` + `TAUT_SMT_SEED`)**:
  - `taut-prove` honors `TAUT_SMT_SEED` (default `42`) across all emitted SMT-LIB2 solver headers (`(set-option :smt.random_seed ...)`), enabling systematic solver-seed sweeps alongside contract-clause reordering and parameter alpha-renaming across every `SAFE` benchmark task. Hard gate: **`STABLE_PASS == 100%`** and **`UNSTABLE == 0`** (zero SMT butterfly effects).
- **Verifier Soundness & Completeness Improvements Uncovered by Benchmark Evaluation**:
  - `Stmt::While` assumes loop `invariant` and `auto_invariant` predicates at the loop header *before* checking the loop condition `cond` (correct Hoare-logic ordering for indexed/arithmetic loop conditions under `D-08` checked arithmetic).
  - Nested `else if` early-return branches propagate exact path-survival guards to the outer `if` join point.
  - `extract_scalar_phi_from_block` cleanly skips non-overlapping array-element assignments (`xs[i] = v`) and branch-local `let`/`var` bindings (failing closed on shadowing or overlapping writes).
  - `block_always_diverges` / `expr_always_diverges` recognize core diverging calls (`panic(...)`, `unreachable(...)`) consistently with the parser, enabling `D-08` overflow safety proofs in `std/ffi/ffi.taut`.

### D-29 · Deep 5-Way Differential Fuzzing, 60-Task Advanced Benchmark Track & TCB Narrowing
- **Deep 5-Way YARPGen/Csmith Differential Compiler Fuzzer (`scripts/fuzz_deep_compiler_5way.py`)**:
  - Procedurally composes multi-function programs across 6 deep interaction families (`generic_enum_match` with generics/closures/payload enums/`Option`, `linear_rc_pressure` with multi-field `linear record` + `inout self` + nested loops + `List` RC, `deep_cfg_arith` with `Pattern::Range` + `break`/`continue` + all-width arithmetic, `pack_bits_comptime` with `@ffi.repr(UInt8) @derive(FromRepr, Name)` + `comptime for`, `list_cow_aliasing` MVS CoW + `inout List`, and `ieee754_records` with `Float64` special values).
  - Cross-checks every sound program across **5 independent oracles**: AST verifier (`taut check`), exact 2's-complement MIR CFG verifier (`--mir-verify`), MIR reference evaluator, Cranelift JIT (`live_objects=0`), and LLVM AOT `-O0` & `-O2` (`live_objects=0`), while injecting faults on 1/4 of cases (`WrongTrue == 0`, `AstMirDiv == 0`, `BackendMismatch == 0`, `RcLeaks == 0`).
- **Expanded 60-Task Industry Benchmark Corpus (`benchmarks/verification/advanced/`, SV-COMP 98/98 = 100%)**:
  - Adds **18 clean-room MIT advanced tasks** (12 `SAFE` / 6 `UNSAFE`) spanning sorting & conservation (`adv01`–`adv04`), graph/tree structures (Union-Find, implicit binary heap, adjacency-matrix BFS, Dijkstra relaxation, `adv05`–`adv09`), lock-free concurrency & deterministic model checking (SPSC ring, atomic CAS linearizability + fault injection, static AB-BA `@lock.lattice` deadlock, epoch reclamation linear guard + ABA `pack_bits`, racy counter, `adv10`–`adv14`), and Berkeley TestFloat-inspired IEEE-754 conformance (bounded finite arithmetic, `+-0.0`/`NaN`/`+-Inf`/subnormal, unguarded `NaN` fault, `adv15`–`adv18`).
  - All 38 `SAFE` tasks pass Dual-Kernel proof audit (736 certs), MIR execution parity (38/38), and 5-perturbation Mariposa stability (190/190 runs, `UNSTABLE == 0`).
- **TCB Narrowing — Wave-4 Zero-Solver Alethe Replay & 60-Benchmark AST↔MIR Lowering Audit**:
  - `crates/taut-prove/src/alethe.rs` and `scripts/audit_proof_kernel_independent.py` both support DAG term sharing (`(! <term> :named @pN)`) and 17 additional sound Alethe rules (`and_pos`/`and_neg`, `or_pos`/`or_neg`, `equiv1`/`equiv2`/`not_equiv1`/`not_equiv2`, `ite1`/`ite2`/`not_ite1`/`not_ite2`/`ite_neg1`/`ite_neg2`, `la_totality`, `la_rw_eq`, `distinct_elim`, exact-rational `eq_simplify`/`arith_simplify`), gated fail-closed by `scripts/audit_alethe_coverage.py`.
  - `crates/taut-verify/tests/ast_mir_lowering_audit.rs` systematically audits all 60 industry benchmarks and adversarial desugaring boundaries (`Pattern::Range`, `let ... else`, `pack_bits`, `break`/`continue`, narrow widths, IEEE-754 `NaN`) via `audit_ast_mir_differential_strict`, enforcing **0** `ast_accepted_mir_refuted` divergences.
- **Real Soundness, Completeness & Ergonomics Fixes Uncovered by D-29**:
  - **Per-function cache versioned isolation (`db.rs`)**: hashes function bodies, callees, and `D-08` checked semantics deterministically across both `std/` and user functions.
  - **`m4_m5` MIR verifier precision fixes (`verify_fn.rs`)**: assumes `List[RefinedScalar]` element refinements on `LoadIndex`, checks `inout` record `where` invariants at call-escape and return boundaries rather than mid-mutation `FieldStore`, and guards `__mir_assert` counterexamples with `has_call_approx` consistently with `mir_verify_ext.rs`.
  - **`Pattern::Range` L0 + SMT encoding (`smt/encode/exprs.rs`, `l0/eval.rs`), `bitpack` Bool-ITE equivalence (`l0/bitpack.rs`), and OOP `xs.push(v)` length-premise preservation (`fn_check_stmts.rs`)**.
  - **Triple-quoted string closing indentation (`crates/taut-syntax/src/lexer.rs`)**: `"""..."""` and `f"""..."""` strip the trailing newline plus horizontal whitespace before an indented closing `"""`, matching Swift / Kotlin / Java Text Blocks semantics.

### D-30 · Industry Standards Corpus (84 Tasks), Live `cvc5` Alethe Replay, Adversarial Red-Team & Continuous Fuzzing
- **Expanded 84-Task Industry Standards Corpus (`benchmarks/verification/standards/`, SV-COMP 138/138 = 100%)**:
  - Adds **24 clean-room MIT tasks** (16 `SAFE` / 8 `UNSAFE`) translated from major public verification, security, consensus, and floating-point standards:
    - **Algorithms & Balanced Trees (`std01`–`std06`)**: global sorting multiset frequency conservation + `forall` sortedness, CLRS AVL rotation balance factors + unbalanced mutant, Red-Black tree black-height + red-red safety, Tarjan SCC on-stack worklist & lowlink bounds + overflow mutant.
    - **Concurrency & Distributed Consensus (`std07`–`std12`)**: Peterson's mutual exclusion + missing-turn counterexample, Linux Kernel Seqlock zero-torn-read model check, Ongaro & Ousterhout Raft Election Safety (3-node TLA+ model) + double-vote split-brain counterexample, bounded MPSC channel conservation + linear send permit.
    - **SEI CERT-C & NIST Juliet / CWE Safety (`std13`–`std18`)**: INT30-C/INT32-C saturating/checked arithmetic & `INT32_MIN / -1` guards, CWE-190/680 allocation multiplication overflow, RFC/CWE-125 TLV packet parser + CWE-191 underflow mutant, SEI CERT INT33-C/CWE-369 Q16.16 fixed-point division, CWE-404/415 linear file transaction commit/rollback.
    - **IEEE-754-2019, Financial & Constant-Time Standards (`std19`–`std24`)**: `roundTiesToEven` `2^53` ULP boundary & Sterbenz Lemma, Section 6.3 signed-zero sign-preservation & reciprocal laws, Section 7.2 `(+Inf) - (+Inf) = NaN` and `0.0 / 0.0 = NaN` negative controls, FIX integer basis-points settlement fee conservation, and HACL*/BearSSL constant-time branchless select + `pack_bits` word packing.
  - All 54 `SAFE` tasks pass Dual-Kernel proof audit (1,170 certs), MIR execution parity (54/54), 5-perturbation Mariposa stability (270/270 runs, `UNSTABLE == 0`), and 84-benchmark AST↔MIR differential audit (0 divergences).
- **Live `cvc5` Alethe Proof Export & Zero-Solver Replay (`alethe.rs`, `smt/mod.rs`, `scripts/audit_alethe_coverage.py`)**:
  - `generate_alethe_proof_with_cvc5` and `scripts/audit_alethe_coverage.py` sanitize Z3-only options (`:timeout`, `:rlimit`, `:smt.random_seed`) via `without_z3_tuning` before invoking `cvc5 --dump-proofs --proof-format-mode=alethe`, failing closed whenever `cvc5` is installed on CI and fails to emit valid replayable Alethe proof certificates.
- **8-Family Deep 5-Way Fuzzer, Blind-Style Red-Team, Multi-Core Runtime Stress & Nightly Continuous Fuzzing**:
  - `scripts/fuzz_deep_compiler_5way.py` expands to **8 deep interaction families** (adding `recursive_adt_tuple` and `cert_bitvec_loops` with phase-rotated fault injection across every family), paired with a dedicated `nightly-continuous-fuzz` GitHub Actions job executing 460 daily UTC-seed-rotated randomized cases (160 deep 5-way + 300 grammar soundness AOT cases).
  - `crates/taut-verify/tests/adversarial_blind_audit.rs` gates 24 independent adversarial exploit vectors (integer/bitwise overflow, linear short-circuit/loop-exit bypasses, Law-of-Exclusivity aliasing, unsealed `mutate` escape, sibling loop scope leak, `Div`-in-`ghost` vacuity smuggling, Liskov strengthening, IEEE-754 NaN/Inf traps, and cache/flag isolation).
  - `crates/taut-cli/tests/multicore_concurrency_stress_e2e.rs` stress-tests Taut's compiled C11 multi-core runtime (8-worker `AtomicInt` CAS retry loops, 4×2 MPMC `Channel` conservation, 4-worker `Mutex` double-entry ledger, and 16-coroutine M:N `async` + `spawn_blocking`) across JIT and 5× consecutive LLVM AOT `-O2` executions with mandatory `live_objects == 0`.
- **Real Compiler & Verifier Bugs Uncovered and Fixed by D-30**:
  - **P0 `--mir-verify` unified `D-08` alignment (`taut-verify/src/lib.rs`, `taut-cli/src/cli/check.rs`)**: `verify_program_hybrid` checks unified `D-08` arithmetic/cast safety consistently with AST verification and receipts.
  - **`Option[IntLike]` / `Result[IntLike, IntLike]` SMT datatype wiring (`taut-prove/src/smt/query.rs`, `smt/encode/mod.rs`, `taut-verify/src/checker/{smt_bridge,contracts}.rs`)**: declares `TautOptionInt` / `TautResultInt` cleanly across parameters, locals, call returns, and `ensures`.
  - **`ExprKind::Match` support in `SmtQuery::expr_vars_declared` and `substitute_expr_idents` (`query.rs`, `helpers.rs`)**: prevents callee `ensures match result { ... }` postconditions from being dropped or left unsubstituted at call sites.
  - **Guaranteed out-of-bounds `List`/`Bytes` indexing (`contracts_kernel.rs`, `exprs.rs`, `fn_check_assign.rs`)**: `check_list_index_guaranteed_oob` rejects statically guaranteed `idx < 0` or `idx >= len(xs)` reads and writes (such as `xs[len(xs)]` or `xs[-1]`) at compile time with `E0410` while keeping unknown dynamic indices runtime-checked unless `@verify.checkfree` is active.
  - **OOP `xs.push(v)` SMT array-store framing (`fn_check_stmts.rs`), branch `__call_ret_*` guarded propagation (`exprs_dispatch.rs` + `contracts.rs::replace_call_ret_syms`), and `m4_m5` pure-function EUF congruence (`m4_m5/verify_fn.rs`)**.

### D-31 · C11 Runtime Sanitizers Gate (`ASan+UBSan+TSan`), Random-AST & Malformed-Input Fuzzers, Corpus-Wide `cvc5` Alethe Replay & Weak-Memory / Crypto Proofs
- **C11 Runtime Sanitizers CI Gate (`TAUT_SANITIZE` in `taut-llvm/driver.rs` + `scripts/audit_rt_sanitizers.py`)**:
  - `TAUT_SANITIZE=address,undefined` and `TAUT_SANITIZE=thread` instrument LLVM AOT builds (isolated in cache signatures, zero overhead and identical binary bytes when unset) with `-fsanitize=... -fno-omit-frame-pointer -g` (`-fno-sanitize-recover=all` for UBSan).
  - `scripts/audit_rt_sanitizers.py` enforces two mandatory negative controls (proving ASan catches a real heap OOB and TSan catches a real C11 data race) before gating `tests/stdlib/stdlib_collections_test.taut`, `benchmarks/snapshots/update.taut`, and a 5-part multi-core stress workload (8-worker `AtomicInt` CAS, 4×2 MPMC `Channel`, 4-worker `Mutex` ledger, 12-coroutine M:N `async` + `spawn_blocking`, and Biased-RC cross-thread promotion + `detach M`) under both ASan+UBSan and TSan with `live_objects == 0`.
- **Malformed/Deeply-Nested Compiler Robustness Fuzzer & Recursive Grammar-Driven Random-AST 5-Way Fuzzer**:
  - `crates/taut-verify/tests/fuzz_malformed_robustness.rs` runs 1,035 malformed, mutated, and 512-deep nested inputs through `taut_syntax::parse` → `taut_verify` → `taut_mir`, enforcing 0 panics, 0 stack overflows (even on 2 MB debug test threads), and bounded latency.
  - `scripts/fuzz_random_ast_5way.py` recursively synthesizes arbitrary nested expression trees (`if`, `match` ranges, arithmetic/bitwise/shifts, multi-width casts, bounded `while` loops, `List` CoW) with compositional interval tracking + fault injection across all 5 oracles (`WrongTrue == 0`, `AstMirDiv == 0`, `BackendMismatch == 0`, `RcLeaks == 0`).
- **Corpus-Wide Live `cvc5` Alethe Dual-Kernel Replay (`scripts/audit_alethe_coverage.py`)**:
  - Expands beyond single-file sampling to a 12-benchmark multi-track corpus slice (`vt01`, `vt04`, `sv01`, `sv03`, `sv05`, `sys01`, `sys08`, `std02`, `std04`, `std13`, `std17`, `std23`), auditing all 185 emitted L0 kernel steps through both Rust (`--solver kernel`) and Python (`audit_proof_kernel_independent.py`) and replaying live `cvc5` Alethe proofs across all 43 emitted `.smt2` VCs with strict Rust==Python parity on CI.
- **Expanded 89-Task Industry Corpus (`std25`–`std29`, SV-COMP 146/146 = 100%)**:
  - Adds multi-term Raft Log Matching & Leader Completeness (`std25` SAFE / `std26` stale-leader UNSAFE), RFC 8439 Sec 2.1.1 ChaCha20 Quarter-Round & 16-word `@verify.checkfree` block (`std27` SAFE, 77 L0-fast / 0 Z3), and Sewell et al. (2010) x86-TSO FIFO store-buffer Peterson mutual exclusion (`std28` unfenced UNSAFE counterexample vs `std29` `MFENCE`-fenced SAFE, 92 states exhaustive). All 57 `SAFE` tasks pass Dual-Kernel audit (1,290 certs), MIR execution parity (57/57), 5-seed Mariposa stability (285/285 runs, `UNSTABLE == 0`), and 89-benchmark AST↔MIR differential audit (0 divergences).
- **Real Compiler & Verifier Bugs Uncovered and Fixed by D-31**:
  - **Parser & Verifier stack-overflow / stack-frame bloat hardening (`taut-syntax/parser/{mod,exprs,stmts,items}.rs`, `taut-verify/checker/{fn_check_stmts,exprs,types}.rs`)**: added `MAX_PARSE_DEPTH = 64`, replaced 9 recursive binary precedence levels with iterative Pratt climbing (`parse_binop_prec`), made unary chains iterative, and extracted cold match arms with `#[inline(never)]` (eliminating 512-deep release SIGABRT and 16-deep debug stack overflows with neutral compile/runtime speed).
  - **Narrow-width integer bit-masking in `taut-mir` (`lower/exprs.rs`, `eval.rs`, `eval_builtins.rs`)**: uncovered by RFC 8439 ChaCha20 MIR-vs-JIT/AOT differential testing — propagated `List[NarrowInt]` element `val_int_specs` through `LoadIndex` and narrow integer methods (`wrapping_*`, `saturating_*`, `rotl`, `rotr`) and truncated narrow `Shl`/`UShr`/`BitNot` results to exact `(bits, signed)` widths matching LLVM.
  - **Negative constant divisor L0 interval bounds (`taut-prove/src/l0/eval.rs`)**: uncovered by random-AST fuzzing — added exact monotone interval bounds for `BinOp::Div` by negative constants (`d < 0`).

### D-32 · Verified Taut Runtime Microkernel Bootstrap (`packages/taut-rt-core/`) & Mechanized Lean 4 Core Taut Soundness Proof
- **Phase-1 Verified Taut Runtime Microkernel (`packages/taut-rt-core/rt_core.taut`)**:
  - Replaces error-prone C11 arithmetic, bounds clamping, bit-packing, Chase-Lev ring batching, and M:N `sysmon` preemption/`detach M` decision kernels across `taut_perceus_core.c`, `taut_portable_core.c`, and `taut_sync.c` with **9 single-source pure-Taut functions** statically proved under `taut check --mir-verify` with `@mem.no_heap`, `@verify.checkfree` (0 runtime traps, 0 heap allocs), and `@verify.model_check` (exhaustive 6-state proof of `TautP` ring mutual exclusion & `TN_P_SCHED` non-preemption).
  - **Zero-Overhead ThinLTO Fusion (`scripts/gen_rt_core.py`, `crates/taut-rt-src/ir/taut_rt_core.ll`, `crates/taut-rt-src/c/taut_rt_core_gen.h`, `taut-llvm/driver.rs`)**:
    - Native LLVM AOT ThinLTO builds (`-O3`/`-Oz`) compile `rt.c` with `-DTAUT_RT_CORE_USE_LLVM_IR=1` and link `taut_rt_core.ll` (`define hidden ... alwaysinline nounwind willreturn`), causing LLVM ThinLTO to inline the Taut-compiled IR directly into the C11 PAL with **0 residual call instructions, 0 residual symbols, 0 bytes binary bloat, and -1.2% / neutral runtime latency** vs pure C11.
    - Non-LTO targets (Cranelift JIT, Wasm32, Freestanding, MSVC, ASan/TSan) use the mechanically synchronized `static inline` C11 mirror in `taut_rt_core_gen.h`, verified bit-exact against `taut_rt_core.ll` across **108,000 differential test cases** (`scripts/audit_rt_core_bootstrap.py`).
- **Core Taut Mechanized Metatheory in Lean 4 (`proofs/lean4/CoreTautSoundness.lean` + `scripts/audit_lean4_soundness.py`)**:
  - Machine-checked LIVE in Lean 4.36.0 with **0 `sorry`**, **0 `admit`**, and **0 custom `axiom`s** (only standard Lean `[propext, Quot.sound]`), proving 7 foundational metatheorems for Core Taut:
    1. `env_split_lin_conservation` (linear resource conservation across substructural `EnvSplit`).
    2. `eval_type_soundness` & `refinement_soundness` (Type Preservation + semantic refinement predicate satisfaction `p n = true`).
    3. `linear_exact_once_conservation` (`v.linCount + consumed = envLinCount Γ + created` — zero leaks and zero double-consumes).
    4. `ghost_non_interference` & `ghost_erasure_typing` (erasing `ghost { ... }` blocks preserves both typing and exact runtime evaluation).
    5. `core_taut_progress_and_preservation` (Progress, Normalization, Preservation, and linear conservation combined).

### D-33 · Three-Tier Cache-Option Soundness Matrix, Zero-Split-Brain Compiler-Generated Lean 4 Proofs, ARMv8/Biased-RC Weak-Memory Models & `cargo-fuzz` Pipeline
- **Three-Tier Cache × Compiler-Options State-Machine Matrix (`crates/taut-cli/tests/cache_option_matrix_e2e.rs`)**:
  - Systematically cycles `{default, --mir-verify}` verification flags and `{O0, O2, O3, O2 -g, Os, O2 + TAUT_SANITIZE=address,undefined}` LLVM AOT modes against ONE shared persistent `TAUT_CACHE_DIR` on a 3-package project (`math/` + `probe/` + `main.taut`), asserting bit-exact behavioral equivalence against a fresh `TAUT_NO_CACHE=1 TAUT_NO_DISK_CACHE=1` cold oracle across `verify_v*`/`fn_v*`, per-package `.o`, and `fastbin_v1` (with live ASan OOB negative-control trap verification).
- **Eliminating Lean 4 Split-Brain (`crates/taut-prove/src/lean4.rs` + 3-Gate `scripts/audit_lean4_soundness.py`)**:
  - Upgraded `taut check --export-lean4` with a verified zero-`sorry` `BitVec 64` prelude (`tautBand`/`tautBor`/`tautBxor`/`tautShl`/`tautShr`, `tautBand_mask_bounds`, `tautPack_hi_lo`), `const` & `where` refinement exports, `BinOp::Implies` prop-mode lowering, and automatic zero-`sorry` proof synthesis (`synthesize_lean4_proof`) so all **14/14** exported runtime microkernel obligations in `packages/taut-rt-core/rt_core.taut` machine-check directly in Lean 4 with 0 `sorry` and 0 custom axioms.
  - Locked `proofs/lean4/CoreTautSoundness.lean` to the real Rust compiler via **Gate 1** (7 metatheorems), **Gate 2** (live `taut check rt_core.taut --export-lean4` + `verify-proofs --solver lean4` + `#print axioms`), and **Gate 3** (8 live Rust `taut check` + `taut run --backend mir` ↔ `CoreTautConformance.lean` positive & negative conformance proofs, 13 theorems, 0 `sorryAx`).
- **Expanded 92-Task Industry Corpus (`std30`–`std32`, SV-COMP 151/151 = 100%) & `cargo-fuzz` Harness (`fuzz/`)**:
  - Adds ARMv8/C11 non-FIFO Message-Passing litmus tests (`std30` relaxed UNSAFE counterexample vs `std31` `STLR`/`LDAR` acquire-release SAFE) and Taut's `D-11` Biased Reference Counting concurrent promotion protocol (`std32` SAFE: exhaustive zero-UAF, zero-double-free, zero-leak model check). All 59 `SAFE` tasks pass Dual-Kernel audit, MIR execution parity (59/59), 5-seed Mariposa stability (`UNSTABLE == 0`), and 92-benchmark AST↔MIR differential audit (0 divergences).
  - Adds standalone coverage-guided `libfuzzer-sys` harness (`fuzz/Cargo.toml`, `fuzz/fuzz_targets/fuzz_compiler_pipeline.rs`, excluded from default workspace members) fuzzing `parse -> check_program -> verify_program_via_mir -> export_program_to_lean4`.

### D-34 · Verified Pure-Taut Runtime Phase 2 (24 Zero-Trap Kernels Across All 5 Runtime Layers, 31/31 Live Lean 4 Theorems & Exhaustive Float16/BFloat16 Parity)
- **Expanded Modular `packages/taut-rt-core/` Package (9 → 24 Verified Pure-Taut Kernels)**:
  - Split into 4 cohesive D-26 modules (`rt_core.taut`, `ieee754.taut`, `bytes_text.taut`, `perceus_rc.taut`), all statically proved under `taut check --mir-verify` (`@mem.no_heap`, `@verify.checkfree`, 0 overflow/bounds/shift traps, 0 heap allocs) AND **31/31 live Lean 4 theorems** (0 `sorryAx`, 0 custom axioms).
  - **IEEE-754 Float16/BFloat16/Float64 (`ieee754.taut` → `taut_simd_rt.c` & `taut_portable_core.c`)**: replaces ~64 lines of hand-written C11 bit-twiddling and variable-trip subnormal `while` loop with O(1) branchless `taut_rt_core_f32_bits_to_f16`, `taut_rt_core_f16_bits_to_f32`, `taut_rt_core_f32_bits_to_bf16`, `taut_rt_core_bf16_bits_to_f32`, `taut_rt_core_f64_is_finite`, and `taut_rt_core_f64_is_nan` — exhaustively verified bit-exact across ALL **65,536** binary16 and ALL **65,536** bfloat16 bit patterns!
  - **Bytes / Text / UTF-8 / Raw Allocation (`bytes_text.taut` → `taut_portable_core.c` & `taut_systems_core.c`)**: replaces unchecked `cap * 2` and duplicated word-count arithmetic across `taut_str_slice`, `taut_str_concat`, `taut_buf_grow` (all 3 targets: Host, Wasm32, Freestanding), `taut_bytes_*`, and `taut_raw_alloc`.
  - **Perceus Biased-RC / Arena Alignment / Flat-SIMD Strides (`perceus_rc.taut` → `taut_perceus_core.c`)**: replaces raw C11 header bit-packing, arena bump alignment, and flat SIMD/POD stride switches with L0Fast + Lean 4 proved kernels (`taut_rt_core_biased_rc_init/owner/count`, `taut_rt_core_arena_align_up`, `taut_rt_core_flat_elem_bytes`).
- **Upgraded Lean 4 Proof Synthesizer (`crates/taut-prove/src/lean4.rs`)**:
  - Generalized `synthesize_lean4_proof` for multi-branch bitmask-bounded returns (`tautBand_mask_bounds`), constant-leaf bitwise classifiers, and finite equality-disjunction `requires` (`rcases` + `subst` + `omega`), discharging 31/31 `rt_core` obligations automatically in live Lean 4.
- **Verification & Performance Parity Gates (`scripts/audit_rt_core_bootstrap.py`)**:
  - 388,000+ bit-exact differential checks (`taut_rt_core.ll` vs C11 mirror + legacy IEEE-754 reference), 0 residual ThinLTO calls/symbols across all 24 kernels, faster-or-equal Float16 hot-loop throughput vs legacy C11 `while`-loop, and full `audit_rt_sanitizers.py` (ASan+UBSan+TSan, `live_objects=0`).

### D-35 · Minimal Verified Runtime Language Primitives (Raw Atomics, Restricted `@static_global` / `@thread_local`, & Cross-Target `@target`)
- **Restricted Module Storage (`@static_global var` & `@thread_local var` + `static_addr(name)`)**:
  - Parser (`taut-syntax/parser/items.rs`) accepts top-level `@static_global var` and `@thread_local var` declarations (mutually exclusive, stored on `ConstDecl` via `StaticStorage`).
  - Formal verifier (`taut-verify/checker/runtime_primitives.rs`) enforces:
    * **`E0825`**: only scalar primitives and raw pointers (`Ptr[T]`/`MutPtr[T]`) with compile-time constant initializers are permitted — eliminating Perceus RC leaks and static constructor/destructor order hazards by construction.
    * **`E0800` / `E0610`**: every read, write, and `static_addr(...)` requires an `unsafe` block and is forbidden inside `pure fn`, while remaining 100% compatible with `@mem.no_heap`.
    * Mutable statics are never constant-folded or pinned to their initial value in `L0Env`, SMT premises, `taut-mir`, or `taut-lower`.
  - Codegen emits native LLVM `@taut_static_*` (`global` / `thread_local global`) with zero wrapper overhead in `taut-llvm`, and per-generation TLS slots (`taut_jit_tls_slot_addr`) in Cranelift JIT (`taut-codegen`).
- **Formally Verified Raw-Pointer Atomic Intrinsics (`atomic_{load,store,xchg,fetch_add,fetch_sub,cas,cas_val}_raw`, `atomic_fence`)**:
  - Static L0Fast + L1-Z3 proofs (`E0415`, fail-closed) discharge exact C11 §7.17.7.4 / LLVM IR memory-ordering validity rules: loads in `{Relaxed(0), Acquire(1), SeqCst(4)}`, stores in `{Relaxed(0), Release(2), SeqCst(4)}`, RMW in `0..=4`, fences in `1..=4`, and `cmpxchg` partial-order soundness (`fail` cannot be `Release`/`AcqRel` and cannot be stronger than `succ`, forbidding `(Release, Acquire)`).
  - `taut-llvm` lowers directly to native zero-call LLVM IR instructions (`load atomic`, `store atomic`, `atomicrmw`, `cmpxchg`, `fence`); Cranelift JIT links the portable `taut_raw_atomic_*` runtime symbols.
- **Cross-Target Conditional Compilation (`@target(os = ..., arch = ...)` / `@cfg(...)` + `--target <spec>`)**:
  - `taut-syntax` validates OS/arch keys fail-closed (`macos`, `linux`, `windows`, `unix`, `wasm32`, `freestanding`, `aarch64`, `x86_64`, `wasm32`, `riscv64`, `riscv32`, `xtensa`) and `taut-pkg/loader.rs` filters items per-file before symbol merging so multi-file OS PAL packages (`pal/{darwin,linux,windows}.taut`) compile for every target with zero duplicate-symbol collisions and full cache isolation.
  - Gated end-to-end by `crates/taut-cli/tests/runtime_primitives_e2e.rs` (13 formal negative controls, symbolic L1-Z3 ordering proof, `@mem.no_heap` + zero-call LLVM IR inspection, 4-thread concurrent JIT/AOT/ASan+UBSan/TSan parity, and cross-target multi-file PAL cache isolation).

### D-36a · Pure-Taut Cross-OS Runtime PAL (`packages/taut-rt/`, Direct OS System Library ABI Mapping)
- **52 Verified Pure-Taut Runtime C-ABI Exports Replacing Intermediate C11 Glue**:
  - Modular D-26 package `packages/taut-rt/` (`rt_pal.taut`, `pal_darwin.taut`, `pal_linux.taut`, `pal_windows.taut`, `systems.taut`, `os_pal.taut`) built directly on `D-35` primitives (`@target(os = "macos" | "linux" | "windows")`, `@static_global`, `@thread_local`, `static_addr`, `atomic_*_raw`) and direct OS library bindings (`libSystem.B.dylib`, `libc.so.6` + `libm.so.6`, `kernel32` + `ucrtbase`):
    * **100% of `taut_systems_core.c` (29 functions)** replaced in native LLVM AOT (`taut_raw_{alloc,free,memcpy,memset,memcmp}`, `taut_cstr_to_text`, 8 `taut_math_*`, 7 `taut_gpu_*`, 8 native-LLVM-atomic `taut_raw_atomic_*`).
    * **Direct OS Monotonic Clock & Net Capability PAL (3 functions)** replaced in `taut_net.c` (`taut_time_now_ns` via zero-heap `clock_gettime_nsec_np` / stack-promoted `LinuxTimespec` `clock_gettime` / atomic-cached `QueryPerformanceCounter`, `taut_time_now_ms`, `taut_net_has_reuseport_lb`).
    * **Direct OS I/O, Env, CWD & Lock-Free Filesystem PAL (20 functions)** replaced in `taut_os.c` (`taut_sys_write_{stdout,stderr}`, `taut_sys_{env,set_env,cwd,file_ok,read_file,write_file}`, `taut_sys_fs_{open,read_bytes,write_bytes,seek,flush,close,read_file_bytes,write_file_bytes,exists,remove_file,rename,mkdir_all}`) using a lock-free 1,024-slot CAS handle table (`atomic_cas_raw` / `atomic_xchg_raw`, eliminating `g_open_files_mu` mutex) and direct per-OS `errno` (`__error` / `__errno_location` / `_errno`).
- **Compiler Enablers (`taut-llvm` & `taut-verify`)**:
  - Stack-promoted `@ffi.repr(C)` locals (`stmts_allow_stack_cstruct` + `stack_cstruct_allocas`) allow zero-heap `ptr_of`/`mut_ptr_of` call-argument borrowing (strictly non-escaping), eliminating heap traffic for OS structs such as Linux `timespec`.
  - `ir_module.rs` deduplicates `extern "C"` declarations against predeclared runtime symbols and `@ffi.export` definitions so Taut can self-host its own C-ABI runtime symbols cleanly.
- **Deterministic Generation, Live Linking & Performance/Sanitizer Parity Gates**:
  - `scripts/gen_rt_pal.py` compiles `packages/taut-rt/rt_pal.taut` into target-triple-neutral `crates/taut-rt-src/ir/taut_rt_pal_{darwin,linux,windows}.ll`, linked live into every native LLVM AOT build (cached `.o` with ThinLTO & `--gc-sections`, plus direct `.ll` under `TAUT_SANITIZE=address,undefined` / `thread`) with `#define TAUT_RT_PURE_TAUT_PAL 1` stripping all 52 C definitions from `rt.c`.
  - Gated by `scripts/audit_rt_pal.py` & `formal_eval_suite_e2e::pure_taut_pal_zero_drift_cross_arch_concurrency_and_perf_parity`: zero drift across 3 OS targets (60–65 L0-fast proofs, 0 Z3), 6/6 OS×Arch `clang -c` objects (`arm64/x86_64` × `darwin/linux/windows`), 4-thread concurrent lock-free handle table under ASan+UBSan+TSan (`live=0`), and 1.00× A/B runtime latency & binary-size parity vs legacy C11 PAL.

### D-36b · Pure-Taut Target-Neutral Core Runtime (`packages/taut-rt/core/`, 65 C-ABI Exports: 100% `AtomicInt`, Perceus `TautObj`/Text/CStruct/Cell & 100% `Bytes`/`BytesSlice`)
- **65 Target-Neutral Pure-Taut Runtime C-ABI Exports (Cumulative 141 Pure-Taut Runtime Functions)**:
  - Modular D-26 package `packages/taut-rt/core/` (`rt_core_abi.taut`, `sync_core.taut`, `perceus_core.taut`, `bytes_core.taut`), verified with `taut check` (36 L0-fast proofs, 0 Z3, `@mem.no_heap`) and compiled once into deterministic target-triple-neutral `crates/taut-rt-src/ir/taut_rt_core_abi.ll` (linked live into every non-tiny native LLVM AOT build alongside `taut_rt_pal_{darwin,linux,windows}.ll`, stripping all 65 legacy C11 definitions via `#define TAUT_RT_PURE_TAUT_CORE 1`):
    * **100% of `AtomicInt` (`sync_core.taut`, 7 exports)**: replaces all `taut_atomic_{new,load,store,fetch_add,fetch_sub,cas,swap}` in `taut_sync.c` with L0Fast-proved C11 memory orderings lowered directly to native LLVM atomic IR instructions.
    * **Perceus `TautObj`, `Text`, `CStruct`, `Cell` & `ListDataPtr` (`perceus_core.taut`, 15 exports)**: replaces `taut_rc_{set_rc_mask,get_field,set_field,set_field_raw,get_tag,get_len}`, `taut_text_{new,byte_len,eq}`, `taut_cstruct_{alloc,data_ptr}`, `taut_cell_{new,get,set}`, and `taut_list_data_ptr` in `taut_perceus_core.c` / `taut_portable_core.c`, bridged to the Biased-RC allocator via a 6-line `taut_rc_is_unique_abi` hook (inlined under ThinLTO).
    * **100% of `Bytes`, `BytesSlice` & `Text` Slice/Concat (`bytes_core.taut`, 43 exports)**: replaces `taut_byte_at`, `taut_str_slice`, `taut_byte_to_text`, `taut_str_concat`, `taut_text_cstr_ptr`, `taut_bytes_*` (all 18 LE/BE u16/u32/u64 read/write/push codecs, COW mutation, `append`/`append_range`/`copy_range`/`eq_range`/`clear`), `taut_slice_{len,get}`, and `taut_text_to_bytes` in `taut_portable_core.c`.
- **Self-Hosting Runtime Compiler Fix (`crates/taut-llvm/src/llvm_aot/ir_module.rs`)**:
  - Skips emitting runtime preamble `declare`s for any symbol present in `exported_c_defs`, allowing pure-Taut packages to `@ffi.export` core Perceus/Text/CStruct C-ABI symbols directly without IR redefinition errors.
- **Verification & Performance Parity Gates (`scripts/audit_rt_pal.py`)**:
  - Zero drift (`scripts/gen_rt_pal.py --check`), 12/12 OS×Arch `clang -O2 -c` clean compiles (PAL + Core ABI across `arm64/x86_64` × `darwin/linux/windows`), 4-thread concurrent `AtomicInt` + lock-free CAS FS + `Bytes`/`BytesSlice` COW + `Text` + `Cell` parity under AOT, Legacy C11 oracle, ASan+UBSan, and TSan (`live=0`), with measured A/B runtime latency **0.90×** (10% faster than legacy C11) and **1.00×** binary size parity.

### D-36c · Pure-Taut Runtime Phase 4 (100% `List`/Flat-List/Flat-POD-List, `TautBuf`, Bitops & Zero-Heap Formatting — 100 Core ABI + 52 PAL + 24 Microkernel = 176 Pure-Taut Runtime Functions)
- **35 Additional Target-Neutral Pure-Taut Runtime C-ABI Exports in `packages/taut-rt/core/` (65 → 100 Core ABI Exports)**:
  - Expands `packages/taut-rt/core/` with 4 modular D-26 files verified by `taut check` (69 L0-fast + 1 L1-Z3 proofs) and compiled into `crates/taut-rt-src/ir/taut_rt_core_abi.ll`, stripping ~1,000 more lines of C11 in native LLVM AOT via `#define TAUT_RT_PURE_TAUT_CORE 1`:
    * **`bitops_core.taut` (9 exports)**: 100% of Bitops (`taut_clz`, `taut_ctz`, `taut_popcnt`, `taut_bswap16/32/64`, `taut_rotl64/rotr64` lowered directly to native LLVM intrinsics) + `taut_list_elem_stride` (`ensures result >= 1`).
    * **`text_fmt_core.taut` (8 exports)**: IEEE-754 scalar conversions (`taut_int_to_float`, `taut_float_to_int`, `taut_float_is_nan`, `taut_float_is_finite`, `taut_float_bits`) + zero-heap stack-promoted `FmtScratch96` formatters (`taut_int_to_text` with overflow-safe `i64::MIN`, `taut_int_fmt_radix`, `taut_float_fmt_fixed`).
    * **`buf_core.taut` (7 exports)**: 100% of O(n) `TautBuf` (`taut_buf_{new,finish,push_str,push_slice,push_bytes_range,push_byte,push_int}`) with thread-local 256-byte SSO recycling (`@thread_local var g_buf_cache`).
    * **`list_core.taut` (11 exports)**: 100% of Perceus `List`, Flat-List & Flat-POD-List (`taut_list_{push,f32_filled,filled,pop_shrink,clear,extend,slice}`, `taut_flat_list_{filled,push}`, `taut_flat_pod_list_{filled,push}`), bridged to Biased-RC/realloc via 6 tiny ThinLTO-inlined ABI hooks.
- **Cross-GPU Offline Link Bundle Isolation (`crates/taut-llvm/src/llvm_aot/driver.rs`)**:
  - Guards `use_pure_taut_core` with `!is_cross_gpu_bundle` so offline single-file `<out>_rt.c` CUDA/ROCm/Vulkan cross-bundles remain 100% self-contained without requiring external `.ll` inputs.
- **Verification & Performance Parity Gates (`scripts/audit_rt_pal.py`)**:
  - `scripts/gen_rt_pal.py` runs `taut check` across all targets before compiling with `--unchecked-overflow` (eliminating redundant pointer-offset overflow traps while preserving explicit `rt_checked_alloc_bytes` & `i64::MIN` wrapping guards), enforces zero-heap stack promotion of `FmtScratch32`/`FmtScratch96` in `taut_int_to_text`, verifies 12/12 OS×Arch `.o` compilation, full `List`/Flat-List/RC-`List`/`TautBuf`/Bitops/Formatting parity across AOT, Legacy C11 oracle, ASan+UBSan, and TSan (`live=0`), achieving **0.97×** A/B runtime latency (3% faster than legacy C11) and **1.01×** binary size parity.

### D-37 · Single-Source Width-Typed Memory & Pointer MIR (`AddrOfLocal`, `MemLoad`, `MemStore`)
- **Canonical Width-Typed Raw Memory Instructions in `taut-mir`**:
  - Elevates scalar/pointer address-taking and width-typed memory access out of divergent per-backend AST handlers into three statically verified MIR instructions (`crates/taut-mir/src/lib.rs`, `verify.rs`, `lower/exprs.rs`):
    * `MirInst::AddrOfLocal { dst, name, is_mut, width_bytes, signed, is_float }` (`Ptr.of(x)` / `MutPtr.of(x)` on addressable scalar/pointer locals or materialized scalar rvalues, preserving exact slot width/signedness and disabling unsafe RC moves/FBIP reuse).
    * `MirInst::MemLoad { dst, ptr, width_bytes, signed, is_float, is_bool, volatile }` (`p.read()` / `p.read_volatile()` preserving exact pointee width `1 | 2 | 4 | 8`, signedness, float/bool tag, and volatility before pointer casts vanish).
    * `MirInst::MemStore { ptr, val, width_bytes, is_float, volatile }` (`p.write(v)` / `p.write_volatile(v)`).
  - Lowers `ExprKind::Unsafe(blk)`, pointer casts (`as Ptr[T]` / `as MutPtr[T]`), `ptr_is_null`, and `__ptr_add` directly in `taut-mir` without `MirInst::Unsupported`, while keeping buffer/`@ffi.repr(C)` pointers fail-closed on AST paths and raw-pointer aliasing fail-closed in pure M5 SMT (`MirVerifyOutcome::Unsupported`).
- **Unified Multi-Backend Semantics & Elimination of Cranelift JIT Scalar `MutPtr.of` Divergence**:
  - **`taut-mir::eval`**: Executes `AddrOfLocal`/`MemLoad`/`MemStore` over a 100% safe byte-addressable little-endian simulated stack (`MirStackMem`) with 8-byte redzones and frame-return deallocation (catching OOB & dangling pointer reads cleanly in safe Rust).
  - **Cranelift JIT (`crates/taut-codegen/src/jit/mir_lower*.rs`) & LLVM AOT (`crates/taut-llvm/src/llvm_aot/mir_lower*.rs`)**: Both lower `AddrOfLocal`/`MemLoad`/`MemStore` directly from `taut-mir` with explicit stack-slot backing for address-taken locals and narrow `i8/i16/i32` sign/zero-extending `LoadLocal`, eliminating the former Cranelift JIT AST divergence where `MutPtr.of(scalar)` wrote into a detached temporary copy instead of the local variable.
  - Gated by `taut-mir::passes::tests::d37_typed_memory_pointer_mir_lowering_verify_and_eval` and `taut-codegen/tests/mir_primary_parity.rs::d37_single_source_typed_memory_mir_3way_parity` (asserting 3-way MIR ↔ Cranelift JIT ↔ LLVM AOT `-O2` bit-exact parity, direct MIR lowering in both JIT and LLVM, and `live_objects == 0`).

### D-38 · Formal Verification Expansion (`abi-cafe` C-ABI Fuzzer, Hoare Loop-Invariant Lean 4 Synthesis & Mechanized Generics/`inout` Soundness)
- **`abi-cafe`-Style Cross-Compiler C-ABI Fuzzer (`scripts/fuzz_c_abi_cafe.py`, `crates/taut-codegen/tests/c_abi_cafe_e2e.rs`)**:
  - Generates deterministic randomized suites mixing `@ffi.repr(C)`, `@ffi.packed`, `@ffi.align(8|16|32)`, and Homogeneous Floating-Point Aggregate (HFA) structs across all 11 C-ABI scalar types (`Int8..UInt64`, `Float32`, `Float64`, `Bool`), plus bidirectional function-pointer callbacks (`c_fn_ptr` Taut → C and C function pointer → `c_call_ptr`).
  - Validates exact `sizeof`/`alignof`/`offsetof` and field-by-field roundtrip mutation against the live host C compiler (`clang`/`cc` / MSVC) under LLVM AOT `-O2`, plus Cranelift JIT ↔ LLVM AOT layout and `c_call_ptr` parity with `live_objects == 0`.
- **Hoare-Logic Loop-Invariant Lean 4 Proof Synthesis (`crates/taut-prove/src/lean4/loops.rs`)**:
  - Extends `taut check --export-lean4` to synthesize 0-`sorry` Lean 4 Verification Condition theorems for `while cond invariant I [decreases D] { body }` functions: initiation (`*_loop0_init`), symbolic path-split preservation + termination + early-return postconditions (`*_loop0_pres`), and loop-exit postconditions (`*_ensures_*`), including refined `List[Alias]` element bounds, Euclidean modulo bounds, bilinear product monotonicity, and 1-based Lean 4 `Prod` tuple projections (`ExprKind::TupleIndex`).
  - Machine-checked live in Lean 4 across **8/8 VerifyThis benchmarks** (`vt01`, `vt03`, `vt04`, `vt09`, `vt10`, `vt11`, `vt12`, `vt13` — 26/26 loop VCs, `0 sorryAx`, `0 warnings`, `0 custom axioms`).
- **Extended Mechanized Core Taut Metatheory (`proofs/lean4/CoreTautSoundness.lean`, `scripts/audit_lean4_soundness.py`)**:
  - Expands Core Taut's 0-`sorry`, 0-custom-axiom Lean 4 metatheory from 7 → **9 top-level theorems**:
    * `CoreTaut.subst_type_preservation`: any kind-respecting monomorphizing type substitution `σ : Nat → Ty` preserves typing, refinement soundness, and exact-once linear conservation across polymorphic expressions (`PolyHasType` → `HasType`).
    * `CoreTaut.inout_frame_preservation`: exclusive `inout` slot borrowing (`InoutBorrow`) preserves every disjoint frame slot (`j ≠ k → ρ'[j]? = ρ[j]?`), `StoreTyped Γ ρ'` (including all refinements), and whole-store linear resource conservation (`storeLinCount ρ' + d = storeLinCount ρ + c`).
  - Enforced across 4 live CI gates in `scripts/audit_lean4_soundness.py` (Gate 1: 9/9 metatheorems, Gate 2: 31/31 `rt_core` exports, Gate 2b: 8/8 VerifyThis loops / 26 VCs, Gate 3: 8/8 live Rust↔Lean conformance + generic/`inout` instantiations = 15 theorems).

### D-39 · Expanded 11-Family 5-Way Differential Fuzzer (`unsafe`/FFI/Multi-File Packages) & Dedicated Nightly Fuzz Workflow
- **Expanded 5-Way Differential Compiler Fuzzer (`scripts/fuzz_deep_compiler_5way.py`)**:
  - Expands procedural differential fuzzing from 8 → **11 generator families** (with per-round rotated sound + fault-injected negative controls across AST `taut check` ↔ MIR `--mir-verify` ↔ MIR Eval ↔ Cranelift JIT ↔ LLVM AOT `-O0`/`-O2` + `live_objects == 0`):
    * `unsafe_typed_mem`: exercises D-37 `Ptr.of`/`MutPtr.of`, narrow `Int8..UInt64`/`Bool` `.read()`/`.write()`/`.write_volatile()`, `.add(k)`, `.is_null()`, and byte-punning across all 5 oracles (fault control: raw deref outside `unsafe` rejected with `E0800`).
    * `ffi_cstruct_mem`: exercises `@ffi.repr(C)`/`@ffi.packed`/`@ffi.align(16)`, `size_of`/`align_of`/`offset_of`, `std.mem` (`alloc`/`memset`/`memcpy`/`memcmp`/`free`), and `c_fn_ptr` + `c_call_ptr` across JIT and LLVM AOT `-O0`/`-O2` (fault control: non-power-of-2 `@ffi.align(12)` rejected with `E0806`).
    * `multi_file_pkg`: synthesizes multi-file D-26 directory packages (`taut.toml` + `helper.taut` + `main.taut`) with private/public visibility and cross-module `requires`/`ensures` contracts across all 5 oracles (fault control: cross-module `requires` violation rejected fail-closed).
- **Dedicated Scheduled Nightly Fuzz Workflow (`.github/workflows/nightly-fuzz.yml`)**:
  - Runs daily (`04:30 UTC`) and on `workflow_dispatch` with zero PR CI latency impact: bounded nightly `cargo-fuzz` libFuzzer campaign on `fuzz_compiler_pipeline`, 220-case 11-family 5-way differential fuzzing, 300-case verifier soundness fuzzing, 100-case random AST fuzzing, and 24-seed `abi-cafe` host-C C-ABI layout/callback fuzzing.

### D-40 · Pure-Taut Runtime Phase 5 (211 Verified Runtime C-ABI Exports) & Shared Pure-Taut Runtime for Kova Backend
- **35 Additional Target-Neutral Pure-Taut Runtime C-ABI Exports in `packages/taut-rt/core/` (100 → 135 Required / 141 Total Core ABI Exports; Cumulative 211+ Pure-Taut Runtime Functions)**:
  - Expands `packages/taut-rt/core/` with 2 new modular D-26 files plus Perceus FIP/CoW completions (`taut_rt_core_abi.ll`, 100% `L0Fast` verified, zero `Z3` drift):
    * **`perceus_core.taut` (+4 exports)**: replaces `taut_text_data_ptr`, `taut_obj_fields_ptr`, `taut_rc_ensure_unique` (in-place uniqueness fast path + `taut_rc_cow_clone_slow_abi` fallback), and `taut_rc_drop_reuse` (full Perceus FIP in-place memory reuse loop + `taut_rc_stat_reuse_abi`), allowing sibling `bytes_core.taut` and `list_core.taut` to invoke `rt_rc_ensure_unique` directly inside the same D-26 package.
    * **`async_core.taut` (5 exports)**: replaces `taut_async_frame_alloc`, `taut_async_frame_alloc_overflow`, `taut_async_yield_create`, `taut_async_take_result`, and cycle-safe 64-hop `taut_async_wait_hint` in `taut_perceus_core.c` (with zero-symbol-drift `TAUT_SKIP_ASYNC` stub).
    * **`gpu_host_core.taut` (26 exports)**: replaces all 26 `taut_gpu_*` host fallbacks and O(1) branchless IEEE-754 F16/FMA scalar codecs in `taut_portable_core.c`.
- **Unified Pure-Taut Runtime Linkage Across LLVM AOT & Kova (`crates/taut-kova/src/driver.rs`)**:
  - Upgrades `ensure_kova_taut_rt_bridge_objs()` to compile and content-hash cache the exact same verified `taut_rt_core_abi.ll` + host `taut_rt_pal_<os>.ll` alongside a thin `#define TAUT_RT_PURE_TAUT_CORE 1` / `#define TAUT_RT_PURE_TAUT_PAL 1` C bridge (with automatic `TAUT_RT_LEGACY_C_PAL=1` or no-`clang` fallback), eliminating runtime behavioral drift between LLVM AOT and Kova.
- **Verification Gates**:
  - `scripts/audit_rt_pal.py` (12/12 OS×Arch `.o` compiles, ASan+UBSan+TSan `live=0`, A/B latency & binary-size parity), `multicore_concurrency_stress_e2e` (`live=0`), and `kova_backend_e2e` (10/10 PASS linking the shared Pure-Taut runtime).

### D-41 · Single-Source MIR Convergence (4-Way Wasm32 D-37 Memory Parity, `Stmt::Phase` Full MIR) & `H15 <= 2,400` Ratchet
- **Wasm32 Direct Single-Source D-37 Memory MIR Lowering (`crates/taut-wasm/src/wasm_general/mir_lower.rs`)**:
  - Lowers `MirInst::AddrOfLocal`, `MirInst::MemLoad`, and `MirInst::MemStore` (1/2/4/8-byte signed/unsigned integers, bools, and `f32`/`f64`) directly into Wasm 1.0 MVP linear-memory instructions using entry-allocated 8-byte linear-memory slots for address-taken locals, plus `float_to_int`/`int_to_float` cast builtins.
  - Extends `d37_single_source_typed_memory_mir_3way_parity` to full **4-way bit-exact parity** (MIR Oracle ↔ Cranelift JIT ↔ LLVM AOT `-O2` ↔ Standalone Wasm32 Direct on V8) with zero Wasm AST fallback.
- **Completeness Matrix Convergence (`crates/taut-verify/src/completeness.rs`, `docs/completeness-matrix.md`)**:
  - Promotes `Stmt::Phase` (`MIR Lower` & `MIR M5 Verify`) with a live executable probe (`Stmt` reaches **100.0% = 102/102**) and `MirInst::{AddrOfLocal, MemLoad, MemStore}` (`Wasm Direct` reaches **93.8% = 136/145**), reducing open `PARTIAL` entries from `120` → **`115`** (`0 GAP`).
- **Top-11 Monolith Decomposition & `H15` Ratchet (`2,500 → 2,400` LOC)**:
  - Decomposed all 11 workspace `.rs` files exceeding 2,400 lines into cohesive submodules (`dep_kernel_tests.rs`, `tensor_graph_wgsl.rs`, `expand_specialize.rs`, `parser/patterns.rs`, `exprs_call_dispatch.rs`, `exprs_type_check.rs`, `fn_gen_flat.rs`, `lower_interfaces/exprs_call.rs`, `kova/containers.rs`, `part_07_concurrency_and_build.rs`, `part_08_systems_and_l0_loops.rs`) while keeping all `H16` TCB kernel paths intact, and tightened `H15:arch-monolith` in `scripts/audit_hygiene.py` to `<= 2,400` lines.

### D-42 · Mechanized `StateMachine` Ghost-Erasure Bisimulation & Biased-RC Ownership/Promotion Soundness in Lean 4 (11 Theorems, 0 `sorry`)
- **Extended Core Taut Metatheory (`proofs/lean4/CoreTautSoundness.lean`, `scripts/audit_lean4_soundness.py`)**:
  - Expands Core Taut's 0-`sorry`, 0-custom-axiom mechanized Lean 4 metatheory from 9 → **11 top-level theorems**, machine-checked live in Lean 4.36.0 (`#print axioms` verifies zero `sorryAx`, zero `Classical.choice`, zero custom axioms):
    * **`CoreTaut.state_machine_inductive_and_ghost_erasure_soundness`** (0 axioms!): formalizes `StateMachine` inductive invariant preservation across arbitrarily long finite traces AND proves reachability bisimulation (`(∃ g, SMReach sm (r, g)) ↔ ObsReach (EraseSM sm) r`) and projected safety invariant preservation under zero-byte `ghost` erasure.
    * **`CoreTaut.biased_rc_ownership_and_promotion_soundness`**: formalizes Taut's `D-11`/`D-34` Biased-RC state machine (`Local(owner, n)` / `Promoted(n)` / `Freed`), proving exact-once deallocation (`frees ≤ 1`), absorbing `.freed` terminal state (zero UAF / zero double-free), irreversible promotion monotonicity (promoted handles never revert to non-atomic thread-local RC), and owner-exclusive unique in-place CoW mutation (`mutInPlace tid`).
- **Upgraded Built-in Vericoding Agent Skills (`skills/taut-*/SKILL.md`, `taut skill`)**:
  - Updated all 4 embedded agent skills (`taut-core`, `taut-vericoding`, `taut-metaprogramming`, `taut-boundary-audit`) for `v0.6.0` (`D-26` directory packages, `pack_bits`, `quote match_arms`, `@derive(FromRepr, Name)`, `taut check --mir-verify`, `--export-lean4`, `--backend kova`, and turnkey `taut receipt` + `taut verify-proofs --solver all` + `--validate-lowering` review pipelines).

### D-43 · Native Typed `MirType` Scalars, Unified MIR Perceus + Kova Recursive Drops, MIR↔KIR & Invariant-Loop Translation Validation, 14-Theorem Lean 4 Metatheory, 5-Way Differential Fuzzing & Pure-Taut Runtime Phase 6 (260 Exports)
- **First-Class Native Scalar `MirType` (`crates/taut-mir/src/{lib.rs, verify.rs, lower/exprs.rs, lower/exprs_calls.rs}`)**:
  - Promotes `MirType` from erased `Int`/`Float` + side-table width maps (`val_int_specs`/`local_int_specs`/`record_field_int_specs`/`fn_ret_int_specs`) to first-class native scalar variants (`Int`, `UInt64`, `Int8`, `UInt8`, `Int16`, `UInt16`, `Int32`, `UInt32`, `Bool`, `Float`, `Float32`, `Text`, `Unit`, `Any`), deleting all 4 duplicate side tables and splitting `lower/exprs.rs` (`2,388` → `1,248` + `exprs_calls.rs` `890`).
  - `verify_mir_fn` rejects signed `BinOp` (`Lt`/`Le`/`Gt`/`Ge`/`Div`/`Mod` on `UInt64` operands; `Shr` on `UInt64` LHS) fail-closed before any backend lowering, eliminating silent unsigned-to-signed degradation across `List[UInt64]` indexing, `Record.UInt64` fields, and `wrapping_*` method calls.
- **Unified Backend-Agnostic MIR Perceus Ownership Pass & Pure-KIR Recursive Record Drops (`crates/taut-mir/src/perceus.rs`, `crates/taut-kova/src/{drop_ir.rs, validate.rs, reclaim.rs}`)**:
  - Centralizes overwrite reclamation, scope-exit drops, dead-move zeroing, read-only borrow loads, and `safe_owned_block_params` (`?` / `match` merge ownership) in `taut_mir::perceus::{compute_mir_perceus_plan, audit_mir_perceus_plan}` with a fail-closed 5-invariant static CFG ownership auditor.
  - `taut-kova` consumes `MirPerceusPlan` prior to `compute_ssa_locals`, computes transitive nested record drop graphs (`RecordDropGraph`, arbitrary nesting depth `>= 1`), and emits pure-KIR `@__kova_drop_rec_<Rec>(ptr<as0>, ptr<as0>, i64 %is_child)` helpers honoring the 3-bit pre-header (`0` dropped, `1` heap local-unique, `2` shared, `3` heap slot-owned, `5` stack `agg_slots`) with zero new C runtime functions.
  - Replaces single-counter `enum_non_ret_loads == 1` with exact CFG mutually-exclusive path reachability in `validate.rs` and extends `compute_fresh_enum_return_fns` to method calls, freeing moving `match Ok(v) / Err(e)` unwraps and `?`-unwrapped `Bytes`/`Record` values on every loop iteration.
- **MIR ↔ Kova KIR Translation Validation & Invariant-Guarded Unbounded Loop Cutpoint TV (`crates/taut-kova/src/translation_validation.rs`, `crates/taut-llvm/src/translation_validation/loop_cutpoint.rs`)**:
  - Wires `taut build --backend kova --validate-lowering` (running strictly prior to fastbin cache short-circuit) to verify MIR ↔ emitted Kova KIR equivalence in Z3 `QF_BV` / `QF_FPBV` across signed/unsigned 64-bit arithmetic/shifts/comparisons, narrow casts, IEEE-754 `NaN !=` ordering, `fptosi`/`fptoui`/`sitofp`/`uitofp`, branches/switches, and 1-step inductive loop cutpoints (both slot-carried and block-param-carried KIR loops).
  - Extends `taut-llvm`'s unbounded `while`-loop cutpoint TV to encode `MirLoopInfo.invariants`, prove base + inductive step preservation in `QF_BV`, and guard cutpoint parity obligations with verified loop invariants (`sdiv i, 2 == lshr i, 1` under `invariant i >= 0`).
- **14-Theorem Lean 4 Core Taut Metatheory & 5-Way Differential Fuzz Gate (`proofs/lean4/CoreTautSoundness.lean`, `crates/taut-cli/tests/five_way_differential_fuzz.rs`)**:
  - Expands Core Taut's live Lean 4.36.0 metatheory (`0 sorryAx`, `0` custom axioms) from 11 → **14 top-level theorems**, adding `perceus_fip_reuse_and_recursive_drop_soundness`, `generic_monomorphization_soundness`, and `comptime_hygienic_expansion_soundness` gated by `scripts/audit_lean4_soundness.py`.
  - Adds deterministic 5-way differential fuzz suite (`MIR Oracle ↔ Cranelift JIT ↔ LLVM AOT -O2 ↔ Kova -O2 + --validate-lowering ↔ Wasm32 Direct on V8`) enforcing bit-for-bit parity across `UInt64`, narrow casts, IEEE-754 NaN, nested record MVS CoW, `Result`/`Option` `?`, and loops.
- **Pure-Taut Runtime Phase 6 (+67 Verified C-ABI Exports → 260 Total; -808 Active C11 LOC)**:
  - Expands `packages/taut-rt/core/` (`simd_core.taut` +54: 100% IEEE-754 F16/BF16 & 50 SIMD vector ops; `perceus_core.taut` +2: `taut_rc_alloc`/`taut_rc_alloc_overflow`; `text_fmt_core.taut` +2: `taut_parse_float`/`taut_parse_f32`; `sync_core.taut` +1: `taut_atomic_mem_fence`; `aot_print_core.taut` +4: zero-heap `taut_rt_print_{int,bool,int_part,bool_part}`) and `packages/taut-rt/os_pal.taut` + `pal_{darwin,linux,windows}.taut` (+4: `taut_time_unix_secs`, `taut_sys_fs_errno_kind`, `taut_sys_read_line`, `taut_sys_is_eof`), guarding **92.9%** of `taut_simd_rt.c` and **3,112 LOC** of C11 total under `#ifndef TAUT_RT_PURE_TAUT_CORE` / `#ifndef TAUT_RT_PURE_TAUT_PAL`.
  - Verified by `scripts/audit_rt_pal.py` (260 exports zero drift, 12/12 OS×Arch `.o`, ASan+UBSan+TSan `live=0`, parity latency & 1.01× binary size) and monolith splits keeping all workspace `.rs` files cleanly below the `H15 <= 2,400` LOC cap (`lower_ops.rs`, `record_cow.rs`, `analysis_pod.rs`, `part_09_bitfields_and_round5.rs`).

### D-44 · Formally Verified Pure-Taut Runtime Core & C11 Runtime Reduction Phases 7–8 (354 Total Exports, -1,692 Active Hosted AOT C11 LOC)
- **Expanded Zero-Trap `@verify.checkfree` Microkernel & Runtime Protocol Model Checking (`packages/taut-rt-core/protocols.taut`)**:
  - Expands `packages/taut-rt-core/` from 24 → **36** `@mem.no_heap @verify.checkfree @ffi.export` zero-trap kernels (`49/49` live Lean 4.36.0 machine-checked theorems in Gate 2, `0 sorryAx`, `0` custom axioms; `460,400`-case C11 differential test + `opt -O2` 0 residual calls + `2.10×` F16 speedup).
  - Verifies **4 exhaustive runtime `@verify.model_check` state machines**: `PmState` (P/M detach & handoff), `ChanState` (bounded MPMC channel bounds & sent-minus-recvd conservation), `WeakState` (weak control-block zero-UAF lifecycle), and `FipState` (Perceus FIP unique-only reuse conservation).
- **Zero-`unsafe` Production Runtime Math Core & Lean 4 Gate 2c (`packages/taut-rt/core/verified_math.taut`, `crates/taut-prove/src/lean4/synth.rs`)**:
  - Centralizes 39 `@mem.no_heap` pure runtime index, capacity, growth-loop, bit-packing, and bounds helpers in `verified_math.taut` with **zero `unsafe` blocks** (enforced fail-closed by `scripts/gen_rt_pal.py` and `scripts/audit_lean4_soundness.py`) and **60/60 live Lean 4.36.0 machine-checked theorems** (`Gate 2c`, `0 sorryAx`, `0` custom axioms, bringing total live Lean 4 suite to **164 theorems** across Gates 1/2/2b/2c/3).
  - Enhances `crates/taut-prove/src/lean4/synth.rs` Boolean tactic normalization (`Bool.and_eq_true`/`decide_eq_true_eq`) for zero-`sorry` synthesis of `Bool`-returning `ensures` contracts; `scripts/gen_rt_pal.py` enforces a permanent `>= 100` formal contract clause ratchet across `packages/taut-rt/`.
- **Pure-Taut Runtime Phases 7 & 8 (`packages/taut-rt/{core,sync,os_pal,pal_*}.taut` → 318 C-ABI Exports + 36 Microkernel Exports = 354 Total)**:
  - **Phase 7 (`taut_rt_core_abi.ll`, 204 → 219 exports)**: migrates zero-libc `taut_float_to_text` / `taut_f32_to_text`, 6 `Weak` control-block hash-registry ops (`weak_core.taut`), `taut_rc_cow_clone_slow_abi`, `taut_rc_register_drop` / `taut_rc_lookup_drop_abi`, `taut_rc_make_shared_children_abi`, and 3 stackless async poll functions (`taut_async_yield_poll`, `taut_async_yield_poll_ptr_abi`, `taut_async_poll_frame`).
  - **Phase 8a (`taut_rt_sync_abi.ll`, 29 exports, linked only when `uses_sync == true`)**: migrates Mutex (6), Bounded/Unbounded MPMC Channel + Fair 2-Way & N-Way Select (10), Condvar with ns timeout + 64-bucket Sharded Futex `wait32`/`wait64`/`notify` (9), and Lazy `AsyncBlockingPool` (4) into a dedicated optional IR module (`TAUT_RT_PURE_TAUT_SYNC`) shared by LLVM AOT and Kova with zero scalar binary-size overhead.
  - **Phase 8b (`taut_rt_pal_{darwin,linux,windows}.ll`, 56 → 70 exports)**: migrates 14 direct OS file-descriptor & POSIX `*at` capability syscalls (`last_errno`, `set_errno_abi`, `close_fd`, `read_fd`, `write_fd`, `lseek_fd`, `symlinkat`, `readlinkat`, `linkat`, `unlinkat`, `mkdirat`, `renameat`, `utimensat`, `ftruncate`).
  - Reduces hand-written active hosted AOT C11 in `crates/taut-rt-src/c/` from `5,471` → **`3,779` LOC (-30.9%, -1,692 LOC)** while maintaining **18/18** OS×Arch `.o` compilation, ASan+UBSan+TSan `live=0`, `1.00×` runtime latency parity, and `1.02×` binary-size parity (`scripts/audit_rt_pal.py`).

### D-45 · Kova P0/P1 Lowering & Cross-Platform Alignment, AST-Sprawl & `H15 <= 2,250` Consolidation, Compiler-Native Houdini Inductive Synthesis & Parallel LLVM Cold/Edit-1L Acceleration
- **Kova P0/P1 Lowering, Loop Reclamation & Cross-Platform Parity (`crates/taut-kova/src/{kbc,microkernel,calls,calls_method,drop_ir,reclaim,lower,driver,driver_bridge}.rs`)**:
  - **P0 Unaligned `Bytes` & Hardware Bitcast/Float Lowering**: adds KBC opcodes `OP_UITOFP(85)`, `OP_FPTOUI(86)`, `OP_BITCAST(87)`; lowers `Bytes.{read,write}_u{16,32,64}_le` to 6 inline `align 1` KIR microkernels (`__kova_mk_bytes_{read,write}_u{16,32,64}_le`) and lowers `f64`/`f32_{to,from}_bits` and `u64_to_f{32,64}` directly to native KIR `bitcast`/`uitofp`.
  - **P1 Constant-Memory Loop Reclamation**: adds `FLAT_SHELL_DROP_KEY` (`@__kova_drop_flat_shell`) for 0-COW-field heap records and non-escaping fresh `Option`/`Result` locals (guarded fail-closed by `enum_local_live_copy_escapes`), `compute_freeable_enum_plan` (`after_field_load`, `after_tag_eq`, `on_branch_entry`), 16-byte `[0, tag]` `.rodata` enum singletons, and stack-promoted `AllocEnum`/`AllocTuple` (`hdr = 5`).
  - **Cross-Platform Parity**: enables `aarch64-windows` target lowering, Linux `-ldl`/`-fPIC`, Windows `-Wl,/OPT:REF`, and cross-OS bridge unit tests (`ensure_kova_taut_rt_bridge_objs`).
- **AST-Sprawl Consolidation & `H15` Structural Ratchets (`crates/taut-syntax/src/ast_helpers.rs`, `scripts/audit_hygiene.py`)**:
  - Consolidates shared AST traversal/analysis helpers (`pattern_binds_name`, `visit_{std,ext}_compound_expr_children`, `count_ident_occurrences_*`, `expr_mentions_ident`, `block_mentions_ident`, `expr_has_no_return_or_break`, `collect_fn_return_exprs`, `fn_is_small_non_recursive_leaf`) in `taut-syntax`, reducing `taut-llvm/src` `ExprKind::` (`756` → `595`) and `Stmt::` (`256` → `196`).
  - Decomposes all 18 workspace `.rs` files exceeding `2,250` LOC into cohesive submodules and ratchets `scripts/audit_hygiene.py` permanently to `H15:arch-monolith <= 2,250` LOC and `H15:ast-sprawl` `taut-llvm <= (610, 210)`.
- **Compiler-Native Houdini Inductive Loop-Invariant Synthesis (`crates/taut-verify/src/checker/helpers_loops_houdini.rs`)**:
  - Implements a sound Flanagan–Leino greatest-fixpoint Houdini synthesizer inside `taut-verify` over exact bounded symbolic paths of pure scalar `Int` loops (never assuming unproved `assert`/`ghost` statements; soundly over-approximating opaque/nondeterministic guards and assignments; failing closed on non-convergence).
  - Automatically synthesizes inductive linear/octagonal/affine invariants for unannotated loops (including proving an additional `sub nsw` inside production `taut_rt_core_abi.ll`) and raises official permissive SV-COMP (`sosy-lab/sv-benchmarks`, 29 Apache-2.0/BSD dirs, 2,027 `.yml` tasks) from `197` decided (`+254`) → **`256` decided (`CT=104`, `CF=152`, Score `+360`, `WrongTrue=0`, `WrongFalse=0`, Precision `100.00%`)**.
- **Parallel Pure-Taut Runtime IR Compilation & Zero-Probe Edit-1L Fast Path (`crates/taut-llvm/src/llvm_aot/{rt_parallel.rs, driver.rs}`)**:
  - Partitions the 709 KB `taut_rt_core_abi.ll` into 4 parallel semantic chunks (`core_a..d`) plus an optional 5th SIMD chunk (`core_simd`, 123 KB, omitted on non-SIMD builds) compiled concurrently with user IR units and cached individually.
  - Defers and disk-caches the macOS ThinLTO host probe (`host_supports_thin_lto`) behind `wants_thin_lto` (0 ms probe overhead on `-O0`/`-O2`) and adds a single-invocation `clang` Edit-1L direct-link path when runtime `.o` caches are warm, reducing stdlib cold `-O2` AOT build latency (`969.7 ms` → `257.9 ms`, `-73.4%`) and Edit-1L latency (`294.2 ms` → `154.7 ms`, `-47.4%`) while preserving `1.00×` runtime latency parity (`audit_rt_pal.py`).

### D-46 · Seamless Incremental `@verify.lean` Bridge, 15-Theorem Metatheory & `Bytes` Axioms, Pure-Taut Runtime Phases 9–10 (`std.os.vmem`/`std.sync.futex`), Zero-Leak `--no-runtime` & Per-Package Kova Compilation
- **Seamless Incremental `@verify.lean` Bridge & Reverse Feedback (`std/verify/verify.taut`, `crates/taut-prove/src/lean4/bridge.rs`, `crates/taut-verify/src/{checker/lean_bridge.rs, db.rs, receipt.rs}`, `crates/taut-cli/src/cli/prove_lean.rs`)**:
  - `@verify.lean(by = "...")` and `@verify.lean(proof = "...", theorem = "...")` add zero lexer keywords, fail closed (`E0752`) on `unsafe`/`extern "C"`/`inout`/impure functions, export single-source read-only `TautSpec.lean` with named `TautObligation.*` propositions, and verify via anti-split-brain audit stubs (`_taut_audit_check` + `#print axioms`) rejecting `sorryAx`, `admit`, `axiom`, `unsafe`, `implemented_by`, and `native_decide`.
  - Verification inherits directly into `taut check`, `taut build`, `taut test`, and zero-arg workspace discovery (`./taut.toml`) with content-addressed disk certificate caching (`lean_certs/`, `VERIFY_CACHE_VERSION = v36`, `FN_VERIFY_CACHE_VERSION = v25` hashing referenced `.lean` bytes): unchanged proofs hit cache in 0 ms, edits to `.taut` or `.lean` auto-reprove fail-closed, certified `ensures` feed back into caller `L0Fast`/`L1-Z3` summaries, and receipts record `PROVED_CLEAN` with 0 taint. `taut prove --lean` provides non-destructive workspace scaffolding.
- **15-Theorem Lean 4 Metatheory, `Bytes` Endian Axioms & Cross-Module Lean 4 Export (`proofs/lean4/CoreTautSoundness.lean`, `crates/taut-prove/src/{l0/bytes.rs, smt/encode/bytes.rs, lean4/*}`)**:
  - Theorem 15 (`CoreTaut.tracked_borrow_record_header_soundness`) machine-proves exact-once shell reclamation, zero-UAF promotion/fallback, and nested `FieldStore` non-poisoning across Taut-Kova's Tracked-Borrow Record Header state machine (`0 sorryAx`, `0` custom axioms).
  - `L0Fast`, L1 SMT, and `LEAN4_BYTES_PRELUDE` enforce little-endian `u16`/`u32`/`u64` write/read roundtrip, length preservation, and disjoint-offset frame axioms; `--export-lean4` emits transitive imported `structure`/`inductive`/`abbrev` definitions and escapes Lean 4 reserved keywords (`scripts/audit_lean4_soundness.py`: 195 live Lean 4 theorems across Gates 1/2/2b/2c/2d/3).
- **Zero-Copy Pure-Taut Runtime Phases 9–10 & Shared `std.os.vmem` / `std.sync.futex` (`packages/taut-rt/**`, `std/os/vmem/`, `std/sync/futex.taut`, `crates/taut-rt-src/`)**:
  - Eliminates 85 `malloc`+copy+`free` C-string/scratch sites via zero-copy NUL-terminated `rt_text_cstr` and stack-promoted `@ffi.repr(C)` buffers (enforced fail-closed by `scripts/gen_rt_pal.py`), adds pure-Taut cross-OS W^X + guard-page `std.os.vmem` (`linear record WritableCodeMem -> ExecCodeMem`, `VirtualRegion`) and `std.sync.futex`, and expands Pure-Taut Runtime to **363 C-ABI exports** (`3 OS × 96 PAL + 227 Core + 40 Sync`, `-753` active hosted AOT C11 LOC, `audit_rt_pal.py` `0.93×` faster than legacy C11, ASan+UBSan+TSan `live=0`, `78/78` Lean 4 Gate 2c `rt_math` theorems).
- **Zero-Leak `--lib static --no-runtime`, Expanded Kova TV/Validator, Early Frontend Memory Reclamation & Per-Package Kova Split Caching (`crates/taut-kova/src/{driver, split, translation_validation, validate}*.rs`, `crates/taut-llvm/src/llvm_aot/driver.rs`, `crates/taut-cli/src/cli/build.rs`)**:
  - `--lib static --no-runtime` emits zero `_taut_rc_*`/`_taut_assert_fail`/`_taut_rt_*` symbols on both LLVM and Kova; `--backend kova --lib shared` enforces D-19 `@ffi.export`-only symbol visibility; `--backend kova --target wasm32` compiles pure scalar/loop/record programs with zero C11 externs.
  - `taut-kova` Z3 translation validation covers narrow integers, `QF_FPBV` float bitcasts, and `QF_ABV` align-1 `Bytes` microkernels; `validate.rs` Check 6 enforces Tracked-Borrow balance and nested `FieldStore` non-poisoning.
  - Owned build pipelines drop `Program`, `CheckReport`, `MirProgram`, and serialized KIR before backend codegen, bound multi-package `clang` concurrency (`TAUT_CLANG_JOBS`), and partition multi-package Kova builds into content-addressed per-package `.o` caches with bounded isolated subprocess compilation (`TAUT_KOVA_JOBS`) and small-leaf cross-unit inlining, cutting cold Kova `-O3` peak RSS by ~49% and Edit-1L codegen by ~22× with zero runtime regression.

### D-47 · Pre-MIR Kova `fastbin_cache` & Non-POD/Bulk-`Bytes` Optimization, Pure-Taut Runtime Phase 11 (`std.os.net`), Package DAG/Public-Digest Isolation, LSP `@verify.lean` Stage C & Pure-Taut Ecosystem Subpackages
- **Pre-MIR Kova `fastbin_cache`, Non-POD Parse-Loop RSS Reclamation, Bulk-`Bytes` Throughput & ABI Guard (`crates/taut-kova/src/{fastbin,analysis,drop_ir,containers,driver_bridge,lower,microkernel,ffi_bridge}.rs`, `crates/taut-cli/src/cli/build.rs`)**:
  - Whole-program Kova `fastbin_cache` resolves immediately after `verify_program_cached` (before SSA MIR/KIR emit), hashing full source digest, `VerifiedMir` proof sets, target/opt/overflow/debug/runtime/output/soname flags, `TAUT_SANITIZE`, `KOVA_NO_FFI`/`TAUT_KOVA_NO_SPLIT`/`TAUT_KOVA_MIN_ABI_VERSION`, `taut` + `kova`/`libkova` fingerprints, and companion C/link inputs, bypassing on `--emit-kir`/`--dump-kir`/`--emit-ir`/`--save-temps`/`--no-cache`/`--validate-lowering` and cutting warm Kova builds on 1,093-fn `wasmvm` from `3.60s` → `0.55s` (`6.5×` faster).
  - Enables flat POD record representation inside `Enum`/`Option`/`Result` and nested `List[List[PodRec]]`, expands `SLOT_OWNED` (`3`) recursive pure-KIR drop helpers (`@__kova_drop_rec_*`, `@__kova_drop_list_*`, `kova_taut_list_pop_rec`, tracked-borrow handoff, dead RO temp drops, unused owned `BlockParam` drops), reducing `go-guest.wasm` Kova peak RSS by ~45–46% with 0 ASan/UBSan findings.
  - Lowers bulk `Bytes` (`bytes_new_cap`, inline `__kova_mk_bytes_clear`, unique-ownership `memcpy`/`memmove` fast paths in `append`/`append_range`/`text_to_bytes`), lifting `bench-p3` 64 KB throughput to `314K+ req/s` (`2.72 MiB` RSS, `+22.7%` faster than LLVM `-O3`).
  - `ffi_bridge.rs` enforces `kova_abi_version() >= MIN_KOVA_ABI_VERSION` (`700`, overridable upward via `TAUT_KOVA_MIN_ABI_VERSION`) at runtime and falls back cleanly to CLI `kova` with a one-time diagnostic on mismatch.
- **Pure-Taut Runtime Phase 11 & Cross-OS `std.os.net` Primitives (`packages/taut-rt/{net_pal,pal_*,core/verified_math}.taut`, `std/os/net/{net,net_test}.taut`, `crates/taut-rt-src/`)**:
  - Adds 7 stack-buffer zero-malloc cross-OS C-ABI exports (`taut_net_tcp_connect_timeout`, `taut_net_poll_readable`, `taut_net_ignore_sigpipe`, `taut_net_set_nonblocking`, `taut_net_set_timeout`, `taut_net_set_reuseport`, `taut_net_tcp_connect_nb`), expanding Pure-Taut Runtime to **370 C-ABI exports** (`3 OS × 103 PAL + 227 Core + 40 Sync`, 26 zero-copy/zero-malloc PAL exports, `-83` active hosted AOT C11 LOC, `audit_rt_pal.py` `0.94×` vs legacy C11, `85/85` Lean 4 Gate 2c `rt_math` theorems), and exposes canonical H10/H13-compliant OOP methods on `std.os.net`.
- **Package DAG (`E0111`), Public-Interface Digest Isolation & LSP `@verify.lean` Stage C (`crates/taut-pkg/src/dep_graph.rs`, `crates/taut-verify/src/{pkg_digest,db}.rs`, `crates/taut-cli/src/{cli/check.rs,lsp/lean_bridge.rs}`)**:
  - Enforces deterministic topological Package DAG construction and fail-closed `E0111` cycle diagnostics across both source imports and `taut.toml` dependencies, exposed via `taut check --print-dep-graph`.
  - Computes span/comment/whitespace-agnostic per-package `public_interface_digest` (`VERIFY_CACHE_VERSION = v37`, `FN_VERIFY_CACHE_VERSION = v26`), hashing downstream-visible `pub` declarations/contracts and unfolded `pub pure` bodies while excluding private bodies so upstream private edits hit downstream verification caches without sacrificing soundness.
  - LSP Stage C provides `"Discharge in Lean 4 (@verify.lean)"` Code Action on `E0402`/`E0410`/`E0415`/`V1004`/`V1005` failures and zero-execution cached hover verification badges (`Verified via Lean 4 (0 sorry, cached)`).
- **Monorepo-First Pure-Taut Ecosystem Subpackages (`packages/taut-evolve/`, `packages/taut-bindgen/`)**:
  - Ships self-contained 100% pure-Taut, zero-Rust, zero-C subpackages with standalone `taut.toml` manifests (zero coupling into `crates/`): `packages/taut-evolve` (verified schema compatibility checker, `GetPut`/`PutGet`/`PutPut` lens laws, and 5-case `@verify.model_check` rolling-upgrade protocol verifier) and `packages/taut-bindgen` (verified C-ABI layout IR + deterministic C99/Python `ctypes`/Rust FFI/TypeScript `.d.ts` binding emitters).

### D-48 · Sub-512 MB Streaming Verification & Lowering, Flat `List[Enum]` & Packed POD in `taut-kova`, `comptime` Context Deduplication & Cross-OS `std.os.vmem.MappedFile`
- **Sub-512 MB Streaming Per-Package Verification & Comptime Peak-RSS Elimination (`crates/taut-pkg/src/loader.rs`, `crates/taut-syntax/src/comptime/expand.rs`, `crates/taut-verify/src/{rss_profile,checker/audit_stream,checker/ctx_init,checker/parallel_driver,db,db_disk}.rs`, `crates/taut-cli/src/cli/check.rs`)**:
  - Eliminates non-overlay CLI `AST_CACHE` duplication, strips full function bodies from non-generic `CheckerCtx` symbol tables, streams MIR CFG auditing (`<= 32`-fn signature-skeleton batches) and topological per-package Phase-2 verification (`128`-item waves with per-fn scratch reset and allocator slab reclamation), collects `NodeId -> Span` strictly for proved/refine-cast nodes, skips LSP-only `SemanticIndex` / duplicate `semantic.hir` in CLI mode (`VERIFY_CACHE_VERSION = v38`, `FN_VERIFY_CACHE_VERSION = v27`, streaming `BufWriter`/`BufReader` disk JSON `-66%` smaller), and guards/scopes `ComptimeContext::from_program` in `expand_comptime_and_macros` so redundant and overlapping AST clones are eliminated.
  - Cuts 1,093-fn `wasmvm` cold `taut check` MaxRSS below `512 MB` (`745.2 MiB` → `< 480 MiB`, peak physical footprint `-51%` to `~260 MiB`) and accelerates warm checks `2.3×` (`1.02s` → `0.44s`) with `100.0%` identical proof counts (`12,972 L0 / 327 L1`).
- **Flat `List[Enum]`, Packed POD Lists & Streaming Per-Package Kova Lowering (`crates/taut-kova/src/{flat_enum,reclaim,drop_ir,driver_bridge,split,driver}.rs`, `crates/taut-cli/src/cli/build.rs`)**:
  - Flattens 0-payload `List[UnitEnum]` into 4B `TAG_LIST_FLAT_I32` tags backed by zero-alloc `.rodata` `@__kova_enum_unit_pool`, flattens fixed scalar-payload `List[ScalarPayloadEnum]` (`<= 3` scalar fields) into contiguous `TAG_LIST_FLAT_POD` slots with per-enum `@__kova_enum_tw_*` word-count tables, compacts sub-64-bit fields inside `TAG_LIST_FLAT_POD` records, reclaims dead unpacked `AllocTuple` shells and non-escaping flat-list `LoadIndex` borrows, and streams multi-package split KIR/KBC emission one unit at a time (`for_each_split_kir_unit`).
  - Reduces 1,144-fn `wasmvm` cold Kova `-O3` build physical footprint to `~405–454 MB` (`< 512 MB`) and `go-guest.wasm` `inspect`/`validate` RSS from `98.3 MB` → `78.2 MB` (`74.6 MiB`, ASan+UBSan clean across all 1,144 functions) while sustaining `bench-p3 64 KB` `+26.7%` faster than LLVM `-O3`.
- **Cross-OS Linear-Typestate Read-Only `MappedFile` (`std/os/vmem/{vmem,vmem_test}.taut`)**:
  - Adds zero-C `pub linear record MappedFile` (`MappedFile.open`, `.len`, `.is_empty`, `.addr`, `.as_ptr`, `.read_byte`, `.copy_to_bytes`, `.close` enforced by `E0821`) using direct macOS/Linux `open`/`lseek`/`mmap`/`munmap` and Windows `CreateFileA`/`GetFileSizeEx`/`CreateFileMappingA`/`MapViewOfFile`/`UnmapViewOfFile`, verified across all 10 hosted targets and JIT/AOT/Kova/ASan+UBSan (`live=0`).

### D-49 · Wave 5 MVS Ergonomics (Zero-CoW Nested `inout` Projection, `@mem.no_cow` / `TAUT_TRACE_COW`, Linear `ScratchArena`, `std.sync.Frozen[T]`, Iterative Drop Worklist) & `taut-kova` Shared-Parent RMW Soundness Gate
- **Hylo-Style Zero-CoW Nested `inout` Path Projection & `std.mem.{take,swap}` (`crates/taut-verify/src/checker/exprs_calls.rs`, `crates/taut-lower/src/lower_interfaces/{exprs_call,stmts,stmts_assign}.rs`, `crates/taut-mir/src/lower/{mod,exprs_calls}.rs`, `crates/taut-{llvm,kova,codegen}/`, `std/mem/mem.taut`)**:
  - Arbitrary mutable nested field/index place paths (`a.b.c`, `xs[i]`, `inst.memories[0].data`) and multiple disjoint `inout` paths (`mem.swap(pair.left, pair.right)`) are first-class `inout` arguments across free functions, static methods, and instance methods, verified fail-closed for mutable roots (`E0203`), unsealed `mutate` escapes (`E0502`), Law of Exclusivity (`E0820`), and parent `record ... where` invariant restoration (`E0421`).
  - Uses a 4-step live-root RMW lowering (`MirFunction.inout_move_out_loads` + `taut_rc_take_slot` / `@kova_taut_take_list_slot` / unique ancestor move-out) so uniquely-owned nested containers (`inst.memories[0].data.write_u32_le(...)`, `bump(inst.memories[0].data)`, `mem.take(...)`, `mem.swap(pair.left, pair.right)`) mutate in-place with **0 CoW clones** across LLVM AOT, Kova AOT, and Cranelift JIT while shared roots trigger MVS CoW isolation with `live_objects == 0`.
- **CoW Observability (`TAUT_TRACE_COW`, `mem.cow_count`) & `@mem.no_cow` Static+Runtime Contract (`crates/taut-rt-src/c/taut_perceus_core.c`, `packages/taut-rt/core/*.taut`, `crates/taut-verify/src/{mir,db}.rs`, `std/mem/mem.taut`)**:
  - Centralizes all CoW clone slow paths through `taut_cow_record_abi(tag, len, bytes)` with lazy zero-overhead-when-unset `TAUT_TRACE_COW` threshold logging, `mem.cow_count()` / `mem.reset_cow_count()`, and TLS `@mem.no_cow` runtime guards (`taut_no_cow_enter` / `taut_no_cow_exit`) wired across LLVM AOT, Kova AOT, and Cranelift JIT.
  - `@mem.no_cow` enforces static compile-time rejection (`E0704`) of aliased or borrowed-parameter CoW mutations (`VERIFY_CACHE_VERSION = v39`, `FN_VERIFY_CACHE_VERSION = v28`) and traps loudly on dynamic CoW clones.
- **Scoped Linear Bump Arena (`std.mem.ScratchArena`), Zero-Contention Immortal Freeze (`std.sync.Frozen[T]`) & Iterative Drop Worklist (`std/mem/mem.taut`, `std/sync/sync.taut`, `crates/taut-rt-src/c/taut_perceus_core.c`, `crates/taut-syntax/src/builtins.rs`)**:
  - Adds canonical OOP `pub linear record ScratchArena` + `ArenaSlice` (`with_capacity`, `alloc`, `alloc_zeroed`, `reset`, bounds-checked LE read/write, `copy_from_bytes`/`to_bytes`, linear `release(self)` enforced by `E0821`) with zero new C code.
  - Adds `TAUT_RC_IMMORTAL = -3LL` (Perceus) and `KOVA_REC_IMMORTAL = -4LL` (Kova heap records) with `StdIntrinsic` builtins `rc_freeze_immortal` / `rc_is_immortal`, thread-safe global root tracking (`g_immortal_roots`, 0 ASan/LSan leaks), and `std.sync.Frozen[T]` (`Frozen.new`, `.get`, `.is_immortal`), eliminating per-read atomic RC traffic across threads while preserving CoW isolation on mutation.
  - Replaces recursive child destruction in `taut_rc_free_slow` with a re-entrancy-safe TLS iterative drop worklist (`TAUT_DROP_WL_INLINE = 64` + dynamic overflow), guaranteeing O(1) call stack on 150,000+ deep recursive ADTs (`live_objects == 0`, ASan+UBSan+TSan clean).
- **Fail-Closed `taut-kova` Shared-Parent RMW Validator & `std/` ↔ JIT Symbol Parity (`crates/taut-kova/src/{containers,record_cow,calls,calls_method,drop_ir,validate}.rs`, `crates/taut-codegen/src/jit/compile/{mod,tests}.rs`)**:
  - Enforces shared-parent MVS/RC CoW guards across all `__mir_rmw_*` `StoreIndex` and mutating `Bytes`/`List` builtins/methods, enforces `FieldStore` target escape checks in `collect_safe_non_escaping_record_exit_drops`, and gates KIR emission with a fail-closed compile-time validator rule in `validate.rs`.
  - Locks 100% parity between all `std/**/*.taut` `extern "C" fn taut_*` declarations and Cranelift JIT symbol tables via `std_extern_c_taut_symbols_registered_in_jit`.

### D-50 · Wave 6 Compile-Time Acceleration, Runtime De-C Phase 12 (`1,827` Active C11 LOC), KIR-ified Kova Bridge, MIR M5 Coverage Closure (`93.4%` / `91.6%`) & Pure-Taut Ecosystem Parity
- **Early Compile-Time Acceleration (`crates/taut-prove/src/smt/z3_driver.rs`, `crates/taut-pkg/src/loader.rs`, `crates/taut-syntax/src/comptime/{mod,expand}.rs`, `crates/taut-verify/src/{db,db_disk,checker/parallel_driver}.rs`, `crates/taut-cli/src/cli/check.rs`)**:
  - Replaces per-thread Z3 subprocess teardown across `std::thread::scope` waves with a bounded process-global `Z3_POOL` (automatic `atexit` shutdown, deterministic `(reset)` + seed, `MAX_Z3_QUERIES_PER_DAEMON = 512`), lowers parallel verification wave threshold to `>= 2` items, and parallelizes per-package lex/parse across up to 8 scoped workers propagating `ACTIVE_TARGET_CFG` with deterministic `file_id`/span ordering (`TAUT_SERIAL_PARSE=1` override).
  - Deduplicates `ComptimeContext` via `Arc` with a zero-allocation `item_needs_comptime_expand` pre-scan, hashes programs in parallel (`VERIFY_CACHE_VERSION = v40`), and writes a compact `verify_cli_summary_v1_v40/` sidecar (`check_program_cached_on_disk_with_opts`) for summary-only `taut check` / `--receipt-out` hits — cutting warm `taut check` verify latency by `7.4×` on 70.5K-LOC `kova` (`250.4 ms` → `33.9 ms`, total `657.5 ms` → `359.1 ms`) and `192.0 ms` total on 1,262-fn `wasmvm`.
- **MIR Lowering & M5 Formal Verification Completeness Closure (`crates/taut-mir/src/lower/`, `crates/taut-prove/src/mir_verify/`, `crates/taut-verify/src/completeness.rs`, `docs/completeness-matrix.md`)**:
  - Closes direct `taut-mir` lowering and M5 SMT encoding for `Item::Bitfield` pure-LIA pack/unpack, bounded `ExprKind::Quantifier` loops, all 7 `SimdKind` operations, and `SmtSort::Text` / `ConstText` / `Pattern::Str` / `BinOp::Concat` / `TryCast`, lifting audited completeness to **`MIR Lower: 93.4% (142/152)`** and **`MIR M5 Verify: 91.6% (131/143)`**.
- **Pure-Taut Runtime Phase 12 & `taut-kova` KIR-ified Bridge (`packages/taut-rt/**`, `crates/taut-rt-src/`, `crates/taut-kova/src/{driver_bridge,kir_bridge,kir_bridge_rt,split,lower}.rs`)**:
  - Expands Pure-Taut Runtime to **436 C-ABI exports** (`3 OS × 120 PAL + 248 Core + 68 Sync`, `205` contracts, `108/108` live Lean 4 Gate 2c `rt_math` theorems, `0 sorryAx`), cutting active hosted AOT C11 runtime from `2,916` → **`1,827` LOC (`-37.3%`)** (`taut_portable_core.c` → `0` LOC, `taut_os.c` `-65.5%`, `taut_perceus_core.c` `-35.7%`, `taut_sync.c` `-33.5%`) while running **`0.938×` wall / `0.932×` CPU** faster than legacy C11 across 18/18 cross-arch `.o` and ASan+UBSan+TSan (`live=0`).
  - Migrates 137 Kova runtime glue helpers from embedded C into on-demand per-unit pure-KIR microkernels (`kir_bridge.rs`, `kir_bridge_rt.rs`), shrinking `driver_bridge.rs` from `1,563` → **`717` LOC** (`KOVA_TAUT_RT_BRIDGE_EXT_C`: `1,101` → `255` LOC, `-77%`), with zero-copy `&'a str` `ParsedKirFn<'a>` splitting in `split.rs`.
- **Stdlib Formal Hardening, Metaprogramming & Pure-Taut Ecosystem Subpackages (`std/{collections,encoding}/`, `packages/{taut-bindgen,taut-evolve}/`, `apps/`)**:
  - Hardens 8 `std/collections` and `std/encoding` modules (`Bytes`, `BitVec`, `Store`, `LruCache`, `base64`, `url`, `wire`, `csv`) to zero own-file `E0412` overflow diagnostics with `record ... where`, `@mem.no_cow`, `pack_bits`, and `comptime` lookup/tag proofs, and adds contracts/`@mem.no_cow`/`linear record` across `apps/`.
  - Brings pure-Taut `packages/taut-bindgen` (`2,737` LOC, `comptime` single-source `ABI_SCALAR_TABLE`, 7 target languages C99/C++17/Python/Rust/TypeScript/Go `cgo`/Swift/Kotlin JNA) and `packages/taut-evolve` (`3,801` LOC, multi-version `MigrationChain`, 3-phase SQL `MigrationPlan`, SHA-256 `EvolutionLedger`, JSON CLI, `8/8` `@verify.model_check`) to full feature parity with legacy Rust crates (`live=0` on LLVM AOT + Kova).

### D-51 · Wave 7 Systems Programming Capabilities (Zero-Heap Stack `[T; N]`, Bare-Metal `@codegen.*` & Inline Asm, Allocator B+C, Zero-RC `Span[T]`, `Volatile[T]`, Single-Rule MVS `@mem.thread_local`, `.tautmeta` & Pure-Taut `taut-bindgen import-c`)
- **True Zero-Heap Stack `[T; N]` & Layout Controls (`crates/taut-{syntax,verify,mir,llvm,kova,codegen}/`, `std/mem/mem.taut`)**:
  - Lowers scalar/POD `[T; N]` literals (`ArrayRepeat` and typed `[e0, ...]`) directly onto the stack across LLVM AOT (`alloca { [5 x i64], [N x elem_ty] }`, `rc = -2`, zero `taut_cstruct_alloc`, zero RC traffic, QF_BV translation-validated), Kova AOT (`stack_slot.noescape.ptr<as0>`, up to `1024` elements / `8192` bytes), and Cranelift JIT (`StackSlot`, `live_objects == 0`), preserving MVS value-copy semantics, in-place `inout`/`mut_ptr_of`, L0Fast bounds-check elision, and `@mem.no_heap` acceptance.
  - Exposes `@mem.align(N)` (power-of-two `E0806` validated) and `@mem.packed` layout attributes alongside `@ffi.repr(C)`/`@ffi.align`/`@ffi.packed` with zero new lexer keywords (`D-01`).
- **Bare-Metal Hardware Attributes, Contextual Inline Asm & Target-Aware Kova Tailcalls (`crates/taut-{syntax,verify,mir,llvm,kova,codegen}/`)**:
  - Adds `@codegen.link_section("...")`, `@codegen.naked`, and `@codegen.used` (`E0806` validated, preserved across LLVM dead-fn pruning via `@llvm.used` and emitted into Kova KIR) plus `unsafe`-gated `raw_asm(tmpl)` (compile-time constant template) and `asm_memory_barrier()` across all backends.
  - Enforces target-ABI GPR argument ceilings (`max_tailcall_args_for_kova_target`: Win64/ARM32 = 4, SysV x86_64/Xtensa = 6, AArch64/RISC-V = 8) in `taut-kova` KIR tailcall lowering.
- **Systems Stdlib: Allocator B+C, Zero-RC `Span[T]`/`MutSpan[T]` & First-Class `Volatile[T]` (`std/mem/{allocator,span,volatile}.taut`, `std/collections/fixed_vec.taut`, `packages/taut-rt/core/*.taut`, `crates/taut-rt-src/`)**:
  - Allocator C (Explicit Fallible): adds `mem.AllocErr`, fallible zero-implicit-growth `ScratchArena.{try_with_capacity, try_alloc, try_alloc_aligned, try_alloc_zeroed}`, and capacity-bounded `collections.FixedVec[T]` (`try_push` returning `Err(AllocErr.CapacityExceeded)`).
  - Allocator B (TLS Scoped Context): adds `linear record AllocScope` (`AllocScope.enter`/`release`, `E0821` enforced, `@mem.thread_local`) and `with_bump_scope[R](cap_bytes, body)` backed by 6 pure-Taut C-ABI exports (`taut_alloc_scope_{prepare,commit,enter,exit,used,active}`, **442** total pure-Taut exports, active hosted C11 `1,826` LOC, Lean 4 Gate 2c `111/111`, ASan+UBSan+TSan `live=0`).
  - Adds zero-RC `Span[T]`/`MutSpan[T]` (`@verify.checkfree @mem.no_heap @mem.no_cow` indexed access and `subspan` contracts) and first-class MMIO `Volatile[T]` (`read`/`write`/`update` via `read_volatile`/`write_volatile`).
- **Single-Rule MVS Thread-Boundary Safety, `.tautmeta` Summaries & Pure-Taut C Header Importer (`crates/taut-verify/src/{checker/decls.rs, pkg_meta.rs}`, `crates/taut-cli/src/cli/check.rs`, `packages/taut-bindgen/`)**:
  - Enforces single-rule MVS thread-boundary safety without dual `Send`/`Sync` trait markers: `@mem.thread_local` (including `ScratchArena` and `AllocScope`), raw pointers (`Ptr`/`MutPtr`/`CStr`), and `Cell[T]` are statically rejected across `thread_spawn` and `Channel[T]` (`E0810`/`E0611`) while value-semantic MVS types cross threads with zero boilerplate.
  - Adds SHA-256-sealed binary `.tautmeta` package interface summaries (`TAUTMETA\x00\x01`, `taut check --emit-meta <path>`, invariant to private function body edits, fail-closed on tampering).
  - Adds pure-Taut C99/C11 header importer (`packages/taut-bindgen import-c`, `c_lexer.taut`/`c_types.taut`/`import_c.taut`, `comptime` scalar table, 32/64-bit target pointer width, verified end-to-end against `cc -Wall -Wextra -Werror -std=c11` on LLVM AOT and Kova).

### D-52 · Wave 8 True Per-Package `.tautmeta` Separate Verification, Kova DWARF v5 / Bare-Metal Native Wiring, Zero-Alloc `Span[T]` I/O, Pure-Taut HTTP PAL (`0` `-lcurl` / `1,545` Active C11 LOC) & Auto-Fetched `taut.toml` Git Dependencies
- **True Topological Per-Package Separate Verification (`crates/taut-verify/src/{pkg_meta,pkg_meta_plan,db,db_disk,resolve,checker/*}.rs`, `crates/taut-pkg/src/dep_graph.rs`, `crates/taut-cli/src/cli/check.rs`)**:
  - Upgrades `.tautmeta` to SHA-256-sealed v2 (`TAUTMETA\x00\x02`, `VERIFY_CACHE_VERSION = v41`, `FN_VERIFY_CACHE_VERSION = v29`) carrying per-package `source_digest`, `upstream_iface_digests`, `proof_summary`, `pub_inferred_ensures`, `pub_fn_summaries`, and `has_global_checks`, wired directly into `taut check` (`meta=K/N pkgs`, bypassable via `--no-meta-cache` / `TAUT_NO_META_CACHE=1`).
  - Walks the topological package DAG inductively: unchanged packages and downstream dependents whose upstream `public_interface_digest` is invariant skip `resolve_program`, streaming MIR CFG audit, Phase-1, and Phase-2 while preserving bit-exact L0-fast / L1-Z3 proof parity and fail-closed invalidation on public API changes or 1-byte `.tautmeta` tampering (cutting 19-package `wasmvm` warm check `2.17×` to `180.5 ms` and edit-1-private-line check `1.93×` to `507.3 ms` with `-16%` MaxRSS).
- **Kova Native DWARF v5 `dbg.var`, Bare-Metal Attributes, Opaque `@ffi.repr(C)` & ABI 710 Probe (`crates/taut-kova/src/{lower,kbc,calls,driver,driver_bridge,ffi_bridge,types,reclaim,drop_ir,split,ssa_promote,stack_arrays}.rs`, `crates/taut-cli/src/cli/build.rs`)**:
  - Wires `--backend kova -g` end-to-end with Kova PR #8 DWARF v5 typed parameter/local variable metadata (`dbg.var`, `KBC_FLAG_HAS_WAVE7_META = 8`, `cc -g`, macOS `dsymutil`, verified clean by `llvm-dwarfdump --verify`).
  - Emits native Kova bare-metal `fn[.naked][.used] [section "..."]` headers, `.kbc` `SYM_NAKED`/`SYM_USED`/section flags, and `intrin.asm_{barrier,nop,word}` (failing closed to LLVM on unsupported target asm), allows opaque `Ptr/MutPtr[@ffi.repr(C)]` FFI handles while rejecting by-value C-struct ABI mismatches fail-closed, generalizes `@__kova_drop_flat_shell` user-enum reclamation in parse loops, and adds forward-compatible `dlsym` ABI `>= 710` probing for `kova_compile_kbc_mem`.
- **Zero-Alloc `Span[T]`/`MutSpan[T]` I/O & Pure-Taut HTTP PAL De-C (`std/os/{fs,net,http}/`, `packages/taut-rt/{http_pal,os_pal,net_pal,pal_*}.taut`, `crates/taut-rt-src/`, `crates/taut-{rt,codegen,llvm,kova}/`)**:
  - Adds canonical OOP zero-alloc `File.{read_into, write_span}` (`std/os/fs`) and `TcpStream`/`UnixStream.{read_into, write_span}` + `NetError` (`std/os/net`), backed by 4 new pure-Taut C-ABI symbols registered across LLVM AOT, Kova AOT, and Cranelift JIT.
  - Replaces all 6 `taut_http.c` exports with pure-Taut `packages/taut-rt/http_pal.taut` across macOS, Linux, and Windows, eliminating `-lcurl` from hosted LLVM and Kova AOT builds, cutting `taut_http.c` from `281` → **`0`** active hosted C11 LOC, reducing total active hosted C11 runtime from `1,826` → **`1,545` LOC** (**452** total pure-Taut exports = `3 OS × 130 PAL + 254 Core + 68 Sync`, Lean 4 Gate 2c `117/117` `rt_math` theorems with `0 sorryAx`, ASan+UBSan+TSan `live=0`).
- **Auto-Fetched `taut.toml` Git Repository Module Dependencies (`crates/taut-pkg/src/{lib,loader,pkg_ops,dep_graph}.rs`)**:
  - Supports Cargo-style inline tables in `[dependencies]` and `[patch]` (`dep = { git = "...", rev/branch/tag = "...", subdir = "..." }`, `{ path = "..." }`, `"0.1.0"`) alongside `[dependencies.<name>]` sections, URL-SHA256-salted atomic clone caching (`cache/git/{dep}-{hash8}-{ref}`), `taut.lock` commit pinning, fail-closed `subdir` traversal checks, and automatic on-demand Git fetching during `taut check`/`build`/`test`/`run` (fail-closed under `TAUT_OFFLINE=1`).

### D-53 · Verification Scope Preservation, Tiered Receipt Transparency & Keyword-Free Verification Ergonomics
- **Cross-Language Pre-Optimization Obligation Preservation**: Cross-language verification MUST preserve pre-optimization source obligations, target layout, and overflow semantics; otherwise receipts MUST declare IR-level scope only.
- **Tiered Non-Conflating Verification Receipts (`crates/taut-verify/src/receipt.rs`)**: Verification receipts MUST report per-layer outcomes (`Proved-Lean4`, `Proved-Z3/L0`, `Unknown`, `Skipped`, `Refuted`) and trust boundaries separately, and MUST NOT sum heterogeneous layers.
- **Keyword-Free Everyday Verification Ergonomics (`crates/taut-syntax/src/comptime/`, `crates/taut-verify/`, `crates/taut-prove/`)**: Everyday verification ergonomics MUST prioritize pure-predicate reuse, refinement types, and macro source-span preservation without adding new verification keywords.

### D-54 · Default-Nominal `type` Declarations & Contextual Transparent `alias` (`pub type Name = Base [where ...]` / `pub alias Name = Target [where ...]`)
- **Zero-Keyword Syntax & Phantom Generics (`crates/taut-syntax/src/{ast,parser/items,fmt,comptime}.rs`)**:
  - `type Name[T...] = Base [where ...]` declares a **nominal distinct type by default** (`TypeAliasDecl { is_distinct: true, .. }`), adding zero new lexer keywords (`D-01`) and supporting both concrete types (`pub type UserId = Int where self > 0`, `pub type GoMutexPtr = MutPtr[UInt8]`) and phantom generics (`pub type Id[T] = Int32 where self >= 0`).
  - Contextual `alias Name[T...] = Target [where ...]` (parsed strictly at item position before `<Ident>` + `=`/`[`, remaining a legal ordinary identifier everywhere else) declares a **transparent type or refinement alias** (`TypeAliasDecl { is_distinct: false, .. }`, e.g., `pub alias NonNegative = Int where self >= 0`).
  - Retired `@distinct` attribute: `@distinct` on `type` or `alias` fails closed at parse time with **`E0452`** (`type` is nominal distinct by default; `alias` declares transparent aliases).
  - `pub const` sentinels (`pub const NO_BLOCK BlockId = BlockId.from(-1)`) evaluate at compile time and participate directly in `match` patterns.
- **Default Zero Implicit Inheritance & Explicit Sound Boundary (`crates/taut-verify/src/checker/distinct.rs`)**:
  - A nominal `type` is strictly isolated: it NEVER implicitly converts to or from `Base`, another nominal `type`, or a different phantom instantiation (`Id[Expr]` vs `Id[Stmt]`).
  - Construction MUST go through `T.from(x)` / `T.new(x)` (or auto-synthesized `T.try_from(x)` on `where`-refined types, `D-64`), statically verifying any `where` refinement predicate via L0/L1 (`E0412` on failure). Extraction goes through `u.raw()`, returning `Base` while preserving all `where` refinement facts in L0/L1 (enabling bounds-check elision on `xs[id.raw()]`).
  - Inherent `impl T { ... }` blocks and `impl Trait for T` attach cleanly to nominal `type` declarations.
- **Opt-In `@derive(...)` with Static Refinement-Closure Soundness (`E0506` / `E0412`)**:
  - Supported nominal `type` derives are restricted to `{Eq, Ord, Hash, Display, Json, Add, Sub}` (any other trait on a nominal `type` fails closed with `E0506`).
  - Read-only interfaces (`Eq`, `Ord`, `Hash`, `Display`, `Json`) forward zero-cost to `Base` strictly within `T` (never allowing `T == Base` or `T == OtherType`). `@derive(Json)` synthesizes `ToJson`/`FromJson` validating any `where` predicate on decode.
  - Closed arithmetic derives (`Add`, `Sub`) allow strictly `T + T -> T` / `T - T -> T` (forbidding `T + Base` and unary ops) and automatically prove universal refinement closure `∀ a b. P(a) ∧ P(b) => P(a op b)` via L0/L1 (failing closed with `E0412` when closure does not hold).
- **100% Zero-Cost Erasure Across All Backends, Systems Constraints & Lean 4 (`crates/taut-lower/`, `crates/taut-{mir,kova,llvm,codegen,prove}/`)**:
  - Pass 4.4 (`erase_distinct_type_aliases`) erases all nominal `type` declarations after method flattening and monomorphization, guaranteeing zero runtime boxing across MIR, Cranelift JIT, LLVM AOT, and Kova AOT — including 4-byte flat scalar packing for `List[BlockId]` (`pub type BlockId = Int32`) in `taut-kova`, `static var` (`E0825`) eligibility, direct C-ABI scalar/pointer passing in `@ffi.export` / `extern "C"`, non-RC classification in `@mem.no_cow` for non-RC bases, and 0-`sorry` Lean 4 export (`--export-lean4`, `VERIFY_CACHE_VERSION = v66`, `FN_VERIFY_CACHE_VERSION = v56`).

### D-55 · Zero-Allocation Static `.rodata` Literals (`c"..."` and `b"..."`)
- **Lexer & Static Type Semantics (`crates/taut-syntax/src/{lexer,ast,parser/exprs}.rs`, `crates/taut-verify/`)**:
  - `c"..."` produces a compile-time NUL-terminated UTF-8 byte sequence of type `Ptr[UInt8]` (compatible with `CStr`); embedded NUL bytes (`\0` / `\x00`) are rejected at lex time.
  - `b"..."` produces a compile-time read-only byte view of type `Span[UInt8]` (allowing arbitrary byte escapes including `\0` and `\xNN`) with exact static length `N` seeded into L0 and L1 SMT for zero-bounds-check indexing (and `E0410` compile-time OOB rejection).
  - Bare identifiers `c` and `b` remain ordinary identifiers with zero lexer ambiguity.
- **Zero-Heap Lowering & Multi-Backend Parity (`crates/taut-lower/`, `crates/taut-{mir,kova,llvm,codegen,wasm}/`)**:
  - Both `c"..."` and `b"..."` are accepted in `@mem.no_heap`, `@mem.no_cow`, `--no-runtime`, `static var` (`c"..."`), and `extern "C"` calls with zero heap allocation or RC traffic.
  - `taut-lower` lowers `ByteStr` to `Span { ptr: CStr(rodata), len: N }` and lowers proved-safe `Span[T]` indexing (`IndexTargetKind::Span { proved_safe: true }`) directly to unchecked pointer offset + load.
  - Every backend emits static read-only storage: LLVM AOT `[N x i8]` constant globals (`ptrtoint` for `static var`), Kova AOT deduplicated `data @cstr_N` + `sym_addr.ptr<as0>`, Cranelift JIT pinned byte slices, Wasm32 linear data segments, and `taut-mir` immutable redzone-protected `.rodata` (`MIR_RODATA_BASE_ADDR`).

### D-56 · Target-Accurate Compile-Time Layout Intrinsics (`comptime size_of[T]()`, `offset_of[T, field]()`, `align_of[T]()`)
- **Unified Comptime Expression Form (`crates/taut-syntax/src/{parser/exprs,layout,comptime/}.rs`, `crates/taut-verify/`)**:
  - `comptime <expr>` accepts inline expression form (e.g. `pub const OFF_OB_TYPE Int = comptime offset_of[PyObjectHdr, ob_type]()`) alongside `comptime { ... }`, with zero new lexer keywords.
  - `offset_of` supports both type-argument field syntax `offset_of[T, field]()` and string syntax `offset_of[T]("field")`, failing closed with `E0206` on unknown fields or non-record types.
- **Target-Accurate LP64 / Win64 LLP64 / 32-bit Layout & Lean 4 Export (`crates/taut-syntax/src/layout.rs`, `crates/taut-prove/src/lean4/`)**:
  - `LayoutEngine` resolves primitives, pointers (`Ptr`/`MutPtr`/`CStr`/`ISize`/`USize`/`CSize`), LP64 vs Win64 LLP64 `CLong`/`CULong`, `@distinct` and generic type aliases, and `@ffi.repr(C)`/`@ffi.packed`/`@ffi.align`/POD records consistently across targets (`LayoutEngine::from_program_for_target`).
  - Layout intrinsics evaluate to exact integer constants usable in `const` declarations, `requires`/`ensures` contracts, and `--export-lean4` (`TautSpec.lean` `def`s and `0 sorry` proofs).

### D-57 · Automatic 64-Bit `QF_BV` Bitvector SMT Encoding (`crates/taut-prove/src/smt/bv.rs`)
- **Automatic Exact Bitvector Dispatch**: Verification obligations containing bitwise operators (`&`, `|`, `^`, `<<`, `>>`, `~`), wrapping integer operations (`wrapping { ... }`, `wrapping_{add,sub,mul}`), or C-style `: N` bitfield pack/unpack expressions automatically dispatch to exact fixed-width 64-bit `QF_BV` (`(_ BitVec 64)` + `Bool`) in `taut-prove::smt::bv`.
- **Unsigned Precision & Concrete Counterexamples**: `UInt64`/`USize` variables preserve unsigned bitvector semantics (`bvule`/`bvult`/`bvlshr`/`bvudiv`/`bvurem`), bit-packing obligations verify without LIA `Unknown` fallbacks, and refuted obligations extract concrete runnable counterexamples fail-closed.

### D-58 · Native Compiler `@verify.lean` Source Pinning & `taut verify-proofs --pins` (`std/verify/verify.taut`, `crates/taut-verify/src/pins.rs`, `crates/taut-cli/src/cli/check.rs`)
- **Keyword-Free Source Pinning**: `@verify.lean("<proof_file>#<theorem_name>")` is the unified `std.verify` attribute adding zero new lexer keywords (`D-01`), combining canonical token-hash source pinning, `D-67` reachability, and Lean 4 kernel receipt discharge (`@verify.pin` is retired with fail-closed `E0456`).
- **Canonical Token-Hash Manifest & Lean 4 Audit**: `taut verify-proofs --pins <manifest> [--scan <path>] [--update-pins] [--report-json <out.json>]` computes canonical lexer-token SHA-256 hashes (comment/whitespace invariant, fail-closed on any 1-token change), audits referenced Lean 4 proofs via `#print axioms` (rejecting `sorry`, `admit`, custom axioms, `unsafe`, `implemented_by`, `native_decide`), and emits strict `D-53` non-conflating JSON receipts separating `source_token_pins` and `lean4_proof_audit`.

### D-59 · Counted `for i, x in xs` Auto-L0-Bounds Elision & Contextual `wrapping { ... }`
- **Counted Indexed Iteration & Auto-Bounds Elision (`crates/taut-syntax/src/parser/stmts.rs`, `crates/taut-verify/src/checker/helpers_loops_analysis.rs`)**:
  - Unparenthesized `for i, x in xs` desugars into counted `for i in 0..len(xs) { let x = xs[i]; ... }` across `List`, `[T; N]`, and `Bytes` (supporting `step`), automatically injecting `0 <= i && i < len(xs)` into L0Fast.
  - Non-shrinking mutating loops (`for i in 0..len(xs) { xs[i] = ... }`) preserve upper-bound length safety in L0Fast so `@verify.checkfree` discharges with zero manual `invariant`.
- **Contextual `wrapping { ... }` Blocks (`ExprKind::Wrapping`)**:
  - `wrapping { ... }` is parsed contextually ONLY when `wrapping` immediately precedes `{` (zero new lexer keywords `D-01`).
  - Integer `+`, `-`, `*`, compound `+=`/`-=`/`*=`, and unary `-` inside `wrapping { ... }` lower to two's-complement wrapping arithmetic across MIR, M5 MIR verifier, Cranelift JIT, LLVM AOT (`0` `with.overflow`), Kova KIR (`0` `.ovf.`), and Lean 4 (`tautWrapAdd`/`tautWrapSub`/`tautWrapMul`), while L0/LIA remain fail-closed and `QF_BV` solves bit-exactly (`VERIFY_CACHE_VERSION = v46`, `FN_VERIFY_CACHE_VERSION = v35`).

### D-60 · `@ffi.repr(<IntTy>)` Unit Tag Enums, `comptime const` `.rodata` Tables & Bitfield Parity
- **Ergonomic `@ffi.repr(<IntTy>)` Unit Tag Enums (`crates/taut-syntax/src/derive.rs`, `crates/taut-verify/src/checker/exprs.rs`)**:
  - Unit-only enums annotated with `@ffi.repr(UInt8 | Int8 | UInt16 | Int16 | UInt32 | Int32 | UInt64 | Int64 | Int)` automatically receive `.tag()` (with L0 range postcondition `min_tag <= result <= max_tag`, preserved across lossless widening integer casts), `Enum.from_tag(v) -> Option[Enum]`, `Enum.COUNT` (runtime and `comptime`), and `@derive(EnumName)` / `.name() -> Text`, lowering `match` directly to Kova `switch` and LLVM `switch`.
- **`comptime const` `.rodata` Fixed-Size Lookup Tables (`crates/taut-syntax/src/ast_helpers.rs`, `crates/taut-{lower,mir,kova,llvm,codegen}/`)**:
  - Immutable `const` scalar fixed-size arrays (`[T; N]`, including `comptime` `ArrayRepeat` initializers) remain intact through `taut-lower`, seed exact `len == N` in L0Fast (`@mem.no_heap` and `@verify.checkfree` clean), and emit static read-only storage (`data @__kova_rodata_arr_*` in Kova KIR, `@__taut_rodata_arr_* = private unnamed_addr constant` in LLVM IR, pinned read-only slices in Cranelift JIT).
- **C-Style `: N` Bitfield Parity (`crates/taut-{verify,lower,mir,prove}/`)**:
  - Register-packed `: N` bitfields are exempt from `@mem.no_heap` heap-allocation errors, support `.raw()` / `Type.from_raw(...)` on both variables and arbitrary value expressions across all backends, and export `structure` + `.raw` + `.from_raw` cleanly to Lean 4 (`0 sorry`).

### D-61 · `trait` Keyword Redesign (Replacing `interface`, Preserving `dyn Trait`) & 64-Bit Freestanding Micro-OS Targets
- **Canonical `trait` Keyword (`crates/taut-syntax/src/{lexer,lang_inventory,parser/items,fmt,derive}.rs`)**:
  - Replaces the core hard keyword `interface` 1:1 with `trait` (`TokenKind::Trait`), keeping the exact **36** core hard keywords (`D-01`) with zero net keyword growth.
  - Preserves explicit `dyn Trait` for dynamic dispatch, `impl Trait for Type`, generic bounds `T: Trait`, supertraits `trait Sub: Base`, associated types, and Liskov contract verification (`E0504`).
  - Restores `interface` as an ordinary identifier everywhere except top-level item position (`[pub|pub(pkg)] interface <Ident>`), where the parser emits an actionable migration diagnostic pointing to `trait` and `dyn Trait` (`VERIFY_CACHE_VERSION = v48`, `FN_VERIFY_CACHE_VERSION = v37`).
- **64-Bit Freestanding Bare-Metal Targets (`targets/{riscv64,aarch64,x86_64}-freestanding.json`, `crates/taut-{llvm,kova}/`)**:
  - Registers canonical 64-bit ELF64 freestanding targets (`riscv64-freestanding` / `riscv64-unknown-none-elf`, `aarch64-freestanding` / `aarch64-unknown-none-elf`, `x86_64-freestanding` / `x86_64-unknown-none-elf` with `-mno-red-zone`) across `taut check --target`, LLVM AOT, and Kova AOT.
  - Prunes unreachable imported `std/` helpers during `--lib obj --no-runtime` builds so `@mem.no_heap` freestanding kernel objects emit valid ELF64 relocatables (`EM_RISCV`, `EM_AARCH64`, `EM_X86_64`) with zero undefined `_taut_*` or libc runtime symbols.

### D-62 · `@linear` Declaration Attribute on `record` (Removing Contextual `linear record`)
- **Single Canonical Linear Record Syntax (`crates/taut-syntax/src/{lang_inventory,parser/items,fmt}.rs`)**:
  - `@linear` is the sole declaration form for linear typestate records (`@linear pub record`, `@linear record`, `@linear pub ghost record`, `@linear ghost record`), unifying linear records under the core attribute grammar alongside `@distinct` (`D-54`) and `@must_use`.
  - `"linear"` is removed from `CONTEXTUAL_KEYWORDS`; legacy `linear record` / `ghost linear record` declarations and `@linear` on non-`record` items fail parsing immediately with a migration diagnostic, while `linear` remains a plain ordinary identifier everywhere.

### D-63 · Default Package-Private `pub record` Fields with Opt-In `pub` Field Visibility
- **Encapsulation by Default (`crates/taut-syntax/src/{ast,parser/items}.rs`, `crates/taut-verify/src/{checker/,pkg_meta,db}.rs`)**:
  - `record` fields default to package-private (`FieldDecl { is_pub: false }`). External cross-package field access requires explicit `pub <field> <Type>` opt-in on each exported DTO field (`pub record Point { pub x Int, pub y Int }`).
  - Within the defining package (including sibling package files, same-package tests, and single-file programs), all fields remain directly readable, writable, constructible, and destructurable.
  - Across package boundaries, reading (`r.field`), mutating (`r.field = ...` / nested field assignment / `inout r.field`), constructing via record literal (`Pkg.Rec { ... }`, including omitted defaulted private fields and `const` initializers), or pattern-destructuring (`Pattern::Record`) any non-`pub` field fails closed with **`E0235`**, statically preventing external forgery of capability tokens and resource handles (`File`, `TcpStream`, `HttpStream`, `ScratchArena`, `AllocScope`, `Span`, `MutSpan`, `LinearTaskScope`, `WritableCodeMem`, `MappedFile`).
  - `VERIFY_CACHE_VERSION` (`v51`), `FN_VERIFY_CACHE_VERSION` (`v40`), and `ExportedFieldMeta.is_pub` track field visibility across incremental caches and `.tautmeta` digests.

### D-64 · Auto-Synthesized `T.try_from(v Base) Option[T]` on Nominal `type ... where` Declarations
- **Zero-Boilerplate Checked Boundary Construction (`crates/taut-syntax/src/{derive,comptime/expand}.rs`)**:
  - Every nominal `type` declaration carrying a `where` refinement predicate (`pub type Port = Int where self >= 1 && self <= 65535`) automatically synthesizes `pub pure fn try_from(v Base) Option[T]` (respecting visibility and explicit user `try_from` overrides) during `expand_program()`, checking the `where` predicate at runtime and returning `Some(T.from(v))` or `None` with L0/L1-verified zero-panic safety.

### D-65 · Automatic `where` Invariant Restoration & Retirement of `mutate` Keyword (`crates/taut-syntax/`, `crates/taut-verify/`, `crates/taut-mir/`)
- **Hard Keyword Reduction (`36 -> 35`)**: `TokenKind::Mutate` and `Stmt::Mutate` are removed from the lexer, parser, and AST (`D-01`). `mutate` is restored as an ordinary identifier everywhere except the retired 3-token statement pattern `mutate <Ident> { ... }`, which emits an actionable migration diagnostic pointing to direct field mutation.
- **Automatic Unsealed Record Tracking & Restoration Verification**:
  - Direct field mutations (`r.a = ...; r.b = ...`) and `inout` field calls (`r.keys.push(k); r.vals.push(v)`) on any mutable (`var` or `inout`) invariant-bearing record mark `r` unsealed automatically without requiring a wrapper block.
  - Self-validated `@distinct ... where` fields never escalate a plain enclosing record (with no record-level `where`) to cross-field invariant tracking (`DEF-91`).
  - The verifier proves restoration fail-closed at every whole-value escape (`E0502`: call argument, method receiver, `inout` whole-record arg, closure capture, container/record literal, `let` copy, channel/mutex publish), every early `return`, block-local scope exit, and function exit (`E0421`/`E0422`), with speculative sealing on non-diverging `if`/`match`/loop branches (`VERIFY_CACHE_VERSION = v52`, `FN_VERIFY_CACHE_VERSION = v41`).
  - MIR CFG auditing derives automatic multi-field mutation windows per block (`>= 2` distinct fields mutated on the same record) and rejects intermediate whole-value escapes fail-closed (`E0412`).

### D-67 · Canonical Declaration Modifier Order in `taut fmt` & Wired `@verify.lean` Reachability Gate (`DEF-86b`) + Lean 4 Soundness (`DEF-83`, `DEF-89`)
- **Canonical Modifier Order (`crates/taut-syntax/src/fmt.rs`)**:
  - `taut fmt` enforces a single idempotent declaration modifier order: `@attrs... -> pub / pub(pkg) -> [extern "C"] -> [ghost | proof] -> [pure | async | comptime | unsafe] -> decl`.
- **Fail-Closed `@verify.lean` Runtime Reachability Gate (`crates/taut-verify/src/{pins,checker/mod}.rs`, `crates/taut-cli/src/cli/check.rs`)**:
  - Both `taut check` (`E0762`) and `taut verify-proofs --pins` (`PIN UNWIRED`) compute runtime call-graph reachability from entrypoints (`main`, `@ffi.export`, `@codegen.used`, `@gpu.kernel`, plus `pub` items in library mode unless `--strict-wired` is passed), deliberately excluding `@test`, `ghost`, and `assert`-only references, and fail closed whenever a positional `@verify.lean("...#thm")` function has 0 reachable runtime call sites.
- **Lean 4 Unsigned Logical Right-Shift (`DEF-83`) & Transitive Pure-Callee Synthesis (`DEF-89`) (`crates/taut-prove/src/lean4/`)**:
  - Right-shift `>>` on unsigned integer types (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Byte`) emits logical `tautUshr` (`BitVec.ushiftRight`), preserving signed arithmetic `tautShr` (`BitVec.sshiftRight`) for signed integer types.
  - `synth.rs` + `synth_transitive.rs` support transitive pure-callee unfolding (`dsimp only [caller, callee, ...]`) and verified `taut_obl_<callee>_ensures_k` lemma reuse so pure verified wrappers discharge with `0 sorry`.

### D-68 · Universal Multi-Dialect Assembler (`kova/mod_asm`), Orthogonal Semantic Lifter (`p9ir`) & `kova/mod_coro` Retirement
- **Universal Multi-Dialect Assembler (`kova/mod_asm`)**:
  - Assembly syntax dialects (`gas` AT&T x86 + ARM/RV UAL, `intel`/`nasm`/`masm`, and universal `plan9` syntax with zero Go runtime assumptions) parse into a single canonical target-neutral `AsmIR` inside `kova/mod_asm`, exposed via `kova as` CLI and `libkova`.
  - `kova/mod_asm` emits native ELF, Mach-O, and COFF `.o` files directly using Kova's formally verified ISA encoders and object-file validators with zero external `clang`/`gas` dependency, verified via cross-dialect byte-exact equivalence.
- **Orthogonal Semantic Lifter (`p9ir`) & Isolated `goabi/` Layer**:
  - `p9ir` serves as the semantic `AsmIR -> KIR SSA` lifter enabling cross-boundary inlining, cross-architecture translation, and 64-bit `QF_ABV` Z3 equivalence proofs.
  - Go-specific runtime and ABI conventions (`NOSPLIT`, `g(TLS)`, `PCDATA`/`FUNCDATA`, ABI0 frame layout) are strictly isolated in `p9ir/goabi/`; unlifted, privileged, or exotic instructions fall back directly to `kova/mod_asm` native emission.
- **Kova Ring-2 Module Scope**:
  - Kova Ring-2 retires `mod_coro` in favor of frontend stackless coroutine lowering (`taut-kit/coro_kit`) and adds `mod_asm`.

### D-69 · Standard Library Tiering & Pre-1.0 Surface Boundaries
- **Tier-0 Core (`freestanding` / `@mem.no_heap`)**:
  - `std.core`, `std.mem` (`Span[T]`, `MutSpan[T]`, `Volatile[T]`, `ScratchArena`, `AllocScope`), `std.math`, `std.freestanding`, `std.verify`, `std.ffi`, and `std.collections.fixed_vec` MUST remain zero-OS, zero-libc, and `@mem.no_heap`-usable across bare-metal, Wasm, and hosted targets.
- **Tier-1 Frozen Hosted Standard Library (`std/`)**:
  - Stable, additive-only hosted core modules (`std.collections`, `std.encoding.{json,base64,hex,csv,url,wire,compress}`, `std.io` streaming traits `Reader`/`Writer`/`BufReader`/`BufWriter`, `std.os.{fs,net,http,env,process,vmem}`, `std.sync`, `std.time`, `std.crypto` including AEAD/Ed25519/HKDF, `std.context` cancellation/deadline propagation, `std.testing`, `std.fmt`, `std.path`, `std.regex`) are governed by the `D-70` frozen API and Liskov contract gate.
- **Tier-2 Ecosystem Domain Packages (`packages/*`)**:
  - High-velocity domain frameworks (`std.ai`, `std.nn`, `std.ui`, `std.web`, `std.db`, `std.evolve`, `std.interop.objc`, and heavy GPU shader/runtime stacks) migrate out of `std/` into independently versioned `packages/*` before the `api/taut1.0.txt` freeze so `std/` remains lean, auditable, and backwards-compatible indefinitely.

### D-70 · Frozen `api/` Standard-Library Contract Spec, Liskov Compatibility Verification & 3-Axis `taut.toml` Toolchain Compatibility
- **Machine-Enforced `api/` Standard Library Freeze (`api/`, `packages/taut-pkg/api/`, `crates/taut-cli/src/cli/api.rs`)**:
  - Public `std/` surfaces are frozen in versioned snapshots `api/taut<major>.<minor>.txt` (starting at pre-1.0 baseline `api/taut0.6.txt`), with staged additions in `api/next/<id>.txt` (every entry tagged `#<pr-or-decision>`) and explicit auditable removals in `api/except.txt`.
  - `taut api dump [--std-dir <path>] [--out <path>]` (alias `generate`) extracts deterministic sorted declarations directly from parsed `std/` AST (`record (opaque)` / `{ pub f Ty }`, `enum @ffi.repr`, `trait`, `distinct type`, `type`, `const`, `fn`, `method`, `impl`, `attr`, `macro`, `bitfield`, `union`, preserving `@linear`, `D-63` `pub` field visibility, `pure`, `@mem.no_heap`, `@mem.no_cow`, `requires`, `ensures`, and `where`).
  - `taut api check [--api-dir <path>] [--std-dir <path>] [--require-next] [--json]` (plus `diff`, `next`, `--self-test`) fails closed on removed/renamed symbols, signature/field/variant/trait incompatibilities, dropped guarantees (`pure`, `@mem.no_heap`, `@mem.no_cow`, `@linear`), unregistered new public symbols under `--require-next`, and **Liskov Contract Breakage**: strengthened `requires` (`!(old_req => new_req)`) or weakened `ensures` (`!((old_req ∧ new_ens) => old_ens)`), verified in Pure-Taut `packages/taut-pkg/api/` via AST alpha-renaming and Lean 4-pinned linear-arithmetic entailment.
- **`taut.toml` 3-Axis Compatibility & Per-Package `E0236` Stdlib Ceiling (`crates/taut-pkg/src/{lib,toolchain,api_version_index}.rs`, `crates/taut-cli/src/cli/check.rs`)**:
  - `taut.toml` supports three orthogonal compatibility axes alongside legacy `min_taut_version`/`taut_version`:
    1. `taut = "X.Y"`: forward-compatible minimum language/stdlib API version; newer toolchains compile `taut = "X.Y"` packages cleanly while `crates/taut-pkg` fails closed with `E0236` whenever a package references a `std.*` symbol introduced after its declared `taut = "X.Y"` version in `api/taut*.txt`.
    2. `toolchain = "tautX.Y.Z"`: minimum/preferred toolchain version for auto-switching.
    3. `[compat]`: explicit per-package behavioral compatibility overrides declared in `taut.toml`.
- **Bundled `~/.taut/toolchains/` Co-Located Stdlib & `taut toolchain` CLI (`crates/taut-pkg/src/toolchain.rs`, `crates/taut-cli/src/cli/api.rs`)**:
  - Bundled toolchains under `~/.taut/toolchains/taut-<X.Y.Z>/` (`TAUT_TOOLCHAINS_DIR` / `$TAUT_HOME/toolchains`) co-locate `bin/taut`, `share/taut/std/`, and `share/taut/api/` as one atomic unit.
  - `TAUT_TOOLCHAIN` selects startup dispatch (`local` default, `auto` re-exec when `taut.toml` requires a newer `toolchain`/`taut` version than the active binary, or explicit pinned `tautX.Y.Z`), guarding recursion with `TAUT_TOOLCHAIN_REEXEC=1` and binding `TAUT_STD_DIR` to the switched toolchain's bundled `share/taut/std/`.
  - `taut toolchain <list|current|path [<ver>]>` reports installed bundled toolchains, active compatibility state, and executable paths.

### D-71 · Strict `match` Pattern-vs-Scrutinee Typing, Enum Exhaustiveness & Nominal `type` Indexing
- **Strict `Pattern::Variant` Type & Arity Checking (`crates/taut-verify/src/checker/exprs_patterns.rs`, closing `DEF-123`)**:
  - Every `Pattern::Variant` (both unit and single-payload forms) and `Pattern::VariantMulti` inside a `match` expression MUST match the scrutinee's resolved enum type (`Option`, `Result`, or a user `enum`), including qualifier name, variant membership, and payload arity, recursively through nested tuple, record, bind, and payload patterns.
  - Matching a variant pattern against a non-enum scrutinee (e.g., `Ok(x)`/`Err(e)` on `List[Text]` or `Int`), matching a variant belonging to a different enum (`Ok(x)` on `Option[Int]`, `OtherEnum.Var` on `MyEnum`), attaching a payload to a unit variant (`None(x)`), or passing a mismatched payload arity fails closed with **`E0205`** (`VERIFY_CACHE_VERSION = v55`, `FN_VERIFY_CACHE_VERSION = v44`).
  - Enum `match` expressions enforce full-branch exhaustiveness (**`E0301`**); wildcard `_` arms are permitted whenever they cover the remaining variants. Opt-in `@deny(wildcard_match)` (`E0302`) is available on functions and `impl` blocks and is not mandated on ordinary `match` expressions.
- **Nominal `type` Built-In Sequence Index Rejection (`crates/taut-verify/src/checker/{distinct,exprs,fn_check_assign}.rs`, closing `DEF-102`)**:
  - Indexing built-in sequence types (`List[T]`, `[T; N]`, `Bytes`, `BytesSlice`, `Span[T]`, `MutSpan[T]`, `Text`, `ByteStr`) on reads (`xs[i]`), slices (`xs[a..b]`), or element writes (`xs[i] = v`) MUST reject bare nominal `type` declarations as index expressions fail-closed with **`E0205`**.
  - Callers MUST either extract the underlying integer explicitly via `.raw()` (`xs[id.raw()]`) or use a nominal-keyed container implementing `ops.Index` such as `std.collections.TypedList[K, V]`.

### D-72 · `union` Keyword Retention & Anti-Capability-Theatre Verification (`E0823`, `E0763`)
- **`union` Keyword Retained (`D-01`)**:
  - `union` remains in the 35-keyword core lexer set as the sole canonical untagged C-ABI union declaration for `@ffi.repr(C)` systems and hardware interop.
- **Anti-Capability-Theatre Enforcement (`std/verify/verify.taut`, `api/next/d72-verify-gate.txt`, `crates/taut-verify/src/{verify_gate,verify_gate_linear}.rs`)**:
  - Capability and typestate tokens close capability-theatre bypasses across three compiler-enforced invariants (`VERIFY_CACHE_VERSION = v58`, `FN_VERIFY_CACHE_VERSION = v47`):
    1. **Cross-Package Non-Forgeability (`D-63`)**: non-`pub` fields on `pub record` statically reject external record-literal forgery and direct field tampering (`E0235`).
    2. **Anti-Mint-and-Consume `@linear` Provenance (`E0823`, `DEF-131`)**:
       - Any non-`@verify.gate`, non-`@test` function that both directly constructs a `@linear record` literal (`Tok { ... }`) and consumes it locally inside the same function without crossing a return/parameter boundary fails closed with **`E0823`**.
       - Once any `@verify.gate` function in a package mints `@linear record T { ... }`, bare `T { ... }` construction literals are forbidden in all non-`@verify.gate`, non-`@test` functions and methods of that package unless the function receives a prerequisite `@linear` parameter (typestate transition).
       - N-hop interprocedural analysis flags unauthenticated non-`@verify.gate` minting helpers (free or private `impl` helpers with no `@linear` parameters and no `@verify.gate` calls returning a freshly minted `@linear` literal) whenever a non-gate caller invokes them and consumes the returned token locally (`E0823`), while preserving canonical `pub` associated OOP RAII constructors (`impl T { pub fn open/alloc/new(...) }`) for non-gate-governed resource handles, `@verify.gate` functions, and `@test` fixtures.
    3. **Gate Outcome-Polarity CFG Dominance (`@verify.gate` + `@verify.requires_gate`, `E0763`, `DEF-130`)**:
       - `@verify.gate` designates an authoritative security/capability gate whose return type MUST carry a statically checkable positive-outcome polarity: `Bool` (`true` default or `@verify.gate(ok = false)`), `Result[T, E]` (`Ok`), `Option[T]` (`Some`), a `@linear` capability record return, a custom or `@ffi.repr` `enum` with explicit `@verify.gate(ok = VariantName)` (or `Enum.VariantName`), or an integer scalar with explicit `@verify.gate(ok = N | ok_eq = N | ok_ne = N | ok_ge = N | ok_gt = N)`. Any other return type without explicit polarity fails closed with **`E0763`** and never establishes dominance.
       - `@verify.requires_gate(gate_fn, ...)` on a sink enforces via forward must-dominate CFG dataflow that every reachable non-test path to the sink is dominated by a verified **positive outcome** of `gate_fn` (rejecting discarded returns, negative/error branches, reassigned flags, `ghost`-only calls, or bypassed paths) or transitively propagates `@verify.requires_gate(gate_fn)` to callers (failing closed on entrypoints `main`/`@ffi.export`/`@codegen.used`/`@gpu.kernel` with **`E0763`**).

### D-73 · Zero-`E0412` Core `std/` Under Unified `D-08` Checked Semantics
- **Core `std/` Overflow & Checked-Cast Compliance**:
  - Core `std/` modules MUST pass `taut check` under unified `D-08` checked integer arithmetic and checked narrowing/sign-changing `as` cast semantics with zero `E0412` diagnostics and zero spurious runtime traps.
  - Intentional two's-complement modular, cryptographic, and hash arithmetic or bit-truncating casts in `std/` MUST be isolated inside contextual `wrapping { ... }` blocks (`D-59`) or statically proved via range masks (`& 0xFF`) and contracts.

### D-74 · Zero Checked-In `.ll` Blobs, Pure-Taut Crate Consolidation & Minimal OS PAL Runtime
- **Zero Generated `.ll` Blobs in Git**:
  - Checked-in generated LLVM IR `.ll` blobs are retired from Git version control (mirroring `H12` `.wasm` policy) and generated deterministically from Pure-Taut runtime sources during build/packaging.
- **Pure-Taut Toolchain Consolidation & Runtime Symbol Isolation**:
  - Redundant Rust helper crates (including `taut-llm`) are retired in favor of Pure-Taut `packages/*` modules.
  - Runtime link symbols are strictly isolated to prevent host/guest symbol collisions across freestanding, library, and hosted builds (`DEF-124`).
- **Minimal OS PAL C11 Boundary**:
  - Residual C11 runtime code shrinks strictly to the minimal OS Platform Abstraction Layer (PAL): direct raw syscalls where the OS ABI guarantees a stable syscall boundary (Linux/BSD) and minimal C-ABI shims strictly where required by the OS (macOS `libSystem`, Win32/UCRT).

### D-75 · 3-Stage De-Rust, Minimal-PAL De-C & Incremental Compiler Self-Hosting with DDC Bootstrap
- **Stage 1 · Satellite De-Rust & Minimal-PAL De-C**:
  - Migrate satellite Rust crates (`taut-polyglot`, `taut-evolve`, `taut-wasm-client`, `taut-wasm`, `taut-pkg`, `taut-gpu`) into formally verified Pure-Taut `packages/*` modules governed by `taut check`, Perceus `live=0`, and AOT/Kova parity. `taut-polyglot`, `taut-evolve`, `taut-wasm-client`, `taut-wasm`, and `taut-gpu` are retired from the Cargo workspace, and `taut-pkg`'s `D-70` API spec parser/extractor/Liskov checker (`api_spec*.rs`) is retired onto `packages/taut-pkg/api/`; `taut-cli` and `taut-lower::gpu_bridge` invoke cached Pure-Taut `packages/taut-{polyglot,evolve,wasm,pkg,pkg/api,gpu}` on demand via `pure_tools.rs`.
  - Shrink `crates/taut-rt-src/c/` from `13.4k` LOC to `< 1.5k` LOC (`D-74` Wave 3): JIT reuses the precompiled Pure-Taut runtime, Linux uses Pure-Taut raw `syscall` with zero C and zero `libc`, and macOS/Windows call OS system libraries via `extern "C"` with only minimal OS ABI shims.
  - Retire `taut-codegen` (Cranelift) once Kova Tier-2 JIT reaches full `taut run --backend jit` parity across hosted platforms.
- **Stage 2 · Formally Verified Pure-Taut TCB & Front-End/Bridge**:
  - Implement `packages/taut-kernel/` (Farkas/EUF/BV proof checker and De Bruijn `dep_kernel`) in Pure Taut with mechanized Lean 4 soundness proofs (`0 sorry`), keeping external SMT solvers strictly outside the TCB.
  - Implement Pure-Taut `packages/taut-compiler/` front-end modules (`taut-syntax`, `taut-mir`, and direct `kova` / `taut-kit/kova_sdk` KIR bridge) retiring Rust `crates/taut-kova`.
- **Stage 3 · Full Self-Hosting & 3-Stage DDC Bootstrap**:
  - Port `taut-verify` and `taut-cli`/LSP into Pure-Taut `packages/taut-compiler/`, demote `taut-llvm` to an optional external backend plugin, and compile the Web Playground directly from Pure-Taut `packages/taut-compiler/playground/` (`taut build --target wasm32`, transitioning to `kova --target wasm32`).
  - Freeze the Rust Stage-0 bootstrap seed and enforce 3-stage Diverse Double-Compiling (DDC) bit-exact bootstrap verification (`S1 == S2A == S2B`).

### D-76 · Chained Postfix Ergonomics, Cross-File `impl Trait for Type {}` Aggregation & Comptime `.type` (`TypeInfo`)
- **Zero New Lexer Hard Keywords (`D-01` Locked at 35)** & **Zero Proof-Kernel TCB Expansion (`H16`)**:
  - All 5 syntax upgrades reuse existing `D-01` hard keywords (`await`, `as`, `match`, `type`) and contextual method syntax with zero additions to `taut-prove::proof_kernel` (`VERIFY_CACHE_VERSION = v69`, `FN_VERIFY_CACHE_VERSION = v59`).
- **Cross-File Inherent Method Aggregation (`impl XTrait for Type {}`)**:
  - A package defining `Type` MAY declare an empty or partial `impl XTrait for Type { ... }` whose omitted methods are fulfilled by inherent `impl Type { ... }` blocks anywhere in the same package (declaration-order independent).
  - Resolution order for each required method `m` in `XTrait`: (1) explicit method in `impl XTrait for Type`, (2) matching same-package inherent method `Type.m` (restricted to `Type`'s defining package), (3) `XTrait` default method, else fail closed with **`E0501`**.
  - Aggregated inherent methods enforce full signature parity (`E0502`), effect parity (`E0503`), `D-61` Liskov contract subsumption (`E0504`), and `@verify.requires_gate` Liskov contravariance (`E0504`).
  - `VerifiedHir.trait_impl_method_targets` records the canonical inherent symbol and definition span so generics, `dyn XTrait` vtables, `Drop`, `From`, MIR/LLVM/Kova/JIT backends, and LSP resolve directly to the inherent symbol with zero duplicate symbol emissions. `taut fmt` formats empty `impl XTrait for Type {}` on one line.
- **Chained Postfix `expr.await`**:
  - Postfix `.await` (`ExprKind::Await`) is the sole canonical await syntax (`fetch(id).await?.as?(UInt16).match { ... }`).
  - Legacy prefix `await expr` is retired and fails closed at parse time with **`E0453`**.
- **Chained Cast Quartet (`x.as(T)` / `x.as?(T)` / `x.as!(T)` / `x.wrapping_as(T)`)**:
  - `x.as(T)` (`CastMode::Proved`): statically proved lossless/in-range conversion (lossless widening, total `Int -> Float`, L0/L1-SMT range proof, constant exact literal, pointer/`dyn Trait`/FFI/bitfield cast, or inside `wrapping { ... }`); unproved narrowing, sign-changing, or lossy numeric casts fail at compile time with **`E0413`**; 0 runtime traps.
  - `x.as?(T)` (`ExprKind::TryCast`): zero-heap-allocation fallible cast returning `Option[T]` (`Some`/`None`), trap-free and permitted under `@verify.checkfree`.
  - `x.as!(T)` (`CastMode::CheckedTrap`): explicit runtime-checked cast returning `T`; trap elided when statically proved safe; rejected under `@verify.checkfree` (**`E0622`**) unless proved trap-free.
  - `x.wrapping_as(T)` (`CastMode::Wrapping`): strictly two's-complement integer-to-integer bit-truncation / sign-reinterpretation (equivalent to `wrapping { x.as(T) }` on integers); 0 runtime traps; permitted under `@verify.checkfree`; rejects floating-point source or target types (`E0413`) and refined-alias targets (`E0205`).
  - Legacy infix `x as T` and `x as? T` are retired and fail closed at parse time with **`E0454`** (`CastMode::LegacyInfix` and `Result`-returning `TryCast` are removed; `VERIFY_CACHE_VERSION = v77`, `FN_VERIFY_CACHE_VERSION = v67`).
- **Postfix `match` Dual Forms (`x.match(Pat)` & `x.match { ... }`)**:
  - `x.match(Pat)` (`ExprKind::MatchPred`): pure `Bool` pattern predicate supporting OR-patterns, ranges/`ConstRange`, wildcards `_`, literals, unit enum variants, named immutable `const`s, nested enum/record/tuple patterns (`status: 200..=299` or `status = 200..=299`). Fresh variable bindings inside `.match(...)` fail closed with **`E0306`**. Inspects local `@linear` values without moving them and desugars 1:1 to `match x { Pat => true, _ => false }` across L0/L1-SMT, MIR, and all backends.
  - `x.match { arms... }`: chained multi-arm match producing `ExprKind::Match` (works inside `no_struct_lit`). Prefix `match x { ... }` remains first-class and non-deprecated.
- **Comptime `T.type` / `x.type` (`TypeInfo`, Zero RTTI)**:
  - Works on both syntactic type expressions (`PyObjectHdr.type.size`, `List[Int].type.name`, `T.type.align`, `PyObjectHdr.type.offset_of(ob_type)`) and value/place expressions (`hdr.type.size`, `buf[0].type.align`, `x.type.name`, `hdr.type.offset_of(ob_type)`).
  - Evaluates strictly at compile time (0 runtime bytes, 0 RTTI, operand never executed at runtime, never moves/consumes `@linear` operands) and rejects impure / side-effecting calls inside `expr.type.*` with **`E0610`**.
  - Runtime, `const`, `requires`/`ensures`, and `--export-lean4` expose `.size` (alias `.size_bytes`), `.align` (alias `.align_bytes`), `.name`, and `.offset_of(field)` (bare ident or string; unknown field fails closed with **`E0206`**); bare runtime `T.type` fails closed with **`E0206`**.
  - `comptime` / `comptime if` / `@derive_impl` / `@comptime.check` expose full `TypeInfo` fields plus compile-time canonical type equality (`T.type == Float32`, `x.type == Float32`, `T.type != U.type`). Procedural `size_of[T]()`, `align_of[T]()`, `offset_of[T, field]()` / `offset_of(T, "field")`, and `type_name[T]()` remain temporarily accepted with non-fatal deprecation warning **`W0455`** (suppressible via `@allow(legacy_type_info)` / `@allow(W0455)`).

### D-77 · Ecosystem Idiomatic Style Governance (`S001`–`S041`) & Legacy Syntax Retirement
- **Fail-Closed Legacy Syntax & `@verify.*` Retirement (`E0452`–`E0454`, `E0456`–`E0458`) & Transitional `W0455`**:
  - `@distinct` (`E0452`), prefix `await expr` (`E0453`), and infix `x as T` / `x as? T` (`E0454`) are retired hard parse errors; dual transitional parser, formatter, verifier, and lowering code paths are deleted.
  - Legacy `@verify.*` aliases are retired fail-closed in `taut-verify` (`VERIFY_CACHE_VERSION = v85`, `FN_VERIFY_CACHE_VERSION = v76`): `@verify.pin` (`E0456` -> use `@verify.lean("proofs/...#thm")`), `@verify.strict_match` (`E0457` -> use core `@deny(wildcard_match)`), and `@verify.induct` (`E0458` -> structural well-founded recursion induction is automatic). Canonical active `@verify.*` surface: `@verify.lean`, `@verify.model_check`, `@verify.checkfree`, `@verify.opaque`, `@verify.trigger`, `@verify.unique_result`, plus `D-72` capability gates (`@verify.gate`, `@verify.requires_gate`, `@verify.gate_only_raw`). `std/verify/verify.taut` retains `pin`, `strict_match`, `induct`, and deprecated `lemma` (`ghost pure fn` alias) declarations strictly for frozen `api/taut0.6.txt` ABI compatibility (`D-70`/`D-78`) and import-alias canonicalization.
  - Procedural `size_of`, `align_of`, `offset_of`, and `type_name` emit transitional warning **`W0455`** directing callers to `T.type.{size, align, name, offset_of(field)}` (suppressible via `@allow(legacy_type_info)`).
- **Normative Style Catalog (`S001`–`S041`, Enforced by Pure-Taut `taut-kit/tools/lint_style`)**:
  - **`S001` (`literal-cast`)**: Prefer suffixed numeric literals (`8u64`, `0xFFu8`, `1.5f32`) over `<lit>.as(T)` [auto-fix].
  - **`S003` (`prefer-wrapping-as`)**: Prefer `<expr>.wrapping_as(T)` over single-expression `wrapping { <expr>.as(T) }` [auto-fix].
  - **`S004` (`no-legacy-syntax`)**: Disallow retired `@distinct`, infix `as`/`as?`, prefix `await`, and deprecated procedural `size_of`/`align_of`/`offset_of`/`type_name` [partial auto-fix].
  - **`S010` (`prefer-coalesce`)**: Prefer `<e> ?? <default>` over simple 2-arm `match <e> { Some(v) => v, None => <default> }` [auto-fix].
  - **`S011` (`prefer-postfix-match`)**: Prefer `x.match(A | B | C)` over `>= 3` chained `==` comparisons on the same receiver.
  - **`S012` (`prefer-try-propagate`)**: Prefer `<e>?` over simple `match <e> { Ok(v) => v, Err(e) => return Err(e) }`.
  - **`S020` (`no-oop-procedural-mirror`, Error)**: Disallow procedural constructors/methods duplicating package `impl Type` blocks (`D-02` / `H13`).
  - **`S040` (`no-redundant-invariant-check`)**: Compiler-delegated via `taut check --warn-redundant-checks` (`W0451`).
  - **`S041` (`no-legacy-strict-overflow-flag`, Error)**: Disallow retired `--strict-overflow`, retired `mutate x { ... }` (`D-65`), and retired `@verify.induct` (`E0458`).
- **Standard Library File Modularity (`std/encoding/json/`)**:
  - Cohesive `std/` packages split across sibling Go-style directory files (`<= 1,000` LOC per file, e.g. `std/encoding/json/{value,stringify,parser,derive_helpers,derive,codec}.taut`) while preserving 100% exact `D-70` `api/taut*.txt` symbol and Liskov contract parity.

### D-78 · Bootstrap Syntax & Compiler Freeze Baseline
- **Frozen Bootstrap Syntax Surface (35 Lexer Hard Keywords, Zero Legacy Dual Syntax)**:
  - The Taut syntax surface is frozen at the `0.6.1` / `packages/taut-compiler` `0.7.0` bootstrap baseline so self-hosting compiler work (`packages/taut-compiler`, `examples/bootstrap/stage3`) and downstream ecosystem projects (`kova`, `keel`, `carve`, `gantry`, `pivot`, `p9ir`, `wasmvm`, `taut-kit`, `taut-lean`) iterate on a single stable grammar.
  - Canonical surface locked by both Stage-0 (`crates/taut-syntax`) and Pure-Taut (`packages/taut-compiler/syntax`): 35 hard keywords (`D-01`), default-nominal `type` + contextual `alias` (`D-54`), chained postfix `.await` / `.as(T)` / `.as!(T)` / `.as?(T)` / `.wrapping_as(T)` / `.match(Pat)` / `.match { ... }` / `T.type.*` (`D-76`), null-coalescing `??` including diverging `?? return` / `?? break` / `?? continue`, `@layout.niche(const_val)` proved `Option[T]` niche representation, `@verify.unique_result`, and hard parse rejection of retired `@distinct` (`E0452`), prefix `await` (`E0453`), and infix `as`/`as?` (`E0454`).
  - Phase 3 formal verification, caching, and backend improvements strictly preserve this frozen syntax surface (zero new lexer keywords and zero grammar changes).
- **Frozen Stage-0 & Self-Hosting Invariants**:
  - `std/` public symbols and Liskov contracts remain locked against `api/taut0.6.txt` (`taut api check`: `2,176/2,176` symbols).
  - Pure-Taut Stage-3 -> Stage-4 self-hosting fixed point (`examples/bootstrap/stage3/verify_fixed_point.sh`) MUST preserve bit-exact LLVM IR (`.ll`) and native object (`.o`) SHA-256 identity.
  - All Phase 3 formal verification and caching work is benchmarked against `scripts/bench_formal_phase3.py` and tracked on the 5-class obligation & architecture-reduction scorecard.

### D-79 · Zero-Rust Pure-Taut Repository & Frozen External Stage-0 Seed (`taut-lang/taut-stage0`)
- **Zero-Rust Main Repository (`H23:zero-rust-pure-taut-repo`)**:
  - `taut-lang/taut` contains ZERO Rust source code (`crates/`, `Cargo.toml`, `Cargo.lock`, `rust-toolchain*`, `.cargo/`, `*.rs` are permanently removed and statically forbidden by `H23:zero-rust-pure-taut-repo` in `scripts/audit_hygiene.py`).
  - The frozen Rust Stage-0 bootstrap seed lives exclusively in the standalone read-only repository `taut-lang/taut-stage0` (pinned 6-platform Release `v0.6.1-stage0-frozen`, SHA-256-verified by `scripts/fetch_stage0.py` and `.github/actions/setup-stage0`).
  - All compiler, verifier, proof-receipt, spec-audit, runtime, standard library, and backend development lands exclusively in Pure Taut (`packages/taut-compiler/`, `packages/taut-kernel/`, `packages/taut-rt/`, `packages/taut-rt-core/`, `std/`, `taut-lean`, `kova`, `taut-kit`).
- **3-Gate Pure-Taut Self-Hosting Cutover Baseline**:
  - **Gate C1 (Self-Compilation Fixed Point)**: `tautc-pure` (`packages/taut-compiler/`) compiles itself via `kova` to a genuine Stage-2 -> Stage-3 bit-exact DDC fixed point (`TrueS2ToS3Bootstrap`, `0`-byte `.kbc` and `.o` SHA-256 diff across all 81 compiler modules).
  - **Gate C2 (Ecosystem Compilation Parity)**: `tautc-pure` compiles and verifies core packages and downstream ecosystem repositories (`kova`, `keel`, `carve`, `gantry`, `pivot`, `p9ir`, `wasmvm`, `taut-kit`, `taut-lean`), with CI consuming SHA-256-pinned `taut-stage0` + live Pure-Taut `std/` and `packages/`.
  - **Gate C3 (Pure-Taut Verification & Physical Extraction)**: Pure-Taut verifier (`packages/taut-compiler/verify/`) is wired end-to-end to `packages/taut-kernel/`, `taut-lean`, and official Lean 4.36.0 (`verify-proofs --solver kernel|taut-lean|lean4`), and frozen `crates/` is physically extracted to `taut-lang/taut-stage0`.

### D-80 · Formal Law-Carrying Typeclasses, `ISize`/`USize` Completeness & Unified Generic Refinements
- **Zero New Lexer Keywords (`D-01`, `D-78`) & Pure-Taut Implementation (`D-79`)**:
  - Adds zero lexer hard keywords; `std/prelude` refinement aliases (`NonNegative[T]`, `Positive[T]`, `NonZero[T]`, `Finite[T]`, `UnitInterval[T]`) take an explicit type argument `[T]` without default type parameters on those prelude aliases (general generic declarations support default type/const parameters under `D-87`).
  - All core typeclasses and primitive implementations are defined in Pure Taut (`std/prelude/prelude.taut`, `std/core/ops.taut`, `std/core/types.taut`) with zero hardcoded compiler trait whitelists for primitive types.
- **Sound `PartialEq`/`Eq` & `PartialOrd`/`Ord` Separation (IEEE-754 `NaN` Soundness)**:
  - `pub trait PartialEq { pure fn eq(self, other Self) Bool; pure fn ne(self, other Self) Bool { !self.eq(other) } }` governs `==`/`!=` without assuming reflexivity.
  - `pub trait Eq: PartialEq {}` is a law-carrying equivalence marker guaranteeing reflexivity (`x == x`), symmetry, and transitivity; IEEE-754 floating-point types (`Float`, `Float32`, `Float64`) MUST NOT implement `Eq`.
  - `pub trait PartialOrd: PartialEq { pure fn partial_cmp(self, other Self) Option[Int] }` models partial ordering (`None` for `NaN`).
  - `pub trait Ord: Eq + PartialOrd { pure fn cmp(self, other Self) Int }` models total ordering; IEEE-754 floating-point types MUST NOT implement `Ord` and expose total ordering explicitly via `Floating.total_cmp` (`Float.total_cmp` / `Float32.total_cmp`).
  - `@derive(Eq)` and `@derive(Ord)` reject floating-point fields fail-closed; `@derive(PartialEq)` and `@derive(PartialOrd)` support floating-point fields soundly.
- **Complete Algebraic, Systems & `ISize`/`USize` Primitive Hierarchy**:
  - Canonical prelude traits: `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Zero`, `One`, `Bounded: PartialOrd`, `Numeric: PartialEq + PartialOrd + Zero + One + Add + Sub + Mul + Div`, `Signed: Numeric + Neg`, `Integer: Numeric + Eq + Ord + Rem + Bounded`, `SignedInt: Integer + Signed`, `UnsignedInt: Integer`, `Floating: Signed + PartialOrd`, `Bitwise` (including target-width `shift_mask() Int`), `Pod`, `Error: Display`, alongside `Display`, `Hash`, `Default`, `Add`, `Sub`, `Mul`, `Div`, `Rem`, `MatMul`, `Neg`, `Index`, `IndexMut`, `From[T]`, `TryFrom[T]`, `Drop`, and `StateMachine`.
  - All 12 integer primitives (`Int`, `Int8`, `Int16`, `Int32`, `Int64`, `ISize`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Byte`) and all 3 IEEE-754 float primitives (`Float`, `Float32`, `Float64`) receive complete `comptime`-generated trait implementations in `std/core/ops.taut`; `ISize` and `USize` `Bounded` bounds (`min_value`, `max_value`) and `Bitwise` shift masks (`shift_mask`, `shl`, `shr`) adapt to the active target pointer width (`32`-bit for Wasm32/Cortex-M/ARM32 vs `64`-bit), isolated in all verification cache keys.
- **Unified Parameterized Generic Refinement Aliases (Explicit `[T]` Argument)**:
  - `std/prelude/prelude.taut` (re-exported by `std/core/types.taut`) defines the sole unified refinement aliases:
    - `pub alias NonNegative[T PartialOrd + Zero] = T where self >= 0`
    - `pub alias Positive[T PartialOrd + Zero] = T where self > 0`
    - `pub alias NonZero[T PartialEq + Zero] = T where self != 0`
    - `pub alias Finite[T Floating] = T where is_finite(self)`
    - `pub alias UnitInterval[T Floating] = T where is_finite(self) && self >= 0.0 && self <= 1.0`
  - Non-generic `NonNegative` and duplicate `NonNegativeOf` are retired in favor of explicit parameterized applications (`NonNegative[Int]`, `NonNegative[USize]`, `NonNegative[Float]`, `Positive[Int]`, `NonZero[Int]`, `Finite[Float]`, `UnitInterval[Float]`).
- **Typeclass-Driven Formal Verification Axioms (Lockstep Stage-0 & Pure-Taut Verifier)**:
  - **`UnsignedInt` Axiom**: Any parameter or binding `x: T` with bound `T: UnsignedInt` automatically seeds `x >= 0` in L0 and L1-Z3 (discharging `NonNegative[T]` with zero `requires`).
  - **`Bounded` / `Integer` Axiom**: Concrete and generic `Bounded` types seed `[min_value, max_value]` (and `T.min_value() <= x && x <= T.max_value()`) in L0 and L1-Z3.
  - **`Eq` vs `PartialEq` Reflexivity Soundness**: L0 and L1-Z3 prove `x == x` for `T: Eq` and for `Float` values proved non-`NaN` (`Finite[Float]` or `!x.is_nan()`), and fail closed (rejecting `ensures x == x` with a `NaN`/non-reflexive counterexample) for unconstrained `Float`/`Float32`/`Float64` and bare `T: PartialEq` parameters.
  - **`Pod` Zero-RC / No-`Drop` Enforcement**: Implementing `Pod` on any type implementing `Drop` or transitively containing managed RC heap storage (`Text`, `Bytes`, `List`, `Map`, `Set`, `Deque`, `Channel`, `Mutex`, `Weak`, closures, `dyn Trait`, or non-`Pod` generics) fails closed at compile time with `E0505`.

### D-81 · Provable Optimality (`L <= OPT <= U <= C_0`), End-to-End Proof Coverage Receipts & `taut-lean` Three-Axis Acceptance
- **Upper/Lower Bound Convergence (`L <= OPT <= U <= C_0`)**:
  - Performance and resource optimality claims MUST use a proved lower bound `L`, a proved feasible candidate upper bound `U`, and current implementation cost `C_0` satisfying `L <= OPT <= U <= C_0` (`C_0 - U` = proved achievable savings; `C_0 - L` = theoretical ceiling).
  - Cost receipts MUST retain the raw theoretical lower bound `L` without clamping `min(L, U)` and MUST reject contradictory receipts (`L > U`) fail-closed.
  - A certificate MAY declare optimality ONLY when `L == U` under an explicitly stated candidate space, hardware/ABI cost unit, and witness bound to the actual emitted frame layout, calling convention, or machine instruction sequence (e.g., Kova `emit_parallel_reg_moves` / calling-convention witness, Gantry `coro_kit` frame-offset witness, stackless task state-count witness).
- **End-to-End Proof Coverage Receipts & Specification Sufficiency**:
  - Every verification and release receipt MUST record the exact proof terminus per obligation (`L0`, `L1-Z3`, `Lean 4`, `taut-lean`, `MIR->KIR TV`, `Machine-Code Leaf Proof`) and MUST fail closed (explicitly reporting `uncovered`/`skipped`) whenever a requested layer emits `0` obligations or skips an obligation (e.g., non-scalar skip in translation validation).
  - `--audit-specs` includes opt-in degenerate-implementation probes (`@verify.unique_result` plus identity/constant-implementation probes) so under-constrained specifications are surfaced alongside implementation counterexamples.
- **Cross-Package Proof Reuse & Machine-Code Leaf Grounding**:
  - Cross-package verification binds callers to stable contract + ABI digests and providers to implementation + artifact verification, enabling caller proof reuse when a provider body changes without altering its contract or ABI (starting with `taut-kit/coro_kit` -> `gantry`).
  - Leaf backend verification extends from MIR->KIR translation validation to binding source contracts directly to actual emitted AArch64/RV64 object-file instruction words under explicit register/ABI preconditions.
- **`taut-lean` Three-Axis Acceptance & Public First-Class Positioning**:
  - `taut-lean` acceptance is measured separately across three axes: (1) automated tactic proof construction, (2) standalone proof-term checking under `--strict` (zero `CertifiedOmega` fallback), and (3) release axiom-policy compliance.
  - `taut-lean` targets surpassing official Lean 4.36.0 in both speed/RSS and `--strict` completeness while keeping `formal_base` / `lean_kernel` strictly isolated from solver/tactic TCBs, and is published as a first-class ecosystem project on `taut/site/`.

### D-82 · Auto-Formalization Ergonomics Stack (`@verify.law`, Container `View`, Higher-Order Effects, Pure-Taut `Reads/Writes` Frame Inference & MVS-to-RC/CoW Refinement)
- **Zero New Lexer Keywords (`D-78`) & Pure-Taut Ownership (`D-79`)**:
  - All formal ergonomics extensions reuse existing syntax (`@verify.law`, `ghost pure fn`, `inout`/`old`, `[effect E]`, `@mem.no_heap`, `@verify.checkfree`) and land new compiler/verifier passes in Pure Taut (`packages/taut-compiler/`).
- **Slice 1 · Sealed Law-Carrying Traits (`@verify.law`)**:
  - Trait definitions declare algebraic laws via `@verify.law`; concrete `impl` blocks (including `@derive`) are automatically proved against all inherited laws in dependency order with fail-closed cycle detection and transitive invalidation (`E0504`/`E0505`). Concrete `impl` overrides MUST NOT silently bypass trait laws; generic callers consume proved laws with zero hardcoded primitive whitelists.
- **Slice 2 · Mathematical Container `View`**:
  - Real CoW container mutations connect to pure mathematical models via top-level `ghost pure fn` views (starting with `list_view` for `List.push` including `if`/`else` branch-merge phi and official Lean 4.36.0 replay, extending to `List.set`/`pop`/`slice` and `Map` with `Option` missing-key distinction).
- **Slice 3 · Higher-Order Effect Propagation**:
  - `@mem.no_heap` and `@verify.checkfree` enforce fail-closed transitive checking across direct calls, callbacks, and local function aliases (3a), extending to full `[effect E]` polymorphic propagation across higher-order combinators (`map`/`filter`/`fold`) in Pure Taut (3b).
- **Slice 4 · Unified Pure-Taut `Reads/Writes` Field-Level Frame Inference**:
  - Pure-Taut `packages/taut-compiler/` elevates field-level `Reads` and `Writes` summaries into a single canonical `VerifiedHir` fact shared by five consumers: (1) L0/SMT automatic `v.f == old(v.f)` preservation for unmodified fields, (2) Lean 4 export of stateful `inout` contracts, (3) cross-package contract digests, (4) concurrency write/read disjointness checks, and (5) Kova IPA read/write alias facts.
- **Slice 5 · MVS-to-RC/CoW Refinement & Branded Resource Identity**:
  - End-to-end refinement proofs connect Taut's logical MVS value independence to MIR/Kova Perceus RC, uniqueness analysis, CoW cloning, and in-place reuse so no runtime aliasing/RC bug can invalidate value-level proofs; linear resource handles (`SqliteTx`, `Keel` `RingClaimTicket`) strengthen unforgeable instance identity across close/reopen lifecycles.

### D-83 · Ecosystem Strong-Typing Style Governance (`S042`–`S048`), Declarative Multi-Arch C-ABI in Kova & Cross-Language Semantic Boundaries
- **Ecosystem Style & Strong-Typing Enforcement (`S001`–`S048`)**:
  - All 10 `taut-lang` repositories enforce incremental `lint_style --changed-since origin/main --strict --deny-warnings` in PR CI plus the 8-item Agent Style Review Checklist (`docs/style-guide.md` §9): typed FFI pointers (`Ptr[T]`/`MutPtr[T]`/`CStr`/`CVoid`) over bare `Int`, `USize`/`ISize` for sizes/indices, zero `0`/`-1` error sentinels, nominal `type` + `@ffi.repr` unit enums, strict OOP/RAII/`@linear` (zero `S020`/`S046`), `c"..."`/`b"..."` `.rodata` literals, `T.type.*`, and `D-80` parameterized refinements.
- **Single Declarative C-ABI Lowering Layer in Kova**:
  - Target-specific multi-architecture C-ABI lowering (`aarch64`/`x86_64`/`riscv64`/`wasm32`/Win64/SysV) lives declaratively inside `kova` (`kova#54`). Frontend compilers (`taut`, `gantry`, `carve`, `pivot`) declare ABI signatures and delegate target C-ABI calling/struct-passing details to Kova instead of duplicating per-frontend C-ABI engines.
- **Cross-Language Semantic Boundaries & Shared Backend Entry**:
  - **Gantry (Go)**: MUST preserve 100% Go observable semantics (shared backing arrays for slices, pointers, maps, goroutines, channels, `defer`, `panic`/`recover`); MUST NOT silently reinterpret Go slices as Taut MVS independent values. Escape, non-alias, and permission inference operate strictly as semantics-preserving internal optimizations and verification aids.
  - **MIR / KIR & Stackless Coroutines**: Multi-language frontends enter shared verification and lowering either via MIR + explicit module contracts or via frontend-to-KIR equivalence proofs. Stackless tasks (`taut`) and goroutines (`gantry`) share state-transition and `coro_kit` frame-layout witnesses while preserving language-specific frame headers, GC roots, and cancellation protocols.

### D-84 · Unified 5-Dimension Competitive Benchmarks, Architecture-First Optimization & Tracked Surface Backlog
- **Unified 5-Dimension Benchmark Standard**:
  - Every ecosystem project (`taut`, `kova`, `taut-lean`, `gantry`, `carve`, `pivot`, `wasmvm`, `keel`, and `llgo2`) MUST measure and report apples-to-apples comparisons against primary competitors across all five dimensions: (1) Cold compile (wall time + peak RSS), (2) Warm/cached compile (wall time + peak RSS), (3) Incremental 1-line edit compile (wall time + peak RSS), (4) Runtime performance (exact output parity), and (5) Artifact size (stripped binary/object size + runtime RSS).
- **Architecture-First Optimization Discipline**:
  - Every optimization in `kova`, `llgo2`, `gantry`, `pivot`, `carve`, `taut-lean`, and `taut` MUST preserve clean architectural layering (zero `opt -> target` leaks, modular pass boundaries, zero narrow benchmark-specific hacks) and remain protected by formal verification / translation validation gates.
- **Tracked Post-Cutover Language & Representation Backlog (Single Ledger in `docs/roadmap-tracker.md`)**:
  - User-approved language and runtime upgrades deferred by `D-78`/`D-79` freeze are explicitly tracked to completion in `docs/roadmap-tracker.md` rather than lost in transient threads:
    1. `Wrapping[T]` modular arithmetic wrapper record in `std/core` (complementing landed `wrapping { ... }`, `wrapping_*`, and `.wrapping_as(T)`).
    2. Strict all-named positional call opt-in mode (bare `, *,` keyword-only separator & unified parameter binding landed under `D-87`).
    3. 4-item `dyn Trait` representation upgrade (inline small-object optimization / fat-pointer / devirtualization / zero-RC non-escaping dispatch).
    4. 5-tier allocation hierarchy completion (stack/inline `[T; N]`, `Span[T]`, `ScratchArena` B+C landed; completing formal escape-driven stack/inline promotion and slab/pool allocators).
    5. Formalized closure capability tiers (zero-heap non-escaping closures, `inout` capture & single-shot HOF proofs, full `[effect E]` propagation).
    6. Inline conditional expression ergonomics (`select` / concise expression-level `if` forms without violating `D-78` keyword budget).

### D-85 · Unified Formal Verification Syntax Surface & OOP `std.proof` Generics
- **Zero New Lexer Hard Keywords (`D-01` Locked at 35)**:
  - All formal verification surface cleanups preserve the 35-keyword lexer budget and land in Pure-Taut `packages/taut-compiler/syntax/` and `std/proof/`.
- **Single Canonical Block Quantifier Syntax (`forall` / `exists`, `E0459`)**:
  - Universal and existential quantifiers use strictly space-separated type or range binders with brace-delimited block bodies: `forall x Type { ... }`, `forall i in lo..hi { ... }`, `exists x Type { ... }`, `exists i in lo..hi { ... }`.
  - Colon binders (`forall x: Type ...`) and colon bodies (`forall i in 0..n: ...`) are hard-retired at parse time with **`E0459`**. `SyntaxFmt` unconditionally formats quantifiers in canonical `{ ... }` block form (with no colons and no `=>`).
  - Legacy `=> expr` quantifier bodies remain a temporary `v0.7.0` parser compatibility alias only until `comptime` test fixtures finish migrating, and are scheduled for `E0459` retirement at `v0.8.0`.
- **Dedicated Logical Implication Operator `==>` (`TokKind.Implies`, `=>` Reserved for `match` Arms)**:
  - `==>` (right-associative, precedence below `..`/`??`/`||`/`&&`) is the sole canonical logical implication operator (`ExprKind.ExImplies`), formatted as `a ==> b` and valid unparenthesized inside `match` guards (`Pat if a ==> b => body`).
  - `=>` (`TokKind.FatArrow`) is reserved exclusively for `match` arms. Legacy `=>` in expression implication position remains a temporary `v0.7.0` transitional alias strictly until `v0.8.0` rolling bootstrap cutover retires frozen Stage-0 (`0.6.1-stage0-frozen`), which does not lex `==>`.
- **`old(x)` Pre-State Operator Retained**:
  - `old(x)` remains the sole canonical pre-state value operator inside `ensures` contracts and proof blocks.
- **Single Uniform `assert` Grammar (`assert_block` Retired)**:
  - `assert` has a single canonical statement grammar: `assert <expr> [by { ... }]`. Special-case scoped `assert { ... }` (`assert_block`) is retired normatively; 0-byte erased proof blocks use `ghost { ... }` or `assert P by { ... }`, while `assert { ... }` denotes an ordinary `assert` on a `Bool`-valued block expression.
  - `SyntaxFmt` normalizes transitional `assert_block` nodes to canonical `ghost { ... assert <pred> }`. Transitional `assert_block` parsing remains strictly until `verify/l0_eval_stmt.taut` and `verify_test.taut` complete migration at `v0.8.0`.
- **Structured Taut AST & Canonical Call-Syntax Tactics for `proof { ... }` / `assert P by { ... }` (`E0459`)**:
  - Standalone `by { ... }` statements are hard-retired at parse time with **`E0459`** (`by { ... }` is valid exclusively as the proof-hint clause of `assert P by { ... }`).
  - `proof { ... }` and `assert P by { ... }` use canonical Taut call-syntax tactics parsed as structured AST statements (`StmtNode.body`: `intro(n)`, `intros(a, b, h)`, `induction(n)`, `cases(h)`, `rewrite(ih)`, `rewrite_back(ih)`, `apply(f)`, `exact(h)`, `assumption()`, `split()`, `left()`, `right()`, `sym()`, `refl()`, `omega()`, `simp()`, `bv()`, `trivial()`, `contradiction()`, `have(h, P)`, `calc(...)`, `reveal(fn_name)`), with 0-byte runtime erasure (`StmtKind.is_erased_spec()`) and canonical call-syntax goal suggestions in `VerifierGoalEngine`.
  - Legacy whitespace-separated (`intro n`, `rewrite ih`) and bare-identifier (`refl`, `omega`) tactic syntax is rejected fail-closed with **`E0459`** by default (`D85_STRICT_TACTICS_DEFAULT = true`, `D85TacticPolicy.strict()`). Only the defining `std/proof` package itself (verified by canonical directory identity with zero `..` traversal or symlinks) is exempted from self-import `E0750`.
- **Strongly-Typed OOP Generic `std.proof` Handles (`D-02` / `D-62` / `D-70`)**:
  - `std/proof/pcm.taut` exposes strongly-typed, 0-byte-erased `@linear pub ghost record` OOP handles with package-private fields (`E0235`): `GhostCell[T]` (`.new`, `.read`, `.write`, `.split`, `.join`, `.close`), `Prophecy[T]` (`.new`, `.resolve`), `PcmAuth[T]` (`.new`, `.value`, `.update`, `.agree`, `.close`), and `AtomicInv` (`.open`, `.close`).
  - Existing `api/taut0.6.txt`-locked procedural `std.proof` functions (`ghost_cell_*`, `pcm_*`, `open_inv`, `close_inv`, `new_prophecy`, `resolve_prophecy`) remain strictly as deprecated backwards-compatible shims (`taut api check`: `0` breaking changes).

### D-86 · Algebraic Integer Types (`Wrapping[T]`, `Saturating[T]`, `ModInt[P]`) & `FromIntLit` Contextual Literals
- **Zero New Lexer Hard Keywords (`D-01` Locked at 35) & Frozen `api/taut0.6.txt` Parity**:
  - Adds zero lexer hard keywords; explicit algebraic literal suffixes reuse existing `IntLit + adjacent Ident` lexing with hex-safe prefixes (`w*`/`s*`) and zero collision with hex digits (`0x...`) or identifier/time-unit suffixes (`s`, `m`).
  - All new public stdlib symbols live additively in `std/prelude/prelude.taut` and `std/core/algebra.taut` and are registered in `api/next/d86-algebraic-nums.txt` with zero breaking changes to `api/taut0.6.txt`.
- **Canonical Algebraic Integer Types (`std/core/algebra.taut` + `std/prelude/prelude.taut`)**:
  - `pub trait FromIntLit { pure fn from_int_lit(v Int) Self }`: contextual untyped integer literal protocol for algebraic integer types.
  - `pub record Wrapping[T Integer]` ($\mathbb{Z}/2^w\mathbb{Z}$): zero-cost nominal algebraic ring supporting `+`, `-`, `*`, unary `-`, `+=`, `-=`, `*=`, bitwise `&`/`|`/`^`/`~`/`<<`/`>>`, `&=`, `|=`, `^=`, `<<=`, `>>=`, `.rotate_left(n)`, `.rotate_right(n)`, `Wrapping.new(v)`, `Wrapping.from_bits(v)`, and `.raw() -> T`.
  - `pub record Saturating[T Integer]`: zero-cost nominal algebraic wrapper supporting clamped `+`, `-`, `*`, unary `-` (for signed `T` only, with `-MIN -> MAX`), `+=`, `-=`, `*=`, `Saturating.new(v)`, and `.raw() -> T`.
  - `pub record ModInt[const P Int]` ($\mathbb{Z}/P\mathbb{Z}$ for compile-time constant `P >= 2`): zero-cost modular ring maintaining invariant `0 <= self.raw() && self.raw() < P`, supporting `+`, `-`, `*`, unary `-`, `+=`, `-=`, `*=`, `.pow(exp)`, `ModInt.new(v)` (Euclidean reduction into `[0, P)`), `ModInt.try_from(v)` (strict `0 <= v < P`), `.raw() -> Int`, and prime-field $\mathbb{F}_p$ division `/` & `.inv()` enabled strictly when `comptime is_prime(P)` holds.
  - `pub pure fn is_prime(n Int) Bool`: `comptime`-evaluable deterministic primality predicate.
- **Hex-Safe Explicit-Width Algebraic Suffixes & `FromIntLit` Contextual Literal Typing**:
  - Explicit-width suffixes: `wu8`, `wu16`, `wu32`, `wu64`, `wusize`, `wi8`, `wi16`, `wi32`, `wi64`, `wisize`, `wint` (`Wrapping[T]`) and `su8`, `su16`, `su32`, `su64`, `susize`, `si8`, `si16`, `si32`, `si64`, `sisize`, `sint` (`Saturating[T]`), accepting optional `_` separators (e.g., `0xDEAD_BEEF_wu32`, `255_su8`).
  - Untyped integer literals (`0`, `1`, `3`, `0xFF`, `-1`) appearing in typed algebraic contexts (`let`/`var`/`const` annotations, binary expressions, assignments, call arguments, return expressions) resolve via `FromIntLit` to the expected algebraic type with a **strict fail-closed compile-time range check (`E0414`)**: out-of-range untyped literals (`let a Wrapping[UInt8] = 256`, `let b Saturating[UInt8] = 300`, `let c ModInt[7] = 7`, `let d ModInt[7] = -1`) are rejected at compile time and are NEVER silently truncated or reduced.
  - **Strict Variable Non-Mixing (`E0301`)**: mixing `Wrapping[T]` with plain `T`, `Wrapping[T]` with `Saturating[T]`, `Wrapping[T]` with `Wrapping[U]`, or `ModInt[P]` with `ModInt[Q]` ($P \ne Q$) or `Int` fails closed at compile time with `E0301`.
  - **`ModInt[P]` Compile-Time Constraints**: `P < 2` (`ModInt[0]`, `ModInt[1]`, `ModInt[-5]`) fails closed at compile time (`E0414`); `/` and `.inv()` on composite `P` (`ModInt[6]`, `ModInt[9]`) fail closed at compile time (`E0301`), while prime `P` requires non-zero denominator verification (`E0413` if unproved).
- **Formal Verification Soundness, Zero-Cost Erasure & Transitional `wrapping { ... }` Deprecation**:
  - `Wrapping[T]` (`+`, `-`, `*`, unary `-`, bitwise, shifts, rotates), `Saturating[T]` (`+`, `-`, `*`, signed unary `-`), and `ModInt[P]` (`+`, `-`, `*`, unary `-`) emit zero overflow proof obligations (`@verify.checkfree` clean), seed exact range invariants (`[T.min_value(), T.max_value()]` and `[0, P - 1]`) in L0/L1, and erase completely in MIR/KBC to unboxed scalar machine integers with zero heap allocations, zero RC, and zero `.ovf.` overflow traps.
  - Lexical `wrapping { ... }` blocks remain parsed for `v0.8.0` Stage-0 bootstrap compatibility and emit non-fatal deprecation warning **`W0460`** (suppressible via `@allow(legacy_wrapping_block)`), targeting hard **`E0460`** retirement in `v0.9.0`.
  - Algebraic ring, saturating clamp, and prime-field inverse laws are machine-checked with `0 sorry` in [`proofs/lean4/AlgebraicNumsMetatheory.lean`](../proofs/lean4/AlgebraicNumsMetatheory.lean).

### D-87 · Unified Parameter Binding, Defaults & Bare `*` Keyword-Only Separator (`ParamSpec + ArgList -> BindingPlan`)
- **Zero New Lexer Hard Keywords (`D-01` Locked at 35) & Single Shared Engine (`syntax/param_bind.taut`)**:
  - Function calls (`(...)`) and generic instantiations (`[...]`) in both type position (`Matrix[3, 4, DType = Float16]`) and expression position (`f[DType = Float16](...)`) share one structured AST representation (`GenericParamNode`, `GenericArgNode`, `ParamNode`) and one canonical binding engine (`CallParamBinder.bind`: `ParamSpec + ArgSpec -> BindingPlan`).
  - `is_variadic: Bool` (`...Shape Int`, `...Ts`, `...effect Es`, `...xs Int`) is orthogonal to `ParamKind` (`Value | Type | Const | Effect`).
  - Bare `, *,` keyword-only separators work uniformly in both function parameter lists `(host Text, port Port, *, timeout_ms Int = 5000, mode OpenMode)` and generic parameter lists `[R Int, C Int, *, DType = Float32]` via shared `named_only: Bool`, enforcing at most one `*`, forbidding trailing empty `*` and redundant `*` after `...Pack` (`E0019`), permitting required keyword-only parameters without defaults, and rejecting positional passing into `named_only` parameters (`E0202`).
- **Strict Left-to-Right Evaluation Order vs Formal Slot Mapping (`VerifiedHir.call_bindings`)**:
  - Explicit call-site arguments evaluate strictly left-to-right in call-site order (`eval_order`), once each, preserving observable side effects (e.g. `f(b = mark(2), a = mark(1))` executes `mark(2)` before `mark(1)` and binds `a = 1, b = 2`), followed by omitted defaults in strict declaration order (`default_eval_order`), then passed by formal parameter slot (`slot_map`).
  - `VerifiedHir.call_bindings` records `(eval_order, slot_map, default_eval_order, pack_slot, pack_indices)` keyed by `ExprId` (never `span.start`), consumed uniformly by L0 contract/frame checking, `@mem.borrows(param)` / `inout` overlap analysis, and MIR lowering while preserving writable `inout` places.
- **Generic Inference vs Default Precedence & Exact Canonical Type Identity**:
  - Type-position generic applications (`Matrix[3, 4]`) bind explicit args and apply declared defaults in declaration order; inferable generic function calls bind explicit generic arguments first, solve remaining parameters from value arguments and expected types second, and apply declared defaults last only to still-undetermined parameters (failing closed on inference conflicts, never masking a conflict with a default).
  - Canonical generic type identity satisfies `Matrix[3, 4] == Matrix[3, 4, Float32] == Matrix[3, 4, DType = Float32]` and `Matrix[3, 4, Float16] == Matrix[3, 4, DType = Float16]`, strictly distinct across distinct type arguments (`Float32 != Float16 != BFloat16`); transparent generic `alias` declarations unfold to their canonical RHS type while nominal `type` declarations retain distinct identity.
- **Dependent Default Scope, Non-Circular Declaration Proofs, Comptime Parity & `.taut.sig` Compatibility**:
  - Dependent defaults (`b = a`) resolve `a` strictly to previously bound formal parameters and free names in the declaring module (never caller locals); `ComptimeEvaluator` evaluates omitted defaults (both trailing and named-arg gaps) in the same populated `callee_env`.
  - Declaration-site verification rejects self-circular and forward-referencing defaults (`E0201`) and proves every default satisfies its parameter's refinement/`where`/narrow-width constraint under prior parameter constraints ONLY (zero self-seeding of the parameter's own constraints).
  - Cross-module `.taut.sig` emission and parsing preserve parameter names, defaults, `is_variadic`, and `named_only`; `SigEmitter.check_compat` distinguishes breaking changes (`SevBreaking`: public param rename, tightening `named_only` `false -> true`, default removal, arity/variadic change), behavioral changes (`SevBehavioralChange`: default value change), and backwards-compatible changes (relaxing `named_only` `true -> false`, additive trailing defaulted params).

### D-88 · File-Level `@file(...)`, `impl`-Block Attribute Propagation & `taut.toml` Directory Policy Gate
- **Syntax & Scope (Zero New Lexer Hard Keywords; `D-01` Locked at 35)**:
  - File-level attributes use `@file(...)` at the top of a `.taut` file strictly before `import` and any top-level declaration (supporting single-line grouping `@file(mem.no_heap, mem.no_cow, verify.checkfree)`, multi-line lists with arguments such as `mem.max_stack(4096)`, and multiple consecutive `@file(...)` directives). Placing `@file(...)` after `import`/declarations or attaching it to an item fails closed at parse time.
  - `impl`-block attributes (`@mem.no_heap @mem.no_cow impl Type { ... }`) propagate to every method defined inside that `impl` block.
- **Strict Monotonic Allowlist (Restriction-Only)**:
  - `@file(...)` and `impl`-level propagation permit **only** monotonic restriction and lint attributes: `mem.no_heap`, `mem.no_cow`, `mem.max_stack(N)`, `verify.checkfree`, and `deny(...)`.
  - Safety-weakening, trust-assumption, ABI, or item-specific attributes (`unsafe`, `verify.trusted`, `verify.assume`, `ffi.export`, `verify.lean(...)`, `verify.model_check(...)`, `mem.fip`, `test`) are strictly forbidden in `@file(...)` and fail closed at check time.
  - Inner function overrides are strictly monotonic: `@mem.max_stack(M)` on a function inside `@file(mem.max_stack(N))` MUST satisfy `M <= N`; silent opt-out from file-level `@file(mem.no_heap)` / `@file(mem.no_cow)` / `@file(verify.checkfree)` is forbidden.
- **Ghost/Proof Isolation, Test Semantics & Single Canonical Expansion**:
  - Zero-byte erased `ghost`, `proof`, and contract (`requires`/`ensures`/`invariant`/`assert ... by`) contexts remain unaffected by runtime `@file(mem.*)` restrictions; `@test` functions are NOT silently exempted.
  - Effective per-function attributes are expanded in one canonical AST-to-HIR normalization pass so effect checking (`E0701`), CoW enforcement, `checkfree` (`E0622`), stack-budget auditing, proof receipts, LSP hover, and `D-70` `taut api check` observe identical effective attributes with zero duplication.
- **Package / Directory Policy Enforcement Gate (`taut.toml`)**:
  - `taut.toml` supports directory-scoped mandatory policy gates (`[[policy]]` with `paths = [...]` and `enforce = ["mem.no_heap", "mem.no_cow", "verify.checkfree", ...]`) operating in **enforcement mode** (never silent attribute injection): every `.taut` file matching `paths` MUST explicitly declare or satisfy the enforced attributes (via `@file(...)` or per-function attributes), failing closed at compile time if any file or function omits them.
  - Under `A-06`, `@file(...)` and `[[policy]]` land in Pure-Taut `tautc` (`>= v0.8`) for immediate downstream adoption (`keel`, `taut-rt-core`, etc.), while `packages/taut-compiler/` itself adopts `@file(...)` only after a controlled rolling bootstrap seed upgrade.

### D-89 · Unified 4-Signature `main()` Return Contract & Inline `for`-Range Bound Hoisting
- **Zero New Lexer Hard Keywords (`D-01` Locked at 35) & Closed `@ffi.repr(UInt8)` Classification (`H22`)**:
  - Top-level executable `fn main()` return types are classified exhaustively (zero `_ =>` wildcards) into `MainReturnKind`:
    1. `fn main()` / `fn main() Unit` (`MainUnit`): hosted and freestanding C `main` returns exit code `0i32`.
    2. `fn main() Int` / `Int64` / `Int32` (`MainInt`): hosted and freestanding C `main` returns `code.as(Int32)`.
    3. `fn main() Result[Unit, E]` (`MainResultUnit`, hosted only): user `main` lowers to `__taut_user_main()`; synthesized hosted C `main(argc, argv) -> i32` exits `0` on `Ok(())`, prints `error: <msg>\n` to `stderr` (`Text` payload directly, otherwise `to_text`/`display`/`message`/`name`/scalar formatting, else `error: main returned Err\n`) and exits `1` on `Err(e)`, and Perceus-drops `Result` and all temporary error strings (`live_objects == 0`) prior to `TAUT_PRINT_STATS=1` reporting.
    4. `fn main() Result[Int, E]` / `Result[Int32, E]` (`MainResultInt`, hosted only): exits `code.as(Int32)` on `Ok(code)` and prints diagnostic to `stderr` + exits `1` on `Err(e)` with `live_objects == 0`.
  - Any other top-level executable `main()` return type (`Float`, `Text`, `Bool`, `Option[T]`, `List[T]`, records/enums/nominal `type`s, `Result[Text, E]`, etc.) fails closed at compile time with **`E0205`** in `verify/` and at MIR/KBC emission.
  - Freestanding / `--no-runtime` builds accept strictly `fn main()` (`Unit`) and `fn main() Int`/`Int32`, failing closed with **`E0205`** and KBC emission error on `Result[...]` `main()`. Methods named `main` (`impl`/`trait`), `extern fn main`, `@test`, `@ffi.export`, and `ghost`/`proof` declarations are exempt.
- **Inline `for i in lo..expr.method()` Range-Bound Postcondition Hoisting**:
  - Stage-3 L0 (`verify/l0_for_hoist.taut`) hoists verified pure callee `ensures` relational bounds (`hi - target <= d`) and container-length bounds (`eq_len`/`le_len`) from `for` loop upper bounds directly into the loop index scope (shifting by `-1` strictly for exclusive `..` ranges, preserving `d` for inclusive `..=`, and invalidating whenever the loop body write set conflicts with `target`).
  - Both contracts are machine-checked with `0 sorry` in [`proofs/lean4/MainReturnContractSoundness.lean`](../proofs/lean4/MainReturnContractSoundness.lean).

### D-90 · Zero-Legacy Lowercase Machine Primitives (`E0460`), 4-Rule Machine↔Math Verification & Default-ON Coherence/Vacuity Guards
- **Zero New Lexer Hard Keywords (`D-01` Locked at 35) & Strict Zero-Legacy Machine Scalars (`v0.9.0-next`)**:
  - Machine scalar primitives use short lowercase spellings resolved strictly in the type resolver (`verify/`), comptime (`comptime/`), and MIR/KBC (`mir/`) — NEVER as lexer hard keywords so identifiers such as `let int = ...` or field names remain unambiguous:
    - Signed integers: `int` (64-bit signed), `i8`, `i16`, `i32`, `i64`, `isize`.
    - Unsigned integers: `u8`, `byte` (unsigned 8-bit), `u16`, `u32`, `u64`, `usize`.
    - Floating-point & scalar types: `float` (64-bit IEEE-754), `f16`, `bf16`, `f32`, `f64`, `bool`, `char` (Unicode scalar `0..=0x10FFFF`, 32-bit machine representation).
  - Composite and owning types (`Text`, `List`, `Map`, `Option`, `Result`, `Bytes`, `Ptr`, `MutPtr`, `CStr`, `CVoid`, `Unit`) remain PascalCase.
  - **Fail-Closed Zero-Legacy Rejection (`E0460`, `verify/zero_legacy_guard.taut`)**: `tautc` (`v0.9.0-next`) permanently rejects ALL 18 retired PascalCase machine primitives (`Int8`, `Int16`, `Int32`, `Int64`, `ISize`, `UInt8`, `Byte`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Float`, `Float16`, `BFloat16`, `Float32`, `Float64`, `Bool`, `Char`) everywhere in surface type/cast/static-call/attribute positions AND rejects `Int` everywhere outside mathematical/proof contexts (`proof fn`, `proof { ... }`, `ghost`, `SpecView[...]`, `assert ... by { ... }`, `calc { ... }`, `@proof.inductive`, `std.proof.*`). Diagnostics, `emit-sig`, and `api dump` render canonical lowercase machine primitives while preserving `Nat`/`Int`/`Rat`/`Real`/`Prop` for mathematical types. `D-89` `main()` return validation and wrapper synthesis accept `int`/`i64`/`i32` (and `Result[Unit|int|i64|i32, E]`).
- **Uppercase 0-Byte Mathematical Ghost Types & 4-Rule Machine↔Math Semantics (`verify/math_machine_bridge.taut`)**:
  - Unbounded mathematical ghost types `Nat` ($\mathbb{N}$), `Int` ($\mathbb{Z}$, plus legacy alias `MathInt`), `Rat` ($\mathbb{Q}$), `Real` ($\mathbb{R}$), and `Prop` exist strictly in `ghost`/`proof`/contract contexts and erase to **0 bytes / 0 symbols** in MIR/KBC.
  - **Rule 1 (Auto Type-Range Axioms)**: L0 automatically seeds exact two's-complement / unsigned bit-width bounds (`i8` in `[-128, 127]` ... `i64` in `[-2^63, 2^63 - 1]`, `u8` in `[0, 255]` ... `u64` in `[0, 2^64 - 1]`, `isize`/`usize`, `char` in `[0, 1114111]`) for every machine scalar parameter and binding.
  - **Rule 2 (Unbounded Contract Arithmetic vs Exact `BitVec w`)**: Specification expressions (`requires`/`ensures`/`invariant`/`assert`) evaluate arithmetic in unbounded mathematical $\mathbb{Z}$ by default (emitting zero spurious narrow-width overflow traps), while bitwise operations and `Wrapping[T]` preserve exact `BitVec w` modular semantics.
  - **Rule 3 (Bounded Runtime Overflow Bridging)**: Runtime arithmetic on `i*`/`u*` emits bounded overflow obligations (`lo <= expr <= hi`) checked against L0 mathematical facts, discharging automatically when Rule-1 axioms and `requires` suffice and failing closed with `E0412` when overflow is possible.
  - **Rule 4 (One-Way Lossless Promotion & `E0703` Reverse Barrier)**: In `ghost`/`proof`/contract contexts, `u* -> Nat`, `i*/u* -> Int`, and L0-proved `i* >= 0 -> Nat` (failing closed with `E0413` if non-negativity is unproved) promote losslessly; any flow of `Nat`/`Int`/`Rat`/`Real`/`Prop` into runtime signatures, bindings, returns, control flow, records, or enums fails closed with **`E0460`** (direct runtime `Int`) or **`E0703`**.
- **Default-ON Anti-Hijacking Coherence Guard (`E0506`, `verify/coherence_guard.taut`)**:
  - Enabled by default in `verify/main.taut` with zero opt-out flags: rejects fail-closed (`E0506`) any user/local/orphan `impl` attempting to override or redefine core arithmetic, equality, ordering, or numeric-literal traits (`FromIntLit`, `FromFloatLit`, `Eq`, `PartialEq`, `Ord`, `PartialOrd`, `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `BitAnd`, `BitOr`, `BitXor`, `Bitwise`, `Zero`, `One`) on any built-in machine scalar, `Text`, `Unit`, or mathematical type (`Nat`/`Int`/`Rat`/`Real`/`Prop`), including through transparent `alias` indirection, inherent literal/operator overrides, top-level/local `from_int_lit`/`from_float_lit`/`of_nat` hooks, and shadowing of built-in scalar limit constants (`INT64_MAX`, `UINT8_MAX`, etc.). Distinct nominal `type` wrappers (`type MyInt = int`) remain allowed to define domain traits.
- **Default-ON Fast `requires` Vacuity / Contradiction Guard (`E0415`, `verify/requires_vacuity.taut`)**:
  - Enabled by default in `verify/main.taut`: runs a zero-Z3 L0 satisfiability/contradiction check over each function's combined `requires` clauses and Rule-1 parameter type-range axioms (using honest open upper bounds for `u64`/`usize`/`Nat`, interval intersection, difference-graph Bellman-Ford negative-cycle detection, inequality/boolean polarity checks, and honest disjunction/implication handling). Rejects unsatisfiable/contradictory `requires` fail-closed with **`E0415`** across all functions, methods, and `proof fn`s (preventing vacuous `ensures false` proofs).
  - Machine-checked with `0 sorry` in [`packages/taut-compiler/verify/proofs/d90_zero_legacy_cutover_proofs.taut`](../packages/taut-compiler/verify/proofs/d90_zero_legacy_cutover_proofs.taut) (`taut-kernel` + `taut-lean --strict`) and [`proofs/lean4/D90PrimitivesCoherenceSoundness.lean`](../proofs/lean4/D90PrimitivesCoherenceSoundness.lean).
