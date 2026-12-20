# Taut Compiler & Standard Library — Agent Engineering Rules (`AGENTS.md`)

This file is automatically loaded by AI coding agents working in this repository. Follow every rule below strictly when designing, implementing, or reviewing changes.

---

## 0. Sole Authoritative Decisions Baseline (`docs/DECISIONS.md`) — MANDATORY

- **[`docs/DECISIONS.md`](docs/DECISIONS.md)** is the **single, canonical, authoritative decisions file** for Taut's language surface, compiler architecture, memory/arithmetic semantics, formal verification stack, and completeness governance.
- **Mandatory Agent Protocol**:
  1. Read [`docs/DECISIONS.md`](docs/DECISIONS.md) before designing, modifying, or reviewing any language, compiler, verification, or stdlib change. Never deviate from or silently contradict any finalized decision (`D-01`–`D-17`).
  2. Keep [`docs/DECISIONS.md`](docs/DECISIONS.md) strictly normative: it MUST contain **ONLY finalized active decisions** (zero pros/cons comparisons, zero debate prose, zero superseded/old proposals; enforced by `H14:decisions-governance` in `scripts/audit_hygiene.py`).
  3. Record engineering discussions, trade-offs, and chronological rationale exclusively in [`docs/decision-log.md`](docs/decision-log.md).
- **Total `crates/` Hard Lock (`D-79`, `H23:crates-hard-lock`, `stage0-v0.6.1-frozen`)**:
  - `crates/` (Rust Stage-0) is **completely locked**: ZERO Rust edits in agent PRs (enforced statically by `H23:crates-hard-lock` in `scripts/audit_hygiene.py`; break-glass override requires explicit human `TAUT_ALLOW_STAGE0_UNLOCK=1`).
  - ALL compiler, verifier, proof-receipt, spec-audit, comptime/metaprogramming, enum-tag, and backend work MUST land exclusively in Pure Taut (`packages/taut-compiler/`, `packages/taut-kernel/`, `std/`, `taut-lean`, `kova`, `taut-kit`), advancing cutover gates `C1` (`tautc-pure` Kova DDC fixed point) -> `C2` (ecosystem repos) -> `C3` (`taut-lean` + `taut-kernel` verifier wiring, then extract `crates/` into `taut-lang/taut-stage0`).

---

## 1. Workspace Architecture & Crate Dependency Direction

The workspace is strictly layered to preserve fast incremental rebuilds and clear ownership:

| Layer | Crates | Allowed Workspace Dependencies |
|---|---|---|
| **Roots (zero internal deps)** | `taut-syntax` (ext: `serde` only), `taut-rt-src` (pure C11 + ABI tags, zero `build.rs`) | `[]` |
| **Front-end & Analysis** | `taut-pkg`, `taut-mir` | `[taut-syntax]` |
| **Proof & Verification** | `taut-prove` | `[taut-syntax, taut-mir]` |
| | `taut-verify` | `[taut-syntax, taut-mir, taut-prove]` |
| **Target Lowering & Emit** | `taut-lower` | `[taut-syntax]` (`taut-mir` in `dev-dependencies` only; **NEVER** `taut-verify`) |
| | `taut-rt` (host JIT adapter) | `[taut-rt-src]` |
| | `taut-codegen` (Cranelift JIT) | `[taut-syntax, taut-mir, taut-rt, taut-lower]` (**NEVER** `taut-verify`) |
| | `taut-kova` (Kova KIR Native/Cross/Wasm) | `[taut-syntax, taut-mir, taut-rt-src, taut-lower, taut-verify]` (+ optional `taut-rt` behind `kova-static`; **NEVER** `taut-llvm`, `taut-codegen`) |
| | `taut-llvm` (LLVM AOT & Wasm) | `[taut-syntax, taut-mir, taut-rt-src, taut-lower, taut-verify]` (**NEVER** `taut-rt`, `taut-kova`, `taut-codegen`) |
| **Tools & Entrypoints** | `taut-cli` | Gates Cranelift behind `default = ["jit", "kova-static"]` (`dep:taut-codegen`, `dep:taut-rt`) so `--no-default-features` always builds cleanly without Cranelift or host C11 builds; invokes Pure-Taut `packages/taut-{polyglot,evolve,wasm,pkg,gpu}` on demand (`D-75`). The browser playground compiles directly from Pure-Taut `packages/taut-compiler/playground/wasm_entry.taut` via `taut build --target wasm32` (`scripts/build_wasm_playground.sh`). |

### Hard Dependency Rules
1. **Never re-introduce reverse edges**: do not add `taut-verify` to `taut-lower` or `taut-codegen`; do not add `taut-rt` to `taut-llvm`; do not add filesystem/package logic or `serde_json`/`sha2` to `taut-syntax` (put FS/package logic in `taut-pkg`).
2. **Single-source C11 runtime (`H11`)**: target C11 runtime files live exclusively in `crates/taut-rt-src/c/` (including `taut_sync.c` for atomics/mutex/channel/thread/reactor, `taut_simd_rt.c` for NEON/AVX2/portable SIMD, and `taut_http.c` for host HTTP/TLS streaming). `taut-rt` compiles these C11 sources directly via `build.rs` and exposes thin FFI wrappers for Cranelift JIT; LLVM AOT links the exact same C11 sources (with single-unit uncached cold builds, tiny scalar runtime selection, opt-in `#ifndef TAUT_SKIP_*` C runtime guards, and dead-function pruning). Never duplicate C11 runtime implementations in Rust inside `taut-rt/` or copy C11 sources into `crates/taut-llvm/runtime/c/`.
3. **Cross-platform parity (macOS / Linux / Windows MSVC / Wasm32)**: native AOT codegen and cache paths MUST handle Windows MSVC conventions (`.exe` suffix, `/LIBPATH:`, `*.lib`, `/OPT:REF`, `ws2_32.lib`/`bcrypt.lib`) without GCC-only flags, and Wasm32 builds MUST preserve exported entry points across dead-fn pruning.
4. **No `.wasm` binaries in Git (`H12`)**: never commit compiled `.wasm` artifacts. Playground and AI Demo Wasm binaries are built fresh from source by CI/Pages (`scripts/build_wasm_playground.sh`, `scripts/build_site_ai_demo.sh`).

---

## 2. Compiler Soundness, Identity & HIR Invariants

1. **No raw `span.start` keys for proofs or optimizations**:
   - Every safety proof (bounds-check elimination, overflow-free arithmetic, non-zero division, infallible casts) MUST use `ProofKey { node_id, inst }` / `ProofSet` (`crates/taut-syntax/src/node_id.rs`).
   - Every ownership / liveness optimization (e.g. Last-Use Moves) MUST be keyed by `NodeId` (never `span.start`).
   - `NodeId::DUMMY` (`NodeId(0)`) MUST ALWAYS fail closed (never match any proof or optimization).
   - Generic instantiation-dependent proofs MUST be isolated by canonical `mangle_mono_fn_name(...)` (`crates/taut-syntax/src/hir.rs`).
   - Any change to serialized `VerifiedHir` or proof cache format MUST bump `VERIFY_CACHE_VERSION` / `FN_VERIFY_CACHE_VERSION` in `crates/taut-verify/src/db.rs`.
2. **Typed HIR (`VerifiedHir`) is the single source of semantic truth**:
   - Semantic resolution (impl/method dispatch `method_calls`, generic calls `generic_calls`, index ops `index_ops`, ghost erasure plans `ghost_plan`) is owned by `taut-verify` and stored in `taut_syntax::VerifiedHir`.
   - **Never add new duplicate type inference or impl resolution** in `taut-lower`, `taut-llvm`, `taut-codegen`, or `taut-mir`. When touching a language feature, migrate its resolution into `VerifiedHir` (following `index_ops` / `method_calls` / `generic_calls`) and delete duplicate inference code from `taut-lower`; LSP navigation consumes `CheckReport::semantic.hir` directly.
   - Keep the two front-end entry points strictly separated: backends consume verified programs via `CheckReport::verified_hir()` (`ok == true`), while LSP partial-program recovery reads `CheckReport::semantic.hir`.
3. **Formal Verification, Proof Kernel & 0-Byte Ghost Erasure Rules**:
   - **Fail-Closed & Zero-Dep Proof Kernel**: `taut-prove::proof_kernel` (`FarkasUnsat`, `EufUnsat` congruence closure, `BvBoundsUnsat` exact `i128` BV bounds) MUST stay zero-external-dependency and deterministically re-checkable without Z3.
   - **Interprocedural Summaries & Cache Soundness**: Phase-1 bottom-up pure fn summary inference MUST skip `@verify.opaque` functions; automatic precise `modifies` frame summaries (including mutations inside `mutate` and `ghost` blocks) MUST be hashed into `db.rs` `compute_fn_env_index` so callee body mutations invalidate caller caches.
   - **Scoped Proofs & `@verify.opaque`**: `reveal(fn_name)` inside `assert P by { ... }` MUST stay strictly scoped to the `by` block in BOTH L0 CTFE (`L0Env.revealed_fns`) and L1 Z3 (`SmtQuery.revealed_fns`). Unrevealed `@verify.opaque` bodies must never leak to L0 or Z3.
   - **Layer-2 Ghost Primitives (Strict 0-Byte Runtime Erasure)**: `GhostSeq[T]`, `GhostMap[K, V]`, `GhostSet[T]`, `GhostMultiset[T]`, `@linear pub ghost record` types (single-consumption `E0821`), ghost-record methods, `assert P by { ... }`, `reveal(...)`, and unbounded typed quantifiers (`forall`/`exists` with `@verify.trigger`) MUST satisfy ghost non-interference (`E0703`) and be completely erased in Pass 5 of `taut-lower` (zero bytes and zero symbols in Cranelift JIT, LLVM AOT, and Wasm, while preserving side-effecting `inout` calls).
   - **Well-Founded Induction & Model Checking**: Structurally well-founded decreasing recursive pure functions automatically attempt base+step induction fallback when direct L0/Z3 verification fails (zero `@verify.induct` required; never unfold non-terminating definitions). `@verify.model_check` supports `deadlock_free = true`, `max_depth = N` (hitting `max_depth` or `max_states` MUST fail closed with `Unknown`, never `ExhaustiveInModel`), Flanagan–Godefroid Source-DPOR (`explore_concurrent_dpor`), and multi-repo rolling-upgrade mixed-version DPOR (`verify_distributed_composition`, `verify_mixed_version_upgrade`).
   - **Automatic Everyday Ergonomics & Linear Typestate (`E0821`)**: Private non-`inout` side-effect-free functions are automatically inferred pure (`checker/purity_ghost.rs`, hashed in `db.rs` `compute_fn_env_index`); `inout self` methods on invariant-bearing records automatically check `where` restoration on normal exit and early `return` (zero `mutate` wrapper needed); `assert { ...; P }` provides scoped forward proofs with 0-byte Pass-5 erasure; `@linear record` obligations transitively track through `enum` variants (`TxStep.Failed(FailedTx, DbErr)`), `Result`/`Option`, tuples, `?` propagation, and loop `break`/`continue` (`E0821`). See `docs/formal-verification-best-practices.md`.
   - **Layer-1 Precision & Lean 4 Bridge**: L0 abstract interpretation intersects conservative IEEE-754 affine-arithmetic envelopes (`AffineFloat` in `taut-prove::l0`) for correlated floating-point bounds; loop verification synthesizes pairwise relational conservation laws (`synthesize_relational_conservation_invariants`) automatically. `taut check --export-lean4 <dir>` exports standalone Lean 4 specs and `taut verify-proofs <dir> --solver lean4` audits completed proofs fail-closed (rejecting `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`native_decide` or tampered SHA-256).
   - **Lean 4 Workspace / LSP Hygiene**: Every repository with `proofs/lean4/*Metatheory.lean` or `CoreTautSoundness.lean` (or any file importing `TautSpecDefs`) MUST maintain `proofs/lean4/lean-toolchain` (pinned to `leanprover/lean4:v4.36.0`), `proofs/lean4/lakefile.toml`, and `proofs/lean4/TautSpecDefs.lean` (when imported), ignore `proofs/lean4/.lake/` in `.gitignore`, and verify `cd proofs/lean4 && lake build && lake setup-file <Main.lean>` exits `0` so Lean 4 IDE LSP resolves imports with zero errors.
   - **Layer-3 Complete Formal Stack (Strictly Isolated behind `import std.proof`)**:
     - Contextual `proof fn`, `proof { ... }`, and `by { ... }` tactic blocks add **zero new lexer keywords**, strictly require `import std.proof` (`E0750` if omitted; `E0751` on incomplete/failed tactic scripts), and synchronize directly into `VerifiedHir.ghost_plan.erased_spec_fns` (`checker/layer3.rs`) for **0 bytes / 0 symbols** runtime erasure.
     - `taut-prove::dep_kernel` is a **zero-Z3, WASM-compatible De Bruijn dependent type kernel** (universe polymorphism, indexed inductive families + strict positivity, non-subsingleton `Prop` large-elimination guard, automatic dependent recursors, guarded `Fix` termination, and offline replay via `taut verify-proofs --solver dep-kernel`).
     - `taut-prove::tactic` implements an LCF proof-producing tactic engine whose final De Bruijn terms are ALWAYS re-checked by `dep_kernel`; LSP surfaces live proof state via `taut/proofGoals` and hover.
     - `taut-prove::sep_logic` enforces Iris-style concurrent separation logic (PCM axioms, `Frac`/`Excl`/`Agree`/`AuthNat` frame-preserving updates, `GhostCell` ownership `E0754`, atomic invariant re-entrancy masks `E0755`/`E0756`, linear one-shot `Prophecy` `E0757`/`E0758`). Core theorems live in `std/proof/*` (7 modules registered in `virtual_std.rs`).
     - **MIR → LLVM IR Translation Validation**: `taut build --validate-lowering` (`crates/taut-llvm/src/translation_validation.rs`) encodes MIR and emitted LLVM IR into exact 64-bit `QF_BV` bitvectors and proves bit-for-bit equivalence via Z3, failing closed with a concrete counterexample on any lowering mismatch.
4. **Declarative builtins only in `taut-syntax`**:
   - `crates/taut-syntax/src/builtins.rs` (`BUILTIN_DECLS`, `BuiltinId`, `TargetSupport`) is the single declarative registry for builtin signatures, effects, and target coverage. Never put C symbol names, GPU templates, or interpreter dispatch code inside `taut-syntax`.
   - Every declared target in `TargetSupport` must stay covered by `builtin_registry_cross_backend_parity`.
5. **Execution backend discipline**:
   - `taut run` and `taut test` support `--backend auto|jit|aot|mir`.
   - Pure MIR execution (`--backend=mir`) MUST validate eligibility upfront (`taut_mir::check_mir_exec_eligibility*`) before executing any statement (zero half-run side effects).
   - Do not delete Cranelift JIT (`default = ["jit"]`) or `wasm_general` unless their replacement matches dev-loop edit-1-line latency, CLI contracts, and tool-less fallback parity.

---

## 2.5. FTDD (Formal + Test Driven Development) & Ergonomic Exhaustiveness Standard

> **Mandatory Reading**: Read and follow [`docs/ftdd-and-formal-engineering.md`](docs/ftdd-and-formal-engineering.md) for all compiler, verifier, runtime, stdlib, and ecosystem work.

1. **FTDD 4-Step Loop (replaces plain TDD)**:
   - **Step 1 (Red Formal)**: Encode every defect or new invariant FIRST as a failing formal artifact (Lean 4 theorem/counterexample, Z3/L0 refutation, Taut `requires`/`ensures`/`where` contract, `@comptime.check`, `--audit-specs`, or `H22` exhaustiveness check).
   - **Step 2 (Green Formal)**: Fix the design/implementation until the formal obligation passes (`0 sorry`, standard axioms only, fail-closed).
   - **Step 3 (Executable Regression)**: Lock runtime behavior with unit/differential parity tests (`live=0`).
   - **Step 4 (Formal Reflection)**: Record the 3-question root-cause analysis (why prior formal layers missed it, what invariant kills the whole bug class, what roadmap gap to promote) in `docs/decision-log.md` / `docs/roadmap-tracker.md`.
2. **Ergonomic 3-Tier Compiler Exhaustiveness (`H22:compiler-enum-exhaustiveness`)**:
   - Put total exhaustive classification methods (0 `_ =>`) directly on closed compiler enums (`impl ExprKind`, `impl StmtKind`, `impl TyKind`, `impl BinOpKind`, `impl MirOpKind`) and use `x.match(A | B)` (`S011`) for short membership checks.
   - Keep soundness-critical dispatchers (`verify/{effects,frame,fn_summary*,types,l0_eval_*,l0_linear}.taut`, `mir/{mir_ir,mir_verify,perceus_rc,kbc_emit,lower*}.taut`) strictly **0 `_ =>`** (no `@allow` escape hatches); other `verify/`/`mir/` closed-enum wildcards require explicit `// @allow(wildcard_match: <reason>)`. Ordinary user code keeps `_ =>` freely.
3. **Unified Invalidation, Modularity (`<= 1,450 LOC`), & Codex CLI Formal Review**:
   - Route all `L0Env` variable/path invalidations through canonical `L0Env.invalidate_var` / `clear_facts_for_key` (zero partial per-table desync).
   - Keep all production `packages/taut-compiler/verify/*.taut` modules `<= 1,450 LOC`.
   - Every compiler/verifier/formal PR MUST pass an independent Codex CLI incremental formal review (`git diff origin/main`) and unified 5-dimension (`D-84`) checks where performance/footprint are touched before merge.

---

## 3. Standard Library & Language API Style Norm (OOP vs Procedural)

> **Canonical Style Guide & Agent Review Gate**: Read [`docs/style-guide.md`](docs/style-guide.md) for the complete normative Taut language & ecosystem style standard (`D-01`–`D-80`, `S001`–`S048`, FFI/pointer safety hierarchy, nominal typing, `@ffi.repr` enums, `@linear` typestates, `D-80` generic refinements, and the mandatory 8-item incremental Agent Style Review Gate in [`docs/style-guide.md` §9](docs/style-guide.md#9-incremental-pr-review-gate--mandatory-agent-style-audit-protocol)).

Follow one crisp rule across `std/`, `packages/`, `apps/`, and `examples/` so users never face dual procedural + OOP APIs for the same capability:

### Canonical Style Rule
- **Type-owned & stateful APIs → OOP (`impl Type`)**:
  - Constructors MUST be associated static methods on the type: `Type.new(...)`, `Type.with_capacity(...)`, `Type.zeroed(...)`, `Type.from_*`, `Type.parse(...)`, `Type.object()`, `Type.array()`.
  - Operations on an instance MUST be methods: `val.len()`, `val.get(k)`, `val.set(k, v)`, `val.push(x)`, `val.stringify()`, `conn.close()`.
  - **NEVER** add 1:1 procedural mirrors for types that have an `impl` block (e.g. no `json_obj_new`/`json_get`/`json_stringify`, no `store_new`, `conn_pool_new`, `bytes_zeroed`, `task_scope_new`, `web_app_new`, `radix_router_new`). Enforced statically by `H13:stdlib-oop-api` in `scripts/audit_hygiene.py`.
  - Pure-Taut `@derive_impl` comptime macros MUST emit canonical OOP method calls (e.g. `JsonValue.object()`, `.set(...)`, `.get(...)`), not procedural helpers.
- **Stateless pure algorithms & cross-type generic entry points → Procedural**:
  - Pure mathematical, cryptographic, sorting, and encoding combinators stay free functions in their module namespace: `math.*`, `algo.*`, `crypto.*`, `base64.*`, `print`/`println`, and generic serialization entry points (`json.encode[T]`, `json.decode[T]`, `json.to_json_string[T]`, `json.from_json_string[T]`).
- **StdIntrinsic firewall (`H10`)**:
  - Low-level procedural intrinsics (`bytes_*`, `simd_*`, `sys_*`, `net_*`, `atomic_*`, `chan_*`, `mutex_*`, `buf_*`, `reactor_*`, `thread_*`, `raw_*`, `ptr_*`) are internal building blocks for `std/` ONLY. Outside `std/`, always use the safe OOP types and `std.*` APIs.
- **RAII resource handles**:
  - OS/network/DB handles MUST implement `ops.Drop` (idempotent via `AtomicInt`) plus `is_open()` and explicit `.close()`.

### Explicit Module Layering (Do Not Duplicate Across Directories)
- **GGUF**: `packages/taut-nn/gguf.taut` is the canonical zero-copy binary cursor, header writer, and `GGUF_MAGIC_LE` single source of truth; `packages/taut-ai/gguf/gguf.taut` builds full LLM metadata + tokenizer parsing strictly on top of `taut_nn`.
- **HTTP**: `std/net/http/stream.taut` provides the minimal native streaming HTTP handle (`HttpStream`) over host transport alongside `std/net/http/http.taut` (pure-Taut full HTTP/1.1 client/server protocol stack).
- **GPU HAL**: `packages/taut-gpu/common/hal.taut` is the zero-AI cross-platform GPU compute HAL (`gpu_dispatch`); `packages/taut-ai/hal/hal.taut` adds AI LLM pipeline wrappers on top (`ai_dispatch`). Never call raw 30-arg `tn_gpu_dispatch` directly (`H2`).
- **Stability boundary (ADR-0008 & D-69)**: keep `std/` strictly Tier-0/Tier-1 frozen core (governed by `D-70` `api/taut*.txt`); evolve high-velocity Tier-2 domain frameworks inside `packages/*` (`taut-ai`, `taut-nn`, `taut-gpu`, `taut-ui`, `taut-web`, `taut-db`, `taut-evolve`, `taut-objc`, `taut-desktop`, `taut-game`, `taut-python`, `taut-bindgen`).

### Strong Nominal Typing (`type` vs `alias`), `@ffi.repr` Enums, `@linear` Record Typestates & `comptime` Layout Standard
All new systems, runtime, compiler, FFI, and domain code in `std/`, `packages/`, `apps/`, and downstream ecosystem repositories MUST follow these zero-cost safety standards (`D-54`–`D-67`):
1. **NEVER model distinct IDs, FDs, pointers, byte/word offsets, registers, ports, or trust states as bare `Int`** when a zero-cost nominal `type` (`D-54`) prevents cross-domain confusion (`0` bytes runtime overhead — Pass 4.4 erases nominal `type` completely to its underlying machine scalar; use contextual `alias` only for transparent type/refinement aliases):
   - Always pair nominal `type` with `where` range/alignment invariants whenever valid values are bounded (e.g., `pub type Fd = Int where self >= 0`, `pub type Port = Int where self >= 0 && self <= 65535`, `pub type WordCount = Int where self >= 0`, `pub type ArenaOff = Int where self >= 0`, `pub type PalFileSlot = Int where self >= 1 && self < 1024`), using auto-synthesized `T.try_from(v)` (`D-64`) at untrusted input boundaries.
   - Derive only the minimal algebraic traits needed (`@derive(Eq, Ord, Hash, Display)` for IDs/handles; add `Add`/`Sub` ONLY for true affine offsets/counts, never opaque pointers or FDs!).
   - Keep `std/` additions strictly backwards-compatible per `ADR-0008` (use nominal `type` internally and via additive typed accessors/constructors without breaking existing public field/function signatures).
   - At raw `@ffi.export` / `extern "C"` boundaries, wrap incoming raw `Int` handles/addresses immediately into nominal `type`s (`ObjPtr.from(ptr)`, `SocketFd.from(fd)`) and unwrap only at the exit edge (`.raw()`).
2. **Use `@ffi.repr(UInt8|Int32|...)` unit enums (`D-60`)** for C-ABI tags, wire opcodes, syscalls, and error codes instead of raw integer constants, using `.tag()` / `Enum.from_tag(raw)` for exhaustively checked conversions.
3. **Use `@linear pub record` typestates (`D-62`, `E0821`) & package-private fields (`D-63`, `E0235`)** for must-consume resources, capability tokens, and irreversible protocol/transaction state transitions (marking only genuine DTO fields `pub`, keeping internal handles/tokens package-private).
4. **Use `T.type.size` / `T.type.align` / `T.type.name` / `T.type.offset_of(field)` (`D-76`) and `.rodata` `c"..."`/`b"..."` literals (`D-55`)** for FFI/kernel/runtime struct layouts and static C strings instead of hand-computed magic byte offsets, heap-allocated temporary `Text` buffers, or deprecated procedural `size_of`/`align_of`/`offset_of`/`type_name` (`W0455`).

### Ecosystem Style Governance (`S001`–`S048`, `D-77`, `D-80`)
All `.taut` source code across `taut` and downstream ecosystem repositories MUST conform to [`docs/style-guide.md`](docs/style-guide.md) and the canonical `S001`–`S048` idiomatic style rules enforced incrementally (`--changed-since origin/main`) by Pure-Taut [`taut-kit/tools/lint_style`](../taut-kit/tools/lint_style/main.taut):
- **Hard-Retired Legacy Syntax (`E0452`–`E0454`, `E0456`–`E0458`)**: `@distinct` (`E0452` -> use `type Name = Base` or `alias Name = Base`), prefix `await expr` (`E0453` -> use `expr.await`), infix `x as T` / `x as? T` (`E0454` -> use `x.as(T)` / `x.as!(T)` / `x.as?(T)` / `x.wrapping_as(T)`), and retired `@verify.{pin,strict_match,induct}` (`E0456`–`E0458`).
- **Transitional Deprecation (`W0455`)**: procedural `size_of`/`align_of`/`offset_of`/`type_name` -> migrate to `T.type.{size, align, name, offset_of(field)}` (suppressible via `@allow(legacy_type_info)`).
- **Unified Style Rules (`lint_style [--fix] [--changed-since origin/main]`)**: `S001` (suffixed numeric literals over `<lit>.as(T)`), `S003` (`.wrapping_as(T)` over single-expr `wrapping { x.as(T) }`), `S004` (no legacy syntax/procedural type info), `S010` (`??` coalesce), `S011` (`x.match(A | B | C)`), `S012` (`?` try-propagate), `S020` (no OOP procedural mirrors, Error), `S040` (compiler-delegated `W0451`), `S041` (no retired `--strict-overflow`, `mutate x { ... }`, or `@verify.induct`, Error), and `S042`–`S048` (typed FFI pointers/`CStr`/`CVoid`, `USize`/`ISize`, no `0`/`-1` sentinels, no new pre-OOP procedural records `S046`, `@ffi.repr` unit enums, and `D-80` parameterized `NonNegative[T]`/`Finite[T]`).

---

## 4. Mandatory Verification Before Opening / Merging a PR

Run these checks locally before pushing:

```bash
# 1. Static hygiene gate (H1–H23: codecs, GPU HAL, O(N^2), StdIntrinsic firewall, C11 rt, .wasm/.ll, stdlib OOP API, decisions, modularity, TCB, hot-paths, ghost attrs, H22 compiler enum exhaustiveness, H23 total crates/ hard lock)
python3 scripts/audit_hygiene.py

# 2. Incremental formatting & style lint gate on touched `.taut` files (zero new S001–S048 violations)
taut fmt --check <changed_taut_paths>
lint_style --changed-since origin/main

# 3. If std/ or docs/references changed, keep site indexes in sync
python3 scripts/sync_site.py --check   # or run without --check to update

# 4. Fast compile & JIT-less check
cargo check --workspace --tests
cargo check --release -p taut-cli --no-default-features

# 5. Run targeted unit, parity, formal, and stdlib/package tests covering touched areas
cargo test -p taut-syntax -p taut-mir -p taut-prove -p taut-lower
cargo test -p taut-verify --lib --test verifier_suite
cargo test -p taut-llvm --lib
cargo test -p taut-codegen --test proof_identity_and_hir_index --test three_way_parity --test layer2_business_domain_e2e --test llvm_aot_suite
cargo test -p taut-cli --bins --test execution_backends_parity
```

**Mandatory FTDD & Agent Style Review Gates ([`docs/ftdd-and-formal-engineering.md`](docs/ftdd-and-formal-engineering.md) & [`docs/style-guide.md` §9](docs/style-guide.md#9-incremental-pr-review-gate--mandatory-agent-style-audit-protocol))**: Before pushing or merging any PR that adds or modifies `.taut` code, verify FTDD Red-Formal -> Green-Formal -> Regression evidence (including negative controls & Lean 4 / `taut-kernel` axiom hygiene where applicable) AND run the **8-item Pass/Fail Agent Style Review Checklist** on `git diff origin/main -- '*.taut'` (typed FFI pointers/`CStr`/`CVoid`, no `0`/`-1` sentinels, nominal `type` + `@ffi.repr` enums, strict OOP/RAII/`@linear` with zero `S020`/`S046`, `USize`/`ISize` + `D-80` refinements + `c"..."` + `T.type.*`, idiomatic expressions with zero deprecated syntax, formal-first contracts, and module layering / `H10` firewall / clean tree). Any `FAIL` blocks push/merge until fixed.

When benchmarking execution/dev-loop latency, use `python3 scripts/bench_dev_loop.py` on a freshly built release binary (`cargo build --release -p taut-cli`).
