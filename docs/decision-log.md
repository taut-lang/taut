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
- **Wave C**: Implemented Layered Completeness Auditor v2 (`taut-completeness-matrix-v2`, 13 enums / 177 variants, 326 `BUILTIN_DECLS`, 289 `CORE_SYSCALLS`, 11 attr namespaces, 9 live `E01xx`–`E09xx` negative-control probes, 6 GPU backends, `db.rs` upstream invalidation matrix, `taut fmt` round-trip idempotence, `std/` module ledger, 100%-coverage 146/146 2-way MIR pairwise covering array in 37 functions + 10 mutual-exclusion controls, single-batch 4-way parity with Perceus `live_objects == 0` on both Cranelift JIT and LLVM AOT `-O2`, Post-`O2` TV, and `--deep` seeded metamorphic fuzzing — total CI wall-clock `< 2s`). Live 6-backend GPU auditing immediately caught and fixed an unbalanced-parenthesis cast bug (`((int)(x))` -> `int(x))`) in `taut-gpu`'s Vulkan SPIR-V GLSL emitter (`emit_spirv_glsl`), and live `CORE_SYSCALLS` auditing codified the exact C ABI contract for the 3 hidden-`is_rc` constructors (`mutex_new`, `chan_new`, `chan_bounded`) and 3 compiler-internal closure cell hooks (`__cell_new`, `__cell_get`, `__cell_set`).

