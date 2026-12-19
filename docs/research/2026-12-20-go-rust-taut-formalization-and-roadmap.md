# Go vs Rust vs Taut Auto-Formalization Study — Code-Grounded Calibration & Action Plan (2026-12-20)

> **Baseline Commit**: `taut@4ddbd3cc` (`#421`), `kova@49d42e0` (`#60`), `gantry@d9cd587` (`#45`), `keel@c050c5b` (`#26`), `taut-lean@0d36356`.
> **Normative Codification**: [`docs/DECISIONS.md`](../DECISIONS.md) (`D-81`–`D-84`) & [`docs/roadmap-tracker.md`](../roadmap-tracker.md).

---

## 1. Executive Verdict

The comparative formalization study of **Go, Rust, and Taut** accurately identifies the structural separator behind automated formal verification:

1. **Mutable aliasing is the #1 divider**:
   - **Go** allows arbitrary pointer and slice backing-array aliasing (`writePair(&x, &x)` compiles and prints `2`), forcing verifiers (e.g., Gobra) to reconstruct non-nullness, disjointness, and separation-logic read/write permissions externally.
   - **Rust** eliminates overlapping `&mut` statically (`E0499`), enabling Verus/Creusot/Prusti/Flux/Aeneas, at the cost of explicit lifetime/borrow ergonomics plus special models for interior mutability and `unsafe`.
   - **Taut** combines Mutable Value Semantics (MVS) with static `inout` exclusivity (`E0501`) and native contracts/refinements/SMT/Lean integration — enabling **imperative authoring with functional mathematical reasoning**.
2. **MVS-to-RC/CoW refinement is a true P0 soundness anchor**:
   - Functional value reasoning over collections (`a = [1, 2, 3]; var b = a; b[0] = 100 => a[0] == 1`) is sound *only* if the compiler's Perceus RC, uniqueness analysis, CoW cloning, and in-place reuse strictly preserve logical value independence across all control-flow paths and backends.
3. **Grammar freeze (`D-78`) holds**:
   - Taut already possesses the surface mechanisms needed to express algebraic laws, container views, effects, refinements, contracts, and linear typestates. The highest leverage is closing cross-layer propagation gaps rather than adding surface keywords.
4. **Gantry semantic boundary**:
   - Gantry MUST preserve 100% Go shared-slice/map/pointer/goroutine/`defer`/`panic` observable semantics; internal escape/non-alias/permission inference is strictly semantics-preserving optimization and verification infrastructure.

---

## 2. Source-Verified Calibration Against `taut@4ddbd3cc`

Directly inspecting `crates/taut-verify/` and `packages/taut-compiler/` reveals that **four of the study's seven directions already have landed first slices**, shifting the real engineering bottleneck to **cross-layer propagation and Pure-Taut (`D-79`) convergence**:

| Study Priority & Topic | Verified State at `taut@4ddbd3cc` | Real Remaining Gaps |
| :--- | :--- | :--- |
| **P0 · Automatic Frame Inference (`Reads`/`Writes`)** | **Stage-0 `Writes` already exists**: [`crates/taut-verify/src/checker/modifies.rs`](../../crates/taut-verify/src/checker/modifies.rs) (`compute_program_fn_modifies` -> `ParamModifies::Fields`, including nested paths like `inner.pos`); [`contracts_post.rs`](../../crates/taut-verify/src/checker/contracts_post.rs) preserves unmodified fields' L0 bounds and injects SMT equalities `v.fld == old(v.fld)`; hashed into incremental caches ([`db_fn_index.rs`](../../crates/taut-verify/src/db_fn_index.rs), [`pkg_digest.rs`](../../crates/taut-verify/src/pkg_digest.rs)). | 1. **Pure-Taut `packages/taut-compiler/` has `0` frame inference yet** (`D-79` requires building the unified design in Pure-Taut, not expanding frozen `crates/`).<br>2. Not yet exported to Lean 4 (`lean_export`), `VerifiedHir`, or Kova IPA.<br>3. Tracks `Writes` only — missing `Reads` set needed for concurrency disjointness and read-only optimization.<br>4. Covers scalar and `ghost_view` fields; does not yet synthesize disjoint indexed-element framing (`arr[i]` vs `arr[j]`). |
| **P0 · MVS ↔ RC/CoW/In-Place Reuse Refinement** | MIR RC 9-invariant test suite (`#387`) and partial MIR→KIR translation validation (`#386`) landed. | **Largest true soundness gap**: lacks an end-to-end mechanized refinement theorem linking logical MVS independence to actual Perceus RC / CoW / in-place mutation lowering across branches and early exits. |
| **P0 · Standard Container `View`** | **Slice 2 landed (`#414`, `#420`)**: `List.push` connected to mathematical sequence append via top-level `ghost pure fn list_view` (including `if`/`else` branch-merge phi) with official Lean 4.36.0 replay. | Extend beyond `List.push` to `List.set`, `List.pop`, `List.slice`, and `Map` (using `Option[V]` to distinguish missing keys from present keys holding default values). |
| **P0 · Higher-Order Effect Propagation** | **Slice 3a landed (`#421`)**: `@mem.no_heap` and `@verify.checkfree` enforce fail-closed checking across direct calls, callbacks, and local function aliases (20/20 negative controls pass). | Complete Slice 3b: full polymorphic `[effect E]` propagation across `map`/`filter`/`fold` combinators in Pure-Taut. |
| **P1 · Typeclass Instance Laws** | **Slice 1 landed & sealed (`#417`, `#420`)**: general `@verify.law`, dependency-ordered concrete `impl` verification, fail-closed cycle detection, transitive invalidation, concrete override sealing (`E0504`/`E0505`), and zero-whitelist generic caller reuse. | Add `Ord`/`Eq` consistency (`cmp(x,y) == 0 <-> eq(x,y)`) and `Bounded` order-bound law. |
| **P1 · Auto-Invariant & Refinement Inference** | L0 IEEE-754 affine envelopes, loop conservation law synthesis, `D-80` generic `NonNegative[T]`/`Finite[T]`. | Improve refactoring invariance (extracting helper functions / reordering equivalent branches should preserve proofs automatically). |
| **P1 · Resource Identity & Concurrency Protocols** | `@linear` (`E0821`), `SqliteTx` connection ownership, Keel `RingClaimTicket` failure-path ticket conservation (`keel#22`), `@verify.model_check` DPOR (including Gantry Models 12 & 13 in `gantry#44`). | Unforgeable branded instance identity across close/reopen handle reuse; automatic bridge from production atomic operations to weak-memory models. |

---

## 3. Target Architecture for Unified `Reads/Writes` Frame Inference (Pure-Taut `D-82` Slice 4)

Rather than adding ad-hoc patches to frozen Stage-0 Rust `crates/`, Pure-Taut `packages/taut-compiler/` will compute one canonical `FnFrameSummary { reads, writes }` per function into `VerifiedHir` and feed **five downstream consumers** from the single source of truth:

```text
Pure-Taut FnFrameSummary { reads: Set<PlacePath>, writes: Set<PlacePath> }
   │
   ├── 1. L0 / L1-SMT Verifier  ──► automatic `v.f == old(v.f)` for all untouched fields
   ├── 2. Lean 4 / taut-lean    ──► automatic frame equations in exported stateful `inout` theorems
   ├── 3. Cross-Package Digest  ──► Truss-style caller proof reuse when callee body changes within same frame + contract
   ├── 4. Concurrency Checker   ──► automatic disjointness (`Writes(A) ∩ (Reads(B) ∪ Writes(B)) == ∅`)
   └── 5. Kova Backend / IPA    ──► precise `readonly`/`readnone`/non-alias metadata for hoisting & TV
```

---

## 4. Sequencing Without Disrupting Active Competitive Tracks

1. **Finish Current Round on All 6 Active Tracks First**:
   - `taut`: finish Gate C1 24-module PR `#422` (`packages/taut-compiler/` self-hosting).
   - `kova`: finish Track K4 (`-O3` NEON auto-vectorization, call-loop `OP_SYM_ADDR` hoisting, 0-nop/backedge coalescing, IPA hoisting).
   - `gantry` (Wave 7), `pivot` (Tier-2 JIT/SIMD recovery), `taut-lean` (`--strict` tactic parity), `llgo2` (5-dim benchmark & Kova-vs-LLVM-LTO optimization).
2. **Next-Round Direction Pivot**:
   - **Taut (Next Round after `#422`)**: Continue Pure-Taut Gate C1 -> full self-hosting while integrating `D-82` Slice 4 (`Reads/Writes` Frame Inference in `packages/taut-compiler/` + Lean 4 export) and Slice 5 (MVS-to-RC/CoW refinement proof).
   - **Kova (Next Round after Track K4)**: Close remaining `llgo2`-disassembly Kova gaps to beat `LLVM-LTO`, bind `D-81` provable-optimality witnesses (calling convention + AArch64/RV64 machine-code leaf proof), and consume `D-82` frame/refinement contracts.
