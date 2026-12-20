# FTDD — Formal + Test Driven Development & Formal Engineering Standard

> **Normative Scope**: Mandatory engineering workflow for `taut` and all `taut-lang/*` ecosystem repositories (`kova`, `carve`, `pivot`, `keel`, `taut-lean`, `gantry`, `wasmvm`, `taut-kit`). Automatically linked from [`AGENTS.md`](../AGENTS.md).

---

## 1. FTDD — Formal + Test Driven Development (Mandatory 4-Step Loop)

Plain TDD catches only the inputs a human remembered to test. Every non-trivial feature, compiler pass, runtime invariant, and bug fix across the Taut ecosystem MUST follow the **4-step FTDD (形式化+测试驱动开发) loop**:

1. **Step 1 — Red Formal (Fail Formally First)**:
   - Before writing a fix or feature implementation, encode the defect or new invariant as a **failing formal artifact**:
     - a Lean 4.36.0 theorem or counterexample model (`0 sorry`, standard axioms only),
     - a Z3/SMT or Pure-Taut L0/Farkas/BV refutation (`E0410`–`E0414`),
     - a Taut `requires` / `ensures` / `where` contract, `@linear` typestate, or `@verify.unique_result` / `--audit-specs` gate,
     - a `@comptime.check` ABI layout / size / offset assertion, or
     - a compiler-enforced exhaustiveness / static hygiene invariant (`E0301`, `H1`–`H22`).
   - Confirm the formal obligation **FAILS** on the unpatched / unimplemented code (fail-closed, non-vacuous).
2. **Step 2 — Green Formal (Fix Architecture Until Proved)**:
   - Fix the underlying design, type model, or implementation — NEVER weaken a contract, add `sorry`/`admit`/`axiom`, or inject a fail-open fallback — until the formal obligation **PASSES** cleanly (`0 sorry`, standard/zero axioms, fail-closed).
3. **Step 3 — Executable Regression (Lock Runtime & Parity)**:
   - Lock runtime behavior with unit tests, negative controls, and multi-backend differential parity tests (`--backend=jit` / `aot` / `mir` / Kova native / Wasm32), asserting `live=0` Perceus memory hygiene and bit-exact determinism where applicable.
4. **Step 4 — Formal Reflection (3-Question Root-Cause Protocol)**:
   - For every bug or review finding that slipped past prior checks, record the answers to **3 mandatory questions** in `docs/decision-log.md` / PR notes:
     1. *Why did existing formal layers miss this?* (missing specification, stringly-typed AST model, uncertified heuristic/glue layer, or missing language/verifier capability?)
     2. *What invariant class prevents the ENTIRE bug family by construction?* (single invalidation choke-point, SSA `ValueId`, exhaustive enum dispatch, cross-unit ABI `@comptime.check`, non-vacuous receipt schema?)
     3. *What capability gap should be promoted into [`docs/roadmap-tracker.md`](roadmap-tracker.md)?*

---

## 2. Ergonomic 3-Tier Compiler Exhaustiveness Standard (`H22` / `S049`)

Globally banning `_ =>` hurts everyday programming ergonomics (small predicates and safe optimization matchers should not copy-paste 50 enum arms). Conversely, unguarded `_ =>` catch-alls on closed compiler AST/IR/type enums silently hide missing cases whenever a new variant is added. Taut resolves this tension with a **3-tier ergonomic standard**:

### Tier 1 — Centralized Total Classification Methods + Shared Walkers + `S011`
- Put **total exhaustive classification methods (0 `_ =>`)** directly on closed compiler enums (`impl ExprKind`, `impl StmtKind`, `impl TyKind`, `impl BinOpKind`, `impl MirOpKind` — e.g. `is_cow_mutating()`, `is_pure_literal()`, `is_erased_spec()`, `is_int_scalar()`, `may_trap_checked_arith()`). Adding a new variant requires updating **ONE** canonical exhaustive `match` per property instead of duplicating 40 arms across 15 files.
- Share canonical AST/IR child walkers for pure traversal passes rather than writing ad-hoc `if en.kind.tag() == ...` chains.
- For simple 1–3 variant membership checks in callers, use Taut's built-in `x.match(A | B | C)` (`S011`) — one line, zero `_ =>` boilerplate.

### Tier 2 — Core SSA-MIR Desugaring for Soundness & Verification Passes
- Desugar surface-language syntactic sugar (`if`-expressions, shadowing, `defer`, `inout` field paths, `match` guards) into a compact, statically typed **SSA-MIR** with numeric `ValueId`s before verification and optimization passes.
- SSA `ValueId`s eliminate string-table aliasing, variable-shadowing bugs, and forgotten invalidation tables **by construction** (Next-Wave Pure-Taut SSA-MIR Verification Migration).

### Tier 3 — Scoped Enforcement (`H22` / `@deny(wildcard_match)`) & Fail-Closed Return Polarity
- **Scoped enforcement, NOT a global ban**: Ordinary application code may freely use `_ =>` (and open primitive `Int`/`UInt8`/`Text` matches always allow `_ =>`).
- **Soundness-critical compiler dispatchers (`H22:compiler-enum-exhaustiveness`)**:
  - `scripts/audit_hygiene.py` (`H22`) checks production `.taut` files in `packages/taut-compiler/{verify,mir}/` (excluding `*_test.taut`).
  - Soundness-critical dispatchers (`effects.taut`, `frame.taut`, `fn_summary*.taut`, `types.taut`, `l0_eval_*.taut`, `l0_linear.taut`, `mir_ir.taut`, `mir_verify.taut`, `perceus_rc.taut`, `kbc_emit.taut`, `lower*.taut`) MUST maintain **strictly 0 `_ =>`** on closed compiler enums (no `@allow` escape hatches permitted).
  - Non-critical `verify/`/`mir/` helpers may use `_ =>` on closed compiler enums ONLY with an explicit `// @allow(wildcard_match: <reason>)` comment justifying a provably fail-closed fallback (`Interval.top()` / `ClauseStatus.Unsupported`) or fail-safe optimization no-op.
  - Downstream compiler repos (`kova`, `carve`, `gantry`) adopt the same scoped rule via `S049` in `taut-kit/tools/lint_style`.
- **Fail-closed return polarity**: Design analysis return types so any default/fallback MUST represent the conservative top (`Unknown` / `MayMutateAll` / `Interval.top()` / `ClauseStatus.Unsupported`) and can NEVER forge a safety certificate.

---

## 3. Unified 5-Dimension Benchmark Gate (`D-84`) & Codex CLI Formal Review Protocol

### 5-Dimension Performance & Footprint Gate (`D-84`)
Every compiler, runtime, and domain flagship benchmark MUST measure and publish all **5 dimensions** alongside exact parity & git commit SHAs (never hand-picked single metrics):
1. **Cold compile time + peak RSS** (clean cache, full build).
2. **Warm compile time + peak RSS** (cached artifacts/deps).
3. **Incremental 1-line edit compile time + peak RSS** (realistic dev loop).
4. **Runtime execution performance + exact output parity** (matched workload, verified checksum/equivalence against baseline).
5. **Stripped binary / artifact size + runtime peak RSS** (`strip`ped native/Wasm artifact and live RSS).

### Mandatory Codex CLI Formal Review Protocol
- **Per-PR incremental formal review**: Every PR touching Taut's verifier, kernel, lowering, runtime, or ecosystem formal proofs MUST undergo an independent Codex CLI incremental formal review (`git diff origin/main`) checking fail-closed soundness, anti-escape invariants, negative controls, and Lean 4 axiom hygiene before merge.
- **Per-milestone full soundness audit**: Major cutover gates (`C1`–`C3`, `D-82` slices, kernel upgrades) undergo a full multi-file soundness audit with zero unresolved P0/P1 findings.

---

## 4. Formal Anti-Escape & Metaprogramming Quality Bar

1. **Single unified `L0Env` invalidation choke-point**: Every variable/field mutation or shadowing invalidation MUST flow through a single canonical scrubber (`L0Env.invalidate_var` / `clear_facts_for_key`) atomically clearing ALL fact tables (`bindings`, `len_map`, `lt_len`, `le_len`, `eq_len`, `sym_lin`, `rel_le`, `ne_consts`, `finite_vars`) — never ad-hoc per-table manual deletions.
2. **Non-vacuous proof receipts & spec audits**: `0/0` obligations or empty receipt bundles MUST NEVER silently report `Covered`/`Verified`; `taut-kernel` and `--audit-specs` enforce strict non-vacuity and exact SHA-256 source/theorem binding.
3. **Cross-unit ABI invariants**: Layout-sensitive FFI, runtime, and kernel structs MUST assert exact sizes, alignments, and field offsets via `@comptime.check` and `T.type.{size, align, offset_of(field)}` (`D-76`) instead of magic byte offsets.
4. **Comptime-vs-runtime parity & AST metaprogramming**: Comptime evaluators MUST match runtime semantics on `inout self` receivers and `simd_*` operations; new `@derive_impl` and macro generators MUST emit typed AST `quote items` rather than string-concatenated `buf_push_str` codegen.
5. **File modularity ceiling**: Production Pure-Taut compiler/verifier modules in `packages/taut-compiler/verify/` MUST stay `<= 1,450 LOC` to keep formal reasoning, incremental review, and Gate C1 self-hosting crisp and auditable.
6. **Total `crates/` Hard Lock (`D-79` / `H23:crates-hard-lock`)**: ZERO Rust edits under `crates/` in agent PRs (enforced by `H23` in `scripts/audit_hygiene.py`; break-glass requires explicit human `TAUT_ALLOW_STAGE0_UNLOCK=1`). Every compiler, verifier, proof-receipt, comptime/metaprogramming, enum-tag, and backend fix MUST land exclusively in Pure Taut (`packages/taut-compiler/`, `packages/taut-kernel/`, `std/`, `kova`, `taut-lean`, `taut-kit`), advancing cutover gates `C1 -> C2 -> C3`.
