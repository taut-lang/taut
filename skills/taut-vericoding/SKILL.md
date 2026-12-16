# Taut Vericoding & Formal Proofs Skill (`taut-vericoding`)

Use this guide when authoring refinements, contracts, bitfield proofs, loop invariants, Lean 4 proof exports, or debugging verification diagnostics (`E04xx` / `V1xxx`).

## Proof Tiers (L0 -> L1 -> L2 -> L3 + External Machine-Check)
1. **L0Fast (`<1ms`, zero Z3, zero-dep kernel certified)**:
   - Interval, congruence, octagon/difference bounds, known-bits bitfield domain (`(must_ones, possible_ones)`), N-field `pack_bits` invertibility, IEEE-754 affine float intervals, and counting-loop `len(xs) == n` / push-only monotonic `len(xs) >= l0`.
   - Prefer L0-friendly refinements (`x Int where self >= 0 && self < 32`) so bounds/overflow checks and bitfield pack/unpack `ensures` discharge in L0Fast with 0 Z3 calls.
   - Multi-statement hygienic `quote expr` macros, `if let`/`let ... else`, and `if`/`match` opcode bases penetrate `L0Fast` `BitPackSpec` automatically.
2. **L1 SMT (Z3 / live cvc5 Alethe 2.0, deterministic `rlimit`, Fail-Closed)**:
   - Discharges nonlinear arithmetic, cross-field invariants, `requires`/`ensures`/`old()`, and `evolve` migration lenses.
   - Use `@verify.checkfree` + `--mir-verify` for zero-trap M5 SSA MIR verification + zero silent overflow/cast assumptions.
   - Export offline-checkable certificates with `taut check --emit-proofs <dir>` and audit independently with `taut verify-proofs <dir> --solver kernel|alethe|z3|cvc5|lean4|all`.
3. **Production Lean 4 Compiler Export & Metatheory (`D-33`/`D-42`)**:
   - Export zero-`sorry` Lean 4 proof obligations directly from real Taut programs (including Hoare while-loop invariants and N-field `pack_bits`) via `taut check <file> --export-lean4 <dir>` and machine-check with `taut verify-proofs <dir> --solver lean4`.
   - Core Taut metatheory (`proofs/lean4/CoreTautSoundness.lean`) mechanizes 11 top-level theorems (0 `sorry`, 0 custom axioms): linear conservation, refinement soundness, ghost erasure, progress+preservation, `inout` framing, `StateMachine` inductive invariants + ghost bisimulation, and Biased-RC ownership + irreversible promotion + exact-once free.
4. **L2 Ghost & Model Checking (0-byte runtime erasure)**:
   - `ghost pure fn`, `ghost linear record`, `GhostSeq`/`GhostMap`/`GhostSet`/`GhostMultiset`, `assert P by { ... }`, scoped `reveal(fn_name)`, `@verify.opaque`, `@verify.lemma`, and `@verify.model_check` (`taut modelcheck`).
   - Ghost data may never influence runtime control flow or outputs (`E0703`).
5. **L3 Dependent Proofs (`import std.proof`)**:
   - `proof fn`, `proof { ... }`, `by { ... }` LCF tactics re-checked by zero-Z3 `dep_kernel`, plus Iris-style concurrent separation logic (`E0754`–`E0758`).

## High-Leverage Vericoding Patterns
- **Keep hot paths zero-check**: annotate performance-critical functions with `@verify.checkfree` (and `@mem.no_heap` for allocation-free kernels) to fail closed if any bounds/overflow/div check remains unproved.
- **Loop proofs**: write explicit `invariant` and `decreases` clauses when proving complex postconditions; simple counting push loops (`while i < n { xs.push(...); i += 1 }`) infer `len(xs) == n` automatically.
- **Reference corpus**: consult `benchmarks/verification/SCOREBOARD.md` (150 verified tasks across SV-COMP, VerifyThis, DafnyBench, VeriFast, and Prusti/Kani) for idiomatic loop invariants, ghost proofs, and termination measures.
- **Never weaken specs to silence an error**: inspect the concrete counterexample (`--emit-repro-test <file>`) and strengthen the implementation or loop invariant rather than weakening `ensures` or adding `unsafe`.
