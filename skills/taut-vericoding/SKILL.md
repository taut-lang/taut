# Taut Vericoding & Formal Proofs Skill (`taut-vericoding`)

Use this guide when authoring refinements, contracts, bitfield proofs, loop invariants, or debugging verification diagnostics (`E04xx` / `V1xxx`).

## Proof Tiers (L0 -> L1 -> L2 -> L3)
1. **L0Fast (`<1ms`, zero Z3, zero-dep kernel certified)**:
   - Interval, congruence, octagon/difference bounds, known-bits bitfield domain (`(must_ones, possible_ones)`), IEEE-754 affine float intervals, and counting-loop `len(xs) == n` / push-only monotonic `len(xs) >= l0`.
   - Prefer L0-friendly refinements (`x Int where self >= 0 && self < 32`) so bounds/overflow checks and bitfield pack/unpack `ensures` discharge in L0Fast with 0 Z3 calls.
   - Multi-statement hygienic `quote expr` macros and `if`/`match` opcode bases penetrate `L0Fast` `BitPackSpec` automatically.
2. **L1 SMT (Z3/cvc5, deterministic `rlimit`, Fail-Closed)**:
   - Discharges nonlinear arithmetic, cross-field invariants, `requires`/`ensures`/`old()`, and `evolve` migration lenses.
   - Export offline-checkable certificates with `taut check --emit-proofs <dir>` and audit with `taut verify-proofs <dir> --solver kernel|alethe|z3|cvc5|lean4`.
3. **L2 Ghost & Model Checking (0-byte runtime erasure)**:
   - `ghost pure fn`, `ghost linear record`, `GhostSeq`/`GhostMap`/`GhostSet`/`GhostMultiset`, `assert P by { ... }`, scoped `reveal(fn_name)`, `@verify.opaque`, `@verify.lemma`, and `@verify.model_check` (`taut modelcheck`).
   - Ghost data may never influence runtime control flow or outputs (`E0703`).
4. **L3 Dependent Proofs (`import std.proof`)**:
   - `proof fn`, `proof { ... }`, `by { ... }` LCF tactics re-checked by zero-Z3 `dep_kernel`, plus Iris-style concurrent separation logic (`E0754`–`E0758`).

## High-Leverage Patterns
- **Keep hot paths zero-check**: annotate performance-critical functions with `@verify.checkfree` to fail closed if any bounds/overflow/div check remains unproved.
- **Loop proofs**: write explicit `invariant` and `decreases` clauses when proving complex postconditions; simple counting push loops (`while i < n { xs.push(...); i += 1 }`) infer `len(xs) == n` automatically.
- **Never weaken specs to silence an error**: if verification fails, inspect the concrete counterexample (`--emit-repro-test <file>`) and strengthen the implementation or loop invariant rather than weakening `ensures` or adding `unsafe`.
