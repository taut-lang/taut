# `taut-math-proofs` — Standalone Mathematical Verification Library for Taut

A zero-compiler-complexity, standalone Taut package delivering reusable certified mathematics built entirely on Taut's existing verification stack (Layer-3 zero-Z3 De Bruijn proof kernel + Layer-1 inductive ghost lemmas + zero-overhead runtime erasure):

- **`peano_ring.taut`**: Layer-3 zero-Z3 De Bruijn kernel proofs for Peano arithmetic (`add_zero`, `add_succ`, `add_comm`, `add_assoc`, `mul_zero_left`) and intuitionistic propositional combinators (`imp_trans`, `and_assoc`, `curry`, `uncurry`). Exports with zero `sorry` to Lean 4 via `taut check --emit-lean4`.
- **`number_theory.taut`**: Euclidean division theorem, divisibility linear combinations (`d | a && d | b => d | (a*x + b*y)`), modular congruence arithmetic, parity/Pythagorean `sqrt(2)` descent step, and terminating Euclidean `gcd`.
- **`sequences_and_order.taut`**: Verified inductive closed forms — Gauss summation (`2 * sum_to(n) == n * (n + 1)`), sum of odd integers (`sum_odds(n) == n * n`), power-of-two exponential laws (`pow2(a + b) == pow2(a) * pow2(b)`, `pow2(n) > n`), triangle inequality, AM-GM, and 2D Cauchy-Schwarz.
- **`algebraic_structures.taut`**: Ring & polynomial identities (binomial square, difference of squares, cancellation) and verified exact rational arithmetic (`Rat { num, den } where den > 0`).
- **`proof_kernel_ref.taut`**: Self-hosted verified pure-Taut reference Proof Kernel (`FarkasUnsat` 1-var/2-var/multi-constraint bounds-eliminated checkers + soundness theorems, 8-bit unsigned BV no-wrap checker + soundness theorem, and RUP unit-propagation soundness & 2-clause conflict detector).

## Usage

```bash
taut check packages/taut-math-proofs/peano_ring.taut
taut test packages/taut-math-proofs/math_proofs_test.taut
```
