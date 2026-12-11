# Taut Boundary Audit & Verification Receipt Skill (`taut-boundary-audit`)

Use this guide when reviewing AI-authored or contributor PRs using Taut's **Bounded Two-Surface Human Review** workflow (`docs/THREAT_MODEL.md`).

## Two-Surface Review Protocol
Instead of line-by-line manual review of complex implementations or proof bodies, audit strictly two machine-bounded surfaces:
1. **Specification Surface (`spec_surface` + `spec_cone_sha256`)**:
   - Every function/method/refined-type/invariant-record gets:
     - `spec_sha256`: canonical span-free hash of its direct signature and contracts (`requires`/`ensures`/`where`).
     - `spec_cone_sha256`: canonical hash of the **full transitive closure** of every helper `fn` (including body), `const`, `type`, `record`, and `enum` referenced by those contracts.
   - Pure implementation edits or reformatting never change `spec_cone_sha256`.
   - **Indirect specification tampering** (mutating an upstream helper predicate without touching the caller) immediately flips `spec_cone_sha256` and is flagged as `INDIRECT SPEC CHANGE`.
2. **Assumptions & TCB Receipt (`assumptions` + `taint_reasons`)**:
   - Surfaces every direct and **transitively reachable** `unsafe_block`, `unsafe_fn`, `extern_ffi`, `unverified_c_src` (`@ffi.c_src`), `opaque_spec` (`@verify.opaque`), and L1 SMT count (`z3_smt_obligations`).
   - Every receipt is sealed with `receipt_sha256`; any JSON tampering fails `taut receipt inspect --verify`.

## End-to-End Turnkey Vericoding Audit Pipeline
```sh
# 1. Capture baseline receipt before AI/PR edits
taut check main.taut --strict-overflow --mir-verify --receipt-out before.receipt.json

# 2. Re-check after edits, emit offline certificates & Lean 4 export
taut check main.taut --strict-overflow --mir-verify \
  --receipt-out after.receipt.json \
  --emit-proofs proofs_out/ \
  --export-lean4 lean_out/

# 3. Verify receipt integrity + bounded two-surface diff (fails closed on spec/assumption drift!)
taut receipt inspect after.receipt.json --verify
taut receipt diff before.receipt.json after.receipt.json --fail-on-spec-or-assumption-change

# 4. Independently audit L0 kernel, Alethe 2.0 (cvc5), Z3, and Lean 4 proofs
taut verify-proofs proofs_out/ --solver all
taut verify-proofs lean_out/ --solver lean4

# 5. Build with Translation Validation enabled (MIR <-> LLVM IR SMT equivalence check)
taut build main.taut --opt O2 --validate-lowering
```

## Review Decision Rules
- **`[BOUNDED-REVIEW-CLEAN]`**: `verdict` is untainted pass, 0 direct spec changes, 0 indirect spec-cone changes, 0 assumption changes -> implementation/proof body changes are machine-checked and safe to skip manual proof review.
- **`[REVIEW REQUIRED]`**: audit ONLY the flagged `direct_spec_changes`, `indirect_spec_changes`, `added_assumptions`, or `added_taints`.
- **Fail-Closed CI Guard**: reject PRs where `--fail-on-spec-or-assumption-change` exits non-zero unless a human reviewer explicitly signs off on the spec/assumption delta.
