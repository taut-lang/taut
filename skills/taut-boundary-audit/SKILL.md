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
   - Surfaces every direct and **transitively reachable** `unsafe_block`, `unsafe_fn`, `extern_ffi`, `unverified_c_src` (`@ffi.c_src`), `opaque_spec` (`@verify.opaque`), and L1 Z3 count (`z3_smt_obligations`).
   - Every receipt is sealed with `receipt_sha256`; any JSON tampering fails `taut receipt inspect --verify`.

## Commands
```sh
# 1. Emit SHA-256-sealed verification receipts before & after a change
taut check main.taut --receipt-out before.receipt.json
taut check main.taut --receipt-out after.receipt.json

# 2. Verify receipt integrity and inspect assumptions
taut receipt inspect after.receipt.json --verify

# 3. Bounded review diff (exits non-zero if any spec cone or assumption changed!)
taut receipt diff before.receipt.json after.receipt.json --fail-on-spec-or-assumption-change
```

## Review Decision Rules
- **`[BOUNDED-REVIEW-CLEAN]`**: `verdict` is untainted pass, 0 direct spec changes, 0 indirect spec-cone changes, 0 assumption changes -> implementation/proof body changes are machine-checked and safe to skip manual proof review.
- **`[REVIEW REQUIRED]`**: audit ONLY the flagged `direct_spec_changes`, `indirect_spec_changes`, `added_assumptions`, or `added_taints`.
