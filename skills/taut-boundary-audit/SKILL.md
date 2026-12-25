# Taut Boundary Audit & Three-Surface Receipt Skill (`taut-boundary-audit`)

Use this guide when auditing AI-authored or contributor PRs using Taut v0.8.0's **Three-Surface Bounded Human Review** workflow (`docs/THREAT_MODEL.md`).

## Three-Surface Review Protocol
Instead of manually re-auditing complex proof or implementation bodies, inspect strictly three machine-sealed surfaces:
1. **Specification & Spec-Cone Surface (`spec_sha256` + `spec_cone_sha256`)**:
   - Captures direct signatures/contracts (`requires`/`ensures`/`where`) plus the full transitive closure of every helper `fn`, `const`, `type`, `record`, and `enum` referenced by those contracts.
   - Lock specifications against silent weakening with `--write-spec-lock <lock>` / `--lock-specs <lock>`.
2. **Assumptions & TCB Surface (`assumptions` + `taint_reasons`)**:
   - Surfaces every direct and transitively reachable `unsafe` block/fn, `extern "C"`, `@ffi.c_src`, `@verify.opaque`, and Z3 fallback count.
   - Sealed by SHA-256; tampered receipts fail `tautc verify-receipt --strict-coverage <receipt.json>`.
3. **Proof Coverage & Adequacy Surface (`--proof-coverage` + `--spec-mutate`)**:
   - Certifies `FullCertified` (0 `NeedsProofOrSpec`, non-vacuous `> 0` fns) vs opt-out `PartialCoverage`/`Unproved`, plus mutation kill scores proving specs are non-vacuous.

## Turnkey v0.8.0 Audit Pipeline
```bash
# 1. Lock baseline specifications before edits
tautc check --write-spec-lock specs.lock.json main.taut

# 2. After edits: verify spec lock + emit sealed 3-surface receipt + mutation adequacy
tautc check --lock-specs specs.lock.json main.taut
tautc check --three-surface-receipt --spec-receipt after.receipt.json main.taut
tautc check --spec-mutate main.taut

# 3. Independently audit sealed receipt, pins, and 3-solver Lean 4 proof bundle
tautc verify-receipt --strict-coverage after.receipt.json
tautc check --export-lean4 lean_out/ main.taut
tautc verify-proofs lean_out/ --solver kernel
tautc verify-proofs lean_out/ --solver taut-lean
tautc verify-proofs --pins proofs/pins.txt --root .
```

## Capability-Gate Boundary Example (`D-72`, CI-Verified)
```taut
import std.verify

@verify.gate
pub pure fn auth_check(token_id Int) Bool {
    token_id > 0
}

@verify.requires_gate(auth_check)
pub pure fn privileged_op(token_id Int) Int
    requires token_id > 0
    ensures result == token_id
{
    token_id
}

pub pure fn audited_entry(token_id Int) Option[Int] {
    if auth_check(token_id) && token_id > 0 {
        Some(privileged_op(token_id))
    } else {
        None
    }
}
```
