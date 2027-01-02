# `taut-audit` — Non-TCB Pure-Taut Proof Receipt, Codec, Lean-Pkg & Spec-Mutate Auditor

Layer-1 sibling package built strictly on top of [`packages/taut-kernel/`](../taut-kernel/)
(zero reverse dependency from `taut-kernel -> taut-audit`, enforced by `arch_dag.txt` `H24`
and `H16:tcb-boundary`). Houses all non-TCB JSON parsing, SHA-256 sealing, dependent proof
preludes, CIC fragment runners, offline Lean package auditing, specification mutation, and
3D trust-report formatting while keeping `packages/taut-kernel/` a pure `<= 6,500 LOC`
mathematical TCB.

## Modules (`LOCKED_100`, `ffi_max=0`)

- **Receipt Engine**: `receipt.taut`, `receipt_types.taut`, `receipt_seal.taut`, `receipt_canon.taut`,
  `receipt_axioms.taut`, `receipt_dep_bind.taut`, `receipt_coverage.taut`, `receipt_surfaces.taut`
- **Dependent Proof Codecs, Preludes & CIC Fragment Runner**: `dep_std_prelude.taut`, `dep_codec.taut`,
  `dep_p1_prelude.taut`, `dep_p3_prelude.taut`, `dep_p3_parse.taut`, `dep_p3_exec.taut`, `fragment_v1.taut`
- **Offline Lean Package Auditor**: `lean_pkg_audit.taut`, `lean_pkg_receipt.taut`
- **Spec Mutation & 3D Trust Report**: `spec_mutate.taut`, `spec_mutate_funnel.taut`,
  `spec_mutate_score.taut`, `trust_report.taut`
- **Standalone Auditor CLI**: `main.taut` (`verify`, `verify-fragment`, `verify-lean-pkg`,
  `trust-report`, `spec-mutate-gen`, `spec-mutate-score`, `--self-test`)
- **Test Suites**: `audit_test.taut`, `dep_p3_test.taut`, `receipt_test.taut`,
  `spec_mutate_test.taut`, `spec_mutate_funnel_test.taut`
