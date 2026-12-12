# `packages/taut-evolve`

100% pure-Taut, zero-Rust, zero-C standalone package for **schema evolution compatibility checking**, **multi-version migration chains & Expand-Backfill-Contract SQL planning**, **tamper-evident SHA-256 evolution ledgers**, **formally verified bidirectional lenses**, and **exhaustive model-checked rolling-upgrade & dual-write backfill protocols**.

## Modules

- [`schema.taut`](schema.taut) — Versioned schema descriptors (`FieldType`, `FieldDef`, `SchemaVersion`, `CompatMode`, `CompatReport`, `CompatViolation`) with canonical OOP methods and L0/Z3-proved compatibility laws (widening partial order, `Full == Backward && Forward`, tag preservation, violation count consistency).
- [`lens.taut`](lens.taut) — Versioned bidirectional lenses (`AccountV2Lens`, `AccountV3Lens`, `ComposedAccountLens`, plus general `Coord3 <-> Coord2 <-> Int` lenses) with statically proved `GetPut`, `PutGet`, `PutPut`, archive-backed lossless re-upgrade, and composition preservation theorems (`0` `sorry`).
- [`plan.taut`](plan.taut) — Multi-version migration chain auditing (`MigrationChain`, `ChainAuditReport`, 3-step widening transitivity & 2-hop `Full` identity theorems), `SchemaDiff`, 3-phase Expand-Backfill-Contract SQL `MigrationPlan`, tamper-evident SHA-256 `EvolutionLedger`, and RFC-8259 JSON serialization (`std.encoding.json`).
- [`upgrade.taut`](upgrade.taut) — Two exhaustively model-checked distributed protocols (**8 `@verify.model_check` cases total**, all `deadlock_free = true`):
  1. `ClusterUpgradeState`: 3-node heterogeneous (`v1` + `v2`) rolling upgrade with in-flight wire packets, dual-read draining, atomic cutover, weak-fair liveness, and 3 paired fault negative controls.
  2. `BackfillUpgradeState`: Expand -> Dual-Write -> Backfill -> Canary V2 Read (with safe rollback to V1) -> Contract, plus 2 paired fault negative controls catching early contract data loss & stale canary V2 reads.
- [`cli.taut`](cli.taut) — Pure CLI controller (`EvolveCli.run_args`) supporting `check`, `diff`, `plan`, `verify-upgrade`, `--mode backward|forward|full`, `--json`, and `--help`.
- [`evolve_test.taut`](evolve_test.taut) — Positive and negative unit/property tests covering all modules.

## Verification & Testing

```bash
taut fmt --check packages/taut-evolve
taut check packages/taut-evolve
taut check --mir-verify packages/taut-evolve
taut modelcheck packages/taut-evolve
taut test packages/taut-evolve --backend aot
taut test packages/taut-evolve --backend kova
```
