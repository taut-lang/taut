# `packages/taut-evolve`

100% pure-Taut, zero-Rust, zero-C standalone package for **schema evolution compatibility checking**, **formally verified bidirectional lenses**, and **exhaustive model-checked mixed-version rolling upgrades**.

## Modules

- [`schema.taut`](schema.taut) — Versioned schema descriptors (`FieldType`, `FieldDef`, `SchemaVersion`, `CompatMode`, `CompatReport`, `CompatViolation`) with canonical OOP methods (`SchemaVersion.new`, `.with_field`, `.with_reserved_tag`, `.check_compat`) and L0/Z3-proved compatibility laws (widening reflexivity/antisymmetry/transitivity, `Full == Backward && Forward`, tag preservation, violation count consistency).
- [`lens.taut`](lens.taut) — Versioned bidirectional lenses (`AccountV2Lens`, `AccountV3Lens`, `ComposedAccountLens`, plus general `Coord3 <-> Coord2 <-> Int` lenses) with statically proved `GetPut`, `PutGet`, `PutPut`, archive-backed lossless re-upgrade, and composition preservation theorems (`0` `sorry`).
- [`upgrade.taut`](upgrade.taut) — 3-node heterogeneous (`v1` + `v2`) rolling-upgrade protocol (`ClusterUpgradeState`) exhaustively verified by `@verify.model_check` for wire readability, split-brain freedom, post-commit monotonicity, deadlock freedom (`deadlock_free = true`), weak-fair liveness, and paired fault negative controls.
- [`evolve_test.taut`](evolve_test.taut) — Positive and negative unit/property tests covering all three modules.

## Verification & Testing

```bash
taut fmt --check packages/taut-evolve
taut check --strict-overflow packages/taut-evolve
taut modelcheck packages/taut-evolve
taut test packages/taut-evolve --backend aot
taut test packages/taut-evolve --backend kova
```
