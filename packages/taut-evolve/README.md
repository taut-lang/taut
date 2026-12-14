# `taut-evolve` — Pure-Taut Schema Evolution, Verified Lenses, Lockfile & Expand-Contract SQL Engine

A **100% pure-Taut** (`D-75` Stage 1, replacing `crates/taut-evolve`), self-contained monorepo subpackage under `packages/taut-evolve/` that verifies schema evolution safety, bidirectional migration lenses, `.evolve.lock` hash chains, 3-phase Expand-Backfill-Contract SQL migrations, and mixed-version rolling-upgrade protocols using Taut's own formal verification stack (`requires`/`ensures` L0/Z3, `@verify.model_check`, `--strict-overflow`, and Perceus `live=0`).

## Modules

- **`evolve_model.taut`**: Multi-entity `ProgramSchema` IR with `@distinct` nominal IDs (`EntityIdx`, `EnumSchemaIdx`, `FieldTag`, `SchemaRev`, `LockSeq`), `@ffi.repr(UInt8)` tag enums (`CompatVerdictKind`, `EvolutionIssueKind`, `EvolveMainCmd`), fail-closed `ProgramSchema.from_json` / `.to_json` / `.receipt_sha256`.
- **`evolve_engine.taut`**: Multi-entity, enum, range-constraint (with concrete counterexamples), bidirectional lens, and rolling-upgrade capability compatibility verifier (`ProgramSchema.check_evolution`).
- **`evolve_lock.taut`**: Tamper-evident `.evolve.lock` SHA-256 hash-chained ledger (`EvolutionLockFile.from_json`, `.append`, `.verify_integrity`, `.append_file`) matching `crates/taut-evolve::append_evolution_lock`.
- **`evolve_sql.taut`**: Deterministic 3-phase Expand-Backfill-Contract SQL DDL emitter (`ProgramSchema.emit_expand_contract_sql`).
- **`schema.taut`**, **`lens.taut`**, **`upgrade.taut`**, **`plan.taut`**, **`cli.taut`**: Single-entity compatibility algebra, formally verified bidirectional lenses, model-checked rolling-upgrade/backfill protocols, and multi-hop chain planner.
- **`main.taut`**: Standalone CLI entrypoint (`std.os.args.argv()`).
- **`evolve_test.taut`** & **`schema_evolve_test.taut`**: Comprehensive positive and fail-closed negative test suites verified on both LLVM AOT (`live=0`) and Kova.

## Standalone CLI Usage

```bash
taut run packages/taut-evolve/main.taut -- \
  check --v1 v1.schema.json --v2 v2.schema.json \
  --mode backward --lock .evolve.lock --emit-migration migrate.sql --json

taut run packages/taut-evolve/main.taut -- verify-lock --lock .evolve.lock
taut run packages/taut-evolve/main.taut -- verify-upgrade --json
```

## Verification

```bash
taut check --strict-overflow packages/taut-evolve/main.taut
taut check --strict-overflow packages/taut-evolve/evolve_test.taut
taut check --strict-overflow packages/taut-evolve/schema_evolve_test.taut
taut test --backend aot packages/taut-evolve/evolve_test.taut
taut test --backend kova packages/taut-evolve/evolve_test.taut
taut test --backend aot packages/taut-evolve/schema_evolve_test.taut
taut test --backend kova packages/taut-evolve/schema_evolve_test.taut
```
