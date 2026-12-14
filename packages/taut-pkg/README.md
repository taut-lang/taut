# `taut-pkg` — Pure-Taut Package Manager, Manifest, Lockfile & Verified DAG Resolver

100% Pure-Taut package management engine (`D-75` Stage 1, replacing `crates/taut-pkg` manifest/lockfile/SemVer/resolver layers). Built with `@distinct` nominal domain IDs, `@ffi.repr(UInt8)` tag enums, L0/Z3-proved SemVer ordering contracts, `--strict-overflow` (`0 E0412`), and Perceus `live=0`.

## Modules

- **`semver.taut`**: SemVer 2.0.0 parser, total-order comparator (with proved reflexivity, antisymmetry & transitivity lemmas), and range matcher (`^`, `~`, `>=`, `<=`, `>`, `<`, `=`, `*`, comma-AND).
- **`manifest.taut`**: Fail-closed `taut.toml` parser & serializer (`[package]`/`[module]`, `[toolchain]`, `[compat]`, `[workspace]`, `[features]`, `[dependencies]` path/git/rev/tag/branch/version).
- **`lockfile.taut`**: Fail-closed `taut.lock` parser/serializer and bit-exact SHA-256 package-tree content integrity verifier (`Lockfile.verify_integrity`, `Lockfile.verify_dir`).
- **`resolver.taut`**: Deterministic 3-color DFS dependency DAG & topological build-order resolver with fail-closed `E0111` cycle-path reporting, SemVer conflict checks, and workspace member validation.
- **`main.taut`**: Standalone CLI (`check-manifest`, `resolve`, `verify-lock`, `lock`, `tree`) via `std.os.args.argv()`.
- **`pkg_test.taut`**: Comprehensive positive & fail-closed negative test suite verified on LLVM AOT (`live=0`) and Kova.

## Usage

```bash
taut run packages/taut-pkg/main.taut -- check-manifest --dir packages/taut-evolve --json
taut run packages/taut-pkg/main.taut -- resolve --dir . --json
taut run packages/taut-pkg/main.taut -- verify-lock --dir my-app --json
taut run packages/taut-pkg/main.taut -- tree --dir my-app
```
