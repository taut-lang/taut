# Taut Frozen Standard Library API & Contract Specifications (`D-70`)

This directory holds machine-enforced public API and formal contract snapshots
for Taut's standard library (`std/`), modeled on Go's `api/` compatibility gate
and extended with Liskov contract entailment verification via Z3 SMT.

## Layout

- `taut0.6.txt`: Pre-1.0 baseline snapshot of `std/` generated deterministically
  by `taut api dump --out api/taut0.6.txt`.
- `taut<X>.<Y>.txt`: Frozen cumulative API delta files added per minor release
  (`taut0.7.txt`, ..., `taut1.0.txt`, `taut1.1.txt`, ...). Also drives the
  per-package `taut = "X.Y"` stdlib API ceiling check (`E0236`).
- `next/<id>.txt`: Staged new public API additions for the upcoming release.
  Every non-comment line MUST include a trailing `#<pr-or-decision>` reference
  (enforced by `taut api check --require-next`).
- `except.txt`: Explicitly approved compatibility exceptions (e.g., pre-1.0
  Tier-2 module migrations or documented security fixes).

## Canonical Line Grammar

```text
pkg <mod>, record <Name> (opaque)
pkg <mod>, record <Name> { pub <f> <Ty>, ... } [where <P>]
pkg <mod>, enum <Name> [@ffi.repr(<Ty>)] { <Variant>(...), ... }
pkg <mod>, trait <Name>[...] { ... }
pkg <mod>, distinct type <Name> [@derive(...)] = <Base> [where <P>]
pkg <mod>, const <Name> <Ty>
pkg <mod>, fn <Name>[...](...) <Ret> [pure] [@mem.no_heap] [requires <P>] [ensures <Q>]
pkg <mod>, method (<Recv>) <Name>[...](...) <Ret> [pure] [@mem.no_heap] [requires <P>] [ensures <Q>]
```

## Verification Commands

```bash
# Re-generate a canonical snapshot from live `std/` AST:
taut api dump --out api/taut0.6.txt

# Verify live `std/` against frozen `api/` specs (including Z3 Liskov contract checks):
taut api check

# Strict PR gate requiring every new public symbol to be registered in `api/next/*.txt`:
taut api check --require-next
```
