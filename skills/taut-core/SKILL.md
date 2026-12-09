# Taut Core Language Skill (`taut-core`)

Use this guide when writing or reviewing Taut (`0.5+`) programs, stdlib packages, or compiler/systems code.

## Core Syntax & Semantics
- **36 hard keywords only** (`import`, `as`, `pub`, `type`, `record`, `enum`, `interface`, `impl`, `fn`, `const`, `extern`, `union`, `pure`, `async`, `await`, `unsafe`, `inout`, `comptime`, `dyn`, `let`, `var`, `if`, `else`, `while`, `for`, `in`, `break`, `continue`, `match`, `return`, `defer`, `where`, `assert`, `mutate`, `true`, `false`).
- **Canonical forms**:
  - Infinite loop: `while true { ... }` (never `loop`).
  - Discard return value: `discard expr` (never `let _ = expr`).
  - Bitfields: C-style `: N` bit widths on `@ffi.repr(UInt8|UInt16|UInt32|UInt64)` or `@ffi.repr(C)` `record`.
  - Unit integer enums: `@ffi.repr(UInt8|...|Int64) pub enum Op { Add = 10, Sub, Mul = 20 }` — compact 1/2/4/8B POD, zero heap allocation, exhaustive `match` (LLVM `switch i64`), explicit `op as Int32` allowed, forging `x as Op` rejected (`E0205`).
- **MVS & Perceus RC**: Mutable Value Semantics eliminates shared mutable aliasing; mutate parameters explicitly with `inout`; `linear record` resources must be consumed exactly once on every path (`E0821`) and support `inout self` in-place methods before final consuming `seal(self)`.
- **Checked arithmetic**: All 8 integer widths trap deterministically on overflow, division by zero, `MIN / -1`, and invalid shifts unless statically proved safe. Use `.wrapping_*` / `.saturating_*` when wraparound is intentional.
- **OOP vs Procedural API norm**: Stateful types use `impl Type` (`Type.new(...)`, `val.method(...)`); stateless algorithms (`math.*`, `algo.*`, `crypto.*`) stay free functions; low-level intrinsics are restricted to `std/` (`H10`).
- **File-private scoping**: Non-`pub` `fn` and `const` declarations in multi-file packages are file-private; use `pub` or `pub(pkg)` to share across sibling files.

## Daily Workflow
- `taut check <file|pkg> [--tests] [--receipt-out receipt.json]` — Fail-Closed L0+L1 verification.
- `taut test [file|pkg] [--backend auto|jit|aot|mir]` — Run `@test` functions with per-test `live=0` Perceus leak checks (`@ffi.c_src` auto-routes to AOT under default `auto`).
- `taut fmt <path> [--check]` — Canonical formatter (wraps >120-col chains, match arms, and param/arg lists).
