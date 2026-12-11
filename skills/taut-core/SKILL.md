# Taut Core Language Skill (`taut-core`)

Use this guide when writing or reviewing Taut (`0.6+`) programs, stdlib packages, or systems/compiler code.

## Core Syntax & Semantics
- **36 hard keywords only** (`import`, `as`, `pub`, `type`, `record`, `enum`, `interface`, `impl`, `fn`, `const`, `extern`, `union`, `pure`, `async`, `await`, `unsafe`, `inout`, `comptime`, `dyn`, `let`, `var`, `if`, `else`, `while`, `for`, `in`, `break`, `continue`, `match`, `return`, `defer`, `where`, `assert`, `mutate`, `true`, `false`).
- **Directory-as-Package (`D-26`)**:
  - Every directory is a single package (`import pkg.subpkg`, never file-level `import pkg.subpkg.file` -> `E0110`).
  - Sibling `.taut` files in the same directory share package-private symbols (`fn` / `const` / `record` / `enum`), while cross-package access requires `pub`.
- **Canonical forms**:
  - Infinite loop: `while true { ... }` (never `loop`).
  - Discard return value: `discard expr` (never `let _ = expr`).
  - Option/Result narrowing: `if let Some(x) = opt { ... }` and `let Ok(v) = res else { return Err(e) }` (narrowed facts propagate to L0Fast/L1).
  - Unit integer enums + derives (`D-27`): `@ffi.repr(UInt8|...|Int64) @derive(FromRepr, Name) pub enum Op { Add = 10, Sub, Mul = 20 }` — compact 1/2/4/8B POD, zero heap allocation, auto-generated `Op.from_int(n)` / `op.name()`, exhaustive `match` (LLVM `switch i64`), explicit `op as Int32` allowed, forging `x as Op` rejected (`E0205`).
  - Declarative bitfield packing (`D-27`): `pack_bits[UInt32](31..25: funct7, 24..20: rs2, ...)` — compile-time disjoint range check + automatic L0Fast `BitPackSpec` invertibility proof.
  - Bitfields: C-style `: N` bit widths on `@ffi.repr(UInt8|UInt16|UInt32|UInt64)` or `@ffi.repr(C)` `record`.
- **MVS & Perceus Biased-RC (`D-11`/`D-34`)**: Mutable Value Semantics eliminates shared mutable aliasing; mutate parameters explicitly with `inout`; `linear record` resources must be consumed exactly once on every path (`E0821`) and support `inout self` in-place methods before final consuming `seal(self)`.
- **Checked arithmetic**: All 8 integer widths trap deterministically on overflow, division by zero, `MIN / -1`, and invalid shifts unless statically proved safe. Use `.wrapping_*` / `.saturating_*` when wraparound is intentional.
- **Systems & Runtime Primitives (`D-35`/`D-37`/`D-40`)**:
  - Typed raw pointers `Ptr[T]` / `MutPtr[T]` (`Ptr.of`, `MutPtr.of`, `.read()`, `.write()`, `.read_volatile()`, `.write_volatile()`, `.add(n)`), zero-overhead C function-pointer dispatch `c_call_ptr(fn_ptr, ...)`, and Pure-Taut runtime attributes `@static_global`, `@thread_local`, `@target("darwin"|"linux"|"windows")`, `atomic_*_raw`.
  - Low-level `StdIntrinsic` calls remain firewalled to `std/` (`H10`).
- **OOP vs Procedural API norm**: Stateful types use `impl Type` (`Type.new(...)`, `val.method(...)`); stateless algorithms (`math.*`, `algo.*`, `crypto.*`) stay free functions.

## Daily Workflow
- `taut check <file|pkg> [--tests] [--strict-overflow] [--mir-verify] [--receipt-out receipt.json]` — Fail-Closed L0+L1 verification (plus M5 SSA MIR verification & SHA-256 verification receipts).
- `taut test [file|pkg] [--backend auto|jit|aot|mir|kova]` — Run `@test` functions with per-test `live=0` Perceus leak checks (`@ffi.c_src` auto-routes to AOT under default `auto`).
- `taut build <file|pkg> [--backend llvm|kova] [--opt O0|O2|O3] [--emit-kir <path>] [--validate-lowering]` — Compile native executables/objects/libraries (both LLVM and Kova backends link the shared verified 211+ Pure-Taut runtime).
- `taut fmt <path> [--check]` — Canonical formatter (wraps >120-col chains, match arms, and param/arg lists).
