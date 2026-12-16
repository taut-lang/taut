# Taut Systems & Runtime Best Practices

This guide covers idiomatic patterns for writing **zero-overhead, memory-safe, formally verified compilers, runtimes, OS bindings, and FFI bridges** in Taut (parallel to [`docs/formal-verification-best-practices.md`](../formal-verification-best-practices.md)).

---

## 1. Choosing the Right Type Abstraction

Taut provides four zero-GC data-modeling tools. Pick the lightest one that enforces your invariant:

| Construct | Nominal Isolation | Runtime Representation | Typical Use Cases |
|---|---|---|---|
| **Refined alias** (`alias Reg5 = Int where self >= 0 && self <= 31`) | Transparent (`Reg5` interoperates with `Int`) | Identical to `Base` | Domain ranges, bit widths, validated indices shared across arithmetic helpers |
| **Nominal distinct type** (`pub type BlockId = Int32 where self >= 0`, `D-54`) | **Strict** (0 implicit conversions; `BlockId` != `Int32` != `VRegId`) | **Identical to `Base`** (0 bytes overhead, flat 4B `List[BlockId]`) | Compiler IR IDs, opaque FFI pointers (`PyObjPtr`, `GoMutexPtr`), units, aligned offsets |
| **Invariant record** (`record Ring { ... } where ...`) | Nominal composite | Flat POD or Perceus record | Multi-field state with conservation laws (`head <= cap`, `avail + reserved == total`) |
| **Linear record** (`@linear pub record MappedFile { ... }`) | Nominal + exact-once (`E0821`) | Flat POD / handle | OS descriptors, `mmap` regions, `ScratchArena`, `AllocScope`, W^X code memory |

---

## 2. Nominal Zero-Cost IDs & Typed Raw Pointers (`type`, `D-54`)

### 2.1 Preventing Index & Pointer Mixups with Zero Overhead

Never pass raw `Int32` IDs or untyped `MutPtr[UInt8]` handles across subsystem boundaries. Wrap them in nominal `type` declarations (distinct by default) with explicit `@derive(...)`:

```taut
@derive(Eq, Ord, Hash, Display)
pub type BlockId = Int32 where self >= -1

pub const NO_BLOCK BlockId = BlockId.from(-1)

@derive(Eq, Ord, Hash)
pub type ValidBlockId = Int32 where self >= 0

@derive(Eq)
pub type PyObjPtr = MutPtr[UInt8]

@derive(Eq)
pub type GoMutexPtr = MutPtr[UInt8]
```

Key guarantees:
- **Zero implicit inheritance**: passing `BlockId` where `Int32` is expected, comparing `PyObjPtr == GoMutexPtr`, or adding `BlockId + BlockId` without `@derive(Add)` is rejected at compile time.
- **Verified construction & refinement-preserving extraction**:
  - `ValidBlockId.from(i)` proves `i >= 0` statically via L0/L1 (`E0412` if unproved).
  - `bb.raw()` returns `Int32` **with `bb.raw() >= 0` preserved in L0/L1**, eliding bounds checks in `blocks[bb.raw()]`.
- **100% zero-cost runtime erasure**:
  - `List[BlockId]` packs into a contiguous **4 bytes/element** flat `Int32` buffer in Kova (`TAG_LIST_FLAT_I32`), with zero heap boxing.
  - Nominal `type` wrappers over scalars or `Ptr`/`MutPtr` work directly in `@static_global var` (`E0825`), `@ffi.export` / `extern "C"`, and `@mem.no_cow` (classified non-RC).
  - Exports cleanly to `--export-lean4` with `0 sorry`.

### 2.2 Phantom Generic IDs & Closed Refinement Arithmetic

Use phantom type parameters to keep arena indices for different IR tables strictly distinct without defining separate helper boilerplate:

```taut
@derive(Eq, Ord, Hash)
pub type Id[T] = Int32 where self >= 0

pub record ExprNode { op Int32 }
pub record StmtNode { kind Int32 }

// `Id[ExprNode]` and `Id[StmtNode]` are incompatible compile-time types
// yet both erase to bare 32-bit integers at runtime.
```

Opt into closed arithmetic with `@derive(Add)` / `@derive(Sub)` **only** when your `where` predicate is algebraically closed — Taut verifies `∀ a b. P(a) ∧ P(b) => P(a op b)` statically:

```taut
// PASS: `a >= 0 && a % 8 == 0` and `b >= 0 && b % 8 == 0` implies `(a + b) >= 0 && (a + b) % 8 == 0`
@derive(Eq, Ord, Hash, Add)
pub type Aligned8 = Int where self >= 0 && self % 8 == 0

// COMPILE ERROR (E0412): sum of two odd integers is even, not odd!
// @derive(Add)
// pub type Odd = Int where self % 2 == 1
```

---

## 3. Zero-Allocation `.rodata` Literals (`c"..."` and `b"..."`, `D-55`)

Use `c"..."` and `b"..."` whenever calling C/OS APIs, writing freestanding / `--no-runtime` / `@mem.no_heap` code, or checking wire signatures:

```taut
import std.mem
import std.verify

extern "C" fn getenv(name Ptr[UInt8]) Ptr[UInt8]

@mem.no_heap
pub fn has_goroot() Bool {
    unsafe {
        let val = getenv(c"GOROOT")
        !val.is_null()
    }
}

@mem.no_heap
@verify.checkfree
pub pure fn ping_first_byte() UInt8
    ensures result == 80
{
    let hdr mem.Span[UInt8] = b"PING"
    hdr[0] // Static `hdr.len == 4`: bounds check proved & elided in L0Fast
}
```

Rules to remember:
- **`c"..."`** has type `Ptr[UInt8]`, is NUL-terminated in `.rodata`, rejects interior `\0` at lex time, and is valid in `@static_global var` initializers and `extern "C"` calls with **zero heap allocation**.
- **`b"..."`** has type `Span[UInt8]`, allows arbitrary binary escapes (including `\0` and `\xNN`), exposes compile-time `.len` to L0/L1, and compiles to a zero-alloc `{ ptr, len }` view across MIR, Cranelift JIT, LLVM AOT, Kova AOT, and Wasm32.

---

## 4. Target-Accurate Layout Reflection (`T.type` / `x.type` & `comptime size_of`, `D-56` / `D-76`)

Never hardcode C struct sizes or field byte offsets by hand. Derive them once at compile time from `@ffi.repr(C)` declarations using zero-RTTI `T.type` / `x.type` (or legacy `comptime size_of[T]()` / `offset_of[T, field]()` / `align_of[T]()`):

```taut
import std.ffi

@derive(Eq)
pub type PyTypePtr = MutPtr[UInt8]

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
    ob_type   PyTypePtr
}

pub const SIZE_PY_HDR   Int = PyObjectHdr.type.size
pub const ALIGN_PY_HDR  Int = PyObjectHdr.type.align
pub const OFF_OB_REFCNT Int = PyObjectHdr.type.offset_of(ob_refcnt)
pub const OFF_OB_TYPE   Int = PyObjectHdr.type.offset_of(ob_type)

pub pure fn py_hdr_layout_valid(hdr PyObjectHdr) Bool
    ensures result == true
{
    OFF_OB_REFCNT == 0 && OFF_OB_TYPE == 8 && SIZE_PY_HDR == 16 && ALIGN_PY_HDR == 8 && hdr.type.size == 16
}
```

- Evaluates 100% at compile time (0 runtime bytes, 0 RTTI, never evaluates or consumes `@linear` operands, and rejects impure calls inside `expr.type.*` with `E0610`).
- Handles **LP64** (macOS/Linux 64-bit: `CLong = 8`, `Ptr = 8`), **Win64 LLP64** (Windows 64-bit: `CLong = 4`, `Ptr = 8`), and **32-bit** (`wasm32`/`riscv32`: `Ptr = 4`) accurately via `LayoutEngine::from_program_for_target`.
- Unwraps `@distinct` and generic aliases transparently, rejects unknown field names fail-closed (`E0206`), supports compile-time type equality in `comptime if` (`T.type == Float32`), and exports exact integer constants into `--export-lean4` (`TautSpec.lean`) so proofs referencing layout constants discharge automatically with `0 sorry`.

---

## 5. Zero-RC `Span[T]` / `MutSpan[T]` Views & Bounds-Check Elision

For parsers, bytecode decoders, and I/O buffers, prefer `Span[T]` / `MutSpan[T]` (`std.mem`) over allocating intermediate `Bytes` slices:

- `Span[T]` is a 16-byte non-RC value (`{ ptr, len }`) that passes `@mem.no_heap`, `@mem.no_cow`, and `@verify.checkfree`.
- Pair `File.read_into(inout buf)` / `TcpStream.read_into(inout buf)` with `Span.subspan(start, count)` to process packets and frames with zero per-message heap traffic.
- When indexing `Span[T]` inside hot loops, state `requires idx >= 0 && idx < span.len` (or loop `invariant 0 <= i && i <= span.len`) so L0Fast marks the access `proved_safe = true` and emits a direct unchecked pointer load.

---

## 6. MVS Performance: `@mem.no_cow`, `@mem.no_heap`, `@verify.checkfree`

Mutable Value Semantics (MVS) gives you value-level safety with in-place mutation whenever a container is uniquely owned (`rc == 1`). Lock hot paths with compile-time contracts so regressions cannot creep in silently:

1. **Nested `inout` projection (`D-49`)**: Pass `inout inst.memories[0].data` directly instead of copying out and reassigning; Taut's 4-step RMW lowering mutates uniquely owned nested fields/slots with **0 CoW clones**.
2. **`@mem.no_cow`**: Rejects aliased or borrowed-parameter CoW mutations statically (`E0704`) and installs a TLS trap guard against dynamic CoW clones. Diagnose unexpected clones in benchmarks with `TAUT_TRACE_COW=1` and `mem.cow_count()`.
3. **`@mem.no_heap`**: Statically forbids heap allocations across the entire call cone — ideal for interrupt handlers, JIT trampolines, runtime microkernels, and `--no-runtime` static libraries.
4. **`@verify.checkfree`**: Requires every bounds, overflow, and division check in the function to be statically discharged (0 runtime panic branches).
5. **Stack arrays & arenas (`D-51`)**:
   - Fixed scalar/POD arrays `[T; N]` live on the stack (zero `malloc`, zero RC).
   - Temporary bulk scratch memory belongs in `@linear pub record ScratchArena` or `with_bump_scope` (`std.mem`), never unbounded `List` churn.
   - Read-only cross-thread lookup tables belong in `std.sync.Frozen[T]` (immortal RC, zero atomic traffic on read).
6. **Module statics (`D-35`)**: Use `@static_global var` / `@thread_local var` strictly for scalar/pointer/`@distinct` primitives (`E0825`) accessed inside `unsafe` blocks, paired with verified `atomic_*_raw` memory orderings (`E0415`).
