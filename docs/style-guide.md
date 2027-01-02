# Taut Language & Ecosystem Style Guide

> **Canonical Engineering Standard for `std/`, `packages/`, `apps/`, and All `taut-lang` Ecosystem Repositories**
> Normatively aligned with [`docs/DECISIONS.md`](DECISIONS.md) (`D-01`–`D-80`), [`AGENTS.md`](../AGENTS.md) §3–§4, `taut fmt`, [`scripts/audit_hygiene.py`](../scripts/audit_hygiene.py) (`H1`–`H21`), and Pure-Taut [`taut-kit/tools/lint_style`](https://github.com/taut-lang/taut-kit/blob/main/tools/lint_style/main.taut) (`S001`–`S048`).
>
> Companion deep-dive guides: [`docs/formal-verification-best-practices.md`](formal-verification-best-practices.md) · [`docs/guides/systems-and-runtime-best-practices.md`](guides/systems-and-runtime-best-practices.md) · [`docs/THREAT_MODEL.md`](THREAT_MODEL.md)

---

## 1. Formatting, Layout & Naming Conventions

### 1.1 Automated Formatting (`taut fmt`)
- Always run `taut fmt` before committing. Every repository gates CI on `taut fmt --check`.
- **Canonical declaration modifier order (`D-67`)** — enforced idempotently by `taut fmt`:
  ```text
  @attrs... -> pub / pub(pkg) -> [extern "C"] -> [ghost | proof] -> [pure | async | comptime | unsafe] -> decl
  ```
- **Package layout (`D-26`)**: 1 directory = 1 package. Split cohesive large packages across sibling `.taut` files (`<= 1,000` LOC per file in `std/`, `D-77`) without adding artificial sub-packages or re-export shims.
- **Visibility defaults (`D-26`, `D-63`)**:
  - Default (no modifier): directory package-private (shared across sibling `.taut` and `*_test.taut` files).
  - `pub(pkg)`: visible across sibling packages under the same `taut.toml` manifest root (`E0105` externally).
  - `pub`: public API (in `std/`, frozen by `D-70` `api/taut*.txt`).

### 1.2 Naming Table

| Construct | Convention | Examples |
|---|---|---|
| Packages / directories / `.taut` files | `snake_case` | `std.os.vmem`, `kbc_emit.taut`, `perceus_core.taut` |
| `record`, `enum`, `union`, `trait`, nominal `type`, `alias` | `PascalCase` | `SocketFd`, `VirtAddr`, `ReflectKind`, `NonNegative[T]` |
| Enum variants | `PascalCase` | `Ok`, `None`, `ReflectKind.UnsafePtr`, `CoroPollStatus.Done` |
| Functions, methods, locals, fields, parameters | `snake_case` | `try_from`, `read_into`, `slot_off`, `is_open` |
| Type parameters | Single uppercase or short `PascalCase` | `T`, `E`, `K`, `V`, `effect E` |
| `const` items | `SCREAMING_SNAKE_CASE` | `RT_STATE_SIZE`, `NO_BLOCK`, `GGUF_MAGIC_LE` |
| Ghost / proof items | Standard casing + explicit `ghost` / `proof` modifier | `ghost pure fn spec_sum(...)`, `proof fn add_comm(...)` |
| Test files | `<module>_test.taut` in same directory | `vmem_test.taut` (accesses package-private items directly) |

### 1.3 Import Grouping & Cleanliness
- Prefer package-level imports (`import std.os.fs`, `import std.text`) and explicit selective imports (`import std.core.{Default, TryFrom}`).
- Never import individual files (`E0110`); use aliases (`import std.os.net as net`) only when disambiguating collisions.
- Keep `std/` Tier-0/Tier-1 minimal; place domain frameworks in `packages/*` (`D-69`). Never call `StdIntrinsic` builtins (`bytes_*`, `raw_*`, `sys_*`, `net_*`, `atomic_*`, `chan_*`, `mutex_*`, `buf_*`, `reactor_*`, `thread_*`, `ptr_*`) outside `std/` (`H10`).

---

## 2. OOP vs. Procedural API Design (`D-02`, `D-77`, `S020`, `S046`, `H13`)

One rule eliminates dual procedural + OOP APIs across the entire ecosystem:

| Category | Canonical Style | Examples |
|---|---|---|
| **Type-owned & stateful APIs** | **OOP (`impl Type`)** | `Bytes.with_capacity(64)`, `val.len()`, `map.get(k)`, `conn.close()` |
| **Constructors** | **Associated static methods on `Type`** | `Type.new(...)`, `Type.with_capacity(...)`, `Type.from(...)`, `Type.try_from(...)`, `Type.open(...)`, `Type.parse(...)`, `Type.zeroed(...)` |
| **In-place mutation** | **`inout self` methods** | `fn push(inout self, x T)`, `fn reset(inout self)`, `fn close(inout self)` |
| **Stateless pure algorithms** | **Free functions in module namespace** | `math.sin(x)`, `algo.sort(xs)`, `crypto.sha256(b)`, `base64.encode(b)` |
| **Cross-type generic entry points** | **Free functions** | `json.encode[T](v)`, `json.decode[T](s)`, `mem.swap(a, b)`, `mem.take(x)` |
| **Trait satisfaction across sibling files** | **Empty/partial `impl Trait for Type {}` (`D-76`)** | `impl Default for StyleLinter {}` fulfilled by inherent `StyleLinter.default()` |

### DO / DON'T

```taut
// DO: Canonical OOP constructors, instance methods, and automatic `where` restoration
pub record RateLimiter {
    limit    Int
    tokens   Int
    last_ns  Int
    where limit > 0 && tokens >= 0
}

impl RateLimiter {
    pub pure fn new(limit Int where self > 0) RateLimiter {
        RateLimiter { limit, tokens = limit, last_ns = 0 }
    }

    pub fn allow(inout self, now_ns Int) Bool {
        // Direct field mutation; `where` restoration is verified automatically (D-65)
        if self.tokens > 0 {
            self.tokens -= 1
            self.last_ns = now_ns
            return true
        }
        false
    }
}
```

```taut ignore
// DON'T: Procedural constructors, mirrors duplicating `impl` types (S020 / H13 Error),
// or new pre-OOP procedural records taking `Rec`/`inout Rec` as first arg (S046)!
pub fn rate_limiter_new(limit Int) RateLimiter { ... }                 // FORBIDDEN (S020)
pub fn rate_limiter_allow(inout rl RateLimiter, now Int) Bool { ... }  // FORBIDDEN (S020 / S046)
```

### Resource Handle Contract (`D-09`, `D-62`, `D-63`)
Every OS, network, file, or database handle record MUST:
1. Keep raw FDs/pointers **package-private** (no `pub` on raw handle fields — prevents external forgery via `E0235`).
2. Implement idempotent `impl ops.Drop for Handle` (guarded via `AtomicInt` or closed-state sentinel) OR declare `@linear pub record` when explicit consumption is required (`E0821`).
3. Expose `.is_open(self) Bool` and explicit `.close(inout self)` (or consuming `.close(self)` on `@linear` handles).

---

## 3. Pointers, FFI & Low-Level Memory Safety

### 3.1 The Memory-Representation Safety Hierarchy
Always reach for the **highest safe rung** on this ladder; drop lower ONLY at a verified FFI/hardware boundary:

1. **Safe owned/borrowed views (default)**: `List[T]`, `Bytes`, `Text`, `[T; N]` (zero-heap stack array, `D-51`), `Span[T]` / `MutSpan[T]` (zero-RC bounds-verified view), `std.ffi.with_bytes_slice` / `with_text_cstr` / `with_list_*_slice` (non-escaping lexical callbacks, `E0808`).
2. **Typed raw pointers**: `Ptr[T]` / `MutPtr[T]` when pointing to a known C/memory layout `T` (e.g., `Ptr[CTimeSpec]`, `MutPtr[Int32]`, `MutPtr[UInt8]` strictly for byte buffers like `read`/`write`/`getcwd`).
3. **Opaque C pointers**: `Ptr[CVoid]` / `MutPtr[CVoid]` for C `const void*` / `void*` (`malloc`, `free`, `memcpy`, `mmap`, `setsockopt`, `pthread_mutex_t*`) — wrapped immediately in a nominal handle `type` (`pub type FileStreamPtr = MutPtr[CVoid]`, `pub type PthreadHandle = Ptr[CVoid]`, `pub type WinHandle = MutPtr[CVoid]`).
4. **NUL-terminated C strings**: `CStr` for C `const char*` parameters (`open`, `stat`, `dlopen`, `dlsym`, `getenv`, `setenv`, `sqlite3_open`, `SSL_CTX_use_certificate_chain_file`) paired with zero-alloc `.rodata` `c"..."` literals (`D-55`).
5. **Nominal unsigned addresses**: `pub type VirtAddr = USize` / `pub type PhysAddr = USize` for hardware/MMIO/JIT/GC address arithmetic (never signed `Int`, which invites signed-overflow and negative-address ambiguity).
6. **Raw `USize` / `Volatile[T]`**: ONLY inside leaf hardware/MMIO/allocator internals (`std.mem.Volatile[T]`), wrapping immediately at ingress and unwrapping only at egress.

### 3.2 Hard FFI Rules (DO / DON'T)

```taut
// DO: Strong C-ABI types (`CStr`, `MutPtr[CVoid]`, `USize`, `ISize`, `CInt`, nominal handles)
@derive(Eq)
pub type FileStreamPtr = MutPtr[CVoid]

@derive(Eq)
pub type DlHandle = MutPtr[CVoid]

extern "C" fn malloc(size USize) MutPtr[CVoid]
extern "C" fn free(ptr MutPtr[CVoid])
extern "C" fn memcpy(dst MutPtr[CVoid], src Ptr[CVoid], n USize) MutPtr[CVoid]
extern "C" fn fopen(path CStr, mode CStr) FileStreamPtr
extern "C" fn fread(ptr MutPtr[CVoid], size USize, nmemb USize, stream FileStreamPtr) USize
extern "C" fn fclose(stream FileStreamPtr) CInt
extern "C" fn dlopen(path CStr, mode CInt) DlHandle
extern "C" fn readlink(path CStr, buf MutPtr[UInt8], bufsiz USize) ISize
```

```taut ignore
// DON'T: Bare `Int` for pointers/handles/sizes, or `Ptr[UInt8]` for `void*` / `char*`!
extern "C" fn malloc(size Int) MutPtr[UInt8]                         // WRONG: Int size, UInt8*
extern "C" fn fopen(path Ptr[UInt8], mode Ptr[UInt8]) MutPtr[UInt8]  // WRONG: use CStr & FileStreamPtr
extern "C" fn dlopen(path Ptr[UInt8], mode Int32) Int                // WRONG: bare Int handle!
extern "C" fn pthread_self() Int                                     // WRONG: use PthreadHandle!
```

- **Zero `0` / `-1` sentinels across Taut API boundaries**: Convert C `NULL` / `-1` immediately at the FFI adapter boundary into `Option[T]` or `Result[T, E]` (use `@layout.niche(-1i32)` or `@layout.niche(0u64)` for zero-overhead `Option` representation, `D-78`).
- **Zero hand-computed struct byte offsets (`D-56`, `D-76`)**: Use `T.type.size`, `T.type.align`, and `T.type.offset_of(field)` on `@ffi.repr(C)` records — never magic byte integers or deprecated `size_of[T]()`/`offset_of[T, field]()` (`W0455`).
- **Zero heap-allocated static C strings (`D-55`)**: Use `c"..."` (`Ptr[UInt8]` / `CStr` in `.rodata`) and `b"..."` (`Span[UInt8]` in `.rodata`) instead of converting `Text` literals at runtime.

```taut
// DO: Compile-time layout reflection + `.rodata` C strings
import std.ffi

@ffi.repr(C)
pub record PyObjectHdr {
    pub ob_tid        UInt64
    pub ob_ref_local  UInt32
    pub ob_mutex      UInt32
    pub ob_ref_shared Int64
    pub ob_type       Ptr[CVoid]
}

extern "C" fn fopen(path CStr, mode CStr) MutPtr[CVoid]

pub const PY_HDR_SIZE Int = PyObjectHdr.type.size
pub const OFF_OB_TYPE Int = PyObjectHdr.type.offset_of(ob_type)

pub fn open_hosts() MutPtr[CVoid] {
    unsafe { fopen(c"/etc/hosts", c"rb") }
}
```

---

## 4. Zero-Cost Nominal Typing (`type` vs. `alias`), `@ffi.repr` Enums & `USize`/`ISize`

### 4.1 Nominal `type` vs. Transparent `alias` (`D-54`, `D-64`)
- **`type Name = Base [where ...]` (default nominal, 0 bytes runtime overhead)**: Use whenever two values share a machine representation (`Int`, `Int32`, `USize`, `MutPtr[CVoid]`) but belong to **distinct semantic domains** (`SymId`, `BlockId`, `InstId`, `RegId`, `FuncId`, `Fd`, `Port`, `PageFrame`, `VirtAddr`, `ArenaOff`, `SocketFd`).
  - Pass 4.4 erases nominal `type` completely (`List[BlockId]` packs 4 bytes/elem, zero boxing, zero C-ABI overhead).
  - Always attach a `where` refinement predicate whenever valid values are bounded — Taut auto-synthesizes `T.try_from(v Base) Option[T]` (`D-64`) for checked parsing at untrusted boundaries, and propagates `where` facts through `.raw()` to discharge bounds checks in `L0Fast`.
  - Pair bounded IDs with `@layout.niche(-1i32)` (or a sentinel outside the `where` domain) so `Option[BlockId]` fits in 4 bytes with zero tag overhead (`D-78`).
- **Minimal algebraic `@derive(...)` discipline (`D-54`, `E0506`)**:
  - IDs / handles / FDs: `@derive(Eq, Hash)` (add `Ord` ONLY when ordering is semantically meaningful, e.g. `BlockId`, `VirtAddr` — **never** derive `Ord`, `Add`, or `Sub` on opaque handles/FDs/threads).
  - Affine counts / byte offsets: `@derive(Eq, Ord, Add, Sub)` ONLY when closed under `where` (`Add`/`Sub` prove universal refinement closure statically via L0/L1, `E0412`).
- **`alias Name = Target [where ...]` (transparent)**: Reserve for generic refinements (`NonNegative[T]`, `Finite[T]`) or transparent shorthand (`alias ByteSlice = Span[UInt8]`). Never write retired `@distinct` (`E0452`).

```taut
// DO: Zero-cost nominal IDs with `where`, niche `Option`, and minimal derives
@derive(Eq, Ord, Hash)
@layout.niche(-1i32)
pub type BlockId = Int32 where self >= 0

@derive(Eq, Hash)
pub type SocketFd = Int32 where self >= 0

@derive(Eq, Ord, Hash)
pub type Port = Int where self >= 1 && self <= 65535

// Checked boundary construction via auto-synthesized `Port.try_from`:
pub pure fn parse_port(raw Int) Result[Port, Text] {
    Ok(Port.try_from(raw) ?? return Err(f"invalid port: {raw}"))
}

// Explicit `.raw()` for indexing (D-71 rejects bare nominal `blocks[blk]` with E0205):
pub pure fn get_block(blocks List[Int], blk BlockId) Int
    requires blk.raw().as(Int) < len(blocks)
{
    blocks[blk.raw().as(Int)]
}
```

### 4.2 `@ffi.repr(<IntTy>)` Unit Enums vs. Raw `const` Tables (`D-60`)
- Replace every integer opcode, AST/IR tag, ABI discriminant, error code, or state machine table (`const OP_*`, `const TAG_*`, `const ERR_*`) with an `@ffi.repr(UInt8 | UInt16 | Int32 | ...)` unit enum.
- You automatically get `.tag()` (with L0 min/max postcondition), `Enum.from_tag(v) -> Option[Enum]`, `Enum.COUNT`, `@derive(FromRepr, Name)`, Maranget exhaustiveness checking (`E0301`), and zero-overhead LLVM/Kova `switch` jump tables.
- Keep `const` ONLY for genuine bitmask flags (`O_RDONLY | O_CLOEXEC`), hardware register masks, or layout byte constants.

```taut
// DO: Compact `@ffi.repr(UInt8)` unit enum with niche `Option` & exhaustive matching
import std.ffi

@ffi.repr(UInt8)
@derive(FromRepr, Name)
@layout.niche(255u8)
pub enum CoroPollStatus {
    Done   = 0
    Parked = 1
    Yield  = 2
}
```

```taut ignore
// DON'T: Untyped integer tag constants that bypass exhaustiveness checking
pub const CORO_DONE   Int = 0   // WRONG: arbitrary Int accepted, no E0301 exhaustiveness
pub const CORO_PARKED Int = 1
pub const CORO_YIELD  Int = 2
```

### 4.3 Integer Widths, `USize`/`ISize` & `D-80` Typeclasses / Generic Refinements
- **`Int`** (64-bit signed): Default for general counts, loop indices, business logic, and `List`/`Text`/`Bytes` lengths.
- **`USize` / `ISize`** (`D-80`): Mandatory for pointer-width byte sizes (`malloc`, `mmap`, `memcpy`, `read`/`write` lengths), virtual/physical addresses (`VirtAddr = USize`), and pointer-difference offsets (`ISize`).
- **Fixed-width (`Int8`..`UInt64`)**: Wire formats, C-ABI structs, compact POD arrays, bitfields, ISA encodings.
- **Generic refinements (`D-80`)**: Always parameterize explicitly — `NonNegative[Int]`, `NonNegative[USize]`, `Positive[Int]`, `NonZero[Int]`, `Finite[Float]`, `UnitInterval[Float]` (never bare non-generic `NonNegative` or legacy `NonNegativeOf`).
- **IEEE-754 `NaN` soundness & `Pod` (`D-80`)**:
  - Use `@derive(PartialEq, PartialOrd)` on records containing `Float`/`Float32`/`Float64` (`@derive(Eq)` and `@derive(Ord)` fail closed on floats because `NaN != NaN`).
  - Use `Floating.total_cmp` (`x.total_cmp(y)`) when total float ordering is required.
  - Only implement `Pod` on zero-RC, non-`Drop` value types (`E0505` rejects RC/Drop types).

---

## 5. Ownership, Resource Lifetimes & Typestates

### 5.1 `@linear` Typestates & Capability Non-Forgeability (`D-62`, `D-63`, `D-72`)
- Use `@linear pub record` for irreversible state transitions, capability tokens, transactions, and must-close mappings (`WritableCodeMem -> ExecCodeMem`, `MappedFile`, `ScratchArena`, `AllocScope`, `UnsealedIrModule -> SealedIrModule`). The compiler enforces exact-once consumption along every CFG path (`E0821`) and forbids holding linear values across `.await` (`E0862`).
- Keep internal state fields **package-private** (no `pub`) so external callers cannot forge or tamper with capabilities (`E0235`).
- Pair security-critical capability mints with `@verify.gate` / `@verify.requires_gate` (`D-72`, `E0763`, `E0823`) so capability checks cannot be bypassed or minted-and-consumed locally.

```taut
// DO: Linear typestate with package-private fields (`E0821` + `E0235`)
@linear
pub record WritableCodeMem {
    base MutPtr[CVoid]
    len  USize
    where len > 0usize
}

@linear
pub record ExecCodeMem {
    base Ptr[CVoid]
    len  USize
    where len > 0usize
}

impl WritableCodeMem {
    pub fn seal_exec(self) Result[ExecCodeMem, Text] {
        let ro = self.base.as(Ptr[CVoid])
        let n = self.len
        Ok(ExecCodeMem { base = ro, len = n })
    }

    pub fn abort(self) {
        discard self.len
    }
}
```

### 5.2 MVS Performance: `inout`, Zero-CoW Paths, Zero-Heap Stack `[T; N]` & `PodSret` (`D-49`, `D-51`)
- Prefer **`inout` parameters** (and `inout self`) for in-place container/struct mutation — Taut's nested `inout` projection (`inst.memories[0].data.write_u32_le(...)`, `mem.swap(a, b)`) mutates uniquely-owned containers with **0 CoW clones**.
- Annotate allocation-sensitive hot paths with `@mem.no_cow` (rejects accidental CoW clones statically with `E0704`) and `@mem.no_heap` (enforces zero heap RC allocations).
- Use **stack fixed arrays `[T; N]`** (`D-51`), **`std.mem.ScratchArena`**, **`std.mem.Span[T]`**, and **small POD value returns** (`PodSret` stack return with zero heap RC allocation) instead of heap-allocating temporary `List`/`Bytes` in hot loops.
- Never build strings with `s = s ++ part` inside loops (`H4`); use `text.TextBuilder.new()` (or `Bytes.with_capacity(...)`).
- Hoist constant lookup tables (`>= 16` elements) to top-level `const TABLE [T; N] = [...]` so they live in immortal zero-alloc `.rodata` (`H3`, `D-60`).

---

## 6. Contracts, Formal Verification & Proofs ("Mechanism in Compiler, Laws in `std/`")

### 6.1 Progressive Disclosure Ladder
Apply only the lightest verification tier that discharges the property:

1. **Types & `where` refinements (always)**: Nominal `type ... where`, `NonNegative[T]`, `NonZero[T]`, `@ffi.repr` enums, `@linear` typestates.
2. **Function contracts (`requires` / `ensures`)**: State preconditions and postconditions at module boundaries; write pure helper predicates to keep contracts readable (`D-53`).
3. **Loop invariants & termination (`invariant` / `decreases`)**: Omit when `L0Fast` / Houdini (`D-45`) or counted `for i, x in xs` (`D-59`) discharges automatically; add minimal `invariant` only where needed.
4. **Zero-overhead traps & heap audits**: Add `@verify.checkfree` (forbids all unproved runtime traps, `E0622`), `@mem.no_heap`, and `@verify.unique_result` (strengthens specs against weak postconditions, `D-78`).
5. **Layer-2 Ghost (`ghost`, `GhostSeq`, `assert { ...; P }`)**: Zero-byte runtime erasure (`D-13`, `E0703`) for relational specs without polluting runtime code.
6. **Layer-3 / Lean 4 (`@verify.lean("proofs/File.lean#thm")`)**: For nonlinear arithmetic, algebraic laws, or protocol invariants beyond L0/Z3 (`D-46`, `D-58`, `D-67` — 0 `sorry`, runtime-reachability gated `E0762`).

### 6.2 Arithmetic & Effect Polymorphism (`D-08`, `D-59`, `D-76`)
- **Checked arithmetic is universal**: Never pass retired `--strict-overflow` (`S041`). Prove bounds via `where`/`requires` so checked ops elide to zero-cost `.nsw`.
- **Intentional modular/hash/bit-packing math**: Isolate multi-op modular expressions in `wrapping { ... }` (`D-59`), use `Wrapping[T]` / `.wrapping_add` / `.wrapping_sub` / `.wrapping_mul`, or use `.wrapping_as(T)` for single integer bit-truncations (`S003`).
- **Higher-order effect polymorphism**: Parameterize generic combinators over `[effect E] / E` so one function works identically for both `pure` and effectful callers:
  ```taut
  pub fn map_opt[T, U, effect E](opt Option[T], f fn(T) U / E) Option[U] / E {
      match opt {
          Some(v) => Some(f(v))
          None => None
      }
  }
  ```
- **Retired verification attributes (`E0456`–`E0458`)**: Never use `@verify.pin` (use `@verify.lean("...#thm")`), `@verify.strict_match` (use `@deny(wildcard_match)`), `@verify.induct` (structural recursion induction is automatic), or `mutate x { ... }` (direct field mutation checks `where` restoration automatically, `D-65`).

---

## 7. Idiomatic Control Flow & Expressions (`S001`–`S041`)

Follow every idiomatic rule in `lint_style` (`D-76`, `D-77`):

| Pattern | DO (Canonical Idiom) | DON'T (Flagged) | Rule |
|---|---|---|---|
| Numeric literals | `8u64`, `0xFFu8`, `1.5f32`, `0usize` | `8.as(UInt64)`, `0xFF.as(UInt8)` | `S001` |
| Checked vs. wrapping casts | `x.as(Int)` (proved), `x.as?(UInt8)` (`Option`), `x.as!(UInt8)` (trap), `x.wrapping_as(UInt32)` | `wrapping { x.as(UInt32) }`, retired `x as T` / `x as? T` (`E0454`) | `S003`, `S004` |
| Option/Result defaulting & early exit | `ks.whnf(cur) ?? cur`, `map.get(k) ?? return Err("missing")` (`??` works natively on BOTH `Option[T]` and `Result[T, E]`) | `match ks.whnf(cur) { Ok(w) => w, Err(_) => cur }` | `S010` / `R02` |
| Multi-value equality | `b.match(b' ' \| b'\t' \| b'\n' \| b'\r')` | `b == b' ' \|\| b == b'\t' \|\| b == b'\n' \|\| b == b'\r'` | `S011` |
| Error propagation | `let cfg = load_cfg(path)?` | `let cfg = match load_cfg(path) { Ok(v) => v, Err(e) => return Err(e) }` | `S012` |
| Bounded & indexed iteration | `for _ in 0..64 { ... }`, `for i, x in xs { ... }` (auto-proves bounds, `D-59`) | `var guard = 0; while guard < 64 { ... guard = wrapping { guard + 1 } }` | `D-59` / `R01` |
| Control-flow `if` layout | Multi-line blocks for `break`/`continue`/`return`/mutations (`if cond {\n    break\n}`) | Inline control-flow `if nd.tag != ForallE { break }` | `R03` |
| One statement per line | Separate lines, zero `;` statement separators (`taut fmt`) | Semicolon-packed `a.push(x); b.push(y)` | `R04` |
| Byte literals, emptiness & formatting | `b == b'.'`, `xs.is_empty()`, `f"unknown fvar {fv.raw()}"` | `b == 46`, `xs.len() == 0`, `"unknown fvar " ++ text.from_int(fv.raw())` | `R09` |
| Postfix await & match chains | `fetch(id).await?.as?(UInt16).match { Some(n) => ..., None => ... }` | Retired `await fetch(id)` (`E0453`) | `S004` |
| Discarding return values | `discard fs.close_fd(fd)` | Retired `let _ = fs.close_fd(fd)` (`H9`) | `H9` |
| Infinite loops | `while true { ... }` | Nonexistent `loop { ... }` (`D-02`) | `D-02` |
| Named & default parameters | `fn connect(host Text, port Port, timeout_ms Int = 5000)` + `connect(host, port, timeout_ms = 1000)` | Long runs of positional boolean/integer flags | — |
| Closures & error handling | Short pipelines `\|x\| x + 1`; `Result[T, E]` for recoverable errors; `Option[T]` for absence; `panic` only for unrecoverable invariant bugs | Returning `-1`/`0` magic error sentinels from Taut functions | `S047` |

---

## 8. Automated Enforcement Matrix

Every rule in this guide maps directly to a compiler diagnostic or automated gate:

| Guideline Area | Tool / Gate | Diagnostic / Rule Code | Severity |
|---|---|---|---|
| Formatting & modifier order (`D-67`) | `taut fmt --check` | Formatter diff | CI Error |
| Suffixed numeric literals | `lint_style [--fix]` | `S001` (`literal-cast`) | Warning (auto-fix) |
| `.wrapping_as(T)` over `wrapping { x.as(T) }` | `lint_style [--fix]` | `S003` (`prefer-wrapping-as`) | Warning (auto-fix) |
| Retired `@distinct`, infix `as`/`as?`, prefix `await`, legacy PascalCase machine primitives (`D-90`) | Compiler + `lint_style` | `E0452`, `E0453`, `E0454`, `E0460` / `S004`, `S068` | Hard Error |
| Deprecated `size_of`/`align_of`/`offset_of`/`type_name` | Compiler + `lint_style` | `W0455` / `S004` | Warning |
| `??` coalesce, `.match(...)`, `?` propagation | `lint_style [--fix]` | `S010`, `S011`, `S012` | Warning (auto-fix `S010`) |
| OOP constructors & methods (`D-02`, `D-77`) | `lint_style` + `audit_hygiene.py` | `S020` / `H13` | **Error** |
| Redundant refinement checks | `taut check --warn-redundant-checks` | `W0451` / `S040` | Warning |
| Retired `--strict-overflow`, `mutate`, `@verify.{pin,strict_match,induct}` | Compiler + `lint_style` | `E0456`–`E0458` / `S041` | **Error** |
| Bare-`Int` FFI pointers/handles, `CStr`/`CVoid`, `USize`/`ISize`, magic `0`/`-1` sentinels, pre-OOP procedural records (`S046`), `@ffi.repr` tag enums, `D-80` `NonNegative[T]`/`Finite[T]` | `lint_style` (`taut-kit`, `--changed-since`) | `S042`–`S048` | Error / Warning |
| Package-private record field encapsulation (`D-63`) | Compiler (`taut check`) | `E0235` | Hard Error |
| Exhaustive `match`, `@deny(wildcard_match)`, nominal index (`D-71`) | Compiler (`taut check`) | `E0301`, `E0302`, `E0205` | Hard Error |
| `Pod` zero-RC / `PartialEq` vs `Eq` NaN soundness (`D-80`) | Compiler (`taut check`) | `E0505` | Hard Error |
| Linear typestate & capability gates (`D-62`, `D-72`) | Compiler (`taut check`) | `E0821`, `E0823`, `E0862`, `E0763` | Hard Error |
| Checkfree traps, CoW-free, non-escaping FFI views, wired Lean proofs | Compiler (`taut check`) | `E0622`, `E0704`, `E0808`, `E0762` | Hard Error |
| `StdIntrinsic` firewall, O(N²) concat, hot tables, `.wasm`/`.ll`, ghost attrs | `scripts/audit_hygiene.py` | `H1`–`H21` | CI Error |
| Frozen `std/` API & Liskov contract stability (`D-70`) | `taut api check` | API / Liskov gate | CI Error |

---

## 9. Incremental PR Review Gate & Mandatory Agent Style Audit Protocol

All PRs touching `.taut` code across `taut` and every `taut-lang` ecosystem repository (`kova`, `keel`, `carve`, `gantry`, `pivot`, `p9ir`, `wasmvm`, `taut-kit`, `taut-lean`) MUST pass both the **Automated Incremental Gate** and the **Mandatory Agent Style Review Checklist** before pushing or merging.

### 9.1 Automated Incremental Gate (Zero New Violations)

Run on every PR diff prior to push/merge:

```bash
# 1. Verify canonical formatting & D-67 modifier order on touched files
taut fmt --check <changed_taut_files_or_dirs>

# 2. Run incremental style lint covering S001–S048 on changed hunks only
#    (enforces ZERO new violations even in repositories with pre-existing legacy debt)
lint_style --changed-since origin/main

# 3. Verify static hygiene & formal verification (run audit_hygiene.py in the taut repo)
python3 scripts/audit_hygiene.py
taut check <changed_or_workspace_targets>
```

**Enforcement policy**:
- **Zero new violations**: Newly added or modified lines in a PR diff MUST produce **0 errors and 0 new warnings** across `S001`–`S048`, even when the repository carries legacy debt in untouched lines.
- **No silent suppressions**: Adding `@allow(...)` or `// lint_style:allow(...)` requires a concise same-line justification citing the concrete hardware, C-ABI, or verification reason.
- **Incremental debt paydown**: Touched files should leave surrounding code strictly cleaner; wholesale legacy rewrites belong in dedicated refactor PRs.

### 9.2 Mandatory Agent Style Review Checklist (8-Item Pass/Fail Rubric)

Before pushing, opening, or approving any PR with newly added or modified `.taut` code, the authoring or reviewing AI agent MUST inspect `git diff origin/main -- '*.taut'` against all **8 items** below. **Any `FAIL` blocks push/merge until resolved.**

| # | Audit Dimension | Pass Criteria (MUST Hold on Every Added / Modified `.taut` Diff) |
|---|---|---|
| **1** | **Typed Pointers & Opaque FFI Handles** | Zero bare `Int`/`Int32`/`Int64` pointers, FFI handles, `void*`, or `char*`. Use `Ptr[T]`/`MutPtr[T]` for typed layouts, `Ptr[CVoid]`/`MutPtr[CVoid]` (wrapped in nominal handle `type`s) for opaque `void*`, `CStr` for C strings, and `VirtAddr = USize` / `PhysAddr = USize` for address arithmetic. |
| **2** | **Algebraic Absence & Errors (No Sentinels)** | Zero `0`/`-1` magic error or null sentinels crossing internal Taut API boundaries. Convert C `NULL`/`-1` immediately at the FFI adapter boundary into `Option[T]` (with `@layout.niche(...)` where applicable) or `Result[T, E]`. |
| **3** | **Nominal Domain Types & `@ffi.repr` Enums** | Zero bare `Int` domain IDs, FDs, ports, registers, or offsets where zero-cost nominal `type` (`D-54`) + `where` + auto-synthesized `T.try_from` (`D-64`) prevents cross-domain mixups; zero raw integer `const` tag/opcode/error tables where an `@ffi.repr(<IntTy>)` unit enum (`D-60`) belongs. |
| **4** | **Strict OOP, Encapsulation & Linear Safety** | Type-owned and stateful APIs use `impl Type`, associated `Type.new`/`open`/`from_*` constructors, `inout self` mutators, RAII `ops.Drop` with package-private handle fields (`D-63`, `E0235`), and `@linear` must-consume typestates (`D-62`, `E0821`). Zero procedural mirrors (`S020`/`H13`) and zero new pre-OOP procedural records (`S046`). |
| **5** | **Sizes, `D-80` Refinements, `.rodata` & Layout** | Pointer-width sizes/lengths use `USize`/`ISize`; generic refinements use explicit `NonNegative[T]`/`Positive[T]`/`NonZero[T]`/`Finite[T]`/`UnitInterval[T]` (`D-80`); static C strings/bytes use `.rodata` `c"..."`/`b"..."` literals (`D-55`); C struct layouts use `T.type.{size, align, offset_of}` (`D-76`, zero hand-computed offsets or `W0455` calls). |
| **6** | **Idiomatic Expressions, Clean Layout & Zero Legacy Syntax** | Follow `R01`–`R12`: use `for _ in 0..N` / `for i, x in xs` (zero cargo-cult `wrapping { i + 1 }`), `??` on both `Option` & `Result` (`S010`), `?` (`S012`), `.match(...)` (`S011`), multi-line control-flow `if` (`R03`), strictly 1 statement per line with zero `;` packing (`R04`), typed views/records over raw field casts/parallel lists/tuples (`R05`–`R06`), `b'.'`/`.is_empty()`/`f"..."` (`R09`), suffixed numeric literals (`S001`), `.as(T)`/`.as?(T)`/`.as!(T)`/`.wrapping_as(T)` (`S003`), `Wrapping[T]`, postfix `.await`, `discard`, and canonical lowercase machine primitives (`int`, `i8..i64`, `isize`, `u8..u64`, `usize`, `float`, `f16`, `bf16`, `f32`, `f64`, `bool`). Zero deprecated/retired syntax (`E0452`–`E0454`, `E0456`–`E0458`, `E0460`, `S004`, `S041`, `S068`). |
| **7** | **Contracts & Formal-First Discipline** | Uphold "mechanism in compiler, laws in `std/`": declare `requires`/`ensures`/`where` invariants on boundaries, apply `@verify.checkfree` on overflow-/bounds-sensitive arithmetic (`E0622`), use `PartialEq`/`PartialOrd` on float records (`D-80`), and never weaken existing specs, bypass `@verify.gate` (`D-72`), or introduce `sorry`/unwired `@verify.lean` proofs (`E0762`). |
| **8** | **Module Layering, Firewall & Clean Tree** | Respect `std/` Tier-0/Tier-1 vs `packages/*` Tier-2 boundaries (`D-69`) and canonical single-source modules (GGUF, HTTP, GPU HAL); zero `StdIntrinsic` leaks outside `std/` (`H10`), zero O(N²) concat loops (`H4`), zero unhoisted hot tables (`H3`), and zero tracked/untracked build artifacts (`.wasm` `H12`, `.ll` `H17`, scratch binaries). |

### 9.3 Required Agent Audit Report Format

When reporting PR readiness, agents include a compact pass/fail summary covering both the automated gate and the 8-item checklist:

```text
Style Gate:
  - taut fmt --check: PASS
  - lint_style --changed-since origin/main: PASS (0 new errors, 0 new warnings)
  - audit_hygiene.py: PASS (H1–H25)
Agent Style Review (docs/style-guide.md §9.2 & §10 R01–R12):
  [1] Typed pointers/FFI: PASS
  [2] No 0/-1 sentinels: PASS
  [3] Nominal types & @ffi.repr enums: PASS
  [4] Strict OOP / RAII / @linear (no S020/S046): PASS
  [5] USize/ISize, D-80 refinements, c"...", T.type.*: PASS
  [6] Idiomatic expressions, clean layout (R01–R12) / zero deprecated syntax: PASS
  [7] Contracts & formal-first discipline: PASS
  [8] Module layering, H10 firewall & clean tree: PASS
```

---

## 10. Ecosystem Code Review & Idiomatic Refactoring Playbook (`R01`–`R12`)

Distilled from a full-codebase manual audit of all 12 layers of `taut-lean` (312 `.taut` files, 234,855 LOC), these **12 refactoring rules** target the recurring mechanical-migration, verbosity, and structural smells left behind by earlier toolchain transitions. Every agent refactoring or authoring `.taut` code across the 10-repository ecosystem MUST apply `R01`–`R12` in order: **abstraction & deduplication first (`R05`–`R08`, `R10`), then syntactic & layout polish (`R01`–`R04`, `R09`, `R11`–`R12`)**.

### 10.1 The 12 Canonical Refactoring Rules (`R01`–`R12`)

| Rule | Smell to Eliminate | Canonical Idiomatic Replacement |
|---|---|---|
| **`R01`** | Manual `var guard = 0; while guard < N { ... guard = wrapping { guard + 1 } }` or `while i < xs.len()` + cargo-cult `wrapping { depth + 1 }` | Use `for _ in 0..N { ... }`, `for i in 0..n { ... }`, `for i, x in xs { ... }`. Reserve `Wrapping[T]` / `.wrapping_add` strictly for genuine modular, hash, or bit-packing arithmetic (`W0460`). |
| **`R02`** | Verbose `match expr { Ok(v) => v, Err(_) => fallback }` or `match opt { Some(v) => v, None => return ... }` | Use **`??`** (supported natively on BOTH `Option[T]` and `Result[T, E]`, lazily evaluating fallback/early-exit): `cur = ks.whnf(cur) ?? cur`, `let ty = infer(e) ?? return None`. Use `?` when propagating the same `Err`. |
| **`R03`** | Inline single-line control-flow `if` (`if nd.tag != ForallE { break }`, `if depth > 64 { return e }`) | Always expand control-flow `if` (`break`, `continue`, `return`, mutations, side effects) to multi-line blocks. Reserve single-line `if c { a } else { b }` strictly for short pure value expressions. |
| **`R04`** | Semicolon-packed multi-statement lines (`arg_fvs.push(fv); arg_fves.push(fv_e)`) | Strictly **one statement per line**, zero `;` statement separators. Always run `taut fmt`. |
| **`R05`** | Leaking raw packed fields (`ExprId.from(nd.a.as(int))`, `NameId.from(nd.c.as(int))`, `nd.tag != ForallE`) across callers | Keep bit-packed layouts encapsulated inside the arena/storage type; expose zero-cost typed views & accessors (`ks.exprs.as_forall(cur) -> Option[ForallView]`, `ks.exprs.as_const_name(hd) -> Option[NameId]`). |
| **`R06`** | Parallel arrays (`arg_fvs`/`arg_fves`/`arg_nms`/`arg_tys`/`arg_bis`), oversized anonymous tuples (`5`–`7`-tuples), and `-1` + `empty_*` sentinel returns | Combine co-indexed lists into a cohesive `List[ItemRecord]` (unless a benchmark-justified, encapsulated internal SoA); return a named `record` wrapped in `Option[T]` / `Result[Option[T], E]` instead of `-1` + dummy empty lists. |
| **`R07`** | Copy-pasted multi-line idioms repeated across 3+ files (e.g. 36 copies of telescope peeling or duplicate SHA-256 constant tables) | Extract ONE canonical method on the owning type (e.g. `ks.peel_forall_telescope(fty, limit = 64)`) or import the single-source implementation (`std.crypto` / base package). |
| **`R08`** | Trivial passthrough `foo()` -> `foo_inner()` wrappers left over from historical verifier workarounds | Delete redundant `*_inner` indirections unless the outer wrapper adds a real contract guard, lock/state save-restore, or recursion-depth entrypoint. |
| **`R09`** | Magic ASCII byte integers (`b == 46`, `b == 32`, `b == 10`), `.len() == 0` / `.len() > 0`, `"msg " ++ text.from_int(n)`, and hand-rolled `var dup = false` linear search loops | Use byte literals (`b'.'`, `b' '`, `b'\n'`, `b'a'..b'z'`), `.is_empty()` / `!xs.is_empty()`, `f"msg {n}"` (outside loops; `TextBuilder` inside loops), and `.contains(...)` / `Set` / shared lookup helpers. |
| **`R10`** | Chronological/milestone-named files (`elab_l3_7_c.taut`, `p5b_def_bridge.taut`) and 40+-field flat God Records mixing unrelated subcommands | Name files by cohesive domain responsibility (`elab_derive_nonempty.taut`, `exec_def_bridge.taut`); decompose multi-subcommand God Records into typed subcommand `enum` / nested option records. |
| **`R11`** | Legacy uppercase runtime primitives (`Int`/`Bool` outside `proof`/`ghost`), `let empty_xs List[T] = []`, bare `@inline`/`@noinline`, and legacy ownership markers | Use lowercase runtime primitives (`int`, `bool`, `u8`, `u32`, `u64`, `usize`, `f64`; reserve `Int`/`Nat`/`Prop` for mathematical proof domains), inline `[]`, `@codegen.{inline,noinline,cold}`, and (on Taut 1.0 branches) `let`/`var`/`ref`/`own`. |
| **`R12`** | Deeply nested `match`/`if` pyramids (`>= 5` indent levels) and stale/unjustified `@allow(...)` suppressions | Flatten control flow with early returns (`?? return ...`, `?`, guard `if` clauses) or extracted private helpers (`<= 3` nesting levels); remove obsolete `@allow(...)` annotations once fixed. |

### 10.2 Canonical Before / After Example (`R01`–`R07` Combined)

```taut ignore
// BEFORE (mechanical legacy style: 7-tuple + -1 sentinel + 5 parallel lists + var guard +
//         wrapping { guard + 1 } + match Ok/Err + inline if + semicolon packing + raw nd.a.as(Int))
var guard = 0
while guard < 64 {
    cur = match ks.whnf(cur) { Ok(w) => w Err(_) => cur }
    let nd = ks.exprs.node(cur)
    if nd.tag != ForallE { break }
    let dom = ExprId.from(nd.a.as(Int))
    let fv = ks.lctx.push_decl(dom)
    let fv_e = ks.exprs.mk_fvar(fv)
    arg_fvs.push(fv); arg_fves.push(fv_e)
    arg_nms.push(NameId.from(nd.c.as(Int)))
    arg_tys.push(dom); arg_bis.push(ks.exprs.binder_info(cur))
    cur = ks.exprs.instantiate1(ExprId.from(nd.b.as(Int)), fv_e)
    guard = wrapping { guard + 1 }
}
```

```taut ignore
// AFTER (idiomatic Taut: reusable domain method, named record, for-range, ??, typed view, 1 stmt/line)
record TelescopeBinder {
    fv        FVarId
    fvar_expr ExprId
    name      NameId
    ty        ExprId
    info      BinderInfo
}

impl KernelState {
    pub pure fn peel_forall_telescope(inout self, start ExprId, limit int = 64) (List[TelescopeBinder], ExprId) {
        var binders List[TelescopeBinder] = []
        var cur = start
        for _ in 0..limit {
            cur = self.whnf(cur) ?? cur
            let fa = self.exprs.as_forall(cur) ?? break
            let fv = self.lctx.push_decl(fa.domain)
            let fvar_expr = self.exprs.mk_fvar(fv)
            binders.push(TelescopeBinder {
                fv,
                fvar_expr,
                name = fa.name,
                ty = fa.domain,
                info = fa.info,
            })
            cur = self.exprs.instantiate1(fa.body, fvar_expr)
        }
        (binders, cur)
    }
}
```

### 10.3 Parallel Multi-Repo Refactoring Protocol for Subagents

When executing an ecosystem-wide cleanup pass across multiple repositories in parallel:
1. **Isolated worktree per repo**: Never touch `main` directly; cut one clean refactor branch per repository (`refactor/idiomatic-r01-r12`).
2. **Preserve behavior, public API stability (`D-70`), proof coverage (100%), and hot-path performance**: Refactor internal implementations and domain helpers without regressing frozen `std/` APIs, verifier proof counts, or hot-path microbenchmarks (especially arena/allocator/codegen hot loops).
3. **Two-pass order**:
   - **Pass 1 (Structural)**: Introduce typed views/accessors (`R05`), replace parallel lists/giant tuples/sentinels (`R06`), deduplicate 3+ copy-pasted loops (`R07`), remove trivial `*_inner` wrappers (`R08`), and clean up milestone filenames / God Records (`R10`).
   - **Pass 2 (Syntactic & Layout)**: Convert bounded/indexed loops to `for` & strip cargo-cult `wrapping { i + 1 }` (`R01`), simplify `match` fallbacks to `??`/`?` (`R02`), expand inline control-flow `if` (`R03`), eliminate `;` statement packing (`R04`), modernize byte literals/`.is_empty()`/`f"..."` (`R09`), normalize lowercase primitives (`R11`), and flatten deep pyramids & obsolete `@allow`s (`R12`).
4. **Mandatory exit gate**: Every refactored repository MUST pass `taut fmt --check`, `lint_style --strict --deny-warnings`, full `taut check` (zero proof-coverage regression), `verify-proofs`, and full `taut test` before PR submission.

### 10.4 Proven L0 Verifier & 100% Proof-Coverage (`E0791`) Guardrails (Live `taut-lean` Pilot)

Verified across all 312 files of `taut-lean` (`5,757` automated `R01`–`R09` fixes with `0 E0410`, `0 E0411`, `0 E0791`):
1. **`R01` (`while` -> `for`) on `v0.9.x`**: Restrict automated rewrites to literal bounds (`0..64`) or `.len()` bounds (`0..xs.len()`) without lockstep-push / multi-container `eq_len` dependencies so `AutoCountedLoop` proof coverage is preserved.
2. **`R02` (`match` -> `??`) on `v0.9.x`**: Do not rewrite diverging `?? return`/`break`/`continue` inside uncontracted `pub pure fn` on `v0.9.x` (native `ExCoalesce` delegation lands in `1.0`).
3. **`R09` (`.len() == 0` -> `.is_empty()`) on `v0.9.x`**: Preserve `.len()` inside functions with `ensures` `.len()` clauses, same-expression `[0]` short-circuits (`xs.len() > 0 && xs[0] == ...`), and `if xs.len() == 0 { xs.push(...) }` blocks (native `.is_empty()` L0 refinement lands in `1.0`).
4. **`R08` (`*_inner` removal)**: Keep `*_inner` wrappers when removing them drops an uncontracted `pub pure fn` below 100% proof coverage (`cov_pub_transparent_ext`), unless an explicit `ensures` contract is added.
