# Taut Core Language & Syntax Skill (`taut-core`)

Authoritative v0.8.0 reference for writing idiomatic, CI-verified Taut programs, stdlib packages, and compiler/systems modules.

## Core Philosophy & Language Surface
- **35 hard keywords (`D-01`)**: `import`, `as`, `pub`, `type`, `record`, `enum`, `trait`, `impl`, `fn`, `const`, `extern`, `union`, `pure`, `async`, `await`, `unsafe`, `inout`, `comptime`, `dyn`, `let`, `var`, `if`, `else`, `while`, `for`, `in`, `break`, `continue`, `match`, `return`, `defer`, `where`, `assert`, `true`, `false`. (Contracts `requires`/`ensures`/`invariant`/`decreases`/`old`/`forall`/`exists`/`ghost`/`proof`/`by`/`alias`/`discard` are contextual.)
- **Directory-as-Package (`D-26`)**: 1 directory = 1 package. Import packages (`import std.text`), NEVER files (`E0110`). Sibling `.taut` and `*_test.taut` files share package-private symbols directly; use `pub(pkg)` for manifest-root visibility and `pub` for public exports.
- **MVS + Perceus RC (`D-09`)**: Mutable Value Semantics with zero GC pauses and mandatory `live_objects == 0`. Mutate in place via `inout` / `inout self`.
- **Always-on checked arithmetic (`D-08`)**: All 8 integer widths trap on overflow/div-zero/invalid shift unless statically proved safe. Never pass retired `--strict-overflow` (`S041`). Use `Wrapping[T]`, `Saturating[T]`, or `ModInt[P]` (`D-86`) for explicit modular/clamped math.
- **OOP vs Procedural (`D-02`, `S020`, `H13`)**: Stateful & type-owned APIs use `impl Type` (`Type.new(...)`, `val.method(...)`); never duplicate `impl` types with procedural mirrors (`foo_new`/`foo_get`). Pure stateless algorithms (`math.*`, `crypto.*`) stay free functions.
- **Canonical forms**: `while true { ... }` (never `loop`), `discard expr` (never `let _ = expr`), `for i, x in xs` (auto-proves `0 <= i < len(xs)`), bare `, *,` keyword-only params (`D-87`).

## Retired Legacy Syntax (NEVER Emit)

| Code | Severity | Legacy Syntax (FORBIDDEN) | Canonical v0.8.0 Replacement |
|---|---|---|---|
| `E0452` | error | `@distinct pub type Id = Int` | `pub type Id = Int` (nominal by default) or `pub alias Id = Int` (transparent) |
| `E0453` | error | `await fetch(id)` | `fetch(id).await` |
| `E0454` | error | `x as T` / `x as? T` | `x.as(T)` (proved), `x.as!(T)` (checked trap), `x.as?(T)` (`Option`), `x.wrapping_as(T)` |
| `E0456` | error | `@verify.pin("...")` | `@verify.lean("proofs/File.lean#thm")` |
| `E0457` | error | `@verify.strict_match` | `@deny(wildcard_match)` |
| `E0458` | error | `@verify.induct` | Omit — structural recursion induction is automatic |
| `E0459` | error | `forall x: Int: P` / standalone `by { ... }` | `forall x Int { P }` / `assert P by { ... }` (`D-85`) |
| `W0455` | warning | `size_of[T]()` / `offset_of[T, f]()` / `type_name[T]()` | `T.type.size` / `T.type.align` / `T.type.offset_of(f)` / `T.type.name` |
| `W0460` | warning | `wrapping { a + b }` | `Wrapping[T]` / `Saturating[T]` / `ModInt[P]` or `x.wrapping_as(T)` (`S003`) |
| `S041` | error | `--strict-overflow` / `mutate x { ... }` | Checked overflow is always on; mutate `inout self` fields directly (`D-65`) |

## Current Syntax Examples (CI-Verified)

### 1. Nominal `type`, Transparent `alias`, Parameterized Refinements (`D-80`) & OOP `impl`
```taut
pub type Port = Int where self >= 1 && self <= 65535
pub alias Score = Float64 where is_finite(self)

pub record Counter {
    limit Int
    value Int
    where limit > 0 && limit <= 1000000 && value >= 0 && value <= 1000000
}

impl Counter {
    pub pure fn new(limit Int) Counter
        requires limit > 0 && limit <= 1000000
        ensures result.value == 0 && result.limit == limit
    {
        Counter { limit = limit, value = 0 }
    }

    pub fn try_inc(inout self) Bool {
        if self.value < self.limit && self.value < 1000000 {
            self.value = self.value + 1
            return true
        }
        false
    }
}

pub pure fn clamp_nonneg(x NonNegative[Int], score Finite[Float64]) NonNegative[Int]
    ensures result >= 0
{
    let _ok = score == score
    x
}
```

### 2. Chained Casts, `.match(...)`, `??`, and `?`
```taut
pub pure fn is_ascii_space(b UInt8) Bool {
    b.match(32u8 | 9u8 | 10u8 | 13u8)
}

pub pure fn safe_casts(x Int) UInt32
    requires x >= 0 && x <= 255
{
    let narrowed = x.as(UInt8)
    let maybe_u8 = x.as?(UInt8) ?? 0u8
    let checked = x.as!(UInt8)
    let wide = narrowed.as(Int) + maybe_u8.as(Int) + checked.as(Int)
    wide.wrapping_as(UInt32)
}

pub pure fn parse_positive(raw Int) Result[Int, Text] {
    if raw <= 0 || raw > 1000000 {
        return Err("must be in 1..=1000000")
    }
    Ok(raw)
}

pub pure fn double_positive(raw Int) Result[Int, Text] {
    let v = parse_positive(raw)?
    if v >= 1 && v <= 1000000 {
        return Ok(v + v)
    }
    Err("out of range")
}
```

### 3. Postfix `expr.await`
```taut
async fn fetch_metric(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result == x + 1
{
    x + 1
}

pub async fn run_pipeline(x Int) Int
    requires x >= 0 && x <= 1000
{
    let a = fetch_metric(x).await
    a
}
```

### 4. Compile-Time Layout Reflection (`T.type.*`)
```taut
import std.ffi

@ffi.repr(C)
pub record PacketHdr {
    pub magic UInt32
    pub flags UInt32
    pub length UInt64
}

pub const PACKET_SIZE Int = PacketHdr.type.size
pub const PACKET_ALIGN Int = PacketHdr.type.align
pub const PACKET_NAME Text = PacketHdr.type.name
pub const OFF_LENGTH Int = PacketHdr.type.offset_of(length)
```

### 5. Algebraic Integer Types (`D-86`) & Indexed `for i, x in xs`
```taut
@verify.checkfree
pub pure fn mix_hash(seed Wrapping[UInt32], delta Wrapping[UInt32]) Wrapping[UInt32] {
    var h Wrapping[UInt32] = seed
    h = (h ^ delta) * 16777619
    h
}

@verify.checkfree
pub pure fn clamp_and_mod(a Saturating[UInt8], m ModInt[7]) Int
    ensures result >= 0 && result < 7
{
    let _clamped = a + 20
    let y ModInt[7] = m * 3 + 1
    y.raw()
}

pub pure fn sum_bounded(xs List[UInt8]) Int
    requires len(xs) <= 1000
{
    var acc = 0
    for i, b in xs {
        let v = b.as(Int)
        if i >= 0 && acc >= 0 && acc <= 1000000 {
            acc = acc + v
        }
    }
    acc
}
```

## Daily `tautc` Workflow
- `tautc check <path...> [--ai-json | --json]` — Fail-closed L0/L1 + safety verification (full proof coverage ON by default; opt out with `--allow-partial-coverage` or `--unproved`).
- `tautc test --backend kova <file|pkg> [--filter <substr>] [--exact]` — Run `@test` suites with Perceus `live_objects == 0`.
- `tautc build <file|pkg> -o <out> [--backend kova] [--opt O0|O1|O2|O3|Oz]` — Native Kova AOT compilation.
- `tautc fmt [--check] <path...>` — Canonical formatting (`D-67` modifier order).
- `tautc skill [--list | --topic <name> | --json | --verify-examples]` — Live version-pinned agent guide.
