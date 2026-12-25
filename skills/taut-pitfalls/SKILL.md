# Taut Top AI-Agent Pitfalls & Diagnostic Fix Guide (`taut-pitfalls`)

Fast error-code-to-fix lookup (inspired by Marmot `explain`) covering the top mistakes AI coding agents make in Taut v0.8.0.

## Diagnostic & Pitfall Matrix

| Code / Gate | Common AI Mistake (WRONG) | Verified v0.8.0 Fix (RIGHT) |
|---|---|---|
| `S042` / `S045` | Bare `Int`/`Int64` for FFI pointers, `void*`, or handles | Use `Ptr[T]`/`MutPtr[T]`, `Ptr[CVoid]`/`MutPtr[CVoid]`, `CStr`, `USize` |
| `W0460` / `S003` | Lexical `wrapping { a + b }` or `wrapping { x.as(UInt32) }` | Use `Wrapping[T]`/`Saturating[T]`/`ModInt[P]` (`D-86`) or `x.wrapping_as(UInt32)` |
| `E0454` | Infix cast `x as Int` or `x as? UInt8` | Use `x.as(Int)`, `x.as!(UInt8)`, `x.as?(UInt8)`, or `x.wrapping_as(UInt32)` |
| `E0453` | Prefix `await fetch(id)` | Use postfix `fetch(id).await` |
| `E0452` | `@distinct pub type Fd = Int` | Use `pub type Fd = Int` (nominal by default) or `pub alias` (transparent) |
| `S020` / `S046` / `H13` | Procedural mirrors `foo_new(...)` / `foo_get(f)` for `impl Foo` | Put constructors & methods inside `impl Foo { pub fn new... }` |
| `H4` / `S053` | `s = s ++ item` string concatenation inside loops | Use `let b = text.TextBuilder.new()` + `b.push(...)` + `b.finish()` |
| `E0412` / Watchdog | Unannotated `while` loops causing Z3 timeouts or unproved `ensures` | Add tight `invariant` + `decreases`; diagnose with `--profile-slow-fns` |
| `S047` / Style §9.2 | Returning magic `0`/`-1` error sentinels from Taut functions | Return `Option[T]` / `Result[T, E]` and compose with `??` / `?` |
| `--spec-mutate` | Vacuous `ensures true` or weak postconditions | Write relational `ensures` linking `result` to inputs; gate with `--spec-mutate` |
| `W0455` | Procedural `size_of[T]()`, `align_of[T]()`, `offset_of[T, f]()` | Use `T.type.size`, `T.type.align`, `T.type.offset_of(f)`, `T.type.name` |
| `E0456`–`E0459` | `@verify.{pin,strict_match,induct}`, `forall x: T:`, standalone `by { ... }` | Use `@verify.lean`, `@deny(wildcard_match)`, `forall x T { ... }`, `assert P by { ... }` |
| `E0410` / `E0413` | Unchecked `xs[i]` or unproved narrowing `x.as(UInt8)` | Guard `i >= 0 && i < len(xs)` / `x >= 0 && x <= 255` or use `.as?(UInt8)` |

## Verified Fix Examples (CI-Verified)

### 1. Algebraic `Option`/`Result` + `??`/`?` Instead of `-1` Sentinels
```taut
pub pure fn find_index(xs List[Int], target Int) Option[Int] {
    var i = 0
    while i < len(xs)
        invariant i >= 0 && i <= len(xs)
        decreases len(xs) - i
    {
        if xs[i] == target {
            return Some(i)
        }
        i = i + 1
    }
    None
}

pub pure fn index_or_default(xs List[Int], target Int, fallback Int) Int {
    find_index(xs, target) ?? fallback
}
```

### 2. OOP `impl` + `Wrapping[UInt32]` Instead of `S020` Mirrors & `W0460` `wrapping { ... }`
```taut
pub record RollingHash {
    state Wrapping[UInt32]
}

impl RollingHash {
    pub pure fn new() RollingHash {
        RollingHash { state = 0x811c9dc5wu32 }
    }

    @verify.checkfree
    pub fn push_u32(inout self, word Wrapping[UInt32]) {
        self.state = (self.state ^ word) * 16777619
    }

    pub pure fn digest(self) Wrapping[UInt32] {
        self.state
    }
}
```

### 3. Annotated Loop + Non-Vacuous Relational `ensures` (Kills `--spec-mutate` Mutants)
```taut
@verify.checkfree
pub pure fn max_pair(a Int, b Int) Int
    ensures result >= a && result >= b
    ensures result == a || result == b
{
    if a >= b { a } else { b }
}

@verify.checkfree
pub pure fn bounded_steps(n Int) Int
    requires n >= 0 && n <= 100
    ensures result >= 0 && result <= 10000
{
    var i = 0
    var acc = 0
    while i < n && acc <= 9900
        invariant i >= 0 && i <= n && acc >= 0 && acc <= 10000
        decreases n - i
    {
        acc = acc + 100
        i = i + 1
    }
    acc
}
```

## Quick Recovery Commands
```bash
tautc check --ai-json <file.taut>              # token-minimal structured error + cex + hint
tautc check --profile-slow-fns 10 <file.taut>  # pinpoint slow functions & Z3 bottlenecks
tautc skill --topic syntax                     # verify current syntax vs retired codes
tautc skill --verify-examples                  # self-verify every embedded skill snippet
```
