# Taut Performance & Multi-Target Optimization Skill (`taut-perf`)

Write idiomatic, proof-driven, zero-overhead Taut code that compiles to C-speed native Kova binaries and compact Wasm32 modules.

## Proof-Driven Check Elimination
- **Prove bounds, overflow & NaN away at the source**: Adding tight `where`/`requires`/loop `invariant` + `@verify.checkfree` lets `PureVerifier` populate `VerifiedHir.proved_sites` and `float_sites`, causing MIR/Kova to elide bounds checks, emit `.nsw` unchecked integer ops, and eliminate NaN traps with zero runtime cost.
- **Algebraic zero-trap arithmetic (`D-86`)**: Use `Wrapping[T]` / `Saturating[T]` / `ModInt[P]` in hashers, codecs, and DSP kernels — they erase to bare machine scalars with 0 `.ovf.` traps and stay `@verify.checkfree` clean.

## Hot-Loop & Allocation Discipline (Enforced by `H3`/`H4`/`S053`/`S054`)
- **NEVER concatenate strings with `s = s ++ part` inside loops (`H4`/`S053`)**: Always accumulate with `text.TextBuilder.new()` (linear time, zero quadratic reallocs).
- **Avoid `O(N^2)` loop scans & clones (`S054`)**: Do not call `List.contains`/`.find`/`.clone()` inside hot loops; use `Map`/`Set` or indexed loops.
- **Hoist constant lookup tables (`H3`)**: Move static arrays (`>= 16` items) to top-level `const` so they live in immortal `.rodata`.
- **Zero-CoW in-place mutation (`@mem.no_cow`, `E0860`)**: Pass containers via `inout` / `inout self` so uniquely owned (`rc == 1`) mutations execute in place with `cow_clones == 0`.
- **Zero-heap hot paths**: Combine `@mem.no_heap`, stack `[T; N]`, `Span[T]`, compact `Pod` records, and `Bytes.with_capacity(...)`.

## Build, Parallelism & Multi-Target Parity (`D-84`)
```bash
# Release Kova AOT build with bounded parallel codegen workers
TAUT_KOVA_JOBS=4 tautc build --backend kova --opt O3 <entry.taut> -o <out_bin>

# Binary size optimization & live Perceus RC / CoW telemetry
tautc build --backend kova --opt Oz --strip <entry.taut> -o <out_bin>
TAUT_PRINT_STATS=1 ./<out_bin>   # verify live_objects=0 and cow_clones=0

# Incremental verification cache & cross-target layout check (macOS / Linux / Win64 / Wasm32)
tautc check --cache-dir .taut-cache --target wasm32-unknown-unknown <entry.taut>
```
- Benchmark across all **5 unified dimensions (`D-84`)**: Cold compile, Warm compile, Incremental 1-line edit, Runtime execution (exact parity), and Stripped artifact size + Peak RSS.

## Verified Performance Patterns (CI-Verified)

### 1. `@verify.checkfree` Bounds- & Overflow-Elided Loop
```taut
@verify.checkfree
pub pure fn sum_prefix(xs List[Int]) Int
    ensures result >= 0 && result <= 1000000
{
    var i = 0
    var acc = 0
    while i < len(xs) && acc <= 999000
        invariant i >= 0 && i <= len(xs) && acc >= 0 && acc <= 1000000
        decreases len(xs) - i
    {
        let v = xs[i]
        if v >= 0 && v <= 1000 {
            acc = acc + v
        }
        i = i + 1
    }
    acc
}
```

### 2. Linear-Time `TextBuilder` + Zero-Trap `Wrapping[UInt32]` Hash Step
```taut
import std.text

pub pure fn join_csv_ints(xs List[Int]) Text {
    let b = text.TextBuilder.new()
    var i = 0
    while i < len(xs) {
        if i > 0 {
            b.push(",")
        }
        b.push_int(xs[i])
        i = i + 1
    }
    b.finish()
}

@verify.checkfree
pub pure fn fnv1a_byte(h0 Wrapping[UInt32], b UInt8) Wrapping[UInt32] {
    let bw = Wrapping.new(b.as(UInt32))
    (h0 ^ bw) * 16777619
}
```

### 3. Zero-CoW `inout` Mutation Guarded by `@mem.no_cow`
```taut
import std.mem

pub record Stats {
    pub count Int
    pub total Int
}

impl Stats {
    @mem.no_cow
    pub fn record_sample(inout self, v Int)
        requires self.count >= 0 && self.count < 1000000
        requires self.total >= 0 && self.total <= 1000000000
        requires v >= 0 && v <= 1000
    {
        self.count = self.count + 1
        self.total = self.total + v
    }
}
```
