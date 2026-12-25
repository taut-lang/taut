# Taut Metaprogramming & Static Architecture Guards Skill (`taut-metaprogramming`)

Authoring hygienic macros, `comptime` codegen, `pack_bits` codecs, `@derive_impl`, and `@comptime.check` architectural guards in Taut v0.8.0 (`D-03`/`D-27`/`D-76`).

## Core Principles
- **Post-expansion AST closure (`D-03`)**: `tautc expand` expands all `@cfg`, `comptime`, macros, and `@derive` before verification and MIR lowering. Every synthesized node preserves source `Span` and `DesugarOrigin`.
- **Zero-IO pure comptime**: `comptime` evaluation runs strictly in-memory (zero host filesystem, network, or subprocess I/O).
- **Inspect expanded code & interfaces**:
  - `tautc expand [--no-origins] [--show-erased] <file|pkg>` — print post-expansion Taut source.
  - `tautc emit-sig <file|pkg> [-o out.taut.sig]` — emit canonical cross-module signature + contract witness.

## Hygienic `quote` & `unquote_ident` Patterns
- **`quote expr`**: Hygiene alpha-renames macro-local bindings per expansion and penetrates `L0Fast` bitfield proofs.
- **`quote items` + `unquote_ident(expr)`**: Synthesize `fn`/`record`/`enum`/`const` declarations validated fail-closed against Taut's 35-keyword lexer. Self-contained `comptime { ... }` blocks expand in Stage 1 (exported to importers).
- **`quote match_arms`**: Generate table-driven exhaustive `match` arms checked by Maranget exhaustiveness (`E0301`) and lowered directly to zero-overhead `switch` jump tables.
- **`@derive_impl` OOP rule (`H13`)**: Pure-Taut derives MUST emit canonical OOP calls (`JsonValue.object()`, `.set(...)`), never procedural mirrors.
- **`@comptime.check`**: Enforce project-wide compile-time architecture laws (e.g. Ring-0 purity, `@lock.lattice` deadlock freedom `E0953`, `@sync` topology) using `fns_with_attr`, `types_with_attr`, `callees_of`, and `compile_error_at`.

## Verified Metaprogramming Examples (CI-Verified)

### 1. Declarative `pack_bits[UInt32]` with L0Fast Mutual-Inverse Proof (`D-27`)
```taut
pub alias Reg5 = Int where 0 <= self && self <= 31

pub pure fn encode_inst(op Int, rd Reg5) UInt32
    requires op >= 0 && op < 64
    ensures ((result.as(Int) >> 5) & 63) == op
    ensures (result.as(Int) & 31) == rd
{
    pack_bits[UInt32](10..5: op, 4..0: rd)
}
```

### 2. Compile-Time Layout Constants + Exhaustive Unit-Enum Reflection (`D-76`)
```taut
import std.ffi

@ffi.repr(UInt8)
@derive(Eq)
pub enum FrameOp {
    Nop  = 0
    Load = 1
    Store = 2
}

@ffi.repr(C)
pub record FrameHdr {
    pub op    UInt8
    pub pad0  UInt8
    pub pad1  UInt8
    pub pad2  UInt8
    pub bytes UInt32
}

pub const FRAME_HDR_SIZE Int = FrameHdr.type.size
pub const FRAME_BYTES_OFF Int = FrameHdr.type.offset_of(bytes)

@deny(wildcard_match)
pub pure fn op_code(op FrameOp) Int
    ensures result >= 0 && result <= 2
{
    match op {
        FrameOp.Nop => 0
        FrameOp.Load => 1
        FrameOp.Store => 2
    }
}
```
