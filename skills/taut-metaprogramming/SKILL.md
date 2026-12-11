# Taut Metaprogramming & Static Architecture Guards Skill (`taut-metaprogramming`)

Use this guide when writing hygienic macros, `comptime` item/match-arm generators, `pack_bits` encoders, custom domain attributes, or `@comptime.check` static architectural rules.

## Hygienic `quote expr`, `quote items` & `quote match_arms` (`D-27`)
- **Expression macros**:
  ```taut
  pub macro add_one(x) {
      quote expr {
          let tmp = 1
          unquote(x) + tmp
      }
  }
  ```
  Macro-local bindings are alpha-renamed per expansion (never capture caller variables), and `quote expr` penetrates `L0Fast` bitfield proofs.
- **Dynamic declaration generation (`quote items` + `unquote_ident(expr)`)**:
  ```taut
  comptime fn emit_enc(nm Text, opcode Int) Any {
      quote items {
          pub pure fn unquote_ident(nm)(rd Int where self >= 0 && self < 32) UInt32 {
              pack_bits[UInt32](31..5: opcode, 4..0: rd)
          }
      }
  }
  comptime { emit_enc("enc_nop", 0) }
  ```
  - `unquote_ident(expr)` works directly in `fn`, `const`, `record`, `enum`, `type`, and variant pattern positions (including expressions like `unquote_ident("enc_" ++ op)`).
  - Resulting names are validated fail-closed against Taut's lexer (rejecting empty strings, keywords, whitespace, and non-identifiers).
  - Self-contained `comptime { ... }` blocks expand in **Stage 1** before package export collection, making generated `pub` items directly importable from other packages.
  - Whole-program reflection macros (`fns_with_attr`, `records_with_attr`, `all_fns`, `callees_of`) automatically defer to **Stage 2** after all packages merge.
- **Table-driven zero-overhead dispatch (`quote match_arms`)**:
  ```taut
  comptime fn op_arms() Any {
      var out = []
      for row in OP_TABLE {
          out.push(quote match_arms { Op.unquote_ident(row.0) => unquote(row.1) })
      }
      out
  }
  pub pure fn op_cost(op Op) Int {
      match op { comptime { op_arms() } }
  }
  ```
  - Spliced arms undergo full Maranget exhaustiveness checking (`E0503`), `L0Fast`/`L1` contract verification, and compile directly to an LLVM/Kova `switch` jump table with zero runtime table lookup.
- **Declarative unit-enum derives**: `@ffi.repr(UInt8|...|Int64) @derive(FromRepr, Name) pub enum ...` synthesizes total `from_int(Int) Option[Self]` and `name(self) Text` with zero boilerplate.

## Importable Domain Attributes & `@comptime.check`
- Declare domain attributes with `pub attr my_tag(...)` and import them via directory packages (unimported attributes fail with `E0216`).
- Enforce project-wide architectural invariants (e.g. Ring-0 purity, forbidden cross-layer calls) at compile time with `@comptime.check pub comptime fn ...()` using `attr_id`, `fns_with_attr`, `types_with_attr`, `callees_of`, and `compile_error_at`.
- `comptime` execution is strictly pure in-memory (zero host filesystem, network, or subprocess I/O).
