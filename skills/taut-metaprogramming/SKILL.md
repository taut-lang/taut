# Taut Metaprogramming & Static Architecture Guards Skill (`taut-metaprogramming`)

Use this guide when writing hygienic macros, `comptime` item generators, custom domain attributes, or `@comptime.check` static architectural rules.

## Hygienic `quote expr` & `quote items`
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
          pub pure fn unquote_ident(nm)(rd Int) Int {
              unquote(opcode) | rd
          }
      }
  }
  comptime { emit_enc("enc_nop", 0) }
  ```
  - `unquote_ident(expr)` works directly in `fn`, `const`, `record`, `enum`, and `type` declaration names (including expressions like `unquote_ident("enc_" ++ op)`).
  - Resulting names are validated fail-closed against Taut's lexer (rejecting empty strings, keywords, whitespace, and non-identifiers).
  - Self-contained `comptime { ... }` blocks expand in **Stage 1** before package export collection, making generated `pub` items directly importable from other modules.
  - Whole-program reflection macros (`fns_with_attr`, `records_with_attr`, `all_fns`, `callees_of`) automatically defer to **Stage 2** after all packages merge.
  - Legacy `let __unquote_fn = nm; pub pure fn __unquote_fn(...)` remains supported for backward compatibility.

## Importable Domain Attributes & `@comptime.check`
- Declare domain attributes with `pub attr my_tag(...)` and import them via standard modules (unimported attributes fail with `E0216`).
- Enforce project-wide architectural invariants (e.g. Ring-0 purity, forbidden cross-layer calls) at compile time with `@comptime.check pub comptime fn ...()` using `attr_id`, `fns_with_attr`, `types_with_attr`, `callees_of`, and `compile_error_at`.
- `comptime` execution is strictly pure in-memory (zero host filesystem, network, or subprocess I/O).
