# `taut-compiler` — Formally Verified Pure-Taut Compiler Frontend (D-75 Stage 2)

100% Pure-Taut compiler frontend (`packages/taut-compiler/`) covering the complete Taut 0.7 language surface with flat-arena memory safety (`live = 0`), nominal `@distinct` IDs, `@ffi.repr(UInt8)` tag enums, `--strict-overflow` verification (`0 E0412`), and live Lean 4 metatheory (`0 sorry`, `0` custom axioms).

## Architecture

- **`syntax/ast.taut`**: `@distinct` nominal IDs (`NodeId`, `SpanStart`, `SpanEnd`, `TokIdx`, `ExprId`, `StmtId`, `TypeId`, `DeclId`, `PatId`), `@ffi.repr(UInt8)` tag enums (`TokKind`, `BinOpKind`, `UnOpKind`, `AssignOpKind`, `VisKind`, `TypeKind`, `PatKind`, `ExprKind`, `StmtKind`, `DeclKind`), `Span`/`Token`/`SyntaxError`, flat `AstArena` (zero recursive heap cycles), and `NodeId::DUMMY`/span pinned kernels.
- **`syntax/lexer.taut`**: Full Taut 0.7 lexer (35 hard keywords, `//` + nested `/* */` comments, `"..."`, `"""..."""`, `c"..."` NUL-checked, `b"..."`, `r"..."`, `b'...'`, `f"..."`/`f"""..."""`, hex/bin/oct/dec/float numbers, `'label`, all 1/2/3-char operators) + pinned progress/bounds kernels.
- **`syntax/parser.taut`**: Core `Parser` state, lookahead, attribute parsing, error recovery (`parse_source_with_recovery`), and pinned Pratt precedence kernels (`pratt_binop_prec`, `pratt_should_bind`, `pratt_next_min_bp`).
- **`syntax/parser_type.taut`**: Type expressions (`Named[Args]`, `Mod.Ty`, `(T1, T2)`, `[T; N]`, `dyn Trait`, `fn(T) U / E`), generic params/bounds/variadics/defaults, function params, and effect clauses.
- **`syntax/parser_pat.taut`**: Patterns (wildcard, literals, inclusive/exclusive ranges, tuples, variants, record destructuring, multiline `|` or-patterns, `@` bindings, unquote).
- **`syntax/parser_decl.taut`** & **`syntax/parser_item_types.taut`**: Complete top-level declarations (`import`, `fn`/`proof fn`/`ghost fn`/`comptime fn`, `record`/`ghost record` + `: N` bitfields + `where`, `enum`, `union`, `trait`, `impl`, `type`, `const`/`comptime const`, static `var`, `extern`, `macro`, `attr`, `comptime` items) + retired-syntax fail-closed gates (`interface`, `linear record`, `@`+`ghost`/`bitfield`/`bits`).
- **`syntax/parser_stmt.taut`**: Blocks, statements (`let`/`var`/`else`/destructure, `while`/`for`/`for i, x in xs`, labels, `return`/`break`/`continue`, `assert`/`assert { ... }`/`by { ... }`, `defer`, `discard`, `ghost`/`proof`/`phase`, assignments, retired `mutate`/`loop`/wildcard gates).
- **`syntax/parser_expr.taut`** & **`syntax/parser_primary.taut`**: Complete expression grammar (`=>`, `..`/`..=`, `??`, Pratt binary climbing, `as`/`as?`, unary, postfix, record literals/updates, f-string `{expr}` interpolation, lambdas, `if`/`if let`, `match` with guards & comptime arms, `wrapping`, `old`, `pack_bits`, `quote`, `forall`/`exists`).
- **`syntax/fmt.taut`**: Canonical AST formatter (`SyntaxFmt.format_program`) and `VerifiedHir` / AST summary JSON emitter (`SyntaxFmt.to_hir_json`).
- **`main.taut`**: Standalone CLI (`taut-compiler parse <file|dir>... [--check-corpus] [--json] [--fmt]`, `--self-test`).
- **`syntax_test.taut`**: Positive + negative-control unit test suite (`live = 0` on LLVM AOT and Zero-LLVM Kova).
- **`proofs/lean4/`**: Verbatim `TautSpecDefs.lean` + machine-checked `SyntaxMetatheory.lean` (`lake build && lake setup-file SyntaxMetatheory.lean`, `0 sorry`, `0` custom axioms) + `proofs/pins.txt` (`10/10` wired `@verify.pin` kernels).

## Quick Usage

```bash
# Verify under --strict-overflow (0 E0412)
taut check --strict-overflow packages/taut-compiler/main.taut

# Run unit + negative-control tests on LLVM AOT & Zero-LLVM Kova
taut test --backend aot packages/taut-compiler/syntax_test.taut
taut test --backend kova packages/taut-compiler/syntax_test.taut

# Build standalone Zero-LLVM Kova binary & parse the entire std/ + packages/ corpus
taut build --backend kova --opt O2 packages/taut-compiler/main.taut -o /tmp/taut-compiler
/tmp/taut-compiler --self-test
/tmp/taut-compiler parse --check-corpus std packages/taut-polyglot packages/taut-compiler

# Verify Lean 4 metatheory & source pins
(cd packages/taut-compiler/proofs/lean4 && lake build && lake setup-file SyntaxMetatheory.lean)
LEAN_PATH=$(pwd)/packages/taut-compiler/proofs/lean4/.lake/build/lib/lean \
  taut verify-proofs --pins proofs/pins.txt --root packages/taut-compiler --scan . --strict-wired
```
