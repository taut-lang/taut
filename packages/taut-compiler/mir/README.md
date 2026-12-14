# `taut-compiler/mir` — Pure-Taut MIR IR, Verified Perceus RC & Direct KBC v1 Emitter (D-75 Stage 2 Phase 3)

100% Pure-Taut middle-end and Kova bytecode backend (`packages/taut-compiler/mir/`) layered directly on top of `packages/taut-compiler/syntax/`, compiling `.taut` source code all the way to native Mach-O / ELF executables via `.kbc` v1 with **zero Rust**, **zero C**, and **zero LLVM**.

## Architecture

- **`mir_ir.taut`** + **`mir_verify.taut`**: Flat SSA MIR representation (`MirType`, `MirInst`, `MirTerm`, `MirBlock`, `MirFunc`, `MirModule`) using nominal `@distinct` IDs (`MirFuncId`, `MirBlockId`, `MirValId`, `MirLocalId`, `KirValId`, `KirBlockId`) and `@ffi.repr(UInt8)` opcodes, fail-closed `MirModule.validate_ssa()`, canonical `MirModule.dump()`, and 3 pinned SSA kernels.
- **`lower.taut`** + **`lower_expr.taut`**: AST -> SSA MIR lowerer supporting records, `impl` methods, enums, `match` (with guards), recursion, `while`/`for` loops (`break`/`continue`), short-circuit `&&`/`||`, `if`/`else` merge block parameters, `print`/`println`, and 0-byte `ghost`/`proof` erasure.
- **`perceus_rc.taut`**: Formally verified Perceus RC planner featuring **Step-5 Transitive Borrowed-Child Protection (`DEF-134` impossible by construction)**, shared `%__mir_ret_epilogue` multi-exit cleanup (`O(exits + locals)`), fail-closed `RcVerifier.verify_rc_plan()`, and 4 pinned kernels.
- **`kbc_buf.taut`** + **`kbc_emit.taut`**: Direct Pure-Taut MIR -> Kova `.kbc` v1 binary module emitter (16-byte flat-POD instructions, block params & branch args, heap records/enums, `.rodata` string blobs, built-in `__taut_print_int`), fail-closed `KbcEmitter.validate_header()`, and 3 pinned encoding kernels.
- **`cli/main.taut`** + **`cli/mir_test.taut`**: Standalone compiler CLI (`compile <file.taut> -o <out.kbc> [--dump-mir] [--dump-rc]`, `--self-test`) and unit/negative-control test suite (`live = 0`).
- **`../proofs/lean4/MirMetatheory.lean`** + **`TautMirSpecDefs.lean`**: Live Lean 4 proofs (`0 sorry`, `0` custom axioms) covering `DEF-134` borrowed-child zero-UAF, arbitrary-depth chain monotonicity, shared epilogue linear bound, SSA strict def-before-use, and KBC v1 pack/unpack roundtrips.

## End-to-End Native Compilation Pipeline

```bash
# Build the Pure-Taut compiler CLI with Zero-LLVM Kova
taut build --backend kova --opt O2 packages/taut-compiler/mir/cli/main.taut -o /tmp/taut-compiler-mir

# Compile a .taut program directly to Kova .kbc v1 binary -> Mach-O .o -> native executable
/tmp/taut-compiler-mir compile hello.taut -o /tmp/hello.kbc
kova compile /tmp/hello.kbc aarch64-macos /tmp/hello.o -O2
cc /tmp/hello.o -o /tmp/hello && /tmp/hello
```
