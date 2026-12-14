# `taut-compiler/mir` — Pure-Taut MIR IR, Verified Perceus RC & Direct KBC v1 Emitter (D-75 Stage 2 Phase 3 + Stage 3 Phase 4)

100% Pure-Taut middle-end and Kova bytecode backend (`packages/taut-compiler/mir/`) layered directly on top of `packages/taut-compiler/syntax/`, compiling `.taut` source code — including containers (`List`/`Bytes`/`Text`), `Option`/`Result`/`?`, `@distinct`, `@ffi.repr`, and real multi-theory formal proof kernels — all the way to native Mach-O / ELF executables via `.kbc` v1 with **zero Rust**, **zero C**, and **zero LLVM**.

## Architecture

- **`mir_ir.taut`** + **`mir_verify.taut`**: Flat SSA MIR representation (`MirType`, `MirInst`, `MirTerm`, `MirBlock`, `MirFunc`, `MirModule`) using nominal `@distinct` IDs (`MirFuncId`, `MirBlockId`, `MirValId`, `MirLocalId`, `KirValId`, `KirBlockId`) and `@ffi.repr(UInt8)` opcodes, fail-closed `MirModule.validate_ssa()`, canonical `MirModule.dump()`, and 7 pinned SSA/container kernels.
- **`lower.taut`** + **`lower_stmt.taut`** + **`lower_expr.taut`** + **`lower_match.taut`** + **`lower_containers.taut`**: Multi-module AST -> SSA MIR lowerer supporting `List[T]` (`[]`, `List.new`, `List.filled`, `push`/`pop`/`len`/`is_empty`, index/assign), `Bytes` (`new`/`push`/`get`/`set`/`len`/`is_empty`, index/assign), `Text` (`++`, `==`/`!=`, `len`/`is_empty`/`byte_at`, `text.from_int`), `Option[T]`/`Result[T, E]`/`?`, `@distinct` 0-byte scalar erasure (`from`/`raw`/`try_from`), `@ffi.repr` unit enums (`.tag()`/`from_tag`/`==`), tuples, lexical block scoping, records, `impl` methods, payload enums, `match` (`PatOr`/`PatRange`/`PatStr`/guards), `let ... else`, `while`/`for` (`lo..hi`, `for x in xs`, counted `for i, x in xs`), `assert`, and 0-byte `ghost`/`proof` function/block erasure.
- **`perceus_rc.taut`**: Formally verified Perceus RC planner featuring **Step-5 Transitive Borrowed-Child Protection (`DEF-134` impossible by construction across records & containers)**, shared `%__mir_ret_epilogue` multi-exit & `?` cleanup (`O(exits + locals)`), fail-closed `RcVerifier.verify_rc_plan()`, and 4 pinned kernels.
- **`kbc_buf.taut`** + **`kbc_rt_abi.taut`** + **`kbc_emit.taut`**: Direct Pure-Taut MIR -> Kova `.kbc` v1 binary module emitter (16-byte flat-POD instructions, 25 self-contained libc-backed runtime helpers for `List`/`Bytes`/`Text`/`print`, block params & branch args, heap records/enums/tuples, `.rodata` string blobs), fail-closed `KbcEmitter.validate_header()`, and 3 pinned encoding kernels.
- **`cli/main.taut`** + **`cli/mir_test.taut`**: Standalone compiler CLI (`compile <file.taut> [<more.taut>...] -o <out.kbc> [--dump-mir] [--dump-rc]`, `--self-test`) and unit/negative-control test suite (`live = 0`).
- **`proofs/lean4/MirContainersMetatheory.lean`** + **`proofs/pins.txt`** (plus `../proofs/lean4/MirMetatheory.lean`): Live Lean 4 proofs (`0 sorry`, `0` custom axioms) covering `@distinct` 0-byte erasure & `try_from` bounds, `@ffi.repr` tag range soundness, `?` shared-epilogue linear cost, `DEF-134` borrowed-child zero-UAF, SSA strict def-before-use, and KBC v1 pack/unpack roundtrips.

## End-to-End Native Compilation Pipeline

```bash
# Build the Pure-Taut compiler CLI with Zero-LLVM Kova
taut build --backend kova --opt O2 packages/taut-compiler/mir/cli/main.taut -o /tmp/taut-compiler-mir

# Compile a .taut program (or real formal proof kernel) directly to Kova .kbc v1 -> Mach-O .o -> native executable
/tmp/taut-compiler-mir compile packages/taut-math-proofs/proof_kernel_ref.taut driver.taut -o /tmp/kernel.kbc
kova compile /tmp/kernel.kbc aarch64-macos /tmp/kernel.o -O2
cc /tmp/kernel.o -o /tmp/kernel && /tmp/kernel
```
