# Taut Exhaustive Capability & Completeness Matrix (Auditor v2)

> **Machine-Generated & Compiler-Enforced** (`taut audit-completeness --write-doc docs/completeness-matrix.md`)
>
> Generated from exhaustive zero-wildcard Rust `match` tables (`#[deny(unreachable_patterns)]`) in `crates/taut-verify/src/completeness.rs` and the Layer-2 MIR pairwise covering array in `crates/taut-verify/src/pairwise.rs` (`D-16`).
> Adding any new AST, Type, Scalar, SIMD, MIR, or Proof-Kernel variant fails compilation until every pipeline layer is explicitly accounted for.

## Executive Scorecard

- **Exhaustive Enum Variants Audited**: `177` across 13 core compiler/SIMD/proof enums (`1593` layer cells)
- **Combinatorial `ScalarKind × Op` Matrix**: `188` `(type, op)` combinations (8 integer widths × 18 ops + 4 float widths × 11 ops)
- **Builtin Registry (`BUILTIN_DECLS`)**: `339` builtins (`10` Core, `48` GpuKernel, `281` StdIntrinsic; `339` JIT, `339` LLVM AOT, `215` Wasm32, `107` MIR Eval, `48` GPU; `0` zero-target anomalies)
- **Domain Attributes & Diagnostic Negative Controls**: `11` attribute namespaces + `9` live `compile_fail` diagnostic families (`E01xx`–`E09xx`)
- **GPU Subset × 6 Backends**: `6` capability families × 6 GPU targets (`MSL`, `CUDA`, `WGSL`, `SPIR-V`, `ROCm HIP`, `StableHLO`)
- **Layer-2 MIR 2-Way Pairwise Covering Array**: `146/146` legal 2-way pairs covered (`100.0%`) in `37` executable functions + `10` explicit mutual-exclusion negative controls
- **Cross-Cutting Verification Properties**: `16` property families × 8 proof/audit tiers
- **Explicitly Tracked Open Items**: `0` `GAP`, `175` `PARTIAL` (zero silent omissions)

### Coverage by Pipeline Layer

| Layer | Full | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| AST Verify | 146 | 2 | 0 | 29 | 98.6% (146/148) |
| MIR Lower | 128 | 19 | 0 | 30 | 87.1% (128/147) |
| MIR M5 Verify | 121 | 18 | 0 | 38 | 87.1% (121/139) |
| L0 Kernel Cert | 111 | 1 | 0 | 65 | 99.1% (111/112) |
| LLVM AOT | 144 | 2 | 0 | 31 | 98.6% (144/146) |
| Cranelift JIT | 119 | 0 | 0 | 58 | 100.0% (119/119) |
| Wasm Direct | 67 | 47 | 0 | 63 | 58.8% (67/114) |
| LLVM TV | 118 | 13 | 0 | 46 | 90.1% (118/131) |
| Overflow Guard | 40 | 0 | 0 | 137 | 100.0% (40/40) |

### Coverage by Language / IR / SIMD / Proof Enum Family

| Enum Family | Full Cells | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `AssignOp` | 86 | 0 | 0 | 4 | 100.0% (86/86) |
| `BinOp` | 162 | 4 | 0 | 23 | 97.6% (162/166) |
| `ExprKind` | 202 | 32 | 0 | 90 | 86.3% (202/234) |
| `Item` | 67 | 11 | 0 | 57 | 85.9% (67/78) |
| `KernelRule` | 28 | 0 | 0 | 98 | 100.0% (28/28) |
| `MirInst` | 95 | 4 | 0 | 126 | 96.0% (95/99) |
| `MirTerminator` | 16 | 0 | 0 | 20 | 100.0% (16/16) |
| `Pattern` | 74 | 13 | 0 | 12 | 85.1% (74/87) |
| `ScalarKind` | 90 | 10 | 0 | 8 | 90.0% (90/100) |
| `SimdKind` | 24 | 11 | 0 | 28 | 68.6% (24/35) |
| `Stmt` | 95 | 7 | 0 | 24 | 93.1% (95/102) |
| `TypeExpr` | 30 | 10 | 0 | 5 | 75.0% (30/40) |
| `UnOp` | 25 | 0 | 0 | 2 | 100.0% (25/25) |

## Layer-1 Registry Audits (Builtins, Domain Attributes, Diagnostics & 6 GPU Backends)

### Domain Attribute Namespaces

| Namespace | Source Module | Sample Attributes | Comptime-Checked | `E0216` Gate |
| :--- | :--- | :--- | :---: | :---: |
| `core` | `compiler built-in` | `@test`, `@inline`, `@cfg`, `@derive`, `@decreases`, `@deprecated` | YES | N/A |
| `@gpu.*` | `std.gpu / std.nn.gpu` | `@gpu.kernel`, `@gpu.struct`, `@gpu.graph`, `@gpu.schedule` | YES | YES |
| `@mem.*` | `std.mem` | `@mem.fip`, `@mem.arena`, `@mem.no_heap` | YES | YES |
| `@ffi.*` | `std.ffi` | `@ffi.repr`, `@ffi.packed`, `@ffi.align`, `@ffi.export` | YES | YES |
| `@verify.*` | `std.verify` | `@verify.model_check`, `@verify.checkfree`, `@verify.opaque`, `@verify.total` | YES | YES |
| `@lock.*` | `std.lock` | `@lock.level`, `@lock.guard` | YES | YES |
| `@sync.*` | `std.sync` | `@sync.role`, `@sync.stream`, `@sync.view` | YES | YES |
| `@evolve.*` | `std.evolve` | `@evolve.version`, `@evolve.migrate` | YES | YES |
| `@proof.*` | `std.proof` | `@proof.inductive`, `@proof.lemma` | YES | YES |
| `@db.* / @ddl.*` | `std.db.ddl` | `@db.table`, `@ddl.primary_key`, `@ddl.index` | YES | YES |
| `@web.*` | `packages/taut-web` | `@web.get`, `@web.post`, `@web.route` | YES | YES |

### Live Diagnostic Error Code Family Negative Controls (`compile_fail`)

| Family | Expected Prefix | Coverage Description |
| :--- | :---: | :--- |
| `E01xx` | `E01` | Syntax & Retired Constructs (Parse Fail-Closed) |
| `E02xx` | `E02` | Type Checking, Names & Unimported Domain Attrs (E0216) |
| `E03xx` | `E03` | Pattern Exhaustiveness & Unreachable Match Arms (E0301/E0302) |
| `E04xx` | `E04` | Contracts, Overflow, Bounds & Totality (E0412/E0433) |
| `E05xx` | `E05` | Law of Exclusivity & Inout Aliasing (E0505) |
| `E06xx` | `E06` | Purity, Effects, Checkfree & FFI Safety (E0610/E0622) |
| `E07xx` | `E07` | Ghost Non-Interference & Layer-3 Proof Isolation (E0703/E0750) |
| `E08xx` | `E08` | Linear Resource Consumption & GPU Barrier/Race Safety (E0821/E0842) |
| `E09xx` | `E09` | Lock-Lattice, Topology & Protocol Safety (E0953) |

### GPU Subset × 6 GPU Backends

| GPU Capability | MSL | CUDA | WGSL | SPIR-V | ROCm HIP | StableHLO |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Basic `@gpu.kernel` compute emission | FULL | FULL | FULL | FULL | FULL | FULL |
| `@gpu.struct(std430)` POD layout & buffers | FULL | FULL | FULL | FULL | FULL | N/A |
| Workgroup `gpu_shared` + barriers (`E0842`/`E0845`) | FULL | FULL | FULL | FULL | FULL | N/A |
| Half/Mixed Precision (`Float16`, `BFloat16`, `Float32`) | FULL | FULL | PARTIAL | FULL | FULL | FULL |
| Subgroup / Warp Reductions (`gpu_simd_add` / shuffle) | FULL | FULL | PARTIAL | FULL | FULL | FULL |
| `@gpu.graph` Horizontal/Vertical SRAM Tile Fusion | FULL | FULL | PARTIAL | PARTIAL | FULL | FULL |

## Cross-Cutting Verification Properties × Proof Tiers

| Verification Property | L0 Fast | L0 Kernel | L1 SMT | L1 Alethe | L2 MC | L3 Dep | MIR M5 | LLVM TV |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Linear & Interval Refinement Types (`where`) | FULL | FULL | FULL | FULL | N/A | FULL | FULL | FULL |
| Checked Integer Overflow (All 8 Widths) & Ghost Z Separation | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| Array/List Bounds Safety & Bounds-Check Elision | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| Loop Invariants & Well-Founded Termination (`decreases`) | FULL | FULL | FULL | FULL | N/A | FULL | FULL | FULL |
| Algebraic Data Types (`Record`, `Enum`, `Option`, `Result`, `Tuple`, `List[Record]`) | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`) | FULL | PARTIAL | FULL | PARTIAL | N/A | N/A | FULL | FULL |
| Post-O2 LLVM Optimization Equivalence (Alive2-style TV) | N/A | N/A | FULL | N/A | N/A | N/A | N/A | FULL |
| Single-Source MIR -> LLVM AOT Codegen | N/A | N/A | N/A | N/A | N/A | N/A | FULL | PARTIAL |
| Concurrency, Distributed Protocols & Fair Liveness (DPOR/TLA+/Quint) | N/A | N/A | FULL | N/A | FULL | N/A | N/A | N/A |
| GPU Tile/Graph Safety & Workgroup Shared-Memory Race Freedom | FULL | FULL | FULL | N/A | N/A | N/A | N/A | FULL |
| Dependent Type Theory, Custom `inductive` & `Type u` (`std.proof`) | N/A | FULL | FULL | N/A | N/A | FULL | N/A | N/A |
| Self-Hosted Stage-3 Compiler Linear Proof Gate (Bit-Exact Stage3==Stage4) | FULL | FULL | FULL | N/A | N/A | N/A | FULL | FULL |
| Known-Bits Bitfield Disjointness & Zero-Truncation Narrowing (`D-21`) | FULL | FULL | FULL | N/A | N/A | N/A | FULL | FULL |
| Linear Record In-Place Mutation (`inout self`) & Consumption Gate (`D-21`) | FULL | N/A | FULL | N/A | N/A | N/A | FULL | FULL |
| Lexical-Scoped Zero-Copy FFI Slice Views (`E0808` Non-Escape, `D-19`) | FULL | N/A | N/A | N/A | N/A | N/A | FULL | N/A |
| Compact Narrow-Scalar POD Lists (`TAG_FLAT_POD_LIST`) & C-ABI Isolation (`D-19`) | FULL | FULL | FULL | N/A | N/A | N/A | FULL | FULL |

## Exhaustive Enum × Pipeline Layer Matrix

| Family | Variant | AST | MIR | M5 | L0 Cert | LLVM | JIT | Wasm | TV | OvGuard |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Item` | `Import` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `Macro` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `AttrDecl` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `ComptimeBlock` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `MacroCall` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `TypeAlias` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Item` | `Record` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Item` | `Enum` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Item` | `Interface` | FULL | N/A | N/A | FULL | FULL | FULL | PARTIAL | N/A | N/A |
| `Item` | `Impl` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Item` | `Fn` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Item` | `ExternFn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Bitfield` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
| `Item` | `Union` | FULL | PARTIAL | N/A | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Const` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Named` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Dyn` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `TypeExpr` | `Fn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Array` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ScalarKind` | `I8` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `I16` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `I32` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `I64` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U8` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U16` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U32` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U64` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `F16` | PARTIAL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ScalarKind` | `BF16` | PARTIAL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ScalarKind` | `F32` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `ScalarKind` | `F64` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `SimdKind` | `F16x8` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `F32x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | FULL | N/A | N/A |
| `SimdKind` | `F32x8` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `F64x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `I32x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | FULL | N/A | N/A |
| `SimdKind` | `I64x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `U8x16` | FULL | PARTIAL | N/A | N/A | FULL | FULL | FULL | N/A | N/A |
| `Stmt` | `Let` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `LetTuple` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Stmt` | `Assign` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `Return` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Assert` | FULL | FULL | FULL | FULL | N/A | N/A | N/A | N/A | N/A |
| `Stmt` | `Mutate` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | FULL |
| `Stmt` | `Phase` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `Stmt` | `While` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `For` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | FULL |
| `Stmt` | `Break` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Continue` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Defer` | FULL | FULL | N/A | N/A | FULL | FULL | PARTIAL | FULL | N/A |
| `Stmt` | `Ghost` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `Stmt` | `Expr` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `AssignOp` | `Set (=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `AssignOp` | `AddSet (+=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `AssignOp` | `SubSet (-=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `AssignOp` | `MulSet (*=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `AssignOp` | `DivSet (/=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `AssignOp` | `BitAndSet (&=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `AssignOp` | `BitOrSet (|=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `AssignOp` | `BitXorSet (^=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `AssignOp` | `ShlSet (<<=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `AssignOp` | `ShrSet (>>=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Int` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Float` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Bool` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Str` | FULL | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Ident` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Binary` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Unary` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Call` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `GenericInst` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Field` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `TupleIndex` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `Index` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `Try (?)` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `Range (..)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | N/A | N/A |
| `ExprKind` | `Lambda` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `RecordLit` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `RecordUpdate` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `List` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `ArrayRepeat` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `Cast (as)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `TryCast (as?)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
| `ExprKind` | `Unsafe` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | FULL |
| `ExprKind` | `Comptime` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `ComptimeIf` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `ComptimeFor` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `MacroCall` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `QuoteExpr` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `QuoteItems` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `If` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Match` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `Block` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Await` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | N/A | N/A | N/A |
| `ExprKind` | `Old` | FULL | N/A | FULL | FULL | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `Quantifier (forall/exists)` | FULL | N/A | PARTIAL | PARTIAL | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `UnitValue (SI units)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Pattern` | `Wildcard (_)` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Int` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Bool` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Str` | FULL | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `Pattern` | `Ident` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Variant` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `VariantMulti` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Record` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Range` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Bind (@)` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `BinOp` | `Or (||)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `And (&&)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Implies (=>)` | FULL | N/A | FULL | FULL | N/A | N/A | N/A | N/A | N/A |
| `BinOp` | `Eq (==)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Ne (!=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Lt (<)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Le (<=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Gt (>)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Ge (>=)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Add (+)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `Sub (-)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `Mul (*)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `Div (/)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `Mod (%)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `MatMul (@)` | FULL | PARTIAL | N/A | FULL | FULL | FULL | N/A | N/A | N/A |
| `BinOp` | `Concat (++)` | FULL | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `BinOp` | `BitOr (|)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `BitXor (^)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `BitAnd (&)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Shl (<<)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `Shr (>>)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `UnOp` | `Neg (-)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `UnOp` | `Not (!)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `UnOp` | `BitNot (~)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `ConstInt` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `ConstFloat` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `ConstBool` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `ConstText` | N/A | FULL | PARTIAL | N/A | PARTIAL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `ConstUnit` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `LoadLocal` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `StoreLocal` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `UnaryOp` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | FULL |
| `MirInst` | `BinOp` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | FULL |
| `MirInst` | `LoadIndex` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `StoreIndex` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `CastInt` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `AllocRecord` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `AllocEnum` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `EnumTagEq` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `EnumFieldLoad` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `AllocTuple` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `TupleLoad` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `AllocList` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `FieldLoad` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `FieldStore` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `Call` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `MethodCall` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `RcMove` | N/A | FULL | N/A | N/A | FULL | FULL | N/A | N/A | N/A |
| `MirInst` | `Unsupported (Fail-Closed sentinel)` | N/A | FULL | FULL | N/A | N/A | N/A | N/A | N/A | N/A |
| `MirTerminator` | `Jump` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirTerminator` | `Branch` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirTerminator` | `Return` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirTerminator` | `Unreachable` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `KernelRule` | `IntervalContains` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `IntervalAdd` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `CongruenceAdd` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `LinearCombination` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `BoundsIndexSafe` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `OctagonTriangle` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `InductionTermination` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `EqualSubst` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `FarkasUnsat (3-way Rust+Py+Taut)` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `EufUnsat (3-way Rust+Py+Taut)` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `BvBoundsUnsat (3-way Rust+Py+Taut)` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `ResolutionUnsat (3-way Rust+Py+Taut)` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `AletheUnsat (3-way Rust+Py+Taut L1 zero-solver)` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |
| `KernelRule` | `SmtCertIntegrity (L1 SHA-256 + Alethe)` | FULL | N/A | N/A | FULL | N/A | N/A | N/A | N/A | N/A |

## Explicit Gap & Partial Coverage Ledger

Every single non-`FULL`, non-`N/A` cell is listed verbatim below so no blind spot can hide:

| # | Severity | Section | Construct | Layer | Reason / Roadmap |
| ---: | :---: | :--- | :--- | :--- | :--- |
| 1 | **PARTIAL** | `Item` | `Record` | Wasm Direct | scalar/MVP WasmDirect omits heap-allocated records (use LLVM wasm32 AOT) |
| 2 | **PARTIAL** | `Item` | `Enum` | Wasm Direct | scalar/MVP WasmDirect omits algebraic enums (use LLVM wasm32 AOT) |
| 3 | **PARTIAL** | `Item` | `Interface` | Wasm Direct | generic/interface dispatch requires LLVM wasm32 AOT |
| 4 | **PARTIAL** | `Item` | `Impl` | Wasm Direct | monomorphized methods lowered by prepare_program_for_codegen |
| 5 | **PARTIAL** | `Item` | `ExternFn` | MIR Lower | opaque FFI call lowers to MirInst::Call (uninterpreted) |
| 6 | **PARTIAL** | `Item` | `ExternFn` | MIR M5 Verify | modeled via declared requires/ensures FFI boundary contracts |
| 7 | **PARTIAL** | `Item` | `Bitfield` | MIR Lower | lowers via bitmask helper ops |
| 8 | **PARTIAL** | `Item` | `Bitfield` | MIR M5 Verify | AST verifier proves bit-width fit; M5 bitfield packing planned |
| 9 | **PARTIAL** | `Item` | `Bitfield` | Wasm Direct | use LLVM wasm32 AOT for packed bitfields |
| 10 | **PARTIAL** | `Item` | `Bitfield` | LLVM TV | verified through lowered shift/mask ops |
| 11 | **PARTIAL** | `Item` | `Union` | MIR Lower | unsafe FFI union outside pure MIR subset |
| 12 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR Lower | dynamic vtable dispatch lowers to MirInst::Unsupported in pure MIR |
| 13 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR M5 Verify | AST verifier enforces Liskov interface contracts; M5 skips dyn |
| 14 | **PARTIAL** | `TypeExpr` | `Dyn` | Wasm Direct | use LLVM wasm32 AOT for dyn trait objects |
| 15 | **PARTIAL** | `TypeExpr` | `Dyn` | LLVM TV | vtable call outside scalar TV subset |
| 16 | **PARTIAL** | `TypeExpr` | `Tuple` | Wasm Direct | MVP WasmDirect is scalar-only (use LLVM wasm32 AOT) |
| 17 | **PARTIAL** | `TypeExpr` | `Fn` | MIR Lower | first-class closures lower to MirInst::Unsupported (P2-7 expands M5) |
| 18 | **PARTIAL** | `TypeExpr` | `Fn` | MIR M5 Verify | AST verifies higher-order effect/type rules; M5 closures planned in P2-7 |
| 19 | **PARTIAL** | `TypeExpr` | `Fn` | Wasm Direct | indirect calls omitted in MVP WasmDirect (use LLVM wasm32 AOT) |
| 20 | **PARTIAL** | `TypeExpr` | `Fn` | LLVM TV | indirect function calls outside scalar TV |
| 21 | **PARTIAL** | `TypeExpr` | `Array` | Wasm Direct | use LLVM wasm32 AOT for fixed stack arrays |
| 22 | **PARTIAL** | `ScalarKind` | `F16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 F16 SMT sort uses F32 promotion |
| 23 | **PARTIAL** | `ScalarKind` | `F16` | MIR Lower | promoted to MirType::Float (f64) |
| 24 | **PARTIAL** | `ScalarKind` | `F16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 25 | **PARTIAL** | `ScalarKind` | `F16` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for F16) |
| 26 | **PARTIAL** | `ScalarKind` | `F16` | LLVM TV | TV covers F64/F32 |
| 27 | **PARTIAL** | `ScalarKind` | `BF16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 BF16 SMT sort uses F32 promotion |
| 28 | **PARTIAL** | `ScalarKind` | `BF16` | MIR Lower | promoted to MirType::Float (f64) |
| 29 | **PARTIAL** | `ScalarKind` | `BF16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 30 | **PARTIAL** | `ScalarKind` | `BF16` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for BF16) |
| 31 | **PARTIAL** | `ScalarKind` | `BF16` | LLVM TV | TV covers F64/F32 |
| 32 | **PARTIAL** | `SimdKind` | `F16x8` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 33 | **PARTIAL** | `SimdKind` | `F16x8` | Wasm Direct | Wasm SIMD128 uses scalar/f32 fallback for f16x8 |
| 34 | **PARTIAL** | `SimdKind` | `F32x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 35 | **PARTIAL** | `SimdKind` | `F32x8` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 36 | **PARTIAL** | `SimdKind` | `F32x8` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 37 | **PARTIAL** | `SimdKind` | `F64x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 38 | **PARTIAL** | `SimdKind` | `F64x4` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 39 | **PARTIAL** | `SimdKind` | `I32x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 40 | **PARTIAL** | `SimdKind` | `I64x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 41 | **PARTIAL** | `SimdKind` | `I64x4` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 42 | **PARTIAL** | `SimdKind` | `U8x16` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 43 | **PARTIAL** | `Stmt` | `LetTuple` | Wasm Direct | MVP WasmDirect omits tuple destructuring (use LLVM wasm32 AOT) |
| 44 | **PARTIAL** | `Stmt` | `Mutate` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 45 | **PARTIAL** | `Stmt` | `Phase` | MIR Lower | protocol phase transitions verified by AST + L2 model checker |
| 46 | **PARTIAL** | `Stmt` | `Phase` | MIR M5 Verify | AST + L2 state-machine verifier covers phase transitions |
| 47 | **PARTIAL** | `Stmt` | `Phase` | Wasm Direct | use LLVM wasm32 AOT for protocol phases |
| 48 | **PARTIAL** | `Stmt` | `For` | Wasm Direct | MVP WasmDirect supports while loops; range for-loop lowering planned |
| 49 | **PARTIAL** | `Stmt` | `Defer` | Wasm Direct | use LLVM wasm32 AOT for defer cleanup |
| 50 | **PARTIAL** | `ExprKind` | `Str` | MIR M5 Verify | AST checks Text refinements; MIR M5 treats Text opaquely |
| 51 | **PARTIAL** | `ExprKind` | `Str` | Wasm Direct | MVP WasmDirect omits heap strings (use LLVM wasm32 AOT) |
| 52 | **PARTIAL** | `ExprKind` | `Str` | LLVM TV | scalar/List/Enum TV subset omits heap strings |
| 53 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR Lower | monomorphized before codegen; un-monomorphized MIR generic call uses fallback |
| 54 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR M5 Verify | generic monomorph M5 expansion planned in P2-7 |
| 55 | **PARTIAL** | `ExprKind` | `GenericInst` | Wasm Direct | monomorphized by prepare_program_for_codegen |
| 56 | **PARTIAL** | `ExprKind` | `GenericInst` | LLVM TV | verified after monomorphization |
| 57 | **PARTIAL** | `ExprKind` | `Field` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 58 | **PARTIAL** | `ExprKind` | `TupleIndex` | Wasm Direct | MVP WasmDirect omits tuples (use LLVM wasm32 AOT) |
| 59 | **PARTIAL** | `ExprKind` | `Index` | Wasm Direct | MVP WasmDirect omits heap lists (use LLVM wasm32 AOT) |
| 60 | **PARTIAL** | `ExprKind` | `Try (?)` | Wasm Direct | MVP WasmDirect omits algebraic Result/Option (use LLVM wasm32 AOT) |
| 61 | **PARTIAL** | `ExprKind` | `Range (..)` | MIR M5 Verify | used in for-loops, slices, quantifiers |
| 62 | **PARTIAL** | `ExprKind` | `Range (..)` | Wasm Direct | MVP WasmDirect uses while loops |
| 63 | **PARTIAL** | `ExprKind` | `Lambda` | MIR Lower | pure local capture-by-value closures lower directly to SSA MIR; escaping higher-order closures fail-closed to Unsupported |
| 64 | **PARTIAL** | `ExprKind` | `Lambda` | MIR M5 Verify | M5 verifies pure local capture-by-value closures; escaping higher-order closures checked by AST |
| 65 | **PARTIAL** | `ExprKind` | `Lambda` | Wasm Direct | MVP WasmDirect omits closures (use LLVM wasm32 AOT) |
| 66 | **PARTIAL** | `ExprKind` | `Lambda` | LLVM TV | closures outside scalar TV |
| 67 | **PARTIAL** | `ExprKind` | `RecordLit` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 68 | **PARTIAL** | `ExprKind` | `RecordUpdate` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 69 | **PARTIAL** | `ExprKind` | `Tuple` | Wasm Direct | MVP WasmDirect omits tuples (use LLVM wasm32 AOT) |
| 70 | **PARTIAL** | `ExprKind` | `List` | Wasm Direct | MVP WasmDirect omits heap lists (use LLVM wasm32 AOT) |
| 71 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | Wasm Direct | MVP WasmDirect omits heap/stack arrays |
| 72 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | MIR M5 Verify | AST proves infallible casts statically |
| 73 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | Wasm Direct | MVP WasmDirect supports scalar casts |
| 74 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | LLVM TV | infallible casts verified as Cast |
| 75 | **PARTIAL** | `ExprKind` | `Unsafe` | MIR M5 Verify | unsafe FFI operations excluded from pure MIR soundness guarantees |
| 76 | **PARTIAL** | `ExprKind` | `Unsafe` | LLVM TV | safe ops inside unsafe block verified |
| 77 | **PARTIAL** | `ExprKind` | `Match` | Wasm Direct | MVP WasmDirect omits match (use LLVM wasm32 AOT) |
| 78 | **PARTIAL** | `ExprKind` | `Await` | MIR Lower | async coroutine suspension excluded from synchronous MIR |
| 79 | **PARTIAL** | `ExprKind` | `Await` | MIR M5 Verify | structured concurrency checked by AST + L2 DPOR model checker |
| 80 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | MIR M5 Verify | bounded integer quantifiers supported in AST L0/L1 SMT; MIR M5 quantifier lifting planned |
| 81 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | L0 Kernel Cert | unrolled bounded quantifiers produce L0 witnesses; unbounded quantifiers go to L1 SMT |
| 82 | **PARTIAL** | `Pattern` | `Wildcard (_)` | Wasm Direct | MVP WasmDirect omits match |
| 83 | **PARTIAL** | `Pattern` | `Int` | Wasm Direct | MVP WasmDirect omits match |
| 84 | **PARTIAL** | `Pattern` | `Bool` | Wasm Direct | MVP WasmDirect omits match |
| 85 | **PARTIAL** | `Pattern` | `Str` | MIR M5 Verify | MIR M5 treats Text opaquely |
| 86 | **PARTIAL** | `Pattern` | `Str` | Wasm Direct | MVP WasmDirect omits strings/match |
| 87 | **PARTIAL** | `Pattern` | `Str` | LLVM TV | string match outside scalar TV |
| 88 | **PARTIAL** | `Pattern` | `Ident` | Wasm Direct | MVP WasmDirect omits match |
| 89 | **PARTIAL** | `Pattern` | `Variant` | Wasm Direct | MVP WasmDirect omits enums |
| 90 | **PARTIAL** | `Pattern` | `VariantMulti` | Wasm Direct | MVP WasmDirect omits enums |
| 91 | **PARTIAL** | `Pattern` | `Tuple` | Wasm Direct | MVP WasmDirect omits tuples |
| 92 | **PARTIAL** | `Pattern` | `Record` | Wasm Direct | MVP WasmDirect omits records |
| 93 | **PARTIAL** | `Pattern` | `Range` | Wasm Direct | MVP WasmDirect omits match |
| 94 | **PARTIAL** | `Pattern` | `Bind (@)` | Wasm Direct | MVP WasmDirect omits match |
| 95 | **PARTIAL** | `BinOp` | `MatMul (@)` | MIR Lower | Matrix/Tensor GPU operator lowered via runtime/GPU pipeline |
| 96 | **PARTIAL** | `BinOp` | `Concat (++)` | MIR M5 Verify | MIR lowers Concat; M5 models strings/lists opaquely |
| 97 | **PARTIAL** | `BinOp` | `Concat (++)` | Wasm Direct | MVP WasmDirect omits heap strings/lists |
| 98 | **PARTIAL** | `BinOp` | `Concat (++)` | LLVM TV | heap concat outside scalar TV |
| 99 | **PARTIAL** | `MirInst` | `ConstText` | MIR M5 Verify | opaque in M5 |
| 100 | **PARTIAL** | `MirInst` | `ConstText` | LLVM AOT | AST->LLVM fallback |
| 101 | **PARTIAL** | `MirInst` | `ConstText` | LLVM TV | scalar TV |
| 102 | **PARTIAL** | `MirInst` | `MethodCall` | LLVM AOT | AST->LLVM fallback |
| 103 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 104 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | MIR Oracle | promoted to f64 in MIR |
| 105 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 106 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 107 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | MIR Oracle | promoted to f64 in MIR |
| 108 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 109 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 110 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | MIR Oracle | promoted to f64 in MIR |
| 111 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 112 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 113 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | MIR Oracle | promoted to f64 in MIR |
| 114 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 115 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 116 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | MIR Oracle | promoted to f64 in MIR |
| 117 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 118 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 119 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | MIR Oracle | promoted to f64 in MIR |
| 120 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 121 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 122 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | MIR Oracle | promoted to f64 in MIR |
| 123 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 124 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 125 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | MIR Oracle | promoted to f64 in MIR |
| 126 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 127 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 128 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | MIR Oracle | promoted to f64 in MIR |
| 129 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 130 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 131 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | MIR Oracle | promoted to f64 in MIR |
| 132 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 133 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 134 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 135 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 136 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 137 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | MIR Oracle | promoted to f64 in MIR |
| 138 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 139 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 140 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | MIR Oracle | promoted to f64 in MIR |
| 141 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 142 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 143 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | MIR Oracle | promoted to f64 in MIR |
| 144 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 145 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 146 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | MIR Oracle | promoted to f64 in MIR |
| 147 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 148 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 149 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | MIR Oracle | promoted to f64 in MIR |
| 150 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 151 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 152 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | MIR Oracle | promoted to f64 in MIR |
| 153 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 154 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 155 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | MIR Oracle | promoted to f64 in MIR |
| 156 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 157 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 158 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | MIR Oracle | promoted to f64 in MIR |
| 159 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 160 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 161 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | MIR Oracle | promoted to f64 in MIR |
| 162 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 163 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 164 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | MIR Oracle | promoted to f64 in MIR |
| 165 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 166 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 167 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 168 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 169 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L0 Kernel Cert | constant/interval bounds certified; full IEEE-754 uses L1 QF_FP |
| 170 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L1 Alethe | Alethe zero-solver checker covers QF_LIA/EUF/Prop; IEEE-754 QF_FP uses Z3/cvc5 L1 |
| 171 | **PARTIAL** | `Verification Property` | `Single-Source MIR -> LLVM AOT Codegen` | LLVM TV | live by default for pure scalar, control-flow, float, stack-record, stack-tuple, stack-enum & local-list fns; RC/async/FFI fail-closed to AST emitter |
| 172 | **PARTIAL** | `GPU × Backend` | `Half/Mixed Precision (`Float16`, `BFloat16`, `Float32`)` | WGSL | f16 requires shader-f16 extension; bf16 emulated |
| 173 | **PARTIAL** | `GPU × Backend` | `Subgroup / Warp Reductions (`gpu_simd_add` / shuffle)` | WGSL | subgroup extension or shared-memory fallback |
| 174 | **PARTIAL** | `GPU × Backend` | ``@gpu.graph` Horizontal/Vertical SRAM Tile Fusion` | WGSL | kernel-level WebGPU; tile fusion targets Metal/CUDA/TPU |
| 175 | **PARTIAL** | `GPU × Backend` | ``@gpu.graph` Horizontal/Vertical SRAM Tile Fusion` | SPIR-V | auto-tiled GLSL compute |
