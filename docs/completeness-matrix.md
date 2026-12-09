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
- **Explicitly Tracked Open Items**: `0` `GAP`, `217` `PARTIAL` (zero silent omissions)

### Coverage by Pipeline Layer

| Layer | Full | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| AST Verify | 144 | 4 | 0 | 29 | 97.3% (144/148) |
| MIR Lower | 122 | 25 | 0 | 30 | 83.0% (122/147) |
| MIR M5 Verify | 107 | 32 | 0 | 38 | 77.0% (107/139) |
| L0 Kernel Cert | 111 | 1 | 0 | 65 | 99.1% (111/112) |
| LLVM AOT | 144 | 2 | 0 | 31 | 98.6% (144/146) |
| Cranelift JIT | 119 | 0 | 0 | 58 | 100.0% (119/119) |
| Wasm Direct | 66 | 48 | 0 | 63 | 57.9% (66/114) |
| LLVM TV | 100 | 31 | 0 | 46 | 76.3% (100/131) |
| Overflow Guard | 40 | 0 | 0 | 137 | 100.0% (40/40) |

### Coverage by Language / IR / SIMD / Proof Enum Family

| Enum Family | Full Cells | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `AssignOp` | 86 | 0 | 0 | 4 | 100.0% (86/86) |
| `BinOp` | 162 | 4 | 0 | 23 | 97.6% (162/166) |
| `ExprKind` | 186 | 48 | 0 | 90 | 79.5% (186/234) |
| `Item` | 66 | 12 | 0 | 57 | 84.6% (66/78) |
| `KernelRule` | 28 | 0 | 0 | 98 | 100.0% (28/28) |
| `MirInst` | 91 | 8 | 0 | 126 | 91.9% (91/99) |
| `MirTerminator` | 16 | 0 | 0 | 20 | 100.0% (16/16) |
| `Pattern` | 71 | 16 | 0 | 12 | 81.6% (71/87) |
| `ScalarKind` | 88 | 12 | 0 | 8 | 88.0% (88/100) |
| `SimdKind` | 24 | 11 | 0 | 28 | 68.6% (24/35) |
| `Stmt` | 85 | 17 | 0 | 24 | 83.3% (85/102) |
| `TypeExpr` | 25 | 15 | 0 | 5 | 62.5% (25/40) |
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
| IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`) | FULL | PARTIAL | FULL | PARTIAL | N/A | N/A | PARTIAL | FULL |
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
| `Item` | `Impl` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Item` | `Fn` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Item` | `ExternFn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Bitfield` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
| `Item` | `Union` | FULL | PARTIAL | N/A | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Const` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Named` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Dyn` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Tuple` | PARTIAL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Fn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Array` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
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
| `ScalarKind` | `F32` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | FULL | N/A |
| `ScalarKind` | `F64` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | FULL | N/A |
| `SimdKind` | `F16x8` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `F32x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | FULL | N/A | N/A |
| `SimdKind` | `F32x8` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `F64x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `I32x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | FULL | N/A | N/A |
| `SimdKind` | `I64x4` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `SimdKind` | `U8x16` | FULL | PARTIAL | N/A | N/A | FULL | FULL | FULL | N/A | N/A |
| `Stmt` | `Let` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `LetTuple` | PARTIAL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `Stmt` | `Assign` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `Return` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Assert` | FULL | FULL | PARTIAL | FULL | N/A | N/A | N/A | N/A | N/A |
| `Stmt` | `Mutate` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
| `Stmt` | `Phase` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | N/A | N/A |
| `Stmt` | `While` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `For` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
| `Stmt` | `Break` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Continue` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Defer` | FULL | PARTIAL | N/A | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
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
| `ExprKind` | `Float` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Bool` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Str` | FULL | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Ident` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Binary` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Unary` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Call` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `GenericInst` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Field` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `TupleIndex` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Index` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `Try (?)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Range (..)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | N/A | N/A |
| `ExprKind` | `Lambda` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `RecordLit` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `RecordUpdate` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `List` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `ExprKind` | `ArrayRepeat` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `Cast (as)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `TryCast (as?)` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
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
| `ExprKind` | `UnitValue (SI units)` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
| `Pattern` | `Wildcard (_)` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Int` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Bool` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Str` | FULL | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `Pattern` | `Ident` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Variant` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `VariantMulti` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `Pattern` | `Record` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `Pattern` | `Range` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Pattern` | `Bind (@)` | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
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
| `MirInst` | `ConstFloat` | N/A | FULL | PARTIAL | N/A | FULL | N/A | N/A | FULL | N/A |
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
| `MirInst` | `AllocTuple` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `TupleLoad` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `AllocList` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `FieldLoad` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `FieldStore` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `Call` | N/A | FULL | FULL | N/A | FULL | N/A | N/A | FULL | N/A |
| `MirInst` | `MethodCall` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | PARTIAL | N/A |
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
| 4 | **PARTIAL** | `Item` | `Impl` | MIR M5 Verify | M5 covers concrete impl methods; generic monomorphized impls in Wave 3 (P2-7) |
| 5 | **PARTIAL** | `Item` | `Impl` | Wasm Direct | monomorphized methods lowered by prepare_program_for_codegen |
| 6 | **PARTIAL** | `Item` | `ExternFn` | MIR Lower | opaque FFI call lowers to MirInst::Call (uninterpreted) |
| 7 | **PARTIAL** | `Item` | `ExternFn` | MIR M5 Verify | modeled via declared requires/ensures FFI boundary contracts |
| 8 | **PARTIAL** | `Item` | `Bitfield` | MIR Lower | lowers via bitmask helper ops |
| 9 | **PARTIAL** | `Item` | `Bitfield` | MIR M5 Verify | AST verifier proves bit-width fit; M5 bitfield packing planned |
| 10 | **PARTIAL** | `Item` | `Bitfield` | Wasm Direct | use LLVM wasm32 AOT for packed bitfields |
| 11 | **PARTIAL** | `Item` | `Bitfield` | LLVM TV | verified through lowered shift/mask ops |
| 12 | **PARTIAL** | `Item` | `Union` | MIR Lower | unsafe FFI union outside pure MIR subset |
| 13 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR Lower | dynamic vtable dispatch lowers to MirInst::Unsupported in pure MIR |
| 14 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR M5 Verify | AST verifier enforces Liskov interface contracts; M5 skips dyn |
| 15 | **PARTIAL** | `TypeExpr` | `Dyn` | Wasm Direct | use LLVM wasm32 AOT for dyn trait objects |
| 16 | **PARTIAL** | `TypeExpr` | `Dyn` | LLVM TV | vtable call outside scalar TV subset |
| 17 | **PARTIAL** | `TypeExpr` | `Tuple` | AST Verify | type-checked & destructured; TupleIndex (`result.0`) AST SMT encoding uses MIR M5 |
| 18 | **PARTIAL** | `TypeExpr` | `Tuple` | Wasm Direct | MVP WasmDirect is scalar-only (use LLVM wasm32 AOT) |
| 19 | **PARTIAL** | `TypeExpr` | `Tuple` | LLVM TV | LLVM TV covers scalar/List/Enum; Tuple TV planned |
| 20 | **PARTIAL** | `TypeExpr` | `Fn` | MIR Lower | first-class closures lower to MirInst::Unsupported (P2-7 expands M5) |
| 21 | **PARTIAL** | `TypeExpr` | `Fn` | MIR M5 Verify | AST verifies higher-order effect/type rules; M5 closures planned in P2-7 |
| 22 | **PARTIAL** | `TypeExpr` | `Fn` | Wasm Direct | indirect calls omitted in MVP WasmDirect (use LLVM wasm32 AOT) |
| 23 | **PARTIAL** | `TypeExpr` | `Fn` | LLVM TV | indirect function calls outside scalar TV |
| 24 | **PARTIAL** | `TypeExpr` | `Array` | MIR Lower | fixed-size stack array lowers via List/ArrayRepeat subset |
| 25 | **PARTIAL** | `TypeExpr` | `Array` | MIR M5 Verify | AST verifies fixed bounds; M5 fixed-array specialization planned |
| 26 | **PARTIAL** | `TypeExpr` | `Array` | Wasm Direct | use LLVM wasm32 AOT for fixed stack arrays |
| 27 | **PARTIAL** | `TypeExpr` | `Array` | LLVM TV | List TV supported; fixed Array TV planned |
| 28 | **PARTIAL** | `ScalarKind` | `F16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 F16 SMT sort uses F32 promotion |
| 29 | **PARTIAL** | `ScalarKind` | `F16` | MIR Lower | promoted to MirType::Float (f64) |
| 30 | **PARTIAL** | `ScalarKind` | `F16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 31 | **PARTIAL** | `ScalarKind` | `F16` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for F16) |
| 32 | **PARTIAL** | `ScalarKind` | `F16` | LLVM TV | TV covers F64/F32 |
| 33 | **PARTIAL** | `ScalarKind` | `BF16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 BF16 SMT sort uses F32 promotion |
| 34 | **PARTIAL** | `ScalarKind` | `BF16` | MIR Lower | promoted to MirType::Float (f64) |
| 35 | **PARTIAL** | `ScalarKind` | `BF16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 36 | **PARTIAL** | `ScalarKind` | `BF16` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for BF16) |
| 37 | **PARTIAL** | `ScalarKind` | `BF16` | LLVM TV | TV covers F64/F32 |
| 38 | **PARTIAL** | `ScalarKind` | `F32` | MIR M5 Verify | AST verifier proves QF_FP Float32; MIR M5 uses f64 approximation |
| 39 | **PARTIAL** | `ScalarKind` | `F64` | MIR M5 Verify | AST verifier proves QF_FP Float64; MIR M5 uses Real/FP subset |
| 40 | **PARTIAL** | `SimdKind` | `F16x8` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 41 | **PARTIAL** | `SimdKind` | `F16x8` | Wasm Direct | Wasm SIMD128 uses scalar/f32 fallback for f16x8 |
| 42 | **PARTIAL** | `SimdKind` | `F32x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 43 | **PARTIAL** | `SimdKind` | `F32x8` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 44 | **PARTIAL** | `SimdKind` | `F32x8` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 45 | **PARTIAL** | `SimdKind` | `F64x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 46 | **PARTIAL** | `SimdKind` | `F64x4` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 47 | **PARTIAL** | `SimdKind` | `I32x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 48 | **PARTIAL** | `SimdKind` | `I64x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 49 | **PARTIAL** | `SimdKind` | `I64x4` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 50 | **PARTIAL** | `SimdKind` | `U8x16` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 51 | **PARTIAL** | `Stmt` | `LetTuple` | AST Verify | type-checked; tuple-literal equality premise propagation to L1 SMT planned |
| 52 | **PARTIAL** | `Stmt` | `LetTuple` | Wasm Direct | MVP WasmDirect omits tuple destructuring (use LLVM wasm32 AOT) |
| 53 | **PARTIAL** | `Stmt` | `LetTuple` | LLVM TV | tuple destructuring outside scalar TV subset |
| 54 | **PARTIAL** | `Stmt` | `Assert` | MIR M5 Verify | AST proves assertions statically; MIR M3 omits runtime-erased assert stmts |
| 55 | **PARTIAL** | `Stmt` | `Mutate` | MIR Lower | scoped mutate invariants verified in AST; MIR lowers body updates |
| 56 | **PARTIAL** | `Stmt` | `Mutate` | MIR M5 Verify | AST verifies record where-clause restoration at mutate exit |
| 57 | **PARTIAL** | `Stmt` | `Mutate` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 58 | **PARTIAL** | `Stmt` | `Mutate` | LLVM TV | record mutate outside scalar TV subset |
| 59 | **PARTIAL** | `Stmt` | `Phase` | MIR Lower | protocol phase transitions verified by AST + L2 model checker |
| 60 | **PARTIAL** | `Stmt` | `Phase` | MIR M5 Verify | AST + L2 state-machine verifier covers phase transitions |
| 61 | **PARTIAL** | `Stmt` | `Phase` | Wasm Direct | use LLVM wasm32 AOT for protocol phases |
| 62 | **PARTIAL** | `Stmt` | `For` | MIR M5 Verify | range for-loops lower to MIR CFG; iterator/collection M5 loops in progress |
| 63 | **PARTIAL** | `Stmt` | `For` | Wasm Direct | MVP WasmDirect supports while loops; range for-loop lowering planned |
| 64 | **PARTIAL** | `Stmt` | `For` | LLVM TV | while loops covered by TV; for-loop desugar TV planned |
| 65 | **PARTIAL** | `Stmt` | `Defer` | MIR Lower | defer cleanup blocks lower in codegen; pure MIR omits side-effect defer |
| 66 | **PARTIAL** | `Stmt` | `Defer` | Wasm Direct | use LLVM wasm32 AOT for defer cleanup |
| 67 | **PARTIAL** | `Stmt` | `Defer` | LLVM TV | resource cleanup outside pure scalar TV |
| 68 | **PARTIAL** | `ExprKind` | `Float` | MIR M5 Verify | AST proves IEEE-754 QF_FP; MIR M5 uses f64 subset |
| 69 | **PARTIAL** | `ExprKind` | `Str` | MIR M5 Verify | AST checks Text refinements; MIR M5 treats Text opaquely |
| 70 | **PARTIAL** | `ExprKind` | `Str` | Wasm Direct | MVP WasmDirect omits heap strings (use LLVM wasm32 AOT) |
| 71 | **PARTIAL** | `ExprKind` | `Str` | LLVM TV | scalar/List/Enum TV subset omits heap strings |
| 72 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR Lower | monomorphized before codegen; un-monomorphized MIR generic call uses fallback |
| 73 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR M5 Verify | generic monomorph M5 expansion planned in P2-7 |
| 74 | **PARTIAL** | `ExprKind` | `GenericInst` | Wasm Direct | monomorphized by prepare_program_for_codegen |
| 75 | **PARTIAL** | `ExprKind` | `GenericInst` | LLVM TV | verified after monomorphization |
| 76 | **PARTIAL** | `ExprKind` | `Field` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 77 | **PARTIAL** | `ExprKind` | `TupleIndex` | Wasm Direct | MVP WasmDirect omits tuples (use LLVM wasm32 AOT) |
| 78 | **PARTIAL** | `ExprKind` | `TupleIndex` | LLVM TV | tuple projection outside scalar TV |
| 79 | **PARTIAL** | `ExprKind` | `Index` | MIR M5 Verify | M5 checks List[Refined] element writes; general List read ensures in M3 planned in P2-7 |
| 80 | **PARTIAL** | `ExprKind` | `Index` | Wasm Direct | MVP WasmDirect omits heap lists (use LLVM wasm32 AOT) |
| 81 | **PARTIAL** | `ExprKind` | `Try (?)` | MIR M5 Verify | MIR lowers Result/Option `?`; M5 early-return refinement propagation in progress |
| 82 | **PARTIAL** | `ExprKind` | `Try (?)` | Wasm Direct | MVP WasmDirect omits algebraic Result/Option (use LLVM wasm32 AOT) |
| 83 | **PARTIAL** | `ExprKind` | `Try (?)` | LLVM TV | Result/Option `?` outside scalar TV |
| 84 | **PARTIAL** | `ExprKind` | `Range (..)` | MIR M5 Verify | used in for-loops, slices, quantifiers |
| 85 | **PARTIAL** | `ExprKind` | `Range (..)` | Wasm Direct | MVP WasmDirect uses while loops |
| 86 | **PARTIAL** | `ExprKind` | `Lambda` | MIR Lower | pure local capture-by-value closures lower directly to SSA MIR; escaping higher-order closures fail-closed to Unsupported |
| 87 | **PARTIAL** | `ExprKind` | `Lambda` | MIR M5 Verify | M5 verifies pure local capture-by-value closures; escaping higher-order closures checked by AST |
| 88 | **PARTIAL** | `ExprKind` | `Lambda` | Wasm Direct | MVP WasmDirect omits closures (use LLVM wasm32 AOT) |
| 89 | **PARTIAL** | `ExprKind` | `Lambda` | LLVM TV | closures outside scalar TV |
| 90 | **PARTIAL** | `ExprKind` | `RecordLit` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 91 | **PARTIAL** | `ExprKind` | `RecordUpdate` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 92 | **PARTIAL** | `ExprKind` | `RecordUpdate` | LLVM TV | record update outside scalar TV |
| 93 | **PARTIAL** | `ExprKind` | `Tuple` | Wasm Direct | MVP WasmDirect omits tuples (use LLVM wasm32 AOT) |
| 94 | **PARTIAL** | `ExprKind` | `Tuple` | LLVM TV | tuple literal outside scalar TV |
| 95 | **PARTIAL** | `ExprKind` | `List` | MIR M5 Verify | M5 checks List[Refined] element refinements; general List literal len ensures in M3 planned in P2-7 |
| 96 | **PARTIAL** | `ExprKind` | `List` | Wasm Direct | MVP WasmDirect omits heap lists (use LLVM wasm32 AOT) |
| 97 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | MIR Lower | fixed array repeat lowers via List helper |
| 98 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | MIR M5 Verify | AST checks bounds; M5 fixed-array specialization planned |
| 99 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | Wasm Direct | MVP WasmDirect omits heap/stack arrays |
| 100 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | LLVM TV | outside scalar TV |
| 101 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | MIR Lower | infallible try-cast elided via HIR; fallible runtime cast lowers to Result/Option |
| 102 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | MIR M5 Verify | AST proves infallible casts statically |
| 103 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | Wasm Direct | MVP WasmDirect supports scalar casts |
| 104 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | LLVM TV | infallible casts verified as Cast |
| 105 | **PARTIAL** | `ExprKind` | `Unsafe` | MIR M5 Verify | unsafe FFI operations excluded from pure MIR soundness guarantees |
| 106 | **PARTIAL** | `ExprKind` | `Unsafe` | LLVM TV | safe ops inside unsafe block verified |
| 107 | **PARTIAL** | `ExprKind` | `Match` | Wasm Direct | MVP WasmDirect omits match (use LLVM wasm32 AOT) |
| 108 | **PARTIAL** | `ExprKind` | `Await` | MIR Lower | async coroutine suspension excluded from synchronous MIR |
| 109 | **PARTIAL** | `ExprKind` | `Await` | MIR M5 Verify | structured concurrency checked by AST + L2 DPOR model checker |
| 110 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | MIR M5 Verify | bounded integer quantifiers supported in AST L0/L1 SMT; MIR M5 quantifier lifting planned |
| 111 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | L0 Kernel Cert | unrolled bounded quantifiers produce L0 witnesses; unbounded quantifiers go to L1 SMT |
| 112 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | MIR Lower | SI unit literals desugar to scaled Int |
| 113 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | MIR M5 Verify | dimensional unit checking enforced in AST verifier |
| 114 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | Wasm Direct | desugared before codegen |
| 115 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | LLVM TV | verified as underlying Int |
| 116 | **PARTIAL** | `Pattern` | `Wildcard (_)` | Wasm Direct | MVP WasmDirect omits match |
| 117 | **PARTIAL** | `Pattern` | `Int` | Wasm Direct | MVP WasmDirect omits match |
| 118 | **PARTIAL** | `Pattern` | `Bool` | Wasm Direct | MVP WasmDirect omits match |
| 119 | **PARTIAL** | `Pattern` | `Str` | MIR M5 Verify | MIR M5 treats Text opaquely |
| 120 | **PARTIAL** | `Pattern` | `Str` | Wasm Direct | MVP WasmDirect omits strings/match |
| 121 | **PARTIAL** | `Pattern` | `Str` | LLVM TV | string match outside scalar TV |
| 122 | **PARTIAL** | `Pattern` | `Ident` | Wasm Direct | MVP WasmDirect omits match |
| 123 | **PARTIAL** | `Pattern` | `Variant` | Wasm Direct | MVP WasmDirect omits enums |
| 124 | **PARTIAL** | `Pattern` | `VariantMulti` | Wasm Direct | MVP WasmDirect omits enums |
| 125 | **PARTIAL** | `Pattern` | `Tuple` | Wasm Direct | MVP WasmDirect omits tuples |
| 126 | **PARTIAL** | `Pattern` | `Tuple` | LLVM TV | tuple match outside scalar TV |
| 127 | **PARTIAL** | `Pattern` | `Record` | Wasm Direct | MVP WasmDirect omits records |
| 128 | **PARTIAL** | `Pattern` | `Record` | LLVM TV | record match outside scalar TV |
| 129 | **PARTIAL** | `Pattern` | `Range` | Wasm Direct | MVP WasmDirect omits match |
| 130 | **PARTIAL** | `Pattern` | `Bind (@)` | Wasm Direct | MVP WasmDirect omits match |
| 131 | **PARTIAL** | `Pattern` | `Bind (@)` | LLVM TV | bind pattern outside scalar TV |
| 132 | **PARTIAL** | `BinOp` | `MatMul (@)` | MIR Lower | Matrix/Tensor GPU operator lowered via runtime/GPU pipeline |
| 133 | **PARTIAL** | `BinOp` | `Concat (++)` | MIR M5 Verify | MIR lowers Concat; M5 models strings/lists opaquely |
| 134 | **PARTIAL** | `BinOp` | `Concat (++)` | Wasm Direct | MVP WasmDirect omits heap strings/lists |
| 135 | **PARTIAL** | `BinOp` | `Concat (++)` | LLVM TV | heap concat outside scalar TV |
| 136 | **PARTIAL** | `MirInst` | `ConstFloat` | MIR M5 Verify | M5 f64 subset |
| 137 | **PARTIAL** | `MirInst` | `ConstText` | MIR M5 Verify | opaque in M5 |
| 138 | **PARTIAL** | `MirInst` | `ConstText` | LLVM AOT | AST->LLVM fallback |
| 139 | **PARTIAL** | `MirInst` | `ConstText` | LLVM TV | scalar TV |
| 140 | **PARTIAL** | `MirInst` | `AllocTuple` | LLVM TV | tuple TV |
| 141 | **PARTIAL** | `MirInst` | `TupleLoad` | LLVM TV | tuple TV |
| 142 | **PARTIAL** | `MirInst` | `MethodCall` | LLVM AOT | AST->LLVM fallback |
| 143 | **PARTIAL** | `MirInst` | `MethodCall` | LLVM TV | method TV |
| 144 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 145 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | MIR Oracle | promoted to f64 in MIR |
| 146 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 147 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 148 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | MIR Oracle | promoted to f64 in MIR |
| 149 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 150 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 151 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | MIR Oracle | promoted to f64 in MIR |
| 152 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 153 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 154 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | MIR Oracle | promoted to f64 in MIR |
| 155 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 156 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 157 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | MIR Oracle | promoted to f64 in MIR |
| 158 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 159 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 160 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | MIR Oracle | promoted to f64 in MIR |
| 161 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 162 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 163 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | MIR Oracle | promoted to f64 in MIR |
| 164 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 165 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 166 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | MIR Oracle | promoted to f64 in MIR |
| 167 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 168 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 169 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | MIR Oracle | promoted to f64 in MIR |
| 170 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 171 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 172 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | MIR Oracle | promoted to f64 in MIR |
| 173 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 174 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 175 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 176 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 177 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 178 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | MIR Oracle | promoted to f64 in MIR |
| 179 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 180 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 181 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | MIR Oracle | promoted to f64 in MIR |
| 182 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 183 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 184 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | MIR Oracle | promoted to f64 in MIR |
| 185 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 186 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 187 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | MIR Oracle | promoted to f64 in MIR |
| 188 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 189 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 190 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | MIR Oracle | promoted to f64 in MIR |
| 191 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 192 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 193 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | MIR Oracle | promoted to f64 in MIR |
| 194 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 195 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 196 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | MIR Oracle | promoted to f64 in MIR |
| 197 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 198 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 199 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | MIR Oracle | promoted to f64 in MIR |
| 200 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 201 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 202 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | MIR Oracle | promoted to f64 in MIR |
| 203 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 204 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 205 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | MIR Oracle | promoted to f64 in MIR |
| 206 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 207 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 208 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 209 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 210 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L0 Kernel Cert | constant/interval bounds certified; full IEEE-754 uses L1 QF_FP |
| 211 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L1 Alethe | Alethe zero-solver checker covers QF_LIA/EUF/Prop; IEEE-754 QF_FP uses Z3/cvc5 L1 |
| 212 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | MIR M5 | f64 subset |
| 213 | **PARTIAL** | `Verification Property` | `Single-Source MIR -> LLVM AOT Codegen` | LLVM TV | live by default for pure scalar, control-flow, float, stack-record, stack-tuple, stack-enum & local-list fns; RC/async/FFI fail-closed to AST emitter |
| 214 | **PARTIAL** | `GPU × Backend` | `Half/Mixed Precision (`Float16`, `BFloat16`, `Float32`)` | WGSL | f16 requires shader-f16 extension; bf16 emulated |
| 215 | **PARTIAL** | `GPU × Backend` | `Subgroup / Warp Reductions (`gpu_simd_add` / shuffle)` | WGSL | subgroup extension or shared-memory fallback |
| 216 | **PARTIAL** | `GPU × Backend` | ``@gpu.graph` Horizontal/Vertical SRAM Tile Fusion` | WGSL | kernel-level WebGPU; tile fusion targets Metal/CUDA/TPU |
| 217 | **PARTIAL** | `GPU × Backend` | ``@gpu.graph` Horizontal/Vertical SRAM Tile Fusion` | SPIR-V | auto-tiled GLSL compute |
