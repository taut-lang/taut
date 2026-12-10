# Taut Exhaustive Capability & Completeness Matrix (Auditor v2)

> **Machine-Generated & Compiler-Enforced** (`taut audit-completeness --write-doc docs/completeness-matrix.md`)
>
> Generated from exhaustive zero-wildcard Rust `match` tables (`#[deny(unreachable_patterns)]`) in `crates/taut-verify/src/completeness.rs` and the Layer-2 MIR pairwise covering array in `crates/taut-verify/src/pairwise.rs` (`D-16`).
> Adding any new AST, Type, Scalar, SIMD, MIR, or Proof-Kernel variant fails compilation until every pipeline layer is explicitly accounted for.

## Executive Scorecard

- **Exhaustive Enum Variants Audited**: `182` across 13 core compiler/SIMD/proof enums (`1638` layer cells)
- **Combinatorial `ScalarKind × Op` Matrix**: `188` `(type, op)` combinations (8 integer widths × 18 ops + 4 float widths × 11 ops)
- **Builtin Registry (`BUILTIN_DECLS`)**: `350` builtins (`10` Core, `48` GpuKernel, `292` StdIntrinsic; `350` JIT, `350` LLVM AOT, `224` Wasm32, `116` MIR Eval, `48` GPU; `0` zero-target anomalies)
- **Domain Attributes & Diagnostic Negative Controls**: `11` attribute namespaces + `9` live `compile_fail` diagnostic families (`E01xx`–`E09xx`)
- **GPU Subset × 6 Backends**: `6` capability families × 6 GPU targets (`MSL`, `CUDA`, `WGSL`, `SPIR-V`, `ROCm HIP`, `StableHLO`)
- **Layer-2 MIR 2-Way Pairwise Covering Array**: `146/146` legal 2-way pairs covered (`100.0%`) in `37` executable functions + `10` explicit mutual-exclusion negative controls
- **Cross-Cutting Verification Properties**: `19` property families × 8 proof/audit tiers
- **Explicitly Tracked Open Items**: `0` `GAP`, `120` `PARTIAL` (zero silent omissions)

### Coverage by Pipeline Layer

| Layer | Full | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| AST Verify | 147 | 2 | 0 | 33 | 98.7% (147/149) |
| MIR Lower | 132 | 19 | 0 | 31 | 87.4% (132/151) |
| MIR M5 Verify | 122 | 21 | 0 | 39 | 85.3% (122/143) |
| L0 Kernel Cert | 111 | 1 | 0 | 70 | 99.1% (111/112) |
| LLVM AOT | 149 | 1 | 0 | 32 | 99.3% (149/150) |
| Cranelift JIT | 149 | 1 | 0 | 32 | 99.3% (149/150) |
| Wasm Direct | 133 | 12 | 0 | 37 | 91.7% (133/145) |
| LLVM TV | 119 | 16 | 0 | 47 | 88.1% (119/135) |
| Overflow Guard | 40 | 0 | 0 | 142 | 100.0% (40/40) |

### Coverage by Language / IR / SIMD / Proof Enum Family

| Enum Family | Full Cells | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `AssignOp` | 86 | 0 | 0 | 4 | 100.0% (86/86) |
| `BinOp` | 163 | 3 | 0 | 23 | 98.2% (163/166) |
| `ExprKind` | 217 | 18 | 0 | 98 | 92.3% (217/235) |
| `Item` | 71 | 7 | 0 | 57 | 91.0% (71/78) |
| `KernelRule` | 28 | 0 | 0 | 98 | 100.0% (28/28) |
| `MirInst` | 155 | 14 | 0 | 92 | 91.7% (155/169) |
| `MirTerminator` | 24 | 0 | 0 | 12 | 100.0% (24/24) |
| `Pattern` | 85 | 2 | 0 | 12 | 97.7% (85/87) |
| `ScalarKind` | 92 | 8 | 0 | 8 | 92.0% (92/100) |
| `SimdKind` | 24 | 11 | 0 | 28 | 68.6% (24/35) |
| `Stmt` | 100 | 2 | 0 | 24 | 98.0% (100/102) |
| `TypeExpr` | 32 | 8 | 0 | 5 | 80.0% (32/40) |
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
| Half/Mixed Precision (`Float16`, `BFloat16`, `Float32`) | FULL | FULL | FULL | FULL | FULL | FULL |
| Subgroup / Warp Reductions (`gpu_simd_add` / shuffle) | FULL | FULL | FULL | FULL | FULL | FULL |
| `@gpu.graph` Horizontal/Vertical SRAM Tile Fusion | FULL | FULL | FULL | FULL | FULL | FULL |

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
| Comptime Match-Arm Expansion (`quote match_arms` / `comptime for`) & Exhaustiveness (`D-27`) | FULL | FULL | FULL | FULL | N/A | N/A | FULL | FULL |
| Declarative Bitfield Packing (`pack_bits[IntTy]`) & L0Fast Mutual-Inverse Proofs (`D-27`) | FULL | FULL | FULL | N/A | N/A | N/A | FULL | FULL |
| Unit-Enum `@derive(FromRepr, Name)` & Refutable `let ... else` Branch Narrowing (`D-27`) | FULL | FULL | FULL | FULL | N/A | N/A | FULL | FULL |

## Exhaustive Enum × Pipeline Layer Matrix

| Family | Variant | AST | MIR | M5 | L0 Cert | LLVM | JIT | Wasm | TV | OvGuard |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Item` | `Import` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `Macro` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `AttrDecl` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `ComptimeBlock` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `MacroCall` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `TypeAlias` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Item` | `Record` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Item` | `Enum` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Item` | `Interface` | FULL | N/A | N/A | FULL | FULL | FULL | PARTIAL | N/A | N/A |
| `Item` | `Impl` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Item` | `Fn` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Item` | `ExternFn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Bitfield` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `Item` | `Union` | FULL | PARTIAL | N/A | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Const` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Named` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Dyn` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `TypeExpr` | `Fn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Array` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ScalarKind` | `I8` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `I16` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `I32` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `I64` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U8` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U16` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U32` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U64` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `F16` | PARTIAL | PARTIAL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | N/A |
| `ScalarKind` | `BF16` | PARTIAL | PARTIAL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | N/A |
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
| `Stmt` | `LetTuple` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Assign` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `Return` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Assert` | FULL | FULL | FULL | FULL | N/A | N/A | N/A | N/A | N/A |
| `Stmt` | `Mutate` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `Phase` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | FULL | N/A | N/A |
| `Stmt` | `While` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `For` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `Break` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Continue` | FULL | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Defer` | FULL | FULL | N/A | N/A | FULL | FULL | FULL | FULL | N/A |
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
| `ExprKind` | `Str` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | N/A |
| `ExprKind` | `Ident` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Binary` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Unary` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ExprKind` | `Call` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `GenericInst` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | FULL | PARTIAL | N/A |
| `ExprKind` | `Field` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `TupleIndex` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Index` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Try (?)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Range (..)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | N/A | N/A |
| `ExprKind` | `Lambda` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ExprKind` | `RecordLit` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `RecordUpdate` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `List` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `ArrayRepeat` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Cast (as)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `TryCast (as?)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ExprKind` | `Unsafe` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | FULL |
| `ExprKind` | `Comptime` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `ComptimeIf` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `ComptimeFor` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `MacroCall` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `QuoteExpr` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `QuoteItems` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `QuoteMatchArms` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `If` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Match` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Block` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `ExprKind` | `Await` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | N/A | N/A | N/A |
| `ExprKind` | `Old` | FULL | N/A | FULL | FULL | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `Quantifier (forall/exists)` | FULL | N/A | PARTIAL | PARTIAL | N/A | N/A | N/A | N/A | N/A |
| `ExprKind` | `UnitValue (SI units)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Pattern` | `Wildcard (_)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Int` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Bool` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Str` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | N/A |
| `Pattern` | `Ident` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Variant` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `VariantMulti` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Tuple` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Record` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Range` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Pattern` | `Bind (@)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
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
| `BinOp` | `Concat (++)` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | N/A |
| `BinOp` | `BitOr (|)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `BitXor (^)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `BitAnd (&)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Shl (<<)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `Shr (>>)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `UnOp` | `Neg (-)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `UnOp` | `Not (!)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `UnOp` | `BitNot (~)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `ConstInt` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `ConstFloat` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `ConstBool` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `ConstText` | N/A | FULL | PARTIAL | N/A | FULL | FULL | FULL | PARTIAL | N/A |
| `MirInst` | `ConstUnit` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `LoadLocal` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `StoreLocal` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `UnaryOp` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | FULL |
| `MirInst` | `BinOp` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | FULL |
| `MirInst` | `LoadIndex` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `StoreIndex` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `CastInt` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `AllocRecord` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `AllocEnum` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `EnumTagEq` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `EnumFieldLoad` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `AllocTuple` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `TupleLoad` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `AllocList` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `FieldLoad` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `FieldStore` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `Call` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `MethodCall` | N/A | FULL | FULL | N/A | PARTIAL | PARTIAL | PARTIAL | FULL | N/A |
| `MirInst` | `RcMove` | N/A | FULL | N/A | N/A | FULL | FULL | N/A | N/A | N/A |
| `MirInst` | `AddrOfLocal (D-37)` | N/A | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `MirInst` | `MemLoad (D-37 width-typed)` | N/A | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `MirInst` | `MemStore (D-37 width-typed)` | N/A | FULL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `MirInst` | `Trap (runtime unreachable/match trap)` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `Unsupported (Fail-Closed sentinel)` | N/A | FULL | FULL | N/A | N/A | N/A | N/A | N/A | N/A |
| `MirTerminator` | `Jump` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirTerminator` | `Branch` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirTerminator` | `Return` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
| `MirTerminator` | `Unreachable` | N/A | FULL | FULL | N/A | FULL | FULL | FULL | FULL | N/A |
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
| 1 | **PARTIAL** | `Item` | `Interface` | Wasm Direct | generic/interface dispatch requires LLVM wasm32 AOT |
| 2 | **PARTIAL** | `Item` | `ExternFn` | MIR Lower | opaque FFI call lowers to MirInst::Call (uninterpreted) |
| 3 | **PARTIAL** | `Item` | `ExternFn` | MIR M5 Verify | modeled via declared requires/ensures FFI boundary contracts |
| 4 | **PARTIAL** | `Item` | `Bitfield` | MIR Lower | lowers via bitmask helper ops |
| 5 | **PARTIAL** | `Item` | `Bitfield` | MIR M5 Verify | AST verifier proves bit-width fit; M5 bitfield packing planned |
| 6 | **PARTIAL** | `Item` | `Bitfield` | LLVM TV | verified through lowered shift/mask ops |
| 7 | **PARTIAL** | `Item` | `Union` | MIR Lower | unsafe FFI union outside pure MIR subset |
| 8 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR Lower | dynamic vtable dispatch lowers to MirInst::Unsupported in pure MIR |
| 9 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR M5 Verify | AST verifier enforces Liskov interface contracts; M5 skips dyn |
| 10 | **PARTIAL** | `TypeExpr` | `Dyn` | Wasm Direct | use LLVM wasm32 AOT for dyn trait objects |
| 11 | **PARTIAL** | `TypeExpr` | `Dyn` | LLVM TV | vtable call outside scalar TV subset |
| 12 | **PARTIAL** | `TypeExpr` | `Fn` | MIR Lower | first-class closures lower to MirInst::Unsupported (P2-7 expands M5) |
| 13 | **PARTIAL** | `TypeExpr` | `Fn` | MIR M5 Verify | AST verifies higher-order effect/type rules; M5 closures planned in P2-7 |
| 14 | **PARTIAL** | `TypeExpr` | `Fn` | Wasm Direct | indirect calls omitted in MVP WasmDirect (use LLVM wasm32 AOT) |
| 15 | **PARTIAL** | `TypeExpr` | `Fn` | LLVM TV | indirect function calls outside scalar TV |
| 16 | **PARTIAL** | `ScalarKind` | `F16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 F16 SMT sort uses F32 promotion |
| 17 | **PARTIAL** | `ScalarKind` | `F16` | MIR Lower | promoted to MirType::Float (f64) |
| 18 | **PARTIAL** | `ScalarKind` | `F16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 19 | **PARTIAL** | `ScalarKind` | `F16` | LLVM TV | TV covers F64/F32 |
| 20 | **PARTIAL** | `ScalarKind` | `BF16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 BF16 SMT sort uses F32 promotion |
| 21 | **PARTIAL** | `ScalarKind` | `BF16` | MIR Lower | promoted to MirType::Float (f64) |
| 22 | **PARTIAL** | `ScalarKind` | `BF16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 23 | **PARTIAL** | `ScalarKind` | `BF16` | LLVM TV | TV covers F64/F32 |
| 24 | **PARTIAL** | `SimdKind` | `F16x8` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 25 | **PARTIAL** | `SimdKind` | `F16x8` | Wasm Direct | Wasm SIMD128 uses scalar/f32 fallback for f16x8 |
| 26 | **PARTIAL** | `SimdKind` | `F32x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 27 | **PARTIAL** | `SimdKind` | `F32x8` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 28 | **PARTIAL** | `SimdKind` | `F32x8` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 29 | **PARTIAL** | `SimdKind` | `F64x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 30 | **PARTIAL** | `SimdKind` | `F64x4` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 31 | **PARTIAL** | `SimdKind` | `I32x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 32 | **PARTIAL** | `SimdKind` | `I64x4` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 33 | **PARTIAL** | `SimdKind` | `I64x4` | Wasm Direct | 256-bit vector splits to 2x128-bit in Wasm SIMD128 |
| 34 | **PARTIAL** | `SimdKind` | `U8x16` | MIR Lower | SIMD vector intrinsics lower via LLVM/JIT vector ops |
| 35 | **PARTIAL** | `Stmt` | `Phase` | MIR Lower | protocol phase transitions verified by AST + L2 model checker |
| 36 | **PARTIAL** | `Stmt` | `Phase` | MIR M5 Verify | AST + L2 state-machine verifier covers phase transitions |
| 37 | **PARTIAL** | `ExprKind` | `Str` | MIR M5 Verify | AST checks Text refinements; MIR M5 treats Text opaquely |
| 38 | **PARTIAL** | `ExprKind` | `Str` | LLVM TV | scalar/List/Enum TV subset omits heap strings |
| 39 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR Lower | monomorphized before codegen; un-monomorphized MIR generic call uses fallback |
| 40 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR M5 Verify | generic monomorph M5 expansion planned in P2-7 |
| 41 | **PARTIAL** | `ExprKind` | `GenericInst` | LLVM TV | verified after monomorphization |
| 42 | **PARTIAL** | `ExprKind` | `Range (..)` | MIR M5 Verify | used in for-loops, slices, quantifiers |
| 43 | **PARTIAL** | `ExprKind` | `Lambda` | MIR Lower | pure local capture-by-value closures lower directly to SSA MIR; escaping higher-order closures fail-closed to Unsupported |
| 44 | **PARTIAL** | `ExprKind` | `Lambda` | MIR M5 Verify | M5 verifies pure local capture-by-value closures; escaping higher-order closures checked by AST |
| 45 | **PARTIAL** | `ExprKind` | `Lambda` | Wasm Direct | MVP WasmDirect omits closures (use LLVM wasm32 AOT) |
| 46 | **PARTIAL** | `ExprKind` | `Lambda` | LLVM TV | closures outside scalar TV |
| 47 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | MIR M5 Verify | AST proves infallible casts statically |
| 48 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | LLVM TV | infallible casts verified as Cast |
| 49 | **PARTIAL** | `ExprKind` | `Unsafe` | MIR M5 Verify | D-37 lowers unsafe blocks & typed memory ops to MIR; raw pointer aliasing excluded from pure M5 SMT |
| 50 | **PARTIAL** | `ExprKind` | `Unsafe` | LLVM TV | safe ops inside unsafe block verified |
| 51 | **PARTIAL** | `ExprKind` | `Await` | MIR Lower | async coroutine suspension excluded from synchronous MIR |
| 52 | **PARTIAL** | `ExprKind` | `Await` | MIR M5 Verify | structured concurrency checked by AST + L2 DPOR model checker |
| 53 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | MIR M5 Verify | bounded integer quantifiers supported in AST L0/L1 SMT; MIR M5 quantifier lifting planned |
| 54 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | L0 Kernel Cert | unrolled bounded quantifiers produce L0 witnesses; unbounded quantifiers go to L1 SMT |
| 55 | **PARTIAL** | `Pattern` | `Str` | MIR M5 Verify | MIR M5 treats Text opaquely |
| 56 | **PARTIAL** | `Pattern` | `Str` | LLVM TV | string match outside scalar TV |
| 57 | **PARTIAL** | `BinOp` | `MatMul (@)` | MIR Lower | Matrix/Tensor GPU operator lowered via runtime/GPU pipeline |
| 58 | **PARTIAL** | `BinOp` | `Concat (++)` | MIR M5 Verify | MIR lowers Concat; M5 models strings/lists opaquely |
| 59 | **PARTIAL** | `BinOp` | `Concat (++)` | LLVM TV | heap concat outside scalar TV |
| 60 | **PARTIAL** | `MirInst` | `ConstText` | MIR M5 Verify | opaque in M5 |
| 61 | **PARTIAL** | `MirInst` | `ConstText` | LLVM TV | scalar TV |
| 62 | **PARTIAL** | `MirInst` | `MethodCall` | LLVM AOT | desugared to Call |
| 63 | **PARTIAL** | `MirInst` | `MethodCall` | Cranelift JIT | desugared to Call |
| 64 | **PARTIAL** | `MirInst` | `MethodCall` | Wasm Direct | desugared to Call |
| 65 | **PARTIAL** | `MirInst` | `AddrOfLocal (D-37)` | MIR M5 Verify | raw stack address outside pure M5 SMT |
| 66 | **PARTIAL** | `MirInst` | `AddrOfLocal (D-37)` | Wasm Direct | Wasm AST fallback |
| 67 | **PARTIAL** | `MirInst` | `AddrOfLocal (D-37)` | LLVM TV | raw memory outside scalar TV |
| 68 | **PARTIAL** | `MirInst` | `MemLoad (D-37 width-typed)` | MIR M5 Verify | raw memory load outside pure M5 SMT |
| 69 | **PARTIAL** | `MirInst` | `MemLoad (D-37 width-typed)` | Wasm Direct | Wasm AST fallback |
| 70 | **PARTIAL** | `MirInst` | `MemLoad (D-37 width-typed)` | LLVM TV | raw memory outside scalar TV |
| 71 | **PARTIAL** | `MirInst` | `MemStore (D-37 width-typed)` | MIR M5 Verify | raw memory store outside pure M5 SMT |
| 72 | **PARTIAL** | `MirInst` | `MemStore (D-37 width-typed)` | Wasm Direct | Wasm AST fallback |
| 73 | **PARTIAL** | `MirInst` | `MemStore (D-37 width-typed)` | LLVM TV | raw memory outside scalar TV |
| 74 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 75 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | MIR Oracle | promoted to f64 in MIR |
| 76 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 77 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | MIR Oracle | promoted to f64 in MIR |
| 78 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 79 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | MIR Oracle | promoted to f64 in MIR |
| 80 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 81 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | MIR Oracle | promoted to f64 in MIR |
| 82 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 83 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | MIR Oracle | promoted to f64 in MIR |
| 84 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 85 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | MIR Oracle | promoted to f64 in MIR |
| 86 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 87 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | MIR Oracle | promoted to f64 in MIR |
| 88 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 89 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | MIR Oracle | promoted to f64 in MIR |
| 90 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 91 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | MIR Oracle | promoted to f64 in MIR |
| 92 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 93 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | MIR Oracle | promoted to f64 in MIR |
| 94 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 95 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 96 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 97 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | MIR Oracle | promoted to f64 in MIR |
| 98 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 99 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | MIR Oracle | promoted to f64 in MIR |
| 100 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 101 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | MIR Oracle | promoted to f64 in MIR |
| 102 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 103 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | MIR Oracle | promoted to f64 in MIR |
| 104 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 105 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | MIR Oracle | promoted to f64 in MIR |
| 106 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 107 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | MIR Oracle | promoted to f64 in MIR |
| 108 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 109 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | MIR Oracle | promoted to f64 in MIR |
| 110 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 111 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | MIR Oracle | promoted to f64 in MIR |
| 112 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 113 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | MIR Oracle | promoted to f64 in MIR |
| 114 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 115 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | MIR Oracle | promoted to f64 in MIR |
| 116 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 117 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 118 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L0 Kernel Cert | constant/interval bounds certified; full IEEE-754 uses L1 QF_FP |
| 119 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L1 Alethe | Alethe zero-solver checker covers QF_LIA/EUF/Prop; IEEE-754 QF_FP uses Z3/cvc5 L1 |
| 120 | **PARTIAL** | `Verification Property` | `Single-Source MIR -> LLVM AOT Codegen` | LLVM TV | live by default for pure scalar, control-flow, float, stack-record, stack-tuple, stack-enum & local-list fns; RC/async/FFI fail-closed to AST emitter |
