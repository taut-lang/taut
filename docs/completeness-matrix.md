# Taut Exhaustive Capability & Completeness Matrix

> **Machine-Generated & Compiler-Enforced** (`taut audit-completeness --write-doc docs/completeness-matrix.md`)
>
> Generated from exhaustive zero-wildcard Rust `match` tables (`#[deny(unreachable_patterns)]`) in `crates/taut-verify/src/completeness.rs`.
> Adding any new AST, Type, Scalar, MIR, or Proof-Kernel variant fails compilation until every pipeline layer is explicitly accounted for.

## Executive Scorecard

- **Exhaustive Enum Variants Audited**: `170` across 12 core compiler/proof enums (`1530` layer cells)
- **Combinatorial `ScalarKind × Op` Matrix**: `188` `(type, op)` combinations (8 integer widths × 18 ops + 4 float widths × 11 ops)
- **Cross-Cutting Verification Properties**: `12` property families × 8 proof/audit tiers
- **Explicitly Tracked Open Items**: `2` `GAP`, `269` `PARTIAL` (zero silent omissions)

### Coverage by Pipeline Layer

| Layer | Full | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| AST Verify | 137 | 4 | 0 | 29 | 97.2% (137/141) |
| MIR Lower | 122 | 19 | 0 | 29 | 86.5% (122/141) |
| MIR M5 Verify | 91 | 49 | 0 | 30 | 65.0% (91/140) |
| L0 Kernel Cert | 110 | 2 | 0 | 58 | 98.2% (110/112) |
| LLVM AOT | 113 | 27 | 0 | 30 | 80.7% (113/140) |
| Cranelift JIT | 113 | 0 | 0 | 57 | 100.0% (113/113) |
| Wasm Direct | 64 | 44 | 0 | 62 | 59.3% (64/108) |
| LLVM TV | 91 | 41 | 0 | 38 | 68.9% (91/132) |
| Overflow Guard | 40 | 0 | 0 | 130 | 100.0% (40/40) |

### Coverage by Language / IR / Proof Enum Family

| Enum Family | Full Cells | Partial | Gap | N/A | Full / Applicable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `AssignOp` | 81 | 5 | 0 | 4 | 94.2% (81/86) |
| `BinOp` | 157 | 9 | 0 | 23 | 94.6% (157/166) |
| `ExprKind` | 191 | 51 | 0 | 91 | 78.9% (191/242) |
| `Item` | 64 | 14 | 0 | 57 | 82.1% (64/78) |
| `KernelRule` | 25 | 1 | 0 | 91 | 96.2% (25/26) |
| `MirInst` | 69 | 30 | 0 | 126 | 69.7% (69/99) |
| `MirTerminator` | 12 | 4 | 0 | 20 | 75.0% (12/16) |
| `Pattern` | 71 | 16 | 0 | 12 | 81.6% (71/87) |
| `ScalarKind` | 79 | 21 | 0 | 8 | 79.0% (79/100) |
| `Stmt` | 84 | 18 | 0 | 24 | 82.4% (84/102) |
| `TypeExpr` | 24 | 16 | 0 | 5 | 60.0% (24/40) |
| `UnOp` | 24 | 1 | 0 | 2 | 96.0% (24/25) |

## Cross-Cutting Verification Properties × Proof Tiers

| Verification Property | L0 Fast | L0 Kernel | L1 SMT | L1 Alethe | L2 MC | L3 Dep | MIR M5 | LLVM TV |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Linear & Interval Refinement Types (`where`) | FULL | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL |
| Checked Integer Overflow (All 8 Widths) & Ghost Z Separation | FULL | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL |
| Array/List Bounds Safety & Bounds-Check Elision | FULL | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL |
| Loop Invariants & Well-Founded Termination (`decreases`) | FULL | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL |
| Algebraic Data Types (`Record`, `Enum`, `Option`, `Result`) | FULL | FULL | FULL | PARTIAL | FULL | FULL | PARTIAL | FULL |
| IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`) | FULL | PARTIAL | FULL | PARTIAL | N/A | N/A | PARTIAL | FULL |
| Post-O2 LLVM Optimization Equivalence (Alive2-style TV) | N/A | N/A | FULL | N/A | N/A | N/A | N/A | GAP |
| Single-Source MIR -> LLVM AOT Codegen | N/A | N/A | N/A | N/A | N/A | N/A | FULL | GAP |
| Concurrency, Distributed Protocols & Fair Liveness (DPOR/TLA+/Quint) | N/A | N/A | FULL | N/A | FULL | N/A | N/A | N/A |
| GPU Tile/Graph Safety & Workgroup Shared-Memory Race Freedom | FULL | FULL | FULL | N/A | N/A | N/A | N/A | PARTIAL |
| Dependent Type Theory, Custom `inductive` & `Type u` (`std.proof`) | N/A | FULL | FULL | N/A | N/A | PARTIAL | N/A | N/A |
| Self-Hosted Stage-3 Compiler Linear Proof Gate (Bit-Exact Stage3==Stage4) | FULL | FULL | FULL | N/A | N/A | N/A | PARTIAL | FULL |

## Exhaustive Enum × Pipeline Layer Matrix

| Family | Variant | AST | MIR | M5 | L0 Cert | LLVM | JIT | Wasm | TV | OvGuard |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Item` | `Import` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `Macro` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `AttrDecl` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `ComptimeBlock` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `MacroCall` | FULL | N/A | N/A | N/A | N/A | N/A | N/A | N/A | N/A |
| `Item` | `TypeAlias` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `Item` | `Record` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Item` | `Enum` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Item` | `Interface` | FULL | N/A | N/A | FULL | FULL | FULL | PARTIAL | N/A | N/A |
| `Item` | `Impl` | FULL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | FULL | N/A |
| `Item` | `Fn` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Item` | `ExternFn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Bitfield` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | FULL |
| `Item` | `Union` | FULL | PARTIAL | N/A | N/A | FULL | FULL | N/A | N/A | N/A |
| `Item` | `Const` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Named` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `TypeExpr` | `Dyn` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Tuple` | PARTIAL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Fn` | FULL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `TypeExpr` | `Array` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ScalarKind` | `I8` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ScalarKind` | `I16` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ScalarKind` | `I32` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ScalarKind` | `I64` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `ScalarKind` | `U8` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ScalarKind` | `U16` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ScalarKind` | `U32` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ScalarKind` | `U64` | FULL | PARTIAL | PARTIAL | FULL | FULL | FULL | FULL | PARTIAL | FULL |
| `ScalarKind` | `F16` | PARTIAL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ScalarKind` | `BF16` | PARTIAL | PARTIAL | PARTIAL | N/A | FULL | FULL | PARTIAL | PARTIAL | N/A |
| `ScalarKind` | `F32` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | FULL | N/A |
| `ScalarKind` | `F64` | FULL | FULL | PARTIAL | N/A | FULL | FULL | FULL | FULL | N/A |
| `Stmt` | `Let` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `Stmt` | `LetTuple` | PARTIAL | FULL | PARTIAL | FULL | FULL | FULL | PARTIAL | PARTIAL | N/A |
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
| `AssignOp` | `BitAndSet (&=)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | N/A |
| `AssignOp` | `BitOrSet (|=)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | N/A |
| `AssignOp` | `BitXorSet (^=)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | N/A |
| `AssignOp` | `ShlSet (<<=)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | FULL |
| `AssignOp` | `ShrSet (>>=)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | FULL |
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
| `ExprKind` | `Cast (as)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | PARTIAL | N/A |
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
| `ExprKind` | `Loop` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | PARTIAL | N/A |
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
| `BinOp` | `BitOr (|)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `BitXor (^)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `BitAnd (&)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | N/A |
| `BinOp` | `Shl (<<)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | FULL |
| `BinOp` | `Shr (>>)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | FULL |
| `UnOp` | `Neg (-)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL |
| `UnOp` | `Not (!)` | FULL | FULL | FULL | FULL | FULL | FULL | FULL | FULL | N/A |
| `UnOp` | `BitNot (~)` | FULL | FULL | PARTIAL | FULL | FULL | FULL | FULL | FULL | N/A |
| `MirInst` | `ConstInt` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `ConstFloat` | N/A | FULL | PARTIAL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `ConstBool` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `ConstText` | N/A | FULL | PARTIAL | N/A | PARTIAL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `ConstUnit` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `LoadLocal` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `StoreLocal` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `UnaryOp` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | FULL |
| `MirInst` | `BinOp` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | FULL |
| `MirInst` | `LoadIndex` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `StoreIndex` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `CastInt` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `AllocRecord` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `AllocEnum` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `EnumTagEq` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `EnumFieldLoad` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `AllocTuple` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `TupleLoad` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `AllocList` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `FieldLoad` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `FieldStore` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `Call` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirInst` | `MethodCall` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | PARTIAL | N/A |
| `MirInst` | `RcMove` | N/A | FULL | N/A | N/A | FULL | FULL | N/A | N/A | N/A |
| `MirInst` | `Unsupported (Fail-Closed sentinel)` | N/A | FULL | FULL | N/A | N/A | N/A | N/A | N/A | N/A |
| `MirTerminator` | `Jump` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirTerminator` | `Branch` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirTerminator` | `Return` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
| `MirTerminator` | `Unreachable` | N/A | FULL | FULL | N/A | PARTIAL | N/A | N/A | FULL | N/A |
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
| `KernelRule` | `SmtCertIntegrity (L1 SHA-256)` | FULL | N/A | N/A | PARTIAL | N/A | N/A | N/A | N/A | N/A |

## Explicit Gap & Partial Coverage Ledger

Every single non-`FULL`, non-`N/A` cell is listed verbatim below so no blind spot can hide:

| # | Severity | Section | Construct | Layer | Reason / Roadmap |
| ---: | :---: | :--- | :--- | :--- | :--- |
| 1 | **PARTIAL** | `Item` | `Record` | MIR M5 Verify | M3 proves plain records + ensures; M5 proves record where-clauses; combined where+ensures unification in P2-7 |
| 2 | **PARTIAL** | `Item` | `Record` | Wasm Direct | scalar/MVP WasmDirect omits heap-allocated records (use LLVM wasm32 AOT) |
| 3 | **PARTIAL** | `Item` | `Enum` | MIR M5 Verify | M5 verifies Option/Result payload refinements; arbitrary custom Enum params in M3/M5 planned in P2-7 |
| 4 | **PARTIAL** | `Item` | `Enum` | Wasm Direct | scalar/MVP WasmDirect omits algebraic enums (use LLVM wasm32 AOT) |
| 5 | **PARTIAL** | `Item` | `Interface` | Wasm Direct | generic/interface dispatch requires LLVM wasm32 AOT |
| 6 | **PARTIAL** | `Item` | `Impl` | MIR M5 Verify | M5 covers concrete impl methods; generic monomorphized impls in Wave 3 (P2-7) |
| 7 | **PARTIAL** | `Item` | `Impl` | Wasm Direct | monomorphized methods lowered by prepare_program_for_codegen |
| 8 | **PARTIAL** | `Item` | `ExternFn` | MIR Lower | opaque FFI call lowers to MirInst::Call (uninterpreted) |
| 9 | **PARTIAL** | `Item` | `ExternFn` | MIR M5 Verify | modeled via declared requires/ensures FFI boundary contracts |
| 10 | **PARTIAL** | `Item` | `Bitfield` | MIR Lower | lowers via bitmask helper ops |
| 11 | **PARTIAL** | `Item` | `Bitfield` | MIR M5 Verify | AST verifier proves bit-width fit; M5 bitfield packing planned |
| 12 | **PARTIAL** | `Item` | `Bitfield` | Wasm Direct | use LLVM wasm32 AOT for packed bitfields |
| 13 | **PARTIAL** | `Item` | `Bitfield` | LLVM TV | verified through lowered shift/mask ops |
| 14 | **PARTIAL** | `Item` | `Union` | MIR Lower | unsafe FFI union outside pure MIR subset |
| 15 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR Lower | dynamic vtable dispatch lowers to MirInst::Unsupported in pure MIR |
| 16 | **PARTIAL** | `TypeExpr` | `Dyn` | MIR M5 Verify | AST verifier enforces Liskov interface contracts; M5 skips dyn |
| 17 | **PARTIAL** | `TypeExpr` | `Dyn` | Wasm Direct | use LLVM wasm32 AOT for dyn trait objects |
| 18 | **PARTIAL** | `TypeExpr` | `Dyn` | LLVM TV | vtable call outside scalar TV subset |
| 19 | **PARTIAL** | `TypeExpr` | `Tuple` | AST Verify | type-checked & destructured; TupleIndex (`result.0`) SMT encoding planned |
| 20 | **PARTIAL** | `TypeExpr` | `Tuple` | MIR M5 Verify | MIR M5 tuple parameter/return lifting planned in P2-7 |
| 21 | **PARTIAL** | `TypeExpr` | `Tuple` | Wasm Direct | MVP WasmDirect is scalar-only (use LLVM wasm32 AOT) |
| 22 | **PARTIAL** | `TypeExpr` | `Tuple` | LLVM TV | LLVM TV covers scalar/List/Enum; Tuple TV planned |
| 23 | **PARTIAL** | `TypeExpr` | `Fn` | MIR Lower | first-class closures lower to MirInst::Unsupported (P2-7 expands M5) |
| 24 | **PARTIAL** | `TypeExpr` | `Fn` | MIR M5 Verify | AST verifies higher-order effect/type rules; M5 closures planned in P2-7 |
| 25 | **PARTIAL** | `TypeExpr` | `Fn` | Wasm Direct | indirect calls omitted in MVP WasmDirect (use LLVM wasm32 AOT) |
| 26 | **PARTIAL** | `TypeExpr` | `Fn` | LLVM TV | indirect function calls outside scalar TV |
| 27 | **PARTIAL** | `TypeExpr` | `Array` | MIR Lower | fixed-size stack array lowers via List/ArrayRepeat subset |
| 28 | **PARTIAL** | `TypeExpr` | `Array` | MIR M5 Verify | AST verifies fixed bounds; M5 fixed-array specialization planned |
| 29 | **PARTIAL** | `TypeExpr` | `Array` | Wasm Direct | use LLVM wasm32 AOT for fixed stack arrays |
| 30 | **PARTIAL** | `TypeExpr` | `Array` | LLVM TV | List TV supported; fixed Array TV planned |
| 31 | **PARTIAL** | `ScalarKind` | `I8` | LLVM TV | I64 TV verified; narrow i8/i16/i32 TV normalization planned |
| 32 | **PARTIAL** | `ScalarKind` | `I16` | LLVM TV | I64 TV verified; narrow i8/i16/i32 TV normalization planned |
| 33 | **PARTIAL** | `ScalarKind` | `I32` | LLVM TV | I64 TV verified; narrow i8/i16/i32 TV normalization planned |
| 34 | **PARTIAL** | `ScalarKind` | `U8` | LLVM TV | I64 TV verified; unsigned narrow TV planned |
| 35 | **PARTIAL** | `ScalarKind` | `U16` | LLVM TV | I64 TV verified; unsigned narrow TV planned |
| 36 | **PARTIAL** | `ScalarKind` | `U32` | LLVM TV | I64 TV verified; unsigned narrow TV planned |
| 37 | **PARTIAL** | `ScalarKind` | `U64` | MIR Lower | MIR M3 omits `as UInt64` CastInt (u64 arithmetic verified via JIT/LLVM/Wasm) |
| 38 | **PARTIAL** | `ScalarKind` | `U64` | MIR M5 Verify | MIR CastInt/SMT models signed 63-bit subrange of UInt64; full 64-bit unsigned SMT BV planned |
| 39 | **PARTIAL** | `ScalarKind` | `U64` | LLVM TV | unsigned uadd/usub/umul.with.overflow TV lowering planned |
| 40 | **PARTIAL** | `ScalarKind` | `F16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 F16 SMT sort uses F32 promotion |
| 41 | **PARTIAL** | `ScalarKind` | `F16` | MIR Lower | promoted to MirType::Float (f64) |
| 42 | **PARTIAL** | `ScalarKind` | `F16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 43 | **PARTIAL** | `ScalarKind` | `F16` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for F16) |
| 44 | **PARTIAL** | `ScalarKind` | `F16` | LLVM TV | TV covers F64/F32 |
| 45 | **PARTIAL** | `ScalarKind` | `BF16` | AST Verify | GPU/ML storage & cast checked; IEEE-754 BF16 SMT sort uses F32 promotion |
| 46 | **PARTIAL** | `ScalarKind` | `BF16` | MIR Lower | promoted to MirType::Float (f64) |
| 47 | **PARTIAL** | `ScalarKind` | `BF16` | MIR M5 Verify | M5 supports Float64/Float32 |
| 48 | **PARTIAL** | `ScalarKind` | `BF16` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for BF16) |
| 49 | **PARTIAL** | `ScalarKind` | `BF16` | LLVM TV | TV covers F64/F32 |
| 50 | **PARTIAL** | `ScalarKind` | `F32` | MIR M5 Verify | AST verifier proves QF_FP Float32; MIR M5 uses f64 approximation |
| 51 | **PARTIAL** | `ScalarKind` | `F64` | MIR M5 Verify | AST verifier proves QF_FP Float64; MIR M5 uses Real/FP subset |
| 52 | **PARTIAL** | `Stmt` | `LetTuple` | AST Verify | type-checked; tuple-literal equality premise propagation to L1 SMT planned |
| 53 | **PARTIAL** | `Stmt` | `LetTuple` | MIR M5 Verify | MIR M3/M5 LetTuple statement verification planned in P2-7 |
| 54 | **PARTIAL** | `Stmt` | `LetTuple` | Wasm Direct | MVP WasmDirect omits tuple destructuring (use LLVM wasm32 AOT) |
| 55 | **PARTIAL** | `Stmt` | `LetTuple` | LLVM TV | tuple destructuring outside scalar TV subset |
| 56 | **PARTIAL** | `Stmt` | `Assert` | MIR M5 Verify | AST proves assertions statically; MIR M3 omits runtime-erased assert stmts |
| 57 | **PARTIAL** | `Stmt` | `Mutate` | MIR Lower | scoped mutate invariants verified in AST; MIR lowers body updates |
| 58 | **PARTIAL** | `Stmt` | `Mutate` | MIR M5 Verify | AST verifies record where-clause restoration at mutate exit |
| 59 | **PARTIAL** | `Stmt` | `Mutate` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 60 | **PARTIAL** | `Stmt` | `Mutate` | LLVM TV | record mutate outside scalar TV subset |
| 61 | **PARTIAL** | `Stmt` | `Phase` | MIR Lower | protocol phase transitions verified by AST + L2 model checker |
| 62 | **PARTIAL** | `Stmt` | `Phase` | MIR M5 Verify | AST + L2 state-machine verifier covers phase transitions |
| 63 | **PARTIAL** | `Stmt` | `Phase` | Wasm Direct | use LLVM wasm32 AOT for protocol phases |
| 64 | **PARTIAL** | `Stmt` | `For` | MIR M5 Verify | range for-loops lower to MIR CFG; iterator/collection M5 loops in progress |
| 65 | **PARTIAL** | `Stmt` | `For` | Wasm Direct | MVP WasmDirect supports while loops; range for-loop lowering planned |
| 66 | **PARTIAL** | `Stmt` | `For` | LLVM TV | while loops covered by TV; for-loop desugar TV planned |
| 67 | **PARTIAL** | `Stmt` | `Defer` | MIR Lower | defer cleanup blocks lower in codegen; pure MIR omits side-effect defer |
| 68 | **PARTIAL** | `Stmt` | `Defer` | Wasm Direct | use LLVM wasm32 AOT for defer cleanup |
| 69 | **PARTIAL** | `Stmt` | `Defer` | LLVM TV | resource cleanup outside pure scalar TV |
| 70 | **PARTIAL** | `AssignOp` | `BitAndSet (&=)` | MIR M5 Verify | bitwise compound ops outside M3 linear-int subset |
| 71 | **PARTIAL** | `AssignOp` | `BitOrSet (|=)` | MIR M5 Verify | bitwise compound ops outside M3 linear-int subset |
| 72 | **PARTIAL** | `AssignOp` | `BitXorSet (^=)` | MIR M5 Verify | bitwise compound ops outside M3 linear-int subset |
| 73 | **PARTIAL** | `AssignOp` | `ShlSet (<<=)` | MIR M5 Verify | bitwise compound ops outside M3 linear-int subset |
| 74 | **PARTIAL** | `AssignOp` | `ShrSet (>>=)` | MIR M5 Verify | bitwise compound ops outside M3 linear-int subset |
| 75 | **PARTIAL** | `ExprKind` | `Float` | MIR M5 Verify | AST proves IEEE-754 QF_FP; MIR M5 uses f64 subset |
| 76 | **PARTIAL** | `ExprKind` | `Str` | MIR M5 Verify | AST checks Text refinements; MIR M5 treats Text opaquely |
| 77 | **PARTIAL** | `ExprKind` | `Str` | Wasm Direct | MVP WasmDirect omits heap strings (use LLVM wasm32 AOT) |
| 78 | **PARTIAL** | `ExprKind` | `Str` | LLVM TV | scalar/List/Enum TV subset omits heap strings |
| 79 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR Lower | monomorphized before codegen; un-monomorphized MIR generic call uses fallback |
| 80 | **PARTIAL** | `ExprKind` | `GenericInst` | MIR M5 Verify | generic monomorph M5 expansion planned in P2-7 |
| 81 | **PARTIAL** | `ExprKind` | `GenericInst` | Wasm Direct | monomorphized by prepare_program_for_codegen |
| 82 | **PARTIAL** | `ExprKind` | `GenericInst` | LLVM TV | verified after monomorphization |
| 83 | **PARTIAL** | `ExprKind` | `Field` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 84 | **PARTIAL** | `ExprKind` | `TupleIndex` | Wasm Direct | MVP WasmDirect omits tuples (use LLVM wasm32 AOT) |
| 85 | **PARTIAL** | `ExprKind` | `TupleIndex` | LLVM TV | tuple projection outside scalar TV |
| 86 | **PARTIAL** | `ExprKind` | `Index` | MIR M5 Verify | M5 checks List[Refined] element writes; general List read ensures in M3 planned in P2-7 |
| 87 | **PARTIAL** | `ExprKind` | `Index` | Wasm Direct | MVP WasmDirect omits heap lists (use LLVM wasm32 AOT) |
| 88 | **PARTIAL** | `ExprKind` | `Try (?)` | MIR M5 Verify | MIR lowers Result/Option `?`; M5 early-return refinement propagation in progress |
| 89 | **PARTIAL** | `ExprKind` | `Try (?)` | Wasm Direct | MVP WasmDirect omits algebraic Result/Option (use LLVM wasm32 AOT) |
| 90 | **PARTIAL** | `ExprKind` | `Try (?)` | LLVM TV | Result/Option `?` outside scalar TV |
| 91 | **PARTIAL** | `ExprKind` | `Range (..)` | MIR M5 Verify | used in for-loops, slices, quantifiers |
| 92 | **PARTIAL** | `ExprKind` | `Range (..)` | Wasm Direct | MVP WasmDirect uses while loops |
| 93 | **PARTIAL** | `ExprKind` | `Lambda` | MIR Lower | closures lower to MirInst::Unsupported (P2-7 adds pure closure M5) |
| 94 | **PARTIAL** | `ExprKind` | `Lambda` | MIR M5 Verify | P2-7 adds pure closure M5 verification |
| 95 | **PARTIAL** | `ExprKind` | `Lambda` | Wasm Direct | MVP WasmDirect omits closures (use LLVM wasm32 AOT) |
| 96 | **PARTIAL** | `ExprKind` | `Lambda` | LLVM TV | closures outside scalar TV |
| 97 | **PARTIAL** | `ExprKind` | `RecordLit` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 98 | **PARTIAL** | `ExprKind` | `RecordUpdate` | Wasm Direct | MVP WasmDirect omits records (use LLVM wasm32 AOT) |
| 99 | **PARTIAL** | `ExprKind` | `RecordUpdate` | LLVM TV | record update outside scalar TV |
| 100 | **PARTIAL** | `ExprKind` | `Tuple` | Wasm Direct | MVP WasmDirect omits tuples (use LLVM wasm32 AOT) |
| 101 | **PARTIAL** | `ExprKind` | `Tuple` | LLVM TV | tuple literal outside scalar TV |
| 102 | **PARTIAL** | `ExprKind` | `List` | MIR M5 Verify | M5 checks List[Refined] element refinements; general List literal len ensures in M3 planned in P2-7 |
| 103 | **PARTIAL** | `ExprKind` | `List` | Wasm Direct | MVP WasmDirect omits heap lists (use LLVM wasm32 AOT) |
| 104 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | MIR Lower | fixed array repeat lowers via List helper |
| 105 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | MIR M5 Verify | AST checks bounds; M5 fixed-array specialization planned |
| 106 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | Wasm Direct | MVP WasmDirect omits heap/stack arrays |
| 107 | **PARTIAL** | `ExprKind` | `ArrayRepeat` | LLVM TV | outside scalar TV |
| 108 | **PARTIAL** | `ExprKind` | `Cast (as)` | LLVM TV | I64/F64 casts verified; narrow-int TV casts planned |
| 109 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | MIR Lower | infallible try-cast elided via HIR; fallible runtime cast lowers to Result/Option |
| 110 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | MIR M5 Verify | AST proves infallible casts statically |
| 111 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | Wasm Direct | MVP WasmDirect supports scalar casts |
| 112 | **PARTIAL** | `ExprKind` | `TryCast (as?)` | LLVM TV | infallible casts verified as Cast |
| 113 | **PARTIAL** | `ExprKind` | `Unsafe` | MIR M5 Verify | unsafe FFI operations excluded from pure MIR soundness guarantees |
| 114 | **PARTIAL** | `ExprKind` | `Unsafe` | LLVM TV | safe ops inside unsafe block verified |
| 115 | **PARTIAL** | `ExprKind` | `Match` | Wasm Direct | MVP WasmDirect omits match (use LLVM wasm32 AOT) |
| 116 | **PARTIAL** | `ExprKind` | `Loop` | MIR M5 Verify | structured while loops proved in M5; infinite loop-with-value-break M5 in progress |
| 117 | **PARTIAL** | `ExprKind` | `Loop` | LLVM TV | while-loop TV verified; value-break loop TV planned |
| 118 | **PARTIAL** | `ExprKind` | `Await` | MIR Lower | async coroutine suspension excluded from synchronous MIR |
| 119 | **PARTIAL** | `ExprKind` | `Await` | MIR M5 Verify | structured concurrency checked by AST + L2 DPOR model checker |
| 120 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | MIR M5 Verify | bounded integer quantifiers supported in AST L0/L1 SMT; MIR M5 quantifier lifting planned |
| 121 | **PARTIAL** | `ExprKind` | `Quantifier (forall/exists)` | L0 Kernel Cert | unrolled bounded quantifiers produce L0 witnesses; unbounded quantifiers go to L1 SMT |
| 122 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | MIR Lower | SI unit literals desugar to scaled Int |
| 123 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | MIR M5 Verify | dimensional unit checking enforced in AST verifier |
| 124 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | Wasm Direct | desugared before codegen |
| 125 | **PARTIAL** | `ExprKind` | `UnitValue (SI units)` | LLVM TV | verified as underlying Int |
| 126 | **PARTIAL** | `Pattern` | `Wildcard (_)` | Wasm Direct | MVP WasmDirect omits match |
| 127 | **PARTIAL** | `Pattern` | `Int` | Wasm Direct | MVP WasmDirect omits match |
| 128 | **PARTIAL** | `Pattern` | `Bool` | Wasm Direct | MVP WasmDirect omits match |
| 129 | **PARTIAL** | `Pattern` | `Str` | MIR M5 Verify | MIR M5 treats Text opaquely |
| 130 | **PARTIAL** | `Pattern` | `Str` | Wasm Direct | MVP WasmDirect omits strings/match |
| 131 | **PARTIAL** | `Pattern` | `Str` | LLVM TV | string match outside scalar TV |
| 132 | **PARTIAL** | `Pattern` | `Ident` | Wasm Direct | MVP WasmDirect omits match |
| 133 | **PARTIAL** | `Pattern` | `Variant` | Wasm Direct | MVP WasmDirect omits enums |
| 134 | **PARTIAL** | `Pattern` | `VariantMulti` | Wasm Direct | MVP WasmDirect omits enums |
| 135 | **PARTIAL** | `Pattern` | `Tuple` | Wasm Direct | MVP WasmDirect omits tuples |
| 136 | **PARTIAL** | `Pattern` | `Tuple` | LLVM TV | tuple match outside scalar TV |
| 137 | **PARTIAL** | `Pattern` | `Record` | Wasm Direct | MVP WasmDirect omits records |
| 138 | **PARTIAL** | `Pattern` | `Record` | LLVM TV | record match outside scalar TV |
| 139 | **PARTIAL** | `Pattern` | `Range` | Wasm Direct | MVP WasmDirect omits match |
| 140 | **PARTIAL** | `Pattern` | `Bind (@)` | Wasm Direct | MVP WasmDirect omits match |
| 141 | **PARTIAL** | `Pattern` | `Bind (@)` | LLVM TV | bind pattern outside scalar TV |
| 142 | **PARTIAL** | `BinOp` | `MatMul (@)` | MIR Lower | Matrix/Tensor GPU operator lowered via runtime/GPU pipeline |
| 143 | **PARTIAL** | `BinOp` | `Concat (++)` | MIR M5 Verify | MIR lowers Concat; M5 models strings/lists opaquely |
| 144 | **PARTIAL** | `BinOp` | `Concat (++)` | Wasm Direct | MVP WasmDirect omits heap strings/lists |
| 145 | **PARTIAL** | `BinOp` | `Concat (++)` | LLVM TV | heap concat outside scalar TV |
| 146 | **PARTIAL** | `BinOp` | `BitOr (|)` | MIR M5 Verify | bitwise ops outside M3 linear-int subset |
| 147 | **PARTIAL** | `BinOp` | `BitXor (^)` | MIR M5 Verify | bitwise ops outside M3 linear-int subset |
| 148 | **PARTIAL** | `BinOp` | `BitAnd (&)` | MIR M5 Verify | bitwise ops outside M3 linear-int subset |
| 149 | **PARTIAL** | `BinOp` | `Shl (<<)` | MIR M5 Verify | bitwise ops outside M3 linear-int subset |
| 150 | **PARTIAL** | `BinOp` | `Shr (>>)` | MIR M5 Verify | bitwise ops outside M3 linear-int subset |
| 151 | **PARTIAL** | `UnOp` | `BitNot (~)` | MIR M5 Verify | bitwise ops outside M3 linear-int subset |
| 152 | **PARTIAL** | `MirInst` | `ConstInt` | LLVM AOT | progressive MIR->LLVM lowering planned in Wave 2 (P1-4) |
| 153 | **PARTIAL** | `MirInst` | `ConstFloat` | MIR M5 Verify | M5 f64 subset |
| 154 | **PARTIAL** | `MirInst` | `ConstFloat` | LLVM AOT | P1-4 MIR->LLVM |
| 155 | **PARTIAL** | `MirInst` | `ConstBool` | LLVM AOT | P1-4 MIR->LLVM |
| 156 | **PARTIAL** | `MirInst` | `ConstText` | MIR M5 Verify | opaque in M5 |
| 157 | **PARTIAL** | `MirInst` | `ConstText` | LLVM AOT | AST->LLVM |
| 158 | **PARTIAL** | `MirInst` | `ConstText` | LLVM TV | scalar TV |
| 159 | **PARTIAL** | `MirInst` | `ConstUnit` | LLVM AOT | P1-4 MIR->LLVM |
| 160 | **PARTIAL** | `MirInst` | `LoadLocal` | LLVM AOT | P1-4 MIR->LLVM (uses is_last_use_move) |
| 161 | **PARTIAL** | `MirInst` | `StoreLocal` | LLVM AOT | P1-4 MIR->LLVM |
| 162 | **PARTIAL** | `MirInst` | `UnaryOp` | LLVM AOT | P1-4 MIR->LLVM |
| 163 | **PARTIAL** | `MirInst` | `BinOp` | LLVM AOT | P1-4 MIR->LLVM (uses proved_no_overflow) |
| 164 | **PARTIAL** | `MirInst` | `LoadIndex` | LLVM AOT | P1-4 MIR->LLVM (uses proved_in_bounds) |
| 165 | **PARTIAL** | `MirInst` | `StoreIndex` | LLVM AOT | P1-4 MIR->LLVM (uses proved_in_bounds) |
| 166 | **PARTIAL** | `MirInst` | `CastInt` | LLVM AOT | P1-4 MIR->LLVM |
| 167 | **PARTIAL** | `MirInst` | `CastInt` | LLVM TV | narrow TV planned |
| 168 | **PARTIAL** | `MirInst` | `AllocRecord` | LLVM AOT | P1-4 MIR->LLVM (uses stack_promoted/reuse_from) |
| 169 | **PARTIAL** | `MirInst` | `AllocEnum` | LLVM AOT | AST->LLVM |
| 170 | **PARTIAL** | `MirInst` | `EnumTagEq` | LLVM AOT | AST->LLVM |
| 171 | **PARTIAL** | `MirInst` | `EnumFieldLoad` | LLVM AOT | AST->LLVM |
| 172 | **PARTIAL** | `MirInst` | `AllocTuple` | LLVM AOT | AST->LLVM |
| 173 | **PARTIAL** | `MirInst` | `AllocTuple` | LLVM TV | tuple TV |
| 174 | **PARTIAL** | `MirInst` | `TupleLoad` | LLVM AOT | AST->LLVM |
| 175 | **PARTIAL** | `MirInst` | `TupleLoad` | LLVM TV | tuple TV |
| 176 | **PARTIAL** | `MirInst` | `AllocList` | LLVM AOT | P1-4 MIR->LLVM |
| 177 | **PARTIAL** | `MirInst` | `FieldLoad` | LLVM AOT | P1-4 MIR->LLVM |
| 178 | **PARTIAL** | `MirInst` | `FieldStore` | LLVM AOT | P1-4 MIR->LLVM |
| 179 | **PARTIAL** | `MirInst` | `Call` | LLVM AOT | P1-4 MIR->LLVM |
| 180 | **PARTIAL** | `MirInst` | `MethodCall` | LLVM AOT | AST->LLVM |
| 181 | **PARTIAL** | `MirInst` | `MethodCall` | LLVM TV | method TV |
| 182 | **PARTIAL** | `MirTerminator` | `Jump` | LLVM AOT | P1-4 MIR->LLVM |
| 183 | **PARTIAL** | `MirTerminator` | `Branch` | LLVM AOT | P1-4 MIR->LLVM |
| 184 | **PARTIAL** | `MirTerminator` | `Return` | LLVM AOT | P1-4 MIR->LLVM |
| 185 | **PARTIAL** | `MirTerminator` | `Unreachable` | LLVM AOT | P1-4 MIR->LLVM |
| 186 | **PARTIAL** | `KernelRule` | `SmtCertIntegrity (L1 SHA-256)` | L0 Kernel Cert | SHA-256 integrity verified; zero-solver Alethe checking planned in Wave 3 (P2-6) |
| 187 | **PARTIAL** | `ScalarKind × Op` | `U64 /` | MIR Oracle | MIR oracle models UInt64 in i64 carrier; unsigned 64-bit div/shr parity via LLVM/JIT |
| 188 | **PARTIAL** | `ScalarKind × Op` | `U64 %` | MIR Oracle | MIR oracle models UInt64 in i64 carrier; unsigned 64-bit div/shr parity via LLVM/JIT |
| 189 | **PARTIAL** | `ScalarKind × Op` | `U64 >>` | MIR Oracle | MIR oracle models UInt64 in i64 carrier; unsigned 64-bit div/shr parity via LLVM/JIT |
| 190 | **PARTIAL** | `ScalarKind × Op` | `U64 /=` | MIR Oracle | MIR oracle models UInt64 in i64 carrier; unsigned 64-bit div/shr parity via LLVM/JIT |
| 191 | **PARTIAL** | `ScalarKind × Op` | `U64 >>=` | MIR Oracle | MIR oracle models UInt64 in i64 carrier; unsigned 64-bit div/shr parity via LLVM/JIT |
| 192 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 193 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | MIR Oracle | promoted to f64 in MIR |
| 194 | **PARTIAL** | `ScalarKind × Op` | `F16 +` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 195 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 196 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | MIR Oracle | promoted to f64 in MIR |
| 197 | **PARTIAL** | `ScalarKind × Op` | `F16 -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 198 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 199 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | MIR Oracle | promoted to f64 in MIR |
| 200 | **PARTIAL** | `ScalarKind × Op` | `F16 *` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 201 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 202 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | MIR Oracle | promoted to f64 in MIR |
| 203 | **PARTIAL** | `ScalarKind × Op` | `F16 /` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 204 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 205 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | MIR Oracle | promoted to f64 in MIR |
| 206 | **PARTIAL** | `ScalarKind × Op` | `F16 ==` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 207 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 208 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | MIR Oracle | promoted to f64 in MIR |
| 209 | **PARTIAL** | `ScalarKind × Op` | `F16 !=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 210 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 211 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | MIR Oracle | promoted to f64 in MIR |
| 212 | **PARTIAL** | `ScalarKind × Op` | `F16 <` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 213 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 214 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | MIR Oracle | promoted to f64 in MIR |
| 215 | **PARTIAL** | `ScalarKind × Op` | `F16 <=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 216 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 217 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | MIR Oracle | promoted to f64 in MIR |
| 218 | **PARTIAL** | `ScalarKind × Op` | `F16 >` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 219 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 220 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | MIR Oracle | promoted to f64 in MIR |
| 221 | **PARTIAL** | `ScalarKind × Op` | `F16 >=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 222 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 223 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 224 | **PARTIAL** | `ScalarKind × Op` | `F16 unary -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 225 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 226 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | MIR Oracle | promoted to f64 in MIR |
| 227 | **PARTIAL** | `ScalarKind × Op` | `BF16 +` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 228 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 229 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | MIR Oracle | promoted to f64 in MIR |
| 230 | **PARTIAL** | `ScalarKind × Op` | `BF16 -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 231 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 232 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | MIR Oracle | promoted to f64 in MIR |
| 233 | **PARTIAL** | `ScalarKind × Op` | `BF16 *` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 234 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 235 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | MIR Oracle | promoted to f64 in MIR |
| 236 | **PARTIAL** | `ScalarKind × Op` | `BF16 /` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 237 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 238 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | MIR Oracle | promoted to f64 in MIR |
| 239 | **PARTIAL** | `ScalarKind × Op` | `BF16 ==` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 240 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 241 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | MIR Oracle | promoted to f64 in MIR |
| 242 | **PARTIAL** | `ScalarKind × Op` | `BF16 !=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 243 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 244 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | MIR Oracle | promoted to f64 in MIR |
| 245 | **PARTIAL** | `ScalarKind × Op` | `BF16 <` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 246 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 247 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | MIR Oracle | promoted to f64 in MIR |
| 248 | **PARTIAL** | `ScalarKind × Op` | `BF16 <=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 249 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 250 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | MIR Oracle | promoted to f64 in MIR |
| 251 | **PARTIAL** | `ScalarKind × Op` | `BF16 >` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 252 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 253 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | MIR Oracle | promoted to f64 in MIR |
| 254 | **PARTIAL** | `ScalarKind × Op` | `BF16 >=` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 255 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | AST Verify | F16/BF16 uses F32 promotion in QF_FP SMT |
| 256 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | MIR Oracle | promoted to f64 in MIR |
| 257 | **PARTIAL** | `ScalarKind × Op` | `BF16 unary -` | Wasm Direct | MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT) |
| 258 | **PARTIAL** | `Verification Property` | `Linear & Interval Refinement Types (`where`)` | L1 Alethe | Wave 3 (P2-6): zero-solver cvc5 Alethe L1 proof checker |
| 259 | **PARTIAL** | `Verification Property` | `Checked Integer Overflow (All 8 Widths) & Ghost Z Separation` | L1 Alethe | Wave 3 (P2-6): Alethe L1 checking |
| 260 | **PARTIAL** | `Verification Property` | `Array/List Bounds Safety & Bounds-Check Elision` | L1 Alethe | Wave 3 (P2-6) |
| 261 | **PARTIAL** | `Verification Property` | `Loop Invariants & Well-Founded Termination (`decreases`)` | L1 Alethe | Wave 3 (P2-6) |
| 262 | **PARTIAL** | `Verification Property` | `Algebraic Data Types (`Record`, `Enum`, `Option`, `Result`)` | L1 Alethe | Wave 3 (P2-6) |
| 263 | **PARTIAL** | `Verification Property` | `Algebraic Data Types (`Record`, `Enum`, `Option`, `Result`)` | MIR M5 | Wave 3 (P2-7): expand M5 to generic monomorphs & nested List[Record] |
| 264 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L0 Kernel Cert | constant/interval bounds certified; full IEEE-754 uses L1 QF_FP |
| 265 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | L1 Alethe | Wave 3 (P2-6) |
| 266 | **PARTIAL** | `Verification Property` | `IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)` | MIR M5 | f64 subset |
| 267 | **GAP** | `Verification Property` | `Post-O2 LLVM Optimization Equivalence (Alive2-style TV)` | LLVM TV | Wave 2 (P1-3): add Post-O2 `opt -passes=default<O2>` TV equivalence pass |
| 268 | **GAP** | `Verification Property` | `Single-Source MIR -> LLVM AOT Codegen` | LLVM TV | Wave 2 (P1-4): progressive `taut-mir` -> LLVM AOT lowering |
| 269 | **PARTIAL** | `Verification Property` | `GPU Tile/Graph Safety & Workgroup Shared-Memory Race Freedom` | LLVM TV | Wave 3 (P2-8): add intra-workgroup shared-memory injective-index race-freedom proofs |
| 270 | **PARTIAL** | `Verification Property` | `Dependent Type Theory, Custom `inductive` & `Type u` (`std.proof`)` | L3 DepKernel | Wave 3 (P2-8): expose user-defined `inductive` / `Type u` in `std.proof` |
| 271 | **PARTIAL** | `Verification Property` | `Self-Hosted Stage-3 Compiler Linear Proof Gate (Bit-Exact Stage3==Stage4)` | MIR M5 | Wave 3 (P2-7): wire live `verified_core_mir.taut` linear SealedHandle gate into Stage-3 |
