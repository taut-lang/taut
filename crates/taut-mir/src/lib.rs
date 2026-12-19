//! Unified Typed SSA/CFG Middle-End IR (`taut-mir`) shared across `taut-verify`,
//! Cranelift JIT, LLVM AOT, and Wasm32 backends.
//!
//! Architecture & Dependency Direction:
//!   `taut-syntax` -> `taut-mir` -> `taut-verify` -> `taut-codegen` -> `taut-cli`
//!
//! Responsibilities:
//! 1. Lowers Taut AST into MLIR-style Typed SSA CFG basic blocks with explicit block arguments
//!    (`BasicBlock.params` + edge args on `Jump`/`Branch`) and explicit local variable slots.
//! 2. Accurately represents `if/else` value merges, short-circuit `&&`/`||`/`=>` (including RHS
//!    side effects and early `return`), and early `return` inside `let` / blocks / branches.
//! 3. Provides a strict static IR Verifier (`verify_mir_program`) enforcing SSA dominance,
//!    edge argument arity & `MirType` matching, and valid terminators.
//! 4. Provides an independent MIR Reference Evaluator (`eval_mir_fn`) for differential testing
//!    against Cranelift JIT and LLVM AOT.
//! 5. Applies optional side-table proof annotations (`MirProofHints`) and runs liveness
//!    (`run_last_use_move_pass`), constant folding, DCE, and FBIP drop-reuse pairing.

pub mod cfg_audit;
pub mod eval;
mod eval_builtins;
pub mod perceus;
pub mod rc_analysis;
pub mod tv_bv;
pub mod type_analysis;
pub mod verify;
pub mod wasm_json;

pub use cfg_audit::{CfgAuditDiagnostic, CfgAuditSpec, audit_mir_function_cfg, audit_program_cfg};
pub use eval::{
    MirValue, eval_mir_fn, eval_mir_fn_unchecked, eval_mir_fn_with_output,
    eval_mir_fn_with_output_or_err,
};
pub use eval_builtins::{reset_cov_counts, snapshot_cov_counts};
pub use verify::{MirVerifyError, verify_mir_fn, verify_mir_program, verify_mir_rc_plan};

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_syntax::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct MirVal(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BlockId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MirType {
    Int,
    UInt64,
    Int8,
    UInt8,
    Int16,
    UInt16,
    Int32,
    UInt32,
    Bool,
    Float,
    Float32,
    Text,
    Unit,
    Any,
}

impl MirType {
    /// True for any native integer scalar (`Int`, `UInt64`, or narrow `Int8..UInt32`).
    #[inline]
    pub fn is_int_like(self) -> bool {
        matches!(
            self,
            MirType::Int
                | MirType::UInt64
                | MirType::Int8
                | MirType::UInt8
                | MirType::Int16
                | MirType::UInt16
                | MirType::Int32
                | MirType::UInt32
        )
    }

    #[inline]
    pub fn is_u64(self) -> bool {
        matches!(self, MirType::UInt64)
    }

    /// Exact `(bits, signed)` specification for native integer types.
    #[inline]
    pub fn int_spec(self) -> Option<(u8, bool)> {
        match self {
            MirType::Int => Some((64, true)),
            MirType::UInt64 => Some((64, false)),
            MirType::Int8 => Some((8, true)),
            MirType::UInt8 => Some((8, false)),
            MirType::Int16 => Some((16, true)),
            MirType::UInt16 => Some((16, false)),
            MirType::Int32 => Some((32, true)),
            MirType::UInt32 => Some((32, false)),
            _ => None,
        }
    }

    #[inline]
    pub fn from_scalar_kind(sk: taut_syntax::layout::ScalarKind) -> Self {
        use taut_syntax::layout::ScalarKind;
        match sk {
            ScalarKind::I8 => MirType::Int8,
            ScalarKind::U8 => MirType::UInt8,
            ScalarKind::I16 => MirType::Int16,
            ScalarKind::U16 => MirType::UInt16,
            ScalarKind::I32 => MirType::Int32,
            ScalarKind::U32 => MirType::UInt32,
            ScalarKind::I64 => MirType::Int,
            ScalarKind::U64 => MirType::UInt64,
            ScalarKind::F32 => MirType::Float32,
            ScalarKind::F16 | ScalarKind::BF16 | ScalarKind::F64 => MirType::Float,
        }
    }

    #[inline]
    pub fn from_int_spec(bits: u8, signed: bool) -> Self {
        match (bits, signed) {
            (8, true) => MirType::Int8,
            (8, false) => MirType::UInt8,
            (16, true) => MirType::Int16,
            (16, false) => MirType::UInt16,
            (32, true) => MirType::Int32,
            (32, false) => MirType::UInt32,
            (64, false) => MirType::UInt64,
            _ => MirType::Int,
        }
    }

    #[inline]
    pub fn is_float_like(self) -> bool {
        matches!(self, MirType::Float | MirType::Float32)
    }

    #[inline]
    pub fn is_f32(self) -> bool {
        matches!(self, MirType::Float32)
    }

    /// Coarser ABI bucket (`Int` for all ints, `Float` for `Float`/`Float32`).
    #[inline]
    pub fn base_kind(self) -> MirType {
        if self.is_int_like() {
            MirType::Int
        } else if self.is_float_like() {
            MirType::Float
        } else {
            self
        }
    }

    pub fn compatible_with(self, other: MirType) -> bool {
        self == other
            || self == MirType::Any
            || other == MirType::Any
            || (self.is_int_like() && other.is_int_like())
            || (self.is_float_like() && other.is_float_like())
    }

    pub fn unify(self, other: MirType) -> MirType {
        if self == other {
            self
        } else if self == MirType::Any {
            other
        } else if other == MirType::Any {
            self
        } else if self.is_int_like() && other.is_int_like() {
            // Specific width/unsignedness takes precedence over generic `Int` literals.
            if self == MirType::Int {
                other
            } else if other == MirType::Int {
                self
            } else if self == MirType::UInt64 || other == MirType::UInt64 {
                MirType::UInt64
            } else {
                MirType::Int
            }
        } else if self.is_float_like() && other.is_float_like() {
            if self == MirType::Float32 || other == MirType::Float32 {
                MirType::Float32
            } else {
                MirType::Float
            }
        } else {
            MirType::Any
        }
    }

    pub fn display_str(self) -> &'static str {
        match self {
            MirType::Int => "Int",
            MirType::UInt64 => "UInt64",
            MirType::Int8 => "Int8",
            MirType::UInt8 => "UInt8",
            MirType::Int16 => "Int16",
            MirType::UInt16 => "UInt16",
            MirType::Int32 => "Int32",
            MirType::UInt32 => "UInt32",
            MirType::Bool => "Bool",
            MirType::Float => "Float",
            MirType::Float32 => "Float32",
            MirType::Text => "Text",
            MirType::Unit => "Unit",
            MirType::Any => "Any",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlockParam {
    pub val: MirVal,
    pub ty: MirType,
}

/// Side-table proof annotations optionally supplied by `taut-verify` after base MIR lowering.
/// Keeps `taut-mir` completely independent of `taut-verify`.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MirProofHints {
    pub proved_safe_indices: ProofSet,
    pub proved_no_overflow: ProofSet,
    /// Exact `(NodeId, inst)` keys of integer `/`/`%`/`/=`/`%=` statically proved non-zero divisor.
    /// Strictly separate from `proved_no_overflow` (which proves `!(lhs == MIN && rhs == -1)`).
    #[serde(default)]
    pub proved_nonzero_divs: ProofSet,
    pub stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    pub arena_verified_fns: BTreeSet<String>,
    pub fip_verified_fns: BTreeSet<String>,
    /// `ExprKind::Binary` (`<`, `<=`, `>`, `>=`) `NodeId`s statically resolved as `Text`
    /// comparisons in `VerifiedHir.text_cmp_nodes` (`DEF-03`).
    #[serde(default)]
    pub text_cmp_nodes: BTreeSet<NodeId>,
    /// Exact `(NodeId, inst)` keys of narrowing/sign-changing integer `as` casts statically
    /// proved in-range (`D-08`) so runtime cast range checks can be elided.
    #[serde(default)]
    pub infallible_casts: ProofSet,
    /// `Expr` / `Stmt::Assign` `NodeId`s inside `wrapping { ... }` blocks (`D-08` / `D-59`).
    #[serde(default)]
    pub wrapping_arith_nodes: BTreeSet<NodeId>,
    /// Pure `ExprKind::If` `NodeId`s statically proved always-true or always-false from
    /// `@distinct` / `type ... where` invariants (`W0451`) for zero-cost dead-branch folding.
    #[serde(default)]
    pub const_if_conds: BTreeMap<NodeId, bool>,
    /// Verified single-hop `From[E1]` for `E2` promotions on `ExprKind::Try` (`?`).
    #[serde(default)]
    pub try_error_conversions: BTreeMap<NodeId, taut_syntax::ResolvedConversion>,
    /// Verified single-hop `From`/`TryFrom`/nominal `type` conversions on `Cast` / `TryCast`.
    #[serde(default)]
    pub cast_conversions: BTreeMap<NodeId, taut_syntax::ResolvedConversion>,
    /// `NodeId` -> compile-time evaluated `T.type.{size, align, name, offset_of(field)}` or
    /// `x.type.{...}` constant value (`D-76`, 0 runtime bytes, 0 RTTI).
    #[serde(default)]
    pub comptime_type_props: BTreeMap<NodeId, taut_syntax::ComptimeTypePropVal>,
    /// Verified `@layout.niche(val)` sentinel specs (`type_or_enum_name -> NicheSpec`) for
    /// 0-tag-byte scalar `Option[T]` lowering across all MIR backends.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub niche_types: BTreeMap<String, taut_syntax::layout::NicheSpec>,
    /// Compact interned pool of span-stripped `TypeExpr`s projected from `VerifiedHir`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_pool: Vec<TypeExpr>,
    /// Authoritative checker-resolved expression type (`Expr.id -> index into type_pool`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub expr_type_ids: BTreeMap<NodeId, u32>,
    /// Authoritative concrete `impl ops.Drop` resolutions projected from `VerifiedHir` / `taut-lower`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub drop_impls: Vec<taut_syntax::ResolvedDropImpl>,
    /// Disables runtime overflow/narrowing-cast trap checks (`--unchecked-overflow`).
    #[serde(default)]
    pub unchecked_overflow: bool,
}

impl MirProofHints {
    /// Looks up the authoritative checker-resolved `TypeExpr` for `id` (`None` on `NodeId::DUMMY`).
    #[inline]
    pub fn expr_type(&self, id: NodeId) -> Option<&TypeExpr> {
        if !id.is_valid() {
            return None;
        }
        let idx = *self.expr_type_ids.get(&id)? as usize;
        self.type_pool.get(idx)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum MirInst {
    ConstInt { dst: MirVal, val: i64 },
    ConstFloat { dst: MirVal, val: f64 },
    ConstBool { dst: MirVal, val: bool },
    ConstText { dst: MirVal, val: String },
    /// Zero-alloc static `.rodata` raw byte pointer (`c"..."` / `b"..."` backing, D-55).
    ConstCStr { dst: MirVal, bytes: Vec<u8> },
    ConstUnit { dst: MirVal },
    LoadLocal {
        dst: MirVal,
        name: String,
        ty: MirType,
        is_last_use_move: bool,
        node_id: NodeId,
    },
    StoreLocal { name: String, val: MirVal },
    UnaryOp { dst: MirVal, op: String, operand: MirVal, ty: MirType },
    BinOp {
        dst: MirVal,
        op: String,
        lhs: MirVal,
        rhs: MirVal,
        ty: MirType,
        proved_no_overflow: bool,
        /// Statically proved `rhs != 0` for integer `Div`/`Mod`/`UDiv`/`UMod`.
        /// Independent of `proved_no_overflow` (signed `MIN / -1` guard); fails closed (`false`)
        /// on `NodeId::DUMMY` or unverified lowering.
        #[serde(default)]
        proved_nonzero_div: bool,
    },
    LoadIndex { dst: MirVal, target: MirVal, index: MirVal, proved_in_bounds: bool },
    StoreIndex { target: String, index: MirVal, val: MirVal, proved_in_bounds: bool },
    CastInt { dst: MirVal, operand: MirVal, bits: u8, signed: bool },
    AllocRecord {
        dst: MirVal,
        record: String,
        fields: Vec<(String, MirVal)>,
        stack_promoted: bool,
        reuse_from: Option<String>,
    },
    AllocEnum {
        dst: MirVal,
        enum_name: String,
        variant: String,
        fields: Vec<MirVal>,
    },
    EnumTagEq {
        dst: MirVal,
        target: MirVal,
        variant: String,
    },
    EnumFieldLoad {
        dst: MirVal,
        target: MirVal,
        index: usize,
        ty: MirType,
    },
    AllocTuple {
        dst: MirVal,
        elems: Vec<MirVal>,
    },
    TupleLoad {
        dst: MirVal,
        target: MirVal,
        index: usize,
        ty: MirType,
    },
    AllocList {
        dst: MirVal,
        elems: Vec<MirVal>,
    },
    FieldLoad { dst: MirVal, target: MirVal, field: String, ty: MirType },
    FieldStore { dst: MirVal, target: MirVal, field: String, val: MirVal },
    Call { dst: MirVal, callee: String, args: Vec<MirVal>, ty: MirType },
    /// Method call on a receiver value (`receiver.method(args)`).
    /// When `inout_slot` is `Some(slot)` (or `inout_field` is `Some((slot, field))`),
    /// value-semantic `inout self` mutations (e.g. `m.set(k, v)`, `s.finished.insert(w)`)
    /// write the updated receiver back to that local slot / record field.
    MethodCall {
        dst: MirVal,
        receiver: MirVal,
        method: String,
        args: Vec<MirVal>,
        ty: MirType,
        inout_slot: Option<String>,
        inout_field: Option<(String, String)>,
    },
    RcMove { var: String, node_id: NodeId },
    /// Explicit lexical scope-exit drop for an aggregate/RC local slot (`name`).
    /// Emitted in reverse declaration order at block exit, `return`, `?` early-return,
    /// `break`, `continue`, and `match`-arm exit (after any `defer` blocks run).
    /// Enables exact RAII `Drop` timing and O(1) loop-local Perceus reclamation in MIR backends.
    DropLocal { name: String },
    /// D-37: Takes the raw memory address of an addressable scalar/pointer local slot
    /// (`Ptr.of(x)` / `MutPtr.of(x)`). Marks `name` as address-taken across all backends so
    /// stack-slot backing and narrow read/write aliasing are identical across MIR eval,
    /// Cranelift JIT, LLVM AOT, Wasm32, and Kova.
    AddrOfLocal {
        dst: MirVal,
        name: String,
        is_mut: bool,
        width_bytes: u8,
        signed: bool,
        is_float: bool,
    },
    /// D-37: Explicit width-typed raw memory load (`p.read()` / `p.read_volatile()`).
    /// Encodes exact pointee byte width (`1 | 2 | 4 | 8`), signedness, float/bool tag,
    /// and volatility directly in MIR.
    MemLoad {
        dst: MirVal,
        ptr: MirVal,
        width_bytes: u8,
        signed: bool,
        is_float: bool,
        is_bool: bool,
        volatile: bool,
    },
    /// D-37: Explicit width-typed raw memory store (`p.write(v)` / `p.write_volatile(v)`).
    MemStore {
        ptr: MirVal,
        val: MirVal,
        width_bytes: u8,
        is_float: bool,
        volatile: bool,
    },
    /// Runtime trap instruction (e.g. unreachable exhaustive-match fallthrough).
    /// Unlike `Unsupported`, `Trap` is a valid lowered MIR operation handled uniformly
    /// by MIR optimization passes, `mir_verify`, reference eval, LLVM, Wasm32, and JIT.
    Trap { reason: String },
    /// Explicit Fail-Closed placeholder emitted whenever an AST construct's exact semantics
    /// are outside the current MIR lowering subset (e.g., closures, `await`, `comptime`).
    /// Never folded away by DCE; causes `eval_mir_fn` to return `Err` and `verify_program_via_mir`
    /// to return `MirVerifyOutcome::Unsupported`.
    Unsupported { dst: MirVal, reason: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum MirTerminator {
    Jump {
        target: BlockId,
        args: Vec<MirVal>,
    },
    Branch {
        cond: MirVal,
        then_bb: BlockId,
        then_args: Vec<MirVal>,
        else_bb: BlockId,
        else_args: Vec<MirVal>,
    },
    Return(Option<MirVal>),
    Unreachable,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BasicBlock {
    pub id: BlockId,
    pub label: String,
    pub params: Vec<BlockParam>,
    pub insts: Vec<MirInst>,
    pub term: MirTerminator,
}

/// Loop metadata recorded during MIR lowering for structured `while` loops.
/// Preserves the exact lexical slot bindings (`entry_var_map`) active at the loop header so
/// downstream verifiers resolve `invariants` and `decreases` by lexical slot identity rather
/// than raw source spelling.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MirLoopInfo {
    pub hdr_bb: BlockId,
    pub body_bb: Option<BlockId>,
    pub exit_bb: Option<BlockId>,
    pub cond_blocks: BTreeSet<BlockId>,
    pub loop_blocks: BTreeSet<BlockId>,
    pub entry_var_map: BTreeMap<String, String>,
    pub has_break: bool,
    pub has_continue: bool,
    pub has_nested_loop: bool,
    pub cond_has_side_effect_or_exit: bool,
    pub invariants: Vec<Expr>,
    pub decreases: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirStackArrayMeta {
    pub elem_ty_name: String,
    pub elem_mir_ty: MirType,
    pub elem_bytes: u8,
    pub elem_signed: bool,
    pub len: usize,
}

pub fn resolve_mir_stack_array_meta(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    ptr_width: u8,
) -> Option<MirStackArrayMeta> {
    let mut cur = ty;
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, args, .. } if args.is_empty() => {
                if let Some(base) = aliases.get(name) {
                    cur = base;
                } else {
                    return None;
                }
            }
            TypeExpr::Array { elem, len, .. } => {
                let mut ecur = elem.as_ref();
                for _ in 0..16 {
                    if let TypeExpr::Named { name, args, .. } = ecur
                        && args.is_empty()
                        && let Some(base) = aliases.get(name)
                    {
                        ecur = base;
                    } else {
                        break;
                    }
                }
                let TypeExpr::Named { name, args, .. } = ecur else {
                    return None;
                };
                if !args.is_empty() && !matches!(name.as_str(), "Ptr" | "MutPtr") {
                    return None;
                }
                let (elem_mir_ty, elem_bytes, elem_signed) = match name.as_str() {
                    "Int8" => (MirType::Int8, 1, true),
                    "UInt8" | "Byte" => (MirType::UInt8, 1, false),
                    "Bool" => (MirType::Bool, 1, false),
                    "Int16" => (MirType::Int16, 2, true),
                    "UInt16" => (MirType::UInt16, 2, false),
                    "Int32" | "CInt" => (MirType::Int32, 4, true),
                    "UInt32" | "CUInt" => (MirType::UInt32, 4, false),
                    "Float32" => (MirType::Float32, 4, false),
                    "Int" | "Int64" => (MirType::Int, 8, true),
                    "ISize" => if ptr_width == 32 {
                        (MirType::Int32, 4, true)
                    } else {
                        (MirType::Int, 8, true)
                    },
                    "UInt64" => (MirType::UInt64, 8, false),
                    "USize" | "CSize" => if ptr_width == 32 {
                        (MirType::UInt32, 4, false)
                    } else {
                        (MirType::UInt64, 8, false)
                    },
                    "Float" | "Float64" => (MirType::Float, 8, false),
                    "Ptr" | "MutPtr" | "CStr" => (MirType::Int, 8, false),
                    _ => return None,
                };
                return Some(MirStackArrayMeta {
                    elem_ty_name: name.clone(),
                    elem_mir_ty,
                    elem_bytes,
                    elem_signed,
                    len: *len,
                });
            }
            _ => return None,
        }
    }
    None
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MirFunction {
    pub name: String,
    pub params: Vec<(String, String)>,
    pub param_types: Vec<MirType>,
    /// Indices of `inout` parameters that write their mutated final local value back to the caller.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inout_params: Vec<usize>,
    /// Per-`MirInst::Call` (`dst` SSA value) caller writeback slots: `Vec<(param_idx, caller_slot)>`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub call_inout_writebacks: BTreeMap<MirVal, Vec<(usize, String)>>,
    /// Zero-copy unique move-out annotations for nested `inout` path projections:
    /// maps a leaf `FieldLoad`/`LoadIndex` destination `MirVal` (unconditionally overwritten right
    /// after the call with zero intervening non-`inout` arg evaluation) to the ordered ancestor
    /// container `MirVal`s above the leaf's parent (`FieldLoad.target`/`LoadIndex.target`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub inout_move_out_loads: BTreeMap<MirVal, Vec<MirVal>>,
    pub ret_ty: String,
    pub ret_mir_ty: MirType,
    pub is_arena: bool,
    pub is_fip: bool,
    pub is_no_heap_alloc: bool,
    #[serde(default)]
    pub is_no_cow: bool,
    pub is_checkfree: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub link_section: Option<String>,
    #[serde(default)]
    pub is_naked: bool,
    #[serde(default)]
    pub is_used: bool,
    pub blocks: Vec<BasicBlock>,
    pub loops: Vec<MirLoopInfo>,
    pub val_types: BTreeMap<MirVal, MirType>,
    /// Exact `(bits, signed)` integer width for narrow/unsigned SSA integer values (`Int8..UInt64`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub val_int_widths: BTreeMap<MirVal, (u8, bool)>,
    /// Source line numbers for SSA value definitions (exact trap line numbers for MIR -> LLVM lowering).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub val_lines: BTreeMap<MirVal, u32>,
    /// Exact source spans for SSA value definitions (`D-03`/`D-06` lossless MIR diagnostics).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub val_spans: BTreeMap<MirVal, Span>,
    /// Per-instruction source spans keyed by `(BlockId, inst_idx)` for CFG safety audits.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub inst_spans: BTreeMap<(BlockId, usize), Span>,
    /// Per-block terminator source spans.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub term_spans: BTreeMap<BlockId, Span>,
    /// Optional frontend desugar origin per SSA value for lossless user-facing diagnostics.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub val_origins: BTreeMap<MirVal, DesugarOrigin>,
    /// SSA value definitions (e.g. unary negation `-x`) statically proved overflow-free.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub proved_no_overflow_vals: BTreeSet<MirVal>,
    /// SSA `MirInst::BinOp` (`Lt`/`Le`/`Gt`/`Ge`) destination values statically resolved as
    /// lexicographical UTF-8 `Text` comparisons via `VerifiedHir.text_cmp_nodes` (`DEF-03`).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub text_cmp_vals: BTreeSet<MirVal>,
    /// SSA `MirInst::BinOp` (`Eq`/`Ne`) destination values statically resolved as direct scalar
    /// tag comparisons over plain (non-`@ffi.repr`) unit enums (zero helper call, zero `switch`).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub unit_enum_eq_vals: BTreeSet<MirVal>,
    pub local_types: BTreeMap<String, MirType>,
    /// Exact nominal AST type names keyed by alpha-renamed MIR slot (e.g. `ev` vs `ev$0`) so
    /// shadowed or reused lexical names in disjoint scopes never alias each other's types.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub local_type_names: BTreeMap<String, String>,
    /// Exact nominal AST type names keyed by SSA `MirVal` (omitting `"Any"`), eliminating
    /// duplicate nominal type reconstruction in downstream MIR backends (`taut-kova`, `taut-llvm`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub val_type_names: BTreeMap<MirVal, String>,
    /// Fixed-size scalar/POD stack array metadata keyed by MIR local slot name (`[T; N]`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub local_stack_arrays: BTreeMap<String, MirStackArrayMeta>,
    /// Fixed-size scalar/POD stack array metadata keyed by SSA `MirVal`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub val_stack_arrays: BTreeMap<MirVal, MirStackArrayMeta>,
    /// Exact `NodeId`s of identifier reads proved to be Last-Use Moves (zero `rc_inc`/`rc_dec`).
    /// Keyed by `NodeId` (never raw byte offset `span.start`), so multi-file, macro-expanded,
    /// and synthetic AST nodes can never alias.
    pub last_use_move_nodes: BTreeSet<NodeId>,
    pub stack_promoted_locals: BTreeSet<String>,
    /// FBIP drop-reuse pairs: `(block_idx, inst_idx) -> dropped_local_name` whose heap slot can be reused in-place.
    pub fbip_reuse_pairs: BTreeMap<(usize, usize), String>,
    /// Local slot names owned by a stackless async state machine frame (managed by `taut_async_frame_alloc`,
    /// never dropped on individual `__poll` returns).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub async_frame_vars: BTreeSet<String>,
    pub folded_constants: usize,
    pub dce_removed: usize,
}

/// Parses a `.rodata` fixed lookup table load callee emitted by `taut-mir`:
/// - `__mir_rodata_load::<name>` -> `Some((name, true))` (bounds statically proved by L0/Z3!)
/// - `__mir_rodata_load_chk::<name>` -> `Some((name, false))` (emit runtime bounds check)
pub fn parse_rodata_load_callee(callee: &str) -> Option<(&str, bool)> {
    if let Some(name) = callee.strip_prefix("__mir_rodata_load::") {
        Some((name, true))
    } else if let Some(name) = callee.strip_prefix("__mir_rodata_load_chk::") {
        Some((name, false))
    } else {
        None
    }
}

/// Parses a mutable `@static_global`/`@thread_local` load callee (`__mir_static_load::<name>`).
pub fn parse_static_load_callee(callee: &str) -> Option<&str> {
    callee.strip_prefix("__mir_static_load::")
}

/// Parses a mutable `@static_global`/`@thread_local` store callee (`__mir_static_store::<name>`).
pub fn parse_static_store_callee(callee: &str) -> Option<&str> {
    callee.strip_prefix("__mir_static_store::")
}

/// Parses a `static_addr(<name>)` callee (`__mir_static_addr::<name>`).
pub fn parse_static_addr_callee(callee: &str) -> Option<&str> {
    callee.strip_prefix("__mir_static_addr::")
}

/// Metadata for a module-level `@static_global var` / `@thread_local var` scalar/pointer slot (`DEF-81`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MirStaticGlobal {
    pub name: String,
    pub ty: MirType,
    pub is_thread_local: bool,
    pub init_bits: i64,
    #[serde(default)]
    pub cstr_bytes: Option<Vec<u8>>,
    #[serde(default)]
    pub link_section: Option<String>,
    #[serde(default)]
    pub is_used: bool,
}

fn default_mir_pointer_width() -> u8 {
    64
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MirProgram {
    pub functions: Vec<MirFunction>,
    /// Immutable compile-time constant scalar fixed-size lookup tables lowered to static `.rodata`.
    #[serde(default)]
    pub rodata_arrays: BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
    /// Mutable module-level `@static_global` / `@thread_local` scalar/pointer slots (`DEF-81`).
    #[serde(default)]
    pub static_globals: BTreeMap<String, MirStaticGlobal>,
    /// Authoritative concrete `impl ops.Drop` table propagated from `VerifiedHir` -> `taut-lower`
    /// -> `MirProgram` and consumed identically by LLVM AOT, Cranelift JIT, and Kova KIR.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub drop_impls: Vec<taut_syntax::ResolvedDropImpl>,
    /// Target pointer width in bits (`32` for Wasm32/RV32/Cortex-M/x86, `64` otherwise).
    #[serde(default = "default_mir_pointer_width")]
    pub pointer_width: u8,
}

impl MirProgram {
    /// Returns all canonical, short, and monomorphized-base type names with custom `impl ops.Drop`.
    pub fn drop_type_names(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for ds in &self.drop_impls {
            out.insert(ds.target_type.clone());
            let short = ds
                .target_type
                .rsplit('.')
                .next()
                .unwrap_or(&ds.target_type);
            out.insert(short.to_string());
            if let Some(base) = short.split("__mono__").next() {
                out.insert(base.to_string());
            }
        }
        out
    }

    /// Returns all canonical, short, and monomorphized-base enum type names with custom `impl ops.Drop`.
    pub fn custom_drop_enum_types(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for ds in &self.drop_impls {
            if ds.is_enum {
                out.insert(ds.target_type.clone());
                let short = ds
                    .target_type
                    .rsplit('.')
                    .next()
                    .unwrap_or(&ds.target_type);
                out.insert(short.to_string());
                if let Some(base) = short.split("__mono__").next() {
                    out.insert(base.to_string());
                }
            }
        }
        out
    }

    /// Resolves the authoritative concrete `ResolvedDropImpl` for `ty_name`, preferring exact /
    /// monomorphized matches over generic base matches.
    pub fn custom_drop_for_type(&self, ty_name: &str) -> Option<&taut_syntax::ResolvedDropImpl> {
        if self.drop_impls.is_empty() {
            return None;
        }
        let trimmed = ty_name.trim();
        let no_gen = trimmed.split('[').next().unwrap_or(trimmed).trim();
        let short = no_gen.rsplit('.').next().unwrap_or(no_gen);
        let mono_base = short.split("__mono__").next().unwrap_or(short);
        self.drop_impls
            .iter()
            .find(|d| d.target_type == trimmed || d.target_type == no_gen)
            .or_else(|| {
                self.drop_impls.iter().find(|d| {
                    let ds_short = d.target_type.rsplit('.').next().unwrap_or(&d.target_type);
                    ds_short == short
                })
            })
            .or_else(|| {
                if mono_base != short {
                    self.drop_impls.iter().find(|d| {
                        let ds_short = d.target_type.rsplit('.').next().unwrap_or(&d.target_type);
                        ds_short == mono_base
                    })
                } else {
                    None
                }
            })
    }
}

/// Exact two's-complement integer truncation + sign/zero extension matching Cranelift JIT
/// and LLVM AOT `normalize_scalar` bit-for-bit.
pub fn eval_cast_int(v: i64, bits: u8, signed: bool) -> Result<i64, String> {
    match (bits, signed) {
        (8, true) => Ok((v as i8) as i64),
        (8, false) => Ok((v as u8) as i64),
        (16, true) => Ok((v as i16) as i64),
        (16, false) => Ok((v as u16) as i64),
        (32, true) => Ok((v as i32) as i64),
        (32, false) => Ok((v as u32) as i64),
        (64, true) | (64, false) => Ok(v),
        _ => Err(format!(
            "unsupported MIR CastInt width={} signed={}",
            bits, signed
        )),
    }
}

fn resolve_int_cast_spec(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    refined_aliases: &BTreeSet<String>,
    ptr_width: u8,
) -> Option<(u8, bool)> {
    let mut cur = ty;
    let mut seen = BTreeSet::new();
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, args, .. } if args.is_empty() => match name.as_str() {
                "Int" | "Int64" => return Some((64, true)),
                "ISize" => return Some((if ptr_width == 32 { 32 } else { 64 }, true)),
                "UInt64" => return Some((64, false)),
                "USize" | "CSize" => return Some((if ptr_width == 32 { 32 } else { 64 }, false)),
                "Int32" | "CInt" => return Some((32, true)),
                "UInt32" | "CUInt" => return Some((32, false)),
                "Int16" => return Some((16, true)),
                "UInt16" => return Some((16, false)),
                "Int8" => return Some((8, true)),
                "UInt8" | "Byte" => return Some((8, false)),
                other => {
                    if refined_aliases.contains(other) || !seen.insert(other.to_string()) {
                        return None;
                    }
                    cur = aliases.get(other)?;
                }
            },
            _ => return None,
        }
    }
    None
}

fn resolve_record_name_ty(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    known_records: &BTreeSet<String>,
) -> Option<String> {
    let mut cur = ty;
    let mut seen = BTreeSet::new();
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, args, .. } if args.is_empty() => {
                if known_records.contains(name) {
                    return Some(name.clone());
                }
                if !seen.insert(name.clone()) {
                    return None;
                }
                cur = aliases.get(name)?;
            }
            _ => return None,
        }
    }
    None
}

pub(crate) fn resolve_transparent_alias_mir(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    distinct_aliases: &BTreeSet<String>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
) -> TypeExpr {
    let mut cur = ty.clone();
    for _ in 0..8 {
        if let TypeExpr::Named { name, args, .. } = &cur {
            if distinct_aliases.contains(name) || niches.contains_key(name) {
                break;
            }
            if args.is_empty()
                && let Some(base) = aliases.get(name)
            {
                cur = base.clone();
                continue;
            }
        }
        break;
    }
    cur
}

pub(crate) fn niche_spec_for_type_mir(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    distinct_aliases: &BTreeSet<String>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
) -> Option<taut_syntax::layout::NicheSpec> {
    if niches.is_empty() {
        return None;
    }
    let cur = resolve_transparent_alias_mir(ty, aliases, distinct_aliases, niches);
    if let TypeExpr::Named { name, .. } = &cur {
        return niches.get(name).copied();
    }
    None
}

pub(crate) fn niche_option_spec_mir(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    distinct_aliases: &BTreeSet<String>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
) -> Option<taut_syntax::layout::NicheSpec> {
    if niches.is_empty() {
        return None;
    }
    let cur = resolve_transparent_alias_mir(ty, aliases, distinct_aliases, niches);
    if let TypeExpr::Named { name, args, .. } = &cur
        && name == "Option"
        && args.len() == 1
    {
        return niche_spec_for_type_mir(&args[0], aliases, distinct_aliases, niches);
    }
    None
}

pub(crate) fn erase_niche_type_expr_mir(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    distinct_aliases: &BTreeSet<String>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
    depth: usize,
) -> TypeExpr {
    if niches.is_empty() || depth > 12 {
        return ty.clone();
    }
    if let Some(spec) = niche_option_spec_mir(ty, aliases, distinct_aliases, niches) {
        return TypeExpr::Named {
            name: spec.scalar.canonical_name().to_string(),
            version: None,
            args: Vec::new(),
            span: ty.span(),
        };
    }
    match ty {
        TypeExpr::Named { name, version, args, span } => {
            if args.is_empty()
                && distinct_aliases.contains(name)
                && let Some(spec) = niches.get(name)
            {
                return TypeExpr::Named {
                    name: spec.scalar.canonical_name().to_string(),
                    version: None,
                    args: Vec::new(),
                    span: *span,
                };
            }
            if args.is_empty()
                && !distinct_aliases.contains(name)
                && !niches.contains_key(name)
                && let Some(base) = aliases.get(name)
            {
                let eb = erase_niche_type_expr_mir(base, aliases, distinct_aliases, niches, depth + 1);
                if eb.display_name() != base.display_name() {
                    return eb;
                }
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args
                    .iter()
                    .map(|a| erase_niche_type_expr_mir(a, aliases, distinct_aliases, niches, depth + 1))
                    .collect(),
                span: *span,
            }
        }
        TypeExpr::Tuple(elems, span) => TypeExpr::Tuple(
            elems
                .iter()
                .map(|e| erase_niche_type_expr_mir(e, aliases, distinct_aliases, niches, depth + 1))
                .collect(),
            *span,
        ),
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(erase_niche_type_expr_mir(elem, aliases, distinct_aliases, niches, depth + 1)),
            len: *len,
            span: *span,
        },
        TypeExpr::Fn { params, ret, effects, contract, span } => TypeExpr::Fn {
            params: params
                .iter()
                .map(|p| erase_niche_type_expr_mir(p, aliases, distinct_aliases, niches, depth + 1))
                .collect(),
            ret: ret
                .as_ref()
                .map(|r| Box::new(erase_niche_type_expr_mir(r, aliases, distinct_aliases, niches, depth + 1))),
            effects: effects.clone(),
            contract: contract.clone(),
            span: *span,
        },
        TypeExpr::Dyn { .. } => ty.clone(),
    }
}

pub(crate) fn resolve_mir_type_with_niches(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    distinct_aliases: &BTreeSet<String>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
    ptr_width: u8,
) -> MirType {
    if let Some(spec) = niche_option_spec_mir(ty, aliases, distinct_aliases, niches) {
        return MirType::from_scalar_kind(spec.scalar);
    }
    resolve_mir_type(ty, aliases, ptr_width)
}

fn resolve_mir_type(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    ptr_width: u8,
) -> MirType {
    let mut cur = ty;
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int" | "Int64" | "Ptr" | "MutPtr" | "CStr" => return MirType::Int,
                "ISize" => {
                    return if ptr_width == 32 {
                        MirType::Int32
                    } else {
                        MirType::Int
                    };
                }
                "UInt64" => return MirType::UInt64,
                "USize" | "CSize" => {
                    return if ptr_width == 32 {
                        MirType::UInt32
                    } else {
                        MirType::UInt64
                    };
                }
                "Int8" => return MirType::Int8,
                "UInt8" | "Byte" => return MirType::UInt8,
                "Int16" => return MirType::Int16,
                "UInt16" => return MirType::UInt16,
                "Int32" | "CInt" => return MirType::Int32,
                "UInt32" | "CUInt" => return MirType::UInt32,
                "Bool" => return MirType::Bool,
                "Float32" => return MirType::Float32,
                "Float" | "Float16" | "BFloat16" | "Float64" => return MirType::Float,
                "Text" | "String" => return MirType::Text,
                "Unit" => return MirType::Unit,
                other => {
                    if let Some(base) = aliases.get(other) {
                        cur = base;
                    } else {
                        return MirType::Any;
                    }
                }
            },
            _ => return MirType::Any,
        }
    }
    MirType::Any
}

mod lower;
mod lower_match;
pub mod passes;
pub use passes::*;
use lower::*;
use lower_match::*;

/// Returns `true` if `mf` contains any `MirInst::Unsupported` placeholder (incomplete lowering).
/// All downstream optimization passes that eliminate RC ops or reuse heap cells MUST bail out
/// conservatively when this returns `true`!
pub fn has_unsupported_inst(mf: &MirFunction) -> bool {
    mf.blocks
        .iter()
        .any(|bb| bb.insts.iter().any(|inst| matches!(inst, MirInst::Unsupported { .. })))
}

/// Returns `true` if `mf` contains any raw-pointer/memory MIR instruction (`AddrOfLocal`,
/// `MemLoad`, `MemStore`). Optimization passes that assume non-aliasing locals (e.g.
/// last-use RC moves and FBIP heap-slot reuse) conservatively bail out when this is true.
pub fn has_unsafe_mem_inst(mf: &MirFunction) -> bool {
    mf.blocks.iter().any(|bb| {
        bb.insts.iter().any(|inst| {
            matches!(
                inst,
                MirInst::AddrOfLocal { .. }
                    | MirInst::MemLoad { .. }
                    | MirInst::MemStore { .. }
            )
        })
    })
}

/// Static upfront eligibility check for executing `entry_fn` via `taut-mir` (`eval_mir_fn`).
///
/// Walks the entire reachable call graph from `entry_fn` BEFORE executing a single instruction
/// and rejects any `MirInst::Unsupported` placeholder, non-`MIR_EVAL` builtin, or unlowered
/// external/FFI callee so callers can choose between MIR, JIT, or AOT deterministically upfront
/// (never running halfway through side effects and hitting `Unsupported`).
pub fn check_mir_exec_eligibility(mir: &MirProgram, entry_fn: &str) -> Result<(), String> {
    check_mir_exec_eligibility_for_entries(mir, &[entry_fn])
}

/// Static upfront eligibility check for executing one or more entry functions (e.g. `taut test`)
/// via `taut-mir`.
pub fn check_mir_exec_eligibility_for_entries<S: AsRef<str>>(
    mir: &MirProgram,
    entries: &[S],
) -> Result<(), String> {
    let fn_map: BTreeMap<&str, &MirFunction> = mir
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut queue: std::collections::VecDeque<&str> = std::collections::VecDeque::new();
    for e in entries {
        let name = e.as_ref();
        if !fn_map.contains_key(name) {
            return Err(format!(
                "entry function `{}` was not lowered to MIR",
                name
            ));
        }
        if visited.insert(name) {
            queue.push_back(name);
        }
    }

    while let Some(cur_name) = queue.pop_front() {
        let Some(mf) = fn_map.get(cur_name) else {
            continue;
        };
        for bb in &mf.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::Unsupported { reason, .. } => {
                        return Err(format!(
                            "function `{}` contains construct unsupported by MIR evaluator: {}",
                            cur_name, reason
                        ));
                    }
                    MirInst::Call { callee, .. } => {
                        if let Some(target_fn) = fn_map.get(callee.as_str()) {
                            if visited.insert(target_fn.name.as_str()) {
                                queue.push_back(target_fn.name.as_str());
                            }
                            continue;
                        }
                        if parse_static_load_callee(callee).is_some()
                            || parse_static_store_callee(callee).is_some()
                            || parse_static_addr_callee(callee).is_some()
                        {
                            return Err(format!(
                                "function `{}` accesses mutable `@static_global`/`@thread_local` storage (unsupported by pure MIR evaluator)",
                                cur_name
                            ));
                        }
                        if callee.starts_with("__mir_")
                            || callee.starts_with("__print_")
                            || matches!(
                                callee.as_str(),
                                "int_to_f32"
                                    | "u64_to_f32"
                                    | "u64_to_f64"
                                    | "float_to_f32"
                                    | "f32_to_f64"
                                    | "float_to_uint"
                                    | "parse_int"
                                    | "is_finite"
                                    | "float_is_finite"
                                    | "display"
                                    | "hash"
                                    | "eq"
                                    | "Bytes.new"
                                    | "Bytes.filled"
                                    | "Map.new"
                                    | "Set.new"
                                    | "List.filled"
                                    | "Text.from_int"
                                    | "Text.from_float"
                                    | "Text.from_f32"
                                    | "Text.from_byte"
                                    | "Float.parse"
                                    | "Float.parse_lossy"
                                    | "Float32.parse"
                                    | "Float32.parse_lossy"
                                    | "Float.from_bits"
                                    | "Float32.from_bits"
                                    | "saturating_mul"
                                    | "taut_cov_hit"
                            )
                        {
                            continue;
                        }
                        if let Some(decl) = taut_syntax::lookup_builtin_decl(callee) {
                            if !decl.targets.contains(taut_syntax::TargetSupport::MIR_EVAL) {
                                return Err(format!(
                                    "builtin `{}` (called in `{}`) is not supported by the MIR evaluator",
                                    callee, cur_name
                                ));
                            }
                            continue;
                        }
                        return Err(format!(
                            "external or unlowered callee `{}` (called in `{}`) is not supported by the MIR evaluator",
                            callee, cur_name
                        ));
                    }
                    MirInst::MethodCall { method, .. } => {
                        // Conservatively check any lowered user impl method matching `::<method>` / `__<method>`.
                        let suffix_dunder = format!("__{}", method);
                        for (fname, _) in &fn_map {
                            if fname.ends_with(&suffix_dunder) && visited.insert(fname) {
                                queue.push_back(fname);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

/// Lowers an AST `Program` directly into unoptimized base Typed SSA/CFG MIR (zero verifier dependency).
/// Suitable as input to `verify_mir_program`, `eval_mir_fn`, and MIR-based static verification!
pub fn lower_program_to_mir(program: &Program) -> MirProgram {
    lower_program_core(program, &MirProofHints::default(), false, false)
}

/// Lowers an AST `Program` into unoptimized base Typed SSA/CFG MIR carrying verified
/// `MirProofHints` so MIR->LLVM translation validation uses the exact proof annotations
/// supplied to codegen.
pub fn lower_program_to_mir_with_hints(program: &Program, hints: &MirProofHints) -> MirProgram {
    lower_program_core(program, hints, false, false)
}

/// Lowers `program` including `ghost` functions for CFG safety verification (`cfg_audit`).
/// Never used for runtime codegen (runtime backends use `lower_program_to_mir` / `lower_program_to_ssa_mir`).
pub fn lower_program_to_mir_for_audit(program: &Program) -> MirProgram {
    lower_program_core(program, &MirProofHints::default(), false, true)
}

/// Lowers a `Program` into Typed SSA/CFG MIR with optional proof hints and runs optimization passes
/// (Last-Use Move liveness, constant folding, DCE, FBIP drop-reuse pairing).
pub fn lower_program_to_ssa_mir(program: &Program, hints: &MirProofHints) -> MirProgram {
    lower_program_core(program, hints, true, false)
}

/// Returns `true` if `blk` references any mutable `@static_global`/`@thread_local`
/// variable or calls raw-pointer atomic / `static_addr` runtime primitives (`D-35`).
/// Functions matching this predicate bypass SSA MIR lowering so AST backends emit
/// direct `@taut_static_*` / native LLVM atomic instructions without constant-folding.
pub fn block_uses_raw_atomic_or_static(
    blk: &taut_syntax::Block,
    mutable_statics: &BTreeSet<String>,
) -> bool {
    fn in_expr(e: &Expr, mutable_statics: &BTreeSet<String>) -> bool {
        match &e.kind {
            ExprKind::Ident(name) => mutable_statics.contains(name),
            ExprKind::Call { callee, args } => {
                if matches!(
                    &callee.kind,
                    ExprKind::Ident(f)
                        if matches!(
                            f.as_str(),
                            "atomic_load_raw"
                                | "atomic_store_raw"
                                | "atomic_xchg_raw"
                                | "atomic_fetch_add_raw"
                                | "atomic_fetch_sub_raw"
                                | "atomic_cas_raw"
                                | "atomic_cas_val_raw"
                                | "static_addr"
                        )
                ) {
                    return true;
                }
                in_expr(callee, mutable_statics)
                    || args.iter().any(|a| in_expr(&a.value, mutable_statics))
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index { target: left, index: right }
            | ExprKind::Range { start: left, end: right } => {
                in_expr(left, mutable_statics) || in_expr(right, mutable_statics)
            }
            ExprKind::Unary { expr: x, .. }
            | ExprKind::Cast { expr: x, .. }
            | ExprKind::TryCast { expr: x, .. }
            | ExprKind::MatchPred { scrutinee: x, .. }
            | ExprKind::Field { target: x, .. }
            | ExprKind::TupleIndex { target: x, .. } => in_expr(x, mutable_statics),
            ExprKind::If { cond, then_block, else_branch } => {
                in_expr(cond, mutable_statics)
                    || in_blk(then_block, mutable_statics)
                    || else_branch
                        .as_deref()
                        .is_some_and(|e| in_expr(e, mutable_statics))
            }
            ExprKind::Match { scrutinee, arms } => {
                in_expr(scrutinee, mutable_statics)
                    || arms.iter().any(|a| in_expr(&a.body, mutable_statics))
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => in_blk(b, mutable_statics),
            ExprKind::Lambda { body: b, .. } => in_expr(b, mutable_statics),
            ExprKind::List(es) | ExprKind::Tuple(es) => {
                es.iter().any(|x| in_expr(x, mutable_statics))
            }
            ExprKind::RecordLit { fields, .. } => {
                fields.iter().any(|(_, v)| in_expr(v, mutable_statics))
            }
            _ => false,
        }
    }
    fn in_blk(b: &taut_syntax::Block, mutable_statics: &BTreeSet<String>) -> bool {
        for s in &b.stmts {
            let hit = match s {
                Stmt::Let { value, .. }
                | Stmt::Expr { expr: value, .. }
                | Stmt::Assert { cond: value, .. } => in_expr(value, mutable_statics),
                Stmt::Assign { target, value, .. } => {
                    in_expr(target, mutable_statics) || in_expr(value, mutable_statics)
                }
                Stmt::Return { value: Some(v), .. } => in_expr(v, mutable_statics),
                Stmt::While { cond, body, .. } => {
                    in_expr(cond, mutable_statics) || in_blk(body, mutable_statics)
                }
                Stmt::For { iter, body, .. } => {
                    in_expr(iter, mutable_statics) || in_blk(body, mutable_statics)
                }
                _ => false,
            };
            if hit {
                return true;
            }
        }
        b.tail
            .as_deref()
            .is_some_and(|e| in_expr(e, mutable_statics))
    }
    in_blk(blk, mutable_statics)
}

pub(crate) type EnumVariantFieldSpec =
    (String, String, Vec<(String, MirType, TypeExpr, Option<Expr>)>);

fn lower_program_core(
    program: &Program,
    hints: &MirProofHints,
    run_opts: bool,
    include_ghost: bool,
) -> MirProgram {
    let ptr_width: u8 = if program.target_cfg.pointer_width == 32 {
        32
    } else {
        64
    };
    let has_repr_int_enum = program.items.iter().any(|it| {
        matches!(
            it,
            Item::Enum(e)
                if e.type_params.is_empty()
                    && taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some()
        )
    });
    let has_fn_params = taut_syntax::closure_mono::program_has_fn_params(program);
    let lowered_prog_owned;
    let program = if has_repr_int_enum || has_fn_params {
        let mut p = program.clone();
        if has_fn_params {
            taut_syntax::closure_mono::monomorphize_non_escaping_closures(&mut p);
        }
        if has_repr_int_enum {
            taut_syntax::layout::lower_repr_int_enum_items(&mut p.items);
        }
        lowered_prog_owned = p;
        &lowered_prog_owned
    } else {
        program
    };
    let active_niches: BTreeMap<String, taut_syntax::layout::NicheSpec> =
        if !hints.niche_types.is_empty() {
            hints.niche_types.clone()
        } else {
            taut_syntax::layout::LayoutEngine::from_program(program).niches
        };
    let mut aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut refined_aliases: BTreeSet<String> = BTreeSet::new();
    let mut distinct_aliases: BTreeSet<String> = BTreeSet::new();
    let mut bitfields: BTreeMap<String, taut_syntax::layout::BitfieldLayout> = BTreeMap::new();
    let has_bitfields = program.items.iter().any(|it| matches!(it, Item::Bitfield(_)));
    let bf_layout_eng = if has_bitfields {
        Some(taut_syntax::layout::LayoutEngine::from_program(program))
    } else {
        None
    };
    for item in &program.items {
        match item {
            Item::TypeAlias(ta) if ta.type_params.is_empty() && ta.variadic_param.is_none() => {
                aliases.insert(ta.name.clone(), ta.base.clone());
                if ta.predicate.is_some() {
                    refined_aliases.insert(ta.name.clone());
                }
                if ta.is_distinct {
                    distinct_aliases.insert(ta.name.clone());
                }
            }
            Item::Enum(e) if e.type_params.is_empty() => {
                if let Some(repr_ty) = taut_syntax::layout::explicit_int_repr_attr(&e.attrs) {
                    aliases.insert(e.name.clone(), repr_ty);
                }
            }
            Item::Bitfield(bf) => {
                aliases.insert(bf.name.clone(), bf.backing_ty.clone());
                if let Some(ref eng) = bf_layout_eng
                    && let Some(bfl) = eng.bitfield_layout(&bf.name)
                {
                    bitfields.insert(bf.name.clone(), bfl);
                }
            }
            _ => {}
        }
    }
    // Transitive closure: if `type AliasPos = Pos` and `Pos` is refined, `AliasPos` is also refined.
    let mut changed_ref = true;
    while changed_ref {
        changed_ref = false;
        for (name, base) in &aliases {
            if !refined_aliases.contains(name)
                && let TypeExpr::Named { name: bname, args, .. } = base
                && args.is_empty()
                && refined_aliases.contains(bname)
            {
                refined_aliases.insert(name.clone());
                changed_ref = true;
            }
        }
    }
    let mut known_records: BTreeSet<String> = BTreeSet::new();
    let mut c_value_records: BTreeSet<String> = BTreeSet::new();
    let mut record_field_types: BTreeMap<(String, String), MirType> = BTreeMap::new();
    let mut record_field_ast_types: BTreeMap<(String, String), TypeExpr> = BTreeMap::new();
    let mut record_field_defaults: BTreeMap<String, Vec<(String, Expr)>> = BTreeMap::new();
    let mut const_values: BTreeMap<String, MirConst> = BTreeMap::new();
    let mut const_exprs: BTreeMap<String, Expr> = BTreeMap::new();
    let mut const_ast_types: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut rodata_arrays: BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec> = BTreeMap::new();
    let mut static_globals: BTreeMap<String, MirStaticGlobal> = BTreeMap::new();
    let mut static_global_ast_types: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut enum_variants: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let mut enum_variant_fields: BTreeMap<String, EnumVariantFieldSpec> = BTreeMap::new();
    let mut known_enums: BTreeSet<String> = BTreeSet::new();
    let mut plain_unit_enums: BTreeSet<String> = BTreeSet::new();
    let mut known_type_names: BTreeSet<String> = BTreeSet::new();
    // Built-in Option / Result variants & standard collections
    enum_variants.insert("None".into(), ("Option".into(), 0));
    enum_variants.insert("Option.None".into(), ("Option".into(), 0));
    enum_variants.insert("Some".into(), ("Option".into(), 1));
    enum_variants.insert("Option.Some".into(), ("Option".into(), 1));
    enum_variants.insert("Ok".into(), ("Result".into(), 1));
    enum_variants.insert("Result.Ok".into(), ("Result".into(), 1));
    enum_variants.insert("Err".into(), ("Result".into(), 1));
    enum_variants.insert("Result.Err".into(), ("Result".into(), 1));
    for bt in [
        "Option", "Result", "Map", "Set", "OrderedMap", "OrderedSet", "List",
        "Bytes", "Text", "Bool", "Float", "Float64", "Float32",
        "Int", "Int64", "Int32", "Int16", "Int8", "ISize",
        "UInt64", "UInt32", "UInt16", "UInt8", "USize", "Byte",
        "Float16x8", "Float32x4", "Float32x8", "Float64x4", "Int32x4", "Int64x4", "UInt8x16",
        "Ptr", "MutPtr", "AtomicInt", "Mutex", "Channel", "Weak",
    ] {
        known_type_names.insert(bt.into());
    }

    let mut inout_self_methods: BTreeSet<String> = BTreeSet::new();
    for m in [
        "set",
        "insert",
        "remove",
        "clear",
        "extend",
        "retain",
        "reserve",
        "rehash",
        "push",
        "pop",
        "append",
        "append_range",
        "copy_range",
        "push_text",
        "append_text",
        "push_u16_le",
        "push_u16_be",
        "push_u32_le",
        "push_u32_be",
        "push_u64_le",
        "push_u64_be",
        "write_u16_le",
        "write_u16_be",
        "write_u32_le",
        "write_u32_be",
        "write_u64_le",
        "write_u64_be",
    ] {
        inout_self_methods.insert(m.into());
    }

    for item in &program.items {
        match item {
            Item::Record(r) => {
                known_type_names.insert(r.name.clone());
                let is_c_layout = r.attrs.iter().any(|a| {
                    matches!(
                        a.name.as_str(),
                        "ffi.repr" | "ffi.packed" | "ffi.align" | "mem.packed" | "mem.align"
                    ) || a.name == "repr"
                });
                if is_c_layout {
                    c_value_records.insert(r.name.clone());
                }
                if r.type_params.is_empty() {
                    known_records.insert(r.name.clone());
                    let mut defs: Vec<(String, Expr)> = Vec::new();
                    for fl in &r.fields {
                        let mty = resolve_mir_type_with_niches(
                            &fl.ty,
                            &aliases,
                            &distinct_aliases,
                            &active_niches,
                            ptr_width,
                        );
                        record_field_types.insert((r.name.clone(), fl.name.clone()), mty);
                        record_field_ast_types
                            .insert((r.name.clone(), fl.name.clone()), fl.ty.clone());
                        if !fl.is_ghost
                            && let Some(def_e) = &fl.default
                        {
                            defs.push((fl.name.clone(), def_e.clone()));
                        }
                    }
                    if !defs.is_empty() {
                        record_field_defaults.insert(r.name.clone(), defs);
                    }
                }
            }
            Item::Enum(en) => {
                known_type_names.insert(en.name.clone());
                if en.type_params.is_empty() {
                    known_enums.insert(en.name.clone());
                }
                let is_repr_int = en.type_params.is_empty()
                    && taut_syntax::layout::enum_repr_int_scalar(en).is_some();
                if en.type_params.is_empty()
                    && !is_repr_int
                    && !en.variants.is_empty()
                    && en.variants.iter().all(|v| v.fields.is_empty())
                {
                    plain_unit_enums.insert(en.name.clone());
                }
                if !is_repr_int {
                    for v in &en.variants {
                        let arity = v.fields.len();
                        enum_variants
                            .entry(v.name.clone())
                            .or_insert_with(|| (en.name.clone(), arity));
                        enum_variants
                            .insert(format!("{}.{}", en.name, v.name), (en.name.clone(), arity));
                        if v.is_named_fields() {
                            let fspecs: Vec<(String, MirType, TypeExpr, Option<Expr>)> = v
                                .fields
                                .iter()
                                .map(|fl| {
                                    (
                                        fl.name.clone(),
                                        resolve_mir_type_with_niches(
                                            &fl.ty,
                                            &aliases,
                                            &distinct_aliases,
                                            &active_niches,
                                            ptr_width,
                                        ),
                                        fl.ty.clone(),
                                        fl.default.clone(),
                                    )
                                })
                                .collect();
                            let spec = (en.name.clone(), v.name.clone(), fspecs);
                            enum_variant_fields
                                .entry(v.name.clone())
                                .or_insert_with(|| spec.clone());
                            enum_variant_fields
                                .insert(format!("{}.{}", en.name, v.name), spec);
                        }
                    }
                }
            }
            Item::Const(c) => {
                const_ast_types.insert(c.name.clone(), c.ty.clone());
                if c.is_mutable_static() {
                    let ty = resolve_mir_type_with_niches(
                        &c.ty,
                        &aliases,
                        &distinct_aliases,
                        &active_niches,
                        ptr_width,
                    );
                    static_global_ast_types.insert(c.name.clone(), c.ty.clone());
                    let is_none = matches!(&c.value.kind, ExprKind::Ident(s) if s == "None")
                        || matches!(&c.value.kind, ExprKind::Field { target, field } if field == "None" && matches!(&target.kind, ExprKind::Ident(e) if e == "Option"));
                    let init_bits = if is_none
                        && let Some(spec) =
                            niche_option_spec_mir(&c.ty, &aliases, &distinct_aliases, &active_niches)
                    {
                        spec.raw_i64()
                    } else {
                        c.value.eval_static_init_bits()
                    };
                    static_globals.insert(
                        c.name.clone(),
                        MirStaticGlobal {
                            name: c.name.clone(),
                            ty,
                            is_thread_local: matches!(
                                c.storage,
                                taut_syntax::StaticStorage::ThreadLocal
                            ),
                            init_bits,
                            cstr_bytes: c.value.as_static_cstr_bytes().map(|b| b.to_vec()),
                            link_section: taut_syntax::codegen_link_section_attr(&c.attrs)
                                .map(|s| s.to_string()),
                            is_used: taut_syntax::has_codegen_used_attr(&c.attrs),
                        },
                    );
                    continue;
                }
                let cv = match &c.value.kind {
                    ExprKind::Int(n) => Some(MirConst::Int(*n)),
                    ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
                        ExprKind::Int(n) => Some(MirConst::Int(n.wrapping_neg())),
                        ExprKind::Float(x) => Some(MirConst::Float(-x)),
                        _ => None,
                    },
                    ExprKind::Bool(b) => Some(MirConst::Bool(*b)),
                    ExprKind::Float(x) => Some(MirConst::Float(*x)),
                    ExprKind::Str(s) => Some(MirConst::Text(s.clone())),
                    ExprKind::CStr(bytes) => Some(MirConst::CStr(bytes.clone())),
                    _ => None,
                };
                if let Some(val) = cv {
                    const_values.insert(c.name.clone(), val);
                } else {
                    if let Some(spec) = taut_syntax::ast_helpers::extract_rodata_array_spec(c) {
                        rodata_arrays.insert(c.name.clone(), spec);
                    }
                    const_exprs.insert(c.name.clone(), c.value.clone());
                }
            }
            Item::TypeAlias(ta) => {
                known_type_names.insert(ta.name.clone());
            }
            Item::Bitfield(bf) => {
                known_type_names.insert(bf.name.clone());
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if let Some(p0) = m.params.first() {
                        if p0.name == "self" && p0.is_inout {
                            inout_self_methods.insert(m.name.clone());
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut full_type_aliases: BTreeMap<String, TypeAliasDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            full_type_aliases.insert(ta.name.clone(), ta.clone());
        }
    }
    let mut fn_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut method_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Fn(f) if !f.is_ghost && f.type_params.is_empty() => {
                *fn_name_counts.entry(f.name.clone()).or_insert(0) += 1;
            }
            Item::Impl(imp) if imp.type_params.is_empty() => {
                let tname = imp.target_ty.display_name();
                if !tname.contains('[') {
                    for m in &imp.methods {
                        if !m.is_ghost && m.type_params.is_empty() {
                            *method_name_counts
                                .entry(format!("{}.{}", tname, m.name))
                                .or_insert(0) += 1;
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut fn_ret_types: BTreeMap<String, MirType> = BTreeMap::new();
    let mut fn_inout_params: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for int_bi in [
        "len",
        "wrapping_add",
        "wrapping_sub",
        "wrapping_mul",
        "saturating_add",
        "saturating_sub",
        "saturating_mul",
    ] {
        fn_ret_types.insert(int_bi.into(), MirType::Int);
    }
    fn_ret_types.insert("print".into(), MirType::Unit);
    fn_ret_types.insert("raw_asm".into(), MirType::Unit);
    fn_ret_types.insert("asm_memory_barrier".into(), MirType::Unit);
    fn_ret_types.insert("atomic_fence".into(), MirType::Int);
    fn_ret_types.insert("rc_is_immortal".into(), MirType::Bool);
    let mut fn_ret_records: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_ret_ast: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut fn_param_ast: BTreeMap<String, Vec<TypeExpr>> = BTreeMap::new();
    let mut from_impls: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut try_from_impls: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut fn_overloads: BTreeMap<String, Vec<(String, Vec<MirType>, Option<MirType>)>> =
        BTreeMap::new();
    let mut fn_variadic: BTreeMap<String, (usize, MirType)> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let is_ov = fn_name_counts.get(&f.name).copied().unwrap_or(0) > 1;
                let has_var = f.params.last().is_some_and(|p| p.is_variadic);
                let fixed_n = if has_var { f.params.len() - 1 } else { f.params.len() };
                let var_elem_ty = if has_var {
                    Some(resolve_mir_type_with_niches(
                        &f.params[fixed_n].ty,
                        &aliases,
                        &distinct_aliases,
                        &active_niches,
                        ptr_width,
                    ))
                } else {
                    None
                };
                let mir_name = if is_ov {
                    let sig = overload_sig_key(&f.params, &f.type_params, &full_type_aliases);
                    let m = mangled_overload_name(&f.name, &sig);
                    let ptys: Vec<MirType> = f.params[..fixed_n]
                        .iter()
                        .map(|p| {
                            resolve_mir_type_with_niches(
                                &p.ty,
                                &aliases,
                                &distinct_aliases,
                                &active_niches,
                                ptr_width,
                            )
                        })
                        .collect();
                    fn_overloads
                        .entry(f.name.clone())
                        .or_default()
                        .push((m.clone(), ptys, var_elem_ty));
                    m
                } else {
                    f.name.clone()
                };
                if let Some(vt) = var_elem_ty {
                    fn_variadic.insert(mir_name.clone(), (fixed_n, vt));
                }
                let rt = f
                    .ret_ty
                    .as_ref()
                    .map(|t| {
                        resolve_mir_type_with_niches(
                            t,
                            &aliases,
                            &distinct_aliases,
                            &active_niches,
                            ptr_width,
                        )
                    })
                    .unwrap_or(MirType::Unit);
                fn_ret_types.insert(mir_name.clone(), rt);
                fn_param_ast.insert(
                    mir_name.clone(),
                    f.params.iter().map(|p| p.effective_type()).collect(),
                );
                let io_idxs: Vec<usize> = f
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| p.is_inout)
                    .map(|(i, _)| i)
                    .collect();
                if !io_idxs.is_empty() {
                    fn_inout_params.insert(mir_name.clone(), io_idxs);
                }
                if let Some(ret_ast) = &f.ret_ty {
                    fn_ret_ast.insert(mir_name.clone(), ret_ast.clone());
                    if let Some(rn) = resolve_record_name_ty(ret_ast, &aliases, &known_records) {
                        fn_ret_records.insert(mir_name.clone(), rn);
                    }
                }
            }
            Item::Impl(imp) => {
                let tname = imp.target_ty.display_name();
                if let Some(TypeExpr::Named { name: iname, args: iargs, .. }) = &imp.interface
                    && iname == "From"
                    && !imp.methods.iter().any(|m| m.name == "from")
                    && let Some(src_ty) = iargs.first()
                {
                    let base_qname = format!("{}.from", tname);
                    from_impls.entry((tname.clone(), src_ty.display_name())).or_insert(base_qname);
                }
                for m in &imp.methods {
                    let base_qname = format!("{}.{}", tname, m.name);
                    let qname = if method_name_counts.get(&base_qname).copied().unwrap_or(0) > 1 {
                        let sig = overload_sig_key(&m.params, &m.type_params, &full_type_aliases);
                        mangled_overload_name(&base_qname, &sig)
                    } else {
                        base_qname
                    };
                    if let Some(TypeExpr::Named { name: iname, args: iargs, .. }) = &imp.interface {
                        let is_from = iname == "From" || iname.ends_with(".From");
                        let is_try_from = iname == "TryFrom" || iname.ends_with(".TryFrom");
                        if is_from && m.name == "from" {
                            if let Some(src_ty) = iargs.first() {
                                from_impls.insert((tname.clone(), src_ty.display_name()), qname.clone());
                            }
                        } else if is_try_from && m.name == "try_from" {
                            if let Some(src_ty) = iargs.first() {
                                try_from_impls.insert((tname.clone(), src_ty.display_name()), qname.clone());
                            }
                        }
                    }
                    let rt = m
                        .ret_ty
                        .as_ref()
                        .map(|t| {
                            resolve_mir_type_with_niches(
                                t,
                                &aliases,
                                &distinct_aliases,
                                &active_niches,
                                ptr_width,
                            )
                        })
                        .unwrap_or(MirType::Unit);
                    fn_ret_types.insert(qname.clone(), rt);
                    fn_param_ast.insert(
                        qname.clone(),
                        m.params
                            .iter()
                            .map(|p| {
                                let et = p.effective_type();
                                if et.display_name() == "Self" {
                                    imp.target_ty.clone()
                                } else {
                                    et
                                }
                            })
                            .collect(),
                    );
                    let io_idxs: Vec<usize> = m
                        .params
                        .iter()
                        .enumerate()
                        .filter(|(_, p)| p.is_inout)
                        .map(|(i, _)| i)
                        .collect();
                    if !io_idxs.is_empty() {
                        fn_inout_params.insert(qname.clone(), io_idxs);
                    }
                    if let Some(ret_ast) = &m.ret_ty {
                        let eff_ret_ast = if ret_ast.display_name() == "Self" {
                            imp.target_ty.clone()
                        } else {
                            ret_ast.clone()
                        };
                        fn_ret_ast.insert(qname.clone(), eff_ret_ast);
                        if ret_ast.display_name() == "Self" && known_records.contains(&tname) {
                            fn_ret_records.insert(qname.clone(), tname.clone());
                        } else if let Some(rn) =
                            resolve_record_name_ty(ret_ast, &aliases, &known_records)
                        {
                            fn_ret_records.insert(qname.clone(), rn);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut lower_fn_list: Vec<(String, &FnDecl, Option<String>)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if (include_ghost || !f.is_ghost) && f.type_params.is_empty() {
                    let mir_name = if fn_name_counts.get(&f.name).copied().unwrap_or(0) > 1 {
                        let sig = overload_sig_key(&f.params, &f.type_params, &full_type_aliases);
                        mangled_overload_name(&f.name, &sig)
                    } else {
                        f.name.clone()
                    };
                    lower_fn_list.push((mir_name, f, None));
                }
            }
            Item::Impl(imp) => {
                if !imp.type_params.is_empty() {
                    continue;
                }
                let tname = imp.target_ty.display_name();
                // Skip generic stdlib container impls (handled canonically in MIR evaluator)
                if tname.contains('[') {
                    continue;
                }
                for m in &imp.methods {
                    if (include_ghost || !m.is_ghost) && m.type_params.is_empty() {
                        let base_qname = format!("{}.{}", tname, m.name);
                        let qname = if method_name_counts.get(&base_qname).copied().unwrap_or(0) > 1 {
                            let sig = overload_sig_key(&m.params, &m.type_params, &full_type_aliases);
                            mangled_overload_name(&base_qname, &sig)
                        } else {
                            base_qname
                        };
                        lower_fn_list.push((qname, m, Some(tname.clone())));
                    }
                }
            }
            _ => {}
        }
    }

    let mut functions = Vec::new();
    for (full_name, f, self_record_ty) in lower_fn_list {
        let cur_ret_ast = f.ret_ty.as_ref().map(|rt| {
            if rt.display_name() == "Self" {
                if let Some(sr) = &self_record_ty {
                    return TypeExpr::Named {
                        name: sr.clone(),
                        version: None,
                        args: Vec::new(),
                        span: Span::default(),
                    };
                }
            }
            rt.clone()
        });
        let mut lowerer = FnLowerer::new(
            &full_name,
            hints,
            &aliases,
            &full_type_aliases,
            &refined_aliases,
            &distinct_aliases,
            &active_niches,
            &bitfields,
            &known_records,
            &known_enums,
            &plain_unit_enums,
            &c_value_records,
            &record_field_types,
            &record_field_ast_types,
            &record_field_defaults,
            &fn_ret_types,
            &fn_ret_records,
            &fn_overloads,
            &fn_variadic,
            &const_values,
            &const_exprs,
            &const_ast_types,
            &rodata_arrays,
            &static_globals,
            &static_global_ast_types,
            &enum_variants,
            &enum_variant_fields,
            &known_type_names,
            &inout_self_methods,
            &fn_inout_params,
            &from_impls,
            &try_from_impls,
            &fn_ret_ast,
            &fn_param_ast,
            &program.node_provenance,
            self_record_ty.clone(),
            cur_ret_ast,
            ptr_width,
        );
        let mut param_types = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let eff_ty = p.effective_type();
            let pty = resolve_mir_type_with_niches(
                &eff_ty,
                &aliases,
                &distinct_aliases,
                &active_niches,
                ptr_width,
            );
            param_types.push(pty);
            let slot = lowerer.alloc_local_slot(&p.name, pty);
            if !p.is_variadic {
                let p_ast = if p.ty.display_name() == "Self" {
                    if let Some(sr) = &self_record_ty {
                        TypeExpr::Named {
                            name: sr.clone(),
                            version: None,
                            args: Vec::new(),
                            span: Span::default(),
                        }
                    } else {
                        p.ty.clone()
                    }
                } else {
                    p.ty.clone()
                };
                lowerer.local_ast_types.insert(slot.clone(), p_ast);
            }
            if p.name == "self" {
                if let Some(sr) = &self_record_ty {
                    if known_records.contains(sr) {
                        lowerer.local_records.insert(slot.clone(), sr.clone());
                    }
                }
            } else if !p.is_variadic {
                if let Some(rn) = resolve_record_name_ty(&p.ty, &aliases, &known_records) {
                    lowerer.local_records.insert(slot, rn);
                }
            }
            if p.is_inout {
                lowerer.non_movable.insert(p.name.clone());
            }
        }
        let ret_mir_ty = f
            .ret_ty
            .as_ref()
            .map(|t| {
                resolve_mir_type_with_niches(
                    t,
                    &aliases,
                    &distinct_aliases,
                    &active_niches,
                    ptr_width,
                )
            })
            .unwrap_or(MirType::Unit);
        for a in &f.attrs {
            if a.name == "__taut_async_frame_vars" {
                for arg in &a.args {
                    if let ExprKind::Str(vname) = &arg.value.kind {
                        lowerer.async_frame_vars.insert(vname.clone());
                    }
                }
            }
        }
        lowerer.pending_expected_ast = lowerer.cur_fn_ret_ast.clone();
        let tail = lowerer.lower_block(&f.body);
        if !lowerer.cur_terminated {
            let ret_v = if ret_mir_ty == MirType::Unit {
                None
            } else {
                tail
            };
            lowerer.set_term(MirTerminator::Return(ret_v));
        }
        let (pruned_blocks, pruned_loops, pruned_inst_spans, pruned_term_spans) =
            prune_unreachable_blocks(
                lowerer.blocks,
                lowerer.loops,
                lowerer.inst_spans,
                lowerer.term_spans,
            );
        let val_int_widths: BTreeMap<MirVal, (u8, bool)> = lowerer
            .val_types
            .iter()
            .filter_map(|(&v, &ty)| ty.int_spec().map(|spec| (v, spec)))
            .collect();
        let erase_ty_for_mir_meta = |t: &TypeExpr| -> TypeExpr {
            erase_niche_type_expr_mir(t, &aliases, &distinct_aliases, &active_niches, 0)
        };
        let mut mf = MirFunction {
            name: full_name.clone(),
            params: f
                .params
                .iter()
                .map(|p| (p.name.clone(), erase_ty_for_mir_meta(&p.ty).display_name()))
                .collect(),
            param_types,
            inout_params: f
                .params
                .iter()
                .enumerate()
                .filter(|(_, p)| p.is_inout)
                .map(|(i, _)| i)
                .collect(),
            call_inout_writebacks: lowerer.call_inout_writebacks,
            inout_move_out_loads: lowerer.inout_move_out_loads,
            ret_ty: f
                .ret_ty
                .as_ref()
                .map(|t| erase_ty_for_mir_meta(t).display_name())
                .unwrap_or_else(|| "Unit".into()),
            ret_mir_ty,
            is_arena: hints.arena_verified_fns.contains(&full_name),
            is_fip: hints.fip_verified_fns.contains(&full_name),
            is_no_heap_alloc: f.attrs.iter().any(|a| a.name == "mem.no_heap"),
            is_no_cow: f.attrs.iter().any(|a| a.name == "mem.no_cow"),
            is_checkfree: f.attrs.iter().any(|a| a.name == "verify.checkfree"),
            link_section: taut_syntax::codegen_link_section_attr(&f.attrs).map(str::to_string),
            is_naked: taut_syntax::has_codegen_naked_attr(&f.attrs),
            is_used: taut_syntax::has_codegen_used_attr(&f.attrs),
            blocks: pruned_blocks,
            loops: pruned_loops,
            val_types: lowerer.val_types,
            val_int_widths,
            val_lines: lowerer.val_lines,
            val_spans: lowerer.val_spans,
            inst_spans: pruned_inst_spans,
            term_spans: pruned_term_spans,
            val_origins: lowerer.val_origins,
            proved_no_overflow_vals: lowerer.proved_no_overflow_vals,
            text_cmp_vals: lowerer.text_cmp_vals,
            unit_enum_eq_vals: lowerer.unit_enum_eq_vals,
            local_types: lowerer.local_types,
            local_type_names: lowerer
                .local_ast_types
                .iter()
                .map(|(k, t)| (k.clone(), erase_ty_for_mir_meta(t).display_name()))
                .collect(),
            val_type_names: lowerer
                .val_ast_types
                .iter()
                .filter_map(|(v, t)| {
                    let dn = erase_ty_for_mir_meta(t).display_name();
                    if dn.is_empty() || dn == "Any" {
                        None
                    } else {
                        Some((*v, dn))
                    }
                })
                .collect(),
            local_stack_arrays: lowerer
                .local_ast_types
                .iter()
                .filter_map(|(k, t)| {
                    let et = erase_ty_for_mir_meta(t);
                    resolve_mir_stack_array_meta(&et, &aliases, ptr_width).map(|m| (k.clone(), m))
                })
                .collect(),
            val_stack_arrays: lowerer
                .val_ast_types
                .iter()
                .filter_map(|(v, t)| {
                    let et = erase_ty_for_mir_meta(t);
                    resolve_mir_stack_array_meta(&et, &aliases, ptr_width).map(|m| (*v, m))
                })
                .collect(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: lowerer.stack_promoted,
            fbip_reuse_pairs: BTreeMap::new(),
            async_frame_vars: lowerer.async_frame_vars,
            folded_constants: 0,
            dce_removed: 0,
        };
        if run_opts {
            if !lowerer.has_try_or_closure_or_loop_break {
                let dup_nodes: BTreeSet<NodeId> = lowerer
                    .seen_load_nodes
                    .into_iter()
                    .filter(|&(_, cnt)| cnt > 1)
                    .map(|(nid, _)| nid)
                    .collect();
                run_last_use_move_pass(&mut mf, &lowerer.non_movable, &dup_nodes);
            }
            run_const_fold_pass(&mut mf);
            run_dce_pass(&mut mf);
            run_fbip_reuse_pass(&mut mf);
        }
        functions.push(mf);
    }
    MirProgram {
        functions,
        rodata_arrays,
        static_globals,
        drop_impls: hints.drop_impls.clone(),
        pointer_width: ptr_width,
    }
}

/// Backend-agnostic scalar loop-invariant expression decoded from `MirLoopInfo.invariants`,
/// shared by `taut-llvm` and `taut-kova` Translation Validation without duplicating AST matching.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirScalarExpr {
    Int(i64),
    Bool(bool),
    Var(String),
    Unary(UnOp, Box<MirScalarExpr>),
    Binary(BinOp, Box<MirScalarExpr>, Box<MirScalarExpr>),
}

impl MirScalarExpr {
    pub fn from_ast(expr: &Expr) -> Option<Self> {
        match &expr.kind {
            ExprKind::Int(n) => Some(Self::Int(*n)),
            ExprKind::Bool(b) => Some(Self::Bool(*b)),
            ExprKind::Ident(name) => Some(Self::Var(name.clone())),
            ExprKind::Unary { op, expr: inner } => {
                Some(Self::Unary(*op, Box::new(Self::from_ast(inner)?)))
            }
            ExprKind::Binary { op, left, right } => Some(Self::Binary(
                *op,
                Box::new(Self::from_ast(left)?),
                Box::new(Self::from_ast(right)?),
            )),
            _ => None,
        }
    }
}


