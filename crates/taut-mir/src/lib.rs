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

pub mod eval;
pub mod verify;

pub use eval::{MirValue, eval_mir_fn, eval_mir_fn_with_output};
pub use verify::{MirVerifyError, verify_mir_fn, verify_mir_program};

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
    Bool,
    Float,
    Text,
    Unit,
    Any,
}

impl MirType {
    pub fn compatible_with(self, other: MirType) -> bool {
        self == other || self == MirType::Any || other == MirType::Any
    }

    pub fn unify(self, other: MirType) -> MirType {
        if self == other {
            self
        } else if self == MirType::Any {
            other
        } else if other == MirType::Any {
            self
        } else {
            MirType::Any
        }
    }

    pub fn display_str(self) -> &'static str {
        match self {
            MirType::Int => "Int",
            MirType::Bool => "Bool",
            MirType::Float => "Float",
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
    pub stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    pub arena_verified_fns: BTreeSet<String>,
    pub fip_verified_fns: BTreeSet<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum MirInst {
    ConstInt { dst: MirVal, val: i64 },
    ConstFloat { dst: MirVal, val: f64 },
    ConstBool { dst: MirVal, val: bool },
    ConstText { dst: MirVal, val: String },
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
    /// Explicit Fail-Closed placeholder emitted whenever an AST construct's exact semantics
    /// are outside the current MIR lowering subset (e.g., `match`, narrowing casts, `try`).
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
    pub ret_ty: String,
    pub ret_mir_ty: MirType,
    pub is_arena: bool,
    pub is_fip: bool,
    pub is_no_heap_alloc: bool,
    pub is_checkfree: bool,
    pub blocks: Vec<BasicBlock>,
    pub loops: Vec<MirLoopInfo>,
    pub val_types: BTreeMap<MirVal, MirType>,
    pub local_types: BTreeMap<String, MirType>,
    /// Exact `NodeId`s of identifier reads proved to be Last-Use Moves (zero `rc_inc`/`rc_dec`).
    /// Keyed by `NodeId` (never raw byte offset `span.start`), so multi-file, macro-expanded,
    /// and synthetic AST nodes can never alias.
    pub last_use_move_nodes: BTreeSet<NodeId>,
    pub stack_promoted_locals: BTreeSet<String>,
    /// FBIP drop-reuse pairs: `(block_idx, inst_idx) -> dropped_local_name` whose heap slot can be reused in-place.
    pub fbip_reuse_pairs: BTreeMap<(usize, usize), String>,
    pub folded_constants: usize,
    pub dce_removed: usize,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MirProgram {
    pub functions: Vec<MirFunction>,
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
        (64, true) => Ok(v),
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
) -> Option<(u8, bool)> {
    let mut cur = ty;
    let mut seen = BTreeSet::new();
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, args, .. } if args.is_empty() => match name.as_str() {
                "Int" | "Int64" | "ISize" => return Some((64, true)),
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

fn resolve_mir_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> MirType {
    let mut cur = ty;
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" | "UInt8" | "UInt16"
                | "UInt32" | "UInt64" | "USize" | "Byte" | "CInt" | "CUInt" | "CSize" => {
                    return MirType::Int;
                }
                "Bool" => return MirType::Bool,
                "Float" | "Float16" | "BFloat16" | "Float32" | "Float64" => return MirType::Float,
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

#[derive(Debug, Clone)]
struct LoopFrame {
    label: Option<String>,
    hdr_bb: BlockId,
    exit_bb: BlockId,
    loop_info_idx: Option<usize>,
    result_slot: Option<String>,
    defer_depth: usize,
}

#[derive(Debug, Clone)]
enum MirConst {
    Int(i64),
    Bool(bool),
    Float(f64),
    Text(String),
}

struct FnLowerer<'a> {
    hints: &'a MirProofHints,
    aliases: &'a BTreeMap<String, TypeExpr>,
    refined_aliases: &'a BTreeSet<String>,
    known_records: &'a BTreeSet<String>,
    record_field_types: &'a BTreeMap<(String, String), MirType>,
    record_field_int_specs: &'a BTreeMap<(String, String), (u8, bool)>,
    fn_ret_types: &'a BTreeMap<String, MirType>,
    fn_ret_int_specs: &'a BTreeMap<String, (u8, bool)>,
    fn_ret_records: &'a BTreeMap<String, String>,
    fn_overloads: &'a BTreeMap<String, Vec<(String, Vec<MirType>, Option<MirType>)>>,
    fn_variadic: &'a BTreeMap<String, (usize, MirType)>,
    const_values: &'a BTreeMap<String, MirConst>,
    const_exprs: &'a BTreeMap<String, Expr>,
    /// Maps unqualified variant name (e.g. `Takeover`, `TermNone`, `Ok`) or qualified
    /// `Enum.Variant` to `(enum_name, arity)`.
    enum_variants: &'a BTreeMap<String, (String, usize)>,
    /// Set of known enum / static collection type names (e.g. `Map`, `Set`, `LeaseEvent`).
    known_type_names: &'a BTreeSet<String>,
    /// Set of method names known to mutate `inout self` (both stdlib collections and user impls).
    inout_self_methods: &'a BTreeSet<String>,
    /// Map of function name -> indices of `inout` parameters for free-function `inout` writebacks.
    fn_inout_params: &'a BTreeMap<String, Vec<usize>>,
    /// `From[Src] for Dst`: `(dst_ty_name, src_ty_name) -> mir_fn_name`.
    from_impls: &'a BTreeMap<(String, String), String>,
    /// AST return types for functions and methods (for `?` `From` conversion and `.into()`).
    fn_ret_ast: &'a BTreeMap<String, TypeExpr>,
    /// Enclosing `impl` target type name for `Self` substitution.
    self_type_name: Option<String>,
    /// Current concrete function name (for instantiation-specific proof queries).
    fn_name: String,
    /// Current function's AST return type (for `?` `From` conversion and `return x.into()`).
    cur_fn_ret_ast: Option<TypeExpr>,
    /// Current expected AST type (set during typed `let`, `return`, etc. for `.into()`).
    pending_expected_ast: Option<TypeExpr>,
    next_val: u32,
    next_slot_id: u32,
    blocks: Vec<BasicBlock>,
    loops: Vec<MirLoopInfo>,
    loop_stack: Vec<LoopFrame>,
    defer_scopes: Vec<Vec<(BTreeMap<String, String>, Block)>>,
    cur_bb: usize,
    cur_terminated: bool,
    val_types: BTreeMap<MirVal, MirType>,
    val_int_specs: BTreeMap<MirVal, (u8, bool)>,
    val_is_int_lit: BTreeSet<MirVal>,
    val_records: BTreeMap<MirVal, String>,
    val_ast_types: BTreeMap<MirVal, TypeExpr>,
    local_types: BTreeMap<String, MirType>,
    local_int_specs: BTreeMap<String, (u8, bool)>,
    local_records: BTreeMap<String, String>,
    local_ast_types: BTreeMap<String, TypeExpr>,
    var_map: BTreeMap<String, String>,
    used_slots: BTreeSet<String>,
    stack_promoted: BTreeSet<String>,
    /// Variables conservatively excluded from Last-Use Move.
    non_movable: BTreeSet<String>,
    call_inout_writebacks: BTreeMap<MirVal, Vec<(usize, String)>>,
    has_try_or_closure_or_loop_break: bool,
    seen_load_nodes: BTreeMap<NodeId, usize>,
}

impl<'a> FnLowerer<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        fn_name: &str,
        hints: &'a MirProofHints,
        aliases: &'a BTreeMap<String, TypeExpr>,
        refined_aliases: &'a BTreeSet<String>,
        known_records: &'a BTreeSet<String>,
        record_field_types: &'a BTreeMap<(String, String), MirType>,
        record_field_int_specs: &'a BTreeMap<(String, String), (u8, bool)>,
        fn_ret_types: &'a BTreeMap<String, MirType>,
        fn_ret_int_specs: &'a BTreeMap<String, (u8, bool)>,
        fn_ret_records: &'a BTreeMap<String, String>,
        fn_overloads: &'a BTreeMap<String, Vec<(String, Vec<MirType>, Option<MirType>)>>,
    fn_variadic: &'a BTreeMap<String, (usize, MirType)>,
        const_values: &'a BTreeMap<String, MirConst>,
    const_exprs: &'a BTreeMap<String, Expr>,
        enum_variants: &'a BTreeMap<String, (String, usize)>,
        known_type_names: &'a BTreeSet<String>,
        inout_self_methods: &'a BTreeSet<String>,
        fn_inout_params: &'a BTreeMap<String, Vec<usize>>,
        from_impls: &'a BTreeMap<(String, String), String>,
        fn_ret_ast: &'a BTreeMap<String, TypeExpr>,
        self_type_name: Option<String>,
        cur_fn_ret_ast: Option<TypeExpr>,
    ) -> Self {
        let stack_promoted = hints
            .stack_promotable_vars
            .get(fn_name)
            .cloned()
            .unwrap_or_default();
        let entry = BasicBlock {
            id: BlockId(0),
            label: "entry".into(),
            params: Vec::new(),
            insts: Vec::new(),
            term: MirTerminator::Unreachable,
        };
        Self {
            hints,
            aliases,
            refined_aliases,
            known_records,
            record_field_types,
            record_field_int_specs,
            fn_ret_types,
            fn_ret_int_specs,
            fn_ret_records,
            fn_overloads,
            fn_variadic,
            const_values,
            const_exprs,
            enum_variants,
            known_type_names,
            inout_self_methods,
            fn_inout_params,
            from_impls,
            fn_ret_ast,
            self_type_name,
            fn_name: fn_name.to_string(),
            cur_fn_ret_ast,
            pending_expected_ast: None,
            next_val: 0,
            next_slot_id: 0,
            blocks: vec![entry],
            loops: Vec::new(),
            loop_stack: Vec::new(),
            defer_scopes: Vec::new(),
            cur_bb: 0,
            cur_terminated: false,
            val_types: BTreeMap::new(),
            val_int_specs: BTreeMap::new(),
            val_is_int_lit: BTreeSet::new(),
            val_records: BTreeMap::new(),
            val_ast_types: BTreeMap::new(),
            local_types: BTreeMap::new(),
            local_int_specs: BTreeMap::new(),
            local_records: BTreeMap::new(),
            local_ast_types: BTreeMap::new(),
            var_map: BTreeMap::new(),
            used_slots: BTreeSet::new(),
            stack_promoted,
            non_movable: BTreeSet::new(),
            call_inout_writebacks: BTreeMap::new(),
            has_try_or_closure_or_loop_break: false,
            seen_load_nodes: BTreeMap::new(),
        }
    }

    fn maybe_normalize_int(&mut self, v: MirVal, spec: (u8, bool)) -> MirVal {
        if spec.0 < 64 && self.val_ty(v) == MirType::Int {
            let norm = self.fresh_val(MirType::Int);
            self.emit(MirInst::CastInt {
                dst: norm,
                operand: v,
                bits: spec.0,
                signed: spec.1,
            });
            self.val_int_specs.insert(norm, spec);
            norm
        } else {
            v
        }
    }

    fn fresh_val(&mut self, ty: MirType) -> MirVal {
        let v = MirVal(self.next_val);
        self.next_val += 1;
        self.val_types.insert(v, ty);
        v
    }

    fn val_ty(&self, v: MirVal) -> MirType {
        self.val_types.get(&v).copied().unwrap_or(MirType::Any)
    }

    fn new_block(&mut self, label: impl Into<String>) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            label: label.into(),
            params: Vec::new(),
            insts: Vec::new(),
            term: MirTerminator::Unreachable,
        });
        id
    }

    fn add_block_param(&mut self, bb: BlockId, ty: MirType) -> MirVal {
        let v = self.fresh_val(ty);
        self.blocks[bb.0 as usize].params.push(BlockParam { val: v, ty });
        v
    }

    fn switch_to(&mut self, bb: BlockId) {
        self.cur_bb = bb.0 as usize;
        self.cur_terminated = !matches!(self.blocks[self.cur_bb].term, MirTerminator::Unreachable);
    }

    fn emit(&mut self, inst: MirInst) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb].insts.push(inst);
        }
    }

    fn set_term(&mut self, term: MirTerminator) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb].term = term;
            self.cur_terminated = true;
        }
    }

    fn alloc_local_slot(&mut self, orig: &str, ty: MirType) -> String {
        let slot = if self.used_slots.insert(orig.to_string()) {
            orig.to_string()
        } else {
            loop {
                let cand = format!("{}${}", orig, self.next_slot_id);
                self.next_slot_id += 1;
                if self.used_slots.insert(cand.clone()) {
                    break cand;
                }
            }
        };
        self.var_map.insert(orig.to_string(), slot.clone());
        self.local_types.insert(slot.clone(), ty);
        slot
    }

    fn resolve_slot(&self, name: &str) -> String {
        self.var_map
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.to_string())
    }

    fn record_load(&mut self, name: &str, node_id: NodeId) -> MirVal {
        let slot = self.resolve_slot(name);
        let ty = self.local_types.get(&slot).copied().unwrap_or(MirType::Any);
        let d = self.fresh_val(ty);
        if let Some(&spec) = self.local_int_specs.get(&slot) {
            self.val_int_specs.insert(d, spec);
        }
        if let Some(rn) = self.local_records.get(&slot).cloned() {
            self.val_records.insert(d, rn);
        }
        if let Some(at) = self.local_ast_types.get(&slot).cloned() {
            self.val_ast_types.insert(d, at);
        }
        if node_id.is_valid() {
            *self.seen_load_nodes.entry(node_id).or_insert(0) += 1;
        }
        self.emit(MirInst::LoadLocal {
            dst: d,
            name: slot,
            ty,
            is_last_use_move: false,
            node_id,
        });
        d
    }

    fn emit_unit(&mut self) -> MirVal {
        let d = self.fresh_val(MirType::Unit);
        self.emit(MirInst::ConstUnit { dst: d });
        d
    }

    fn resolve_self_ty(&self, ty: &TypeExpr) -> TypeExpr {
        if let Some(sr) = &self.self_type_name {
            match ty {
                TypeExpr::Named { name, version, args, span } if name == "Self" => TypeExpr::Named {
                    name: sr.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| self.resolve_self_ty(a)).collect(),
                    span: *span,
                },
                TypeExpr::Named { name, version, args, span } => TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| self.resolve_self_ty(a)).collect(),
                    span: *span,
                },
                other => other.clone(),
            }
        } else {
            ty.clone()
        }
    }

    fn val_type_name(&self, v: MirVal) -> Option<String> {
        if let Some(at) = self.val_ast_types.get(&v) {
            let dn = at.display_name();
            if dn != "Any" {
                return Some(dn);
            }
        }
        if let Some(rn) = self.val_records.get(&v) {
            return Some(rn.clone());
        }
        match self.val_ty(v) {
            MirType::Int => Some("Int".into()),
            MirType::Float => Some("Float".into()),
            MirType::Bool => Some("Bool".into()),
            MirType::Text => Some("Text".into()),
            _ => None,
        }
    }

    fn lower_place_update_mir<'b>(
        &mut self,
        place: &Expr,
        apply: Box<dyn FnOnce(&mut Self, MirVal) -> Option<(MirVal, Option<MirVal>)> + 'b>,
    ) -> Option<Option<MirVal>> {
        match &place.kind {
            ExprKind::Ident(n) => {
                let cur = self.record_load(n, place.id);
                let (updated, ret) = apply(self, cur)?;
                let slot = self.resolve_slot(n);
                self.non_movable.insert(slot.clone());
                if let Some(rn) = self.val_records.get(&updated).cloned() {
                    self.local_records.insert(slot.clone(), rn);
                }
                self.emit(MirInst::StoreLocal {
                    name: slot,
                    val: updated,
                });
                Some(ret)
            }
            ExprKind::Field { target: obj, field } => {
                let field_owned = field.clone();
                self.lower_place_update_mir(
                    obj,
                    Box::new(move |this, cur_obj| {
                        let rname = this.val_records.get(&cur_obj).cloned();
                        let fty = rname
                            .as_ref()
                            .and_then(|rn| {
                                this.record_field_types
                                    .get(&(rn.clone(), field_owned.clone()))
                                    .copied()
                            })
                            .unwrap_or(MirType::Any);
                        let cur_f = this.fresh_val(fty);
                        this.emit(MirInst::FieldLoad {
                            dst: cur_f,
                            target: cur_obj,
                            field: field_owned.clone(),
                            ty: fty,
                        });
                        let (updated_f, ret) = apply(this, cur_f)?;
                        let updated_obj = this.fresh_val(MirType::Any);
                        if let Some(rn) = rname {
                            this.val_records.insert(updated_obj, rn);
                        }
                        this.emit(MirInst::FieldStore {
                            dst: updated_obj,
                            target: cur_obj,
                            field: field_owned,
                            val: updated_f,
                        });
                        Some((updated_obj, ret))
                    }),
                )
            }
            ExprKind::Index { target: arr, index } => {
                let idx_clone = (**index).clone();
                let safe = self
                    .hints
                    .proved_safe_indices
                    .contains_for(place.id, Some(&self.fn_name));
                self.lower_place_update_mir(
                    arr,
                    Box::new(move |this, cur_arr| {
                        let idx = this.lower_expr(&idx_clone, None)?;
                        let cur_elem = this.fresh_val(MirType::Any);
                        this.emit(MirInst::LoadIndex {
                            dst: cur_elem,
                            target: cur_arr,
                            index: idx,
                            proved_in_bounds: safe,
                        });
                        let (updated_elem, ret) = apply(this, cur_elem)?;
                        let tmp_slot = this.alloc_local_slot("__mir_rmw_idx", MirType::Any);
                        this.emit(MirInst::StoreLocal {
                            name: tmp_slot.clone(),
                            val: cur_arr,
                        });
                        this.emit(MirInst::StoreIndex {
                            target: tmp_slot.clone(),
                            index: idx,
                            val: updated_elem,
                            proved_in_bounds: safe,
                        });
                        let updated_arr = this.fresh_val(MirType::Any);
                        this.emit(MirInst::LoadLocal {
                            dst: updated_arr,
                            name: tmp_slot,
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        Some((updated_arr, ret))
                    }),
                )
            }
            _ => {
                let cur = self.lower_expr(place, None)?;
                let (_, ret) = apply(self, cur)?;
                Some(ret)
            }
        }
    }

    fn run_defer_blocks(&mut self, items: Vec<(BTreeMap<String, String>, Block)>) {
        if items.is_empty() || self.cur_terminated {
            return;
        }
        let saved_vars = self.var_map.clone();
        for (vmap, blk) in items {
            if self.cur_terminated {
                break;
            }
            self.var_map = vmap;
            let _ = self.lower_block(&blk);
        }
        self.var_map = saved_vars;
    }

    fn collect_defers_from_depth(&self, min_depth: usize) -> Vec<(BTreeMap<String, String>, Block)> {
        let mut out = Vec::new();
        for scope in self.defer_scopes.iter().skip(min_depth).rev() {
            for item in scope.iter().rev() {
                out.push(item.clone());
            }
        }
        out
    }

    fn lower_block(&mut self, blk: &Block) -> Option<MirVal> {
        let saved_vars = self.var_map.clone();
        let saved_exp = self.pending_expected_ast.take();
        self.defer_scopes.push(Vec::new());
        for stmt in &blk.stmts {
            if self.cur_terminated {
                break;
            }
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    let prev_exp = self.pending_expected_ast.take();
                    if let Some(t) = ty {
                        self.pending_expected_ast = Some(self.resolve_self_ty(t));
                    }
                    let res = self.lower_expr(value, Some(name.as_str()));
                    self.pending_expected_ast = prev_exp;
                    let Some(mut v) = res else {
                        // Early `return` inside `let` RHS terminated control flow!
                        break;
                    };
                    if name != "_" {
                        let resolved_ty = ty.as_ref().map(|t| self.resolve_self_ty(t));
                        let mty = resolved_ty
                            .as_ref()
                            .map(|t| resolve_mir_type(t, self.aliases))
                            .filter(|&t| t != MirType::Any)
                            .unwrap_or_else(|| self.val_ty(v));
                        let explicit_int_spec = resolved_ty
                            .as_ref()
                            .and_then(|t| resolve_int_cast_spec(t, self.aliases, self.refined_aliases));
                        if let Some(spec) = explicit_int_spec {
                            v = self.maybe_normalize_int(v, spec);
                        }
                        let slot = self.alloc_local_slot(name, mty);
                        if let Some(spec) = explicit_int_spec.or_else(|| self.val_int_specs.get(&v).copied()) {
                            self.local_int_specs.insert(slot.clone(), spec);
                        }
                        let rec_name = resolved_ty
                            .as_ref()
                            .and_then(|t| resolve_record_name_ty(t, self.aliases, self.known_records))
                            .or_else(|| self.val_records.get(&v).cloned());
                        if let Some(rn) = rec_name {
                            self.local_records.insert(slot.clone(), rn);
                        }
                        if let Some(at) = resolved_ty.or_else(|| self.val_ast_types.get(&v).cloned()) {
                            self.local_ast_types.insert(slot.clone(), at);
                        }
                        self.emit(MirInst::StoreLocal { name: slot, val: v });
                    }
                }
                Stmt::LetTuple { names, value, .. } => {
                    let Some(v) = self.lower_expr(value, None) else {
                        break;
                    };
                    self.has_try_or_closure_or_loop_break = true;
                    for (idx, n) in names.iter().enumerate() {
                        if n != "_" {
                            let elem = self.fresh_val(MirType::Any);
                            self.emit(MirInst::TupleLoad {
                                dst: elem,
                                target: v,
                                index: idx,
                                ty: MirType::Any,
                            });
                            let slot = self.alloc_local_slot(n, MirType::Any);
                            self.emit(MirInst::StoreLocal { name: slot, val: elem });
                        }
                    }
                }
                Stmt::Assign { id: stmt_id, target, op, value, span: _ } => {
                    match &target.kind {
                        ExprKind::Ident(n) => {
                            // Evaluate RHS BEFORE loading LHS for compound assignment (`x += rhs`),
                            // matching Cranelift JIT and LLVM AOT evaluation order!
                            let Some(rhs) = self.lower_expr(value, None) else {
                                break;
                            };
                            let slot = self.resolve_slot(n);
                            let slot_int_spec = self.local_int_specs.get(&slot).copied();
                            let mut store_val = if *op != AssignOp::Set {
                                let lhs = self.record_load(n, target.id);
                                let bop = assign_op_name(*op);
                                let ty = self.val_ty(lhs).unify(self.val_ty(rhs));
                                let d = self.fresh_val(ty);
                                let nsw = self
                                    .hints
                                    .proved_no_overflow
                                    .contains_for(*stmt_id, Some(&self.fn_name));
                                self.emit(MirInst::BinOp {
                                    dst: d,
                                    op: bop.to_string(),
                                    lhs,
                                    rhs,
                                    ty,
                                    proved_no_overflow: nsw,
                                });
                                d
                            } else {
                                rhs
                            };
                            if let Some(spec) = slot_int_spec {
                                store_val = self.maybe_normalize_int(store_val, spec);
                            }
                            if let Some(rn) = self.val_records.get(&store_val).cloned() {
                                self.local_records.insert(slot.clone(), rn);
                            }
                            self.emit(MirInst::StoreLocal { name: slot, val: store_val });
                        }
                        ExprKind::Field { target: obj, field } => {
                            if let ExprKind::Ident(n) = &obj.kind {
                                let Some(rhs) = self.lower_expr(value, None) else {
                                    break;
                                };
                                let slot = self.resolve_slot(n);
                                self.non_movable.insert(slot.clone());
                                let rname = self.local_records.get(&slot).cloned();
                                let field_ty = rname
                                    .as_ref()
                                    .and_then(|rn| {
                                        self.record_field_types
                                            .get(&(rn.clone(), field.clone()))
                                            .copied()
                                    })
                                    .unwrap_or(MirType::Any);
                                let field_int_spec = rname.as_ref().and_then(|rn| {
                                    self.record_field_int_specs
                                        .get(&(rn.clone(), field.clone()))
                                        .copied()
                                });
                                let cur_obj = self.record_load(n, obj.id);
                                let mut new_fv = if *op != AssignOp::Set {
                                    let old_f = self.fresh_val(field_ty);
                                    self.emit(MirInst::FieldLoad {
                                        dst: old_f,
                                        target: cur_obj,
                                        field: field.clone(),
                                        ty: field_ty,
                                    });
                                    let bop = assign_op_name(*op);
                                    let ty = self.val_ty(old_f).unify(self.val_ty(rhs));
                                    let d = self.fresh_val(ty);
                                    let nsw = self
                                        .hints
                                        .proved_no_overflow
                                        .contains_for(*stmt_id, Some(&self.fn_name));
                                    self.emit(MirInst::BinOp {
                                        dst: d,
                                        op: bop.to_string(),
                                        lhs: old_f,
                                        rhs,
                                        ty,
                                        proved_no_overflow: nsw,
                                    });
                                    d
                                } else {
                                    rhs
                                };
                                if let Some(spec) = field_int_spec {
                                    new_fv = self.maybe_normalize_int(new_fv, spec);
                                }
                                let updated = self.fresh_val(MirType::Any);
                                if let Some(rn) = rname {
                                    self.val_records.insert(updated, rn);
                                }
                                self.emit(MirInst::FieldStore {
                                    dst: updated,
                                    target: cur_obj,
                                    field: field.clone(),
                                    val: new_fv,
                                });
                                self.emit(MirInst::StoreLocal { name: slot, val: updated });
                            } else {
                                let field_owned = field.clone();
                                let op_val = *op;
                                let assign_node_id = *stmt_id;
                                let val_clone = value.clone();
                                if self
                                    .lower_place_update_mir(obj, Box::new(move |this, cur_obj| {
                                        let rhs = this.lower_expr(&val_clone, None)?;
                                        let rname = this.val_records.get(&cur_obj).cloned();
                                        let field_ty = rname
                                            .as_ref()
                                            .and_then(|rn| {
                                                this.record_field_types
                                                    .get(&(rn.clone(), field_owned.clone()))
                                                    .copied()
                                            })
                                            .unwrap_or(MirType::Any);
                                        let field_int_spec = rname.as_ref().and_then(|rn| {
                                            this.record_field_int_specs
                                                .get(&(rn.clone(), field_owned.clone()))
                                                .copied()
                                        });
                                        let mut new_fv = if op_val != AssignOp::Set {
                                            let old_f = this.fresh_val(field_ty);
                                            this.emit(MirInst::FieldLoad {
                                                dst: old_f,
                                                target: cur_obj,
                                                field: field_owned.clone(),
                                                ty: field_ty,
                                            });
                                            let bop = assign_op_name(op_val);
                                            let ty = this.val_ty(old_f).unify(this.val_ty(rhs));
                                            let d = this.fresh_val(ty);
                                            let nsw = this
                                                .hints
                                                .proved_no_overflow
                                                .contains_for(assign_node_id, Some(&this.fn_name));
                                            this.emit(MirInst::BinOp {
                                                dst: d,
                                                op: bop.to_string(),
                                                lhs: old_f,
                                                rhs,
                                                ty,
                                                proved_no_overflow: nsw,
                                            });
                                            d
                                        } else {
                                            rhs
                                        };
                                        if let Some(spec) = field_int_spec {
                                            new_fv = this.maybe_normalize_int(new_fv, spec);
                                        }
                                        let updated = this.fresh_val(MirType::Any);
                                        if let Some(rn) = rname {
                                            this.val_records.insert(updated, rn);
                                        }
                                        this.emit(MirInst::FieldStore {
                                            dst: updated,
                                            target: cur_obj,
                                            field: field_owned,
                                            val: new_fv,
                                        });
                                        Some((updated, None))
                                    }))
                                    .is_none()
                                {
                                    break;
                                }
                            }
                        }
                        ExprKind::Index { target: arr, index } => {
                            if let ExprKind::Ident(s) = &arr.kind {
                                if *op == AssignOp::Set {
                                    let Some(v) = self.lower_expr(value, None) else {
                                        break;
                                    };
                                    let Some(idx) = self.lower_expr(index, None) else {
                                        break;
                                    };
                                    let aname = self.resolve_slot(s);
                                    let safe = self
                                        .hints
                                        .proved_safe_indices
                                        .contains_for(target.id, Some(&self.fn_name));
                                    self.emit(MirInst::StoreIndex {
                                        target: aname,
                                        index: idx,
                                        val: v,
                                        proved_in_bounds: safe,
                                    });
                                } else {
                                    let Some(rhs) = self.lower_expr(value, None) else {
                                        break;
                                    };
                                    let Some(idx) = self.lower_expr(index, None) else {
                                        break;
                                    };
                                    let aname = self.resolve_slot(s);
                                    let cur_arr = self.record_load(s, arr.id);
                                    let safe = self
                                        .hints
                                        .proved_safe_indices
                                        .contains_for(target.id, Some(&self.fn_name));
                                    let old_v = self.fresh_val(MirType::Any);
                                    self.emit(MirInst::LoadIndex {
                                        dst: old_v,
                                        target: cur_arr,
                                        index: idx,
                                        proved_in_bounds: safe,
                                    });
                                    let bop = assign_op_name(*op);
                                    let ty = self.val_ty(old_v).unify(self.val_ty(rhs));
                                    let d = self.fresh_val(ty);
                                    let nsw = self
                                        .hints
                                        .proved_no_overflow
                                        .contains_for(*stmt_id, Some(&self.fn_name));
                                    self.emit(MirInst::BinOp {
                                        dst: d,
                                        op: bop.to_string(),
                                        lhs: old_v,
                                        rhs,
                                        ty,
                                        proved_no_overflow: nsw,
                                    });
                                    self.emit(MirInst::StoreIndex {
                                        target: aname,
                                        index: idx,
                                        val: d,
                                        proved_in_bounds: safe,
                                    });
                                }
                            } else {
                                let idx_clone = (**index).clone();
                                let val_clone = value.clone();
                                let op_val = *op;
                                let assign_node_id = *stmt_id;
                                let target_node_id = target.id;
                                if self
                                    .lower_place_update_mir(arr, Box::new(move |this, cur_arr| {
                                        let idx = this.lower_expr(&idx_clone, None)?;
                                        let rhs = this.lower_expr(&val_clone, None)?;
                                        let safe = this
                                            .hints
                                            .proved_safe_indices
                                            .contains_for(target_node_id, Some(&this.fn_name));
                                        let new_v = if op_val != AssignOp::Set {
                                            let old_v = this.fresh_val(MirType::Any);
                                            this.emit(MirInst::LoadIndex {
                                                dst: old_v,
                                                target: cur_arr,
                                                index: idx,
                                                proved_in_bounds: safe,
                                            });
                                            let bop = assign_op_name(op_val);
                                            let ty = this.val_ty(old_v).unify(this.val_ty(rhs));
                                            let d = this.fresh_val(ty);
                                            let nsw = this
                                                .hints
                                                .proved_no_overflow
                                                .contains_for(assign_node_id, Some(&this.fn_name));
                                            this.emit(MirInst::BinOp {
                                                dst: d,
                                                op: bop.to_string(),
                                                lhs: old_v,
                                                rhs,
                                                ty,
                                                proved_no_overflow: nsw,
                                            });
                                            d
                                        } else {
                                            rhs
                                        };
                                        let tmp_slot = this.alloc_local_slot("__mir_rmw_arr", MirType::Any);
                                        this.emit(MirInst::StoreLocal {
                                            name: tmp_slot.clone(),
                                            val: cur_arr,
                                        });
                                        this.emit(MirInst::StoreIndex {
                                            target: tmp_slot.clone(),
                                            index: idx,
                                            val: new_v,
                                            proved_in_bounds: safe,
                                        });
                                        let updated = this.fresh_val(MirType::Any);
                                        this.emit(MirInst::LoadLocal {
                                            dst: updated,
                                            name: tmp_slot,
                                            ty: MirType::Any,
                                            is_last_use_move: false,
                                            node_id: NodeId::DUMMY,
                                        });
                                        Some((updated, None))
                                    }))
                                    .is_none()
                                {
                                    break;
                                }
                            }
                        }
                        _ => {
                            let _ = self.lower_expr(value, None);
                            if !self.cur_terminated {
                                let _ = self.lower_expr(target, None);
                                let u = self.fresh_val(MirType::Any);
                                self.emit(MirInst::Unsupported {
                                    dst: u,
                                    reason: "non-local assignment target not lowered in MIR Milestone 1".into(),
                                });
                            }
                        }
                    }
                }
                Stmt::Return { value, .. } => {
                    let prev_exp = self.pending_expected_ast.take();
                    self.pending_expected_ast = self.cur_fn_ret_ast.clone();
                    let rv = match value {
                        Some(e) => match self.lower_expr(e, None) {
                            Some(v) => Some(v),
                            None => {
                                self.pending_expected_ast = prev_exp;
                                // `e` itself already executed an inner `return`!
                                break;
                            }
                        },
                        None => None,
                    };
                    self.pending_expected_ast = prev_exp;
                    let defers = self.collect_defers_from_depth(0);
                    self.run_defer_blocks(defers);
                    self.set_term(MirTerminator::Return(rv));
                    break;
                }
                Stmt::Expr { expr, .. } => {
                    if self.lower_expr(expr, None).is_none() {
                        break;
                    }
                }
                Stmt::Assert { cond, .. } => {
                    let Some(cv) = self.lower_expr(cond, None) else {
                        break;
                    };
                    let u = self.fresh_val(MirType::Unit);
                    self.emit(MirInst::Call {
                        dst: u,
                        callee: "__mir_assert".into(),
                        args: vec![cv],
                        ty: MirType::Unit,
                    });
                }
                Stmt::While { label, cond, invariants, decreases, body, .. } => {
                    for frame in &self.loop_stack {
                        if let Some(pidx) = frame.loop_info_idx {
                            self.loops[pidx].has_nested_loop = true;
                        }
                    }
                    let hdr = self.new_block("while_hdr");
                    let bdy = self.new_block("while_body");
                    let exit = self.new_block("while_exit");
                    self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });

                    let entry_var_map = self.var_map.clone();
                    let loop_info_idx = self.loops.len();
                    self.loops.push(MirLoopInfo {
                        hdr_bb: hdr,
                        body_bb: Some(bdy),
                        exit_bb: Some(exit),
                        cond_blocks: BTreeSet::new(),
                        loop_blocks: BTreeSet::new(),
                        entry_var_map,
                        has_break: false,
                        has_continue: false,
                        has_nested_loop: false,
                        cond_has_side_effect_or_exit: false,
                        invariants: invariants.clone(),
                        decreases: decreases.as_deref().cloned(),
                    });

                    self.switch_to(hdr);
                    let slots_before_cond = self.used_slots.clone();
                    let blocks_before_cond = self.blocks.len();
                    let cond_res = self.lower_expr(cond, None);
                    let blocks_after_cond = self.blocks.len();
                    let mut cond_blocks = BTreeSet::new();
                    cond_blocks.insert(hdr);
                    for bi in blocks_before_cond..blocks_after_cond {
                        cond_blocks.insert(BlockId(bi as u32));
                    }
                    if let Some(cv) = cond_res {
                        self.set_term(MirTerminator::Branch {
                            cond: cv,
                            then_bb: bdy,
                            then_args: Vec::new(),
                            else_bb: exit,
                            else_args: Vec::new(),
                        });
                    } else {
                        self.loops[loop_info_idx].cond_has_side_effect_or_exit = true;
                    }
                    let mut cond_impure = cond_res.is_none();
                    for &cb in &cond_blocks {
                        let bb = &self.blocks[cb.0 as usize];
                        if bb.insts.iter().any(|inst| match inst {
                            // Fresh local slots allocated inside `cond` (e.g. `{ let j = i; j > 0 }`
                            // or `match i { v => v > 0 }`) are pure bindings; only stores to slots
                            // existing prior to `cond` (or unresolved external names) mutate outer state.
                            MirInst::StoreLocal { name, .. } => {
                                slots_before_cond.contains(name) || !self.used_slots.contains(name)
                            }
                            MirInst::StoreIndex { .. }
                            | MirInst::Call { .. }
                            | MirInst::AllocRecord { .. }
                            | MirInst::Unsupported { .. } => true,
                            _ => false,
                        }) {
                            cond_impure = true;
                        }
                        match &bb.term {
                            MirTerminator::Return(_) | MirTerminator::Unreachable => {
                                cond_impure = true;
                            }
                            MirTerminator::Jump { target, .. } => {
                                if !cond_blocks.contains(target) && *target != bdy && *target != exit {
                                    cond_impure = true;
                                }
                            }
                            MirTerminator::Branch { then_bb, else_bb, .. } => {
                                if (!cond_blocks.contains(then_bb) && *then_bb != bdy && *then_bb != exit)
                                    || (!cond_blocks.contains(else_bb) && *else_bb != bdy && *else_bb != exit)
                                {
                                    cond_impure = true;
                                }
                            }
                        }
                    }
                    self.loops[loop_info_idx].cond_has_side_effect_or_exit = cond_impure;
                    self.loops[loop_info_idx].cond_blocks = cond_blocks.clone();

                    self.switch_to(bdy);
                    let blocks_before_body = self.blocks.len();
                    self.loop_stack.push(LoopFrame {
                        label: label.clone(),
                        hdr_bb: hdr,
                        exit_bb: exit,
                        loop_info_idx: Some(loop_info_idx),
                        result_slot: None,
                        defer_depth: self.defer_scopes.len(),
                    });
                    let _ = self.lower_block(body);
                    self.loop_stack.pop();
                    if !self.cur_terminated {
                        self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });
                    }
                    let blocks_after_body = self.blocks.len();
                    let loop_blocks = &mut self.loops[loop_info_idx].loop_blocks;
                    loop_blocks.extend(cond_blocks);
                    loop_blocks.insert(bdy);
                    for bi in blocks_before_body..blocks_after_body {
                        loop_blocks.insert(BlockId(bi as u32));
                    }
                    self.switch_to(exit);
                }
                Stmt::For { label, binding, iter, step: step_expr, body, .. } => {
                    self.has_try_or_closure_or_loop_break = true;
                    for frame in &self.loop_stack {
                        if let Some(pidx) = frame.loop_info_idx {
                            self.loops[pidx].has_nested_loop = true;
                        }
                    }
                    let is_range = matches!(&iter.kind, ExprKind::Range { .. });
                    let (idx_slot, end_slot, step_slot, iter_slot) = if let ExprKind::Range { start, end } = &iter.kind {
                        let Some(sv) = self.lower_expr(start, None) else { break; };
                        let Some(ev) = self.lower_expr(end, None) else { break; };
                        let sslot = if let Some(se) = step_expr {
                            let Some(stv) = self.lower_expr(se, None) else { break; };
                            let sl = self.alloc_local_slot("__for_step", MirType::Int);
                            self.emit(MirInst::StoreLocal { name: sl.clone(), val: stv });
                            Some(sl)
                        } else {
                            None
                        };
                        let islot = self.alloc_local_slot("__for_idx", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: islot.clone(), val: sv });
                        let eslot = self.alloc_local_slot("__for_end", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: eslot.clone(), val: ev });
                        (islot, eslot, sslot, None)
                    } else {
                        let Some(iv) = self.lower_expr(iter, None) else { break; };
                        let lslot = self.alloc_local_slot("__for_iter", MirType::Any);
                        self.emit(MirInst::StoreLocal { name: lslot.clone(), val: iv });
                        let lv = self.fresh_val(MirType::Int);
                        self.emit(MirInst::Call {
                            dst: lv,
                            callee: "len".into(),
                            args: vec![iv],
                            ty: MirType::Int,
                        });
                        let zero = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                        let islot = self.alloc_local_slot("__for_idx", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: islot.clone(), val: zero });
                        let eslot = self.alloc_local_slot("__for_end", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: eslot.clone(), val: lv });
                        (islot, eslot, None, Some(lslot))
                    };

                    let hdr = self.new_block("for_hdr");
                    let bdy = self.new_block("for_body");
                    let step = self.new_block("for_step");
                    let exit = self.new_block("for_exit");
                    self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });

                    self.switch_to(hdr);
                    let cur_i = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_i,
                        name: idx_slot.clone(),
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let cur_end = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_end,
                        name: end_slot,
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let cond = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::BinOp {
                        dst: cond,
                        op: "Lt".into(),
                        lhs: cur_i,
                        rhs: cur_end,
                        ty: MirType::Bool,
                        proved_no_overflow: true,
                    });
                    self.set_term(MirTerminator::Branch {
                        cond,
                        then_bb: bdy,
                        then_args: Vec::new(),
                        else_bb: exit,
                        else_args: Vec::new(),
                    });

                    self.switch_to(bdy);
                    let for_saved = self.var_map.clone();
                    let cur_i_body = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_i_body,
                        name: idx_slot.clone(),
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let item_v = if is_range {
                        cur_i_body
                    } else {
                        let list_v = self.fresh_val(MirType::Any);
                        self.emit(MirInst::LoadLocal {
                            dst: list_v,
                            name: iter_slot.unwrap(),
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        let elem_v = self.fresh_val(MirType::Any);
                        self.emit(MirInst::LoadIndex {
                            dst: elem_v,
                            target: list_v,
                            index: cur_i_body,
                            proved_in_bounds: true,
                        });
                        elem_v
                    };
                    match binding {
                        ForBinding::Ident(var) => {
                            if var != "_" {
                                let ty = if is_range { MirType::Int } else { MirType::Any };
                                let slot = self.alloc_local_slot(var, ty);
                                self.emit(MirInst::StoreLocal { name: slot, val: item_v });
                            }
                        }
                        ForBinding::Tuple(vars) => {
                            for (ti, v) in vars.iter().enumerate() {
                                if v != "_" {
                                    let te = self.fresh_val(MirType::Any);
                                    self.emit(MirInst::TupleLoad {
                                        dst: te,
                                        target: item_v,
                                        index: ti,
                                        ty: MirType::Any,
                                    });
                                    let slot = self.alloc_local_slot(v, MirType::Any);
                                    self.emit(MirInst::StoreLocal { name: slot, val: te });
                                }
                            }
                        }
                    }
                    self.loop_stack.push(LoopFrame {
                        label: label.clone(),
                        hdr_bb: step,
                        exit_bb: exit,
                        loop_info_idx: None,
                        result_slot: None,
                        defer_depth: self.defer_scopes.len(),
                    });
                    let _ = self.lower_block(body);
                    self.loop_stack.pop();
                    self.var_map = for_saved;
                    if !self.cur_terminated {
                        self.set_term(MirTerminator::Jump { target: step, args: Vec::new() });
                    }

                    self.switch_to(step);
                    let prev_i = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: prev_i,
                        name: idx_slot.clone(),
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let (inc_v, no_ovf) = if let Some(ref sslot) = step_slot {
                        let sv = self.fresh_val(MirType::Int);
                        self.emit(MirInst::LoadLocal {
                            dst: sv,
                            name: sslot.clone(),
                            ty: MirType::Int,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        (sv, false)
                    } else {
                        let one = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: one, val: 1 });
                        (one, true)
                    };
                    let next_i = self.fresh_val(MirType::Int);
                    self.emit(MirInst::BinOp {
                        dst: next_i,
                        op: "Add".into(),
                        lhs: prev_i,
                        rhs: inc_v,
                        ty: MirType::Int,
                        // Sound when step==1: loop body only executes after `prev_i < cur_end`, so `prev_i < i64::MAX`.
                        proved_no_overflow: no_ovf,
                    });
                    self.emit(MirInst::StoreLocal { name: idx_slot, val: next_i });
                    self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });
                    self.switch_to(exit);
                }
                Stmt::Break { label, value, .. } => {
                    self.has_try_or_closure_or_loop_break = true;
                    let target = if let Some(lbl) = label {
                        self.loop_stack.iter().rev().find(|f| f.label.as_deref() == Some(lbl.as_str())).cloned()
                    } else {
                        self.loop_stack.last().cloned()
                    };
                    if let Some(frame) = target {
                        if let Some(vexpr) = value {
                            if let Some(v) = self.lower_expr(vexpr, None) {
                                if let Some(ref rslot) = frame.result_slot {
                                    self.emit(MirInst::StoreLocal { name: rslot.clone(), val: v });
                                }
                            } else {
                                break;
                            }
                        }
                        if let Some(idx) = frame.loop_info_idx {
                            self.loops[idx].has_break = true;
                        }
                        let defers = self.collect_defers_from_depth(frame.defer_depth);
                        self.run_defer_blocks(defers);
                        self.set_term(MirTerminator::Jump {
                            target: frame.exit_bb,
                            args: Vec::new(),
                        });
                    } else {
                        let u = self.fresh_val(MirType::Any);
                        self.emit(MirInst::Unsupported {
                            dst: u,
                            reason: "`break` outside loop".into(),
                        });
                    }
                }
                Stmt::Continue { label, .. } => {
                    self.has_try_or_closure_or_loop_break = true;
                    let target = if let Some(lbl) = label {
                        self.loop_stack.iter().rev().find(|f| f.label.as_deref() == Some(lbl.as_str())).cloned()
                    } else {
                        self.loop_stack.last().cloned()
                    };
                    if let Some(frame) = target {
                        if let Some(idx) = frame.loop_info_idx {
                            self.loops[idx].has_continue = true;
                        }
                        let defers = self.collect_defers_from_depth(frame.defer_depth);
                        self.run_defer_blocks(defers);
                        self.set_term(MirTerminator::Jump {
                            target: frame.hdr_bb,
                            args: Vec::new(),
                        });
                    } else {
                        let u = self.fresh_val(MirType::Any);
                        self.emit(MirInst::Unsupported {
                            dst: u,
                            reason: "`continue` outside loop".into(),
                        });
                    }
                }
                Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
                    self.non_movable.insert(self.resolve_slot(target));
                    let _ = self.record_load(target, NodeId::DUMMY);
                    let _ = self.lower_block(body);
                }
                Stmt::Defer { body, .. } => {
                    collect_bound_slots_in_block(&self.var_map, body, &mut self.non_movable);
                    if let Some(scope) = self.defer_scopes.last_mut() {
                        scope.push((self.var_map.clone(), body.clone()));
                    }
                }
                Stmt::Ghost { .. } => {}
            }
        }
        let res = if self.cur_terminated {
            None
        } else {
            self.pending_expected_ast = saved_exp;
            let r = match &blk.tail {
                Some(t) => self.lower_expr(t, None),
                None => Some(self.emit_unit()),
            };
            self.pending_expected_ast = None;
            r
        };
        let mut scope_defers = self.defer_scopes.pop().unwrap_or_default();
        if !self.cur_terminated && !scope_defers.is_empty() {
            scope_defers.reverse();
            self.run_defer_blocks(scope_defers);
        }
        self.var_map = saved_vars;
        res
    }

    /// Lowers an expression to `Some(MirVal)` if normal control flow continues,
    /// or `None` if evaluating the expression unconditionally terminated (e.g. `return`).
    fn lower_expr(&mut self, expr: &Expr, bind_name: Option<&str>) -> Option<MirVal> {
        if self.cur_terminated {
            return None;
        }
        match &expr.kind {
            ExprKind::Int(n) => {
                let d = self.fresh_val(MirType::Int);
                self.val_is_int_lit.insert(d);
                self.emit(MirInst::ConstInt { dst: d, val: *n });
                Some(d)
            }
            ExprKind::Float(x) => {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::ConstFloat { dst: d, val: *x });
                Some(d)
            }
            ExprKind::Bool(b) => {
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::ConstBool { dst: d, val: *b });
                Some(d)
            }
            ExprKind::Str(s) => {
                let d = self.fresh_val(MirType::Text);
                self.emit(MirInst::ConstText { dst: d, val: s.clone() });
                Some(d)
            }
            ExprKind::Ident(name) => {
                // 1. Local variable / parameter takes lexical precedence
                if self.var_map.contains_key(name) {
                    return Some(self.record_load(name, expr.id));
                }
                // 2. Top-level scalar `const`
                if let Some(cv) = self.const_values.get(name) {
                    return Some(match cv {
                        MirConst::Int(n) => {
                            let d = self.fresh_val(MirType::Int);
                            self.val_is_int_lit.insert(d);
                            self.emit(MirInst::ConstInt { dst: d, val: *n });
                            d
                        }
                        MirConst::Bool(b) => {
                            let d = self.fresh_val(MirType::Bool);
                            self.emit(MirInst::ConstBool { dst: d, val: *b });
                            d
                        }
                        MirConst::Float(x) => {
                            let d = self.fresh_val(MirType::Float);
                            self.emit(MirInst::ConstFloat { dst: d, val: *x });
                            d
                        }
                        MirConst::Text(s) => {
                            let d = self.fresh_val(MirType::Text);
                            self.emit(MirInst::ConstText { dst: d, val: s.clone() });
                            d
                        }
                    });
                }
                if let Some(cexpr) = self.const_exprs.get(name).cloned() {
                    return self.lower_expr(&cexpr, bind_name);
                }
                // 3. Unit enum variant (`None`, `TermNone`, `Expire`, ...)
                if let Some((enum_name, arity)) = self.enum_variants.get(name) {
                    if *arity == 0 {
                        let d = self.fresh_val(MirType::Any);
                        self.emit(MirInst::AllocEnum {
                            dst: d,
                            enum_name: enum_name.clone(),
                            variant: name.clone(),
                            fields: Vec::new(),
                        });
                        return Some(d);
                    }
                }
                Some(self.record_load(name, expr.id))
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) =>
            {
                // True short-circuit lowering via CFG branching + MLIR block arguments:
                // RHS is evaluated ONLY when LHS does not short-circuit!
                let lv = self.lower_expr(left, None)?;
                let rhs_bb = self.new_block(match op {
                    BinOp::And => "and_rhs",
                    BinOp::Or => "or_rhs",
                    BinOp::Implies => "imp_rhs",
                    _ => "sc_rhs",
                });
                let merge_bb = self.new_block(match op {
                    BinOp::And => "and_merge",
                    BinOp::Or => "or_merge",
                    BinOp::Implies => "imp_merge",
                    _ => "sc_merge",
                });
                let res_param = self.add_block_param(merge_bb, MirType::Bool);
                match op {
                    BinOp::And => {
                        let sc_false = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_false, val: false });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: rhs_bb,
                            then_args: Vec::new(),
                            else_bb: merge_bb,
                            else_args: vec![sc_false],
                        });
                    }
                    BinOp::Or => {
                        let sc_true = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_true, val: true });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: merge_bb,
                            then_args: vec![sc_true],
                            else_bb: rhs_bb,
                            else_args: Vec::new(),
                        });
                    }
                    BinOp::Implies => {
                        let sc_true = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_true, val: true });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: rhs_bb,
                            then_args: Vec::new(),
                            else_bb: merge_bb,
                            else_args: vec![sc_true],
                        });
                    }
                    _ => unreachable!(),
                }
                self.switch_to(rhs_bb);
                if let Some(rv) = self.lower_expr(right, None) {
                    self.set_term(MirTerminator::Jump {
                        target: merge_bb,
                        args: vec![rv],
                    });
                }
                // `merge_bb` is always reachable via the short-circuit edge from the LHS block!
                self.switch_to(merge_bb);
                Some(res_param)
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.lower_expr(left, None)?;
                let r = self.lower_expr(right, None)?;
                let is_cmp = matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                );
                let ty = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        MirType::Bool
                    }
                    BinOp::Concat => MirType::Text,
                    _ => self.val_ty(l).unify(self.val_ty(r)),
                };
                let d = self.fresh_val(ty);
                let nsw = self
                    .hints
                    .proved_no_overflow
                    .contains_for(expr.id, Some(&self.fn_name));
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: format!("{:?}", op),
                    lhs: l,
                    rhs: r,
                    ty,
                    proved_no_overflow: nsw,
                });
                if !is_cmp && ty == MirType::Int {
                    let ls = self.val_int_specs.get(&l).copied();
                    let rs = self.val_int_specs.get(&r).copied();
                    let eff = match (ls, rs) {
                        (None, Some(k)) if k.0 < 64 && self.val_is_int_lit.contains(&l) => Some(k),
                        (Some((64, true)), Some(k)) if k.0 < 64 && self.val_is_int_lit.contains(&l) => Some(k),
                        (Some(k), _) => Some(k),
                        (None, k) => k,
                    };
                    if let Some(spec) = eff {
                        if spec.0 < 64 {
                            return Some(self.maybe_normalize_int(d, spec));
                        }
                        self.val_int_specs.insert(d, spec);
                    }
                }
                Some(d)
            }
            ExprKind::Unary { op, expr: inner } => {
                let ov = self.lower_expr(inner, None)?;
                let ty = match op {
                    UnOp::Not => MirType::Bool,
                    UnOp::Neg | UnOp::BitNot => self.val_ty(ov),
                };
                let d = self.fresh_val(ty);
                self.emit(MirInst::UnaryOp {
                    dst: d,
                    op: format!("{:?}", op),
                    operand: ov,
                    ty,
                });
                if matches!(op, UnOp::Neg | UnOp::BitNot) && ty == MirType::Int {
                    if let Some(&spec) = self.val_int_specs.get(&ov) {
                        if spec.0 < 64 {
                            return Some(self.maybe_normalize_int(d, spec));
                        }
                        self.val_int_specs.insert(d, spec);
                    }
                }
                Some(d)
            }
            ExprKind::Index { target, index } => {
                let t = self.lower_expr(target, None)?;
                if let ExprKind::Range { start, end } = &index.kind {
                    let s = self.lower_expr(start, None)?;
                    let e = self.lower_expr(end, None)?;
                    let d = self.fresh_val(MirType::Any);
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: "__mir_slice".into(),
                        args: vec![t, s, e],
                        ty: MirType::Any,
                    });
                    return Some(d);
                }
                let i = self.lower_expr(index, None)?;
                let d = self.fresh_val(MirType::Any);
                let safe = self
                    .hints
                    .proved_safe_indices
                    .contains_for(expr.id, Some(&self.fn_name));
                self.emit(MirInst::LoadIndex {
                    dst: d,
                    target: t,
                    index: i,
                    proved_in_bounds: safe,
                });
                Some(d)
            }
            ExprKind::Field { target, field } => {
                // Qualified unit enum variant (`LeaseTerminal.TermNone`, `Option.None`, ...)
                if let ExprKind::Ident(ename) = &target.kind {
                    if !self.var_map.contains_key(ename) {
                        let qkey = format!("{}.{}", ename, field);
                        if let Some((enum_name, arity)) = self.enum_variants.get(&qkey) {
                            if *arity == 0 {
                                let d = self.fresh_val(MirType::Any);
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: field.clone(),
                                    fields: Vec::new(),
                                });
                                return Some(d);
                            }
                        }
                    }
                }
                let t = self.lower_expr(target, None)?;
                let rname = self.val_records.get(&t).cloned();
                let fty = rname
                    .as_ref()
                    .and_then(|rn| {
                        self.record_field_types
                            .get(&(rn.clone(), field.clone()))
                            .copied()
                    })
                    .unwrap_or(MirType::Any);
                let d = self.fresh_val(fty);
                if let Some(spec) = rname.as_ref().and_then(|rn| {
                    self.record_field_int_specs
                        .get(&(rn.clone(), field.clone()))
                        .copied()
                }) {
                    self.val_int_specs.insert(d, spec);
                }
                self.emit(MirInst::FieldLoad {
                    dst: d,
                    target: t,
                    field: field.clone(),
                    ty: fty,
                });
                Some(d)
            }
            ExprKind::TupleIndex { target, index } => {
                let t = self.lower_expr(target, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::TupleLoad {
                    dst: d,
                    target: t,
                    index: *index,
                    ty: MirType::Any,
                });
                Some(d)
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let eff_name = if name == "Self" {
                    self.self_type_name.clone().unwrap_or_else(|| name.clone())
                } else {
                    name.clone()
                };
                let mut fvs = Vec::with_capacity(fields.len());
                for (fnm, fex) in fields {
                    let mut fv = self.lower_expr(fex, None)?;
                    if let Some(&spec) = self.record_field_int_specs.get(&(eff_name.clone(), fnm.clone())) {
                        fv = self.maybe_normalize_int(fv, spec);
                    }
                    fvs.push((fnm.clone(), fv));
                }
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, eff_name.clone());
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: eff_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    },
                );
                let stk = bind_name.is_some_and(|bn| self.stack_promoted.contains(bn));
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: eff_name,
                    fields: fvs,
                    stack_promoted: stk,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let eff_name = if name == "Self" {
                    self.self_type_name.clone().unwrap_or_else(|| name.clone())
                } else {
                    name.clone()
                };
                let _bv = self.lower_expr(base, None)?;
                let mut fvs = Vec::with_capacity(fields.len());
                for (fnm, fex) in fields {
                    let mut fv = self.lower_expr(fex, None)?;
                    if let Some(&spec) = self.record_field_int_specs.get(&(eff_name.clone(), fnm.clone())) {
                        fv = self.maybe_normalize_int(fv, spec);
                    }
                    fvs.push((fnm.clone(), fv));
                }
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, eff_name.clone());
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: eff_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    },
                );
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: eff_name,
                    fields: fvs,
                    stack_promoted: false,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::List(elems) => {
                let mut avs = Vec::with_capacity(elems.len());
                for e in elems {
                    avs.push(self.lower_expr(e, None)?);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocList {
                    dst: d,
                    elems: avs,
                });
                Some(d)
            }
            ExprKind::Tuple(elems) => {
                let mut avs = Vec::with_capacity(elems.len());
                for e in elems {
                    avs.push(self.lower_expr(e, None)?);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocTuple {
                    dst: d,
                    elems: avs,
                });
                Some(d)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let v = self.lower_expr(value, None)?;
                let n = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: n, val: *len as i64 });
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "list_filled".into(),
                    args: vec![n, v],
                    ty: MirType::Any,
                });
                Some(d)
            }
            ExprKind::Call { callee, args } => {
                // 1. Direct payload enum constructor (`Ok(x)`, `Err(e)`, `Some(x)`, `Takeover(w)`)
                if let ExprKind::Ident(s) = &callee.kind {
                    if !self.var_map.contains_key(s) && !self.fn_ret_types.contains_key(s) {
                        if let Some((enum_name, arity)) = self.enum_variants.get(s) {
                            if *arity == args.len() {
                                let mut fvs = Vec::with_capacity(args.len());
                                for a in args {
                                    fvs.push(self.lower_expr(&a.value, None)?);
                                }
                                let d = self.fresh_val(MirType::Any);
                                if s == "Err" && fvs.len() == 1 {
                                    if let Some(ety) = self.val_ast_types.get(&fvs[0]).cloned() {
                                        self.val_ast_types.insert(
                                            d,
                                            TypeExpr::Named {
                                                name: "Result".into(),
                                                version: None,
                                                args: vec![
                                                    TypeExpr::Named {
                                                        name: "Any".into(),
                                                        version: None,
                                                        args: Vec::new(),
                                                        span: expr.span,
                                                    },
                                                    ety,
                                                ],
                                                span: expr.span,
                                            },
                                        );
                                    }
                                } else {
                                    self.val_ast_types.insert(
                                        d,
                                        TypeExpr::Named {
                                            name: enum_name.clone(),
                                            version: None,
                                            args: Vec::new(),
                                            span: expr.span,
                                        },
                                    );
                                }
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: s.clone(),
                                    fields: fvs,
                                });
                                return Some(d);
                            }
                        }
                    }
                }
                // 2. Qualified enum constructor OR static type method (`Map.new()`, `Map[K, V].new()`, `Set[Int].from_list(...)`, `LeaseEvent.Takeover(w)`)
                if let ExprKind::Field { target, field } = &callee.kind {
                    let static_ty_name = match &target.kind {
                        ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                            self.self_type_name.clone()
                        }
                        ExprKind::Ident(tn) if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) => Some(tn.clone()),
                        ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                            ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                                self.self_type_name.clone()
                            }
                            ExprKind::Ident(tn) if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) => Some(tn.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = static_ty_name {
                        let qkey = format!("{}.{}", tn, field);
                        if let Some((enum_name, arity)) = self.enum_variants.get(&qkey) {
                            if *arity == args.len() {
                                let mut fvs = Vec::with_capacity(args.len());
                                for a in args {
                                    fvs.push(self.lower_expr(&a.value, None)?);
                                }
                                let d = self.fresh_val(MirType::Any);
                                self.val_ast_types.insert(
                                    d,
                                    TypeExpr::Named {
                                        name: enum_name.clone(),
                                        version: None,
                                        args: Vec::new(),
                                        span: expr.span,
                                    },
                                );
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: field.clone(),
                                    fields: fvs,
                                });
                                return Some(d);
                            }
                        }
                        let mut avs = Vec::with_capacity(args.len());
                        for a in args {
                            avs.push(self.lower_expr(&a.value, None)?);
                        }
                        let mut eff_callee = qkey.clone();
                        if field == "from" && avs.len() == 1 {
                            if let Some(src_name) = self.val_type_name(avs[0]) {
                                if let Some(ffn) = self.from_impls.get(&(tn.clone(), src_name)) {
                                    eff_callee = ffn.clone();
                                }
                            }
                        }
                        let ret_ty = self.fn_ret_types.get(&eff_callee).copied().unwrap_or(MirType::Any);
                        let d = self.fresh_val(ret_ty);
                        if let Some(&spec) = self.fn_ret_int_specs.get(&eff_callee) {
                            self.val_int_specs.insert(d, spec);
                        }
                        if let Some(rn) = self.fn_ret_records.get(&eff_callee).cloned() {
                            self.val_records.insert(d, rn);
                        }
                        if let Some(at) = self.fn_ret_ast.get(&eff_callee).cloned() {
                            self.val_ast_types.insert(d, at);
                        }
                        self.emit(MirInst::Call {
                            dst: d,
                            callee: eff_callee,
                            args: avs,
                            ty: ret_ty,
                        });
                        return Some(d);
                    }

                    // 3. Receiver method call (`recv.method(args)` / `s.field.method(args)`)
                    if let Some(comb_res) = self.try_lower_combinator_method(target, field, args, expr.span) {
                        return comb_res;
                    }
                    // 3a. `.into()` via `From[Src] for Dst`
                    if field == "into" && args.is_empty() {
                        let recv = self.lower_expr(target, None)?;
                        let recv_rec = self.val_records.get(&recv).cloned();
                        let has_explicit_into = recv_rec
                            .as_ref()
                            .is_some_and(|rn| self.fn_ret_types.contains_key(&format!("{}.into", rn)));
                        if !has_explicit_into {
                            if let Some(src_name) = self.val_type_name(recv) {
                                let from_fn_opt = self
                                    .pending_expected_ast
                                    .as_ref()
                                    .and_then(|exp| {
                                        let dname = exp.display_name();
                                        self.from_impls.get(&(dname, src_name.clone())).cloned()
                                    })
                                    .or_else(|| {
                                        let mut matches: Vec<String> = self
                                            .from_impls
                                            .iter()
                                            .filter(|((_, s), _)| s == &src_name)
                                            .map(|(_, f)| f.clone())
                                            .collect();
                                        matches.sort();
                                        matches.dedup();
                                        if matches.len() == 1 {
                                            Some(matches.remove(0))
                                        } else {
                                            None
                                        }
                                    });
                                if let Some(ffn) = from_fn_opt {
                                    let ret_ty = self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
                                    let d = self.fresh_val(ret_ty);
                                    if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                                        self.val_records.insert(d, rn);
                                    }
                                    if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                                        self.val_ast_types.insert(d, at);
                                    }
                                    self.emit(MirInst::Call {
                                        dst: d,
                                        callee: ffn,
                                        args: vec![recv],
                                        ty: ret_ty,
                                    });
                                    return Some(d);
                                }
                            }
                        }
                    }
                    let is_inout = self.inout_self_methods.contains(field);
                    let needs_nested_rmw = is_inout
                        && !matches!(&target.kind, ExprKind::Ident(_))
                        && !matches!(&target.kind, ExprKind::Field { target: obj, .. } if matches!(&obj.kind, ExprKind::Ident(_)));
                    if needs_nested_rmw {
                        self.has_try_or_closure_or_loop_break = true;
                        let field_owned = field.clone();
                        let args_clone: Vec<Expr> = args.iter().map(|a| a.value.clone()).collect();
                        let ret_opt = self.lower_place_update_mir(target, Box::new(move |this, cur_recv| {
                            let mut avs = Vec::with_capacity(args_clone.len());
                            for ae in &args_clone {
                                avs.push(this.lower_expr(ae, None)?);
                            }
                            let tmp_slot = this.alloc_local_slot("__mir_rmw_recv", MirType::Any);
                            this.emit(MirInst::StoreLocal {
                                name: tmp_slot.clone(),
                                val: cur_recv,
                            });
                            let recv_rec = this.val_records.get(&cur_recv).cloned();
                            let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field_owned));
                            let ret_ty = qualified
                                .as_ref()
                                .and_then(|q| this.fn_ret_types.get(q).copied())
                                .unwrap_or(MirType::Any);
                            let d = this.fresh_val(ret_ty);
                            if let Some(q) = &qualified {
                                if let Some(&spec) = this.fn_ret_int_specs.get(q) {
                                    this.val_int_specs.insert(d, spec);
                                }
                                if let Some(rn) = this.fn_ret_records.get(q).cloned() {
                                    this.val_records.insert(d, rn);
                                }
                                if let Some(at) = this.fn_ret_ast.get(q).cloned() {
                                    this.val_ast_types.insert(d, at);
                                }
                            }
                            this.emit(MirInst::MethodCall {
                                dst: d,
                                receiver: cur_recv,
                                method: field_owned,
                                args: avs,
                                ty: ret_ty,
                                inout_slot: Some(tmp_slot.clone()),
                                inout_field: None,
                            });
                            let updated = this.fresh_val(MirType::Any);
                            this.emit(MirInst::LoadLocal {
                                dst: updated,
                                name: tmp_slot,
                                ty: MirType::Any,
                                is_last_use_move: false,
                                node_id: NodeId::DUMMY,
                            });
                            Some((updated, Some(d)))
                        }))?;
                        return Some(ret_opt.unwrap_or_else(|| self.emit_unit()));
                    }
                    let recv = self.lower_expr(target, None)?;
                    let mut avs = Vec::with_capacity(args.len());
                    for a in args {
                        avs.push(self.lower_expr(&a.value, None)?);
                    }
                    let mut inout_slot = None;
                    let mut inout_field = None;
                    if is_inout {
                        self.has_try_or_closure_or_loop_break = true;
                        match &target.kind {
                            ExprKind::Ident(vname) => {
                                let sl = self.resolve_slot(vname);
                                self.non_movable.insert(sl.clone());
                                inout_slot = Some(sl);
                            }
                            ExprKind::Field { target: obj, field: fname } => {
                                if let ExprKind::Ident(vname) = &obj.kind {
                                    let sl = self.resolve_slot(vname);
                                    self.non_movable.insert(sl.clone());
                                    inout_field = Some((sl, fname.clone()));
                                }
                            }
                            _ => {}
                        }
                    }
                    let recv_rec = self.val_records.get(&recv).cloned();
                    let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field));
                    let ret_ty = qualified
                        .as_ref()
                        .and_then(|q| self.fn_ret_types.get(q).copied())
                        .unwrap_or(MirType::Any);
                    let d = self.fresh_val(ret_ty);
                    if let Some(q) = &qualified {
                        if let Some(&spec) = self.fn_ret_int_specs.get(q) {
                            self.val_int_specs.insert(d, spec);
                        }
                        if let Some(rn) = self.fn_ret_records.get(q).cloned() {
                            self.val_records.insert(d, rn);
                        }
                        if let Some(at) = self.fn_ret_ast.get(q).cloned() {
                            self.val_ast_types.insert(d, at);
                        }
                    }
                    self.emit(MirInst::MethodCall {
                        dst: d,
                        receiver: recv,
                        method: field.clone(),
                        args: avs,
                        ty: ret_ty,
                        inout_slot,
                        inout_field,
                    });
                    return Some(d);
                }

                // 4. Plain free function / builtin call
                let mut avs = Vec::with_capacity(args.len() + 1);
                let mut arg_tys = Vec::with_capacity(args.len());
                let raw_ident = match &callee.kind {
                    ExprKind::Ident(s) => Some(s.clone()),
                    _ => {
                        avs.push(self.lower_expr(callee, None)?);
                        None
                    }
                };
                for a in args {
                    let v = self.lower_expr(&a.value, None)?;
                    arg_tys.push(self.val_types.get(&v).copied().unwrap_or(MirType::Any));
                    avs.push(v);
                }
                let cname = if let Some(ref s) = raw_ident {
                    if let Some(ov_list) = self.fn_overloads.get(s) {
                        // Prefer exact non-variadic matches over variadic matches
                        ov_list
                            .iter()
                            .find(|(_, ptys, var_ty)| {
                                var_ty.is_none()
                                    && ptys.len() == arg_tys.len()
                                    && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                        *p == *a || *p == MirType::Any || *a == MirType::Any
                                    })
                            })
                            .or_else(|| {
                                ov_list.iter().find(|(_, ptys, var_ty)| {
                                    if let Some(vt) = var_ty {
                                        arg_tys.len() >= ptys.len()
                                            && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                                *p == *a || *p == MirType::Any || *a == MirType::Any
                                            })
                                            && arg_tys[ptys.len()..].iter().all(|a| {
                                                *vt == *a || *vt == MirType::Any || *a == MirType::Any
                                            })
                                    } else {
                                        false
                                    }
                                })
                            })
                            .or_else(|| ov_list.iter().find(|(_, ptys, v)| v.is_none() && ptys.len() == arg_tys.len()))
                            .or_else(|| ov_list.iter().find(|(_, ptys, v)| v.is_some() && arg_tys.len() >= ptys.len()))
                            .map(|(m, _, _)| m.clone())
                            .unwrap_or_else(|| s.clone())
                    } else {
                        s.clone()
                    }
                } else {
                    "<indirect>".into()
                };
                if raw_ident.is_some() {
                    if let Some(&(fixed_n, _)) = self.fn_variadic.get(&cname) {
                        if avs.len() >= fixed_n {
                            let tail = avs.split_off(fixed_n);
                            let pack_v = self.fresh_val(MirType::Any);
                            self.emit(MirInst::AllocList {
                                dst: pack_v,
                                elems: tail,
                            });
                            avs.push(pack_v);
                        }
                    }
                }
                let ret_ty = if raw_ident.is_some() {
                    self.fn_ret_types
                        .get(&cname)
                        .copied()
                        .unwrap_or(MirType::Any)
                } else {
                    MirType::Any
                };
                let d = self.fresh_val(ret_ty);
                if raw_ident.is_some() {
                    if let Some(inout_idxs) = self.fn_inout_params.get(&cname) {
                        let mut wbs = Vec::new();
                        for &pidx in inout_idxs {
                            if let Some(arg) = args.get(pidx) {
                                if let ExprKind::Ident(vname) = &arg.value.kind {
                                    let slot = self.resolve_slot(vname);
                                    self.non_movable.insert(slot.clone());
                                    wbs.push((pidx, slot));
                                }
                            }
                        }
                        if !wbs.is_empty() {
                            self.call_inout_writebacks.insert(d, wbs);
                        }
                    }
                    if let Some(&spec) = self.fn_ret_int_specs.get(&cname) {
                        self.val_int_specs.insert(d, spec);
                    }
                    if let Some(rn) = self.fn_ret_records.get(&cname).cloned() {
                        self.val_records.insert(d, rn);
                    }
                    if let Some(at) = self.fn_ret_ast.get(&cname).cloned() {
                        self.val_ast_types.insert(d, at);
                    }
                }
                self.emit(MirInst::Call {
                    dst: d,
                    callee: cname,
                    args: avs,
                    ty: ret_ty,
                });
                Some(d)
            }
            ExprKind::If { cond, then_block, else_branch } => {
                let cv = self.lower_expr(cond, None)?;
                let then_bb = self.new_block("if_then");
                let else_bb = self.new_block("if_else");
                let merge_bb = self.new_block("if_merge");
                self.set_term(MirTerminator::Branch {
                    cond: cv,
                    then_bb,
                    then_args: Vec::new(),
                    else_bb,
                    else_args: Vec::new(),
                });

                // Lower `then` branch
                self.switch_to(then_bb);
                let tv = self.lower_block(then_block);
                let then_end = self.cur_bb;
                let then_reaches = !self.cur_terminated;

                // Lower `else` branch
                self.switch_to(else_bb);
                let saved_else = self.var_map.clone();
                let ev = match else_branch {
                    Some(eb) => self.lower_expr(eb, None),
                    None => Some(self.emit_unit()),
                };
                self.var_map = saved_else;
                let else_end = self.cur_bb;
                let else_reaches = !self.cur_terminated;

                // Both branches terminated (e.g. `if flag { return 10 } else { return 20 }`):
                // neither edge connects to `merge_bb`, and control flow terminates here!
                if !then_reaches && !else_reaches {
                    self.cur_terminated = true;
                    return None;
                }

                // Determine unified merge type & attach MLIR block parameter when value-producing
                let res_ty = match (then_reaches, else_reaches, tv, ev) {
                    (true, true, Some(t), Some(e)) => self.val_ty(t).unify(self.val_ty(e)),
                    (true, false, Some(t), _) => self.val_ty(t),
                    (false, true, _, Some(e)) => self.val_ty(e),
                    _ => MirType::Unit,
                };
                if res_ty == MirType::Unit {
                    if then_reaches {
                        self.blocks[then_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    if else_reaches {
                        self.blocks[else_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    self.switch_to(merge_bb);
                    Some(self.emit_unit())
                } else {
                    let merge_param = self.add_block_param(merge_bb, res_ty);
                    let mut arm_vals = Vec::new();
                    if then_reaches {
                        let t_arg = tv.unwrap_or_else(|| {
                            self.switch_to(BlockId(then_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(t_arg);
                        self.blocks[then_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![t_arg],
                        };
                    }
                    if else_reaches {
                        let e_arg = ev.unwrap_or_else(|| {
                            self.switch_to(BlockId(else_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(e_arg);
                        self.blocks[else_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![e_arg],
                        };
                    }
                    if let Some(first) = arm_vals.first() {
                        if let Some(rn) = self.val_records.get(first).cloned() {
                            if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                                self.val_records.insert(merge_param, rn);
                            }
                        }
                        if let Some(&spec) = self.val_int_specs.get(first) {
                            if arm_vals.iter().all(|v| self.val_int_specs.get(v) == Some(&spec)) {
                                self.val_int_specs.insert(merge_param, spec);
                            }
                        }
                    }
                    self.switch_to(merge_bb);
                    Some(merge_param)
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = self.lower_expr(scrutinee, None)?;
                let sv_ty = self.val_ty(sv);
                if !can_lower_scalar_match(sv_ty, arms) {
                    self.has_try_or_closure_or_loop_break = true;
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            collect_bound_slots_in_expr(&self.var_map, g, &mut self.non_movable);
                        }
                        collect_bound_slots_in_expr(&self.var_map, &arm.body, &mut self.non_movable);
                    }
                    return self.lower_general_match(sv, arms);
                }

                let merge_bb = self.new_block("match_merge");
                let mut reaching_arms: Vec<(usize, Option<MirVal>)> = Vec::new();
                let mut covered_bool_true = false;
                let mut covered_bool_false = false;
                let mut exhaustive = false;

                for (arm_idx, arm) in arms.iter().enumerate() {
                    let pat_has_wild_or_ident = arm
                        .patterns
                        .iter()
                        .any(|p| matches!(p, Pattern::Wildcard(_) | Pattern::Ident(_, _)));
                    let mut arm_covers_true = false;
                    let mut arm_covers_false = false;
                    if sv_ty == MirType::Bool {
                        for p in &arm.patterns {
                            match p {
                                Pattern::Bool(true, _) => arm_covers_true = true,
                                Pattern::Bool(false, _) => arm_covers_false = true,
                                Pattern::Wildcard(_) | Pattern::Ident(_, _) => {
                                    arm_covers_true = true;
                                    arm_covers_false = true;
                                }
                                _ => {}
                            }
                        }
                    }
                    let pat_always_matches = pat_has_wild_or_ident
                        || (sv_ty == MirType::Bool
                            && (covered_bool_true || arm_covers_true)
                            && (covered_bool_false || arm_covers_false));
                    let arm_is_exhaustive = arm.guard.is_none() && pat_always_matches;

                    if arm.guard.is_none() && sv_ty == MirType::Bool {
                        covered_bool_true |= arm_covers_true;
                        covered_bool_false |= arm_covers_false;
                    }

                    let next_arm_bb = if arm_is_exhaustive {
                        None
                    } else {
                        Some(self.new_block(format!("match_next_{}", arm_idx)))
                    };

                    if !pat_always_matches {
                        let mut pat_cond: Option<MirVal> = None;
                        for p in &arm.patterns {
                            let lit_v = match p {
                                Pattern::Int(n, _) => {
                                    let c = self.fresh_val(MirType::Int);
                                    self.emit(MirInst::ConstInt { dst: c, val: *n });
                                    c
                                }
                                Pattern::Bool(b, _) => {
                                    let c = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::ConstBool { dst: c, val: *b });
                                    c
                                }
                                _ => unreachable!("validated by can_lower_scalar_match"),
                            };
                            let eq = self.fresh_val(MirType::Bool);
                            self.emit(MirInst::BinOp {
                                dst: eq,
                                op: "Eq".into(),
                                lhs: sv,
                                rhs: lit_v,
                                ty: MirType::Bool,
                                proved_no_overflow: false,
                            });
                            pat_cond = Some(match pat_cond {
                                None => eq,
                                Some(prev) => {
                                    let comb = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: comb,
                                        op: "Or".into(),
                                        lhs: prev,
                                        rhs: eq,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    comb
                                }
                            });
                        }
                        let cond_v = pat_cond.unwrap();
                        let arm_bb = self.new_block(format!("match_arm_{}", arm_idx));
                        self.set_term(MirTerminator::Branch {
                            cond: cond_v,
                            then_bb: arm_bb,
                            then_args: Vec::new(),
                            else_bb: next_arm_bb.unwrap(),
                            else_args: Vec::new(),
                        });
                        self.switch_to(arm_bb);
                    }

                    let saved_arm_vars = self.var_map.clone();
                    if arm.patterns.len() == 1 {
                        if let Pattern::Ident(bname, _) = &arm.patterns[0] {
                            if bname != "_" {
                                let slot = self.alloc_local_slot(bname, sv_ty);
                                self.emit(MirInst::StoreLocal { name: slot, val: sv });
                            }
                        }
                    }

                    if let Some(guard_expr) = &arm.guard {
                        let gres = self.lower_expr(guard_expr, None);
                        if let Some(gv) = gres {
                            let body_bb = self.new_block(format!("match_body_{}", arm_idx));
                            self.set_term(MirTerminator::Branch {
                                cond: gv,
                                then_bb: body_bb,
                                then_args: Vec::new(),
                                else_bb: next_arm_bb.unwrap(),
                                else_args: Vec::new(),
                            });
                            self.switch_to(body_bb);
                        } else {
                            // Guard unconditionally terminated (e.g. `return`/`break`/`continue`).
                            self.var_map = saved_arm_vars;
                            if let Some(nxt) = next_arm_bb {
                                self.switch_to(nxt);
                                continue;
                            } else {
                                exhaustive = true;
                                break;
                            }
                        }
                    }

                    let av = self.lower_expr(&arm.body, None);
                    self.var_map = saved_arm_vars;
                    if !self.cur_terminated {
                        reaching_arms.push((self.cur_bb, av));
                    }

                    if let Some(nxt) = next_arm_bb {
                        self.switch_to(nxt);
                    } else {
                        exhaustive = true;
                        break;
                    }
                }

                if !exhaustive {
                    let u = self.fresh_val(MirType::Any);
                    self.emit(MirInst::Unsupported {
                        dst: u,
                        reason: "non-exhaustive match fallthrough".into(),
                    });
                    reaching_arms.push((self.cur_bb, Some(u)));
                }

                if reaching_arms.is_empty() {
                    self.cur_terminated = true;
                    return None;
                }

                let mut res_ty = MirType::Any;
                for (_, opt_v) in &reaching_arms {
                    if let Some(v) = opt_v {
                        res_ty = res_ty.unify(self.val_ty(*v));
                    } else {
                        res_ty = res_ty.unify(MirType::Unit);
                    }
                }

                if res_ty == MirType::Unit {
                    for (arm_end, _) in reaching_arms {
                        self.blocks[arm_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    self.switch_to(merge_bb);
                    Some(self.emit_unit())
                } else {
                    let merge_param = self.add_block_param(merge_bb, res_ty);
                    let mut arm_vals = Vec::with_capacity(reaching_arms.len());
                    for (arm_end, opt_v) in reaching_arms {
                        let arg = opt_v.unwrap_or_else(|| {
                            self.switch_to(BlockId(arm_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(arg);
                        self.blocks[arm_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![arg],
                        };
                    }
                    if let Some(first) = arm_vals.first() {
                        if let Some(rn) = self.val_records.get(first).cloned() {
                            if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                                self.val_records.insert(merge_param, rn);
                            }
                        }
                        if let Some(&spec) = self.val_int_specs.get(first) {
                            if arm_vals.iter().all(|v| self.val_int_specs.get(v) == Some(&spec)) {
                                self.val_int_specs.insert(merge_param, spec);
                            }
                        }
                    }
                    self.switch_to(merge_bb);
                    Some(merge_param)
                }
            }
            ExprKind::Lambda { body, .. } => {
                self.has_try_or_closure_or_loop_break = true;
                collect_bound_slots_in_expr(&self.var_map, body, &mut self.non_movable);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "closure/lambda not lowered in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Range { start, end } => {
                let sv = self.lower_expr(start, None)?;
                let ev = self.lower_expr(end, None)?;
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, "Range".into());
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: "Range".into(),
                    fields: vec![("start".into(), sv), ("end".into(), ev)],
                    stack_promoted: false,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::Try(inner) => {
                self.has_try_or_closure_or_loop_break = true;
                let v = self.lower_expr(inner, None)?;
                let is_ok = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: is_ok,
                    target: v,
                    variant: "Ok".into(),
                });
                let is_some = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: is_some,
                    target: v,
                    variant: "Some".into(),
                });
                let is_good = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: is_good,
                    op: "Or".into(),
                    lhs: is_ok,
                    rhs: is_some,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                let ok_bb = self.new_block("try_ok");
                let err_bb = self.new_block("try_err");
                self.set_term(MirTerminator::Branch {
                    cond: is_good,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: err_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(err_bb);
                let src_err_name = self.val_ast_types.get(&v).and_then(|t| match t {
                    TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                        Some(args[1].display_name())
                    }
                    _ => None,
                });
                let dst_err_name = self.cur_fn_ret_ast.as_ref().and_then(|t| match t {
                    TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                        Some(args[1].display_name())
                    }
                    _ => None,
                });
                let converted_err = match (src_err_name, dst_err_name) {
                    (Some(se), Some(de)) if se != de => self
                        .from_impls
                        .get(&(de, se))
                        .cloned()
                        .map(|from_fn| {
                            let raw_e = self.fresh_val(MirType::Any);
                            self.emit(MirInst::EnumFieldLoad {
                                dst: raw_e,
                                target: v,
                                index: 0,
                                ty: MirType::Any,
                            });
                            let conv_e = self.fresh_val(MirType::Any);
                            self.emit(MirInst::Call {
                                dst: conv_e,
                                callee: from_fn,
                                args: vec![raw_e],
                                ty: MirType::Any,
                            });
                            let wrapped = self.fresh_val(MirType::Any);
                            self.emit(MirInst::AllocEnum {
                                dst: wrapped,
                                enum_name: "Result".into(),
                                variant: "Err".into(),
                                fields: vec![conv_e],
                            });
                            wrapped
                        }),
                    _ => None,
                };
                self.set_term(MirTerminator::Return(Some(converted_err.unwrap_or(v))));
                self.switch_to(ok_bb);
                let unwrapped = self.fresh_val(MirType::Any);
                self.emit(MirInst::EnumFieldLoad {
                    dst: unwrapped,
                    target: v,
                    index: 0,
                    ty: MirType::Any,
                });
                Some(unwrapped)
            }
            ExprKind::Block(b) => self.lower_block(b),
            ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                let _ = self.lower_block(b)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`unsafe`/`comptime` block not lowered in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Cast { expr: inner, ty } => self.lower_cast_expr(inner, ty),
            ExprKind::TryCast { expr: inner, ty } => {
                let _ = self.lower_expr(inner, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: format!("try-cast to `{}` not modeled in MIR Milestone 3", ty.display_name()),
                });
                Some(d)
            }
            ExprKind::GenericInst { expr: inner, .. } => self.lower_expr(inner, bind_name),
            ExprKind::Await(inner)
            | ExprKind::Old(inner) => {
                let _ = self.lower_expr(inner, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`await`/`old` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Quantifier { body, .. } => {
                collect_bound_slots_in_expr(&self.var_map, body, &mut self.non_movable);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "quantifier expression not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                let _ = self.lower_expr(cond, None);
                let _ = self.lower_block(then_block);
                if let Some(eb) = else_branch {
                    let _ = self.lower_expr(eb, None);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime if` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                let _ = self.lower_expr(iter, None);
                let _ = self.lower_block(body);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime for` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::MacroCall { args, .. } => {
                for a in args {
                    let _ = self.lower_expr(a, None);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "macro call not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Loop { label, body, .. } => {
                self.has_try_or_closure_or_loop_break = true;
                for frame in &self.loop_stack {
                    if let Some(pidx) = frame.loop_info_idx {
                        self.loops[pidx].has_nested_loop = true;
                    }
                }
                let res_slot = self.alloc_local_slot("__loop_val", MirType::Any);
                let unit_v = self.fresh_val(MirType::Unit);
                self.emit(MirInst::ConstUnit { dst: unit_v });
                self.emit(MirInst::StoreLocal { name: res_slot.clone(), val: unit_v });
                let hdr = self.new_block("loop_hdr");
                let exit = self.new_block("loop_exit");
                self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });
                self.switch_to(hdr);
                self.loop_stack.push(LoopFrame {
                    label: label.clone(),
                    hdr_bb: hdr,
                    exit_bb: exit,
                    loop_info_idx: None,
                    result_slot: Some(res_slot.clone()),
                    defer_depth: self.defer_scopes.len(),
                });
                let _ = self.lower_block(body);
                self.loop_stack.pop();
                if !self.cur_terminated {
                    self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });
                }
                self.switch_to(exit);
                let out = self.fresh_val(MirType::Any);
                self.emit(MirInst::LoadLocal {
                    dst: out,
                    name: res_slot,
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: NodeId::DUMMY,
                });
                Some(out)
            }
            ExprKind::UnitValue { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_) => {
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "unit/quote literal not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
        }
    }

    #[inline(never)]
    fn lower_cast_expr(&mut self, inner: &Expr, ty: &TypeExpr) -> Option<MirVal> {
        let v = self.lower_expr(inner, None)?;
        let src_ty = self.val_ty(v);
        let dst_name = ty.display_name();
        if src_ty == MirType::Int {
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: v,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: if dst_name == "Float32" {
                        "int_to_f32".into()
                    } else {
                        "int_to_float".into()
                    },
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Bool {
            if dst_name == "Bool" {
                return Some(v);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let t_bb = self.new_block("b2i_true");
                let f_bb = self.new_block("b2i_false");
                let m_bb = self.new_block("b2i_merge");
                let m_val = self.add_block_param(m_bb, MirType::Int);
                self.set_term(MirTerminator::Branch {
                    cond: v,
                    then_bb: t_bb,
                    then_args: Vec::new(),
                    else_bb: f_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(t_bb);
                let one = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: one, val: 1 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![one],
                });
                self.switch_to(f_bb);
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![zero],
                });
                self.switch_to(m_bb);
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: m_val,
                    bits,
                    signed,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Float {
            if matches!(dst_name.as_str(), "Float" | "Float64") {
                return Some(v);
            }
            if dst_name == "Float32" {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "float_to_f32".into(),
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "float_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let z = self.fresh_val(MirType::Float);
                self.emit(MirInst::ConstFloat { dst: z, val: 0.0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Any {
            if dst_name == "Bool" {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "__mir_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: tmp,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "__mir_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: if dst_name == "Float32" {
                        "__mir_to_f32".into()
                    } else {
                        "__mir_to_float".into()
                    },
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
        }
        let d = self.fresh_val(MirType::Any);
        self.emit(MirInst::Unsupported {
            dst: d,
            reason: format!("cast to `{}` not modeled in MIR Milestone 3", dst_name),
        });
        Some(d)
    }

    fn lower_pattern_test_and_bind(&mut self, val: MirVal, pat: &Pattern, fail_bb: BlockId) {
        match pat {
            Pattern::Wildcard(_) => {}
            Pattern::Int(n, _) => {
                let c = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: c, val: *n });
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: eq,
                    op: "Eq".into(),
                    lhs: val,
                    rhs: c,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                let ok_bb = self.new_block("pat_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Bool(b, _) => {
                let c = self.fresh_val(MirType::Bool);
                self.emit(MirInst::ConstBool { dst: c, val: *b });
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: eq,
                    op: "Eq".into(),
                    lhs: val,
                    rhs: c,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                let ok_bb = self.new_block("pat_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Str(s, _) => {
                let c = self.fresh_val(MirType::Text);
                self.emit(MirInst::ConstText { dst: c, val: s.clone() });
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: eq,
                    op: "Eq".into(),
                    lhs: val,
                    rhs: c,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                let ok_bb = self.new_block("pat_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Ident(name, _) => {
                if let Some((_, 0)) = self.enum_variants.get(name) {
                    let vname = name.rsplit('.').next().unwrap_or(name).to_string();
                    let eq = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::EnumTagEq {
                        dst: eq,
                        target: val,
                        variant: vname,
                    });
                    let ok_bb = self.new_block("pat_ok");
                    self.set_term(MirTerminator::Branch {
                        cond: eq,
                        then_bb: ok_bb,
                        then_args: Vec::new(),
                        else_bb: fail_bb,
                        else_args: Vec::new(),
                    });
                    self.switch_to(ok_bb);
                } else if name != "_" {
                    let ty = self.val_ty(val);
                    let slot = self.alloc_local_slot(name, ty);
                    if let Some(&spec) = self.val_int_specs.get(&val) {
                        self.local_int_specs.insert(slot.clone(), spec);
                    }
                    if let Some(rn) = self.val_records.get(&val).cloned() {
                        self.local_records.insert(slot.clone(), rn);
                    }
                    self.emit(MirInst::StoreLocal { name: slot, val });
                }
            }
            Pattern::Variant { name, binding, .. } => {
                let vname = name.rsplit('.').next().unwrap_or(name).to_string();
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: eq,
                    target: val,
                    variant: vname,
                });
                let ok_bb = self.new_block("pat_v_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
                if let Some(b) = binding {
                    if b != "_" {
                        let fv = self.fresh_val(MirType::Any);
                        self.emit(MirInst::EnumFieldLoad {
                            dst: fv,
                            target: val,
                            index: 0,
                            ty: MirType::Any,
                        });
                        let slot = self.alloc_local_slot(b, MirType::Any);
                        self.emit(MirInst::StoreLocal { name: slot, val: fv });
                    }
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let vname = name.rsplit('.').next().unwrap_or(name).to_string();
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: eq,
                    target: val,
                    variant: vname,
                });
                let ok_bb = self.new_block("pat_vm_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
                for (idx, sp) in patterns.iter().enumerate() {
                    let fv = self.fresh_val(MirType::Any);
                    self.emit(MirInst::EnumFieldLoad {
                        dst: fv,
                        target: val,
                        index: idx,
                        ty: MirType::Any,
                    });
                    self.lower_pattern_test_and_bind(fv, sp, fail_bb);
                }
            }
            Pattern::Tuple(pats, _) => {
                for (idx, sp) in pats.iter().enumerate() {
                    let ev = self.fresh_val(MirType::Any);
                    self.emit(MirInst::TupleLoad {
                        dst: ev,
                        target: val,
                        index: idx,
                        ty: MirType::Any,
                    });
                    self.lower_pattern_test_and_bind(ev, sp, fail_bb);
                }
            }
            Pattern::Record { fields, .. } => {
                for (fname, sp) in fields {
                    let fv = self.fresh_val(MirType::Any);
                    self.emit(MirInst::FieldLoad {
                        dst: fv,
                        target: val,
                        field: fname.clone(),
                        ty: MirType::Any,
                    });
                    self.lower_pattern_test_and_bind(fv, sp, fail_bb);
                }
            }
            Pattern::Range { start, end, inclusive, .. } => {
                let lo = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: lo, val: *start });
                let hi = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: hi, val: *end });
                let c_lo = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: c_lo,
                    op: "Ge".into(),
                    lhs: val,
                    rhs: lo,
                    ty: MirType::Bool,
                    proved_no_overflow: false,
                });
                let c_hi = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: c_hi,
                    op: if *inclusive { "Le" } else { "Lt" }.into(),
                    lhs: val,
                    rhs: hi,
                    ty: MirType::Bool,
                    proved_no_overflow: false,
                });
                let ok = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: ok,
                    op: "And".into(),
                    lhs: c_lo,
                    rhs: c_hi,
                    ty: MirType::Bool,
                    proved_no_overflow: false,
                });
                let ok_bb = self.new_block("pat_rng_ok");
                self.set_term(MirTerminator::Branch {
                    cond: ok,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Bind { name, pat, .. } => {
                self.lower_pattern_test_and_bind(val, pat, fail_bb);
                if name != "_" {
                    let vty = self.val_types.get(&val).copied().unwrap_or(MirType::Any);
                    let slot = self.alloc_local_slot(name, vty);
                    if let Some(&spec) = self.val_int_specs.get(&val) {
                        self.local_int_specs.insert(slot.clone(), spec);
                    }
                    if let Some(rn) = self.val_records.get(&val).cloned() {
                        self.local_records.insert(slot.clone(), rn);
                    }
                    self.emit(MirInst::StoreLocal { name: slot, val });
                }
            }
        }
    }

    #[inline(never)]
    fn build_combinator_apply_expr(fn_expr: &Expr, arg_exprs: Vec<Expr>, sp: Span) -> Expr {
        if let ExprKind::Lambda { params, body, .. } = &fn_expr.kind {
            if params.len() == arg_exprs.len() {
                let mut stmts = Vec::with_capacity(params.len());
                for (p, a) in params.iter().zip(arg_exprs) {
                    if p.name != "_" {
                        stmts.push(Stmt::Let {
                            name: p.name.clone(),
                            ty: p.ty.clone(),
                            value: a,
                            is_mut: false,
                            span: sp,
                        });
                    } else {
                        stmts.push(Stmt::Expr {
                            expr: a,
                            is_discard: true,
                            span: sp,
                        });
                    }
                }
                return Expr {
                    kind: ExprKind::Block(Block {
                        stmts,
                        tail: Some(body.clone()),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
            }
        }
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(fn_expr.clone()),
                args: arg_exprs
                    .into_iter()
                    .map(|value| CallArg { name: None, value })
                    .collect(),
            },
            span: sp,
         id: Default::default() }
    }

    /// Lowers zero-import functional combinators (`Option`/`Result`/`List`: `map`, `filter`,
    /// `and_then`, `map_err`, `unwrap_or_else`, `or_else`, `fold`, `any`, `all`) directly into
    /// Shared-MIR control flow with inline lambda beta-reduction so they run natively in
    /// Playground WASM and Shared-MIR without closure heap allocations.
    #[inline(never)]
    fn try_lower_combinator_method(
        &mut self,
        target: &Expr,
        field: &str,
        args: &[CallArg],
        sp: Span,
    ) -> Option<Option<MirVal>> {
        let is_comb = matches!(
            (field, args.len()),
            ("map" | "filter" | "and_then" | "map_err" | "unwrap_or_else" | "or_else" | "any" | "all", 1)
                | ("fold", 2)
        );
        if !is_comb {
            return None;
        }
        let recv_val = match self.lower_expr(target, None) {
            Some(v) => v,
            None => return Some(None),
        };
        // Never shadow user-defined record methods (e.g. a custom `Stream.map` or `Iter.filter`)
        if let Some(rn) = self.val_records.get(&recv_val) {
            if self.fn_ret_types.contains_key(&format!("{}.{}", rn, field)) {
                return None;
            }
        }
        let cid = self.next_val;
        let recv_name = format!("__comb_r_{}", cid);
        let recv_slot = self.alloc_local_slot(&recv_name, self.val_ty(recv_val));
        self.emit(MirInst::StoreLocal {
            name: recv_slot,
            val: recv_val,
        });
        let recv_ident = Expr {
            kind: ExprKind::Ident(recv_name),
            span: sp,
         id: Default::default() };
        let mk_ident = |n: &str| Expr {
            kind: ExprKind::Ident(n.to_string()),
            span: sp,
         id: Default::default() };
        let mk_call = |fname: &str, a: Vec<Expr>| Expr {
            kind: ExprKind::Call {
                callee: Box::new(mk_ident(fname)),
                args: a.into_iter().map(|value| CallArg { name: None, value }).collect(),
            },
            span: sp,
         id: Default::default() };

        let desugared = match field {
            "map" => {
                let fn_e = &args[0].value;
                let v = format!("__cm_v_{}", cid);
                let e = format!("__cm_e_{}", cid);
                let out_n = format!("__cm_out_{}", cid);
                let elem_n = format!("__cm_x_{}", cid);
                let list_loop = Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: out_n.clone(),
                                ty: None,
                                value: Expr { kind: ExprKind::List(Vec::new()), span: sp , id: Default::default() },
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident.clone(),
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Assign {
                                        target: mk_ident(&out_n),
                                        op: AssignOp::Set,
                                        value: mk_call(
                                            "push",
                                            vec![
                                                mk_ident(&out_n),
                                                Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&elem_n)], sp),
                                            ],
                                        ),
                                        span: sp,
                                     id: Default::default() }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&out_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Some", vec![Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: mk_ident("None"),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Ok", vec![Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Err", vec![mk_ident(&e)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Wildcard(sp)],
                                guard: None,
                                body: list_loop,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "filter" => {
                let fn_e = &args[0].value;
                let v = format!("__cf_v_{}", cid);
                let out_n = format!("__cf_out_{}", cid);
                let elem_n = format!("__cf_x_{}", cid);
                let list_loop = Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: out_n.clone(),
                                ty: None,
                                value: Expr { kind: ExprKind::List(Vec::new()), span: sp , id: Default::default() },
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident.clone(),
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Expr {
                                        expr: Expr {
                                            kind: ExprKind::If {
                                                cond: Box::new(Self::build_combinator_apply_expr(
                                                    fn_e,
                                                    vec![mk_ident(&elem_n)],
                                                    sp,
                                                )),
                                                then_block: Block {
                                                    stmts: vec![Stmt::Assign {
                                                        target: mk_ident(&out_n),
                                                        op: AssignOp::Set,
                                                        value: mk_call("push", vec![mk_ident(&out_n), mk_ident(&elem_n)]),
                                                        span: sp,
                                                     id: Default::default() }],
                                                    tail: None,
                                                    span: sp,
                                                },
                                                else_branch: None,
                                            },
                                            span: sp,
                                         id: Default::default() },
                                        is_discard: false,
                                        span: sp,
                                    }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&out_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::If {
                                        cond: Box::new(Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp)),
                                        then_block: Block {
                                            stmts: Vec::new(),
                                            tail: Some(Box::new(mk_call("Some", vec![mk_ident(&v)]))),
                                            span: sp,
                                        },
                                        else_branch: Some(Box::new(mk_ident("None"))),
                                    },
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: mk_ident("None"),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Wildcard(sp)],
                                guard: None,
                                body: list_loop,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "and_then" => {
                let fn_e = &args[0].value;
                let v = format!("__cat_v_{}", cid);
                let e = format!("__cat_e_{}", cid);
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: mk_ident("None"),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Err", vec![mk_ident(&e)]),
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "map_err" => {
                let fn_e = &args[0].value;
                let v = format!("__cme_v_{}", cid);
                let e = format!("__cme_e_{}", cid);
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Ok", vec![mk_ident(&v)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Err", vec![Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&e)], sp)]),
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "unwrap_or_else" => {
                let fn_e = &args[0].value;
                let v = format!("__cuoe_v_{}", cid);
                let e = format!("__cuoe_e_{}", cid);
                let none_body = if matches!(&fn_e.kind, ExprKind::Lambda { params, .. } if params.is_empty()) {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                } else {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                };
                let err_body = if matches!(&fn_e.kind, ExprKind::Lambda { params, .. } if params.is_empty()) {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                } else {
                    Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&e)], sp)
                };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_ident(&v),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: none_body,
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_ident(&v),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: err_body,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "or_else" => {
                let fn_e = &args[0].value;
                let v = format!("__coe_v_{}", cid);
                let e = format!("__coe_e_{}", cid);
                let none_body = Self::build_combinator_apply_expr(fn_e, Vec::new(), sp);
                let err_body = if matches!(&fn_e.kind, ExprKind::Lambda { params, .. } if params.is_empty()) {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                } else {
                    Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&e)], sp)
                };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Some", vec![mk_ident(&v)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: none_body,
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Ok", vec![mk_ident(&v)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: err_body,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "fold" => {
                let init_e = args[0].value.clone();
                let fn_e = &args[1].value;
                let acc_n = format!("__cfold_acc_{}", cid);
                let elem_n = format!("__cfold_x_{}", cid);
                Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: acc_n.clone(),
                                ty: None,
                                value: init_e,
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident,
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Assign {
                                        target: mk_ident(&acc_n),
                                        op: AssignOp::Set,
                                        value: Self::build_combinator_apply_expr(
                                            fn_e,
                                            vec![mk_ident(&acc_n), mk_ident(&elem_n)],
                                            sp,
                                        ),
                                        span: sp,
                                     id: Default::default() }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&acc_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() }
            }
            "any" | "all" => {
                let is_any = field == "any";
                let fn_e = &args[0].value;
                let res_n = format!("__cpred_r_{}", cid);
                let elem_n = format!("__cpred_x_{}", cid);
                let cond_raw = Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&elem_n)], sp);
                let check_cond = if is_any {
                    cond_raw
                } else {
                    Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new(cond_raw),
                        },
                        span: sp,
                     id: Default::default() }
                };
                Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: res_n.clone(),
                                ty: None,
                                value: Expr { kind: ExprKind::Bool(!is_any), span: sp , id: Default::default() },
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident,
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Expr {
                                        expr: Expr {
                                            kind: ExprKind::If {
                                                cond: Box::new(check_cond),
                                                then_block: Block {
                                                    stmts: vec![
                                                        Stmt::Assign {
                                                            target: mk_ident(&res_n),
                                                            op: AssignOp::Set,
                                                            value: Expr { kind: ExprKind::Bool(is_any), span: sp , id: Default::default() },
                                                            span: sp,
                                                         id: Default::default() },
                                                        Stmt::Break { label: None, value: None, span: sp },
                                                    ],
                                                    tail: None,
                                                    span: sp,
                                                },
                                                else_branch: None,
                                            },
                                            span: sp,
                                         id: Default::default() },
                                        is_discard: false,
                                        span: sp,
                                    }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&res_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() }
            }
            _ => return None,
        };
        Some(self.lower_expr(&desugared, None))
    }

    fn is_irrefutable_pattern(&self, pat: &Pattern) -> bool {
        match pat {
            Pattern::Wildcard(_) => true,
            Pattern::Ident(name, _) => !matches!(self.enum_variants.get(name), Some((_, 0))),
            Pattern::Tuple(pats, _) => pats.iter().all(|p| self.is_irrefutable_pattern(p)),
            _ => false,
        }
    }

    fn enum_variant_head(&self, pat: &Pattern) -> Option<(String, String)> {
        match pat {
            Pattern::Variant { name, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name);
                if matches!(short, "Some" | "None") {
                    Some(("Option".into(), short.into()))
                } else if matches!(short, "Ok" | "Err") {
                    Some(("Result".into(), short.into()))
                } else {
                    self.enum_variants
                        .get(name)
                        .or_else(|| self.enum_variants.get(short))
                        .map(|(en, _)| (en.clone(), short.into()))
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                if !patterns.iter().all(|p| self.is_irrefutable_pattern(p)) {
                    return None;
                }
                let short = name.rsplit('.').next().unwrap_or(name);
                if matches!(short, "Some" | "None") {
                    Some(("Option".into(), short.into()))
                } else if matches!(short, "Ok" | "Err") {
                    Some(("Result".into(), short.into()))
                } else {
                    self.enum_variants
                        .get(name)
                        .or_else(|| self.enum_variants.get(short))
                        .map(|(en, _)| (en.clone(), short.into()))
                }
            }
            Pattern::Ident(name, _) => {
                if matches!(name.as_str(), "None") {
                    Some(("Option".into(), "None".into()))
                } else {
                    self.enum_variants
                        .get(name)
                        .filter(|(_, arity)| *arity == 0)
                        .map(|(en, _)| (en.clone(), name.clone()))
                }
            }
            Pattern::Bind { pat, .. } => self.enum_variant_head(pat),
            _ => None,
        }
    }

    fn all_variants_of_enum(&self, enum_name: &str) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        if enum_name == "Option" {
            out.insert("Some".into());
            out.insert("None".into());
            return out;
        }
        if enum_name == "Result" {
            out.insert("Ok".into());
            out.insert("Err".into());
            return out;
        }
        for (k, (en, _)) in self.enum_variants {
            if en == enum_name {
                let short = k.rsplit('.').next().unwrap_or(k);
                out.insert(short.to_string());
            }
        }
        out
    }

    /// Binds an exhaustive final pattern arm directly without emitting a redundant tag branch.
    fn lower_pattern_bind_exhaustive(&mut self, val: MirVal, pat: &Pattern) {
        match pat {
            Pattern::Wildcard(_) | Pattern::Int(..) | Pattern::Bool(..) | Pattern::Str(..) | Pattern::Range { .. } => {}
            Pattern::Ident(name, _) => {
                if !self.enum_variants.contains_key(name) && name != "_" {
                    let ty = self.val_ty(val);
                    let slot = self.alloc_local_slot(name, ty);
                    if let Some(&spec) = self.val_int_specs.get(&val) {
                        self.local_int_specs.insert(slot.clone(), spec);
                    }
                    if let Some(rn) = self.val_records.get(&val).cloned() {
                        self.local_records.insert(slot.clone(), rn);
                    }
                    self.emit(MirInst::StoreLocal { name: slot, val });
                }
            }
            Pattern::Variant { binding, .. } => {
                if let Some(b) = binding {
                    if b != "_" {
                        let fv = self.fresh_val(MirType::Any);
                        self.emit(MirInst::EnumFieldLoad {
                            dst: fv,
                            target: val,
                            index: 0,
                            ty: MirType::Any,
                        });
                        let slot = self.alloc_local_slot(b, MirType::Any);
                        self.emit(MirInst::StoreLocal { name: slot, val: fv });
                    }
                }
            }
            Pattern::VariantMulti { patterns, .. } => {
                for (i, sub) in patterns.iter().enumerate() {
                    let fv = self.fresh_val(MirType::Any);
                    self.emit(MirInst::EnumFieldLoad {
                        dst: fv,
                        target: val,
                        index: i,
                        ty: MirType::Any,
                    });
                    self.lower_pattern_bind_exhaustive(fv, sub);
                }
            }
            Pattern::Tuple(elems, _) => {
                for (i, sub) in elems.iter().enumerate() {
                    let fv = self.fresh_val(MirType::Any);
                    self.emit(MirInst::TupleLoad {
                        dst: fv,
                        target: val,
                        index: i,
                        ty: MirType::Any,
                    });
                    self.lower_pattern_bind_exhaustive(fv, sub);
                }
            }
            Pattern::Record { fields, .. } => {
                for (fname, sub) in fields {
                    let fv = self.fresh_val(MirType::Any);
                    self.emit(MirInst::FieldLoad {
                        dst: fv,
                        target: val,
                        field: fname.clone(),
                        ty: MirType::Any,
                    });
                    self.lower_pattern_bind_exhaustive(fv, sub);
                }
            }
            Pattern::Bind { name, pat: inner, .. } => {
                let ty = self.val_ty(val);
                let slot = self.alloc_local_slot(name, ty);
                self.emit(MirInst::StoreLocal { name: slot, val });
                self.lower_pattern_bind_exhaustive(val, inner);
            }
        }
    }

    fn lower_general_match(&mut self, sv: MirVal, arms: &[MatchArm]) -> Option<MirVal> {
        let merge_bb = self.new_block("gmatch_merge");
        let mut reaching_arms: Vec<(usize, Option<MirVal>)> = Vec::new();
        let mut exhaustive = false;
        let mut covered_bool_t = false;
        let mut covered_bool_f = false;
        let mut covered_enum_name: Option<String> = None;
        let mut covered_enum_variants: BTreeSet<String> = BTreeSet::new();

        for (arm_idx, arm) in arms.iter().enumerate() {
            let arm_irrefutable = arm.guard.is_none()
                && arm.patterns.iter().any(|p| self.is_irrefutable_pattern(p));
            let mut arm_completes_exhaustive = arm_irrefutable;
            if !arm_completes_exhaustive && arm.guard.is_none() {
                for p in &arm.patterns {
                    match p {
                        Pattern::Bool(true, _) => covered_bool_t = true,
                        Pattern::Bool(false, _) => covered_bool_f = true,
                        _ => {
                            if let Some((en, vname)) = self.enum_variant_head(p) {
                                if covered_enum_name.is_none() {
                                    covered_enum_name = Some(en.clone());
                                }
                                if covered_enum_name.as_deref() == Some(en.as_str()) {
                                    covered_enum_variants.insert(vname);
                                }
                            }
                        }
                    }
                }
                if covered_bool_t && covered_bool_f {
                    arm_completes_exhaustive = true;
                } else if let Some(ref en) = covered_enum_name {
                    let all_vs = self.all_variants_of_enum(en);
                    if !all_vs.is_empty() && all_vs.is_subset(&covered_enum_variants) {
                        arm_completes_exhaustive = true;
                    }
                }
            }
            let next_arm_bb = if arm_completes_exhaustive {
                None
            } else {
                Some(self.new_block(format!("gmatch_next_{}", arm_idx)))
            };
            let body_bb = self.new_block(format!("gmatch_body_{}", arm_idx));
            let saved_vars = self.var_map.clone();

            if arm.patterns.len() <= 1 {
                if let Some(pat) = arm.patterns.first() {
                    if let Some(fail_bb) = next_arm_bb {
                        self.lower_pattern_test_and_bind(sv, pat, fail_bb);
                    } else if arm_irrefutable {
                        // Irrefutable pattern: bind without branching to a fail block.
                        self.lower_pattern_test_and_bind(sv, pat, body_bb);
                    } else {
                        // Exhaustive final variant arm: bind payload directly with zero redundant tag branch!
                        self.lower_pattern_bind_exhaustive(sv, pat);
                    }
                }
                if let Some(g) = &arm.guard {
                    let fail_bb = next_arm_bb.unwrap();
                    if let Some(gv) = self.lower_expr(g, None) {
                        self.set_term(MirTerminator::Branch {
                            cond: gv,
                            then_bb: body_bb,
                            then_args: Vec::new(),
                            else_bb: fail_bb,
                            else_args: Vec::new(),
                        });
                    }
                } else {
                    self.set_term(MirTerminator::Jump {
                        target: body_bb,
                        args: Vec::new(),
                    });
                }
            } else {
                // Or-pattern arm: try each sub-pattern in sequence; any match jumps to `guard_or_body`.
                let guard_bb = if arm.guard.is_some() {
                    self.new_block(format!("gmatch_guard_{}", arm_idx))
                } else {
                    body_bb
                };
                for (pi, pat) in arm.patterns.iter().enumerate() {
                    let is_last = pi + 1 == arm.patterns.len();
                    let fail_bb = if is_last {
                        next_arm_bb.unwrap_or(guard_bb)
                    } else {
                        self.new_block(format!("gmatch_or_{}_{}", arm_idx, pi))
                    };
                    self.var_map = saved_vars.clone();
                    self.lower_pattern_test_and_bind(sv, pat, fail_bb);
                    self.set_term(MirTerminator::Jump {
                        target: guard_bb,
                        args: Vec::new(),
                    });
                    if !is_last {
                        self.switch_to(fail_bb);
                    }
                }
                if let Some(g) = &arm.guard {
                    let fail_bb = next_arm_bb.unwrap();
                    self.switch_to(guard_bb);
                    if let Some(gv) = self.lower_expr(g, None) {
                        self.set_term(MirTerminator::Branch {
                            cond: gv,
                            then_bb: body_bb,
                            then_args: Vec::new(),
                            else_bb: fail_bb,
                            else_args: Vec::new(),
                        });
                    }
                }
            }

            self.switch_to(body_bb);
            let av = self.lower_expr(&arm.body, None);
            self.var_map = saved_vars;
            if !self.cur_terminated {
                reaching_arms.push((self.cur_bb, av));
            }
            if let Some(nxt) = next_arm_bb {
                self.switch_to(nxt);
            } else {
                exhaustive = true;
                break;
            }
        }

        if !exhaustive {
            let u = self.fresh_val(MirType::Any);
            self.emit(MirInst::Unsupported {
                dst: u,
                reason: "non-exhaustive match fallthrough".into(),
            });
            reaching_arms.push((self.cur_bb, Some(u)));
        }

        if reaching_arms.is_empty() {
            self.cur_terminated = true;
            return None;
        }
        let mut res_ty = MirType::Any;
        for (_, opt_v) in &reaching_arms {
            if let Some(v) = opt_v {
                res_ty = res_ty.unify(self.val_ty(*v));
            } else {
                res_ty = res_ty.unify(MirType::Unit);
            }
        }
        if res_ty == MirType::Unit {
            for (arm_end, _) in reaching_arms {
                self.blocks[arm_end].term = MirTerminator::Jump {
                    target: merge_bb,
                    args: Vec::new(),
                };
            }
            self.switch_to(merge_bb);
            Some(self.emit_unit())
        } else {
            let merge_param = self.add_block_param(merge_bb, res_ty);
            let mut arm_vals = Vec::with_capacity(reaching_arms.len());
            for (arm_end, opt_v) in reaching_arms {
                let arg = opt_v.unwrap_or_else(|| {
                    self.switch_to(BlockId(arm_end as u32));
                    self.emit_unit()
                });
                arm_vals.push(arg);
                self.blocks[arm_end].term = MirTerminator::Jump {
                    target: merge_bb,
                    args: vec![arg],
                };
            }
            if let Some(first) = arm_vals.first() {
                if let Some(rn) = self.val_records.get(first).cloned() {
                    if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                        self.val_records.insert(merge_param, rn);
                    }
                }
            }
            self.switch_to(merge_bb);
            Some(merge_param)
        }
    }
}

fn can_lower_scalar_match(sv_ty: MirType, arms: &[MatchArm]) -> bool {
    if !matches!(sv_ty, MirType::Int | MirType::Bool) || arms.is_empty() {
        return false;
    }
    for arm in arms {
        if arm.patterns.is_empty() {
            return false;
        }
        if arm.patterns.len() == 1 {
            let ok = match (&arm.patterns[0], sv_ty) {
                (Pattern::Wildcard(_), _) => true,
                (Pattern::Ident(_, _), _) => true,
                (Pattern::Int(_, _), MirType::Int) => true,
                (Pattern::Bool(_, _), MirType::Bool) => true,
                _ => false,
            };
            if !ok {
                return false;
            }
        } else {
            // Multi-patterns (`p1 | p2`) support only scalar literals and wildcards (no bindings).
            for p in &arm.patterns {
                let ok = match (p, sv_ty) {
                    (Pattern::Wildcard(_), _) => true,
                    (Pattern::Int(_, _), MirType::Int) => true,
                    (Pattern::Bool(_, _), MirType::Bool) => true,
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
        }
    }
    true
}

fn assign_op_name(op: AssignOp) -> &'static str {
    match op {
        AssignOp::Set => "Set",
        AssignOp::AddSet => "Add",
        AssignOp::SubSet => "Sub",
        AssignOp::MulSet => "Mul",
        AssignOp::DivSet => "Div",
        AssignOp::BitAndSet => "BitAnd",
        AssignOp::BitOrSet => "BitOr",
        AssignOp::BitXorSet => "BitXor",
        AssignOp::ShlSet => "Shl",
        AssignOp::ShrSet => "Shr",
    }
}

/// Removes basic blocks unreachable from `bb0`, compacts remaining `BlockId`s, and remaps
/// `MirLoopInfo` block references accordingly (dropping unreachable loops).
fn prune_unreachable_blocks(
    blocks: Vec<BasicBlock>,
    loops: Vec<MirLoopInfo>,
) -> (Vec<BasicBlock>, Vec<MirLoopInfo>) {
    let n = blocks.len();
    if n == 0 {
        return (blocks, Vec::new());
    }
    let mut reachable = vec![false; n];
    let mut q = VecDeque::new();
    reachable[0] = true;
    q.push_back(0usize);
    while let Some(bi) = q.pop_front() {
        for (target, _) in verify::terminator_edges(&blocks[bi].term) {
            let ti = target.0 as usize;
            if ti < n && !reachable[ti] {
                reachable[ti] = true;
                q.push_back(ti);
            }
        }
    }
    let mut remap: Vec<Option<BlockId>> = vec![None; n];
    let mut next_id = 0u32;
    for (bi, &is_r) in reachable.iter().enumerate() {
        if is_r {
            remap[bi] = Some(BlockId(next_id));
            next_id += 1;
        }
    }
    let mut out = Vec::with_capacity(next_id as usize);
    for (bi, mut bb) in blocks.into_iter().enumerate() {
        let Some(new_id) = remap[bi] else {
            continue;
        };
        bb.id = new_id;
        match &mut bb.term {
            MirTerminator::Jump { target, .. } => {
                if let Some(nt) = remap.get(target.0 as usize).copied().flatten() {
                    *target = nt;
                }
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                if let Some(nt) = remap.get(then_bb.0 as usize).copied().flatten() {
                    *then_bb = nt;
                }
                if let Some(ne) = remap.get(else_bb.0 as usize).copied().flatten() {
                    *else_bb = ne;
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
        out.push(bb);
    }
    let mut out_loops = Vec::with_capacity(loops.len());
    for lp in loops {
        let Some(new_hdr) = remap.get(lp.hdr_bb.0 as usize).copied().flatten() else {
            continue;
        };
        let new_body = lp
            .body_bb
            .and_then(|b| remap.get(b.0 as usize).copied().flatten());
        let new_exit = lp
            .exit_bb
            .and_then(|b| remap.get(b.0 as usize).copied().flatten());
        let mut new_cond_blocks = BTreeSet::new();
        for b in lp.cond_blocks {
            if let Some(nb) = remap.get(b.0 as usize).copied().flatten() {
                new_cond_blocks.insert(nb);
            }
        }
        let mut new_blocks = BTreeSet::new();
        for b in lp.loop_blocks {
            if let Some(nb) = remap.get(b.0 as usize).copied().flatten() {
                new_blocks.insert(nb);
            }
        }
        out_loops.push(MirLoopInfo {
            hdr_bb: new_hdr,
            body_bb: new_body,
            exit_bb: new_exit,
            cond_blocks: new_cond_blocks,
            loop_blocks: new_blocks,
            entry_var_map: lp.entry_var_map,
            has_break: lp.has_break,
            has_continue: lp.has_continue,
            has_nested_loop: lp.has_nested_loop,
            cond_has_side_effect_or_exit: lp.cond_has_side_effect_or_exit,
            invariants: lp.invariants,
            decreases: lp.decreases,
        });
    }
    (out, out_loops)
}

/// Collects the **resolved lexical slot IDs** (via `var_map`, never raw source spellings) of all
/// outer variables referenced inside `blk`, respecting inner `let` shadowing.
fn collect_bound_slots_in_block(
    var_map: &BTreeMap<String, String>,
    blk: &Block,
    out: &mut BTreeSet<String>,
) {
    let mut scope = var_map.clone();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                collect_bound_slots_in_expr(&scope, value, out);
                scope.remove(name);
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_bound_slots_in_expr(&scope, value, out);
                for n in names {
                    scope.remove(n);
                }
            }
            Stmt::Assign { target, value, .. } => {
                collect_bound_slots_in_expr(&scope, target, out);
                collect_bound_slots_in_expr(&scope, value, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_bound_slots_in_expr(&scope, v, out),
            Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => {
                collect_bound_slots_in_expr(&scope, expr, out)
            }
            Stmt::While { cond, body, .. } => {
                collect_bound_slots_in_expr(&scope, cond, out);
                collect_bound_slots_in_block(&scope, body, out);
            }
            Stmt::For { binding, iter, body, .. } => {
                collect_bound_slots_in_expr(&scope, iter, out);
                let mut inner_scope = scope.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        inner_scope.remove(v);
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            inner_scope.remove(v);
                        }
                    }
                }
                collect_bound_slots_in_block(&inner_scope, body, out);
            }
            Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
                if let Some(slot) = scope.get(target) {
                    out.insert(slot.clone());
                }
                collect_bound_slots_in_block(&scope, body, out);
            }
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_bound_slots_in_block(&scope, body, out);
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_bound_slots_in_expr(&scope, t, out);
    }
}

fn collect_bound_slots_in_expr(
    var_map: &BTreeMap<String, String>,
    expr: &Expr,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(slot) = var_map.get(s) {
                out.insert(slot.clone());
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_bound_slots_in_expr(var_map, left, out);
            collect_bound_slots_in_expr(var_map, right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => collect_bound_slots_in_expr(var_map, e, out),
        ExprKind::Index { target, index } => {
            collect_bound_slots_in_expr(var_map, target, out);
            collect_bound_slots_in_expr(var_map, index, out);
        }
        ExprKind::Call { callee, args } => {
            collect_bound_slots_in_expr(var_map, callee, out);
            for a in args {
                collect_bound_slots_in_expr(var_map, &a.value, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_bound_slots_in_expr(var_map, v, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_bound_slots_in_expr(var_map, base, out);
            for (_, v) in fields {
                collect_bound_slots_in_expr(var_map, v, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                collect_bound_slots_in_expr(var_map, e, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_bound_slots_in_expr(var_map, cond, out);
            collect_bound_slots_in_block(var_map, then_block, out);
            if let Some(eb) = else_branch {
                collect_bound_slots_in_expr(var_map, eb, out);
            }
        }
        ExprKind::ComptimeFor { binding, iter, body } => {
            collect_bound_slots_in_expr(var_map, iter, out);
            let mut inner = var_map.clone();
            inner.remove(binding);
            collect_bound_slots_in_block(&inner, body, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_bound_slots_in_expr(var_map, scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_bound_slots_in_expr(var_map, g, out);
                }
                collect_bound_slots_in_expr(var_map, &a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            collect_bound_slots_in_block(var_map, b, out)
        }
        ExprKind::Loop { invariants, body, .. } => {
            for inv in invariants {
                collect_bound_slots_in_expr(var_map, inv, out);
            }
            collect_bound_slots_in_block(var_map, body, out);
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner = var_map.clone();
            for p in params {
                inner.remove(&p.name);
            }
            collect_bound_slots_in_expr(&inner, body, out);
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            collect_bound_slots_in_expr(var_map, lo, out);
            collect_bound_slots_in_expr(var_map, hi, out);
            let mut inner = var_map.clone();
            inner.remove(var);
            collect_bound_slots_in_expr(&inner, body, out);
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteItems(_) => {}
    }
}

/// Returns `true` if `mf` contains any `MirInst::Unsupported` placeholder (incomplete lowering).
/// All downstream optimization passes that eliminate RC ops or reuse heap cells MUST bail out
/// conservatively when this returns `true`!
pub fn has_unsupported_inst(mf: &MirFunction) -> bool {
    mf.blocks
        .iter()
        .any(|bb| bb.insts.iter().any(|inst| matches!(inst, MirInst::Unsupported { .. })))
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
                        if callee.starts_with("__mir_")
                            || callee.starts_with("__print_")
                            || matches!(
                                callee.as_str(),
                                "int_to_f32"
                                    | "float_to_f32"
                                    | "parse_int"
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
    lower_program_core(program, &MirProofHints::default(), false)
}

/// Lowers a `Program` into Typed SSA/CFG MIR with optional proof hints and runs optimization passes
/// (Last-Use Move liveness, constant folding, DCE, FBIP drop-reuse pairing).
pub fn lower_program_to_ssa_mir(program: &Program, hints: &MirProofHints) -> MirProgram {
    lower_program_core(program, hints, true)
}

fn lower_program_core(program: &Program, hints: &MirProofHints, run_opts: bool) -> MirProgram {
    let mut aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut refined_aliases: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            if ta.type_params.is_empty() && ta.variadic_param.is_none() {
                aliases.insert(ta.name.clone(), ta.base.clone());
                if ta.predicate.is_some() {
                    refined_aliases.insert(ta.name.clone());
                }
            }
        }
    }
    let mut known_records: BTreeSet<String> = BTreeSet::new();
    let mut record_field_types: BTreeMap<(String, String), MirType> = BTreeMap::new();
    let mut record_field_int_specs: BTreeMap<(String, String), (u8, bool)> = BTreeMap::new();
    let mut const_values: BTreeMap<String, MirConst> = BTreeMap::new();
    let mut const_exprs: BTreeMap<String, Expr> = BTreeMap::new();
    let mut enum_variants: BTreeMap<String, (String, usize)> = BTreeMap::new();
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
                if r.type_params.is_empty() {
                    known_records.insert(r.name.clone());
                    for fl in &r.fields {
                        let mty = resolve_mir_type(&fl.ty, &aliases);
                        record_field_types.insert((r.name.clone(), fl.name.clone()), mty);
                        if let Some(spec) =
                            resolve_int_cast_spec(&fl.ty, &aliases, &refined_aliases)
                        {
                            record_field_int_specs
                                .insert((r.name.clone(), fl.name.clone()), spec);
                        }
                    }
                }
            }
            Item::Enum(en) => {
                known_type_names.insert(en.name.clone());
                for v in &en.variants {
                    let arity = v.fields.len();
                    enum_variants.insert(v.name.clone(), (en.name.clone(), arity));
                    enum_variants
                        .insert(format!("{}.{}", en.name, v.name), (en.name.clone(), arity));
                }
            }
            Item::Const(c) => {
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
                    _ => None,
                };
                if let Some(val) = cv {
                    const_values.insert(c.name.clone(), val);
                } else {
                    const_exprs.insert(c.name.clone(), c.value.clone());
                }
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
    let mut fn_ret_int_specs: BTreeMap<String, (u8, bool)> = BTreeMap::new();
    let mut fn_ret_records: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_ret_ast: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut from_impls: BTreeMap<(String, String), String> = BTreeMap::new();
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
                    Some(resolve_mir_type(&f.params[fixed_n].ty, &aliases))
                } else {
                    None
                };
                let mir_name = if is_ov {
                    let sig = overload_sig_key(&f.params, &f.type_params, &full_type_aliases);
                    let m = mangled_overload_name(&f.name, &sig);
                    let ptys: Vec<MirType> = f.params[..fixed_n]
                        .iter()
                        .map(|p| resolve_mir_type(&p.ty, &aliases))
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
                    .map(|t| resolve_mir_type(t, &aliases))
                    .unwrap_or(MirType::Unit);
                fn_ret_types.insert(mir_name.clone(), rt);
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
                    if let Some(spec) = resolve_int_cast_spec(ret_ast, &aliases, &refined_aliases) {
                        fn_ret_int_specs.insert(mir_name.clone(), spec);
                    }
                    if let Some(rn) = resolve_record_name_ty(ret_ast, &aliases, &known_records) {
                        fn_ret_records.insert(mir_name.clone(), rn);
                    }
                }
            }
            Item::Impl(imp) => {
                let tname = imp.target_ty.display_name();
                for m in &imp.methods {
                    let base_qname = format!("{}.{}", tname, m.name);
                    let qname = if method_name_counts.get(&base_qname).copied().unwrap_or(0) > 1 {
                        let sig = overload_sig_key(&m.params, &m.type_params, &full_type_aliases);
                        mangled_overload_name(&base_qname, &sig)
                    } else {
                        base_qname
                    };
                    if let Some(TypeExpr::Named { name: iname, args: iargs, .. }) = &imp.interface {
                        if iname == "From" && m.name == "from" {
                            if let Some(src_ty) = iargs.first() {
                                from_impls.insert((tname.clone(), src_ty.display_name()), qname.clone());
                            }
                        }
                    }
                    let rt = m
                        .ret_ty
                        .as_ref()
                        .map(|t| resolve_mir_type(t, &aliases))
                        .unwrap_or(MirType::Unit);
                    fn_ret_types.insert(qname.clone(), rt);
                    if let Some(ret_ast) = &m.ret_ty {
                        let eff_ret_ast = if ret_ast.display_name() == "Self" {
                            imp.target_ty.clone()
                        } else {
                            ret_ast.clone()
                        };
                        fn_ret_ast.insert(qname.clone(), eff_ret_ast);
                        if let Some(spec) =
                            resolve_int_cast_spec(ret_ast, &aliases, &refined_aliases)
                        {
                            fn_ret_int_specs.insert(qname.clone(), spec);
                        }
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
                if !f.is_ghost && f.type_params.is_empty() {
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
                    if !m.is_ghost && m.type_params.is_empty() {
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
            &refined_aliases,
            &known_records,
            &record_field_types,
            &record_field_int_specs,
            &fn_ret_types,
            &fn_ret_int_specs,
            &fn_ret_records,
            &fn_overloads,
            &fn_variadic,
            &const_values,
            &const_exprs,
            &enum_variants,
            &known_type_names,
            &inout_self_methods,
            &fn_inout_params,
            &from_impls,
            &fn_ret_ast,
            self_record_ty.clone(),
            cur_ret_ast,
        );
        let mut param_types = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let eff_ty = p.effective_type();
            let pty = resolve_mir_type(&eff_ty, &aliases);
            param_types.push(pty);
            let slot = lowerer.alloc_local_slot(&p.name, pty);
            if !p.is_variadic {
                if let Some(spec) = resolve_int_cast_spec(&p.ty, &aliases, &refined_aliases) {
                    lowerer.local_int_specs.insert(slot.clone(), spec);
                }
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
            .map(|t| resolve_mir_type(t, &aliases))
            .unwrap_or(MirType::Unit);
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
        let (pruned_blocks, pruned_loops) =
            prune_unreachable_blocks(lowerer.blocks, lowerer.loops);
        let mut mf = MirFunction {
            name: full_name.clone(),
            params: f
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.display_name()))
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
            ret_ty: f
                .ret_ty
                .as_ref()
                .map(|t| t.display_name())
                .unwrap_or_else(|| "Unit".into()),
            ret_mir_ty,
            is_arena: hints.arena_verified_fns.contains(&full_name),
            is_fip: hints.fip_verified_fns.contains(&full_name),
            is_no_heap_alloc: f.attrs.iter().any(|a| a.name == "mem.no_heap"),
            is_checkfree: f.attrs.iter().any(|a| a.name == "verify.checkfree"),
            blocks: pruned_blocks,
            loops: pruned_loops,
            val_types: lowerer.val_types,
            local_types: lowerer.local_types,
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: lowerer.stack_promoted,
            fbip_reuse_pairs: BTreeMap::new(),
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
    MirProgram { functions }
}

/// Backward liveness & Last-Use Move pass over SSA basic blocks.
/// Conservatively bails out if `mf` contains any `MirInst::Unsupported` (incomplete MIR).
pub fn run_last_use_move_pass(
    mf: &mut MirFunction,
    non_movable: &BTreeSet<String>,
    dup_nodes: &BTreeSet<NodeId>,
) {
    let n = mf.blocks.len();
    if n == 0 || has_unsupported_inst(mf) {
        mf.last_use_move_nodes.clear();
        return;
    }
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut gen_sets: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut kill_sets: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    for (bi, bb) in mf.blocks.iter().enumerate() {
        for (target, _) in verify::terminator_edges(&bb.term) {
            succs[bi].push(target.0 as usize);
        }
        let mut killed = BTreeSet::new();
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. } => {
                    if !killed.contains(name) {
                        gen_sets[bi].insert(name.clone());
                    }
                }
                MirInst::StoreIndex { target, .. } => {
                    if !killed.contains(target) {
                        gen_sets[bi].insert(target.clone());
                    }
                }
                MirInst::StoreLocal { name, .. } => {
                    killed.insert(name.clone());
                }
                _ => {}
            }
        }
        kill_sets[bi] = killed;
    }

    let mut live_in: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut live_out: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..n).rev() {
            let mut out = BTreeSet::new();
            for &s in &succs[bi] {
                if s < n {
                    out.extend(live_in[s].iter().cloned());
                }
            }
            let mut inn = gen_sets[bi].clone();
            for v in &out {
                if !kill_sets[bi].contains(v) {
                    inn.insert(v.clone());
                }
            }
            if out != live_out[bi] || inn != live_in[bi] {
                live_out[bi] = out;
                live_in[bi] = inn;
                changed = true;
            }
        }
    }

    let mut last_use_nodes = BTreeSet::new();
    for (bi, bb) in mf.blocks.iter_mut().enumerate() {
        let mut live = live_out[bi].clone();
        for inst in bb.insts.iter_mut().rev() {
            match inst {
                MirInst::StoreLocal { name, .. } => {
                    live.remove(name);
                }
                MirInst::StoreIndex { target, .. } => {
                    live.insert(target.clone());
                }
                MirInst::LoadLocal { name, is_last_use_move, node_id, .. } => {
                    if !live.contains(name)
                        && node_id.is_valid()
                        && !non_movable.contains(name)
                        && !dup_nodes.contains(node_id)
                    {
                        *is_last_use_move = true;
                        last_use_nodes.insert(*node_id);
                    }
                    live.insert(name.clone());
                }
                _ => {}
            }
        }
    }
    mf.last_use_move_nodes = last_use_nodes;
}

/// SSA Constant Folding pass: folds pure integer arithmetic/comparison `BinOp`s on constant operands.
pub fn run_const_fold_pass(mf: &mut MirFunction) {
    let mut const_ints: BTreeMap<MirVal, i64> = BTreeMap::new();
    let mut folded = 0usize;
    for bb in &mut mf.blocks {
        for inst in &mut bb.insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    const_ints.insert(*dst, *val);
                }
                MirInst::BinOp { dst, op, lhs, rhs, .. } => {
                    if let (Some(&a), Some(&b)) = (const_ints.get(lhs), const_ints.get(rhs)) {
                        let dst_v = *dst;
                        let folded_inst = match op.as_str() {
                            "Add" | "+" => a.checked_add(b).map(|v| MirInst::ConstInt { dst: dst_v, val: v }),
                            "Sub" | "-" => a.checked_sub(b).map(|v| MirInst::ConstInt { dst: dst_v, val: v }),
                            "Mul" | "*" => a.checked_mul(b).map(|v| MirInst::ConstInt { dst: dst_v, val: v }),
                            "Div" | "/" if b != 0 => a.checked_div(b).map(|v| MirInst::ConstInt { dst: dst_v, val: v }),
                            "Mod" | "%" if b != 0 => a.checked_rem(b).map(|v| MirInst::ConstInt { dst: dst_v, val: v }),
                            "Eq" | "==" => Some(MirInst::ConstBool { dst: dst_v, val: a == b }),
                            "Ne" | "!=" => Some(MirInst::ConstBool { dst: dst_v, val: a != b }),
                            "Lt" | "<" => Some(MirInst::ConstBool { dst: dst_v, val: a < b }),
                            "Le" | "<=" => Some(MirInst::ConstBool { dst: dst_v, val: a <= b }),
                            "Gt" | ">" => Some(MirInst::ConstBool { dst: dst_v, val: a > b }),
                            "Ge" | ">=" => Some(MirInst::ConstBool { dst: dst_v, val: a >= b }),
                            _ => None,
                        };
                        if let Some(new_inst) = folded_inst {
                            if let MirInst::ConstInt { val, .. } = new_inst {
                                const_ints.insert(dst_v, val);
                            }
                            *inst = new_inst;
                            folded += 1;
                        }
                    }
                }
                MirInst::CastInt { dst, operand, bits, signed } => {
                    if let Some(&a) = const_ints.get(operand) {
                        if let Ok(v) = eval_cast_int(a, *bits, *signed) {
                            let dst_v = *dst;
                            const_ints.insert(dst_v, v);
                            *inst = MirInst::ConstInt { dst: dst_v, val: v };
                            folded += 1;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    mf.folded_constants = folded;
}

/// SSA Dead Code Elimination pass: removes unused pure `Const*` / `UnaryOp` / `BinOp` / `FieldLoad` instructions.
pub fn run_dce_pass(mf: &mut MirFunction) {
    let mut removed = 0usize;
    loop {
        let mut used: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &mf.blocks {
            for inst in &bb.insts {
                for u in verify::inst_uses(inst) {
                    used.insert(u);
                }
            }
            match &bb.term {
                MirTerminator::Jump { args, .. } => {
                    for a in args {
                        used.insert(*a);
                    }
                }
                MirTerminator::Branch { cond, then_args, else_args, .. } => {
                    used.insert(*cond);
                    for a in then_args.iter().chain(else_args.iter()) {
                        used.insert(*a);
                    }
                }
                MirTerminator::Return(Some(v)) => {
                    used.insert(*v);
                }
                _ => {}
            }
        }
        let mut pass_removed = 0usize;
        for bb in &mut mf.blocks {
            let before = bb.insts.len();
            bb.insts.retain(|inst| match inst {
                MirInst::ConstInt { dst, .. }
                | MirInst::ConstFloat { dst, .. }
                | MirInst::ConstBool { dst, .. }
                | MirInst::ConstText { dst, .. }
                | MirInst::ConstUnit { dst }
                | MirInst::UnaryOp { dst, .. }
                | MirInst::BinOp { dst, .. }
                | MirInst::CastInt { dst, .. }
                | MirInst::FieldLoad { dst, .. }
                | MirInst::FieldStore { dst, .. } => used.contains(dst),
                _ => true,
            });
            pass_removed += before - bb.insts.len();
        }
        removed += pass_removed;
        if pass_removed == 0 {
            break;
        }
    }
    mf.dce_removed = removed;
}

/// FBIP (Functional But In-Place) Drop-Reuse Pairing pass.
/// Conservatively bails out if `mf` contains any `MirInst::Unsupported` (incomplete MIR).
pub fn run_fbip_reuse_pass(mf: &mut MirFunction) {
    if has_unsupported_inst(mf) {
        mf.fbip_reuse_pairs.clear();
        return;
    }
    let mut local_record_ty: BTreeMap<String, String> = BTreeMap::new();
    for (pname, pty) in &mf.params {
        local_record_ty.insert(pname.clone(), pty.clone());
    }
    let mut val_record_ty: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &mf.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, record, .. } => {
                    val_record_ty.insert(*dst, record.clone());
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    if let Some(rt) = local_record_ty.get(name) {
                        val_record_ty.insert(*dst, rt.clone());
                    }
                }
                MirInst::FieldStore { dst, target, .. } => {
                    if let Some(rt) = val_record_ty.get(target).cloned() {
                        val_record_ty.insert(*dst, rt);
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    if let Some(rt) = val_record_ty.get(val) {
                        local_record_ty.insert(name.clone(), rt.clone());
                    }
                }
                _ => {}
            }
        }
    }
    let mut pairs = BTreeMap::new();
    for (bi, bb) in mf.blocks.iter_mut().enumerate() {
        let mut free_by_record: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (ii, inst) in bb.insts.iter_mut().enumerate() {
            match inst {
                MirInst::LoadLocal { name, is_last_use_move: true, .. } => {
                    if let Some(rty) = local_record_ty.get(name) {
                        let q = free_by_record.entry(rty.clone()).or_default();
                        if !q.contains(name) {
                            q.push(name.clone());
                        }
                    }
                }
                MirInst::AllocRecord { record, stack_promoted: false, reuse_from, .. } => {
                    if let Some(q) = free_by_record.get_mut(record) {
                        if let Some(donor) = q.pop() {
                            *reuse_from = Some(donor.clone());
                            pairs.insert((bi, ii), donor);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    mf.fbip_reuse_pairs = pairs;
}

fn fmt_edge_args(args: &[MirVal]) -> String {
    if args.is_empty() {
        String::new()
    } else {
        let s: Vec<String> = args.iter().map(|a| format!("%{}", a.0)).collect();
        format!("({})", s.join(", "))
    }
}

/// Formats a `MirProgram` into human-readable MLIR-style block-argument SSA CFG text.
pub fn format_mir(mir: &MirProgram) -> String {
    let mut out = String::from("; Taut Unified Typed SSA/CFG MIR (taut-mir)\n\n");
    for f in &mir.functions {
        let mut tags = Vec::new();
        if f.is_arena { tags.push("@mem.arena"); }
        if f.is_fip { tags.push("@mem.fip"); }
        if f.is_no_heap_alloc { tags.push("@mem.no_heap"); }
        if f.is_checkfree { tags.push("@verify.checkfree"); }
        let tag_str = if tags.is_empty() { String::new() } else { format!(" [{}]", tags.join(", ")) };
        let ps: Vec<String> = f.params.iter().map(|(n, t)| format!("{}: {}", n, t)).collect();
        out.push_str(&format!(
            "fn {}({}) -> {}{} ; last_use_moves={} stack_promoted={}\n",
            f.name,
            ps.join(", "),
            f.ret_ty,
            tag_str,
            f.last_use_move_nodes.len(),
            f.stack_promoted_locals.len()
        ));
        for bb in &f.blocks {
            let bp_str = if bb.params.is_empty() {
                String::new()
            } else {
                let ps: Vec<String> = bb
                    .params
                    .iter()
                    .map(|p| format!("%{}: {}", p.val.0, p.ty.display_str()))
                    .collect();
                format!("({})", ps.join(", "))
            };
            out.push_str(&format!("  bb{}{} ({}):\n", bb.id.0, bp_str, bb.label));
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, val } => out.push_str(&format!("    %{} = const.i64 {}\n", dst.0, val)),
                    MirInst::ConstFloat { dst, val } => out.push_str(&format!("    %{} = const.f64 {}\n", dst.0, val)),
                    MirInst::ConstBool { dst, val } => out.push_str(&format!("    %{} = const.bool {}\n", dst.0, val)),
                    MirInst::ConstText { dst, val } => out.push_str(&format!("    %{} = const.text {:?}\n", dst.0, val)),
                    MirInst::ConstUnit { dst } => out.push_str(&format!("    %{} = const.unit\n", dst.0)),
                    MirInst::LoadLocal { dst, name, is_last_use_move, .. } => {
                        let op = if *is_last_use_move { "move.local" } else { "load.local" };
                        out.push_str(&format!("    %{} = {} ${}\n", dst.0, op, name));
                    }
                    MirInst::StoreLocal { name, val } => out.push_str(&format!("    store.local ${} = %{}\n", name, val.0)),
                    MirInst::UnaryOp { dst, op, operand, .. } => {
                        out.push_str(&format!("    %{} = unary.{} %{}\n", dst.0, op, operand.0));
                    }
                    MirInst::BinOp { dst, op, lhs, rhs, proved_no_overflow, .. } => {
                        let fl = if *proved_no_overflow { " nsw" } else { "" };
                        out.push_str(&format!("    %{} = binop.{}{} %{}, %{}\n", dst.0, op, fl, lhs.0, rhs.0));
                    }
                    MirInst::LoadIndex { dst, target, index, proved_in_bounds } => {
                        let fl = if *proved_in_bounds { " unchecked" } else { " checked" };
                        out.push_str(&format!("    %{} = idx.load{} %{}[%{}]\n", dst.0, fl, target.0, index.0));
                    }
                    MirInst::StoreIndex { target, index, val, proved_in_bounds } => {
                        let fl = if *proved_in_bounds { " unchecked" } else { " checked" };
                        out.push_str(&format!("    idx.store{} ${}[%{}] = %{}\n", fl, target, index.0, val.0));
                    }
                    MirInst::CastInt { dst, operand, bits, signed } => {
                        let pfx = if *signed { "i" } else { "u" };
                        out.push_str(&format!("    %{} = cast.{}{} %{}\n", dst.0, pfx, bits, operand.0));
                    }
                    MirInst::AllocRecord { dst, record, fields, stack_promoted, reuse_from } => {
                        let loc = if *stack_promoted {
                            "stack.alloca".to_string()
                        } else if let Some(donor) = reuse_from {
                            format!("reuse.rc(${})", donor)
                        } else {
                            "heap.rc".to_string()
                        };
                        let fs: Vec<String> = fields.iter().map(|(k, v)| format!("{}=%{}", k, v.0)).collect();
                        out.push_str(&format!("    %{} = alloc.{} {} {{ {} }}\n", dst.0, loc, record, fs.join(", ")));
                    }
                    MirInst::AllocEnum { dst, enum_name, variant, fields } => {
                        let fs: Vec<String> = fields.iter().map(|v| format!("%{}", v.0)).collect();
                        out.push_str(&format!("    %{} = enum.{}.{}({})\n", dst.0, enum_name, variant, fs.join(", ")));
                    }
                    MirInst::EnumTagEq { dst, target, variant } => {
                        out.push_str(&format!("    %{} = enum.is_tag %{} == {}\n", dst.0, target.0, variant));
                    }
                    MirInst::EnumFieldLoad { dst, target, index, .. } => {
                        out.push_str(&format!("    %{} = enum.field %{}.{}\n", dst.0, target.0, index));
                    }
                    MirInst::AllocTuple { dst, elems } => {
                        let es: Vec<String> = elems.iter().map(|v| format!("%{}", v.0)).collect();
                        out.push_str(&format!("    %{} = tuple ({})\n", dst.0, es.join(", ")));
                    }
                    MirInst::TupleLoad { dst, target, index, .. } => {
                        out.push_str(&format!("    %{} = tuple.get %{}.{}\n", dst.0, target.0, index));
                    }
                    MirInst::AllocList { dst, elems } => {
                        let es: Vec<String> = elems.iter().map(|v| format!("%{}", v.0)).collect();
                        out.push_str(&format!("    %{} = list [{}]\n", dst.0, es.join(", ")));
                    }
                    MirInst::FieldLoad { dst, target, field, .. } => out.push_str(&format!("    %{} = field %{}.{}\n", dst.0, target.0, field)),
                    MirInst::FieldStore { dst, target, field, val } => out.push_str(&format!("    %{} = field.set %{}.{} = %{}\n", dst.0, target.0, field, val.0)),
                    MirInst::Call { dst, callee, args, .. } => {
                        let av: Vec<String> = args.iter().map(|a| format!("%{}", a.0)).collect();
                        out.push_str(&format!("    %{} = call {}({})\n", dst.0, callee, av.join(", ")));
                    }
                    MirInst::MethodCall { dst, receiver, method, args, .. } => {
                        let av: Vec<String> = args.iter().map(|a| format!("%{}", a.0)).collect();
                        out.push_str(&format!("    %{} = mcall %{}.{}({})\n", dst.0, receiver.0, method, av.join(", ")));
                    }
                    MirInst::RcMove { var, .. } => out.push_str(&format!("    rc.move ${}\n", var)),
                    MirInst::Unsupported { dst, reason } => out.push_str(&format!("    %{} = unsupported {:?}\n", dst.0, reason)),
                }
            }
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    out.push_str(&format!("    br bb{}{}\n", target.0, fmt_edge_args(args)));
                }
                MirTerminator::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                    out.push_str(&format!(
                        "    br_if %{}, bb{}{}, bb{}{}\n",
                        cond.0,
                        then_bb.0,
                        fmt_edge_args(then_args),
                        else_bb.0,
                        fmt_edge_args(else_args)
                    ));
                }
                MirTerminator::Return(Some(v)) => out.push_str(&format!("    ret %{}\n", v.0)),
                MirTerminator::Return(None) => out.push_str("    ret void\n"),
                MirTerminator::Unreachable => out.push_str("    unreachable\n"),
            }
        }
        out.push('\n');
    }
    out
}

/// Extracts per-function Last-Use Move `NodeId` map for downstream backends.
pub fn collect_last_use_move_nodes(mir: &MirProgram) -> BTreeMap<String, BTreeSet<NodeId>> {
    mir.functions
        .iter()
        .map(|f| (f.name.clone(), f.last_use_move_nodes.clone()))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mir_if_block_args_short_circuit_and_early_return_verify_and_eval() {
        let src = r#"
pub fn choose(flag Bool) Int {
    if flag { 10 } else { 20 }
}

pub fn single_ret(flag Bool) Int {
    let v = if flag { return 100 } else { 25 }
    v + 1
}

pub fn both_ret(flag Bool) Int {
    if flag { return 10 } else { return 20 }
}

pub fn short_circuit_and(flag Bool) Int {
    var x = 1
    let ok = flag && { x = 7; true }
    if ok { x * 10 + 1 } else { x * 10 }
}

pub fn short_circuit_or_ret(flag Bool) Int {
    var x = 2
    let ok = flag || { x = 9; return 55; false }
    if ok { x } else { -1 }
}

pub fn let_early_ret() Int {
    let a = { return 5; 1 }
    a + 1
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_mir(&prog);
        verify_mir_program(&mir).expect("lowered MIR must pass static verifier");
        let txt = format_mir(&mir);
        assert!(txt.contains("if_merge"), "expected block-param merge in:\n{}", txt);

        assert_eq!(eval_mir_fn(&mir, "choose", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "choose", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(20));
        assert_eq!(eval_mir_fn(&mir, "single_ret", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(100));
        assert_eq!(eval_mir_fn(&mir, "single_ret", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(26));
        assert_eq!(eval_mir_fn(&mir, "both_ret", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "both_ret", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(20));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_and", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_and", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(71));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_or_ret", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(2));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_or_ret", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(55));
        assert_eq!(eval_mir_fn(&mir, "let_early_ret", &[]).unwrap(), MirValue::Int(5));
    }

    #[test]
    fn mir_verifier_rejects_block_param_type_mismatch_and_non_dominated_branch_use() {
        // 1. Edge passes Bool to Int block parameter -> must be rejected!
        let bad_type_fn = MirFunction {
            name: "bad_edge_ty".into(),
            params: vec![("flag".into(), "Bool".into())],
            param_types: vec![MirType::Bool],
            inout_params: Vec::new(),
            call_inout_writebacks: BTreeMap::new(),
            ret_ty: "Int".into(),
            ret_mir_ty: MirType::Int,
            is_arena: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_checkfree: false,
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    label: "entry".into(),
                    params: vec![],
                    insts: vec![MirInst::LoadLocal {
                        dst: MirVal(0),
                        name: "flag".into(),
                        ty: MirType::Bool,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    }],
                    term: MirTerminator::Branch {
                        cond: MirVal(0),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    label: "then".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstInt { dst: MirVal(1), val: 10 }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![MirVal(1)] },
                },
                BasicBlock {
                    id: BlockId(2),
                    label: "else".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstBool { dst: MirVal(2), val: false }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![MirVal(2)] },
                },
                BasicBlock {
                    id: BlockId(3),
                    label: "merge".into(),
                    params: vec![BlockParam { val: MirVal(3), ty: MirType::Int }],
                    insts: vec![],
                    term: MirTerminator::Return(Some(MirVal(3))),
                },
            ],
            loops: Vec::new(),
            val_types: BTreeMap::new(),
            local_types: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            folded_constants: 0,
            dce_removed: 0,
        };
        let err1 = verify_mir_fn(&bad_type_fn).expect_err("expected type mismatch rejection");
        assert!(
            err1.iter().any(|e| e.message.contains("mismatches block param")),
            "unexpected error: {:?}",
            err1
        );

        // 2. Value %1 defined ONLY in `then` (bb1) is used directly in `merge` (bb3) -> must be rejected!
        let bad_dom_fn = MirFunction {
            name: "bad_dominance".into(),
            params: vec![("flag".into(), "Bool".into())],
            param_types: vec![MirType::Bool],
            inout_params: Vec::new(),
            call_inout_writebacks: BTreeMap::new(),
            ret_ty: "Int".into(),
            ret_mir_ty: MirType::Int,
            is_arena: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_checkfree: false,
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    label: "entry".into(),
                    params: vec![],
                    insts: vec![MirInst::LoadLocal {
                        dst: MirVal(0),
                        name: "flag".into(),
                        ty: MirType::Bool,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    }],
                    term: MirTerminator::Branch {
                        cond: MirVal(0),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    label: "then".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstInt { dst: MirVal(1), val: 10 }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![] },
                },
                BasicBlock {
                    id: BlockId(2),
                    label: "else".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstInt { dst: MirVal(2), val: 20 }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![] },
                },
                BasicBlock {
                    id: BlockId(3),
                    label: "merge".into(),
                    params: vec![],
                    insts: vec![],
                    // Buggy: directly returns %1 from bb1 without passing through a block param!
                    term: MirTerminator::Return(Some(MirVal(1))),
                },
            ],
            loops: Vec::new(),
            val_types: BTreeMap::new(),
            local_types: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            folded_constants: 0,
            dce_removed: 0,
        };
        let err2 = verify_mir_fn(&bad_dom_fn).expect_err("expected dominance rejection");
        assert!(
            err2.iter().any(|e| e.message.contains("does not dominate")),
            "unexpected error: {:?}",
            err2
        );
    }

    #[test]
    fn mir_constant_folding_dce_and_fbip_drop_reuse() {
        let src = r#"
pub record Node {
    v Int
}

pub fn transform_node(n Node) Node {
    let k = 10 + 20 * 3
    let dead = 999 + 1
    let nv = n.v + k
    Node { v = nv }
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("optimized MIR must pass static verifier");
        let f = &mir.functions[0];
        assert!(f.folded_constants >= 2, "expected const folding of 20*3 and 10+60, got {}", f.folded_constants);
        assert!(f.dce_removed >= 1, "expected DCE to drop dead constants, got {}", f.dce_removed);
        assert!(!f.fbip_reuse_pairs.is_empty(), "expected FBIP drop-reuse pairing for Node");
        let txt = format_mir(&mir);
        assert!(txt.contains("reuse.rc($n)"), "expected reuse.rc($n) in MIR:\n{}", txt);
    }

    #[test]
    fn mir_unsupported_and_shadowed_match_arm_liveness_safety() {
        // Paired test covering BOTH:
        // 1. Lowered scalar `match`: `let y = b` MUST NOT be marked `move.local $b$0` because
        //    backward liveness sees `LoadLocal($b$0)` in arm `0 => b.v + y.v`!
        // 2. Non-scalar enum `match`: MUST emit `Unsupported` and clear ALL move/reuse hints.
        let src = r#"
pub record Box {
    v Int
}

pub enum Tag {
    A
    B
}

pub fn shadowed_rc_with_scalar_match(flag Int) Int {
    let b = Box { v = 10 }
    {
        let b = Box { v = 20 }
        let y = b
        match flag {
            0 => b.v + y.v
            _ => y.v
        }
    }
}

pub fn shadowed_rc_with_enum_match(t Tag) Int {
    let b = Box { v = 10 }
    {
        let b = Box { v = 20 }
        let y = b
        match t {
            A => b.v + y.v
            B => y.v
        }
    }
}

pub fn shadowed_rc_with_unsafe(flag Int) Int {
    let b = Box { v = 10 }
    {
        let b = Box { v = 20 }
        let y = b
        let z = unsafe { flag + 1 }
        b.v + y.v + z
    }
}

pub fn shadowed_without_match(a Int) Int {
    let x = a
    {
        let x = a + 1
        let y = x
        y
    }
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("lowered MIR must pass static IR verifier");
        let txt = format_mir(&mir);

        // 1. Lowered scalar match: no Unsupported, AND the `let y = b` load in bb0 is NOT a move!
        let f_sc = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_rc_with_scalar_match")
            .unwrap();
        assert!(!has_unsupported_inst(f_sc));
        let bb0_moves_b0 = f_sc.blocks[0].insts.iter().any(|inst| {
            matches!(
                inst,
                MirInst::LoadLocal {
                    name,
                    is_last_use_move: true,
                    ..
                } if name == "b$0"
            )
        });
        assert!(
            !bb0_moves_b0,
            "let y = b MUST NOT move b$0 when arm 0 reads b.v:\n{}",
            txt
        );

        // 2. Exhaustive user enum match: lowered cleanly WITHOUT Unsupported, AND `let y = b` MUST NOT move `b$0`!
        let f_enum = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_rc_with_enum_match")
            .unwrap();
        assert!(
            !has_unsupported_inst(f_enum),
            "exhaustive Tag enum match should lower without Unsupported:\n{}",
            txt
        );
        let enum_bb0_moves_b0 = f_enum.blocks[0].insts.iter().any(|inst| {
            matches!(
                inst,
                MirInst::LoadLocal {
                    name,
                    is_last_use_move: true,
                    ..
                } if name == "b$0"
            )
        });
        assert!(
            !enum_bb0_moves_b0,
            "let y = b MUST NOT move b$0 when enum arm A reads b.v:\n{}",
            txt
        );

        // 2b. Unlowered `unsafe` block: Unsupported + Fail-Closed empty move/reuse hints!
        let f_uns = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_rc_with_unsafe")
            .unwrap();
        assert!(has_unsupported_inst(f_uns));
        assert!(
            f_uns.last_use_move_nodes.is_empty() && f_uns.fbip_reuse_pairs.is_empty(),
            "shadowed_rc_with_unsafe must NOT mark move/reuse when MIR contains Unsupported:\n{}",
            txt
        );

        // 3. Positive control: identical shadowed binding without match still moves `x$0`.
        let f_ok = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_without_match")
            .unwrap();
        assert!(!has_unsupported_inst(f_ok));
        assert!(
            !f_ok.last_use_move_nodes.is_empty(),
            "shadowed_without_match should still get last-use move:\n{}",
            txt
        );
    }

    #[test]
    fn mir_lowers_defer_lifo_payload_enum_match_range_and_bool_casts_without_unsupported() {
        let src = r#"
pub enum Shape {
    Unit
    Circle(Int)
    Rect(Int, Int)
}

pub fn area(s Shape) Int {
    match s {
        Unit => 0
        Circle(r) => r * r * 3
        Rect(w, h) => w * h
    }
}

pub fn defer_lifo_and_early_return(early Bool) Int {
    var log = 0
    {
        defer { log = log * 10 + 1 }
        defer { log = log * 10 + 2 }
        if early {
            return log
        }
        log = 9
    }
    log
}

pub fn defer_loop_break() Int {
    var acc = 0
    var i = 0
    while i < 5 {
        defer { acc += 10 }
        if i == 2 {
            break
        }
        acc += 1
        i += 1
    }
    acc
}

pub fn casts_and_range() Int {
    let r = 3..9
    let b1 = (true as Int) + (false as Int)
    let b2 = if (42 as Bool) && !(0 as Bool) { 10 } else { 0 }
    r.start + r.end + b1 + b2
}

pub fn main() Int {
    let a = area(Unit) + area(Circle(2)) + area(Rect(4, 5))
    let d_norm = defer_lifo_and_early_return(false)
    let d_brk = defer_loop_break()
    let cr = casts_and_range()
    a * 10000 + d_norm * 10 + d_brk + cr
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("MIR with defer, payload enum match, range, bool casts must verify");
        for f in &mir.functions {
            assert!(
                !has_unsupported_inst(f),
                "unexpected MirInst::Unsupported in {}:\n{}",
                f.name,
                format_mir(&mir)
            );
        }
        // a = 0 + 12 + 20 = 32
        // d_norm: log=9, then defer2 (92), then defer1 (921) => 921
        // d_brk: i=0 (+1, defer +10 => 11), i=1 (+1, defer +10 => 22), i=2 (break runs defer +10 => 32) => 32
        // cr: 3 + 9 + 1 + 10 = 23
        // total = 32*10000 + 921*10 + 32 + 23 = 329265
        let val = eval_mir_fn(&mir, "main", &[]).expect("MIR eval must succeed");
        assert_eq!(val, MirValue::Int(329265));
        // Also check early return returns value evaluated BEFORE defer runs (standard Go/Zig/Taut semantics: 0)
        let early_val = eval_mir_fn(&mir, "defer_lifo_and_early_return", &[MirValue::Bool(true)])
            .expect("MIR eval early return");
        assert_eq!(early_val, MirValue::Int(0));
    }

    #[test]
    fn last_use_move_nodes_disambiguate_identical_span_offsets() {
        // Two reads of `x` that share the exact same byte offset `span.start` (as occurs after
        // macro/comptime expansion or multi-file splicing) MUST be tracked by distinct `NodeId`s:
        // the first read (`x` in `let y = x`) is NOT a last-use move, while the second read
        // (`x` in tail `y + x`) IS a last-use move, and their `NodeId`s cannot collide!
        let src = r#"
pub fn two_reads_same_span(x Int) Int {
    let y = x
    y + x
}
"#;
        let mut prog = taut_syntax::parse(src).unwrap();
        // Force both `Ident("x")` nodes to have the exact same `span.start = 42` while keeping
        // distinct `NodeId`s assigned by `assign_node_ids`.
        if let Item::Fn(f) = &mut prog.items[0] {
            if let Stmt::Let { value, .. } = &mut f.body.stmts[0] {
                value.span.start = 42;
            }
            if let Some(tail) = &mut f.body.tail {
                if let ExprKind::Binary { right, .. } = &mut tail.kind {
                    right.span.start = 42;
                }
            }
        }
        let mut x_ids = Vec::new();
        if let Item::Fn(f) = &prog.items[0] {
            if let Stmt::Let { value, .. } = &f.body.stmts[0] {
                x_ids.push(value.id);
            }
            if let Some(tail) = &f.body.tail {
                if let ExprKind::Binary { right, .. } = &tail.kind {
                    x_ids.push(right.id);
                }
            }
        }
        assert_eq!(x_ids.len(), 2);
        assert_ne!(x_ids[0], x_ids[1]);
        assert!(x_ids[0].is_valid() && x_ids[1].is_valid());

        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        let mf = &mir.functions[0];
        assert!(
            !mf.last_use_move_nodes.contains(&x_ids[0]),
            "first read of `x` must NOT be marked last-use move even when sharing span.start with the last read"
        );
        assert!(
            mf.last_use_move_nodes.contains(&x_ids[1]),
            "last read of `x` MUST be marked last-use move by its unique NodeId"
        );
    }

    #[test]
    fn mir_milestone2_scalar_match_and_while_break_continue_eval() {
        let src = r#"
pub fn match_lit_or_guard(x Int) Int {
    match x {
        1 | 2 => 10
        n if n > 5 => n * 2
        n if n == 5 => { return 55 }
        n if { if n == 4 { return 44 }; false } => 888
        7 => 999
        _ => -1
    }
}

pub fn match_bool_exhaustive(b Bool) Int {
    match b {
        true => 11
        false => 22
    }
}

pub fn match_non_exhaustive(x Int) Int {
    match x {
        1 => 10
        2 => 20
    }
}

pub fn while_sum_continue_break(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        i = i + 1
        if i == 3 { continue }
        if i == 7 { break }
        acc = acc + i
    }
    acc
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_mir(&prog);
        verify_mir_program(&mir).expect("Milestone 2 MIR must pass static verifier");

        // Scalar match with literals, `|`, `Ident` binding, guard fallthrough, guard early return
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(1)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(2)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(7)]).unwrap(), MirValue::Int(14));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(5)]).unwrap(), MirValue::Int(55));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(4)]).unwrap(), MirValue::Int(44));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(3)]).unwrap(), MirValue::Int(-1));

        // Exhaustive Bool match has NO Unsupported instruction
        let f_bool = mir.functions.iter().find(|f| f.name == "match_bool_exhaustive").unwrap();
        assert!(!has_unsupported_inst(f_bool));
        assert_eq!(eval_mir_fn(&mir, "match_bool_exhaustive", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(11));
        assert_eq!(eval_mir_fn(&mir, "match_bool_exhaustive", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(22));

        // Non-exhaustive Int match evaluates matched arms and errors on fallthrough
        let f_ne = mir.functions.iter().find(|f| f.name == "match_non_exhaustive").unwrap();
        assert!(has_unsupported_inst(f_ne));
        assert_eq!(eval_mir_fn(&mir, "match_non_exhaustive", &[MirValue::Int(1)]).unwrap(), MirValue::Int(10));
        assert!(eval_mir_fn(&mir, "match_non_exhaustive", &[MirValue::Int(9)]).is_err());

        // While with continue & break: i=1,2,(skip 3),4,5,6,(break 7) => 1+2+4+5+6 = 18
        let f_wh = mir.functions.iter().find(|f| f.name == "while_sum_continue_break").unwrap();
        assert_eq!(f_wh.loops.len(), 1);
        assert!(f_wh.loops[0].has_break);
        assert!(f_wh.loops[0].has_continue);
        assert!(!f_wh.loops[0].has_nested_loop);
        assert!(!f_wh.loops[0].cond_has_side_effect_or_exit);
        assert_eq!(eval_mir_fn(&mir, "while_sum_continue_break", &[MirValue::Int(10)]).unwrap(), MirValue::Int(18));
        assert_eq!(eval_mir_fn(&mir, "while_sum_continue_break", &[MirValue::Int(4)]).unwrap(), MirValue::Int(7));
        assert_eq!(eval_mir_fn(&mir, "while_sum_continue_break", &[MirValue::Int(0)]).unwrap(), MirValue::Int(0));
    }

    #[test]
    fn mir_milestone3_casts_records_field_store_and_value_semantics_eval() {
        let src = r#"
pub record Point {
    x Int
    y Int
}

pub fn cast_wrap_cases(v Int) Int {
    let u8v = (v as UInt8) as Int
    let i8v = (v as Int8) as Int
    let i16v = (v as Int16) as Int
    u8v * 100000 + i8v * 1000 + i16v
}

pub fn narrow_u8_add(a Int, b Int) Int {
    let x = a as UInt8
    let y = b as UInt8
    (x + y) as Int
}

pub fn record_value_semantics(x Int) Int {
    let a = Point { x = x, y = 20 }
    var b = a
    b.x = x + 100
    b.y += 5
    // `a` must be completely unaffected by mutating `b`!
    a.x * 1000 + b.x * 10 + (b.y - a.y)
}

pub fn record_branch_merge(flag Bool) Int {
    let p = if flag { Point { x = 3, y = 4 } } else { Point { x = 7, y = 8 } }
    p.x * 10 + p.y
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_mir(&prog);
        verify_mir_program(&mir).expect("Milestone 3 MIR must pass static verifier");
        for f in &mir.functions {
            assert!(!has_unsupported_inst(f), "unexpected Unsupported in {}", f.name);
        }

        // v = 256 -> u8=0, i8=0, i16=256 => 256
        assert_eq!(eval_mir_fn(&mir, "cast_wrap_cases", &[MirValue::Int(256)]).unwrap(), MirValue::Int(256));
        // v = -1 -> u8=255, i8=-1, i16=-1 => 25500000 - 1000 - 1 = 25498999
        assert_eq!(eval_mir_fn(&mir, "cast_wrap_cases", &[MirValue::Int(-1)]).unwrap(), MirValue::Int(25_498_999));
        // v = 128 -> u8=128, i8=-128, i16=128 => 12800000 - 128000 + 128 = 12672128
        assert_eq!(eval_mir_fn(&mir, "cast_wrap_cases", &[MirValue::Int(128)]).unwrap(), MirValue::Int(12_672_128));

        // narrow UInt8 addition wraps mod 256: (200 as UInt8) + (100 as UInt8) == 44
        assert_eq!(
            eval_mir_fn(&mir, "narrow_u8_add", &[MirValue::Int(200), MirValue::Int(100)]).unwrap(),
            MirValue::Int(44)
        );

        // record value semantics: a.x=2, b.x=102, b.y-a.y=5 => 2000 + 1020 + 5 = 3025
        assert_eq!(
            eval_mir_fn(&mir, "record_value_semantics", &[MirValue::Int(2)]).unwrap(),
            MirValue::Int(3025)
        );

        // record branch merge
        assert_eq!(eval_mir_fn(&mir, "record_branch_merge", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(34));
        assert_eq!(eval_mir_fn(&mir, "record_branch_merge", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(78));

        // Constant folding folds CastInt on constants cleanly too
        let opt_mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&opt_mir).expect("optimized Milestone 3 MIR must pass static verifier");
    }
}
