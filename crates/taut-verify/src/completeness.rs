//! Exhaustive Compiler-Enforced Capability & Completeness Auditor.
//!
//! Every core language, IR, and proof-kernel enum in Taut (`Item`, `TypeExpr`, `ScalarKind`,
//! `Stmt`, `AssignOp`, `ExprKind`, `Pattern`, `BinOp`, `UnOp`, `MirInst`, `MirTerminator`,
//! `KernelRule`) is matched **exhaustively with ZERO `_ =>` wildcards** (`#[deny(unreachable_patterns)]`)
//! across all 9 compiler/verification layers, PLUS the full Cartesian product of:
//!   - All 8 integer `ScalarKind`s × 18 integer operations (144 cells)
//!   - All 4 float `ScalarKind`s × 11 float operations (44 cells)
//!   - Cross-cutting verification properties × proof tiers
//!
//! Architectural guarantee:
//! - Adding ANY new AST node, operator, scalar type, MIR instruction, or proof-kernel rule
//!   **fails to compile** here until every single compiler/verification layer's coverage status
//!   is explicitly classified.
//! - Companion integration tests (`completeness_audit.rs` & `combinatorial_backend_parity.rs`)
//!   empirically execute inline Taut probes for every cell declared `Full` to prevent
//!   documentation-vs-implementation drift.

#![deny(unreachable_patterns)]

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use taut_mir::{BlockId, MirInst, MirTerminator, MirType, MirVal};
use taut_prove::proof_kernel::{KernelBvOp, KernelCmp, KernelRule};
use taut_syntax::ast::*;
use taut_syntax::layout::{ScalarKind, SimdKind};
use taut_syntax::{BUILTIN_DECLS, BuiltinTier, Span, TargetSupport};

/// Exact coverage status of a single `(Capability, PipelineLayer)` matrix cell.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", content = "note", rename_all = "snake_case")]
pub enum CoverageStatus {
    /// Fully supported and verified on this layer.
    Full,
    /// Partially supported with an explicitly documented subset or residual limitation.
    Partial(String),
    /// Structurally inapplicable (e.g. ghost/comptime erased before runtime codegen).
    NotApplicable(String),
    /// Uncovered gap explicitly tracked for implementation.
    Gap(String),
}

impl CoverageStatus {
    pub fn full() -> Self {
        Self::Full
    }
    pub fn partial(note: impl Into<String>) -> Self {
        Self::Partial(note.into())
    }
    pub fn na(note: impl Into<String>) -> Self {
        Self::NotApplicable(note.into())
    }
    pub fn gap(note: impl Into<String>) -> Self {
        Self::Gap(note.into())
    }
    pub fn is_full(&self) -> bool {
        matches!(self, Self::Full)
    }
    pub fn is_applicable(&self) -> bool {
        !matches!(self, Self::NotApplicable(_))
    }
    pub fn is_gap_or_partial(&self) -> bool {
        matches!(self, Self::Partial(_) | Self::Gap(_))
    }
    pub fn short_badge(&self) -> &'static str {
        match self {
            Self::Full => "FULL",
            Self::Partial(_) => "PARTIAL",
            Self::NotApplicable(_) => "N/A",
            Self::Gap(_) => "GAP",
        }
    }
    pub fn note(&self) -> Option<&str> {
        match self {
            Self::Full => None,
            Self::Partial(s) | Self::NotApplicable(s) | Self::Gap(s) => Some(s.as_str()),
        }
    }
}

/// The 9 orthogonal compiler & formal-verification layers audited for every construct.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PipelineLayer {
    AstVerify,
    MirLower,
    MirM5Verify,
    L0KernelCert,
    LlvmAot,
    CraneliftJit,
    WasmDirect,
    LlvmTv,
    OverflowGuard,
}

impl PipelineLayer {
    pub const ALL: [PipelineLayer; 9] = [
        PipelineLayer::AstVerify,
        PipelineLayer::MirLower,
        PipelineLayer::MirM5Verify,
        PipelineLayer::L0KernelCert,
        PipelineLayer::LlvmAot,
        PipelineLayer::CraneliftJit,
        PipelineLayer::WasmDirect,
        PipelineLayer::LlvmTv,
        PipelineLayer::OverflowGuard,
    ];

    pub fn label(self) -> &'static str {
        match self {
            PipelineLayer::AstVerify => "AST Verify",
            PipelineLayer::MirLower => "MIR Lower",
            PipelineLayer::MirM5Verify => "MIR M5 Verify",
            PipelineLayer::L0KernelCert => "L0 Kernel Cert",
            PipelineLayer::LlvmAot => "LLVM AOT",
            PipelineLayer::CraneliftJit => "Cranelift JIT",
            PipelineLayer::WasmDirect => "Wasm Direct",
            PipelineLayer::LlvmTv => "LLVM TV",
            PipelineLayer::OverflowGuard => "Overflow Guard",
        }
    }
}

/// One row in the exhaustive capability matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CapabilityRow {
    pub family: String,
    pub variant: String,
    pub cells: BTreeMap<PipelineLayer, CoverageStatus>,
    /// Optional self-contained Taut snippet empirically probing this construct.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub probe_src: Option<String>,
    /// Optional function name inside `probe_src` expected to be proved by MIR M5 when `MirM5Verify == Full`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub probe_fn: Option<String>,
}

impl CapabilityRow {
    #[allow(clippy::too_many_arguments)]
    fn new(
        family: &str,
        variant: &str,
        ast_verify: CoverageStatus,
        mir_lower: CoverageStatus,
        mir_m5: CoverageStatus,
        l0_cert: CoverageStatus,
        llvm_aot: CoverageStatus,
        cranelift_jit: CoverageStatus,
        wasm_direct: CoverageStatus,
        llvm_tv: CoverageStatus,
        overflow_guard: CoverageStatus,
        probe: Option<(&str, &str)>,
    ) -> Self {
        let mut cells = BTreeMap::new();
        cells.insert(PipelineLayer::AstVerify, ast_verify);
        cells.insert(PipelineLayer::MirLower, mir_lower);
        cells.insert(PipelineLayer::MirM5Verify, mir_m5);
        cells.insert(PipelineLayer::L0KernelCert, l0_cert);
        cells.insert(PipelineLayer::LlvmAot, llvm_aot);
        cells.insert(PipelineLayer::CraneliftJit, cranelift_jit);
        cells.insert(PipelineLayer::WasmDirect, wasm_direct);
        cells.insert(PipelineLayer::LlvmTv, llvm_tv);
        cells.insert(PipelineLayer::OverflowGuard, overflow_guard);
        Self {
            family: family.to_string(),
            variant: variant.to_string(),
            cells,
            probe_src: probe.map(|(s, _)| s.to_string()),
            probe_fn: probe.map(|(_, f)| f.to_string()),
        }
    }
}

/// One cell in the Cartesian `ScalarKind × Operation` combinatorial matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScalarOpCell {
    pub scalar: String,
    pub op: String,
    pub ast_verify: CoverageStatus,
    pub overflow_guard: CoverageStatus,
    pub mir_oracle: CoverageStatus,
    pub cranelift_jit: CoverageStatus,
    pub llvm_aot: CoverageStatus,
    pub wasm_direct: CoverageStatus,
}

/// One row in the cross-cutting Verification Properties × Proof Tiers matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationPropertyRow {
    pub property: String,
    pub l0_fast: CoverageStatus,
    pub l0_kernel_cert: CoverageStatus,
    pub l1_smt: CoverageStatus,
    pub l1_alethe: CoverageStatus,
    pub l2_modelcheck: CoverageStatus,
    pub l3_dep_kernel: CoverageStatus,
    pub mir_m5: CoverageStatus,
    pub llvm_tv: CoverageStatus,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LayerScore {
    pub full: usize,
    pub partial: usize,
    pub gap: usize,
    pub na: usize,
}

impl LayerScore {
    pub fn applicable(&self) -> usize {
        self.full + self.partial + self.gap
    }
    pub fn full_pct(&self) -> f64 {
        let app = self.applicable();
        if app == 0 {
            100.0
        } else {
            (self.full as f64) * 100.0 / (app as f64)
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GapEntry {
    pub section: String,
    pub construct: String,
    pub layer: String,
    pub severity: String,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BuiltinRegistrySummary {
    pub total: usize,
    pub tier_core: usize,
    pub tier_gpu_kernel: usize,
    pub tier_std_intrinsic: usize,
    pub target_host_jit: usize,
    pub target_llvm_aot: usize,
    pub target_wasm32: usize,
    pub target_mir_eval: usize,
    pub target_gpu: usize,
    pub zero_target_anomalies: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AttributeFamilyRow {
    pub namespace: String,
    pub source_module: String,
    pub sample_attrs: Vec<String>,
    pub comptime_checked: bool,
    pub negative_control_e0216: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiagnosticFamilyProbe {
    pub family: String,
    pub title: String,
    pub expected_prefix: String,
    pub probe_src: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GpuBackendRow {
    pub capability: String,
    pub msl: CoverageStatus,
    pub cuda: CoverageStatus,
    pub wgsl: CoverageStatus,
    pub spirv: CoverageStatus,
    pub rocm_hip: CoverageStatus,
    pub stablehlo: CoverageStatus,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StdModuleEntry {
    pub rel_path: String,
    pub has_tests: bool,
    pub has_pub_items: bool,
    pub has_doc_examples: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StdModuleLedger {
    pub total_modules: usize,
    pub modules_with_tests: usize,
    pub modules_with_pub_items: usize,
    pub modules_with_doc_examples: usize,
    pub modules: Vec<StdModuleEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompletenessReport {
    pub format: String,
    pub total_enum_variants: usize,
    pub total_enum_cells: usize,
    pub total_scalar_op_cells: usize,
    pub total_property_rows: usize,
    pub builtin_registry: BuiltinRegistrySummary,
    pub attribute_families: Vec<AttributeFamilyRow>,
    pub diagnostic_families: Vec<DiagnosticFamilyProbe>,
    pub gpu_backend_matrix: Vec<GpuBackendRow>,
    pub pairwise_summary: crate::pairwise::PairwiseSummary,
    pub layer_scores: BTreeMap<String, LayerScore>,
    pub family_scores: BTreeMap<String, LayerScore>,
    pub rows: Vec<CapabilityRow>,
    pub scalar_op_matrix: Vec<ScalarOpCell>,
    pub property_matrix: Vec<VerificationPropertyRow>,
    pub open_items: Vec<GapEntry>,
}

fn dummy_span() -> Span {
    Span::default()
}

fn dummy_expr() -> Expr {
    Expr::new(ExprKind::Int(0), dummy_span())
}

fn dummy_block() -> Block {
    Block {
        stmts: vec![],
        tail: None,
        span: dummy_span(),
    }
}

fn dummy_ty() -> TypeExpr {
    TypeExpr::Named {
        name: "Int".into(),
        version: None,
        args: vec![],
        span: dummy_span(),
    }
}

// =========================================================================
// 1. Exhaustive `Item` (15 variants — ZERO `_ =>` wildcards!)
// =========================================================================

pub fn classify_item(item: &Item) -> CapabilityRow {
    use CoverageStatus as C;
    match item {
        Item::Import { .. } => CapabilityRow::new(
            "Item", "Import",
            C::full(),
            C::na("resolved by module loader before MIR"),
            C::na("resolved before MIR M5"),
            C::na("module import has no VC"),
            C::na("resolved before LLVM codegen"),
            C::na("resolved before JIT codegen"),
            C::na("resolved before Wasm codegen"),
            C::na("resolved before TV"),
            C::na("no arithmetic"),
            None,
        ),
        Item::Macro(_) => CapabilityRow::new(
            "Item", "Macro",
            C::full(),
            C::na("expanded at comptime before MIR"),
            C::na("expanded before MIR M5"),
            C::na("expanded before proof audit"),
            C::na("expanded before LLVM codegen"),
            C::na("expanded before JIT codegen"),
            C::na("expanded before Wasm codegen"),
            C::na("expanded before TV"),
            C::na("no runtime arithmetic"),
            None,
        ),
        Item::AttrDecl(_) => CapabilityRow::new(
            "Item", "AttrDecl",
            C::full(),
            C::na("metadata declaration"),
            C::na("metadata declaration"),
            C::na("metadata declaration"),
            C::na("metadata declaration"),
            C::na("metadata declaration"),
            C::na("metadata declaration"),
            C::na("metadata declaration"),
            C::na("no runtime arithmetic"),
            None,
        ),
        Item::ComptimeBlock(_) => CapabilityRow::new(
            "Item", "ComptimeBlock",
            C::full(),
            C::na("evaluated at comptime before MIR"),
            C::na("evaluated at comptime"),
            C::na("compile-time check"),
            C::na("erased after comptime eval"),
            C::na("erased after comptime eval"),
            C::na("erased after comptime eval"),
            C::na("erased after comptime eval"),
            C::na("compile-time only"),
            None,
        ),
        Item::MacroCall { .. } => CapabilityRow::new(
            "Item", "MacroCall",
            C::full(),
            C::na("expanded before MIR"),
            C::na("expanded before MIR M5"),
            C::na("expanded before proof audit"),
            C::na("expanded before LLVM codegen"),
            C::na("expanded before JIT codegen"),
            C::na("expanded before Wasm codegen"),
            C::na("expanded before TV"),
            C::na("expanded before codegen"),
            None,
        ),
        Item::TypeAlias(_) => CapabilityRow::new(
            "Item", "TypeAlias",
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::na("type-level refinement alias"),
            Some((
                "pub type Pos = Int where self > 0\npub pure fn id_pos(x Pos) Pos ensures result > 0 { x }\n",
                "id_pos",
            )),
        ),
        Item::Record(_) => CapabilityRow::new(
            "Item", "Record",
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::partial("scalar/MVP WasmDirect omits heap-allocated records (use LLVM wasm32 AOT)"),
            C::full(),
            C::na("aggregate container"),
            Some((
                "pub record Pair { a Int\n b Int }\npub pure fn mk_pair(x Int where self >= 0 && self <= 100) Pair ensures result.a <= result.b { Pair { a = x, b = x + 1 } }\n",
                "mk_pair",
            )),
        ),
        Item::Enum(_) => CapabilityRow::new(
            "Item", "Enum",
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::partial("scalar/MVP WasmDirect omits algebraic enums (use LLVM wasm32 AOT)"),
            C::full(),
            C::na("algebraic sum type"),
            Some((
                "pub enum Sign { Neg\n Zero\n Pos(Int) }\npub pure fn tag_val(s Sign) Int ensures result >= 0 { match s { Neg => 0\n Zero => 1\n Pos(_) => 2 } }\n",
                "tag_val",
            )),
        ),
        Item::Interface(_) => CapabilityRow::new(
            "Item", "Interface",
            C::full(),
            C::na("monomorphized/lowered to concrete methods before MIR"),
            C::na("checked via concrete impl contracts + Liskov check"),
            C::full(),
            C::full(),
            C::full(),
            C::partial("generic/interface dispatch requires LLVM wasm32 AOT"),
            C::na("lowered to concrete functions before TV"),
            C::na("declaration only"),
            None,
        ),
        Item::Impl(_) => CapabilityRow::new(
            "Item", "Impl",
            C::full(),
            C::full(),
            C::partial("M5 covers concrete impl methods; generic monomorphized impls in Wave 3 (P2-7)"),
            C::full(),
            C::full(),
            C::full(),
            C::partial("monomorphized methods lowered by prepare_program_for_codegen"),
            C::full(),
            C::na("declaration container"),
            None,
        ),
        Item::Fn(_) => CapabilityRow::new(
            "Item", "Fn",
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            Some((
                "pub pure fn inc(x Int where self >= 0 && self <= 100) Int ensures result == x + 1 { x + 1 }\n",
                "inc",
            )),
        ),
        Item::ExternFn(_) => CapabilityRow::new(
            "Item", "ExternFn",
            C::full(),
            C::partial("opaque FFI call lowers to MirInst::Call (uninterpreted)"),
            C::partial("modeled via declared requires/ensures FFI boundary contracts"),
            C::na("external C ABI boundary"),
            C::full(),
            C::full(),
            C::na("standalone MVP Wasm omits host C FFI imports"),
            C::na("external C body not in LLVM module"),
            C::na("external C body"),
            None,
        ),
        Item::Bitfield(_) => CapabilityRow::new(
            "Item", "Bitfield",
            C::full(),
            C::partial("lowers via bitmask helper ops"),
            C::partial("AST verifier proves bit-width fit; M5 bitfield packing planned"),
            C::full(),
            C::full(),
            C::full(),
            C::partial("use LLVM wasm32 AOT for packed bitfields"),
            C::partial("verified through lowered shift/mask ops"),
            C::full(),
            None,
        ),
        Item::Union(_) => CapabilityRow::new(
            "Item", "Union",
            C::full(),
            C::partial("unsafe FFI union outside pure MIR subset"),
            C::na("unsafe FFI union requires unsafe block"),
            C::na("unsafe FFI memory overlay"),
            C::full(),
            C::full(),
            C::na("unsafe FFI union omitted in MVP WasmDirect"),
            C::na("unsafe FFI pointer cast"),
            C::na("memory layout overlay"),
            None,
        ),
        Item::Const(_) => CapabilityRow::new(
            "Item", "Const",
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            Some((
                "pub const LIMIT Int = 64\npub pure fn under_limit(x Int where self >= 0 && self < LIMIT) Int ensures result < 64 { x }\n",
                "under_limit",
            )),
        ),
    }
}

fn all_item_samples() -> Vec<Item> {
    let sp = dummy_span();
    vec![
        Item::Import { is_pub: false, path: "std.math".into(), alias: None, kind: None, span: sp },
        Item::Macro(MacroDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "m".into(), params: vec![], body: dummy_expr(), span: sp }),
        Item::AttrDecl(AttrDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "a".into(), canonical_name: None, params: vec![], span: sp }),
        Item::ComptimeBlock(dummy_block()),
        Item::MacroCall { name: "m".into(), args: vec![], span: sp },
        Item::TypeAlias(TypeAliasDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "T".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_defaults: BTreeMap::new(), type_param_where: BTreeMap::new(), variadic_param: None, base: dummy_ty(), predicate: None, span: sp }),
        Item::Record(RecordDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, is_ghost: false, is_linear: false, name: "R".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_defaults: BTreeMap::new(), type_param_where: BTreeMap::new(), fields: vec![], where_clauses: vec![], span: sp }),
        Item::Enum(EnumDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "E".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_defaults: BTreeMap::new(), type_param_where: BTreeMap::new(), variants: vec![], span: sp }),
        Item::Interface(InterfaceDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "I".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_where: BTreeMap::new(), supertraits: vec![], assoc_types: vec![], methods: vec![], span: sp }),
        Item::Impl(ImplDecl { attrs: vec![], type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_where: BTreeMap::new(), interface: None, target_ty: dummy_ty(), assoc_bindings: vec![], methods: vec![], span: sp }),
        Item::Fn(FnDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, is_pure: true, is_async: false, is_test: false, is_unsafe: false, is_comptime: false, is_ghost: false, name: "f".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_where: BTreeMap::new(), params: vec![], ret_ty: None, effects: vec![], requires: vec![], ensures: vec![], decreases: vec![], body: dummy_block(), span: sp }),
        Item::ExternFn(ExternFnDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, abi: "C".into(), name: "ef".into(), params: vec![], ret_ty: None, is_variadic: false, link_lib: None, span: sp }),
        Item::Bitfield(BitfieldDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "B".into(), backing_ty: dummy_ty(), fields: vec![], span: sp }),
        Item::Union(UnionDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "U".into(), fields: vec![], span: sp }),
        Item::Const(ConstDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "C".into(), ty: dummy_ty(), value: dummy_expr(), span: sp }),
    ]
}

// =========================================================================
// 2. Exhaustive `TypeExpr` (5 variants)
// =========================================================================

pub fn classify_type_expr(ty: &TypeExpr) -> CapabilityRow {
    use CoverageStatus as C;
    match ty {
        TypeExpr::Named { .. } => CapabilityRow::new(
            "TypeExpr", "Named",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            None,
        ),
        TypeExpr::Dyn { .. } => CapabilityRow::new(
            "TypeExpr", "Dyn",
            C::full(),
            C::partial("dynamic vtable dispatch lowers to MirInst::Unsupported in pure MIR"),
            C::partial("AST verifier enforces Liskov interface contracts; M5 skips dyn"),
            C::full(),
            C::full(),
            C::full(),
            C::partial("use LLVM wasm32 AOT for dyn trait objects"),
            C::partial("vtable call outside scalar TV subset"),
            C::na("trait object indirection"),
            None,
        ),
        TypeExpr::Tuple(_, _) => CapabilityRow::new(
            "TypeExpr", "Tuple",
            C::partial("type-checked & destructured; TupleIndex (`result.0`) AST SMT encoding uses MIR M5"),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect is scalar-only (use LLVM wasm32 AOT)"),
            C::partial("LLVM TV covers scalar/List/Enum; Tuple TV planned"),
            C::na("product type"),
            Some((
                "pub pure fn swap_pair(a Int, b Int) (Int, Int) ensures result.0 == b && result.1 == a { (b, a) }\n",
                "swap_pair",
            )),
        ),
        TypeExpr::Fn { .. } => CapabilityRow::new(
            "TypeExpr", "Fn",
            C::full(),
            C::partial("first-class closures lower to MirInst::Unsupported (P2-7 expands M5)"),
            C::partial("AST verifies higher-order effect/type rules; M5 closures planned in P2-7"),
            C::na("function pointer type"),
            C::full(),
            C::full(),
            C::partial("indirect calls omitted in MVP WasmDirect (use LLVM wasm32 AOT)"),
            C::partial("indirect function calls outside scalar TV"),
            C::na("function type"),
            None,
        ),
        TypeExpr::Array { .. } => CapabilityRow::new(
            "TypeExpr", "Array",
            C::full(),
            C::partial("fixed-size stack array lowers via List/ArrayRepeat subset"),
            C::partial("AST verifies fixed bounds; M5 fixed-array specialization planned"),
            C::full(),
            C::full(),
            C::full(),
            C::partial("use LLVM wasm32 AOT for fixed stack arrays"),
            C::partial("List TV supported; fixed Array TV planned"),
            C::na("array bounds checked separately"),
            None,
        ),
    }
}

fn all_type_expr_samples() -> Vec<TypeExpr> {
    let sp = dummy_span();
    vec![
        dummy_ty(),
        TypeExpr::Dyn { interface: "Eq".into(), args: vec![], span: sp },
        TypeExpr::Tuple(vec![dummy_ty()], sp),
        TypeExpr::Fn { params: vec![], ret: None, effects: vec![], span: sp },
        TypeExpr::Array { elem: Box::new(dummy_ty()), len: 4, span: sp },
    ]
}

// =========================================================================
// 3. Exhaustive `ScalarKind` (12 variants)
// =========================================================================

pub fn classify_scalar_kind(sk: ScalarKind) -> CapabilityRow {
    use CoverageStatus as C;
    match sk {
        ScalarKind::I8 => CapabilityRow::new(
            "ScalarKind", "I8",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn add_i8(a Int8, b Int8) Int8 requires a >= -50 && a <= 50 && b >= -50 && b <= 50 ensures result == a + b { a + b }\n", "add_i8")),
        ),
        ScalarKind::I16 => CapabilityRow::new(
            "ScalarKind", "I16",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn add_i16(a Int16, b Int16) Int16 requires a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000 ensures result == a + b { a + b }\n", "add_i16")),
        ),
        ScalarKind::I32 => CapabilityRow::new(
            "ScalarKind", "I32",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn add_i32(a Int32, b Int32) Int32 requires a >= -10000 && a <= 10000 && b >= -10000 && b <= 10000 ensures result == a + b { a + b }\n", "add_i32")),
        ),
        ScalarKind::I64 => CapabilityRow::new(
            "ScalarKind", "I64",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn add_i64(a Int, b Int) Int requires a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000 ensures result == a + b { a + b }\n", "add_i64")),
        ),
        ScalarKind::U8 => CapabilityRow::new(
            "ScalarKind", "U8",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn add_u8(a UInt8, b UInt8) UInt8 requires a <= 120 && b <= 120 ensures result == a + b { a + b }\n", "add_u8")),
        ),
        ScalarKind::U16 => CapabilityRow::new(
            "ScalarKind", "U16",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn add_u16(a UInt16, b UInt16) UInt16 requires a <= 10000 && b <= 10000 ensures result == a + b { a + b }\n", "add_u16")),
        ),
        ScalarKind::U32 => CapabilityRow::new(
            "ScalarKind", "U32",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn add_u32(a UInt32, b UInt32) UInt32 requires a <= 100000 && b <= 100000 ensures result == a + b { a + b }\n", "add_u32")),
        ),
        ScalarKind::U64 => CapabilityRow::new(
            "ScalarKind", "U64",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn u64_ops(a UInt64, b UInt64) UInt64 requires b >= 1 && b <= 16 ensures result >= 0 { (a / b) >> 1 }\n", "u64_ops")),
        ),
        ScalarKind::F16 => CapabilityRow::new(
            "ScalarKind", "F16",
            C::partial("GPU/ML storage & cast checked; IEEE-754 F16 SMT sort uses F32 promotion"),
            C::partial("promoted to MirType::Float (f64)"),
            C::partial("M5 supports Float64/Float32"),
            C::na("floating point uses L1 IEEE-754 SMT"),
            C::full(), C::full(),
            C::partial("MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for F16)"),
            C::partial("TV covers F64/F32"),
            C::na("IEEE-754 float uses finiteness/NaN refinements"),
            None,
        ),
        ScalarKind::BF16 => CapabilityRow::new(
            "ScalarKind", "BF16",
            C::partial("GPU/ML storage & cast checked; IEEE-754 BF16 SMT sort uses F32 promotion"),
            C::partial("promoted to MirType::Float (f64)"),
            C::partial("M5 supports Float64/Float32"),
            C::na("floating point uses L1 IEEE-754 SMT"),
            C::full(), C::full(),
            C::partial("MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT for BF16)"),
            C::partial("TV covers F64/F32"),
            C::na("IEEE-754 float uses finiteness/NaN refinements"),
            None,
        ),
        ScalarKind::F32 => CapabilityRow::new(
            "ScalarKind", "F32",
            C::full(), C::full(),
            C::partial("AST verifier proves QF_FP Float32; MIR M5 uses f64 approximation"),
            C::na("floating point uses L1 IEEE-754 SMT"),
            C::full(), C::full(), C::full(), C::full(),
            C::na("IEEE-754 float uses finiteness/NaN refinements"),
            None,
        ),
        ScalarKind::F64 => CapabilityRow::new(
            "ScalarKind", "F64",
            C::full(), C::full(),
            C::partial("AST verifier proves QF_FP Float64; MIR M5 uses Real/FP subset"),
            C::na("floating point uses L1 IEEE-754 SMT"),
            C::full(), C::full(), C::full(), C::full(),
            C::na("IEEE-754 float uses finiteness/NaN refinements"),
            None,
        ),
    }
}

pub const ALL_SCALAR_KINDS: [ScalarKind; 12] = [
    ScalarKind::I8,
    ScalarKind::I16,
    ScalarKind::I32,
    ScalarKind::I64,
    ScalarKind::U8,
    ScalarKind::U16,
    ScalarKind::U32,
    ScalarKind::U64,
    ScalarKind::F16,
    ScalarKind::BF16,
    ScalarKind::F32,
    ScalarKind::F64,
];

// =========================================================================
// 4. Exhaustive `Stmt` (14 variants)
// =========================================================================

pub fn classify_stmt(stmt: &Stmt) -> CapabilityRow {
    use CoverageStatus as C;
    match stmt {
        Stmt::Let { .. } => CapabilityRow::new(
            "Stmt", "Let",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn s_let(x Int where self >= 0 && self <= 10) Int ensures result == x + 1 { let y = x + 1\n y }\n", "s_let")),
        ),
        Stmt::LetTuple { .. } => CapabilityRow::new(
            "Stmt", "LetTuple",
            C::partial("type-checked; tuple-literal equality premise propagation to L1 SMT planned"),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits tuple destructuring (use LLVM wasm32 AOT)"),
            C::partial("tuple destructuring outside scalar TV subset"),
            C::na("structural binding"),
            Some(("pub pure fn s_lettup(a Int, b Int) Int requires a >= 0 && a <= 100 && b >= 0 && b <= 100 ensures result == a + b { let (x, y) = (a, b)\n x + y }\n", "s_lettup")),
        ),
        Stmt::Assign { .. } => CapabilityRow::new(
            "Stmt", "Assign",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn s_assign(x Int where self >= 0 && self <= 100) Int ensures result == x + 3 { var y = x\n y += 3\n y }\n", "s_assign")),
        ),
        Stmt::Return { .. } => CapabilityRow::new(
            "Stmt", "Return",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("control transfer"),
            Some(("pub pure fn s_ret(x Int) Int ensures result == x { return x }\n", "s_ret")),
        ),
        Stmt::Assert { .. } => CapabilityRow::new(
            "Stmt", "Assert",
            C::full(), C::full(),
            C::partial("AST proves assertions statically; MIR M3 omits runtime-erased assert stmts"),
            C::full(),
            C::na("0-byte erased after static proof"),
            C::na("0-byte erased after static proof"),
            C::na("0-byte erased after static proof"),
            C::na("0-byte erased after static proof"),
            C::na("specification assertion (mathematical Z)"),
            Some(("pub pure fn s_assert(x Int where self >= 1) Int ensures result >= 2 { assert x >= 1\n x + 1 }\n", "s_assert")),
        ),
        Stmt::Mutate { .. } => CapabilityRow::new(
            "Stmt", "Mutate",
            C::full(),
            C::partial("scoped mutate invariants verified in AST; MIR lowers body updates"),
            C::partial("AST verifies record where-clause restoration at mutate exit"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits records (use LLVM wasm32 AOT)"),
            C::partial("record mutate outside scalar TV subset"),
            C::full(),
            None,
        ),
        Stmt::Phase { .. } => CapabilityRow::new(
            "Stmt", "Phase",
            C::full(),
            C::partial("protocol phase transitions verified by AST + L2 model checker"),
            C::partial("AST + L2 state-machine verifier covers phase transitions"),
            C::na("protocol state transition"),
            C::full(), C::full(),
            C::partial("use LLVM wasm32 AOT for protocol phases"),
            C::na("protocol state transition"),
            C::na("no arithmetic"),
            None,
        ),
        Stmt::While { .. } => CapabilityRow::new(
            "Stmt", "While",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn s_while(n Int where self >= 0 && self <= 50) Int ensures result == n { var i = 0\n while i < n invariant i >= 0 && i <= n decreases n - i { i += 1 }\n i }\n", "s_while")),
        ),
        Stmt::For { .. } => CapabilityRow::new(
            "Stmt", "For",
            C::full(), C::full(),
            C::partial("range for-loops lower to MIR CFG; iterator/collection M5 loops in progress"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect supports while loops; range for-loop lowering planned"),
            C::partial("while loops covered by TV; for-loop desugar TV planned"),
            C::full(),
            None,
        ),
        Stmt::Break { .. } => CapabilityRow::new(
            "Stmt", "Break",
            C::full(), C::full(), C::full(), C::na("control flow edge"),
            C::full(), C::full(), C::full(), C::full(), C::na("control transfer"),
            Some(("pub pure fn s_break(n Int where self >= 0 && self <= 20) Int ensures result >= 0 { var i = 0\n while i < n invariant i >= 0 && i <= n decreases n - i { if i == 5 { break }\n i += 1 }\n i }\n", "s_break")),
        ),
        Stmt::Continue { .. } => CapabilityRow::new(
            "Stmt", "Continue",
            C::full(), C::full(), C::full(), C::na("control flow edge"),
            C::full(), C::full(), C::full(), C::full(), C::na("control transfer"),
            Some(("pub pure fn s_cont(n Int where self >= 0 && self <= 20) Int ensures result == n { var i = 0\n while i < n invariant i >= 0 && i <= n decreases n - i { i += 1\n if i == 2 { continue } }\n i }\n", "s_cont")),
        ),
        Stmt::Defer { .. } => CapabilityRow::new(
            "Stmt", "Defer",
            C::full(),
            C::partial("defer cleanup blocks lower in codegen; pure MIR omits side-effect defer"),
            C::na("imperative resource cleanup"),
            C::na("imperative cleanup"),
            C::full(), C::full(),
            C::partial("use LLVM wasm32 AOT for defer cleanup"),
            C::partial("resource cleanup outside pure scalar TV"),
            C::na("cleanup ordering"),
            None,
        ),
        Stmt::Ghost { .. } => CapabilityRow::new(
            "Stmt", "Ghost",
            C::full(),
            C::na("0-byte erased before MIR"),
            C::na("checked in AST + L3 dep kernel"),
            C::full(),
            C::na("0-byte erased before LLVM codegen"),
            C::na("0-byte erased before JIT codegen"),
            C::na("0-byte erased before Wasm codegen"),
            C::na("0-byte erased before TV"),
            C::na("ghost executes in unbounded mathematical Z"),
            None,
        ),
        Stmt::Expr { .. } => CapabilityRow::new(
            "Stmt", "Expr",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            None,
        ),
    }
}

fn all_stmt_samples() -> Vec<Stmt> {
    let sp = dummy_span();
    vec![
        Stmt::Let { name: "x".into(), ty: None, value: dummy_expr(), is_mut: false, span: sp },
        Stmt::LetTuple { names: vec!["a".into()], ty: None, value: dummy_expr(), is_mut: false, span: sp },
        Stmt::Assign { id: Default::default(), target: dummy_expr(), op: AssignOp::Set, value: dummy_expr(), span: sp },
        Stmt::Return { value: None, span: sp },
        Stmt::Assert { cond: dummy_expr(), proof: None, span: sp },
        Stmt::Mutate { target: "x".into(), body: dummy_block(), span: sp },
        Stmt::Phase { target: "s".into(), body: dummy_block(), span: sp },
        Stmt::While { label: None, cond: dummy_expr(), invariants: vec![], decreases: None, body: dummy_block(), span: sp },
        Stmt::For { label: None, binding: ForBinding::Ident("i".into()), iter: dummy_expr(), step: None, invariants: vec![], decreases: None, body: dummy_block(), span: sp },
        Stmt::Break { label: None, value: None, span: sp },
        Stmt::Continue { label: None, span: sp },
        Stmt::Defer { body: dummy_block(), span: sp },
        Stmt::Ghost { body: dummy_block(), proof_steps: None, span: sp },
        Stmt::Expr { expr: dummy_expr(), is_discard: false, span: sp },
    ]
}

// =========================================================================
// 5. Exhaustive `AssignOp` (10 variants)
// =========================================================================

pub fn classify_assign_op(op: AssignOp) -> CapabilityRow {
    use CoverageStatus as C;
    match op {
        AssignOp::Set => CapabilityRow::new(
            "AssignOp", "Set (=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("no arithmetic"),
            Some(("pub pure fn ao_set(x Int) Int ensures result == x { var y = 0\n y = x\n y }\n", "ao_set")),
        ),
        AssignOp::AddSet => CapabilityRow::new(
            "AssignOp", "AddSet (+=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn ao_add(x Int where self >= 0 && self <= 100) Int ensures result == x + 5 { var y = x\n y += 5\n y }\n", "ao_add")),
        ),
        AssignOp::SubSet => CapabilityRow::new(
            "AssignOp", "SubSet (-=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn ao_sub(x Int where self >= 0 && self <= 100) Int ensures result == x - 5 { var y = x\n y -= 5\n y }\n", "ao_sub")),
        ),
        AssignOp::MulSet => CapabilityRow::new(
            "AssignOp", "MulSet (*=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn ao_mul(x Int where self >= 0 && self <= 100) Int ensures result == x * 3 { var y = x\n y *= 3\n y }\n", "ao_mul")),
        ),
        AssignOp::DivSet => CapabilityRow::new(
            "AssignOp", "DivSet (/=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn ao_div(x Int where self >= 0 && self <= 100) Int ensures result >= 0 { var y = x\n y /= 2\n y }\n", "ao_div")),
        ),
        AssignOp::BitAndSet => CapabilityRow::new(
            "AssignOp", "BitAndSet (&=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("bitwise AND cannot overflow"),
            Some(("pub pure fn ao_band(x Int where self >= 0 && self <= 255) Int ensures result >= 0 && result <= 15 { var y = x\n y &= 15\n y }\n", "ao_band")),
        ),
        AssignOp::BitOrSet => CapabilityRow::new(
            "AssignOp", "BitOrSet (|=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("bitwise OR cannot overflow"),
            Some(("pub pure fn ao_bor(x Int where self >= 0 && self <= 15) Int ensures result >= 1 { var y = x\n y |= 1\n y }\n", "ao_bor")),
        ),
        AssignOp::BitXorSet => CapabilityRow::new(
            "AssignOp", "BitXorSet (^=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("bitwise XOR cannot overflow"),
            Some(("pub pure fn ao_bxor(x Int where self >= 0 && self <= 15) Int ensures result >= 0 { var y = x\n y ^= 7\n y }\n", "ao_bxor")),
        ),
        AssignOp::ShlSet => CapabilityRow::new(
            "AssignOp", "ShlSet (<<=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn ao_shl(x Int where self >= 0 && self <= 100) Int ensures result >= 0 { var y = x\n y <<= 1\n y }\n", "ao_shl")),
        ),
        AssignOp::ShrSet => CapabilityRow::new(
            "AssignOp", "ShrSet (>>=)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn ao_shr(x Int where self >= 0 && self <= 100) Int ensures result >= 0 && result <= 50 { var y = x\n y >>= 1\n y }\n", "ao_shr")),
        ),
    }
}

pub const ALL_ASSIGN_OPS: [AssignOp; 10] = [
    AssignOp::Set,
    AssignOp::AddSet,
    AssignOp::SubSet,
    AssignOp::MulSet,
    AssignOp::DivSet,
    AssignOp::BitAndSet,
    AssignOp::BitOrSet,
    AssignOp::BitXorSet,
    AssignOp::ShlSet,
    AssignOp::ShrSet,
];

// =========================================================================
// 6. Exhaustive `ExprKind` (37 variants)
// =========================================================================

pub fn classify_expr_kind(ek: &ExprKind) -> CapabilityRow {
    use CoverageStatus as C;
    match ek {
        ExprKind::Int(_) => CapabilityRow::new(
            "ExprKind", "Int",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn e_int() Int ensures result == 42 { 42 }\n", "e_int")),
        ),
        ExprKind::Float(_) => CapabilityRow::new(
            "ExprKind", "Float",
            C::full(), C::full(),
            C::partial("AST proves IEEE-754 QF_FP; MIR M5 uses f64 subset"),
            C::na("float uses L1 IEEE-754 SMT"),
            C::full(), C::full(), C::full(), C::full(), C::na("IEEE-754 float"),
            None,
        ),
        ExprKind::Bool(_) => CapabilityRow::new(
            "ExprKind", "Bool",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("boolean literal"),
            Some(("pub pure fn e_bool() Bool ensures result { true }\n", "e_bool")),
        ),
        ExprKind::Str(_) => CapabilityRow::new(
            "ExprKind", "Str",
            C::full(), C::full(),
            C::partial("AST checks Text refinements; MIR M5 treats Text opaquely"),
            C::na("string literal"),
            C::full(), C::full(),
            C::partial("MVP WasmDirect omits heap strings (use LLVM wasm32 AOT)"),
            C::partial("scalar/List/Enum TV subset omits heap strings"),
            C::na("string literal"),
            None,
        ),
        ExprKind::Ident(_) => CapabilityRow::new(
            "ExprKind", "Ident",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("variable reference"),
            None,
        ),
        ExprKind::Binary { .. } => CapabilityRow::new(
            "ExprKind", "Binary",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            None,
        ),
        ExprKind::Unary { .. } => CapabilityRow::new(
            "ExprKind", "Unary",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            None,
        ),
        ExprKind::Call { .. } => CapabilityRow::new(
            "ExprKind", "Call",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("callee-checked"),
            Some(("pub pure fn dbl(x Int where self >= 0 && self <= 100) Int ensures result == x + x { x + x }\npub pure fn e_call(x Int where self >= 0 && self <= 50) Int ensures result >= 0 { dbl(x) }\n", "e_call")),
        ),
        ExprKind::GenericInst { .. } => CapabilityRow::new(
            "ExprKind", "GenericInst",
            C::full(),
            C::partial("monomorphized before codegen; un-monomorphized MIR generic call uses fallback"),
            C::partial("generic monomorph M5 expansion planned in P2-7"),
            C::full(), C::full(), C::full(),
            C::partial("monomorphized by prepare_program_for_codegen"),
            C::partial("verified after monomorphization"),
            C::na("type instantiation"),
            None,
        ),
        ExprKind::Field { .. } => CapabilityRow::new(
            "ExprKind", "Field",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits records (use LLVM wasm32 AOT)"),
            C::full(), C::na("field projection"),
            None,
        ),
        ExprKind::TupleIndex { .. } => CapabilityRow::new(
            "ExprKind", "TupleIndex",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits tuples (use LLVM wasm32 AOT)"),
            C::partial("tuple projection outside scalar TV"),
            C::na("tuple projection"),
            None,
        ),
        ExprKind::Index { .. } => CapabilityRow::new(
            "ExprKind", "Index",
            C::full(), C::full(),
            C::partial("M5 checks List[Refined] element writes; general List read ensures in M3 planned in P2-7"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits heap lists (use LLVM wasm32 AOT)"),
            C::full(), C::na("bounds-checked via proved_in_bounds"),
            Some(("pub pure fn e_idx(xs List[Int]) Int requires len(xs) >= 2 ensures result == xs[0] { xs[0] }\n", "e_idx")),
        ),
        ExprKind::Try(_) => CapabilityRow::new(
            "ExprKind", "Try (?)",
            C::full(), C::full(),
            C::partial("MIR lowers Result/Option `?`; M5 early-return refinement propagation in progress"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits algebraic Result/Option (use LLVM wasm32 AOT)"),
            C::partial("Result/Option `?` outside scalar TV"),
            C::na("error propagation"),
            None,
        ),
        ExprKind::Range { .. } => CapabilityRow::new(
            "ExprKind", "Range (..)",
            C::full(), C::full(),
            C::partial("used in for-loops, slices, quantifiers"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect uses while loops"),
            C::na("desugared before IR"),
            C::na("range syntax"),
            None,
        ),
        ExprKind::Lambda { .. } => CapabilityRow::new(
            "ExprKind", "Lambda",
            C::full(),
            C::partial("pure local capture-by-value closures lower directly to SSA MIR; escaping higher-order closures fail-closed to Unsupported"),
            C::partial("M5 verifies pure local capture-by-value closures; escaping higher-order closures checked by AST"),
            C::na("higher-order closure"),
            C::full(), C::full(),
            C::partial("MVP WasmDirect omits closures (use LLVM wasm32 AOT)"),
            C::partial("closures outside scalar TV"),
            C::na("closure creation"),
            None,
        ),
        ExprKind::RecordLit { .. } => CapabilityRow::new(
            "ExprKind", "RecordLit",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits records (use LLVM wasm32 AOT)"),
            C::full(), C::na("record construction"),
            None,
        ),
        ExprKind::RecordUpdate { .. } => CapabilityRow::new(
            "ExprKind", "RecordUpdate",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits records (use LLVM wasm32 AOT)"),
            C::partial("record update outside scalar TV"),
            C::na("record copy-update"),
            None,
        ),
        ExprKind::Tuple(_) => CapabilityRow::new(
            "ExprKind", "Tuple",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits tuples (use LLVM wasm32 AOT)"),
            C::partial("tuple literal outside scalar TV"),
            C::na("tuple construction"),
            None,
        ),
        ExprKind::List(_) => CapabilityRow::new(
            "ExprKind", "List",
            C::full(), C::full(),
            C::partial("M5 checks List[Refined] element refinements; general List literal len ensures in M3 planned in P2-7"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits heap lists (use LLVM wasm32 AOT)"),
            C::full(), C::na("list construction"),
            Some(("pub pure fn e_list() Int ensures result == 2 { let xs = [10, 20]\n len(xs) }\n", "e_list")),
        ),
        ExprKind::ArrayRepeat { .. } => CapabilityRow::new(
            "ExprKind", "ArrayRepeat",
            C::full(),
            C::partial("fixed array repeat lowers via List helper"),
            C::partial("AST checks bounds; M5 fixed-array specialization planned"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits heap/stack arrays"),
            C::partial("outside scalar TV"),
            C::na("array initialization"),
            None,
        ),
        ExprKind::Cast { .. } => CapabilityRow::new(
            "ExprKind", "Cast (as)",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::na("explicit truncation/widening cast (modular by definition)"),
            Some(("pub pure fn e_cast(x Int) Int ensures result >= 0 && result <= 255 { (x as UInt8) as Int }\n", "e_cast")),
        ),
        ExprKind::TryCast { .. } => CapabilityRow::new(
            "ExprKind", "TryCast (as?)",
            C::full(),
            C::partial("infallible try-cast elided via HIR; fallible runtime cast lowers to Result/Option"),
            C::partial("AST proves infallible casts statically"),
            C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect supports scalar casts"),
            C::partial("infallible casts verified as Cast"),
            C::full(),
            None,
        ),
        ExprKind::Unsafe(_) => CapabilityRow::new(
            "ExprKind", "Unsafe",
            C::full(), C::full(),
            C::partial("unsafe FFI operations excluded from pure MIR soundness guarantees"),
            C::na("explicitly marked unsafe boundary"),
            C::full(), C::full(), C::full(),
            C::partial("safe ops inside unsafe block verified"),
            C::full(),
            None,
        ),
        ExprKind::Comptime(_) => CapabilityRow::new(
            "ExprKind", "Comptime",
            C::full(), C::na("folded at comptime before MIR"), C::na("folded at comptime"),
            C::na("folded at comptime"), C::na("folded before LLVM"), C::na("folded before JIT"),
            C::na("folded before Wasm"), C::na("folded before TV"), C::na("compile-time eval"),
            None,
        ),
        ExprKind::ComptimeIf { .. } => CapabilityRow::new(
            "ExprKind", "ComptimeIf",
            C::full(), C::na("folded at comptime before MIR"), C::na("folded at comptime"),
            C::na("folded at comptime"), C::na("folded before LLVM"), C::na("folded before JIT"),
            C::na("folded before Wasm"), C::na("folded before TV"), C::na("compile-time branch"),
            None,
        ),
        ExprKind::ComptimeFor { .. } => CapabilityRow::new(
            "ExprKind", "ComptimeFor",
            C::full(), C::na("unrolled at comptime before MIR"), C::na("unrolled at comptime"),
            C::na("unrolled at comptime"), C::na("unrolled before LLVM"), C::na("unrolled before JIT"),
            C::na("unrolled before Wasm"), C::na("unrolled before TV"), C::na("compile-time loop"),
            None,
        ),
        ExprKind::MacroCall { .. } => CapabilityRow::new(
            "ExprKind", "MacroCall",
            C::full(), C::na("expanded before MIR"), C::na("expanded before MIR M5"),
            C::na("expanded before proof audit"), C::na("expanded before LLVM"), C::na("expanded before JIT"),
            C::na("expanded before Wasm"), C::na("expanded before TV"), C::na("expanded before codegen"),
            None,
        ),
        ExprKind::QuoteExpr(_) => CapabilityRow::new(
            "ExprKind", "QuoteExpr",
            C::full(), C::na("macro-time AST fragment"), C::na("macro-time AST fragment"),
            C::na("macro-time AST fragment"), C::na("macro-time only"), C::na("macro-time only"),
            C::na("macro-time only"), C::na("macro-time only"), C::na("macro-time only"),
            None,
        ),
        ExprKind::QuoteItems(_) => CapabilityRow::new(
            "ExprKind", "QuoteItems",
            C::full(), C::na("macro-time AST fragment"), C::na("macro-time AST fragment"),
            C::na("macro-time AST fragment"), C::na("macro-time only"), C::na("macro-time only"),
            C::na("macro-time only"), C::na("macro-time only"), C::na("macro-time only"),
            None,
        ),
        ExprKind::If { .. } => CapabilityRow::new(
            "ExprKind", "If",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("control flow"),
            Some(("pub pure fn e_if(x Int where self >= -100 && self <= 100) Int ensures result >= 0 { if x < 0 { -x } else { x } }\n", "e_if")),
        ),
        ExprKind::Match { .. } => CapabilityRow::new(
            "ExprKind", "Match",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::partial("MVP WasmDirect omits match (use LLVM wasm32 AOT)"),
            C::full(), C::na("pattern dispatch"),
            Some(("pub pure fn e_match(x Int) Int ensures result >= 0 && result <= 2 { match x { 0 => 0\n 1 => 1\n _ => 2 } }\n", "e_match")),
        ),
        ExprKind::Block(_) => CapabilityRow::new(
            "ExprKind", "Block",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("lexical scope"),
            None,
        ),
        ExprKind::Await(_) => CapabilityRow::new(
            "ExprKind", "Await",
            C::full(),
            C::partial("async coroutine suspension excluded from synchronous MIR"),
            C::partial("structured concurrency checked by AST + L2 DPOR model checker"),
            C::na("async suspension point"),
            C::full(), C::full(),
            C::na("MVP WasmDirect is synchronous"),
            C::na("async state machine outside scalar TV"),
            C::na("async suspension"),
            None,
        ),
        ExprKind::Old(_) => CapabilityRow::new(
            "ExprKind", "Old",
            C::full(), C::na("spec-only expression"), C::full(), C::full(),
            C::na("0-byte erased before LLVM"), C::na("0-byte erased before JIT"),
            C::na("0-byte erased before Wasm"), C::na("0-byte erased before TV"),
            C::na("specification pre-state in Z"),
            None,
        ),
        ExprKind::Quantifier { .. } => CapabilityRow::new(
            "ExprKind", "Quantifier (forall/exists)",
            C::full(), C::na("spec-only expression"),
            C::partial("bounded integer quantifiers supported in AST L0/L1 SMT; MIR M5 quantifier lifting planned"),
            C::partial("unrolled bounded quantifiers produce L0 witnesses; unbounded quantifiers go to L1 SMT"),
            C::na("0-byte erased before LLVM"), C::na("0-byte erased before JIT"),
            C::na("0-byte erased before Wasm"), C::na("0-byte erased before TV"),
            C::na("specification quantifier in Z"),
            None,
        ),
        ExprKind::UnitValue { .. } => CapabilityRow::new(
            "ExprKind", "UnitValue (SI units)",
            C::full(),
            C::partial("SI unit literals desugar to scaled Int"),
            C::partial("dimensional unit checking enforced in AST verifier"),
            C::full(), C::full(), C::full(),
            C::partial("desugared before codegen"),
            C::partial("verified as underlying Int"),
            C::full(),
            None,
        ),
    }
}

fn all_expr_kind_samples() -> Vec<ExprKind> {
    vec![
        ExprKind::Int(0),
        ExprKind::Float(0.0),
        ExprKind::Bool(true),
        ExprKind::Str("".into()),
        ExprKind::Ident("x".into()),
        ExprKind::Binary { op: BinOp::Add, left: Box::new(dummy_expr()), right: Box::new(dummy_expr()) },
        ExprKind::Unary { op: UnOp::Neg, expr: Box::new(dummy_expr()) },
        ExprKind::Call { callee: Box::new(dummy_expr()), args: vec![] },
        ExprKind::GenericInst { expr: Box::new(dummy_expr()), type_args: vec![] },
        ExprKind::Field { target: Box::new(dummy_expr()), field: "f".into() },
        ExprKind::TupleIndex { target: Box::new(dummy_expr()), index: 0 },
        ExprKind::Index { target: Box::new(dummy_expr()), index: Box::new(dummy_expr()) },
        ExprKind::Try(Box::new(dummy_expr())),
        ExprKind::Range { start: Box::new(dummy_expr()), end: Box::new(dummy_expr()) },
        ExprKind::Lambda { params: vec![], ret_ty: None, body: Box::new(dummy_expr()) },
        ExprKind::RecordLit { name: "R".into(), version: None, fields: vec![] },
        ExprKind::RecordUpdate { name: "R".into(), version: None, base: Box::new(dummy_expr()), fields: vec![] },
        ExprKind::Tuple(vec![]),
        ExprKind::List(vec![]),
        ExprKind::ArrayRepeat { value: Box::new(dummy_expr()), len: 1 },
        ExprKind::Cast { expr: Box::new(dummy_expr()), ty: dummy_ty() },
        ExprKind::TryCast { expr: Box::new(dummy_expr()), ty: dummy_ty() },
        ExprKind::Unsafe(dummy_block()),
        ExprKind::Comptime(dummy_block()),
        ExprKind::ComptimeIf { cond: Box::new(dummy_expr()), then_block: dummy_block(), else_branch: None },
        ExprKind::ComptimeFor { binding: "i".into(), iter: Box::new(dummy_expr()), body: dummy_block() },
        ExprKind::MacroCall { name: "m".into(), args: vec![] },
        ExprKind::QuoteExpr(dummy_block()),
        ExprKind::QuoteItems(vec![]),
        ExprKind::If { cond: Box::new(dummy_expr()), then_block: dummy_block(), else_branch: None },
        ExprKind::Match { scrutinee: Box::new(dummy_expr()), arms: vec![] },
        ExprKind::Block(dummy_block()),
        ExprKind::Await(Box::new(dummy_expr())),
        ExprKind::Old(Box::new(dummy_expr())),
        ExprKind::Quantifier { is_forall: true, var: "i".into(), var_ty: None, triggers: vec![], lo: Box::new(dummy_expr()), hi: Box::new(dummy_expr()), body: Box::new(dummy_expr()) },
        ExprKind::UnitValue { value: 1, unit: "ms".into() },
    ]
}

// =========================================================================
// 7. Exhaustive `Pattern` (11 variants)
// =========================================================================

pub fn classify_pattern(pat: &Pattern) -> CapabilityRow {
    use CoverageStatus as C;
    match pat {
        Pattern::Wildcard(_) => CapabilityRow::new("Pattern", "Wildcard (_)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits match"), C::full(), C::na("pattern"), None),
        Pattern::Int(_, _) => CapabilityRow::new("Pattern", "Int", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits match"), C::full(), C::na("pattern"), None),
        Pattern::Bool(_, _) => CapabilityRow::new("Pattern", "Bool", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits match"), C::full(), C::na("pattern"), None),
        Pattern::Str(_, _) => CapabilityRow::new("Pattern", "Str", C::full(), C::full(), C::partial("MIR M5 treats Text opaquely"), C::na("string equality"), C::full(), C::full(), C::partial("MVP WasmDirect omits strings/match"), C::partial("string match outside scalar TV"), C::na("pattern"), None),
        Pattern::Ident(_, _) => CapabilityRow::new("Pattern", "Ident", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits match"), C::full(), C::na("pattern"), None),
        Pattern::Variant { .. } => CapabilityRow::new("Pattern", "Variant", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits enums"), C::full(), C::na("pattern"), None),
        Pattern::VariantMulti { .. } => CapabilityRow::new("Pattern", "VariantMulti", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits enums"), C::full(), C::na("pattern"), None),
        Pattern::Tuple(_, _) => CapabilityRow::new("Pattern", "Tuple", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits tuples"), C::partial("tuple match outside scalar TV"), C::na("pattern"), None),
        Pattern::Record { .. } => CapabilityRow::new("Pattern", "Record", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits records"), C::partial("record match outside scalar TV"), C::na("pattern"), None),
        Pattern::Range { .. } => CapabilityRow::new("Pattern", "Range", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits match"), C::full(), C::na("pattern"), None),
        Pattern::Bind { .. } => CapabilityRow::new("Pattern", "Bind (@)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::partial("MVP WasmDirect omits match"), C::partial("bind pattern outside scalar TV"), C::na("pattern"), None),
    }
}

fn all_pattern_samples() -> Vec<Pattern> {
    let sp = dummy_span();
    vec![
        Pattern::Wildcard(sp),
        Pattern::Int(0, sp),
        Pattern::Bool(true, sp),
        Pattern::Str("".into(), sp),
        Pattern::Ident("x".into(), sp),
        Pattern::Variant { name: "None".into(), binding: None, span: sp },
        Pattern::VariantMulti { name: "V".into(), patterns: vec![], span: sp },
        Pattern::Tuple(vec![], sp),
        Pattern::Record { name: "R".into(), fields: vec![], has_rest: false, span: sp },
        Pattern::Range { start: 0, end: 10, inclusive: true, span: sp },
        Pattern::Bind { name: "b".into(), pat: Box::new(Pattern::Wildcard(sp)), span: sp },
    ]
}

// =========================================================================
// 8. Exhaustive `BinOp` (21 variants)
// =========================================================================

pub fn classify_binop(op: BinOp) -> CapabilityRow {
    use CoverageStatus as C;
    match op {
        BinOp::Or => CapabilityRow::new("BinOp", "Or (||)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("boolean short-circuit"), Some(("pub pure fn b_or(a Bool, b Bool) Bool ensures result == (a || b) { a || b }\n", "b_or"))),
        BinOp::And => CapabilityRow::new("BinOp", "And (&&)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("boolean short-circuit"), Some(("pub pure fn b_and(a Bool, b Bool) Bool ensures result == (a && b) { a && b }\n", "b_and"))),
        BinOp::Implies => CapabilityRow::new("BinOp", "Implies (=>)", C::full(), C::na("specification implication"), C::full(), C::full(), C::na("spec-only operator"), C::na("spec-only operator"), C::na("spec-only operator"), C::na("spec-only operator"), C::na("boolean implication"), None),
        BinOp::Eq => CapabilityRow::new("BinOp", "Eq (==)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("comparison"), Some(("pub pure fn b_eq(a Int, b Int) Bool ensures result == (a == b) { a == b }\n", "b_eq"))),
        BinOp::Ne => CapabilityRow::new("BinOp", "Ne (!=)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("comparison"), Some(("pub pure fn b_ne(a Int, b Int) Bool ensures result == (a != b) { a != b }\n", "b_ne"))),
        BinOp::Lt => CapabilityRow::new("BinOp", "Lt (<)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("comparison"), Some(("pub pure fn b_lt(a Int, b Int) Bool ensures result == (a < b) { a < b }\n", "b_lt"))),
        BinOp::Le => CapabilityRow::new("BinOp", "Le (<=)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("comparison"), Some(("pub pure fn b_le(a Int, b Int) Bool ensures result == (a <= b) { a <= b }\n", "b_le"))),
        BinOp::Gt => CapabilityRow::new("BinOp", "Gt (>)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("comparison"), Some(("pub pure fn b_gt(a Int, b Int) Bool ensures result == (a > b) { a > b }\n", "b_gt"))),
        BinOp::Ge => CapabilityRow::new("BinOp", "Ge (>=)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("comparison"), Some(("pub pure fn b_ge(a Int, b Int) Bool ensures result == (a >= b) { a >= b }\n", "b_ge"))),
        BinOp::Add => CapabilityRow::new("BinOp", "Add (+)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn b_add(a Int, b Int) Int requires a >= -100 && a <= 100 && b >= -100 && b <= 100 ensures result == a + b { a + b }\n", "b_add"))),
        BinOp::Sub => CapabilityRow::new("BinOp", "Sub (-)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn b_sub(a Int, b Int) Int requires a >= -100 && a <= 100 && b >= -100 && b <= 100 ensures result == a - b { a - b }\n", "b_sub"))),
        BinOp::Mul => CapabilityRow::new("BinOp", "Mul (*)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn b_mul(a Int, b Int) Int requires a >= -100 && a <= 100 && b >= -100 && b <= 100 ensures result == a * b { a * b }\n", "b_mul"))),
        BinOp::Div => CapabilityRow::new("BinOp", "Div (/)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn b_div(a Int) Int requires a >= 0 && a <= 100 ensures result >= 0 && result <= 50 { a / 2 }\n", "b_div"))),
        BinOp::Mod => CapabilityRow::new("BinOp", "Mod (%)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn b_mod(a Int) Int requires a >= 0 && a <= 100 ensures result >= 0 && result < 4 { a % 4 }\n", "b_mod"))),
        BinOp::MatMul => CapabilityRow::new("BinOp", "MatMul (@)", C::full(), C::partial("Matrix/Tensor GPU operator lowered via runtime/GPU pipeline"), C::na("dimension-checked statically in AST verifier"), C::full(), C::full(), C::full(), C::na("GPU/BLAS matmul omitted in MVP WasmDirect"), C::na("external BLAS/GPU dispatch"), C::na("floating-point matrix op"), None),
        BinOp::Concat => CapabilityRow::new("BinOp", "Concat (++)", C::full(), C::full(), C::partial("MIR lowers Concat; M5 models strings/lists opaquely"), C::na("string/list concat"), C::full(), C::full(), C::partial("MVP WasmDirect omits heap strings/lists"), C::partial("heap concat outside scalar TV"), C::na("concatenation"), None),
        BinOp::BitOr => CapabilityRow::new("BinOp", "BitOr (|)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("bitwise OR cannot overflow"), Some(("pub pure fn b_bor(a Int, b Int) Int requires a >= 0 && a <= 15 && b >= 0 && b <= 15 ensures result >= 0 { a | b }\n", "b_bor"))),
        BinOp::BitXor => CapabilityRow::new("BinOp", "BitXor (^)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("bitwise XOR cannot overflow"), Some(("pub pure fn b_bxor(a Int) Int ensures result == 0 { a ^ a }\n", "b_bxor"))),
        BinOp::BitAnd => CapabilityRow::new("BinOp", "BitAnd (&)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("bitwise AND cannot overflow"), Some(("pub pure fn b_band(a Int) Int ensures result >= 0 && result <= 15 { a & 15 }\n", "b_band"))),
        BinOp::Shl => CapabilityRow::new("BinOp", "Shl (<<)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn b_shl(a Int where self >= 0 && self <= 100) Int ensures result >= 0 { a << 1 }\n", "b_shl"))),
        BinOp::Shr => CapabilityRow::new("BinOp", "Shr (>>)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn b_shr(a Int where self >= 0 && self <= 100) Int ensures result >= 0 && result <= 50 { a >> 1 }\n", "b_shr"))),
    }
}

pub const ALL_BINOPS: [BinOp; 21] = [
    BinOp::Or, BinOp::And, BinOp::Implies,
    BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge,
    BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Mod,
    BinOp::MatMul, BinOp::Concat,
    BinOp::BitOr, BinOp::BitXor, BinOp::BitAnd, BinOp::Shl, BinOp::Shr,
];

// =========================================================================
// 9. Exhaustive `UnOp` (3 variants)
// =========================================================================

pub fn classify_unop(op: UnOp) -> CapabilityRow {
    use CoverageStatus as C;
    match op {
        UnOp::Neg => CapabilityRow::new("UnOp", "Neg (-)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), Some(("pub pure fn u_neg(x Int where self >= -100 && self <= 100) Int ensures result == -x { -x }\n", "u_neg"))),
        UnOp::Not => CapabilityRow::new("UnOp", "Not (!)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("boolean negation"), Some(("pub pure fn u_not(b Bool) Bool ensures result == !b { !b }\n", "u_not"))),
        UnOp::BitNot => CapabilityRow::new("UnOp", "BitNot (~)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("bitwise complement cannot overflow"), Some(("pub pure fn u_bnot(x Int where self >= 0 && self <= 1000) Int ensures result == x { ~~x }\n", "u_bnot"))),
    }
}

pub const ALL_UNOPS: [UnOp; 3] = [UnOp::Neg, UnOp::Not, UnOp::BitNot];

// =========================================================================
// 10. Exhaustive `MirInst` (25 variants) & `MirTerminator` (4 variants)
// =========================================================================

pub fn classify_mir_inst(inst: &MirInst) -> CapabilityRow {
    use CoverageStatus as C;
    match inst {
        MirInst::ConstInt { .. } => CapabilityRow::new("MirInst", "ConstInt", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("const"), None),
        MirInst::ConstFloat { .. } => CapabilityRow::new("MirInst", "ConstFloat", C::na("IR node"), C::full(), C::partial("M5 f64 subset"), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("const"), None),
        MirInst::ConstBool { .. } => CapabilityRow::new("MirInst", "ConstBool", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("const"), None),
        MirInst::ConstText { .. } => CapabilityRow::new("MirInst", "ConstText", C::na("IR node"), C::full(), C::partial("opaque in M5"), C::na("IR"), C::partial("AST->LLVM fallback"), C::na("AST->JIT"), C::na("AST->Wasm"), C::partial("scalar TV"), C::na("const"), None),
        MirInst::ConstUnit { .. } => CapabilityRow::new("MirInst", "ConstUnit", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("const"), None),
        MirInst::LoadLocal { .. } => CapabilityRow::new("MirInst", "LoadLocal", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("slot load"), None),
        MirInst::StoreLocal { .. } => CapabilityRow::new("MirInst", "StoreLocal", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("slot store"), None),
        MirInst::UnaryOp { .. } => CapabilityRow::new("MirInst", "UnaryOp", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::full(), None),
        MirInst::BinOp { .. } => CapabilityRow::new("MirInst", "BinOp", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::full(), None),
        MirInst::LoadIndex { .. } => CapabilityRow::new("MirInst", "LoadIndex", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("bounds flag"), None),
        MirInst::StoreIndex { .. } => CapabilityRow::new("MirInst", "StoreIndex", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("bounds flag"), None),
        MirInst::CastInt { .. } => CapabilityRow::new("MirInst", "CastInt", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("explicit cast"), None),
        MirInst::AllocRecord { .. } => CapabilityRow::new("MirInst", "AllocRecord", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("alloc"), None),
        MirInst::AllocEnum { .. } => CapabilityRow::new("MirInst", "AllocEnum", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("alloc"), None),
        MirInst::EnumTagEq { .. } => CapabilityRow::new("MirInst", "EnumTagEq", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("tag test"), None),
        MirInst::EnumFieldLoad { .. } => CapabilityRow::new("MirInst", "EnumFieldLoad", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("field load"), None),
        MirInst::AllocTuple { .. } => CapabilityRow::new("MirInst", "AllocTuple", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::partial("tuple TV"), C::na("alloc"), None),
        MirInst::TupleLoad { .. } => CapabilityRow::new("MirInst", "TupleLoad", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::partial("tuple TV"), C::na("field load"), None),
        MirInst::AllocList { .. } => CapabilityRow::new("MirInst", "AllocList", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("alloc"), None),
        MirInst::FieldLoad { .. } => CapabilityRow::new("MirInst", "FieldLoad", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("field load"), None),
        MirInst::FieldStore { .. } => CapabilityRow::new("MirInst", "FieldStore", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("field store"), None),
        MirInst::Call { .. } => CapabilityRow::new("MirInst", "Call", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("call"), None),
        MirInst::MethodCall { .. } => CapabilityRow::new("MirInst", "MethodCall", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::partial("AST->LLVM fallback"), C::na("AST->JIT"), C::na("AST->Wasm"), C::partial("method TV"), C::na("method call"), None),
        MirInst::RcMove { .. } => CapabilityRow::new("MirInst", "RcMove", C::na("IR node"), C::full(), C::na("RC lifetime annotation"), C::na("IR"), C::full(), C::full(), C::na("scalar Wasm"), C::na("memory management"), C::na("RC move"), None),
        MirInst::Unsupported { .. } => CapabilityRow::new("MirInst", "Unsupported (Fail-Closed sentinel)", C::na("IR sentinel"), C::full(), C::full(), C::na("Fail-Closed sentinel"), C::na("never emitted"), C::na("never emitted"), C::na("never emitted"), C::na("Fail-Closed sentinel"), C::na("Fail-Closed sentinel"), None),
    }
}

fn all_mir_inst_samples() -> Vec<MirInst> {
    let v = MirVal(0);
    vec![
        MirInst::ConstInt { dst: v, val: 0 },
        MirInst::ConstFloat { dst: v, val: 0.0 },
        MirInst::ConstBool { dst: v, val: true },
        MirInst::ConstText { dst: v, val: "".into() },
        MirInst::ConstUnit { dst: v },
        MirInst::LoadLocal { dst: v, name: "x".into(), ty: MirType::Int, is_last_use_move: false, node_id: Default::default() },
        MirInst::StoreLocal { name: "x".into(), val: v },
        MirInst::UnaryOp { dst: v, op: "Neg".into(), operand: v, ty: MirType::Int },
        MirInst::BinOp { dst: v, op: "Add".into(), lhs: v, rhs: v, ty: MirType::Int, proved_no_overflow: false },
        MirInst::LoadIndex { dst: v, target: v, index: v, proved_in_bounds: false },
        MirInst::StoreIndex { target: "xs".into(), index: v, val: v, proved_in_bounds: false },
        MirInst::CastInt { dst: v, operand: v, bits: 8, signed: false },
        MirInst::AllocRecord { dst: v, record: "R".into(), fields: vec![], stack_promoted: false, reuse_from: None },
        MirInst::AllocEnum { dst: v, enum_name: "E".into(), variant: "V".into(), fields: vec![] },
        MirInst::EnumTagEq { dst: v, target: v, variant: "V".into() },
        MirInst::EnumFieldLoad { dst: v, target: v, index: 0, ty: MirType::Int },
        MirInst::AllocTuple { dst: v, elems: vec![] },
        MirInst::TupleLoad { dst: v, target: v, index: 0, ty: MirType::Int },
        MirInst::AllocList { dst: v, elems: vec![] },
        MirInst::FieldLoad { dst: v, target: v, field: "f".into(), ty: MirType::Int },
        MirInst::FieldStore { dst: v, target: v, field: "f".into(), val: v },
        MirInst::Call { dst: v, callee: "f".into(), args: vec![], ty: MirType::Int },
        MirInst::MethodCall { dst: v, receiver: v, method: "m".into(), args: vec![], ty: MirType::Int, inout_slot: None, inout_field: None },
        MirInst::RcMove { var: "x".into(), node_id: Default::default() },
        MirInst::Unsupported { dst: v, reason: "sentinel".into() },
    ]
}

pub fn classify_mir_terminator(term: &MirTerminator) -> CapabilityRow {
    use CoverageStatus as C;
    match term {
        MirTerminator::Jump { .. } => CapabilityRow::new("MirTerminator", "Jump", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("CFG"), None),
        MirTerminator::Branch { .. } => CapabilityRow::new("MirTerminator", "Branch", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("CFG"), None),
        MirTerminator::Return(_) => CapabilityRow::new("MirTerminator", "Return", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("CFG"), None),
        MirTerminator::Unreachable => CapabilityRow::new("MirTerminator", "Unreachable", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::na("AST->JIT"), C::na("AST->Wasm"), C::full(), C::na("CFG"), None),
    }
}

fn all_mir_terminator_samples() -> Vec<MirTerminator> {
    vec![
        MirTerminator::Jump { target: BlockId(0), args: vec![] },
        MirTerminator::Branch { cond: MirVal(0), then_bb: BlockId(0), then_args: vec![], else_bb: BlockId(0), else_args: vec![] },
        MirTerminator::Return(None),
        MirTerminator::Unreachable,
    ]
}

// =========================================================================
// 11. Exhaustive `KernelRule` (13 variants — audited by Rust + Python + Taut!)
// =========================================================================

pub fn classify_kernel_rule(rule: &KernelRule) -> CapabilityRow {
    use CoverageStatus as C;
    match rule {
        KernelRule::IntervalContains { .. } => CapabilityRow::new("KernelRule", "IntervalContains", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::IntervalAdd { .. } => CapabilityRow::new("KernelRule", "IntervalAdd", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::CongruenceAdd { .. } => CapabilityRow::new("KernelRule", "CongruenceAdd", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::LinearCombination { .. } => CapabilityRow::new("KernelRule", "LinearCombination", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::BoundsIndexSafe { .. } => CapabilityRow::new("KernelRule", "BoundsIndexSafe", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::OctagonTriangle { .. } => CapabilityRow::new("KernelRule", "OctagonTriangle", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::InductionTermination { .. } => CapabilityRow::new("KernelRule", "InductionTermination", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::EqualSubst { .. } => CapabilityRow::new("KernelRule", "EqualSubst", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::FarkasUnsat { .. } => CapabilityRow::new("KernelRule", "FarkasUnsat (3-way Rust+Py+Taut)", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::EufUnsat { .. } => CapabilityRow::new("KernelRule", "EufUnsat (3-way Rust+Py+Taut)", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::BvBoundsUnsat { .. } => CapabilityRow::new("KernelRule", "BvBoundsUnsat (3-way Rust+Py+Taut)", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::ResolutionUnsat { .. } => CapabilityRow::new("KernelRule", "ResolutionUnsat (3-way Rust+Py+Taut)", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::AletheUnsat { .. } => CapabilityRow::new("KernelRule", "AletheUnsat (3-way Rust+Py+Taut L1 zero-solver)", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
        KernelRule::SmtCertIntegrity { .. } => CapabilityRow::new("KernelRule", "SmtCertIntegrity (L1 SHA-256 + Alethe)", C::full(), C::na("proof rule"), C::na("proof rule"), C::full(), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("0-byte proof"), C::na("proof rule"), None),
    }
}

fn all_kernel_rule_samples() -> Vec<KernelRule> {
    vec![
        KernelRule::IntervalContains { lo: 0, hi: 1, req_lo: Some(0), req_hi: Some(1) },
        KernelRule::IntervalAdd { a_lo: 0, a_hi: 1, b_lo: 0, b_hi: 1, sum_lo: 0, sum_hi: 2 },
        KernelRule::CongruenceAdd { modulus: 2, r1: 1, r2: 1, r_out: 0 },
        KernelRule::LinearCombination { coeffs: vec![1], lhs_vals: vec![1], rhs_bound: 1, cmp: KernelCmp::Eq },
        KernelRule::BoundsIndexSafe { idx_lo: 0, idx_hi: 0, len_lo: 1 },
        KernelRule::OctagonTriangle { xy_hi: 1, yz_hi: 1, xz_hi: 2 },
        KernelRule::InductionTermination { base_ok: true, measure_init: 2, measure_after: 1 },
        KernelRule::EqualSubst { lhs: "a".into(), rhs: "b".into(), template: "f(a)".into(), substituted: "f(b)".into() },
        KernelRule::FarkasUnsat { constraints: vec![], multipliers: vec![] },
        KernelRule::EufUnsat { equalities: vec![], diseq: ("a".into(), "b".into()) },
        KernelRule::BvBoundsUnsat { bits: 8, signed: false, op: KernelBvOp::Add, a_lo: 0, a_hi: 1, b_lo: 0, b_hi: 1, out_lo: 0, out_hi: 2, require_no_wrap: true, forbid_lo: None, forbid_hi: None, a_mask: None, b_mask: None },
        KernelRule::ResolutionUnsat { clauses: vec![], rup_lemmas: vec![] },
        KernelRule::AletheUnsat { premises: vec![], script: String::new() },
        KernelRule::SmtCertIntegrity { smt_file: "vc.smt2".into(), sha256: "0".repeat(64) },
    ]
}

// =========================================================================
// 12. Combinatorial `ScalarKind × Op` Matrix (144 Int + 44 Float = 188 cells)
// =========================================================================

pub fn build_scalar_op_matrix() -> Vec<ScalarOpCell> {
    use CoverageStatus as C;
    let mut out = Vec::new();
    let int_ops: [(&str, bool); 18] = [
        ("+", true), ("-", true), ("*", true), ("/", true), ("%", true),
        ("&", false), ("|", false), ("^", false), ("<<", true), (">>", true),
        ("unary -", true), ("unary ~", false),
        ("+=", true), ("-=", true), ("*=", true), ("/=", true), ("<<=", true), (">>=", true),
    ];
    for sk in ALL_SCALAR_KINDS.iter().copied().filter(|k| k.is_int()) {
        for &(op, has_ov) in &int_ops {
            let ov_status = if !has_ov {
                C::na("bitwise op cannot overflow")
            } else if sk.is_unsigned() && matches!(op, "/" | "%" | "/=") {
                C::na("unsigned div/rem cannot overflow (div-by-zero checked separately)")
            } else {
                C::full()
            };
            let mir_status = C::full();
            out.push(ScalarOpCell {
                scalar: format!("{:?}", sk),
                op: op.to_string(),
                ast_verify: C::full(),
                overflow_guard: ov_status,
                mir_oracle: mir_status,
                cranelift_jit: C::full(),
                llvm_aot: C::full(),
                wasm_direct: C::full(),
            });
        }
    }
    let float_ops = ["+", "-", "*", "/", "==", "!=", "<", "<=", ">", ">=", "unary -"];
    for sk in ALL_SCALAR_KINDS.iter().copied().filter(|k| k.is_float()) {
        let is_half = matches!(sk, ScalarKind::F16 | ScalarKind::BF16);
        for &op in &float_ops {
            out.push(ScalarOpCell {
                scalar: format!("{:?}", sk),
                op: op.to_string(),
                ast_verify: if is_half { C::partial("F16/BF16 uses F32 promotion in QF_FP SMT") } else { C::full() },
                overflow_guard: C::na("IEEE-754 float uses finiteness/NaN refinements"),
                mir_oracle: if is_half { C::partial("promoted to f64 in MIR") } else { C::full() },
                cranelift_jit: C::full(),
                llvm_aot: C::full(),
                wasm_direct: if is_half { C::partial("MVP WasmDirect supports F32/F64 (use LLVM wasm32 AOT)") } else { C::full() },
            });
        }
    }
    out
}

// =========================================================================
// 13. Cross-Cutting Verification Properties × Proof Tiers Matrix
// =========================================================================

pub fn build_verification_property_matrix() -> Vec<VerificationPropertyRow> {
    use CoverageStatus as C;
    vec![
        VerificationPropertyRow {
            property: "Linear & Interval Refinement Types (`where`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::full(),
            l2_modelcheck: C::na("static"),
            l3_dep_kernel: C::full(),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Checked Integer Overflow (All 8 Widths) & Ghost Z Separation".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::full(),
            l2_modelcheck: C::full(),
            l3_dep_kernel: C::full(),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Array/List Bounds Safety & Bounds-Check Elision".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::full(),
            l2_modelcheck: C::full(),
            l3_dep_kernel: C::full(),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Loop Invariants & Well-Founded Termination (`decreases`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::full(),
            l2_modelcheck: C::na("static induction"),
            l3_dep_kernel: C::full(),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Algebraic Data Types (`Record`, `Enum`, `Option`, `Result`, `Tuple`, `List[Record]`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::full(),
            l2_modelcheck: C::full(),
            l3_dep_kernel: C::full(),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "IEEE-754 Floating Point (`Float32`, `Float64`, `is_finite`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::partial("constant/interval bounds certified; full IEEE-754 uses L1 QF_FP"),
            l1_smt: C::full(),
            l1_alethe: C::partial("Alethe zero-solver checker covers QF_LIA/EUF/Prop; IEEE-754 QF_FP uses Z3/cvc5 L1"),
            l2_modelcheck: C::na("static"),
            l3_dep_kernel: C::na("FP"),
            mir_m5: C::partial("f64 subset"),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Post-O2 LLVM Optimization Equivalence (Alive2-style TV)".into(),
            l0_fast: C::na("backend"),
            l0_kernel_cert: C::na("backend"),
            l1_smt: C::full(),
            l1_alethe: C::na("backend"),
            l2_modelcheck: C::na("backend"),
            l3_dep_kernel: C::na("backend"),
            mir_m5: C::na("backend"),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Single-Source MIR -> LLVM AOT Codegen".into(),
            l0_fast: C::na("codegen"),
            l0_kernel_cert: C::na("codegen"),
            l1_smt: C::na("codegen"),
            l1_alethe: C::na("codegen"),
            l2_modelcheck: C::na("codegen"),
            l3_dep_kernel: C::na("codegen"),
            mir_m5: C::full(),
            llvm_tv: C::partial("live by default for pure scalar, control-flow, float, stack-record, stack-tuple, stack-enum & local-list fns; RC/async/FFI fail-closed to AST emitter"),
        },
        VerificationPropertyRow {
            property: "Concurrency, Distributed Protocols & Fair Liveness (DPOR/TLA+/Quint)".into(),
            l0_fast: C::na("state-space"),
            l0_kernel_cert: C::na("state-space"),
            l1_smt: C::full(),
            l1_alethe: C::na("modelcheck"),
            l2_modelcheck: C::full(),
            l3_dep_kernel: C::na("modelcheck"),
            mir_m5: C::na("protocol"),
            llvm_tv: C::na("protocol"),
        },
        VerificationPropertyRow {
            property: "GPU Tile/Graph Safety & Workgroup Shared-Memory Race Freedom".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::na("GPU"),
            l2_modelcheck: C::na("GPU"),
            l3_dep_kernel: C::na("GPU"),
            mir_m5: C::na("GPU"),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Dependent Type Theory, Custom `inductive` & `Type u` (`std.proof`)".into(),
            l0_fast: C::na("L3"),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::na("L3"),
            l2_modelcheck: C::na("L3"),
            l3_dep_kernel: C::full(),
            mir_m5: C::na("0-byte proof"),
            llvm_tv: C::na("0-byte proof"),
        },
        VerificationPropertyRow {
            property: "Self-Hosted Stage-3 Compiler Linear Proof Gate (Bit-Exact Stage3==Stage4)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::na("bootstrap"),
            l2_modelcheck: C::na("bootstrap"),
            l3_dep_kernel: C::na("bootstrap"),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Known-Bits Bitfield Disjointness & Zero-Truncation Narrowing (`D-21`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::na("QF_BV bitvector"),
            l2_modelcheck: C::na("static"),
            l3_dep_kernel: C::na("QF_BV"),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Linear Record In-Place Mutation (`inout self`) & Consumption Gate (`D-21`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::na("CFG linearity gate"),
            l1_smt: C::full(),
            l1_alethe: C::na("CFG linearity"),
            l2_modelcheck: C::na("static"),
            l3_dep_kernel: C::na("CFG linearity"),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Lexical-Scoped Zero-Copy FFI Slice Views (`E0808` Non-Escape, `D-19`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::na("lexical scope gate"),
            l1_smt: C::na("static escape gate"),
            l1_alethe: C::na("static"),
            l2_modelcheck: C::na("static"),
            l3_dep_kernel: C::na("static"),
            mir_m5: C::full(),
            llvm_tv: C::na("FFI boundary"),
        },
        VerificationPropertyRow {
            property: "Compact Narrow-Scalar POD Lists (`TAG_FLAT_POD_LIST`) & C-ABI Isolation (`D-19`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::na("layout/ABI"),
            l2_modelcheck: C::na("layout/ABI"),
            l3_dep_kernel: C::na("layout/ABI"),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
    ]
}

// =========================================================================
// 11b. Exhaustive `SimdKind` (7 variants — ZERO `_ =>` wildcards!)
// =========================================================================

pub fn classify_simd_kind(sk: SimdKind) -> CapabilityRow {
    use CoverageStatus as C;
    match sk {
        SimdKind::F16x8 => CapabilityRow::new(
            "SimdKind", "F16x8",
            C::full(),
            C::partial("SIMD vector intrinsics lower via LLVM/JIT vector ops"),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("Wasm SIMD128 uses scalar/f32 fallback for f16x8"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            None,
        ),
        SimdKind::F32x4 => CapabilityRow::new(
            "SimdKind", "F32x4",
            C::full(),
            C::partial("SIMD vector intrinsics lower via LLVM/JIT vector ops"),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(), C::full(),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            None,
        ),
        SimdKind::F32x8 => CapabilityRow::new(
            "SimdKind", "F32x8",
            C::full(),
            C::partial("SIMD vector intrinsics lower via LLVM/JIT vector ops"),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("256-bit vector splits to 2x128-bit in Wasm SIMD128"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            None,
        ),
        SimdKind::F64x4 => CapabilityRow::new(
            "SimdKind", "F64x4",
            C::full(),
            C::partial("SIMD vector intrinsics lower via LLVM/JIT vector ops"),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("256-bit vector splits to 2x128-bit in Wasm SIMD128"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            None,
        ),
        SimdKind::I32x4 => CapabilityRow::new(
            "SimdKind", "I32x4",
            C::full(),
            C::partial("SIMD vector intrinsics lower via LLVM/JIT vector ops"),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(), C::full(),
            C::na("vector intrinsics outside scalar TV"),
            C::na("explicit lane wrapping SIMD semantics"),
            None,
        ),
        SimdKind::I64x4 => CapabilityRow::new(
            "SimdKind", "I64x4",
            C::full(),
            C::partial("SIMD vector intrinsics lower via LLVM/JIT vector ops"),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("256-bit vector splits to 2x128-bit in Wasm SIMD128"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("explicit lane wrapping SIMD semantics"),
            None,
        ),
        SimdKind::U8x16 => CapabilityRow::new(
            "SimdKind", "U8x16",
            C::full(),
            C::partial("SIMD vector intrinsics lower via LLVM/JIT vector ops"),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(), C::full(),
            C::na("vector intrinsics outside scalar TV"),
            C::na("explicit lane wrapping SIMD semantics"),
            None,
        ),
    }
}

pub const ALL_SIMD_KINDS: [SimdKind; 7] = [
    SimdKind::F16x8,
    SimdKind::F32x4,
    SimdKind::F32x8,
    SimdKind::F64x4,
    SimdKind::I32x4,
    SimdKind::I64x4,
    SimdKind::U8x16,
];

// =========================================================================
// 14. Layered Completeness Auditor v2 Registries (`D-16`)
// =========================================================================

pub fn build_builtin_registry_summary() -> BuiltinRegistrySummary {
    let mut s = BuiltinRegistrySummary {
        total: BUILTIN_DECLS.len(),
        tier_core: 0,
        tier_gpu_kernel: 0,
        tier_std_intrinsic: 0,
        target_host_jit: 0,
        target_llvm_aot: 0,
        target_wasm32: 0,
        target_mir_eval: 0,
        target_gpu: 0,
        zero_target_anomalies: Vec::new(),
    };
    for decl in BUILTIN_DECLS {
        match decl.tier {
            BuiltinTier::Core => s.tier_core += 1,
            BuiltinTier::GpuKernel => s.tier_gpu_kernel += 1,
            BuiltinTier::StdIntrinsic => s.tier_std_intrinsic += 1,
        }
        if decl.targets.contains(TargetSupport::HOST_JIT) {
            s.target_host_jit += 1;
        }
        if decl.targets.contains(TargetSupport::LLVM_AOT) {
            s.target_llvm_aot += 1;
        }
        if decl.targets.contains(TargetSupport::WASM32) {
            s.target_wasm32 += 1;
        }
        if decl.targets.contains(TargetSupport::MIR_EVAL) {
            s.target_mir_eval += 1;
        }
        if decl.targets.contains(TargetSupport::GPU) {
            s.target_gpu += 1;
        }
        if decl.targets == TargetSupport::NONE {
            s.zero_target_anomalies.push(decl.name.to_string());
        }
    }
    s
}

pub fn build_attribute_families() -> Vec<AttributeFamilyRow> {
    vec![
        AttributeFamilyRow {
            namespace: "core".into(),
            source_module: "compiler built-in".into(),
            sample_attrs: vec!["@test".into(), "@inline".into(), "@cfg".into(), "@derive".into(), "@decreases".into(), "@deprecated".into()],
            comptime_checked: true,
            negative_control_e0216: false,
        },
        AttributeFamilyRow {
            namespace: "@gpu.*".into(),
            source_module: "std.gpu / std.nn.gpu".into(),
            sample_attrs: vec!["@gpu.kernel".into(), "@gpu.struct".into(), "@gpu.graph".into(), "@gpu.schedule".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@mem.*".into(),
            source_module: "std.mem".into(),
            sample_attrs: vec!["@mem.fip".into(), "@mem.arena".into(), "@mem.no_heap".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@ffi.*".into(),
            source_module: "std.ffi".into(),
            sample_attrs: vec!["@ffi.repr".into(), "@ffi.packed".into(), "@ffi.align".into(), "@ffi.export".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@verify.*".into(),
            source_module: "std.verify".into(),
            sample_attrs: vec!["@verify.model_check".into(), "@verify.checkfree".into(), "@verify.opaque".into(), "@verify.total".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@lock.*".into(),
            source_module: "std.lock".into(),
            sample_attrs: vec!["@lock.level".into(), "@lock.guard".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@sync.*".into(),
            source_module: "std.sync".into(),
            sample_attrs: vec!["@sync.role".into(), "@sync.stream".into(), "@sync.view".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@evolve.*".into(),
            source_module: "std.evolve".into(),
            sample_attrs: vec!["@evolve.version".into(), "@evolve.migrate".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@proof.*".into(),
            source_module: "std.proof".into(),
            sample_attrs: vec!["@proof.inductive".into(), "@proof.lemma".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@db.* / @ddl.*".into(),
            source_module: "std.db.ddl".into(),
            sample_attrs: vec!["@db.table".into(), "@ddl.primary_key".into(), "@ddl.index".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@web.*".into(),
            source_module: "packages/taut-web".into(),
            sample_attrs: vec!["@web.get".into(), "@web.post".into(), "@web.route".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
    ]
}

pub fn build_diagnostic_family_probes() -> Vec<DiagnosticFamilyProbe> {
    vec![
        DiagnosticFamilyProbe {
            family: "E01xx".into(),
            title: "Syntax & Retired Constructs (Parse Fail-Closed)".into(),
            expected_prefix: "E01".into(),
            probe_src: "pub fn bad_syntax() Int {\n    loop { break }\n    0\n}\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E02xx".into(),
            title: "Type Checking, Names & Unimported Domain Attrs (E0216)".into(),
            expected_prefix: "E02".into(),
            probe_src: "@gpu.kernel\npub fn missing_import(x Int) Int { x }\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E03xx".into(),
            title: "Pattern Exhaustiveness & Unreachable Match Arms (E0301/E0302)".into(),
            expected_prefix: "E03".into(),
            probe_src: "pub enum Light { Red\n Yellow\n Green }\npub fn bad_match(l Light) Int {\n    match l {\n        Light.Red => 1\n    }\n}\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E04xx".into(),
            title: "Contracts, Overflow, Bounds & Totality (E0412/E0433)".into(),
            expected_prefix: "E04".into(),
            probe_src: "pub pure fn ov_i8(a Int8, b Int8) Int8 requires a >= 100 && b >= 100 {\n    a + b\n}\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E05xx".into(),
            title: "Law of Exclusivity & Inout Aliasing (E0505)".into(),
            expected_prefix: "E05".into(),
            probe_src: "pub fn bump(inout x Int, inout y Int) { x += 1\n y += 1 }\npub fn bad_alias() Int {\n    var a = 1\n    bump(a, a)\n    a\n}\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E06xx".into(),
            title: "Purity, Effects, Checkfree & FFI Safety (E0610/E0622)".into(),
            expected_prefix: "E06".into(),
            probe_src: "pub pure fn impure_call(x Int) Int {\n    print(x)\n    x\n}\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E07xx".into(),
            title: "Ghost Non-Interference & Layer-3 Proof Isolation (E0703/E0750)".into(),
            expected_prefix: "E07".into(),
            probe_src: "pub proof fn missing_std_proof() {\n    by { trivial }\n}\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E08xx".into(),
            title: "Linear Resource Consumption & GPU Barrier/Race Safety (E0821/E0842)".into(),
            expected_prefix: "E08".into(),
            probe_src: "pub linear record Lease { id Int }\npub fn leak_lease() Int {\n    let l = Lease { id = 1 }\n    0\n}\n".into(),
        },
        DiagnosticFamilyProbe {
            family: "E09xx".into(),
            title: "Lock-Lattice, Topology & Protocol Safety (E0953)".into(),
            expected_prefix: "E09".into(),
            probe_src: "import std.lock\n@lock.lattice\npub enum Locks {\n    SessionLock\n    StorageTxnLock\n}\n@lock.acquires(\"StorageTxnLock\", \"SessionLock\")\npub fn bad_order(x Int) Int { x }\n".into(),
        },
    ]
}

pub fn build_gpu_backend_matrix() -> Vec<GpuBackendRow> {
    use CoverageStatus as C;
    vec![
        GpuBackendRow {
            capability: "Basic `@gpu.kernel` compute emission".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::full(),
            spirv: C::full(),
            rocm_hip: C::full(),
            stablehlo: C::full(),
        },
        GpuBackendRow {
            capability: "`@gpu.struct(std430)` POD layout & buffers".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::full(),
            spirv: C::full(),
            rocm_hip: C::full(),
            stablehlo: C::na("tensor-level IR"),
        },
        GpuBackendRow {
            capability: "Workgroup `gpu_shared` + barriers (`E0842`/`E0845`)".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::full(),
            spirv: C::full(),
            rocm_hip: C::full(),
            stablehlo: C::na("auto-scheduled by XLA"),
        },
        GpuBackendRow {
            capability: "Half/Mixed Precision (`Float16`, `BFloat16`, `Float32`)".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::partial("f16 requires shader-f16 extension; bf16 emulated"),
            spirv: C::full(),
            rocm_hip: C::full(),
            stablehlo: C::full(),
        },
        GpuBackendRow {
            capability: "Subgroup / Warp Reductions (`gpu_simd_add` / shuffle)".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::partial("subgroup extension or shared-memory fallback"),
            spirv: C::full(),
            rocm_hip: C::full(),
            stablehlo: C::full(),
        },
        GpuBackendRow {
            capability: "`@gpu.graph` Horizontal/Vertical SRAM Tile Fusion".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::partial("kernel-level WebGPU; tile fusion targets Metal/CUDA/TPU"),
            spirv: C::partial("auto-tiled GLSL compute"),
            rocm_hip: C::full(),
            stablehlo: C::full(),
        },
    ]
}

/// Scans `std/**/*.taut` under `workspace_root` to produce a deterministic `StdModuleLedger`.
pub fn scan_std_modules(workspace_root: &std::path::Path) -> StdModuleLedger {
    let std_dir = workspace_root.join("std");
    let mut paths = Vec::new();
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        if let Ok(rd) = std::fs::read_dir(dir) {
            for ent in rd.flatten() {
                let p = ent.path();
                if p.is_dir() {
                    walk(&p, out);
                } else if p.extension().and_then(|s| s.to_str()) == Some("taut") {
                    out.push(p);
                }
            }
        }
    }
    walk(&std_dir, &mut paths);
    paths.sort();

    let mut modules = Vec::with_capacity(paths.len());
    let mut with_tests = 0usize;
    let mut with_pub = 0usize;
    let mut with_docs = 0usize;
    for p in paths {
        let rel = p
            .strip_prefix(workspace_root)
            .unwrap_or(&p)
            .to_string_lossy()
            .replace('\\', "/");
        let text = std::fs::read_to_string(&p).unwrap_or_default();
        let has_tests = text.contains("@test");
        let has_pub_items = text.contains("\npub ") || text.starts_with("pub ");
        let has_doc_examples = text.contains("```taut") || text.contains("///");
        if has_tests {
            with_tests += 1;
        }
        if has_pub_items {
            with_pub += 1;
        }
        if has_doc_examples {
            with_docs += 1;
        }
        modules.push(StdModuleEntry {
            rel_path: rel,
            has_tests,
            has_pub_items,
            has_doc_examples,
        });
    }
    StdModuleLedger {
        total_modules: modules.len(),
        modules_with_tests: with_tests,
        modules_with_pub_items: with_pub,
        modules_with_doc_examples: with_docs,
        modules,
    }
}

/// Builds the complete, deterministic, compiler-enforced Capability & Completeness Report (v2).
pub fn build_completeness_report() -> CompletenessReport {
    let mut rows = Vec::new();
    for item in all_item_samples() {
        rows.push(classify_item(&item));
    }
    for ty in all_type_expr_samples() {
        rows.push(classify_type_expr(&ty));
    }
    for sk in ALL_SCALAR_KINDS {
        rows.push(classify_scalar_kind(sk));
    }
    for sk in ALL_SIMD_KINDS {
        rows.push(classify_simd_kind(sk));
    }
    for stmt in all_stmt_samples() {
        rows.push(classify_stmt(&stmt));
    }
    for op in ALL_ASSIGN_OPS {
        rows.push(classify_assign_op(op));
    }
    for ek in all_expr_kind_samples() {
        rows.push(classify_expr_kind(&ek));
    }
    for pat in all_pattern_samples() {
        rows.push(classify_pattern(&pat));
    }
    for op in ALL_BINOPS {
        rows.push(classify_binop(op));
    }
    for op in ALL_UNOPS {
        rows.push(classify_unop(op));
    }
    for inst in all_mir_inst_samples() {
        rows.push(classify_mir_inst(&inst));
    }
    for term in all_mir_terminator_samples() {
        rows.push(classify_mir_terminator(&term));
    }
    for rule in all_kernel_rule_samples() {
        rows.push(classify_kernel_rule(&rule));
    }

    let mut layer_scores: BTreeMap<String, LayerScore> = BTreeMap::new();
    let mut family_scores: BTreeMap<String, LayerScore> = BTreeMap::new();
    let mut open_items: Vec<GapEntry> = Vec::new();

    for row in &rows {
        let fam_entry = family_scores.entry(row.family.clone()).or_default();
        for &layer in &PipelineLayer::ALL {
            let status = row
                .cells
                .get(&layer)
                .expect("every CapabilityRow must populate all 9 layers");
            let lay_entry = layer_scores.entry(layer.label().to_string()).or_default();
            match status {
                CoverageStatus::Full => {
                    lay_entry.full += 1;
                    fam_entry.full += 1;
                }
                CoverageStatus::Partial(reason) => {
                    lay_entry.partial += 1;
                    fam_entry.partial += 1;
                    open_items.push(GapEntry {
                        section: row.family.clone(),
                        construct: row.variant.clone(),
                        layer: layer.label().to_string(),
                        severity: "PARTIAL".into(),
                        reason: reason.clone(),
                    });
                }
                CoverageStatus::Gap(reason) => {
                    lay_entry.gap += 1;
                    fam_entry.gap += 1;
                    open_items.push(GapEntry {
                        section: row.family.clone(),
                        construct: row.variant.clone(),
                        layer: layer.label().to_string(),
                        severity: "GAP".into(),
                        reason: reason.clone(),
                    });
                }
                CoverageStatus::NotApplicable(_) => {
                    lay_entry.na += 1;
                    fam_entry.na += 1;
                }
            }
        }
    }

    let scalar_op_matrix = build_scalar_op_matrix();
    for cell in &scalar_op_matrix {
        for (lname, st) in [
            ("AST Verify", &cell.ast_verify),
            ("Overflow Guard", &cell.overflow_guard),
            ("MIR Oracle", &cell.mir_oracle),
            ("Cranelift JIT", &cell.cranelift_jit),
            ("LLVM AOT", &cell.llvm_aot),
            ("Wasm Direct", &cell.wasm_direct),
        ] {
            if let Some(reason) = st.note() {
                if st.is_gap_or_partial() {
                    open_items.push(GapEntry {
                        section: "ScalarKind × Op".into(),
                        construct: format!("{} {}", cell.scalar, cell.op),
                        layer: lname.into(),
                        severity: st.short_badge().into(),
                        reason: reason.to_string(),
                    });
                }
            }
        }
    }

    let property_matrix = build_verification_property_matrix();
    for pr in &property_matrix {
        for (lname, st) in [
            ("L0 Fast", &pr.l0_fast),
            ("L0 Kernel Cert", &pr.l0_kernel_cert),
            ("L1 SMT", &pr.l1_smt),
            ("L1 Alethe", &pr.l1_alethe),
            ("L2 ModelCheck", &pr.l2_modelcheck),
            ("L3 DepKernel", &pr.l3_dep_kernel),
            ("MIR M5", &pr.mir_m5),
            ("LLVM TV", &pr.llvm_tv),
        ] {
            if let Some(reason) = st.note() {
                if st.is_gap_or_partial() {
                    open_items.push(GapEntry {
                        section: "Verification Property".into(),
                        construct: pr.property.clone(),
                        layer: lname.into(),
                        severity: st.short_badge().into(),
                        reason: reason.to_string(),
                    });
                }
            }
        }
    }

    let builtin_registry = build_builtin_registry_summary();
    let attribute_families = build_attribute_families();
    let diagnostic_families = build_diagnostic_family_probes();
    let gpu_backend_matrix = build_gpu_backend_matrix();
    let pairwise_summary = crate::pairwise::build_pairwise_summary();

    for gb in &gpu_backend_matrix {
        for (lname, st) in [
            ("MSL", &gb.msl),
            ("CUDA", &gb.cuda),
            ("WGSL", &gb.wgsl),
            ("SPIR-V", &gb.spirv),
            ("ROCm HIP", &gb.rocm_hip),
            ("StableHLO", &gb.stablehlo),
        ] {
            if let Some(reason) = st.note() {
                if st.is_gap_or_partial() {
                    open_items.push(GapEntry {
                        section: "GPU × Backend".into(),
                        construct: gb.capability.clone(),
                        layer: lname.into(),
                        severity: st.short_badge().into(),
                        reason: reason.to_string(),
                    });
                }
            }
        }
    }

    CompletenessReport {
        format: "taut-completeness-matrix-v2".into(),
        total_enum_variants: rows.len(),
        total_enum_cells: rows.len() * PipelineLayer::ALL.len(),
        total_scalar_op_cells: scalar_op_matrix.len(),
        total_property_rows: property_matrix.len(),
        builtin_registry,
        attribute_families,
        diagnostic_families,
        gpu_backend_matrix,
        pairwise_summary,
        layer_scores,
        family_scores,
        rows,
        scalar_op_matrix,
        property_matrix,
        open_items,
    }
}

/// Renders the exhaustive completeness report as a clean, human-readable Markdown document.
pub fn render_completeness_markdown(report: &CompletenessReport) -> String {
    let mut out = String::new();
    out.push_str("# Taut Exhaustive Capability & Completeness Matrix (Auditor v2)\n\n");
    out.push_str("> **Machine-Generated & Compiler-Enforced** (`taut audit-completeness --write-doc docs/completeness-matrix.md`)\n");
    out.push_str(">\n");
    out.push_str("> Generated from exhaustive zero-wildcard Rust `match` tables (`#[deny(unreachable_patterns)]`) in `crates/taut-verify/src/completeness.rs` and the Layer-2 MIR pairwise covering array in `crates/taut-verify/src/pairwise.rs` (`D-16`).\n");
    out.push_str("> Adding any new AST, Type, Scalar, SIMD, MIR, or Proof-Kernel variant fails compilation until every pipeline layer is explicitly accounted for.\n\n");

    out.push_str("## Executive Scorecard\n\n");
    out.push_str(&format!(
        "- **Exhaustive Enum Variants Audited**: `{}` across 13 core compiler/SIMD/proof enums (`{}` layer cells)\n",
        report.total_enum_variants, report.total_enum_cells
    ));
    out.push_str(&format!(
        "- **Combinatorial `ScalarKind × Op` Matrix**: `{}` `(type, op)` combinations (8 integer widths × 18 ops + 4 float widths × 11 ops)\n",
        report.total_scalar_op_cells
    ));
    out.push_str(&format!(
        "- **Builtin Registry (`BUILTIN_DECLS`)**: `{}` builtins (`{}` Core, `{}` GpuKernel, `{}` StdIntrinsic; `{}` JIT, `{}` LLVM AOT, `{}` Wasm32, `{}` MIR Eval, `{}` GPU; `{}` zero-target anomalies)\n",
        report.builtin_registry.total,
        report.builtin_registry.tier_core,
        report.builtin_registry.tier_gpu_kernel,
        report.builtin_registry.tier_std_intrinsic,
        report.builtin_registry.target_host_jit,
        report.builtin_registry.target_llvm_aot,
        report.builtin_registry.target_wasm32,
        report.builtin_registry.target_mir_eval,
        report.builtin_registry.target_gpu,
        report.builtin_registry.zero_target_anomalies.len(),
    ));
    out.push_str(&format!(
        "- **Domain Attributes & Diagnostic Negative Controls**: `{}` attribute namespaces + `{}` live `compile_fail` diagnostic families (`E01xx`–`E09xx`)\n",
        report.attribute_families.len(),
        report.diagnostic_families.len()
    ));
    out.push_str(&format!(
        "- **GPU Subset × 6 Backends**: `{}` capability families × 6 GPU targets (`MSL`, `CUDA`, `WGSL`, `SPIR-V`, `ROCm HIP`, `StableHLO`)\n",
        report.gpu_backend_matrix.len()
    ));
    out.push_str(&format!(
        "- **Layer-2 MIR 2-Way Pairwise Covering Array**: `{}/{}` legal 2-way pairs covered (`100.0%`) in `{}` executable functions + `{}` explicit mutual-exclusion negative controls\n",
        report.pairwise_summary.covered_2way_pairs,
        report.pairwise_summary.total_legal_2way_pairs,
        report.pairwise_summary.legal_case_count,
        report.pairwise_summary.illegal_negative_controls,
    ));
    out.push_str(&format!(
        "- **Cross-Cutting Verification Properties**: `{}` property families × 8 proof/audit tiers\n",
        report.total_property_rows
    ));
    let total_gaps = report.open_items.iter().filter(|g| g.severity == "GAP").count();
    let total_partial = report.open_items.iter().filter(|g| g.severity == "PARTIAL").count();
    out.push_str(&format!(
        "- **Explicitly Tracked Open Items**: `{}` `GAP`, `{}` `PARTIAL` (zero silent omissions)\n\n",
        total_gaps, total_partial
    ));

    out.push_str("### Coverage by Pipeline Layer\n\n");
    out.push_str("| Layer | Full | Partial | Gap | N/A | Full / Applicable |\n");
    out.push_str("| :--- | ---: | ---: | ---: | ---: | ---: |\n");
    for layer in PipelineLayer::ALL {
        if let Some(sc) = report.layer_scores.get(layer.label()) {
            out.push_str(&format!(
                "| {} | {} | {} | {} | {} | {:.1}% ({}/{}) |\n",
                layer.label(),
                sc.full,
                sc.partial,
                sc.gap,
                sc.na,
                sc.full_pct(),
                sc.full,
                sc.applicable()
            ));
        }
    }

    out.push_str("\n### Coverage by Language / IR / SIMD / Proof Enum Family\n\n");
    out.push_str("| Enum Family | Full Cells | Partial | Gap | N/A | Full / Applicable |\n");
    out.push_str("| :--- | ---: | ---: | ---: | ---: | ---: |\n");
    for (fam, sc) in &report.family_scores {
        out.push_str(&format!(
            "| `{}` | {} | {} | {} | {} | {:.1}% ({}/{}) |\n",
            fam,
            sc.full,
            sc.partial,
            sc.gap,
            sc.na,
            sc.full_pct(),
            sc.full,
            sc.applicable()
        ));
    }

    out.push_str("\n## Layer-1 Registry Audits (Builtins, Domain Attributes, Diagnostics & 6 GPU Backends)\n\n");
    out.push_str("### Domain Attribute Namespaces\n\n");
    out.push_str("| Namespace | Source Module | Sample Attributes | Comptime-Checked | `E0216` Gate |\n");
    out.push_str("| :--- | :--- | :--- | :---: | :---: |\n");
    for af in &report.attribute_families {
        out.push_str(&format!(
            "| `{}` | `{}` | `{}` | {} | {} |\n",
            af.namespace,
            af.source_module,
            af.sample_attrs.join("`, `"),
            if af.comptime_checked { "YES" } else { "NO" },
            if af.negative_control_e0216 { "YES" } else { "N/A" },
        ));
    }

    out.push_str("\n### Live Diagnostic Error Code Family Negative Controls (`compile_fail`)\n\n");
    out.push_str("| Family | Expected Prefix | Coverage Description |\n");
    out.push_str("| :--- | :---: | :--- |\n");
    for df in &report.diagnostic_families {
        out.push_str(&format!(
            "| `{}` | `{}` | {} |\n",
            df.family, df.expected_prefix, df.title
        ));
    }

    out.push_str("\n### GPU Subset × 6 GPU Backends\n\n");
    out.push_str("| GPU Capability | MSL | CUDA | WGSL | SPIR-V | ROCm HIP | StableHLO |\n");
    out.push_str("| :--- | :---: | :---: | :---: | :---: | :---: | :---: |\n");
    for gb in &report.gpu_backend_matrix {
        out.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} |\n",
            gb.capability,
            gb.msl.short_badge(),
            gb.cuda.short_badge(),
            gb.wgsl.short_badge(),
            gb.spirv.short_badge(),
            gb.rocm_hip.short_badge(),
            gb.stablehlo.short_badge(),
        ));
    }

    out.push_str("\n## Cross-Cutting Verification Properties × Proof Tiers\n\n");
    out.push_str("| Verification Property | L0 Fast | L0 Kernel | L1 SMT | L1 Alethe | L2 MC | L3 Dep | MIR M5 | LLVM TV |\n");
    out.push_str("| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |\n");
    for pr in &report.property_matrix {
        out.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            pr.property,
            pr.l0_fast.short_badge(),
            pr.l0_kernel_cert.short_badge(),
            pr.l1_smt.short_badge(),
            pr.l1_alethe.short_badge(),
            pr.l2_modelcheck.short_badge(),
            pr.l3_dep_kernel.short_badge(),
            pr.mir_m5.short_badge(),
            pr.llvm_tv.short_badge(),
        ));
    }

    out.push_str("\n## Exhaustive Enum × Pipeline Layer Matrix\n\n");
    out.push_str("| Family | Variant | AST | MIR | M5 | L0 Cert | LLVM | JIT | Wasm | TV | OvGuard |\n");
    out.push_str("| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |\n");
    for row in &report.rows {
        out.push_str(&format!(
            "| `{}` | `{}` | {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            row.family,
            row.variant,
            row.cells[&PipelineLayer::AstVerify].short_badge(),
            row.cells[&PipelineLayer::MirLower].short_badge(),
            row.cells[&PipelineLayer::MirM5Verify].short_badge(),
            row.cells[&PipelineLayer::L0KernelCert].short_badge(),
            row.cells[&PipelineLayer::LlvmAot].short_badge(),
            row.cells[&PipelineLayer::CraneliftJit].short_badge(),
            row.cells[&PipelineLayer::WasmDirect].short_badge(),
            row.cells[&PipelineLayer::LlvmTv].short_badge(),
            row.cells[&PipelineLayer::OverflowGuard].short_badge(),
        ));
    }

    out.push_str("\n## Explicit Gap & Partial Coverage Ledger\n\n");
    out.push_str("Every single non-`FULL`, non-`N/A` cell is listed verbatim below so no blind spot can hide:\n\n");
    out.push_str("| # | Severity | Section | Construct | Layer | Reason / Roadmap |\n");
    out.push_str("| ---: | :---: | :--- | :--- | :--- | :--- |\n");
    for (idx, g) in report.open_items.iter().enumerate() {
        out.push_str(&format!(
            "| {} | **{}** | `{}` | `{}` | {} | {} |\n",
            idx + 1,
            g.severity,
            g.section,
            g.construct,
            g.layer,
            g.reason
        ));
    }
    out
}

/// Renders a concise terminal summary table for `taut audit-completeness`.
pub fn render_completeness_terminal(report: &CompletenessReport) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "Taut Layered Completeness Auditor ({})\n",
        report.format
    ));
    out.push_str(&format!(
        "  Enum variants: {} across 13 enums ({} cells) | Scalar×Op: {} | Builtins: {} | GPU×6: {} | Pairwise 2-way: {}/{} ({} cases + {} neg)\n\n",
        report.total_enum_variants,
        report.total_enum_cells,
        report.total_scalar_op_cells,
        report.builtin_registry.total,
        report.gpu_backend_matrix.len(),
        report.pairwise_summary.covered_2way_pairs,
        report.pairwise_summary.total_legal_2way_pairs,
        report.pairwise_summary.legal_case_count,
        report.pairwise_summary.illegal_negative_controls,
    ));
    out.push_str("  Layer            | Full | Partial | Gap |  N/A | Full/Applicable\n");
    out.push_str("  -----------------+------+---------+-----+------+----------------\n");
    for layer in PipelineLayer::ALL {
        if let Some(sc) = report.layer_scores.get(layer.label()) {
            out.push_str(&format!(
                "  {:<16} | {:>4} | {:>7} | {:>3} | {:>4} | {:>5.1}% ({}/{})\n",
                layer.label(),
                sc.full,
                sc.partial,
                sc.gap,
                sc.na,
                sc.full_pct(),
                sc.full,
                sc.applicable()
            ));
        }
    }
    let gaps: Vec<_> = report.open_items.iter().filter(|g| g.severity == "GAP").collect();
    let partials = report.open_items.len() - gaps.len();
    out.push_str(&format!(
        "\n  Open items: {} GAP, {} PARTIAL\n",
        gaps.len(),
        partials
    ));
    for (i, g) in gaps.iter().enumerate() {
        out.push_str(&format!(
            "    GAP #{}: [{} / {} @ {}] {}\n",
            i + 1, g.section, g.construct, g.layer, g.reason
        ));
    }
    out
}
