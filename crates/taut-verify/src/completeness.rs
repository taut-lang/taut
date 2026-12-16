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
use taut_syntax::layout::ScalarKind;
use taut_syntax::Span;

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
    pub(crate) fn new(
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
                "pub alias Pos = Int where self > 0\npub pure fn id_pos(x Pos) Pos ensures result > 0 { x }\n",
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
            C::full(),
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
            C::full(),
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
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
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
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::partial("verified through lowered shift/mask ops"),
            C::full(),
            Some((
                "pub record CtrlFlags {\n    mode    UInt8 : 4\n    enabled Bool  : 1\n}\npub pure fn bf_pack_unpack(m Int) Int requires m >= 0 && m <= 15 ensures result == m { var f = CtrlFlags { mode = m as UInt8, enabled = true }\n if f.enabled { f.mode as Int } else { 0 } }\n",
                "bf_pack_unpack",
            )),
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

pub(crate) fn all_item_samples() -> Vec<Item> {
    let sp = dummy_span();
    vec![
        Item::Import { is_pub: false, path: "std.math".into(), alias: None, kind: None, span: sp },
        Item::Macro(MacroDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "m".into(), params: vec![], body: dummy_expr(), span: sp }),
        Item::AttrDecl(AttrDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "a".into(), canonical_name: None, params: vec![], span: sp }),
        Item::ComptimeBlock(dummy_block()),
        Item::MacroCall { name: "m".into(), args: vec![], span: sp },
        Item::TypeAlias(TypeAliasDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, is_distinct: false, name: "T".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_defaults: BTreeMap::new(), type_param_where: BTreeMap::new(), variadic_param: None, base: dummy_ty(), predicate: None, span: sp }),
        Item::Record(RecordDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, is_ghost: false, is_linear: false, name: "R".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_defaults: BTreeMap::new(), type_param_where: BTreeMap::new(), fields: vec![], where_clauses: vec![], span: sp }),
        Item::Enum(EnumDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "E".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_defaults: BTreeMap::new(), type_param_where: BTreeMap::new(), variants: vec![], span: sp }),
        Item::Interface(InterfaceDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "I".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_where: BTreeMap::new(), supertraits: vec![], assoc_types: vec![], methods: vec![], span: sp }),
        Item::Impl(ImplDecl { attrs: vec![], type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_where: BTreeMap::new(), interface: None, target_ty: dummy_ty(), assoc_bindings: vec![], methods: vec![], span: sp }),
        Item::Fn(FnDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, is_pure: true, is_async: false, is_test: false, is_unsafe: false, is_comptime: false, is_ghost: false, name: "f".into(), type_params: vec![], type_param_bounds: BTreeMap::new(), type_param_where: BTreeMap::new(), params: vec![], ret_ty: None, effects: vec![], requires: vec![], ensures: vec![], decreases: vec![], body: dummy_block(), span: sp }),
        Item::ExternFn(ExternFnDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, abi: "C".into(), name: "ef".into(), c_symbol: None, params: vec![], ret_ty: None, is_variadic: false, link_lib: None, span: sp }),
        Item::Bitfield(BitfieldDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "B".into(), backing_ty: dummy_ty(), fields: vec![], span: sp }),
        Item::Union(UnionDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, name: "U".into(), fields: vec![], span: sp }),
        Item::Const(ConstDecl { attrs: vec![], is_pub: false, is_pub_pkg: false, storage: taut_syntax::StaticStorage::Const, name: "C".into(), ty: dummy_ty(), value: dummy_expr(), span: sp }),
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
            C::full(),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
            C::na("product type"),
            Some((
                "pub pure fn swap_pair(a Int, b Int) (Int, Int) ensures result.0 == b && result.1 == a { (b, a) }\n",
                "swap_pair",
            )),
        ),
        TypeExpr::Fn { .. } => CapabilityRow::new(
            "TypeExpr", "Fn",
            C::full(),
            C::full(),
            C::full(),
            C::na("function pointer type"),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::na("function type"),
            Some((
                "pub pure fn apply_pos(x Int, f pure fn(n Int) Int requires n >= 0 && n <= 100 ensures result >= 0) Int requires x >= 0 && x <= 100 ensures result >= 0 { f(x) }\npub pure fn t_fn_probe(x Int) Int requires x >= 0 && x <= 100 ensures result >= 0 { apply_pos(x, |n| n + 1) }\n",
                "t_fn_probe",
            )),
        ),
        TypeExpr::Array { .. } => CapabilityRow::new(
            "TypeExpr", "Array",
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::full(),
            C::na("array bounds checked separately"),
            None,
        ),
    }
}

pub(crate) fn all_type_expr_samples() -> Vec<TypeExpr> {
    let sp = dummy_span();
    vec![
        dummy_ty(),
        TypeExpr::Dyn { interface: "Eq".into(), args: vec![], span: sp },
        TypeExpr::Tuple(vec![dummy_ty()], sp),
        TypeExpr::Fn { params: vec![], ret: None, effects: vec![], contract: None, span: sp },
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
            C::full(),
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
            C::full(),
            C::partial("TV covers F64/F32"),
            C::na("IEEE-754 float uses finiteness/NaN refinements"),
            None,
        ),
        ScalarKind::F32 => CapabilityRow::new(
            "ScalarKind", "F32",
            C::full(), C::full(),
            C::full(),
            C::na("floating point uses L1 IEEE-754 SMT"),
            C::full(), C::full(), C::full(), C::full(),
            C::na("IEEE-754 float uses finiteness/NaN refinements"),
            None,
        ),
        ScalarKind::F64 => CapabilityRow::new(
            "ScalarKind", "F64",
            C::full(), C::full(),
            C::full(),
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
            C::full(),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
            C::na("structural binding"),
            Some(("pub pure fn s_lettup(a Int, b Int) Int requires a >= 0 && a <= 100 && b >= 0 && b <= 100 ensures result == a + b { let (x, y) = (a, b)\n x + y }\n", "s_lettup")),
        ),
        Stmt::LetRecord { .. } => CapabilityRow::new(
            "Stmt", "LetRecord",
            C::full(),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
            C::na("structural binding"),
            Some(("pub record CmpPair { pub a Int, pub b Int }\npub pure fn s_letrec(p CmpPair) Int requires p.a >= 0 && p.a <= 100 && p.b >= 0 && p.b <= 100 ensures result == p.a + p.b { let CmpPair { a, b } = p\n a + b }\n", "s_letrec")),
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
            C::full(),
            C::full(),
            C::na("0-byte erased after static proof"),
            C::na("0-byte erased after static proof"),
            C::na("0-byte erased after static proof"),
            C::na("0-byte erased after static proof"),
            C::na("specification assertion (mathematical Z)"),
            Some(("pub pure fn s_assert(x Int where self >= 1 && self <= 1000) Int ensures result >= 2 { assert x >= 1\n x + 1 }\n", "s_assert")),
        ),
        Stmt::Phase { .. } => CapabilityRow::new(
            "Stmt", "Phase",
            C::full(),
            C::full(),
            C::full(),
            C::na("lexical phase borrow"),
            C::full(), C::full(),
            C::full(),
            C::full(),
            C::na("no arithmetic"),
            Some(("pub pure fn s_phase(x Int where self >= 0 && self <= 100) Int ensures result == x + 1 { let st = x\n var acc = 0\n phase(st) { acc = st + 1 }\n acc }\n", "s_phase")),
        ),
        Stmt::While { .. } => CapabilityRow::new(
            "Stmt", "While",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            Some(("pub pure fn s_while(n Int where self >= 0 && self <= 50) Int ensures result == n { var i = 0\n while i < n invariant i >= 0 && i <= n decreases n - i { i += 1 }\n i }\n", "s_while")),
        ),
        Stmt::For { .. } => CapabilityRow::new(
            "Stmt", "For",
            C::full(), C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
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
            C::full(),
            C::na("imperative resource cleanup"),
            C::na("imperative cleanup"),
            C::full(), C::full(),
            C::full(),
            C::full(),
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

pub(crate) fn all_stmt_samples() -> Vec<Stmt> {
    let sp = dummy_span();
    vec![
        Stmt::Let { name: "x".into(), ty: None, value: dummy_expr(), is_mut: false, span: sp },
        Stmt::LetTuple { names: vec!["a".into()], ty: None, value: dummy_expr(), is_mut: false, span: sp },
        Stmt::LetRecord { ty: TypeExpr::Named { name: "Rec".into(), args: vec![], version: None, span: sp }, fields: vec![("a".into(), "a".into(), sp)], has_rest: false, value: dummy_expr(), is_mut: false, span: sp },
        Stmt::Assign { id: Default::default(), target: dummy_expr(), op: AssignOp::Set, value: dummy_expr(), span: sp },
        Stmt::Return { value: None, span: sp },
        Stmt::Assert { cond: dummy_expr(), proof: None, span: sp },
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
            C::full(),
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
            C::full(),
            C::na("string literal"),
            C::full(), C::full(),
            C::full(),
            C::partial("scalar/List/Enum TV subset omits heap strings"),
            C::na("string literal"),
            Some(("pub pure fn e_str() Int ensures result == 2 { len(\"ok\") }\n", "e_str")),
        ),
        ExprKind::CStr(_) => CapabilityRow::new(
            "ExprKind", "CStr",
            C::full(), C::full(),
            C::full(),
            C::na("static .rodata NUL-terminated C string pointer"),
            C::full(), C::full(),
            C::full(),
            C::partial("scalar/List/Enum TV subset omits raw pointers"),
            C::na("static .rodata pointer literal"),
            None,
        ),
        ExprKind::ByteStr(_) => CapabilityRow::new(
            "ExprKind", "ByteStr",
            C::full(), C::full(),
            C::full(),
            C::na("static .rodata Span[UInt8] byte slice literal"),
            C::full(), C::full(),
            C::full(),
            C::partial("scalar/List/Enum TV subset omits raw pointers"),
            C::na("static .rodata byte span literal"),
            Some(("pub pure fn e_bstr() Int ensures result == 4 { b\"PING\".len }\n", "e_bstr")),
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
            C::full(),
            C::partial("verified after monomorphization"),
            C::na("type instantiation"),
            None,
        ),
        ExprKind::Field { .. } => CapabilityRow::new(
            "ExprKind", "Field",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("field projection"),
            None,
        ),
        ExprKind::TupleIndex { .. } => CapabilityRow::new(
            "ExprKind", "TupleIndex",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
            C::na("tuple projection"),
            None,
        ),
        ExprKind::Index { .. } => CapabilityRow::new(
            "ExprKind", "Index",
            C::full(), C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("bounds-checked via proved_in_bounds"),
            Some(("pub pure fn e_idx(xs List[Int]) Int requires len(xs) >= 2 ensures result == xs[0] { xs[0] }\n", "e_idx")),
        ),
        ExprKind::Try(_) => CapabilityRow::new(
            "ExprKind", "Try (?)",
            C::full(), C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
            C::na("error propagation"),
            None,
        ),
        ExprKind::Range { .. } => CapabilityRow::new(
            "ExprKind", "Range (..)",
            C::full(), C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::na("desugared before IR"),
            C::na("range syntax"),
            Some(("pub pure fn e_range_sum(n Int) Int requires n >= 0 && n <= 10 ensures result >= 0 { var acc = 0\n for i in 0..n invariant acc >= 0 && acc <= i * 10 && i >= 0 && i <= n { acc += i }\n acc }\n", "e_range_sum")),
        ),
        ExprKind::Lambda { .. } => CapabilityRow::new(
            "ExprKind", "Lambda",
            C::full(),
            C::full(),
            C::full(),
            C::na("higher-order closure"),
            C::full(), C::full(),
            C::full(),
            C::full(),
            C::na("closure creation"),
            Some((
                "pub pure fn apply_bias(x Int, f pure fn(n Int) Int requires n >= 0 && n <= 50 ensures result >= 0) Int requires x >= 0 && x <= 50 ensures result >= 0 { f(x) }\npub pure fn e_lambda_probe(x Int) Int requires x >= 0 && x <= 50 ensures result >= 0 { let k = 3\n apply_bias(x, |n| n + k) }\n",
                "e_lambda_probe",
            )),
        ),
        ExprKind::RecordLit { .. } => CapabilityRow::new(
            "ExprKind", "RecordLit",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("record construction"),
            None,
        ),
        ExprKind::RecordUpdate { .. } => CapabilityRow::new(
            "ExprKind", "RecordUpdate",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("record copy-update"),
            None,
        ),
        ExprKind::Tuple(_) => CapabilityRow::new(
            "ExprKind", "Tuple",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("tuple construction"),
            None,
        ),
        ExprKind::List(_) => CapabilityRow::new(
            "ExprKind", "List",
            C::full(), C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("list construction"),
            Some(("pub pure fn e_list() Int ensures result == 2 { let xs = [10, 20]\n len(xs) }\n", "e_list")),
        ),
        ExprKind::ArrayRepeat { .. } => CapabilityRow::new(
            "ExprKind", "ArrayRepeat",
            C::full(),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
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
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::partial("infallible casts verified as Cast"),
            C::full(),
            Some(("pub pure fn e_try_cast(x Int) Int ensures result >= -1 && result <= 255 { match x as? UInt8 { Ok(v) => v as Int\n Err(_) => -1 } }\n", "e_try_cast")),
        ),
        ExprKind::Unsafe(_) => CapabilityRow::new(
            "ExprKind", "Unsafe",
            C::full(), C::full(),
            C::partial("D-37 lowers unsafe blocks & typed memory ops to MIR; raw pointer aliasing excluded from pure M5 SMT"),
            C::na("explicitly marked unsafe boundary"),
            C::full(), C::full(), C::full(),
            C::partial("safe ops inside unsafe block verified"),
            C::full(),
            None,
        ),
        ExprKind::Wrapping(_) => CapabilityRow::new(
            "ExprKind", "Wrapping",
            C::full(), C::full(),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
            Some(("pub pure fn e_wrapping(a Int, b Int) Int { wrapping { a + b } }\n", "e_wrapping")),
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
        ExprKind::QuoteMatchArms(_) => CapabilityRow::new(
            "ExprKind", "QuoteMatchArms",
            C::full(), C::na("macro-time AST fragment"), C::na("macro-time AST fragment"),
            C::na("macro-time AST fragment"), C::na("macro-time only"), C::na("macro-time only"),
            C::na("macro-time only"), C::na("macro-time only"), C::na("macro-time only"),
            Some((
                "pub enum QOp { Add\n Sub }\nconst Q_TBL List[(Text, Int)] = [(\"Add\", 1), (\"Sub\", 2)]\ncomptime fn q_arms() Any {\n    var out = []\n    for r in Q_TBL { out.push(quote match_arms { QOp.unquote_ident(r.0) => unquote(r.1) }) }\n    out\n}\npub pure fn q_cost(op QOp) Int ensures result >= 1 && result <= 2 { match op { comptime { q_arms() } } }\n",
                "q_cost",
            )),
        ),
        ExprKind::If { .. } => CapabilityRow::new(
            "ExprKind", "If",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("control flow"),
            Some(("pub pure fn e_if(x Int where self >= -100 && self <= 100) Int ensures result >= 0 { if x < 0 { -x } else { x } }\n", "e_if")),
        ),
        ExprKind::Match { .. } => CapabilityRow::new(
            "ExprKind", "Match",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("pattern dispatch"),
            Some(("pub pure fn e_match(x Int) Int ensures result >= 0 && result <= 2 { match x { 0 => 0\n 1 => 1\n _ => 2 } }\n", "e_match")),
        ),
        ExprKind::MatchPred { .. } => CapabilityRow::new(
            "ExprKind", "MatchPred",
            C::full(), C::full(), C::full(), C::full(), C::full(), C::full(),
            C::full(),
            C::full(), C::na("pure pattern predicate desugared 1:1 to Match"),
            Some(("pub pure fn e_match_pred(x Int) Bool ensures result == (x == 0 || x == 1) { x.match(0 | 1) }\n", "e_match_pred")),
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
            C::full(), C::full(),
            C::full(),
            C::partial("unrolled bounded quantifiers produce L0 witnesses; unbounded quantifiers go to L1 SMT"),
            C::na("0-byte erased before LLVM"), C::na("0-byte erased before JIT"),
            C::na("0-byte erased before Wasm"), C::na("0-byte erased before TV"),
            C::na("specification quantifier in Z"),
            Some(("pub pure fn e_quant_all_nonneg(xs List[Int]) Int requires len(xs) >= 1 && (forall i in 0..len(xs): xs[i] >= 0) ensures result >= 0 { xs[0] }\n", "e_quant_all_nonneg")),
        ),
        ExprKind::UnitValue { .. } => CapabilityRow::new(
            "ExprKind", "UnitValue (SI units)",
            C::full(),
            C::full(),
            C::full(),
            C::full(), C::full(), C::full(),
            C::full(),
            C::full(),
            C::full(),
            None,
        ),
    }
}

pub(crate) fn all_expr_kind_samples() -> Vec<ExprKind> {
    vec![
        ExprKind::Int(0),
        ExprKind::Float(0.0),
        ExprKind::Bool(true),
        ExprKind::Str("".into()),
        ExprKind::CStr(vec![0]),
        ExprKind::ByteStr(b"ok".to_vec()),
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
        ExprKind::Cast { expr: Box::new(dummy_expr()), ty: dummy_ty(), mode: taut_syntax::CastMode::Proved },
        ExprKind::TryCast { expr: Box::new(dummy_expr()), ty: dummy_ty(), returns_option: true },
        ExprKind::Unsafe(dummy_block()),
        ExprKind::Wrapping(dummy_block()),
        ExprKind::Comptime(dummy_block()),
        ExprKind::ComptimeIf { cond: Box::new(dummy_expr()), then_block: dummy_block(), else_branch: None },
        ExprKind::ComptimeFor { binding: "i".into(), iter: Box::new(dummy_expr()), body: dummy_block() },
        ExprKind::MacroCall { name: "m".into(), args: vec![] },
        ExprKind::QuoteExpr(dummy_block()),
        ExprKind::QuoteItems(vec![]),
        ExprKind::QuoteMatchArms(vec![]),
        ExprKind::If { cond: Box::new(dummy_expr()), then_block: dummy_block(), else_branch: None },
        ExprKind::Match { scrutinee: Box::new(dummy_expr()), arms: vec![] },
        ExprKind::MatchPred { scrutinee: Box::new(dummy_expr()), patterns: vec![] },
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
        Pattern::Wildcard(_) => CapabilityRow::new("Pattern", "Wildcard (_)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Int(_, _) => CapabilityRow::new("Pattern", "Int", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Bool(_, _) => CapabilityRow::new("Pattern", "Bool", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Str(_, _) => CapabilityRow::new("Pattern", "Str", C::full(), C::full(), C::full(), C::na("string equality"), C::full(), C::full(), C::full(), C::partial("string match outside scalar TV"), C::na("pattern"), Some(("pub pure fn p_str(s Text) Int ensures result >= 0 && result <= 2 { match s { \"ok\" => 1\n \"done\" => 2\n _ => 0 } }\n", "p_str"))),
        Pattern::Ident(_, _) => CapabilityRow::new("Pattern", "Ident", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Variant { .. } => CapabilityRow::new("Pattern", "Variant", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::VariantMulti { .. } => CapabilityRow::new("Pattern", "VariantMulti", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Tuple(_, _) => CapabilityRow::new("Pattern", "Tuple", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Record { .. } => CapabilityRow::new("Pattern", "Record", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Range { .. } | Pattern::ConstRange { .. } => CapabilityRow::new("Pattern", "Range", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
        Pattern::Bind { .. } => CapabilityRow::new("Pattern", "Bind (@)", C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::full(), C::na("pattern"), None),
    }
}

pub(crate) fn all_pattern_samples() -> Vec<Pattern> {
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
        BinOp::Concat => CapabilityRow::new("BinOp", "Concat (++)", C::full(), C::full(), C::full(), C::na("string/list concat"), C::full(), C::full(), C::full(), C::partial("heap concat outside scalar TV"), C::na("concatenation"), Some(("pub pure fn b_concat(a Text, b Text) Text ensures len(result) >= 0 { a ++ b }\n", "b_concat"))),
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
// 10. Exhaustive `MirInst` (29 variants) & `MirTerminator` (4 variants)
// =========================================================================

pub fn classify_mir_inst(inst: &MirInst) -> CapabilityRow {
    use CoverageStatus as C;
    match inst {
        MirInst::ConstInt { .. } => CapabilityRow::new("MirInst", "ConstInt", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("const"), None),
        MirInst::ConstFloat { .. } => CapabilityRow::new("MirInst", "ConstFloat", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("const"), None),
        MirInst::ConstBool { .. } => CapabilityRow::new("MirInst", "ConstBool", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("const"), None),
        MirInst::ConstText { .. } => CapabilityRow::new("MirInst", "ConstText", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::partial("scalar TV"), C::na("const"), None),
        MirInst::ConstCStr { .. } => CapabilityRow::new("MirInst", "ConstCStr (D-55)", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::partial("raw rodata ptr"), C::na("const"), None),
        MirInst::ConstUnit { .. } => CapabilityRow::new("MirInst", "ConstUnit", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("const"), None),
        MirInst::LoadLocal { .. } => CapabilityRow::new("MirInst", "LoadLocal", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("slot load"), None),
        MirInst::StoreLocal { .. } => CapabilityRow::new("MirInst", "StoreLocal", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("slot store"), None),
        MirInst::UnaryOp { .. } => CapabilityRow::new("MirInst", "UnaryOp", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::full(), None),
        MirInst::BinOp { .. } => CapabilityRow::new("MirInst", "BinOp", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::full(), None),
        MirInst::LoadIndex { .. } => CapabilityRow::new("MirInst", "LoadIndex", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("bounds flag"), None),
        MirInst::StoreIndex { .. } => CapabilityRow::new("MirInst", "StoreIndex", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("bounds flag"), None),
        MirInst::CastInt { .. } => CapabilityRow::new("MirInst", "CastInt", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("explicit cast"), None),
        MirInst::AllocRecord { .. } => CapabilityRow::new("MirInst", "AllocRecord", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("alloc"), None),
        MirInst::AllocEnum { .. } => CapabilityRow::new("MirInst", "AllocEnum", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("alloc"), None),
        MirInst::EnumTagEq { .. } => CapabilityRow::new("MirInst", "EnumTagEq", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("tag test"), None),
        MirInst::EnumFieldLoad { .. } => CapabilityRow::new("MirInst", "EnumFieldLoad", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("field load"), None),
        MirInst::AllocTuple { .. } => CapabilityRow::new("MirInst", "AllocTuple", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("alloc"), None),
        MirInst::TupleLoad { .. } => CapabilityRow::new("MirInst", "TupleLoad", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("field load"), None),
        MirInst::AllocList { .. } => CapabilityRow::new("MirInst", "AllocList", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("alloc"), None),
        MirInst::FieldLoad { .. } => CapabilityRow::new("MirInst", "FieldLoad", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("field load"), None),
        MirInst::FieldStore { .. } => CapabilityRow::new("MirInst", "FieldStore", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("field store"), None),
        MirInst::Call { .. } => CapabilityRow::new("MirInst", "Call", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("call"), None),
        MirInst::MethodCall { .. } => CapabilityRow::new("MirInst", "MethodCall", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::partial("desugared to Call"), C::partial("desugared to Call"), C::partial("desugared to Call"), C::full(), C::na("method call"), None),
        MirInst::RcMove { .. } => CapabilityRow::new("MirInst", "RcMove", C::na("IR node"), C::full(), C::na("RC lifetime annotation"), C::na("IR"), C::full(), C::full(), C::na("scalar Wasm"), C::na("memory management"), C::na("RC move"), None),
        MirInst::DropLocal { .. } => CapabilityRow::new("MirInst", "DropLocal", C::na("IR node"), C::full(), C::na("RAII scope drop"), C::na("IR"), C::full(), C::full(), C::na("scalar Wasm"), C::na("memory management"), C::na("scope drop"), None),
        MirInst::AddrOfLocal { .. } => CapabilityRow::new("MirInst", "AddrOfLocal (D-37)", C::na("IR node"), C::full(), C::partial("raw stack address outside pure M5 SMT"), C::na("unsafe pointer boundary"), C::full(), C::full(), C::full(), C::partial("raw memory outside scalar TV"), C::na("address-of"), None),
        MirInst::MemLoad { .. } => CapabilityRow::new("MirInst", "MemLoad (D-37 width-typed)", C::na("IR node"), C::full(), C::partial("raw memory load outside pure M5 SMT"), C::na("unsafe pointer boundary"), C::full(), C::full(), C::full(), C::partial("raw memory outside scalar TV"), C::na("raw load"), None),
        MirInst::MemStore { .. } => CapabilityRow::new("MirInst", "MemStore (D-37 width-typed)", C::na("IR node"), C::full(), C::partial("raw memory store outside pure M5 SMT"), C::na("unsafe pointer boundary"), C::full(), C::full(), C::full(), C::partial("raw memory outside scalar TV"), C::na("raw store"), None),
        MirInst::Trap { .. } => CapabilityRow::new("MirInst", "Trap (runtime unreachable/match trap)", C::na("IR node"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("trap"), None),
        MirInst::Unsupported { .. } => CapabilityRow::new("MirInst", "Unsupported (Fail-Closed sentinel)", C::na("IR sentinel"), C::full(), C::full(), C::na("Fail-Closed sentinel"), C::na("never emitted"), C::na("never emitted"), C::na("never emitted"), C::na("Fail-Closed sentinel"), C::na("Fail-Closed sentinel"), None),
    }
}

pub(crate) fn all_mir_inst_samples() -> Vec<MirInst> {
    let v = MirVal(0);
    vec![
        MirInst::ConstInt { dst: v, val: 0 },
        MirInst::ConstFloat { dst: v, val: 0.0 },
        MirInst::ConstBool { dst: v, val: true },
        MirInst::ConstText { dst: v, val: "".into() },
        MirInst::ConstCStr { dst: v, bytes: vec![0] },
        MirInst::ConstUnit { dst: v },
        MirInst::LoadLocal { dst: v, name: "x".into(), ty: MirType::Int, is_last_use_move: false, node_id: Default::default() },
        MirInst::StoreLocal { name: "x".into(), val: v },
        MirInst::UnaryOp { dst: v, op: "Neg".into(), operand: v, ty: MirType::Int },
        MirInst::BinOp { dst: v, op: "Add".into(), lhs: v, rhs: v, ty: MirType::Int, proved_no_overflow: false, proved_nonzero_div: false },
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
        MirInst::DropLocal { name: "x".into() },
        MirInst::AddrOfLocal { dst: v, name: "x".into(), is_mut: true, width_bytes: 8, signed: true, is_float: false },
        MirInst::MemLoad { dst: v, ptr: v, width_bytes: 8, signed: true, is_float: false, is_bool: false, volatile: false },
        MirInst::MemStore { ptr: v, val: v, width_bytes: 8, is_float: false, volatile: false },
        MirInst::Trap { reason: "trap".into() },
        MirInst::Unsupported { dst: v, reason: "sentinel".into() },
    ]
}

pub fn classify_mir_terminator(term: &MirTerminator) -> CapabilityRow {
    use CoverageStatus as C;
    match term {
        MirTerminator::Jump { .. } => CapabilityRow::new("MirTerminator", "Jump", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("CFG"), None),
        MirTerminator::Branch { .. } => CapabilityRow::new("MirTerminator", "Branch", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("CFG"), None),
        MirTerminator::Return(_) => CapabilityRow::new("MirTerminator", "Return", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("CFG"), None),
        MirTerminator::Unreachable => CapabilityRow::new("MirTerminator", "Unreachable", C::na("IR"), C::full(), C::full(), C::na("IR"), C::full(), C::full(), C::full(), C::full(), C::na("CFG"), None),
    }
}

pub(crate) fn all_mir_terminator_samples() -> Vec<MirTerminator> {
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

pub(crate) fn all_kernel_rule_samples() -> Vec<KernelRule> {
    vec![
        KernelRule::IntervalContains { lo: 0, hi: 1, req_lo: Some(0), req_hi: Some(1) },
        KernelRule::IntervalAdd { a_lo: 0, a_hi: 1, b_lo: 0, b_hi: 1, sum_lo: 0, sum_hi: 2 },
        KernelRule::CongruenceAdd { modulus: 2, r1: 1, r2: 1, r_out: 0, dividend_lo: None, dividend_hi: None },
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

pub use crate::completeness_report::{
    build_attribute_families, build_builtin_registry_summary, build_completeness_report,
    build_diagnostic_family_probes, build_gpu_backend_matrix, build_scalar_op_matrix,
    build_verification_property_matrix, classify_simd_kind, render_completeness_markdown,
    render_completeness_terminal, scan_std_modules,
};
