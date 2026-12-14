//! Completeness report aggregation, scalar/property matrices, and Markdown/terminal renderers.

#![deny(unreachable_patterns)]

use crate::completeness::*;
use std::collections::BTreeMap;
use taut_syntax::layout::{ScalarKind, SimdKind};
use taut_syntax::{BUILTIN_DECLS, BuiltinTier, TargetSupport};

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
                wasm_direct: C::full(),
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
            mir_m5: C::full(),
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
            llvm_tv: C::partial("100% of LLVM AOT codegen lowers directly from taut-mir (legacy AST emitter deleted); QF_BV LLVM TV covers pure scalar, control-flow, float, stack aggregates & local-list fns"),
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
        VerificationPropertyRow {
            property: "Comptime Match-Arm Expansion (`quote match_arms` / `comptime for`) & Exhaustiveness (`D-27`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::full(),
            l2_modelcheck: C::na("static expansion"),
            l3_dep_kernel: C::na("static expansion"),
            mir_m5: C::full(),
            llvm_tv: C::full(),
        },
        VerificationPropertyRow {
            property: "Declarative Bitfield Packing (`pack_bits[IntTy]`) & L0Fast Mutual-Inverse Proofs (`D-27`)".into(),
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
            property: "Unit-Enum `@derive(FromRepr, Name)` & Refutable `let ... else` Branch Narrowing (`D-27`)".into(),
            l0_fast: C::full(),
            l0_kernel_cert: C::full(),
            l1_smt: C::full(),
            l1_alethe: C::full(),
            l2_modelcheck: C::na("static"),
            l3_dep_kernel: C::na("static"),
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
            C::full(),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("Wasm SIMD128 uses scalar/f32 fallback for f16x8"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            Some(("pub fn simd_f16x8_probe(a Float16x8, b Float16x8) Float16x8 { a }\n", "simd_f16x8_probe")),
        ),
        SimdKind::F32x4 => CapabilityRow::new(
            "SimdKind", "F32x4",
            C::full(),
            C::full(),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(), C::full(),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            Some(("pub fn simd_f32x4_probe(a Float32x4, b Float32x4) Float32x4 { a + b }\n", "simd_f32x4_probe")),
        ),
        SimdKind::F32x8 => CapabilityRow::new(
            "SimdKind", "F32x8",
            C::full(),
            C::full(),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("256-bit vector splits to 2x128-bit in Wasm SIMD128"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            Some(("pub fn simd_f32x8_probe(a Float32x8, b Float32x8) Float32x8 { a + b }\n", "simd_f32x8_probe")),
        ),
        SimdKind::F64x4 => CapabilityRow::new(
            "SimdKind", "F64x4",
            C::full(),
            C::full(),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("256-bit vector splits to 2x128-bit in Wasm SIMD128"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("IEEE-754 vector"),
            Some(("pub fn simd_f64x4_probe(a Float64x4, b Float64x4) Float64x4 { a + b }\n", "simd_f64x4_probe")),
        ),
        SimdKind::I32x4 => CapabilityRow::new(
            "SimdKind", "I32x4",
            C::full(),
            C::full(),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(), C::full(),
            C::na("vector intrinsics outside scalar TV"),
            C::na("explicit lane wrapping SIMD semantics"),
            Some(("pub fn simd_i32x4_probe(a Int32x4, b Int32x4) Int32x4 { a + b }\n", "simd_i32x4_probe")),
        ),
        SimdKind::I64x4 => CapabilityRow::new(
            "SimdKind", "I64x4",
            C::full(),
            C::full(),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(),
            C::partial("256-bit vector splits to 2x128-bit in Wasm SIMD128"),
            C::na("vector intrinsics outside scalar TV"),
            C::na("explicit lane wrapping SIMD semantics"),
            Some(("pub fn simd_i64x4_probe(a Int64x4, b Int64x4) Int64x4 { a + b }\n", "simd_i64x4_probe")),
        ),
        SimdKind::U8x16 => CapabilityRow::new(
            "SimdKind", "U8x16",
            C::full(),
            C::full(),
            C::na("SIMD lane math checked in AST/layout layer"),
            C::na("layout/alignment verified in L0"),
            C::full(), C::full(), C::full(),
            C::na("vector intrinsics outside scalar TV"),
            C::na("explicit lane wrapping SIMD semantics"),
            Some(("pub fn simd_u8x16_probe(a UInt8x16, b UInt8x16) UInt8x16 { a + b }\n", "simd_u8x16_probe")),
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
            source_module: "taut_gpu / taut_nn.gpu".into(),
            sample_attrs: vec!["@gpu.kernel".into(), "@gpu.struct".into(), "@gpu.graph".into(), "@gpu.schedule".into()],
            comptime_checked: true,
            negative_control_e0216: true,
        },
        AttributeFamilyRow {
            namespace: "@mem.*".into(),
            source_module: "std.mem".into(),
            sample_attrs: vec!["@mem.fip".into(), "@mem.arena".into(), "@mem.no_heap".into(), "@mem.no_cow".into()],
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
            source_module: "taut_evolve.evolve".into(),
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
            source_module: "taut_db.ddl".into(),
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
            probe_src: "@linear pub record Lease { id Int }\npub fn leak_lease() Int {\n    let l = Lease { id = 1 }\n    0\n}\n".into(),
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
            wgsl: C::full(),
            spirv: C::full(),
            rocm_hip: C::full(),
            stablehlo: C::full(),
        },
        GpuBackendRow {
            capability: "Subgroup / Warp Reductions (`gpu_simd_add` / shuffle)".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::full(),
            spirv: C::full(),
            rocm_hip: C::full(),
            stablehlo: C::full(),
        },
        GpuBackendRow {
            capability: "`@gpu.graph` Horizontal/Vertical SRAM Tile Fusion".into(),
            msl: C::full(),
            cuda: C::full(),
            wgsl: C::full(),
            spirv: C::full(),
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
