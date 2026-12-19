pub mod autoharness;
pub mod bin_codec;
pub mod checker;
pub(crate) mod checker_builtins;
pub mod completeness;
pub(crate) mod completeness_report;
pub mod db;
pub(crate) mod db_disk;
pub(crate) mod db_fn_index;
pub mod evolve_lens;
pub mod formal_coverage;
pub mod gpu_graph;
pub(crate) mod gpu_graph_sym;
pub(crate) mod gpu_kernel_check;
pub(crate) mod gpu_kernel_stmts;
pub mod gpu_writes;
pub mod mir;
pub(crate) mod mir_linear;
pub(crate) mod mir_nocow;
pub mod pairwise;
pub mod pins;
pub(crate) mod pkg_digest;
pub mod pkg_meta;
pub mod pkg_meta_plan;
pub mod pure_rt;
pub mod receipt;
pub mod receipt_coverage;
pub mod resolve;
pub mod rss_profile;
pub mod spec_audit;
pub(crate) mod spec_audit_degenerate;
pub(crate) mod spec_audit_smt;
pub(crate) mod spec_audit_witness;
pub mod std_meta_bundle;
pub mod trap_report;
pub mod trust_report;
pub mod verify_gate;
pub(crate) mod verify_gate_linear;
pub(crate) mod verify_gate_trait;

pub use taut_prove::{
    CounterexampleKind, IntRangeDomain, LeanFunctionReceiptStatus, LeanReceiptState,
    LeanReceiptStateCounts, ObligationCategory, ObligationClassCounts, ObligationId,
    ObligationKind, ResolvedTypeDomain, SmtEngineMode, SmtEngineStats, TheoremAxiomAudit,
    TypeDomainResolver, active_smt_engine, dep_kernel, ghost, l0, lean4, mir_verify, modelcheck,
    optimality, proof_kernel, sep_logic, smt, smt_engine_stats, sync_solver, tactic, type_domain,
    z3_pool_stats, z3_query_stats,
};
pub use taut_prove::optimality::{
    CalibrationTuple, CostVector, OPTIMALITY_AUDIT_SCHEMA_VERSION, OptimalityAuditSection,
    OptimalityObligationReceipt, OptimalityState, OptimalityStateCounts, PROOF_ENGINE_L0_KERNEL,
    PROOF_ENGINE_LEAN4_KERNEL, PROOF_ENGINE_NONE, PROOF_ENGINE_TAUT_LEAN_CERT,
    PROOF_ENGINE_Z3_QF_BV, REASON_SPEC_PRE_GATE_FAILED, SPEC_GATE_BEHAVIORAL_CONTRACT,
    SPEC_GATE_INSUFFICIENT, SPEC_GATE_SEMANTIC_EQUIV_BODY, SPEC_GATE_UNIQUE_RESULT,
    validate_obligation, validate_optimality_section,
};
pub use taut_prove::lean4::{
    ALLOWED_TAUT_LEAN_AXIOMS, LEAN4_BRIDGE_CERT_FORMAT, LEAN4_BRIDGE_FORMAT,
    LEAN4_DEFAULT_TOOLCHAIN, LEAN4_GENERATED_LAKEFILE_MARKER, LEAN4_RECEIPT_FORMAT,
    Lean4BridgeCert, Lean4BridgeOutcome, Lean4BridgeSpecOutput, Lean4CertBundle,
    Lean4ExportContext, Lean4ExportOutput, Lean4FnObligationInfo, Lean4Manifest,
    Lean4ObligationEntry, Lean4ProofCert, Lean4Receipt, Lean4ReceiptEntry, Lean4ReceiptVerdict,
    LeanEngineTheoremOutcome, LeanSyncEngine, TAUT_LEAN_ENGINE_TAG, TAUT_LEAN_STRICT_ENGINE_TAG,
    TautLeanVerifyResult, VerifyLeanSpec, audit_lean4_dir_cross_check,
    audit_lean4_dir_with_taut_lean, audit_lean4_file_axioms_live,
    collect_local_imported_lean_digests, compute_canonical_fn_contract_sha256,
    compute_lean4_proof_sha256, compute_lean4_receipt_entry_sha256, compute_lean4_receipt_sha256,
    compute_lean_vc_key, contains_unsound_bridge_token, default_lean4_receipt_path,
    default_taut_lean_spec_path, ensure_lean4_project_files, export_program_to_lean4,
    export_program_to_lean4_with_context, export_verify_lean_bridge_spec, find_taut_lean_bin,
    find_workspace_root_for_file, has_verify_lean_attr, is_verify_lean_attr_name,
    is_verify_pin_attr_name, lean_version_tag, lean_worker_disabled,
    load_and_validate_lean4_receipt, module_ident_for_program_file,
    parse_lean4_print_axioms_per_theorem, parse_taut_lean_verify_output, parse_verify_lean_attr,
    program_has_verify_lean, resolve_lean_proof_path, resolve_project_root_for_file, scaffold_external_proof_file,
    scaffold_external_proof_file_with_import, seal_and_write_lean4_receipt, seal_lean4_receipt,
    seal_lean4_receipt_entry, set_lean_worker_disabled, shutdown_resident_lean_workers,
    shutdown_taut_lean_worker, sync_workspace_taut_spec_lean, verify_external_theorem_with_engine,
    verify_external_theorem_with_kernel, verify_external_theorem_with_taut_lean,
    verify_fn_against_lean4_receipt, verify_fn_with_lean4_bridge,
    verify_fn_with_lean4_bridge_with_engine, verify_lean4_certificates_dir,
    verify_lean4_certificates_dir_with_full_opts, verify_lean4_certificates_dir_with_opts,
    verify_standalone_lean_file_with_taut_lean, write_file_if_changed, write_lean4_export_dir,
    write_lean4_export_dir_with_context, write_lean4_receipt_atomic,
};
pub use taut_prove::modelcheck::{
    DistributedRoleSpec, DporConfig, DporReport, DporStep, MixedVersionReport, NetworkFaultModel,
    explore_concurrent_dpor, verify_distributed_composition, verify_mixed_version_upgrade,
};

pub use checker::{
    CastVerdict, CheckConfig, CheckReport, Diagnostic, ProofRecord, ProofTier, ScopedBindingDef,
    ScopedVarTypes, SemanticIndex, VerificationSummary, check_cached_verify_lean_cert,
    check_program, check_program_cli_with_meta, check_program_for_cli, check_program_with_config,
    check_type_subsumption, classify_fn_lean_receipt_state, collect_program_lean_receipt_statuses,
    emit_repro_test_from_diagnostics,
};
pub use checker_builtins::{
    BUILTIN_SIGS, BuiltinSig, BuiltinTier, builtin_tier, core_builtin_names,
    is_firewalled_std_intrinsic, std_intrinsic_replacement_hint,
};
pub use db::{
    IncrementalDb, QueryStats, bundled_std_meta_dir, bundled_std_meta_dir_for_target,
    canonical_std_rel_path, check_program_cached_on_disk, check_program_cached_on_disk_with_opts,
    check_program_cached_on_disk_with_warn_opts, check_program_protocols_cached_on_disk,
    check_program_summary_cached_on_disk, clear_fn_mem_cache, program_full_hash,
    program_signature_hash,
};
pub use formal_coverage::{
    FORMAL_COVERAGE_FORMAT, FORMAL_COVERAGE_SCHEMA_VERSION, FormalCoverageOptions,
    FormalCoverageReport, FunctionalSpecClass, FunctionalSpecSummary, FunctionFormalCoverage,
    ModuleFormalCoverage, SAFETY_CATEGORIES, SafetyCategoryCounts, TrustBoundarySite,
    TrustBoundarySummary, build_formal_coverage_report, classify_proof_category,
};
pub use gpu_graph::{GpuFusionPlan, GpuGraphNode, GpuGraphPlan};
pub use mir::{MirFnSummary, VerifiedMir};
pub use pkg_meta::{
    CachedPkgProofEntry, ExportedConstMeta, ExportedEnumMeta, ExportedFieldMeta, ExportedFnMeta,
    ExportedParamMeta, ExportedRecordMeta, ExportedTypeMeta, ExportedVariantMeta,
    PKG_META_FORMAT_VERSION, PKG_META_MAGIC, PackageMetaSummary, PkgProofSummary,
    STD_META_TARGET_FILE, build_pkg_meta, decode_pkg_meta_verified, encode_pkg_meta,
    load_pkg_meta_by_key, load_pkg_meta_by_key_readonly, load_pkg_meta_cached, pkg_meta_cache_dir,
    pkg_meta_cache_path, read_pkg_meta_verified, store_pkg_meta_by_key, store_pkg_meta_cached,
    write_pkg_meta,
};
pub use pkg_meta_plan::{PkgMetaCheckStats, meta_cache_disabled};
pub use std_meta_bundle::{
    STD_FN_META_BUNDLE_FILE, STD_FN_META_BUNDLE_MAGIC, STD_META_BUNDLE_FILE,
    STD_META_BUNDLE_MAGIC, StdMetaBundle, decode_std_fn_bundle_verified,
    decode_std_meta_bundle_verified, encode_std_fn_bundle, encode_std_meta_bundle,
    load_std_fn_bundle_cached, load_std_meta_bundle_cached, pack_std_meta_bundle_from_cache,
    write_std_meta_bundle,
};
pub use receipt::{
    AssumptionEntry, AxiomPolicyStatus, CoverageVerdict, DEFAULT_APPROVED_AXIOMS,
    FunctionVerificationBreakdown, LayerCoverageEntry, LeanFormalMetrics,
    ModuleVerificationBreakdown, ParanoidAuditReceipt, ProofEndpoint, RECEIPT_FORMAT,
    RECEIPT_SCHEMA_VERSION, ReceiptBuildOptions, ReceiptDiff, ReceiptFunctionCoverage,
    ReceiptGateOptions, ReceiptProofSummary, ReceiptVerdict, SkippedObligationEntry, SpecConeDelta,
    SpecSurfaceEntry, TCB_MODULES, VerificationReceipt, build_kova_tv_coverage,
    build_lean4_export_coverage, build_lean4_export_failed_coverage, build_verification_receipt,
    canonical_fn_body_sha256, collect_spec_cone_ids, collect_tv_fn_metadata,
    compute_layer_coverage_sha256, compute_receipt_sha256, diff_receipts, evaluate_axiom_policy,
    evaluate_receipt_gates, verify_receipt_integrity,
};
pub use autoharness::{
    AUTOHARNESS_FORMAT, AutoharnessFnResult, AutoharnessOptions, AutoharnessReport,
    AutoharnessTrapFinding, run_autoharness,
};
pub use spec_audit::{
    DegenerateDistinguishingWitness, DegenerateImplFinding, SPEC_AUDIT_FORMAT,
    SPEC_AUDIT_SCHEMA_VERSION, SpecAuditFinding, SpecAuditKind, SpecAuditOptions, SpecAuditReport,
    SpecAuditSummary, has_unique_result_attr, run_spec_audit,
};
pub use trap_report::{
    ResidualTrapReport, ResidualTrapSite, TrapKind, TrapReportSummary, collect_residual_traps,
};
pub use trust_report::{TrustConeRawInput, TrustReportOptions, extract_trust_cone_raw};
pub use taut_prove::mir_verify::{
    HybridVerifySummary, MirFnVerifyResult, MirVerifyOutcome, MirVerifyReport,
    verify_program_via_mir,
};
pub use taut_prove::modelcheck::{
    FairnessConstraint, FairnessKind, LabeledEdge, LassoCounterexample, LivenessCheckResult,
    ModelCheckCaseResult, ModelCheckSuiteReport, ModelCheckVerdict, TraceEvent,
    TraceRefinementReport, check_builtin_liveness, check_liveness_leads_to,
    check_program_protocols, export_program_quint_specs, export_program_tla_specs,
    export_quint_specs, export_tla_specs, find_fair_liveness_counterexample,
    render_program_quint_specs, render_program_tla_specs, replay_trace_jsonl_file,
    run_all_protocol_checks, verify_runtime_trace,
};
pub use taut_prove::proof_kernel::{
    FarkasLinearLe, KERNEL_PROOF_FORMAT, KernelCmp, KernelProofBundle, KernelProofCert, KernelRule,
    build_kernel_proof_bundle, build_kernel_proof_bundle_with_witnesses, compute_kernel_cert_sha256,
    export_kernel_proof_bundle, export_kernel_proof_bundle_with_witnesses, verify_kernel_cert,
    verify_kernel_proof_bundle_dir, verify_kernel_rule,
};
pub use taut_prove::smt::{
    ExportedProofCert, ProofAuditReport, begin_proof_recording, end_proof_recording,
    export_proof_certificates, solve_batch_parallel, verify_proof_certificates_dir,
};
pub use taut_prove::sync_solver::{
    DistributedAppManifest, ResolvedStreamSpec, ResolvedSubscriberSpec, ResolvedViewSpec,
    SyncArchetypeKind,
};

/// Result of running an independent differential audit comparing the AST verifier
/// (`checker::check_program`) against the exact MIR CFG verifier (`run_mir_hybrid_pass`).
#[derive(Debug, Clone)]
pub struct DifferentialAuditReport {
    /// True iff zero `ast_accepted_mir_refuted` soundness divergences were observed.
    pub sound_agreement: bool,
    pub ast_ok: bool,
    pub mir_ok: bool,
    pub ast_diagnostics_count: usize,
    pub mir_summary: HybridVerifySummary,
    /// Functions accepted by the AST verifier yet refuted with a concrete counterexample
    /// by the MIR CFG verifier — indicates an AST soundness omission bug!
    pub critical_divergences: Vec<String>,
}

/// Independently runs both the AST frontend verifier and the MIR CFG verifier (M3+M4+M5)
/// and compares their verdicts to catch frontend soundness omissions automatically.
pub fn audit_ast_mir_differential(program: &taut_syntax::Program) -> DifferentialAuditReport {
    let ast_report = checker::check_program(program);
    let (mir_diags, mir_summary) = taut_prove::mir_verify::run_mir_hybrid_pass(program);
    let ast_ok = ast_report.diagnostics.is_empty();
    let mir_ok = mir_diags.is_empty();
    let mut critical_divergences = Vec::new();
    if ast_ok && !mir_ok {
        for d in &mir_diags {
            critical_divergences.push(format!("[{}] {}", d.code, d.message));
        }
    }
    DifferentialAuditReport {
        sound_agreement: critical_divergences.is_empty(),
        ast_ok,
        mir_ok,
        ast_diagnostics_count: ast_report.diagnostics.len(),
        mir_summary,
        critical_divergences,
    }
}

/// Runs the exact MIR CFG verifier alongside the full AST verifier (`check_program`):
/// - Eligible functions proved by MIR are recorded in `HybridVerifySummary`.
/// - Any function refuted by MIR immediately fails closed with an `M0401` diagnostic
///   carrying the concrete confirmed counterexample.
/// - Unsupported functions cleanly fall back to the full AST verifier.
pub fn verify_program_hybrid(
    program: &taut_syntax::Program,
) -> (CheckReport, HybridVerifySummary) {
    verify_program_hybrid_with_config(program, CheckConfig::default())
}

pub fn verify_program_hybrid_with_config(
    program: &taut_syntax::Program,
    cfg: CheckConfig,
) -> (CheckReport, HybridVerifySummary) {
    let mut report = checker::check_program_with_config(program, cfg);
    let (mir_diags, summary) = taut_prove::mir_verify::run_mir_hybrid_pass(program);
    if !mir_diags.is_empty() {
        report.ok = false;
        report.diagnostics.extend(mir_diags);
    }
    (report, summary)
}

#[cfg(test)]
mod hybrid_tests {
    use super::*;
    use taut_syntax::parse;

    #[test]
    fn hybrid_verifier_combines_ast_checker_and_mir_prover_fail_closed() {
        let bad_prog = parse(
            r#"
pub record OrderedPair {
    lo Int
    hi Int
    where lo <= hi
}

pub pure fn make_bad_pair(a Int) OrderedPair {
    OrderedPair { lo = a + 1, hi = a }
}
"#,
        )
        .unwrap();
        let (bad_rep, bad_sum) = verify_program_hybrid(&bad_prog);
        assert!(
            !bad_rep.ok,
            "expected invalid OrderedPair construction to be refuted"
        );
        assert!(
            bad_sum.mir_refuted >= 1
                || bad_rep
                    .diagnostics
                    .iter()
                    .any(|d| d.code == "M0401" || d.code.starts_with('E')),
            "expected concrete refutation, got summary={:?} diags={:?}",
            bad_sum,
            bad_rep.diagnostics
        );

        let nan_prog = parse(
            r#"
pub record UnboundedBox {
    lo Float
    hi Float
    where lo <= hi
}
pub pure fn unsafe_width(b UnboundedBox) Float
    ensures result >= 0.0
{
    b.hi - b.lo
}
"#,
        )
        .unwrap();
        let (nan_rep, nan_sum) = verify_program_hybrid(&nan_prog);
        assert!(
            !nan_rep.ok,
            "unbounded Float `-Inf - (-Inf) = NaN` must be rejected"
        );
        assert_eq!(
            nan_sum.mir_proved, 0,
            "extended MIR must NOT falsely prove unbounded Float arithmetic"
        );
    }

    #[test]
    fn l0_rref_proves_inventory_conservation_and_old_without_z3() {
        let prog = taut_syntax::parse(
            r#"
pub record Inventory {
    avail    Int
    reserved Int
    total    Int
    where avail >= 0 && reserved >= 0 && avail + reserved == total
}

impl Inventory {
    pub fn reserve(inout self, qty Int)
        requires qty > 0 && qty <= self.avail
        ensures self.reserved == old(self.reserved) + qty
        ensures self.avail == old(self.avail) - qty
    {
        self.avail -= qty
        self.reserved += qty
    }

    pub fn try_reserve(inout self, qty Int) Bool
        requires qty > 0
    {
        if qty <= self.avail {
            self.avail -= qty
            self.reserved += qty
            true
        } else {
            false
        }
    }
}

pub fn make_stock(n Int) Inventory
    requires n >= 0
{
    Inventory { avail = n, reserved = 0, total = n }
}
"#,
        )
        .unwrap();
        let rep = crate::checker::check_program_with_options(&prog, true, true);
        assert!(
            rep.ok,
            "expected Inventory conservation to verify cleanly, got diags={:?}",
            rep.diagnostics
        );
        let l1_proofs: Vec<_> = rep
            .proofs
            .iter()
            .filter(|p| matches!(p.tier, ProofTier::L1Smt))
            .collect();
        assert!(
            l1_proofs.is_empty(),
            "expected 100% pure-Rust L0Fast proofs with ZERO Z3 calls, but got L1Smt proofs: {:?}",
            l1_proofs
        );
        assert!(
            rep.proofs.len() >= 4,
            "expected >=4 L0Fast proofs for Inventory invariants & ensures, got {:?}",
            rep.proofs
        );

        // Negative test: violating conservation (`reserved += qty + 1`) MUST be rejected!
        let bad = taut_syntax::parse(
            r#"
pub record Inventory {
    avail    Int
    reserved Int
    total    Int
    where avail >= 0 && reserved >= 0 && avail + reserved == total
}

impl Inventory {
    pub fn buggy_reserve(inout self, qty Int)
        requires qty > 0 && qty <= self.avail
    {
        self.avail -= qty
        self.reserved += qty + 1
    }
}
"#,
        )
        .unwrap();
        let bad_rep = crate::checker::check_program_with_options(&bad, true, true);
        assert!(
            !bad_rep.ok,
            "buggy_reserve breaking avail + reserved == total MUST be rejected"
        );
    }

    #[test]
    fn wave5_nested_inout_exclusivity_invariants_and_rc_freeze_builtins() {
        // 1. Positive: disjoint field swap, nested index+field inout, safe invariant field inout, mutate field inout.
        let ok_prog = taut_syntax::parse(
            r#"
pub record Mem { data Bytes }
pub record Inst { memories List[Mem] }
pub record Pair { left Int, right Int }
pub record Ordered {
    a Int
    b Int
    where a <= b
}

pub fn swap(inout x Int, inout y Int) {
    let t = x
    x = y
    y = t
}

pub fn bump_bytes(inout b Bytes) {
    if b.len() >= 4 {
        b.write_u32_le(0, 42)
    }
}

pub fn safe_inc(inout x Int)
    requires x < 1000
    ensures x == old(x) + 1
{
    x = x + 1
}

pub fn ok_cases() Int {
    var p = Pair { left = 1, right = 2 }
    swap(p.left, p.right)

    var inst = Inst { memories = [Mem { data = Bytes.filled(8, 0) }] }
    bump_bytes(inst.memories[0].data)
    inst.memories[0].data.write_u32_le(0, 7)

    var ord = Ordered { a = 1, b = 5 }
    safe_inc(ord.b)
    safe_inc(ord.a)
    safe_inc(ord.b)
    p.left + ord.b
}
"#,
        )
        .unwrap();
        let ok_rep = crate::checker::check_program_with_options(&ok_prog, true, true);
        assert!(
            ok_rep.ok,
            "valid nested inout paths should verify cleanly, got diags={:?}",
            ok_rep.diagnostics
        );

        // 2. Negative E0820: overlapping paths (`swap(p.left, p.left)`, `f(p, p.left)`, `swap(xs[i], xs[j])`)
        for (label, snippet) in [
            (
                "same field",
                "var p = Pair { left = 1, right = 2 }\nswap(p.left, p.left)",
            ),
            (
                "parent and child",
                "var p = Pair { left = 1, right = 2 }\ntake_both(p, p.left)",
            ),
            (
                "two indices on same list",
                "var xs = [1, 2]\nswap(xs[0], xs[1])",
            ),
        ] {
            let src = format!(
                "pub record Pair {{ left Int, right Int }}\npub fn swap(inout x Int, inout y Int) {{ let t = x\n x = y\n y = t }}\npub fn take_both(inout p Pair, inout x Int) {{ x = p.left }}\npub fn bad() {{\n{}\n}}\n",
                snippet
            );
            let prog = taut_syntax::parse(&src).unwrap();
            let rep = crate::checker::check_program_with_options(&prog, true, true);
            assert!(
                rep.diagnostics.iter().any(|d| d.code == "E0820"),
                "expected E0820 for {}, got {:?}",
                label,
                rep.diagnostics
            );
        }

        // 3. Negative E0203: non-place rvalue and immutable root
        for (label, snippet) in [
            ("non-place rvalue", "inc(1 + 2)"),
            ("immutable root", "let p = Pair { left = 1, right = 2 }\ninc(p.left)"),
        ] {
            let src = format!(
                "pub record Pair {{ left Int, right Int }}\npub fn inc(inout x Int) {{ x = x + 1 }}\npub fn bad() {{\n{}\n}}\n",
                snippet
            );
            let prog = taut_syntax::parse(&src).unwrap();
            let rep = crate::checker::check_program_with_options(&prog, true, true);
            assert!(
                rep.diagnostics.iter().any(|d| d.code == "E0203"),
                "expected E0203 for {}, got {:?}",
                label,
                rep.diagnostics
            );
        }

        // 4. Negative E0502: passing an unsealed mutated whole record before restoring `where` (`D-65`)
        let e502_prog = taut_syntax::parse(
            r#"
pub record Ordered { a Int, b Int where a <= b }
pub fn touch(inout o Ordered) {}
pub fn bad() {
    var o = Ordered { a = 1, b = 2 }
    o.a = 10
    touch(o)
    o.b = 20
}
"#,
        )
        .unwrap();
        let e502_rep = crate::checker::check_program_with_options(&e502_prog, true, true);
        assert!(
            e502_rep.diagnostics.iter().any(|d| d.code == "E0502"),
            "expected E0502 for unsealed whole record inout escape, got {:?}",
            e502_rep.diagnostics
        );

        // 5. Negative E0421: mutating field of invariant record via `inout` breaking `where`
        let e421_prog = taut_syntax::parse(
            r#"
pub record Ordered { a Int, b Int where a <= b }
pub fn bump_big(inout x Int) ensures x == old(x) + 10 { x = x + 10 }
pub fn bad() {
    var o = Ordered { a = 1, b = 2 }
    bump_big(o.a)
}
"#,
        )
        .unwrap();
        let e421_rep = crate::checker::check_program_with_options(&e421_prog, true, true);
        assert!(
            e421_rep.diagnostics.iter().any(|d| d.code == "E0421"),
            "expected E0421 when inout field call breaks parent record where invariant, got {:?}",
            e421_rep.diagnostics
        );

        // 6. StdIntrinsic firewall + exact type preservation for `rc_freeze_immortal` & `rc_is_immortal`
        let mut user_freeze = taut_syntax::parse(
            r#"
pub record Pair { left Int, right Int }
pub fn bad(p Pair) Bool {
    let f = rc_freeze_immortal(p)
    rc_is_immortal(f)
}
"#,
        )
        .unwrap();
        user_freeze.source_files = vec!["app/main.taut".into()];
        let uf_rep = crate::checker::check_program_with_options(&user_freeze, true, true);
        assert!(
            uf_rep.diagnostics.iter().any(|d| d.code == "E0217"),
            "rc_freeze_immortal outside std/ must fail with E0217, got {:?}",
            uf_rep.diagnostics
        );

        let mut std_freeze = taut_syntax::parse(
            r#"
pub record Pair { left Int, right Int }
pub fn freeze_ok(p Pair) Int {
    let f = rc_freeze_immortal(p)
    if rc_is_immortal(f) { f.left + f.right } else { 0 }
}
"#,
        )
        .unwrap();
        std_freeze.source_files = vec!["std/sync/frozen.taut".into()];
        let sf_rep = crate::checker::check_program_with_options(&std_freeze, true, true);
        assert!(
            sf_rep.ok,
            "rc_freeze_immortal inside std/ must preserve Pair type cleanly, got {:?}",
            sf_rep.diagnostics
        );
    }

    #[test]
    fn wave5_mem_no_cow_static_contract_positive_and_negative() {
        // Positive: inout mutation + dead-alias last-use move pass `@mem.no_cow`
        let ok_prog = taut_syntax::parse(
            r#"
import std.mem

@mem.no_cow
pub fn clean_no_cow(inout xs List[Int]) Int {
    xs.push(1)
    var local_xs = [10, 20]
    var moved = local_xs
    moved.push(30)
    len(xs) + len(moved)
}
"#,
        )
        .unwrap();
        let ok_rep = crate::checker::check_program_with_options(&ok_prog, true, true);
        assert!(
            ok_rep.ok,
            "clean @mem.no_cow function should pass, got {:?}",
            ok_rep.diagnostics
        );
        assert!(
            ok_rep.mir.no_cow_fns.contains("clean_no_cow"),
            "VerifiedMir.no_cow_fns must contain clean_no_cow, got {:?}",
            ok_rep.mir.no_cow_fns
        );

        // Negative Pattern A: mutating an RC local while a live alias survives after mutation
        let bad_a = taut_syntax::parse(
            r#"
import std.mem

@mem.no_cow
pub fn bad_live_alias() Int {
    var xs = [1, 2]
    let alias = xs
    xs.push(3)
    len(alias)
}
"#,
        )
        .unwrap();
        let rep_a = crate::checker::check_program_with_options(&bad_a, true, true);
        assert!(
            rep_a.diagnostics.iter().any(|d| d.code == "E0704"),
            "expected E0704 for Pattern A live alias CoW mutation, got {:?}",
            rep_a.diagnostics
        );

        // Negative Pattern B: mutating a copy derived from a non-`inout` borrowed RC parameter
        let bad_b = taut_syntax::parse(
            r#"
import std.mem

@mem.no_cow
pub fn bad_borrowed_param_copy(xs List[Int]) Int {
    var copy = xs
    copy.push(1)
    len(copy)
}
"#,
        )
        .unwrap();
        let rep_b = crate::checker::check_program_with_options(&bad_b, true, true);
        assert!(
            rep_b.diagnostics.iter().any(|d| d.code == "E0704"),
            "expected E0704 for Pattern B borrowed param copy mutation, got {:?}",
            rep_b.diagnostics
        );
    }

    #[test]
    fn def39_no_cow_typed_method_resolution_no_cross_type_collision() {
        // Exact Spindle + std/mem/span.taut collision repro:
        // 1. Unrelated user record `ReNfa` defines `fn add(inout self, x Int)`.
        // 2. Non-RC `SpanView[T]` (pure Ptr[T] + Int) and hybrid RC+Ptr `HybridBuf`
        //    both call `self.ptr.add(...)` inside `@mem.no_cow` -> MUST PASS (0 E0704).
        // 3. Another RC record `ReadOnlyView` defines non-`inout` `fn add(self, x Int)` -> MUST PASS.
        let ok_prog = taut_syntax::parse(
            r#"
import std.mem

pub record ReNfa {
    xs List[Int]
}

impl ReNfa {
    pub fn add(inout self, x Int) {
        self.xs.push(x)
    }
}

pub record SpanView[T] {
    ptr Ptr[T]
    len Int
    where len >= 0
}

impl[T] SpanView[T] {
    @mem.no_cow
    pub fn subspan(self, start Int, count Int) SpanView[T]
        requires start >= 0 && count >= 0 && start + count <= self.len
        ensures result.len == count
    {
        let p = unsafe { self.ptr.add(start) }
        SpanView { ptr = p, len = count }
    }

    @mem.no_cow
    pub unsafe fn get(self, i Int) T
        requires 0 <= i && i < self.len
    {
        unsafe { self.ptr.add(i).read() }
    }
}

pub record HybridBuf {
    owner List[Int]
    ptr Ptr[UInt8]
    len Int
    where len >= 0
}

impl HybridBuf {
    @mem.no_cow
    pub unsafe fn byte_at(self, i Int) UInt8
        requires 0 <= i && i < self.len
    {
        unsafe { self.ptr.add(i).read() }
    }
}

pub record ReadOnlyView {
    xs List[Int]
}

impl ReadOnlyView {
    pub fn add(self, x Int) Int {
        len(self.xs) + x
    }
}

@mem.no_cow
pub fn use_readonly_add(v ReadOnlyView) Int {
    v.add(1)
}
"#,
        )
        .unwrap();
        let ok_rep = crate::checker::check_program_with_options(&ok_prog, true, true);
        assert!(
            ok_rep.ok,
            "DEF-39: ReNfa.add(inout self) must NOT poison Ptr.add or read-only add in @mem.no_cow, got {:?}",
            ok_rep.diagnostics
        );
        assert!(ok_rep.mir.no_cow_fns.contains("use_readonly_add"));

        // Negative control: calling `ReNfa.add(inout self)` on a non-`inout` `ReNfa`
        // inside `@mem.no_cow` MUST STILL fail with `E0704`!
        let bad_prog = taut_syntax::parse(
            r#"
import std.mem

pub record ReNfa {
    xs List[Int]
}

impl ReNfa {
    pub fn add(inout self, x Int) {
        self.xs.push(x)
    }
}

@mem.no_cow
pub fn bad_cow(r ReNfa) {
    r.add(1)
}
"#,
        )
        .unwrap();
        let bad_rep = crate::checker::check_program_with_options(&bad_prog, true, true);
        assert!(
            bad_rep.diagnostics.iter().any(|d| d.code == "E0704"),
            "expected E0704 when calling ReNfa.add(inout self) on borrowed ReNfa in @mem.no_cow, got {:?}",
            bad_rep.diagnostics
        );

        // Negative control inside nested block (exercises NodeId-keyed `hir.method_calls`
        // for block-scoped local not present in outer `var_types`)!
        let bad_nested = taut_syntax::parse(
            r#"
import std.mem

pub record ReNfa {
    xs List[Int]
}

impl ReNfa {
    pub fn add(inout self, x Int) {
        self.xs.push(x)
    }
}

@mem.no_cow
pub fn bad_nested_cow(r ReNfa, flag Bool) {
    if flag {
        var copy = r
        copy.add(1)
    }
}
"#,
        )
        .unwrap();
        let bad_nested_rep = crate::checker::check_program_with_options(&bad_nested, true, true);
        assert!(
            bad_nested_rep.diagnostics.iter().any(|d| d.code == "E0704"),
            "expected E0704 for nested block copy.add(1) via hir.method_calls, got {:?}",
            bad_nested_rep.diagnostics
        );
    }

    #[test]
    fn wave6a_completeness_mir_lower_and_m5_targets_met() {
        let rep = crate::completeness_report::build_completeness_report();
        let mir_lower = &rep.layer_scores[crate::completeness::PipelineLayer::MirLower.label()];
        let mir_m5 = &rep.layer_scores[crate::completeness::PipelineLayer::MirM5Verify.label()];
        assert!(
            mir_lower.full_pct() >= 91.0,
            "MIR Lower must reach >= 91.0%, got {:.1}% ({}/{})",
            mir_lower.full_pct(),
            mir_lower.full,
            mir_lower.applicable()
        );
        assert!(
            mir_m5.full_pct() >= 90.0,
            "MIR M5 Verify must reach >= 90.0%, got {:.1}% ({}/{})",
            mir_m5.full_pct(),
            mir_m5.full,
            mir_m5.applicable()
        );
    }

    #[test]
    fn verified_hir_expr_types_json_serde_roundtrip() {
        let prog = taut_syntax::parse(
            "pub fn f(x UInt8) Option[UInt8] { let a Option[UInt8] = None\n if x > 0u8 { Some(x) } else { a } }",
        )
        .unwrap();
        let rep = check_program(&prog);
        assert!(rep.ok, "unexpected diagnostics: {:?}", rep.diagnostics);
        assert!(!rep.mir.hir.type_pool.is_empty());
        assert!(!rep.mir.hir.expr_type_ids.is_empty());
        let json = serde_json::to_string(&rep.mir.hir).unwrap();
        let decoded: taut_syntax::VerifiedHir = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded, rep.mir.hir);
    }

    #[test]
    fn verified_hir_records_concrete_types_and_inferred_call_type_args() {
        let src = r#"
pub record Box[T] {
    pub val T
}

impl[T] Box[T] {
    pub fn make(v T) Box[T] {
        Box { val = v }
    }

    pub fn pair[U](self, other U) (T, U) {
        (self.val, other)
    }
}

pub fn apply_fn[A, B](x A, f fn(A) B) B {
    f(x)
}

pub fn ret_none() Option[Text] {
    None
}

pub fn take_opt(x Option[Text]) Int {
    match x {
        Some(_) => 1
        None => 0
    }
}

pub fn test_hir_completeness() Int {
    let b1 = Box.make("hello")
    let b2 = b1
    let p = b2.pair(42)
    let (a, xs) (Option[Text], List[Int]) = (None, [])
    let Box { val } = b2
    let r = apply_fn(42, |n| "ok")
    discard take_opt(None)
    discard ret_none()
    discard (p, a, xs, val, r)
    0
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(rep.ok, "unexpected diagnostics: {:?}", rep.diagnostics);
        let hir = &rep.mir.hir;

        // 1. Generic method calls must record concrete inferred type_args (not empty Vec).
        let make_mc = hir
            .method_calls
            .values()
            .find(|mc| mc.method_name == "make")
            .expect("expected VerifiedHir method_call for Box.make");
        assert_eq!(
            make_mc.type_args.iter().map(|t| t.display_name()).collect::<Vec<_>>(),
            vec!["Text"],
            "Box.make(\"hello\") must record inferred type_args=[Text], got {:?}",
            make_mc.type_args
        );
        assert_eq!(make_mc.ret_ty.display_name(), "Box[Text]");

        let pair_mc = hir
            .method_calls
            .values()
            .find(|mc| mc.method_name == "pair")
            .expect("expected VerifiedHir method_call for b2.pair");
        assert_eq!(pair_mc.receiver_ty.display_name(), "Box[Text]");
        assert_eq!(
            pair_mc.type_args.iter().map(|t| t.display_name()).collect::<Vec<_>>(),
            vec!["Int"],
            "b2.pair(42) must record inferred method type_args=[Int], got {:?}",
            pair_mc.type_args
        );
        assert_eq!(pair_mc.ret_ty.display_name(), "(Text, Int)");

        // 2. Pass-2 lambda-inferred generic fn call must record ALL type args [Int, Text].
        let apply_gc = hir
            .generic_calls
            .values()
            .find(|gc| gc.callee_name == "apply_fn")
            .expect("expected VerifiedHir generic_call for apply_fn");
        assert_eq!(
            apply_gc.type_args.iter().map(|t| t.display_name()).collect::<Vec<_>>(),
            vec!["Int", "Text"],
            "apply_fn(42, |n| \"ok\") must record Pass-2 inferred type_args=[Int, Text], got {:?}",
            apply_gc.type_args
        );

        // 3. Contextual expected types must refine `Any` placeholders (`None`, `[]`, `(None, [])`)
        //    in `VerifiedHir.expr_type` for let-tuple, return tail, and call arguments.
        let mut saw_concrete_tuple = false;
        let mut saw_concrete_list = false;
        let mut concrete_opt_none_count = 0usize;
        for (nid, _) in &hir.expr_type_ids {
            if let Some(ty) = hir.expr_type(*nid) {
                let disp = ty.display_name();
                if disp == "(Option[Text], List[Int])" {
                    saw_concrete_tuple = true;
                }
                if disp == "List[Int]" {
                    saw_concrete_list = true;
                }
                if disp == "Option[Text]" {
                    concrete_opt_none_count += 1;
                }
            }
        }
        assert!(
            saw_concrete_tuple,
            "expected concrete `(Option[Text], List[Int])` in VerifiedHir.expr_type"
        );
        assert!(
            saw_concrete_list,
            "expected concrete `List[Int]` for `[]` inside let-tuple in VerifiedHir.expr_type"
        );
        assert!(
            concrete_opt_none_count >= 3,
            "expected concrete `Option[Text]` for `None` in ret_none, take_opt(None), and let-tuple, got {}",
            concrete_opt_none_count
        );
    }
}
