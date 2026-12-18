//! Taut formal proof, SMT/Z3, MIR CFG verification, model-checking, ghost-erasure,
//! and distributed sync-topology solver engine.
//!
//! Purely depends on `taut-syntax` and `taut-mir` (zero circular dependency with
//! `taut-verify`'s typechecker; 100% `wasm32-unknown-unknown` compatible).

pub mod alethe;
pub mod dep_kernel;
pub mod diag;
pub mod ghost;
pub mod l0;
pub mod lean4;
pub mod mir_verify;
pub mod modelcheck;
pub mod optimality;
pub mod proof_kernel;
pub mod purity;
pub mod sep_logic;
pub mod smt;
pub mod sync_solver;
pub mod tactic;
pub(crate) mod tactic_bridge;
pub mod type_domain;

pub use alethe::{
    ALETHE_MANIFEST_FORMAT, AletheCheckStats, AletheExpr, AletheManifest, AletheManifestEntry,
    extract_smt2_assert_premises, parse_alethe_expr, verify_alethe_proof_dir, verify_alethe_script,
};
pub use dep_kernel::{
    CtorDecl, DEP_KERNEL_CERT_FORMAT, DefDecl, DepKernelCertBundle, EnvEntry, InductiveDecl,
    KernelDecl, KernelEnv, KernelError, Level, LocalCtx, RecursorInfo, RecursorRule, Term,
    compute_dep_kernel_bundle_sha256, export_dep_kernel_bundle, verify_dep_kernel_bundle_dir,
    write_dep_kernel_bundle,
};
pub use diag::{
    CastVerdict, CounterexampleKind, Diagnostic, LeanFunctionReceiptStatus, LeanReceiptState,
    LeanReceiptStateCounts, ObligationCategory, ObligationClassCounts, ObligationId,
    ObligationKind, ProofRecord, ProofTier, TheoremAxiomAudit,
};
pub use type_domain::{
    IntRangeDomain, ResolvedTypeDomain, TypeDomainResolver, collect_comptime_type_props,
    collect_comptime_type_props_with_layout,
};
pub use l0::AffineFloat;
pub use lean4::{
    ALLOWED_TAUT_LEAN_AXIOMS, LEAN4_BRIDGE_FORMAT, Lean4CertBundle, Lean4ExportContext,
    Lean4ExportOutput, Lean4Manifest, Lean4ObligationEntry, Lean4ProofCert,
    LeanEngineTheoremOutcome, LeanSyncEngine, TAUT_LEAN_ENGINE_TAG, TAUT_LEAN_STRICT_ENGINE_TAG,
    TautLeanSmtOutcome, TautLeanVerifyResult, audit_lean4_dir_cross_check,
    audit_lean4_dir_with_taut_lean, compute_lean4_proof_sha256, export_program_to_lean4,
    export_program_to_lean4_with_context, find_taut_lean_bin, is_taut_lean_smt2_unsupported,
    lean_worker_disabled, parse_taut_lean_verify_output, run_taut_lean_solve_smt2,
    run_taut_lean_verify_file, run_taut_lean_verify_file_oneshot, run_taut_lean_verify_source,
    run_taut_lean_verify_source_oneshot, set_lean_worker_disabled, shutdown_resident_lean_workers,
    shutdown_taut_lean_worker, verify_lean4_certificates_dir,
    verify_lean4_certificates_dir_with_full_opts, verify_lean4_certificates_dir_with_opts,
    write_lean4_export_dir, write_lean4_export_dir_with_context,
};
pub use mir_verify::{
    HybridVerifySummary, MirFnVerifyResult, MirVerifyOutcome, MirVerifyReport,
    run_mir_hybrid_pass, verify_program_via_mir, verify_program_via_mir_m5,
};
pub use modelcheck::{
    DporConfig, DporReport, DporStep, FairnessConstraint, FairnessKind, LabeledEdge,
    LassoCounterexample, LivenessCheckResult, ModelCheckCaseResult, ModelCheckSuiteReport,
    ModelCheckVerdict, TraceEvent, TraceRefinementReport, check_builtin_liveness,
    check_liveness_leads_to, check_program_protocols, check_program_protocols_with_comptime_props,
    explore_concurrent_dpor,
    export_program_quint_specs, export_program_tla_specs, export_quint_specs, export_tla_specs,
    find_fair_liveness_counterexample, render_program_quint_specs, render_program_tla_specs,
    replay_trace_jsonl_file, run_all_protocol_checks, verify_runtime_trace,
};
pub use optimality::{
    CalibrationTuple, CostVector, OPTIMALITY_AUDIT_SCHEMA_VERSION, OptimalityAuditSection,
    OptimalityObligationReceipt, OptimalityState, OptimalityStateCounts, PROOF_ENGINE_L0_KERNEL,
    PROOF_ENGINE_LEAN4_KERNEL, PROOF_ENGINE_NONE, PROOF_ENGINE_TAUT_LEAN_CERT,
    PROOF_ENGINE_Z3_QF_BV, REASON_SPEC_PRE_GATE_FAILED, SPEC_GATE_BEHAVIORAL_CONTRACT,
    SPEC_GATE_INSUFFICIENT, SPEC_GATE_SEMANTIC_EQUIV_BODY, SPEC_GATE_UNIQUE_RESULT,
    validate_obligation, validate_optimality_section,
};
pub use purity::{
    PurityTables, build_pure_method_name_set, infer_private_pure_fns,
    infer_private_pure_fns_with_tables, infer_private_pure_methods,
    infer_private_pure_methods_with_tables,
};
pub use proof_kernel::{
    FarkasLinearLe, KERNEL_PROOF_FORMAT, KernelBvOp, KernelCmp, KernelProofBundle, KernelProofCert,
    KernelRule, build_kernel_proof_bundle, build_kernel_proof_bundle_with_witnesses,
    compute_kernel_cert_sha256, export_kernel_proof_bundle,
    export_kernel_proof_bundle_with_witnesses, verify_kernel_cert, verify_kernel_proof_bundle_dir,
    verify_kernel_rule,
};
pub use smt::{
    ExportedProofCert, ProofAuditReport, SmtEngineMode, SmtEngineStats, active_smt_engine,
    begin_proof_recording, end_proof_recording, export_proof_certificates, smt_engine_stats,
    solve_batch_parallel, verify_proof_certificates_dir, z3_pool_stats, z3_query_stats,
};
pub use sync_solver::{
    DistributedAppManifest, ResolvedStreamSpec, ResolvedSubscriberSpec, ResolvedViewSpec,
    SyncArchetypeKind,
};
