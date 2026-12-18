//! Phase 4.1b · Strictly Read-Only Optimality Audit (`taut check --audit-optimality`).
//!
//! Never rewrites user source code, ASTs, MIR, or lowering output.
//! 1. Runs Spec Sufficiency Hard Pre-Gate (`run_spec_audit` with `require_unique_or_spec: true`).
//! 2. Extracts real frontend IR metrics from `VerifiedHir`, `taut-mir`, and `taut-lower::async_cfg`
//!    (leaving unmeasured `CostVector` dimensions strictly `None` — never fabricated as `0`).
//! 3. Classifies every audited function into the frozen 5-state `OptimalityState` under the
//!    two-sided clamping law `L <= OPT <= U <= C0` and validates fail-closed with
//!    `validate_optimality_section` before rendering or attaching to `VerificationReceipt`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_lower::async_cfg::{AsyncCfg, AsyncCfgTerm, build_async_cfg_preempt_all_loops};
use taut_mir::rc_analysis::{BuiltinRcReturn, classify_common_builtin_rc_return, is_consuming_cow_builtin};
use taut_mir::{MirFunction, MirInst};
use taut_syntax::ast_visit::{collect_all_idents_expr, collect_all_idents_stmt};
use taut_syntax::{AssignOp, ExprKind, FnDecl, Item, LayoutEngine, Program, Stmt, TypeExpr};
use taut_verify::{
    CalibrationTuple, CheckReport, CostVector, LeanReceiptState, OptimalityAuditSection,
    OptimalityObligationReceipt, OptimalityState, PROOF_ENGINE_L0_KERNEL, PROOF_ENGINE_NONE,
    REASON_SPEC_PRE_GATE_FAILED, SPEC_GATE_BEHAVIORAL_CONTRACT, SPEC_GATE_INSUFFICIENT,
    SPEC_GATE_SEMANTIC_EQUIV_BODY, SPEC_GATE_UNIQUE_RESULT, SpecAuditKind, SpecAuditOptions,
    SpecAuditReport, canonical_fn_body_sha256, canonical_std_rel_path, collect_spec_cone_ids,
    has_unique_result_attr, run_spec_audit, validate_optimality_section,
};

pub(crate) struct OptimalityAuditCliOptions {
    pub target: String,
    pub target_arch: String,
    pub include_std: bool,
    pub include_tests: bool,
}

pub(crate) struct OptimalityAuditOutput {
    pub section: OptimalityAuditSection,
    pub spec_audit: SpecAuditReport,
}

fn is_std_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| canonical_std_rel_path(p).is_some())
}

fn is_test_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files.get(file_id as usize).is_some_and(|p| {
        let norm = p.replace('\\', "/");
        let fname = norm.rsplit('/').next().unwrap_or(&norm);
        fname.ends_with("_test.taut") || fname.ends_with("_test.taut.md")
    })
}

fn display_file(prog: &Program, file_id: u32) -> String {
    prog.source_files
        .get(file_id as usize)
        .map(|p| {
            if let Some(rel) = canonical_std_rel_path(p) {
                rel
            } else {
                std::path::Path::new(p)
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
                    .unwrap_or_else(|| p.clone())
            }
        })
        .unwrap_or_else(|| "<input>".to_string())
}

fn should_skip_fn(prog: &Program, f: &FnDecl, include_std: bool, include_tests: bool) -> bool {
    if f.is_ghost
        || f.is_comptime
        || f.is_evolution_lens_fn()
        || f.attrs
            .iter()
            .any(|a| matches!(a.name.as_str(), "proof.fn" | "verify.model_check"))
    {
        return true;
    }
    if !include_std && is_std_file(prog, f.span.file_id) {
        return true;
    }
    if !include_tests
        && (f.is_test
            || f.attrs.iter().any(|a| a.name == "test")
            || is_test_file(prog, f.span.file_id))
    {
        return true;
    }
    false
}

/// Read-only extraction of frontend MIR metrics (`heap_alloc_count`, `rc_cow_ops`,
/// and strictly read-only `atomic_fence_ops`). Never fakes missing metrics as `0`.
fn extract_pure_mir_cost(mf_opt: Option<&MirFunction>, verified_no_heap: bool) -> CostVector {
    let mut cv = CostVector::default();
    if verified_no_heap {
        cv.heap_alloc_count = Some(0);
    }
    let Some(mf) = mf_opt else {
        return cv;
    };
    if taut_mir::has_unsupported_inst(mf) {
        // Outside modeled MIR subset: keep unmeasured dimensions strictly `None`.
        return cv;
    }
    let mut heap_allocs: u64 = 0;
    let mut rc_cow_ops: u64 = 0;
    let mut atomic_ops: u64 = 0;
    for bb in &mf.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord {
                    stack_promoted,
                    reuse_from,
                    ..
                } => {
                    if !*stack_promoted && reuse_from.is_none() {
                        heap_allocs += 1;
                    }
                }
                MirInst::AllocList { .. } | MirInst::AllocTuple { .. } => {
                    heap_allocs += 1;
                }
                MirInst::AllocEnum { fields, .. } => {
                    if !fields.is_empty() {
                        heap_allocs += 1;
                    }
                }
                MirInst::DropLocal { .. } => {
                    rc_cow_ops += 1;
                }
                MirInst::StoreIndex { .. } => {
                    if !mf.is_no_cow {
                        rc_cow_ops += 1;
                    }
                }
                MirInst::Call { callee, .. } => {
                    if callee == "atomic_fence" || callee.starts_with("atomic_") {
                        // Read-only observation only (Phase 4.0 §1.1.5 Sync Safety Guardrail).
                        atomic_ops += 1;
                    }
                    if is_consuming_cow_builtin(callee)
                        || matches!(callee.as_str(), "push" | "list_push" | "list_pop_shrink")
                    {
                        rc_cow_ops += 1;
                    }
                    if matches!(
                        classify_common_builtin_rc_return(callee),
                        Some(BuiltinRcReturn::FreshOwned)
                    ) {
                        heap_allocs += 1;
                    }
                }
                _ => {}
            }
        }
    }
    cv.heap_alloc_count = Some(if verified_no_heap || mf.is_no_heap_alloc {
        0
    } else {
        heap_allocs
    });
    cv.rc_cow_ops = Some(rc_cow_ops);
    cv.atomic_fence_ops = Some(atomic_ops);
    cv
}

struct AsyncFrameMetrics {
    baseline_frame_bytes: u64,
    max_live_state_bytes: u64,
    partition_lower_bound_bytes: u64,
}

/// Computes exact read-only backward liveness over reachable `AsyncCfg` blocks to obtain
/// current payload bytes (`C0`), max simultaneously live state bytes across suspension points,
/// and the `StaticRcMaskPartition` lower bound (`L_part <= OPT_part <= C0`).
fn analyze_async_cfg_frame(f: &FnDecl, cfg: &AsyncCfg) -> AsyncFrameMetrics {
    const HEADER_SLOTS: u64 = 4; // state, poll_fn_ptr, result, active_child_frame (32B)
    let total_slots = (cfg.total_slots.max(HEADER_SLOTS as i64)) as u64;
    let baseline_frame_bytes = total_slots * 8;
    let n = cfg.blocks.len();
    if n == 0 {
        return AsyncFrameMetrics {
            baseline_frame_bytes,
            max_live_state_bytes: 0,
            partition_lower_bound_bytes: HEADER_SLOTS * 8,
        };
    }

    let frame_vars: BTreeSet<&str> = cfg.frame_slots.keys().map(|s| s.as_str()).collect();
    let param_names: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();

    // Reachability BFS from entry block 0.
    let mut reachable = vec![false; n];
    let mut q = VecDeque::new();
    reachable[0] = true;
    q.push_back(0usize);
    while let Some(bi) = q.pop_front() {
        let mut push = |t: usize| {
            if t < n && !reachable[t] {
                reachable[t] = true;
                q.push_back(t);
            }
        };
        match &cfg.blocks[bi].term {
            AsyncCfgTerm::Goto(t) | AsyncCfgTerm::PreemptBackEdge(t) => push(*t),
            AsyncCfgTerm::Branch { then_bb, else_bb, .. } => {
                push(*then_bb);
                push(*else_bb);
            }
            AsyncCfgTerm::Await { next_bb, .. } => push(*next_bb),
            AsyncCfgTerm::Return(_) => {}
        }
    }

    // Per-block gen/kill sets restricted to `frame_vars`.
    let mut gen_sets: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut kill_sets: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    for (bi, bb) in cfg.blocks.iter().enumerate() {
        if !reachable[bi] {
            continue;
        }
        let mut blk_gen = BTreeSet::new();
        let mut kill = BTreeSet::new();
        for stmt in &bb.stmts {
            let mut refs = BTreeSet::new();
            let mut killed_var: Option<&str> = None;
            if let Stmt::Assign {
                target,
                op: AssignOp::Set,
                value,
                ..
            } = stmt
                && let ExprKind::Ident(lhs) = &target.kind
                && frame_vars.contains(lhs.as_str())
            {
                collect_all_idents_expr(value, &mut refs);
                killed_var = Some(lhs.as_str());
            } else {
                collect_all_idents_stmt(stmt, &mut refs);
            }
            for r in refs {
                if frame_vars.contains(r.as_str()) && !kill.contains(&r) {
                    blk_gen.insert(r);
                }
            }
            if let Some(k) = killed_var {
                kill.insert(k.to_string());
            }
        }
        let mut term_refs = BTreeSet::new();
        match &bb.term {
            AsyncCfgTerm::Branch { cond, .. } => collect_all_idents_expr(cond, &mut term_refs),
            AsyncCfgTerm::Await { child_expr, .. } => {
                collect_all_idents_expr(child_expr, &mut term_refs)
            }
            AsyncCfgTerm::Return(Some(e)) => collect_all_idents_expr(e, &mut term_refs),
            AsyncCfgTerm::Goto(_) | AsyncCfgTerm::PreemptBackEdge(_) | AsyncCfgTerm::Return(None) => {
            }
        }
        for r in term_refs {
            if frame_vars.contains(r.as_str()) && !kill.contains(&r) {
                blk_gen.insert(r);
            }
        }
        gen_sets[bi] = blk_gen;
        kill_sets[bi] = kill;
    }

    // Standard backward dataflow fixpoint.
    let mut live_in: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut live_out: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..n).rev() {
            if !reachable[bi] {
                continue;
            }
            let mut out = BTreeSet::new();
            match &cfg.blocks[bi].term {
                AsyncCfgTerm::Goto(t) | AsyncCfgTerm::PreemptBackEdge(t) => {
                    if *t < n {
                        out.extend(live_in[*t].iter().cloned());
                    }
                }
                AsyncCfgTerm::Branch { then_bb, else_bb, .. } => {
                    if *then_bb < n {
                        out.extend(live_in[*then_bb].iter().cloned());
                    }
                    if *else_bb < n {
                        out.extend(live_in[*else_bb].iter().cloned());
                    }
                }
                AsyncCfgTerm::Await {
                    bind_var, next_bb, ..
                } => {
                    if *next_bb < n {
                        for v in &live_in[*next_bb] {
                            if bind_var.as_deref() != Some(v.as_str()) {
                                out.insert(v.clone());
                            }
                        }
                    }
                }
                AsyncCfgTerm::Return(_) => {}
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

    // Collect suspension states: Entry (state 0, constructor -> first poll), Await, PreemptBackEdge.
    let mut states: Vec<BTreeSet<String>> = Vec::new();
    let entry_live: BTreeSet<String> = live_in[0]
        .iter()
        .filter(|v| param_names.contains(*v))
        .cloned()
        .collect();
    states.push(entry_live);
    for (bi, bb) in cfg.blocks.iter().enumerate() {
        if !reachable[bi] {
            continue;
        }
        match &bb.term {
            AsyncCfgTerm::Await {
                bind_var, next_bb, ..
            } if *next_bb < n => {
                let s: BTreeSet<String> = live_in[*next_bb]
                    .iter()
                    .filter(|v| bind_var.as_deref() != Some(v.as_str()))
                    .cloned()
                    .collect();
                states.push(s);
            }
            AsyncCfgTerm::PreemptBackEdge(target) if *target < n => {
                states.push(live_in[*target].clone());
            }
            _ => {}
        }
    }

    let mut max_total: u64 = 0;
    let mut max_rc: u64 = 0;
    let mut max_non_rc: u64 = 0;
    for st in &states {
        let tot = st.len() as u64;
        let rc = st.iter().filter(|v| cfg.rc_vars.contains(*v)).count() as u64;
        let non_rc = tot - rc;
        max_total = max_total.max(tot);
        max_rc = max_rc.max(rc);
        max_non_rc = max_non_rc.max(non_rc);
    }

    let max_live_state_bytes = max_total * 8;
    let partition_lower_bound_bytes = ((HEADER_SLOTS + max_rc + max_non_rc) * 8).min(baseline_frame_bytes);
    AsyncFrameMetrics {
        baseline_frame_bytes,
        max_live_state_bytes,
        partition_lower_bound_bytes,
    }
}

struct AsyncTypeTables {
    alias_bases: BTreeMap<String, TypeExpr>,
    record_names: BTreeSet<String>,
    enum_names: BTreeSet<String>,
    enum_tags: BTreeMap<String, i64>,
    fn_ret_tys: BTreeMap<String, Option<TypeExpr>>,
    layout_engine: LayoutEngine,
}

impl AsyncTypeTables {
    fn from_program(prog: &Program) -> Self {
        let mut alias_bases = BTreeMap::new();
        let mut record_names = BTreeSet::new();
        let mut enum_names = BTreeSet::new();
        let mut enum_tags = BTreeMap::new();
        let mut fn_ret_tys = BTreeMap::new();
        for item in &prog.items {
            match item {
                Item::TypeAlias(ta) => {
                    alias_bases.insert(ta.name.clone(), ta.base.clone());
                }
                Item::Record(r) => {
                    record_names.insert(r.name.clone());
                }
                Item::Enum(e) => {
                    enum_names.insert(e.name.clone());
                    for (idx, v) in e.variants.iter().enumerate() {
                        enum_tags.insert(format!("{}::{}", e.name, v.name), idx as i64);
                    }
                }
                Item::Fn(f) if !f.is_comptime => {
                    fn_ret_tys.insert(f.name.clone(), f.ret_ty.clone());
                }
                Item::ExternFn(ef) => {
                    fn_ret_tys.insert(ef.name.clone(), ef.ret_ty.clone());
                }
                _ => {}
            }
        }
        Self {
            alias_bases,
            record_names,
            enum_names,
            enum_tags,
            fn_ret_tys,
            layout_engine: LayoutEngine::from_program(prog),
        }
    }
}

/// Runs the strictly read-only Phase 4.1b optimality audit over a checked program.
pub(crate) fn run_optimality_audit(
    prog: &Program,
    report: &CheckReport,
    opts: &OptimalityAuditCliOptions,
) -> Result<OptimalityAuditOutput, String> {
    // Step 1: Spec Sufficiency Hard Pre-Gate (`--require-unique-or-spec`).
    let spec_audit = run_spec_audit(
        prog,
        Some(report),
        &SpecAuditOptions {
            target: opts.target.clone(),
            include_std: opts.include_std,
            include_tests: opts.include_tests,
            require_unique_or_spec: true,
        },
    );

    let proved_unique: BTreeSet<&str> = spec_audit
        .proved_unique_fns
        .iter()
        .map(|s| s.as_str())
        .collect();
    let mut failed_spec_gate: BTreeSet<&str> = BTreeSet::new();
    let mut failed_unsat_or_unreal: BTreeSet<&str> = BTreeSet::new();
    let mut unreachable_branch_counts: BTreeMap<&str, u64> = BTreeMap::new();
    for finding in &spec_audit.findings {
        match finding.kind {
            SpecAuditKind::UnsatPrecondition | SpecAuditKind::UnrealizablePostcondition => {
                failed_spec_gate.insert(finding.fn_name.as_str());
                failed_unsat_or_unreal.insert(finding.fn_name.as_str());
            }
            SpecAuditKind::NonUniqueResult
            | SpecAuditKind::UnderSpecifiedResult
            | SpecAuditKind::Unknown => {
                failed_spec_gate.insert(finding.fn_name.as_str());
            }
            SpecAuditKind::UnreachableBranch => {
                *unreachable_branch_counts
                    .entry(finding.fn_name.as_str())
                    .or_insert(0) += 1;
            }
            SpecAuditKind::RedundantClause => {}
        }
    }

    let spec_cone_ids = collect_spec_cone_ids(prog, opts.include_std);
    let (_, lean_statuses) = taut_verify::collect_program_lean_receipt_statuses(
        prog,
        Some(report),
        opts.include_std,
        opts.include_tests,
    );
    let mut lean_by_fn: BTreeMap<String, (LeanReceiptState, Option<String>)> = BTreeMap::new();
    for st in lean_statuses {
        lean_by_fn.insert(st.fn_name, (st.state, st.theorem));
    }

    // Step 2: Lower read-only SSA MIR & prepare lazy AsyncCfg type tables.
    let hints = report.mir.to_mir_hints();
    let mir_prog = taut_mir::lower_program_to_ssa_mir(prog, &hints);
    let mir_fns: BTreeMap<&str, &MirFunction> = mir_prog
        .functions
        .iter()
        .map(|mf| (mf.name.as_str(), mf))
        .collect();
    let has_any_async = prog.items.iter().any(|item| match item {
        Item::Fn(f) => f.is_async,
        Item::Impl(imp) => imp.methods.iter().any(|m| m.is_async),
        _ => false,
    });
    let async_tables = has_any_async.then(|| AsyncTypeTables::from_program(prog));

    // Step 3: Collect candidate functions (free `fn` and `impl` methods) in deterministic order.
    let mut candidates: Vec<(String, &FnDecl)> = Vec::new();
    for item in &prog.items {
        match item {
            Item::Fn(f) => {
                if !should_skip_fn(prog, f, opts.include_std, opts.include_tests) {
                    candidates.push((f.name.clone(), f));
                }
            }
            Item::Impl(imp) => {
                let tn = imp.target_ty.display_name();
                for m in &imp.methods {
                    if !should_skip_fn(prog, m, opts.include_std, opts.include_tests) {
                        candidates.push((format!("{}::{}", tn, m.name), m));
                    }
                }
            }
            _ => {}
        }
    }

    let mut obligations: Vec<OptimalityObligationReceipt> = Vec::new();
    for (sym, f) in candidates {
        let file = display_file(prog, f.span.file_id);
        let (lean_state, lean_theorem) = lean_by_fn
            .get(&sym)
            .cloned()
            .unwrap_or((LeanReceiptState::NotGenerated, None));
        let unreach = *unreachable_branch_counts.get(sym.as_str()).unwrap_or(&0);

        if f.is_async {
            let Some(ref tables) = async_tables else {
                continue;
            };
            let cfg = build_async_cfg_preempt_all_loops(
                f,
                &tables.alias_bases,
                &tables.record_names,
                &tables.enum_names,
                &tables.enum_tags,
                &tables.fn_ret_tys,
                Some(&tables.layout_engine),
                report.verified_hir(),
            );
            let fm = analyze_async_cfg_frame(f, &cfg);
            let mut baseline_cost = CostVector::default();
            baseline_cost.frame_bytes = Some(fm.baseline_frame_bytes);
            baseline_cost.max_live_state_bytes = Some(fm.max_live_state_bytes);

            let (spec_gate, spec_id, lower_bound_l, state, lb_engine) =
                if failed_unsat_or_unreal.contains(sym.as_str()) {
                    let sid = spec_cone_ids
                        .get(&sym)
                        .cloned()
                        .unwrap_or_else(|| canonical_fn_body_sha256(f));
                    (
                        SPEC_GATE_INSUFFICIENT.to_string(),
                        sid,
                        None,
                        OptimalityState::Unknown {
                            reason: REASON_SPEC_PRE_GATE_FAILED.to_string(),
                        },
                        PROOF_ENGINE_NONE.to_string(),
                    )
                } else {
                    let (gate, sid) =
                        if !f.ensures.is_empty() || lean_state == LeanReceiptState::Verified {
                            (
                                SPEC_GATE_BEHAVIORAL_CONTRACT.to_string(),
                                spec_cone_ids
                                    .get(&sym)
                                    .cloned()
                                    .unwrap_or_else(|| canonical_fn_body_sha256(f)),
                            )
                        } else {
                            (
                                SPEC_GATE_SEMANTIC_EQUIV_BODY.to_string(),
                                format!("semantic_equiv:{}", canonical_fn_body_sha256(f)),
                            )
                        };
                    let gap = fm.baseline_frame_bytes - fm.partition_lower_bound_bytes;
                    let st = if gap == 0 {
                        OptimalityState::OptimalWithin {
                            epsilon_abs: 0,
                            epsilon_bps: 0,
                        }
                    } else {
                        OptimalityState::BoundedGap {
                            gap_upper_bound: gap,
                        }
                    };
                    (
                        gate,
                        sid,
                        Some(fm.partition_lower_bound_bytes),
                        st,
                        PROOF_ENGINE_L0_KERNEL.to_string(),
                    )
                };

            obligations.push(OptimalityObligationReceipt {
                symbol: sym,
                file,
                calibration: CalibrationTuple {
                    spec_id,
                    spec_gate,
                    search_space: "coro_frame:static_rc_mask_partition".into(),
                    cost_model: "cost-v1:frame_bytes".into(),
                    target_arch: opts.target_arch.clone(),
                },
                primary_metric: "frame_bytes".into(),
                baseline_c0: fm.baseline_frame_bytes,
                candidate_u: fm.baseline_frame_bytes,
                lower_bound_l,
                state,
                baseline_cost,
                candidate_cost: None,
                equiv_proof_engine: PROOF_ENGINE_NONE.into(),
                lower_bound_proof_engine: lb_engine,
                lean_theorem,
                lean_state,
                unreachable_branches: Some(unreach),
            });
            continue;
        }

        // Synchronous functions: audit pure functions and any function with explicit contracts / `@verify.unique_result`.
        let fn_sum = report.mir.fn_summaries.get(&sym);
        let is_pure = f.is_pure || fn_sum.is_some_and(|s| s.is_pure);
        if !is_pure && f.ensures.is_empty() && !has_unique_result_attr(&f.attrs) {
            continue;
        }

        let verified_no_heap = fn_sum.is_some_and(|s| s.is_no_heap_alloc)
            || f.attrs.iter().any(|a| a.name == "mem.no_heap");
        let baseline_cost = extract_pure_mir_cost(mir_fns.get(sym.as_str()).copied(), verified_no_heap);
        let spec_id = spec_cone_ids
            .get(&sym)
            .cloned()
            .unwrap_or_else(|| canonical_fn_body_sha256(f));

        let spec_gate = if !f.ensures.is_empty()
            && !failed_spec_gate.contains(sym.as_str())
            && proved_unique.contains(sym.as_str())
        {
            SPEC_GATE_UNIQUE_RESULT
        } else if !f.ensures.is_empty()
            && !failed_spec_gate.contains(sym.as_str())
            && lean_state == LeanReceiptState::Verified
        {
            SPEC_GATE_BEHAVIORAL_CONTRACT
        } else {
            SPEC_GATE_INSUFFICIENT
        };

        let (baseline_c0, lower_bound_l, state, lb_engine) =
            if spec_gate == SPEC_GATE_INSUFFICIENT {
                (
                    baseline_cost.heap_alloc_count.unwrap_or(0),
                    None,
                    OptimalityState::Unknown {
                        reason: REASON_SPEC_PRE_GATE_FAILED.to_string(),
                    },
                    PROOF_ENGINE_NONE.to_string(),
                )
            } else {
                match baseline_cost.heap_alloc_count {
                    Some(0) => (
                        0,
                        Some(0),
                        OptimalityState::OptimalWithin {
                            epsilon_abs: 0,
                            epsilon_bps: 0,
                        },
                        PROOF_ENGINE_L0_KERNEL.to_string(),
                    ),
                    Some(n) => (
                        n,
                        Some(0),
                        OptimalityState::BoundedGap { gap_upper_bound: n },
                        PROOF_ENGINE_L0_KERNEL.to_string(),
                    ),
                    None => (
                        0,
                        None,
                        OptimalityState::Unknown {
                            reason: "outside_modeled_mir_subset".to_string(),
                        },
                        PROOF_ENGINE_NONE.to_string(),
                    ),
                }
            };

        obligations.push(OptimalityObligationReceipt {
            symbol: sym,
            file,
            calibration: CalibrationTuple {
                spec_id,
                spec_gate: spec_gate.to_string(),
                search_space: "frontend_ir:heap_alloc_v1".into(),
                cost_model: "cost-v1:heap_alloc_count".into(),
                target_arch: opts.target_arch.clone(),
            },
            primary_metric: "heap_alloc_count".into(),
            baseline_c0,
            candidate_u: baseline_c0,
            lower_bound_l,
            state,
            baseline_cost,
            candidate_cost: None,
            equiv_proof_engine: PROOF_ENGINE_NONE.into(),
            lower_bound_proof_engine: lb_engine,
            lean_theorem,
            lean_state,
            unreachable_branches: Some(unreach),
        });
    }

    let section = OptimalityAuditSection::new(true, obligations);
    validate_optimality_section(&section)?;
    Ok(OptimalityAuditOutput {
        section,
        spec_audit,
    })
}

/// Renders a clean, non-conflating (`D-53`) 5-state human-readable table for `--audit-optimality`.
pub(crate) fn render_optimality_table(target: &str, section: &OptimalityAuditSection) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "=== Read-Only Optimality Audit (`{}`) [schema v{}, read_only={}] ===\n",
        target, section.schema_version, section.read_only_audit
    ));
    out.push_str(&format!(
        "  5-state counts (D-53 non-mixed): optimal_within={}, proven_improvement={}, bounded_gap={}, locally_irreducible={}, unknown={}\n",
        section.state_counts.optimal_within,
        section.state_counts.proven_improvement,
        section.state_counts.bounded_gap,
        section.state_counts.locally_irreducible,
        section.state_counts.unknown
    ));
    if section.obligations.is_empty() {
        out.push_str("  (no eligible pure or async functions audited)\n");
        return out;
    }
    out.push_str(&format!(
        "  {:<32} {:<20} {:<16} {:>6} {:>6} {:>6}  {}\n",
        "Symbol", "State", "Metric", "C0", "U", "L", "SpecGate / Detail"
    ));
    for o in &section.obligations {
        let l_str = o
            .lower_bound_l
            .map(|v| v.to_string())
            .unwrap_or_else(|| "-".into());
        let mut detail = format!("gate={}", o.calibration.spec_gate);
        match &o.state {
            OptimalityState::OptimalWithin { epsilon_abs, .. } => {
                detail.push_str(&format!(" (eps={})", epsilon_abs));
            }
            OptimalityState::ProvenImprovement {
                proven_savings,
                remaining_gap_upper_bound,
            } => {
                detail.push_str(&format!(
                    " (saved={}, gap<={})",
                    proven_savings, remaining_gap_upper_bound
                ));
            }
            OptimalityState::BoundedGap { gap_upper_bound } => {
                detail.push_str(&format!(" (gap<={})", gap_upper_bound));
            }
            OptimalityState::LocallyIrreducible {
                neighborhood,
                gap_upper_bound,
            } => {
                detail.push_str(&format!(" (nbhd={}, gap<={})", neighborhood, gap_upper_bound));
            }
            OptimalityState::Unknown { reason } => {
                detail.push_str(&format!(" (reason={})", reason));
            }
        }
        if let Some(ub) = o.unreachable_branches
            && ub > 0
        {
            detail.push_str(&format!(" [W0463 dead_branches={}]", ub));
        }
        if let Some(ao) = o.baseline_cost.atomic_fence_ops
            && ao > 0
        {
            detail.push_str(&format!(" [read-only atomic_ops={}]", ao));
        }
        out.push_str(&format!(
            "  {:<32} {:<20} {:<16} {:>6} {:>6} {:>6}  {}\n",
            o.symbol,
            o.state.tag_name(),
            o.primary_metric,
            o.baseline_c0,
            o.candidate_u,
            l_str,
            detail
        ));
    }
    out
}
