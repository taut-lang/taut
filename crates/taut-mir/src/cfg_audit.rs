//! Unified Typed SSA MIR CFG Semantic Safety Chokepoint (`D-06`).
//!
//! Performs path-sensitive control-flow safety audits directly over lowered `MirFunction` CFGs
//! (`BasicBlock`, `MirInst`, `MirTerminator`, `inst_spans`, `term_spans`, `val_spans`),
//! collapsing surface-syntax combinatorial drift (`if`/`else`, `match`, `while`, `for`, `defer`,
//! `let ... else`, `?`, `RecordUpdate`, `LetTuple`) onto one canonical SSA CFG representation:
//!
//! 1. **Linear resource consumption & leak verification (`E0821`)**:
//!    Forward CFG dataflow fixpoint (`Live` / `Consumed` / `MaybeLive`) across branches, merges,
//!    `defer` cleanup blocks, `Return`, and loop back-edges for `linear record` values and
//!    `enum`/tuple wrappers carrying linear resources.
//! 2. **Unsealed `record ... where` escape tracking (`E0412`)**:
//!    Tracks slots mutated via `FieldStore` inside active `mutate` windows and rejects any
//!    CFG path where an unsealed value escapes into a `Call`, non-mutating `MethodCall`,
//!    `Return`, or `StoreIndex` sink before invariant restoration.
//! 3. **`Tot`/`Div` termination & `ghost` totality (`E0433`)**:
//!    Detects every CFG back-edge cycle in `ghost` / total functions via DFS and requires a
//!    matching `MirLoopInfo` with an explicit `decreases` measure, while rejecting calls to
//!    known non-terminating (`Div`) callees.

use crate::verify::terminator_edges;
use crate::{BlockId, MirFunction, MirInst, MirProgram, MirTerminator, MirVal};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::Span;

/// Diagnostic produced by the MIR CFG safety chokepoint with exact source span.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CfgAuditDiagnostic {
    pub fn_name: String,
    pub code: String,
    pub message: String,
    pub span: Span,
    pub notes: Vec<String>,
}

/// Program-level type/contract metadata supplied by the frontend (`taut-verify` or tests)
/// so `taut-mir` stays strictly independent of `taut-verify` (`D-04`).
#[derive(Debug, Clone, Default)]
pub struct CfgAuditSpec {
    /// Names of `linear record` types (single-consumption obligations).
    pub linear_records: BTreeSet<String>,
    /// Names of `enum` types that have at least one variant payload containing a linear record.
    pub linear_enums: BTreeSet<String>,
    /// Names of invariant-bearing `record ... where` types.
    pub invariant_records: BTreeSet<String>,
    /// Function names subject to totality (`ghost` functions, `@verify.total` lemmas).
    pub total_fns: BTreeSet<String>,
    /// Function names known to potentially diverge (unbounded loops or unguarded recursion).
    pub diverging_fns: BTreeSet<String>,
    /// Per-function active `mutate <target> { ... }` source byte ranges `(target_slot_prefix, start, end)`.
    pub mutate_windows: BTreeMap<String, Vec<(String, usize, usize)>>,
    /// Method names that borrow `self` without consuming it (e.g. `@mem.borrow` methods on linear handles).
    pub non_consuming_methods: BTreeSet<String>,
    /// Per-function/method 0-based `inout` parameter indices (so `MirInst::Call` / `MethodCall`
    /// never falsely treats an `inout` borrow of a linear resource as consuming it).
    pub fn_inout_params: BTreeMap<String, BTreeSet<usize>>,
    /// Functions/methods annotated `@mem.borrow` (borrow linear parameters without consuming them).
    pub borrow_fns: BTreeSet<String>,
    /// Functions/methods annotated `@mem.consume` (explicit linear consumers).
    pub consume_fns: BTreeSet<String>,
    /// Functions/methods whose return type directly or transitively carries a linear type.
    pub linear_ret_fns: BTreeSet<String>,
    /// `(enum_name, variant_name)` pairs for linear enums whose variant payload does NOT
    /// contain any linear field (e.g. unit/empty variants like `TxWrap.Empty`, `Option.None`).
    pub non_linear_enum_variants: BTreeSet<(String, String)>,
}

impl CfgAuditSpec {
    /// Builds a `CfgAuditSpec` directly from a parsed/expanded `taut_syntax::Program`.
    pub fn from_program(program: &taut_syntax::Program) -> Self {
        let mut spec = Self::default();
        for item in &program.items {
            match item {
                taut_syntax::Item::Record(r) => {
                    if r.is_linear || r.attrs.iter().any(|a| a.name == "linear") {
                        spec.linear_records.insert(r.name.clone());
                    }
                    if !r.where_clauses.is_empty()
                        || r.fields.iter().any(|f| f.predicate.is_some())
                    {
                        spec.invariant_records.insert(r.name.clone());
                    }
                }
                taut_syntax::Item::Fn(f) => {
                    if f.is_ghost || f.attrs.iter().any(|a| a.name == "verify.total") {
                        spec.total_fns.insert(f.name.clone());
                    }
                    if f.attrs.iter().any(|a| a.name == "mem.borrow") {
                        spec.borrow_fns.insert(f.name.clone());
                    }
                    if f.attrs.iter().any(|a| a.name == "mem.consume") {
                        spec.consume_fns.insert(f.name.clone());
                    }
                    let io_idx: BTreeSet<usize> = f
                        .params
                        .iter()
                        .enumerate()
                        .filter_map(|(i, p)| p.is_inout.then_some(i))
                        .collect();
                    if !io_idx.is_empty() {
                        spec.fn_inout_params.insert(f.name.clone(), io_idx);
                    }
                    let mut wins = Vec::new();
                    collect_mutate_windows_block(&f.body, &mut wins);
                    if !wins.is_empty() {
                        spec.mutate_windows.insert(f.name.clone(), wins);
                    }
                }
                taut_syntax::Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    let base_tname = tname.split('[').next().unwrap_or(&tname).trim();
                    for m in &imp.methods {
                        let full = format!("{}.{}", tname, m.name);
                        let dunder = format!("{}__{}", base_tname, m.name);
                        let colon = format!("{}::{}", base_tname, m.name);
                        if m.is_ghost || m.attrs.iter().any(|a| a.name == "verify.total") {
                            spec.total_fns.insert(full.clone());
                        }
                        if m.attrs.iter().any(|a| a.name == "mem.borrow") {
                            spec.borrow_fns.insert(full.clone());
                            spec.borrow_fns.insert(dunder.clone());
                            spec.borrow_fns.insert(colon.clone());
                            spec.non_consuming_methods.insert(m.name.clone());
                        }
                        if m.attrs.iter().any(|a| a.name == "mem.consume") {
                            spec.consume_fns.insert(full.clone());
                            spec.consume_fns.insert(dunder.clone());
                            spec.consume_fns.insert(colon.clone());
                        }
                        let io_idx: BTreeSet<usize> = m
                            .params
                            .iter()
                            .enumerate()
                            .filter_map(|(i, p)| p.is_inout.then_some(i))
                            .collect();
                        if !io_idx.is_empty() {
                            spec.fn_inout_params.insert(full.clone(), io_idx.clone());
                            spec.fn_inout_params.insert(dunder, io_idx.clone());
                            spec.fn_inout_params.insert(colon, io_idx);
                        }
                        let mut wins = Vec::new();
                        collect_mutate_windows_block(&m.body, &mut wins);
                        if !wins.is_empty() {
                            spec.mutate_windows.insert(full, wins);
                        }
                    }
                }
                _ => {}
            }
        }
        // Transitive closure for enums carrying linear record payloads.
        let mut changed = true;
        while changed {
            changed = false;
            for item in &program.items {
                if let taut_syntax::Item::Enum(e) = item {
                    if spec.linear_enums.contains(&e.name) {
                        continue;
                    }
                    let has_lin = e.variants.iter().any(|v| {
                        v.fields.iter().any(|f| {
                            type_mentions_any(&f.ty, &spec.linear_records, &spec.linear_enums)
                        })
                    });
                    if has_lin {
                        spec.linear_enums.insert(e.name.clone());
                        changed = true;
                    }
                }
            }
        }
        // Record non-linear variants of linear enums so matching e.g. `TxWrap.Empty` or `Option.None`
        // consumes the scrutinee slot cleanly on the matching branch without requiring `EnumFieldLoad`.
        for item in &program.items {
            if let taut_syntax::Item::Enum(e) = item
                && spec.linear_enums.contains(&e.name)
            {
                for v in &e.variants {
                    let has_lin = v.fields.iter().any(|f| {
                        type_mentions_any(&f.ty, &spec.linear_records, &spec.linear_enums)
                    });
                    if !has_lin {
                        spec.non_linear_enum_variants
                            .insert((e.name.clone(), v.name.clone()));
                    }
                }
            }
        }
        // Record functions and methods returning a linear record/enum (or wrapper carrying one)
        // so MIR CFG audit tracks factory-produced linear locals and unbound SSA temporaries.
        if !spec.linear_records.is_empty() || !spec.linear_enums.is_empty() {
            for item in &program.items {
                match item {
                    taut_syntax::Item::Fn(f) => {
                        if f.ret_ty.as_ref().is_some_and(|rt| {
                            type_mentions_any(rt, &spec.linear_records, &spec.linear_enums)
                        }) {
                            spec.linear_ret_fns.insert(f.name.clone());
                        }
                    }
                    taut_syntax::Item::Impl(imp) => {
                        let tname = imp.target_ty.display_name();
                        let base_tname = tname.split('[').next().unwrap_or(&tname).trim();
                        for m in &imp.methods {
                            if m.ret_ty.as_ref().is_some_and(|rt| {
                                type_mentions_any(rt, &spec.linear_records, &spec.linear_enums)
                            }) {
                                spec.linear_ret_fns.insert(format!("{}.{}", tname, m.name));
                                spec.linear_ret_fns
                                    .insert(format!("{}__{}", base_tname, m.name));
                                spec.linear_ret_fns
                                    .insert(format!("{}::{}", base_tname, m.name));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        spec
    }

    fn is_linear_type_str(&self, ty_str: &str) -> bool {
        ty_str
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .filter(|tok| !tok.is_empty())
            .any(|tok| self.linear_records.contains(tok) || self.linear_enums.contains(tok))
    }
}

fn type_mentions_any(
    ty: &taut_syntax::TypeExpr,
    records: &BTreeSet<String>,
    enums: &BTreeSet<String>,
) -> bool {
    match ty {
        taut_syntax::TypeExpr::Named { name, args, .. } => {
            records.contains(name)
                || enums.contains(name)
                || args.iter().any(|a| type_mentions_any(a, records, enums))
        }
        taut_syntax::TypeExpr::Tuple(es, _) => {
            es.iter().any(|e| type_mentions_any(e, records, enums))
        }
        taut_syntax::TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|p| type_mentions_any(p, records, enums))
                || ret
                    .as_deref()
                    .is_some_and(|r| type_mentions_any(r, records, enums))
        }
        taut_syntax::TypeExpr::Array { elem, .. } => type_mentions_any(elem, records, enums),
        taut_syntax::TypeExpr::Dyn { args, .. } => {
            args.iter().any(|a| type_mentions_any(a, records, enums))
        }
    }
}

fn collect_mutate_windows_block(blk: &taut_syntax::Block, out: &mut Vec<(String, usize, usize)>) {
    // D-65: Derive automatic multi-field mutation windows per block: when a block mutates
    // >= 2 distinct fields of a record variable `v` (`v.a = ...; ...; v.b = ...`), any whole-value
    // escape of `v` strictly between the first and last field mutation is flagged by the MIR CFG
    // unsealed-escape audit (`E0412`).
    let mut field_muts: BTreeMap<String, (BTreeSet<String>, usize, usize)> = BTreeMap::new();
    for st in &blk.stmts {
        if let taut_syntax::Stmt::Assign { target, span, .. } = st
            && let taut_syntax::ExprKind::Field { target: obj, field } = &target.kind
            && let taut_syntax::ExprKind::Ident(v) = &obj.kind
        {
            let entry = field_muts
                .entry(v.clone())
                .or_insert_with(|| (BTreeSet::new(), span.start, span.end));
            entry.0.insert(field.clone());
            entry.1 = entry.1.min(span.start);
            entry.2 = entry.2.max(span.end);
        }
        match st {
            taut_syntax::Stmt::While { body, .. }
            | taut_syntax::Stmt::For { body, .. }
            | taut_syntax::Stmt::Defer { body, .. }
            | taut_syntax::Stmt::Phase { body, .. }
            | taut_syntax::Stmt::Ghost { body, .. } => collect_mutate_windows_block(body, out),
            taut_syntax::Stmt::Expr { expr, .. } => collect_mutate_windows_expr(expr, out),
            taut_syntax::Stmt::Let { value, .. } | taut_syntax::Stmt::LetTuple { value, .. } => {
                collect_mutate_windows_expr(value, out)
            }
            taut_syntax::Stmt::Assign { target, value, .. } => {
                collect_mutate_windows_expr(target, out);
                collect_mutate_windows_expr(value, out);
            }
            _ => {}
        }
    }
    for (v, (fields, ws, we)) in field_muts {
        if fields.len() >= 2 && ws < we {
            out.push((v, ws, we));
        }
    }
    if let Some(t) = &blk.tail {
        collect_mutate_windows_expr(t, out);
    }
}

fn collect_mutate_windows_expr(e: &taut_syntax::Expr, out: &mut Vec<(String, usize, usize)>) {
    match &e.kind {
        taut_syntax::ExprKind::Block(b) | taut_syntax::ExprKind::Unsafe(b) => {
            collect_mutate_windows_block(b, out)
        }
        taut_syntax::ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            collect_mutate_windows_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_mutate_windows_expr(eb, out);
            }
        }
        taut_syntax::ExprKind::Match { arms, .. } => {
            for a in arms {
                collect_mutate_windows_expr(&a.body, out);
            }
        }
        _ => {}
    }
}

/// Runs all three CFG safety audits across every function in `mir_prog`.
pub fn audit_program_cfg(mir_prog: &MirProgram, spec: &CfgAuditSpec) -> Vec<CfgAuditDiagnostic> {
    let mut full_spec = spec.clone();
    // Pre-pass: discover diverging functions (those with unguarded CFG cycles) to feed call-graph totality.
    for mf in &mir_prog.functions {
        if has_unguarded_cfg_cycle(mf).is_some() {
            full_spec.diverging_fns.insert(mf.name.clone());
        }
    }
    let mut diags = Vec::new();
    for mf in &mir_prog.functions {
        diags.extend(audit_mir_function_cfg(mf, &full_spec));
    }
    diags
}

/// Runs all three CFG safety audits on a single `MirFunction`.
pub fn audit_mir_function_cfg(mf: &MirFunction, spec: &CfgAuditSpec) -> Vec<CfgAuditDiagnostic> {
    let mut diags = Vec::new();
    audit_totality_cfg(mf, spec, &mut diags);
    audit_linear_cfg(mf, spec, &mut diags);
    audit_unsealed_escape_cfg(mf, spec, &mut diags);
    diags
}

// =========================================================================
// 1. CFG-Level `Tot`/`Div` Termination & `ghost` Totality Audit (`E0433`)
// =========================================================================

fn has_unguarded_cfg_cycle(mf: &MirFunction) -> Option<(BlockId, BlockId)> {
    if mf.blocks.is_empty() {
        return None;
    }
    let guarded_hdrs: BTreeSet<BlockId> = mf
        .loops
        .iter()
        .filter(|lp| lp.decreases.is_some())
        .map(|lp| lp.hdr_bb)
        .collect();
    let idx_by_id: BTreeMap<BlockId, usize> = mf
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    // Standard 3-color DFS (0 = unvisited, 1 = on recursion stack, 2 = finished)
    let mut color = vec![0u8; mf.blocks.len()];
    fn dfs(
        u_idx: usize,
        mf: &MirFunction,
        idx_by_id: &BTreeMap<BlockId, usize>,
        guarded_hdrs: &BTreeSet<BlockId>,
        color: &mut [u8],
    ) -> Option<(BlockId, BlockId)> {
        color[u_idx] = 1;
        let u_bb = &mf.blocks[u_idx];
        for (tgt, _) in terminator_edges(&u_bb.term) {
            if let Some(&v_idx) = idx_by_id.get(&tgt) {
                if color[v_idx] == 1 {
                    if !guarded_hdrs.contains(&tgt) {
                        return Some((u_bb.id, tgt));
                    }
                } else if color[v_idx] == 0 {
                    if let Some(hit) = dfs(v_idx, mf, idx_by_id, guarded_hdrs, color) {
                        return Some(hit);
                    }
                }
            }
        }
        color[u_idx] = 2;
        None
    }
    dfs(0, mf, &idx_by_id, &guarded_hdrs, &mut color)
}

fn audit_totality_cfg(
    mf: &MirFunction,
    spec: &CfgAuditSpec,
    diags: &mut Vec<CfgAuditDiagnostic>,
) {
    if !spec.total_fns.contains(&mf.name) {
        return;
    }
    if let Some((src_bb, hdr_bb)) = has_unguarded_cfg_cycle(mf) {
        let span = mf
            .term_spans
            .get(&src_bb)
            .or_else(|| mf.term_spans.get(&hdr_bb))
            .copied()
            .unwrap_or_default();
        diags.push(CfgAuditDiagnostic {
            fn_name: mf.name.clone(),
            code: "E0433".into(),
            message: format!(
                "MIR CFG totality violation in `{}`: unguarded loop back-edge `bb{} -> bb{}` lacks a `decreases` measure",
                mf.name, src_bb.0, hdr_bb.0
            ),
            span,
            notes: vec![
                "ghost/total functions must terminate on every CFG path; add `decreases <measure>`".into(),
            ],
        });
    }
    for bb in &mf.blocks {
        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            if let MirInst::Call { callee, .. } = inst {
                if spec.diverging_fns.contains(callee) && callee != &mf.name {
                    let span = mf
                        .inst_spans
                        .get(&(bb.id, inst_idx))
                        .copied()
                        .unwrap_or_default();
                    diags.push(CfgAuditDiagnostic {
                        fn_name: mf.name.clone(),
                        code: "E0433".into(),
                        message: format!(
                            "MIR CFG totality violation in `{}`: call to potentially diverging function `{}` is forbidden in total/ghost context",
                            mf.name, callee
                        ),
                        span,
                        notes: vec![
                            "annotate callee loops with `decreases` or avoid calling non-total functions from ghost/total code".into(),
                        ],
                    });
                }
            }
        }
    }
}

// =========================================================================
// 2. CFG-Level Linear Resource Consumption & Leak Audit (`E0821`)
// =========================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LinearSlotState {
    /// Definitely holds an unconsumed linear resource allocated/bound at `Span`.
    Live(Span),
    /// Definitely consumed (moved into a consuming call, returned, or destructured).
    Consumed,
    /// Live on at least one incoming CFG path and consumed on another (branch mismatch).
    MaybeLive(Span),
}

impl LinearSlotState {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (LinearSlotState::Live(s), LinearSlotState::Live(_)) => LinearSlotState::Live(s),
            (LinearSlotState::Consumed, LinearSlotState::Consumed) => LinearSlotState::Consumed,
            (LinearSlotState::Live(s), LinearSlotState::Consumed)
            | (LinearSlotState::Consumed, LinearSlotState::Live(s))
            | (LinearSlotState::MaybeLive(s), _)
            | (_, LinearSlotState::MaybeLive(s)) => LinearSlotState::MaybeLive(s),
        }
    }

    fn live_span(self) -> Option<Span> {
        match self {
            LinearSlotState::Live(s) | LinearSlotState::MaybeLive(s) => Some(s),
            LinearSlotState::Consumed => None,
        }
    }
}

fn audit_linear_cfg(
    mf: &MirFunction,
    spec: &CfgAuditSpec,
    diags: &mut Vec<CfgAuditDiagnostic>,
) {
    if spec.linear_records.is_empty() && spec.linear_enums.is_empty() {
        return;
    }
    if mf.blocks.is_empty() {
        return;
    }
    // Note whether the function contains any non-`await` `MirInst::Unsupported` (incomplete CFG).
    // Do NOT bail out of the whole audit: suppress only `E0821` leak/use-after-consume checks
    // while still running `E0862` suspension safety on every reachable `await` point!
    let has_non_await_unsupported = mf.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(i, MirInst::Unsupported { reason, .. } if reason != "`await` suspension point")
        })
    });

    let inout_set: BTreeSet<usize> = mf.inout_params.iter().copied().collect();
    let inout_param_names: BTreeSet<String> = mf
        .params
        .iter()
        .enumerate()
        .filter_map(|(idx, (pname, _))| inout_set.contains(&idx).then_some(pname.clone()))
        .collect();
    let is_consume_fn = spec.consume_fns.contains(&mf.name);
    let is_borrow_fn = spec.borrow_fns.contains(&mf.name);
    let mut entry_state: BTreeMap<String, LinearSlotState> = BTreeMap::new();
    // Owned `@mem.consume` params and owning-method `self` are exempted from `E0821` drop
    // diagnostics, but MUST remain tracked in `entry_state` so awaiting before consuming them
    // still triggers `E0862`.
    let mut e0821_exempt_params: BTreeSet<String> = BTreeSet::new();
    for (idx, (pname, pty)) in mf.params.iter().enumerate() {
        let base_pty = pty.split('[').next().unwrap_or(pty).trim();
        let is_own_method = pname == "self"
            && !base_pty.is_empty()
            && (mf.name.starts_with(&format!("{}.", base_pty))
                || mf.name.starts_with(&format!("{}__", base_pty))
                || mf.name.starts_with(&format!("{}::", base_pty)));
        if !inout_set.contains(&idx)
            && !is_borrow_fn
            && spec.is_linear_type_str(pty)
        {
            entry_state.insert(pname.clone(), LinearSlotState::Live(Span::default()));
            if is_consume_fn || is_own_method {
                e0821_exempt_params.insert(pname.clone());
            }
        }
    }

    // Track whether this function touches any linear type at all (fast O(1) skip for non-linear fns).
    let touches_linear = !entry_state.is_empty()
        || mf.local_type_names.values().any(|t| spec.is_linear_type_str(t))
        || mf.val_type_names.values().any(|t| spec.is_linear_type_str(t))
        || mf.blocks.iter().any(|bb| {
            bb.insts.iter().any(|inst| match inst {
                MirInst::AllocRecord { record, .. } => spec.linear_records.contains(record),
                MirInst::AllocEnum { enum_name, .. } => spec.linear_enums.contains(enum_name),
                MirInst::Call { callee, .. } => spec.linear_ret_fns.contains(callee),
                MirInst::MethodCall {
                    receiver, method, ..
                } => {
                    let recv_ty = mf
                        .val_type_names
                        .get(receiver)
                        .map(|s| s.split('[').next().unwrap_or(s).trim());
                    recv_ty.is_some_and(|rt| {
                        spec.linear_ret_fns.contains(&format!("{}.{}", rt, method))
                            || spec.linear_ret_fns.contains(&format!("{}__{}", rt, method))
                            || spec.linear_ret_fns.contains(&format!("{}::{}", rt, method))
                    }) || spec.linear_ret_fns.iter().any(|k| {
                        k.ends_with(&format!(".{}", method))
                            || k.ends_with(&format!("__{}", method))
                            || k.ends_with(&format!("::{}", method))
                    })
                }
                _ => false,
            })
        });
    if !touches_linear {
        return;
    }

    let idx_by_id: BTreeMap<BlockId, usize> = mf
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let n = mf.blocks.len();
    let mut block_in: Vec<Option<BTreeMap<String, LinearSlotState>>> = vec![None; n];
    let mut block_in_temps: Vec<Option<BTreeMap<MirVal, Span>>> = vec![None; n];
    block_in[0] = Some(entry_state);
    block_in_temps[0] = Some(BTreeMap::new());

    // Fixed-point forward dataflow over CFG basic blocks.
    let mut worklist = std::collections::VecDeque::new();
    worklist.push_back(0usize);
    let mut iter_budget = n.saturating_mul(16).max(32);
    let mut reported: BTreeSet<(String, usize, String)> = BTreeSet::new();
    // SSA values are uniquely defined once per function: record whether each linear SSA value
    // came from a tracked local slot (`Some(slot)`) or is an unbound linear temporary (`None`).
    let mut val_linear_src: BTreeMap<MirVal, Option<String>> = BTreeMap::new();
    let mut const_true_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut const_false_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut enum_tag_eq_info: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();

    while let Some(bi) = worklist.pop_front() {
        if iter_budget == 0 {
            break;
        }
        iter_budget -= 1;
        let Some(mut slots) = block_in[bi].clone() else {
            continue;
        };
        let mut live_temps = block_in_temps[bi].clone().unwrap_or_default();
        let bb = &mf.blocks[bi];
        let mut block_aborted = false;

        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            let sp = mf
                .inst_spans
                .get(&(bb.id, inst_idx))
                .copied()
                .unwrap_or_default();
            match inst {
                MirInst::ConstBool { dst, val: true } => {
                    const_true_vals.insert(*dst);
                }
                MirInst::ConstBool { dst, val: false } => {
                    const_false_vals.insert(*dst);
                }
                MirInst::Trap { .. } => {
                    block_aborted = true;
                    break;
                }
                MirInst::EnumTagEq {
                    dst,
                    target,
                    variant,
                } => {
                    enum_tag_eq_info.insert(*dst, (*target, variant.clone()));
                }
                MirInst::AllocRecord {
                    dst,
                    record,
                    fields,
                    ..
                } => {
                    let mut carries_lin = spec.linear_records.contains(record);
                    for (_, fv) in fields {
                        if live_temps.remove(fv).is_some() {
                            carries_lin = true;
                        }
                        if let Some(src_opt) = val_linear_src.get(fv).cloned() {
                            carries_lin = true;
                            if let Some(src_slot) = src_opt {
                                slots.insert(src_slot, LinearSlotState::Consumed);
                            }
                        }
                    }
                    if carries_lin {
                        val_linear_src.insert(*dst, None);
                        live_temps.insert(*dst, sp);
                    }
                }
                MirInst::AllocEnum {
                    dst,
                    enum_name,
                    fields,
                    ..
                } => {
                    let mut carries_lin = spec.linear_enums.contains(enum_name);
                    for fv in fields {
                        if live_temps.remove(fv).is_some() {
                            carries_lin = true;
                        }
                        if let Some(src_opt) = val_linear_src.get(fv).cloned() {
                            carries_lin = true;
                            if let Some(src_slot) = src_opt {
                                slots.insert(src_slot, LinearSlotState::Consumed);
                            }
                        }
                    }
                    if carries_lin {
                        val_linear_src.insert(*dst, None);
                        live_temps.insert(*dst, sp);
                    }
                }
                MirInst::AllocTuple { dst, elems } | MirInst::AllocList { dst, elems } => {
                    let mut carries_lin = false;
                    for ev in elems {
                        if live_temps.remove(ev).is_some() {
                            carries_lin = true;
                        }
                        if let Some(src_opt) = val_linear_src.get(ev).cloned() {
                            carries_lin = true;
                            if let Some(src_slot) = src_opt {
                                slots.insert(src_slot, LinearSlotState::Consumed);
                            }
                        }
                    }
                    if carries_lin {
                        val_linear_src.insert(*dst, None);
                        live_temps.insert(*dst, sp);
                    }
                }
                MirInst::StoreIndex { val, .. } => {
                    live_temps.remove(val);
                    if let Some(Some(src_slot)) = val_linear_src.get(val).cloned() {
                        slots.insert(src_slot, LinearSlotState::Consumed);
                    }
                }
                MirInst::FieldStore { dst, target, val, .. } => {
                    live_temps.remove(val);
                    if let Some(Some(src_slot)) = val_linear_src.get(val).cloned() {
                        slots.insert(src_slot, LinearSlotState::Consumed);
                    }
                    if let Some(src_opt) = val_linear_src.get(target).cloned() {
                        val_linear_src.insert(*dst, src_opt);
                    }
                    if let Some(tsp) = live_temps.remove(target) {
                        live_temps.insert(*dst, tsp);
                    }
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    if let Some(&st) = slots.get(name) {
                        if matches!(st, LinearSlotState::Consumed | LinearSlotState::MaybeLive(_))
                            && !has_non_await_unsupported
                            && !e0821_exempt_params.contains(name)
                        {
                            let key = (name.clone(), sp.start, "use-after-consume".into());
                            if reported.insert(key) {
                                diags.push(CfgAuditDiagnostic {
                                    fn_name: mf.name.clone(),
                                    code: "E0821".into(),
                                    message: format!(
                                        "linear resource `{}` used after already being consumed in `{}`",
                                        name, mf.name
                                    ),
                                    span: sp,
                                    notes: vec![
                                        "MIR CFG linear audit: linear values must be consumed exactly once".into(),
                                    ],
                                });
                            }
                        }
                        val_linear_src.insert(*dst, Some(name.clone()));
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    let was_live_temp = live_temps.remove(val).is_some();
                    if let Some(prev_st) = slots.get(name).copied() {
                        if let Some(prev_sp) = prev_st.live_span()
                            && !has_non_await_unsupported
                            && !e0821_exempt_params.contains(name)
                        {
                            // Overwriting an unconsumed linear slot leaks the previous resource unless moving itself.
                            let moving_self =
                                val_linear_src.get(val).and_then(|o| o.as_deref()) == Some(name.as_str());
                            if !moving_self {
                                let key = (name.clone(), sp.start, "overwrite-leak".into());
                                if reported.insert(key) {
                                    diags.push(CfgAuditDiagnostic {
                                        fn_name: mf.name.clone(),
                                        code: "E0821".into(),
                                        message: format!(
                                            "linear resource `{}` overwritten without being consumed in `{}`",
                                            name, mf.name
                                        ),
                                        span: if sp.line > 0 { sp } else { prev_sp },
                                        notes: vec![
                                            "consume the existing linear value before reassigning this binding".into(),
                                        ],
                                    });
                                }
                            }
                        }
                    }
                    let val_is_linear = was_live_temp
                        || val_linear_src.contains_key(val)
                        || mf
                            .val_type_names
                            .get(val)
                            .is_some_and(|t| spec.is_linear_type_str(t))
                        || mf
                            .local_type_names
                            .get(name)
                            .is_some_and(|t| spec.is_linear_type_str(t));
                    if let Some(Some(src_slot)) = val_linear_src.get(val).cloned() {
                        if src_slot != *name {
                            slots.insert(src_slot, LinearSlotState::Consumed);
                        }
                    }
                    // `inout` parameters are borrowed from the caller and written back on exit,
                    // so field-mutation writebacks (`StoreLocal("self", updated_self)`) must NOT
                    // turn an `inout` parameter into an owned callee slot!
                    if val_is_linear && !inout_param_names.contains(name) {
                        slots.insert(name.clone(), LinearSlotState::Live(sp));
                    }
                }
                MirInst::Call {
                    dst,
                    callee,
                    args,
                    ..
                } => {
                    // Unconditional abort (`__mir_assert(false)` emitted for unreachable
                    // exhaustive-match fallthrough traps): code after this never executes.
                    if callee == "__mir_assert"
                        && args.first().is_some_and(|a| const_false_vals.contains(a))
                    {
                        block_aborted = true;
                        break;
                    }
                    let is_borrow = spec.borrow_fns.contains(callee);
                    let io_params = spec.fn_inout_params.get(callee);
                    for (ai, av) in args.iter().enumerate() {
                        live_temps.remove(av);
                        if is_borrow || io_params.is_some_and(|s| s.contains(&ai)) {
                            continue;
                        }
                        if let Some(Some(src_slot)) = val_linear_src.get(av).cloned() {
                            slots.insert(src_slot, LinearSlotState::Consumed);
                        }
                    }
                    let ret_is_lin = spec.linear_ret_fns.contains(callee)
                        || mf
                            .val_type_names
                            .get(dst)
                            .is_some_and(|t| spec.is_linear_type_str(t));
                    if ret_is_lin {
                        val_linear_src.insert(*dst, None);
                        live_temps.insert(*dst, sp);
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    live_temps.remove(receiver);
                    if inout_slot.is_none()
                        && inout_field.is_none()
                        && !spec.non_consuming_methods.contains(method)
                    {
                        if let Some(Some(src_slot)) = val_linear_src.get(receiver).cloned() {
                            slots.insert(src_slot, LinearSlotState::Consumed);
                        }
                    }
                    for (ai, av) in args.iter().enumerate() {
                        live_temps.remove(av);
                        // Param index for explicit args on a method with `self` is `ai + 1`.
                        let arg_is_inout = spec.fn_inout_params.iter().any(|(k, idxs)| {
                            (k.ends_with(&format!(".{}", method))
                                || k.ends_with(&format!("__{}", method))
                                || k.ends_with(&format!("::{}", method)))
                                && idxs.contains(&(ai + 1))
                        });
                        if arg_is_inout {
                            continue;
                        }
                        if let Some(Some(src_slot)) = val_linear_src.get(av).cloned() {
                            slots.insert(src_slot, LinearSlotState::Consumed);
                        }
                    }
                    let recv_ty = mf
                        .val_type_names
                        .get(receiver)
                        .map(|s| s.split('[').next().unwrap_or(s).trim());
                    let ret_is_lin = mf
                        .val_type_names
                        .get(dst)
                        .is_some_and(|t| spec.is_linear_type_str(t))
                        || match recv_ty {
                            Some(rt) => {
                                spec.linear_ret_fns.contains(&format!("{}.{}", rt, method))
                                    || spec.linear_ret_fns.contains(&format!("{}__{}", rt, method))
                                    || spec.linear_ret_fns.contains(&format!("{}::{}", rt, method))
                            }
                            None => spec.linear_ret_fns.iter().any(|k| {
                                k.ends_with(&format!(".{}", method))
                                    || k.ends_with(&format!("__{}", method))
                                    || k.ends_with(&format!("::{}", method))
                            }),
                        };
                    if ret_is_lin {
                        val_linear_src.insert(*dst, None);
                        live_temps.insert(*dst, sp);
                    }
                }
                MirInst::EnumFieldLoad { dst, target, .. }
                | MirInst::TupleLoad { dst, target, .. } => {
                    live_temps.remove(target);
                    if let Some(Some(src_slot)) = val_linear_src.get(target).cloned() {
                        slots.insert(src_slot, LinearSlotState::Consumed);
                    }
                    if mf
                        .val_type_names
                        .get(dst)
                        .is_some_and(|t| spec.is_linear_type_str(t))
                    {
                        val_linear_src.insert(*dst, None);
                        live_temps.insert(*dst, sp);
                    }
                }
                MirInst::Unsupported { reason, .. } if reason == "`await` suspension point" => {
                    // VF-08 / DEF-156 (`E0862`): Ban live `@linear` resources (both named locals
                    // including owned `@mem.consume`/`self` params AND unbound SSA temporaries)
                    // across `await` suspension points.
                    for (sname, st) in &slots {
                        if st.live_span().is_some() {
                            let key = (sname.clone(), sp.start, "linear-across-await".into());
                            if reported.insert(key) {
                                diags.push(CfgAuditDiagnostic {
                                    fn_name: mf.name.clone(),
                                    code: "E0862".into(),
                                    message: format!(
                                        "linear resource `{}` cannot be held live across `await` in `{}`",
                                        sname, mf.name
                                    ),
                                    span: sp,
                                    notes: vec![
                                        "suspending at `await` may cancel the coroutine frame and silently drop live `@linear` resources; consume, commit, or rollback the resource before `await`".into(),
                                    ],
                                });
                            }
                        }
                    }
                    for (tmp_val, _tsp) in &live_temps {
                        let tname = mf
                            .val_type_names
                            .get(tmp_val)
                            .cloned()
                            .unwrap_or_else(|| format!("%v{}", tmp_val.0));
                        let key = (format!("%v{}", tmp_val.0), sp.start, "linear-across-await".into());
                        if reported.insert(key) {
                            diags.push(CfgAuditDiagnostic {
                                fn_name: mf.name.clone(),
                                code: "E0862".into(),
                                message: format!(
                                    "linear temporary `{}` cannot be held live across `await` in `{}`",
                                    tname, mf.name
                                ),
                                span: sp,
                                notes: vec![
                                    "suspending at `await` may cancel the coroutine frame and silently drop live `@linear` temporaries; evaluate `await` before producing `@linear` values".into(),
                                ],
                            });
                        }
                    }
                }
                _ => {}
            }
        }

        if block_aborted {
            continue;
        }

        match &bb.term {
            MirTerminator::Return(ret_opt) => {
                if let Some(rv) = ret_opt {
                    live_temps.remove(rv);
                    if let Some(Some(src_slot)) = val_linear_src.get(rv).cloned() {
                        slots.insert(src_slot, LinearSlotState::Consumed);
                    }
                }
                if !has_non_await_unsupported {
                    let term_sp = mf.term_spans.get(&bb.id).copied().unwrap_or_default();
                    for (sname, st) in &slots {
                        if e0821_exempt_params.contains(sname) {
                            continue;
                        }
                        if let Some(live_sp) = st.live_span() {
                            let key = (sname.clone(), term_sp.start, "return-leak".into());
                            if reported.insert(key) {
                                let qualifier = match st {
                                    LinearSlotState::MaybeLive(_) => {
                                        "may escape unconsumed on some branch"
                                    }
                                    _ => "dropped without being consumed",
                                };
                                diags.push(CfgAuditDiagnostic {
                                    fn_name: mf.name.clone(),
                                    code: "E0821".into(),
                                    message: format!(
                                        "linear resource `{}` {} before return from `{}`",
                                        sname, qualifier, mf.name
                                    ),
                                    span: if live_sp.line > 0 { live_sp } else { term_sp },
                                    notes: vec![
                                        "MIR CFG linear audit: every linear resource must be consumed on all exit paths".into(),
                                    ],
                                });
                            }
                        }
                    }
                    for (tmp_val, &tsp) in &live_temps {
                        let tname = mf
                            .val_type_names
                            .get(tmp_val)
                            .cloned()
                            .unwrap_or_else(|| format!("%v{}", tmp_val.0));
                        let key = (format!("%v{}", tmp_val.0), term_sp.start, "return-temp-leak".into());
                        if reported.insert(key) {
                            diags.push(CfgAuditDiagnostic {
                                fn_name: mf.name.clone(),
                                code: "E0821".into(),
                                message: format!(
                                    "linear temporary `{}` dropped without being consumed before return from `{}`",
                                    tname, mf.name
                                ),
                                span: if tsp.line > 0 { tsp } else { term_sp },
                                notes: vec![
                                    "MIR CFG linear audit: every linear temporary must be consumed on all exit paths".into(),
                                ],
                            });
                        }
                    }
                }
            }
            MirTerminator::Unreachable => {}
            MirTerminator::Jump { .. } | MirTerminator::Branch { .. } => {
                let branch_then_nonlin_target: Option<(BlockId, MirVal)> =
                    if let MirTerminator::Branch { cond, then_bb, .. } = &bb.term
                        && let Some((target_val, variant)) = enum_tag_eq_info.get(cond)
                    {
                        let tgt_ty = mf
                            .val_type_names
                            .get(target_val)
                            .map(|s| s.split('[').next().unwrap_or(s).trim());
                        let is_nonlin_var = variant == "None"
                            || tgt_ty.is_some_and(|en| {
                                spec.non_linear_enum_variants
                                    .contains(&(en.to_string(), variant.clone()))
                            });
                        is_nonlin_var.then_some((*then_bb, *target_val))
                    } else {
                        None
                    };
                let skip_branch_target: Option<BlockId> =
                    if let MirTerminator::Branch {
                        cond,
                        then_bb,
                        else_bb,
                        ..
                    } = &bb.term
                    {
                        if const_true_vals.contains(cond) {
                            Some(*else_bb)
                        } else if const_false_vals.contains(cond) {
                            Some(*then_bb)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                for (tgt, edge_args) in terminator_edges(&bb.term) {
                    if skip_branch_target == Some(tgt) {
                        continue;
                    }
                    if let Some(&tidx) = idx_by_id.get(&tgt) {
                        let mut out_slots = slots.clone();
                        let mut out_temps = live_temps.clone();
                        if let Some((then_bb, target_val)) = branch_then_nonlin_target
                            && tgt == then_bb
                        {
                            out_temps.remove(&target_val);
                            if let Some(Some(src_slot)) = val_linear_src.get(&target_val).cloned() {
                                out_slots.insert(src_slot, LinearSlotState::Consumed);
                            }
                        }
                        let target_params = &mf.blocks[tidx].params;
                        for (pi, arg_val) in edge_args.iter().enumerate() {
                            let arg_temp_sp = out_temps.remove(arg_val);
                            let mut moved_linear = arg_temp_sp.is_some();
                            if let Some(Some(src_slot)) = val_linear_src.get(arg_val).cloned() {
                                if out_slots
                                    .get(&src_slot)
                                    .is_some_and(|st| st.live_span().is_some())
                                {
                                    out_slots.insert(src_slot, LinearSlotState::Consumed);
                                    moved_linear = true;
                                }
                            }
                            if let Some(param) = target_params.get(pi) {
                                let param_is_lin = moved_linear
                                    || mf
                                        .val_type_names
                                        .get(&param.val)
                                        .is_some_and(|t| spec.is_linear_type_str(t));
                                if param_is_lin {
                                    val_linear_src.insert(param.val, None);
                                    out_temps.insert(param.val, arg_temp_sp.unwrap_or_default());
                                }
                            }
                        }
                        let mut changed = match &mut block_in[tidx] {
                            None => {
                                block_in[tidx] = Some(out_slots);
                                true
                            }
                            Some(existing) => {
                                let mut diff = false;
                                for (k, &st) in &out_slots {
                                    let next = match existing.get(k).copied() {
                                        Some(prev) => prev.join(st),
                                        None => st,
                                    };
                                    if existing.get(k).copied() != Some(next) {
                                        existing.insert(k.clone(), next);
                                        diff = true;
                                    }
                                }
                                diff
                            }
                        };
                        match &mut block_in_temps[tidx] {
                            None => {
                                block_in_temps[tidx] = Some(out_temps);
                                changed = true;
                            }
                            Some(existing_temps) => {
                                for (tv, tsp) in out_temps {
                                    if !existing_temps.contains_key(&tv) {
                                        existing_temps.insert(tv, tsp);
                                        changed = true;
                                    }
                                }
                            }
                        }
                        if changed {
                            worklist.push_back(tidx);
                        }
                    }
                }
            }
        }
    }
}

// =========================================================================
// 3. CFG-Level Unsealed `record ... where` Escape Audit (`E0412`)
// =========================================================================

fn audit_unsealed_escape_cfg(
    mf: &MirFunction,
    spec: &CfgAuditSpec,
    diags: &mut Vec<CfgAuditDiagnostic>,
) {
    let Some(windows) = spec.mutate_windows.get(&mf.name) else {
        return;
    };
    if windows.is_empty() || spec.invariant_records.is_empty() {
        return;
    }
    let mut reported: BTreeSet<(String, usize)> = BTreeSet::new();

    for bb in &mf.blocks {
        // Track slots temporarily modified by `FieldStore` inside an active `mutate` byte span.
        let mut unsealed_slots: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        let mut val_slot_src: BTreeMap<MirVal, String> = BTreeMap::new();

        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            let sp = mf
                .inst_spans
                .get(&(bb.id, inst_idx))
                .copied()
                .unwrap_or_default();
            // Expire any unsealed slot once execution has exited its `mutate` window span.
            if sp.start > 0 {
                unsealed_slots.retain(|_, &mut (ws, we)| sp.start >= ws && sp.end <= we);
            }
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    val_slot_src.insert(*dst, name.clone());
                }
                MirInst::FieldStore { dst, target, .. } => {
                    if let Some(src) = val_slot_src.get(target).cloned() {
                        val_slot_src.insert(*dst, src.clone());
                        let base = src.split('$').next().unwrap_or(&src);
                        if let Some(&(_, ws, we)) = windows
                            .iter()
                            .find(|(t, ws, we)| t == base && sp.start >= *ws && sp.end <= *we)
                        {
                            unsealed_slots.insert(src, (ws, we));
                        }
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    if let Some(src) = val_slot_src.get(val).cloned() {
                        if let Some(&win) = unsealed_slots.get(&src) {
                            unsealed_slots.insert(name.clone(), win);
                        }
                    }
                }
                MirInst::Call { callee, args, .. } if callee != "__mir_assert" => {
                    for av in args {
                        if let Some(src) = val_slot_src.get(av) {
                            if unsealed_slots.contains_key(src) && reported.insert((src.clone(), sp.start)) {
                                diags.push(CfgAuditDiagnostic {
                                    fn_name: mf.name.clone(),
                                    code: "E0412".into(),
                                    message: format!(
                                        "unsealed invariant-bearing record `{}` escapes into call `{}` before `mutate` exits",
                                        src, callee
                                    ),
                                    span: sp,
                                    notes: vec![
                                        "MIR CFG unsealed-escape audit: complete all field mutations and exit `mutate` before passing the record externally".into(),
                                    ],
                                });
                            }
                        }
                    }
                }
                MirInst::StoreIndex { val, .. } => {
                    if let Some(src) = val_slot_src.get(val) {
                        if unsealed_slots.contains_key(src) && reported.insert((src.clone(), sp.start)) {
                            diags.push(CfgAuditDiagnostic {
                                fn_name: mf.name.clone(),
                                code: "E0412".into(),
                                message: format!(
                                    "unsealed invariant-bearing record `{}` escapes into indexed container before `mutate` exits",
                                    src
                                ),
                                span: sp,
                                notes: vec![
                                    "MIR CFG unsealed-escape audit: restore record invariant before storing into a collection".into(),
                                ],
                            });
                        }
                    }
                }
                _ => {}
            }
        }
        if let MirTerminator::Return(Some(rv)) = &bb.term {
            let sp = mf.term_spans.get(&bb.id).copied().unwrap_or_default();
            if sp.start > 0 {
                unsealed_slots.retain(|_, &mut (ws, we)| sp.start >= ws && sp.end <= we);
            }
            if let Some(src) = val_slot_src.get(rv) {
                if unsealed_slots.contains_key(src) && reported.insert((src.clone(), sp.start)) {
                    diags.push(CfgAuditDiagnostic {
                        fn_name: mf.name.clone(),
                        code: "E0412".into(),
                        message: format!(
                            "unsealed invariant-bearing record `{}` returned before `mutate` block sealed its invariant",
                            src
                        ),
                        span: sp,
                        notes: vec![
                            "MIR CFG unsealed-escape audit: restore record invariant before returning".into(),
                        ],
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{MirValue, eval_mir_fn, lower_program_to_mir, lower_program_to_mir_for_audit};
    use taut_syntax::{expand_program, parse};

    fn run_audit(src: &str) -> Vec<CfgAuditDiagnostic> {
        let mut prog = parse(src).expect("parse");
        expand_program(&mut prog).expect("expand");
        let spec = CfgAuditSpec::from_program(&prog);
        let mir = lower_program_to_mir_for_audit(&prog);
        audit_program_cfg(&mir, &spec)
    }

    #[test]
    fn mir_cfg_linear_audit_detects_branch_leak_and_accepts_balanced_consumption() {
        let bad = r#"
@linear pub record Token { id Int }
pub fn consume(t Token) Int { t.id }
pub fn leaky(flag Bool) Int {
    let tok = Token { id = 1 }
    if flag {
        return consume(tok)
    }
    0
}
"#;
        let diags = run_audit(bad);
        assert!(
            diags.iter().any(|d| d.code == "E0821" && d.fn_name == "leaky"),
            "expected E0821 on leaky branch, got {:?}",
            diags
        );

        let good = r#"
@linear pub record Token { id Int }
pub fn consume(t Token) Int { t.id }
pub fn balanced(flag Bool) Int {
    let tok = Token { id = 1 }
    if flag {
        consume(tok)
    } else {
        consume(tok)
    }
}
"#;
        let ok_diags = run_audit(good);
        assert!(
            ok_diags.iter().all(|d| d.fn_name != "balanced"),
            "balanced linear consumption must produce 0 E0821 diagnostics, got {:?}",
            ok_diags
        );
    }

    #[test]
    fn mir_cfg_totality_audit_rejects_unguarded_ghost_cycle_and_accepts_decreases() {
        let bad = r#"
pub ghost pure fn bad_ghost(n Int) Int {
    var i = n
    while i > 0 {
        i -= 1
    }
    i
}
"#;
        let diags = run_audit(bad);
        assert!(
            diags.iter().any(|d| d.code == "E0433" && d.fn_name == "bad_ghost"),
            "expected E0433 on unguarded ghost CFG cycle, got {:?}",
            diags
        );

        let good = r#"
pub ghost pure fn good_ghost(n Int) Int {
    var i = n
    while i > 0 decreases i {
        i -= 1
    }
    i
}
"#;
        let ok_diags = run_audit(good);
        assert!(
            ok_diags.iter().all(|d| d.fn_name != "good_ghost"),
            "decreases-guarded ghost loop must pass MIR CFG totality audit, got {:?}",
            ok_diags
        );
    }

    #[test]
    fn mir_cfg_unsealed_escape_audit_rejects_call_inside_mutate() {
        let bad = r#"
pub record Pair { a Int, b Int } where a + b == 10
pub fn observe(p Pair) Int { p.a + p.b }
pub fn escape_unsealed(inout p Pair) Int {
    p.a = 3
    let bad = observe(p)
    p.b = 7
    bad
}
"#;
        let diags = run_audit(bad);
        assert!(
            diags.iter().any(|d| d.code == "E0412" && d.fn_name == "escape_unsealed"),
            "expected E0412 on unsealed record escape during multi-field mutation, got {:?}",
            diags
        );
    }

    #[test]
    fn mir_native_u64_div_mod_shr_cmp_and_pure_local_closure_eval() {
        let src = r#"
pub pure fn test_u64_high_bit() Int {
    let hi UInt64 = wrapping { (-1) as UInt64 }
    let half UInt64 = hi / (2 as UInt64)
    let rem UInt64 = hi % (10 as UInt64)
    let shifted UInt64 = hi >> (63 as UInt64)
    var mut_u UInt64 = hi
    mut_u /= (2 as UInt64)
    mut_u >>= (62 as UInt64)
    let cmp_ok = hi > (0 as UInt64) && (0 as UInt64) < hi
    if cmp_ok && half == (9223372036854775807 as UInt64) && rem == (5 as UInt64) && shifted == (1 as UInt64) && mut_u == (1 as UInt64) {
        1
    } else {
        0
    }
}

pub pure fn test_pure_closure(x Int) Int {
    let bias = 10
    let add_bias = |v Int| v + bias
    add_bias(x) + (|z Int| z * 2)(x)
}
"#;
        let mut prog = parse(src).expect("parse");
        expand_program(&mut prog).expect("expand");
        let mir = lower_program_to_mir(&prog);
        for mf in &mir.functions {
            assert!(
                !mf.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(i, MirInst::Unsupported { .. }))),
                "unexpected MirInst::Unsupported in `{}`: {:?}",
                mf.name,
                mf.blocks
            );
        }
        assert_eq!(eval_mir_fn(&mir, "test_u64_high_bit", &[]).unwrap(), MirValue::Int(1));
        assert_eq!(
            eval_mir_fn(&mir, "test_pure_closure", &[MirValue::Int(5)]).unwrap(),
            MirValue::Int(25)
        );
    }
}
