use crate::gpu_graph_sym::*;
use crate::Diagnostic;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

#[derive(Debug, Clone)]
pub(crate) struct SharedAccessSite {
    pub(crate) buf_id: usize,
    pub(crate) buf_name: String,
    pub(crate) epoch: usize,
    pub(crate) index: SymIdx,
    pub(crate) single_thread: bool,
    pub(crate) upper_bounds: Vec<(SymIdx, SymIdx)>,
    pub(crate) branch_path: Vec<(usize, bool)>,
    pub(crate) span: Span,
}

#[derive(Debug, Clone)]
pub(crate) struct KernelWriteSite {
    pub(crate) buf_name: String,
    pub(crate) index: SymIdx,
    pub(crate) span: Span,
}

pub(crate) struct KernelCheckState<'a> {
    pub(crate) fn_name: &'a str,
    pub(crate) wg_dims: Option<(i64, i64, i64)>,
    pub(crate) inout_buffer_ids: BTreeSet<usize>,
    pub(crate) shared_buffer_ids: BTreeSet<usize>,
    pub(crate) shared_buf_names: BTreeMap<usize, String>,
    pub(crate) has_shared_memory: bool,
    pub(crate) shared_passed_to_helper: bool,
    /// Lexical name -> unique binding ID (`VarId`) in the current scope.
    pub(crate) env: BTreeMap<String, usize>,
    pub(crate) next_var_id: usize,
    /// Set of lexical `VarId`s whose values may vary across threads in a workgroup.
    pub(crate) wg_varying: BTreeSet<usize>,
    /// Symbolic index store keyed by lexical `VarId`.
    pub(crate) sym_store: BTreeMap<usize, SymIdx>,
    pub(crate) loop_depth: usize,
    pub(crate) barrier_epoch: usize,
    pub(crate) next_if_id: usize,
    pub(crate) branch_path: Vec<(usize, bool)>,
    pub(crate) single_thread_guard: bool,
    pub(crate) lane_leader_guard: bool,
    pub(crate) upper_bounds: Vec<(SymIdx, SymIdx)>,
    pub(crate) divergent_return: bool,
    pub(crate) divergent_loop_exit: bool,
    pub(crate) emit_diags: bool,
    pub(crate) continue_wgs: Vec<BTreeSet<usize>>,
    pub(crate) break_wgs: Vec<BTreeSet<usize>>,
    pub(crate) barrier_unproved_reasons: Vec<String>,
    pub(crate) barrier_diags: Vec<Diagnostic>,
    pub(crate) kernel_diags: Vec<Diagnostic>,
    pub(crate) shared_diags: Vec<Diagnostic>,
    pub(crate) write_sites: Vec<KernelWriteSite>,
    pub(crate) shared_writes: Vec<SharedAccessSite>,
    pub(crate) shared_reads: Vec<SharedAccessSite>,
    pub(crate) seen_diags: BTreeSet<(String, usize, usize)>,
}

impl<'a> KernelCheckState<'a> {
    pub(crate) fn alloc_var_id(&mut self) -> usize {
        let id = self.next_var_id;
        self.next_var_id += 1;
        id
    }

    pub(crate) fn prune_locals_from(&mut self, min_local_id: usize) {
        self.wg_varying.retain(|&id| id < min_local_id);
        self.sym_store.retain(|&id, _| id < min_local_id);
    }

    pub(crate) fn push_barrier_diag(&mut self, span: Span, reason: &str) {
        if !self.emit_diags {
            return;
        }
        let key = ("E0842".to_string(), span.start, span.end);
        if !self.seen_diags.insert(key) {
            return;
        }
        self.barrier_diags.push(Diagnostic {
            code: "E0842".into(),
            message: format!(
                "divergent `gpu_barrier()` {} in `@gpu.kernel` `{}`",
                reason, self.fn_name
            ),
            span,
            notes: vec![
                "all threads in a workgroup/threadgroup must uniformly reach the same `gpu_barrier()` to prevent GPU deadlock".into(),
            ],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    pub(crate) fn push_write_diag(&mut self, span: Span, message: String, notes: Vec<String>) {
        if !self.emit_diags {
            return;
        }
        let key = ("E0843".to_string(), span.start, span.end);
        if !self.seen_diags.insert(key) {
            return;
        }
        self.kernel_diags.push(Diagnostic {
            code: "E0843".into(),
            message,
            span,
            notes,
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    pub(crate) fn push_shared_race_diag(&mut self, span: Span, message: String, notes: Vec<String>) {
        if !self.emit_diags {
            return;
        }
        let key = ("E0845".to_string(), span.start, span.end);
        if !self.seen_diags.insert(key) {
            return;
        }
        self.shared_diags.push(Diagnostic {
            code: "E0845".into(),
            message,
            span,
            notes,
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    pub(crate) fn eval_sym_readonly(&self, expr: &Expr) -> SymIdx {
        match &expr.kind {
            ExprKind::Int(n) => SymIdx::Const(*n),
            ExprKind::Ident(s) => {
                if let Some(&id) = self.env.get(s) {
                    self.sym_store
                        .get(&id)
                        .cloned()
                        .unwrap_or_else(|| SymIdx::Var(id, s.clone()))
                } else {
                    SymIdx::Var(usize::MAX, s.clone())
                }
            }
            ExprKind::Call { callee, .. } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if let Some(coord) = gpu_coord_of_builtin(fname) {
                        return SymIdx::Coord(coord);
                    }
                }
                SymIdx::Opaque {
                    has_global: false,
                    has_local: false,
                }
            }
            ExprKind::Binary { op, left, right } => {
                let ls = self.eval_sym_readonly(left);
                let rs = self.eval_sym_readonly(right);
                simplify_sym_binop(*op, ls, rs)
            }
            ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
                let sym = self.eval_sym_readonly(inner);
                if ty.display_name() == "Int" && !sym_contains_opaque_or_var(&sym) {
                    sym
                } else {
                    SymIdx::Cast(ty.display_name(), Box::new(sym))
                }
            }
            _ => SymIdx::Opaque {
                has_global: false,
                has_local: false,
            },
        }
    }

    /// Extracts intra-workgroup guard facts from an `if` condition:
    /// - `single_thread`: e.g. `tid == 0` / `gpu_local_id_x() == c`
    /// - `lane_leader`: e.g. `lane == 0` / `(tid & 31) == 0` / `(tid % 32) == 0`
    /// - `upper_bounds`: `(lhs, rhs)` pairs from `lhs < rhs` (tree-reduction disjointness)
    pub(crate) fn extract_branch_guards(&self, cond: &Expr) -> (bool, bool, Vec<(SymIdx, SymIdx)>) {
        match &cond.kind {
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                let (s1, l1, mut u1) = self.extract_branch_guards(left);
                let (s2, l2, u2) = self.extract_branch_guards(right);
                u1.extend(u2);
                (s1 || s2, l1 || l2, u1)
            }
            ExprKind::Binary {
                op: BinOp::Eq,
                left,
                right,
            } => {
                let ls = self.eval_sym_readonly(left);
                let rs = self.eval_sym_readonly(right);
                let (side, is_const) = match (peel_cast(&ls), peel_cast(&rs)) {
                    (other, SymIdx::Const(_)) | (SymIdx::Const(_), other) => (other, true),
                    _ => (peel_cast(&ls), false),
                };
                if is_const {
                    let single = matches!(
                        side,
                        SymIdx::Coord(GpuCoord::LocalX | GpuCoord::LocalY | GpuCoord::LocalZ)
                    );
                    let lane = single
                        || matches!(
                            side,
                            SymIdx::Bit(BinOp::BitAnd | BinOp::Shr, lhs, _)
                                | SymIdx::Mod(lhs, _)
                                | SymIdx::Div(lhs, _)
                                if sym_coord_presence(lhs).1
                        );
                    return (single, lane, Vec::new());
                }
                (false, false, Vec::new())
            }
            ExprKind::Binary {
                op: BinOp::Lt,
                left,
                right,
            } => {
                let ls = self.eval_sym_readonly(left);
                let rs = self.eval_sym_readonly(right);
                (false, false, vec![(ls, rs)])
            }
            _ => (false, false, Vec::new()),
        }
    }

    pub(crate) fn check_shared_write(&mut self, buf_id: usize, buf_name: &str, sidx: SymIdx, span: Span) {
        if !self.emit_diags {
            return;
        }
        if !self.single_thread_guard {
            let (has_global, has_local) = sym_coord_presence(&sidx);
            if !has_local && !has_global {
                self.push_shared_race_diag(
                    span,
                    format!(
                        "intra-workgroup shared-memory data race in `@gpu.kernel` `{}`: shared buffer `{}` written at thread-invariant index without a single-thread guard",
                        self.fn_name, buf_name
                    ),
                    vec![
                        "index workgroup shared memory by a local thread coordinate (`gpu_local_id_*`) or guard scalar writes with `if tid == 0 { ... }`".into(),
                    ],
                );
                return;
            }
            if !self.lane_leader_guard && is_collapsing_projection(&sidx) {
                self.push_shared_race_diag(
                    span,
                    format!(
                        "intra-workgroup shared-memory data race in `@gpu.kernel` `{}`: shared buffer `{}` written via non-injective projection across threads",
                        self.fn_name, buf_name
                    ),
                    vec![
                        "collapsing indices such as `tid / k`, `tid % k`, `tid & mask`, or `tid >> k` cause concurrent WAW collisions unless guarded by a single-thread or warp/lane-leader condition".into(),
                    ],
                );
                return;
            }
        }
        self.shared_writes.push(SharedAccessSite {
            buf_id,
            buf_name: buf_name.to_string(),
            epoch: self.barrier_epoch,
            index: sidx,
            single_thread: self.single_thread_guard,
            upper_bounds: self.upper_bounds.clone(),
            branch_path: self.branch_path.clone(),
            span,
        });
    }

    pub(crate) fn record_shared_read(&mut self, buf_id: usize, buf_name: &str, sidx: SymIdx, span: Span) {
        if !self.emit_diags {
            return;
        }
        self.shared_reads.push(SharedAccessSite {
            buf_id,
            buf_name: buf_name.to_string(),
            epoch: self.barrier_epoch,
            index: sidx,
            single_thread: self.single_thread_guard,
            upper_bounds: self.upper_bounds.clone(),
            branch_path: self.branch_path.clone(),
            span,
        });
    }

    pub(crate) fn check_shared_epoch_pair_conflicts(
        &mut self,
        w_sites: &[SharedAccessSite],
        r_sites: &[SharedAccessSite],
        w_epoch: usize,
        r_epoch: usize,
        cross_iteration: bool,
    ) {
        // 1. WAW conflicts between writes in `w_epoch` and `r_epoch`
        for i in 0..w_sites.len() {
            if w_sites[i].epoch != w_epoch {
                continue;
            }
            let j_start = if w_epoch == r_epoch { i + 1 } else { 0 };
            for j in j_start..w_sites.len() {
                if w_sites[j].epoch != r_epoch || w_sites[i].buf_id != w_sites[j].buf_id {
                    continue;
                }
                if w_epoch == r_epoch && w_sites[i].span == w_sites[j].span {
                    continue;
                }
                let wi = &w_sites[i];
                let wj = &w_sites[j];
                if !cross_iteration && branch_paths_mutually_exclusive(&wi.branch_path, &wj.branch_path) {
                    continue;
                }
                if wi.single_thread && wj.single_thread {
                    continue;
                }
                if wi.single_thread != wj.single_thread {
                    self.push_shared_race_diag(
                        wj.span,
                        format!(
                            "intra-workgroup shared-memory WAW race in `@gpu.kernel` `{}`: `{}` written by both single-thread and workgroup-wide paths without intervening `gpu_barrier()`",
                            self.fn_name, wj.buf_name
                        ),
                        vec![format!(
                            "conflicts with write to `{}` at line {}; separate single-thread and parallel phases with `gpu_barrier()`",
                            wi.buf_name, wi.span.line
                        )],
                    );
                    continue;
                }
                let (base_a, off_a) = split_base_const_offset(&wi.index);
                let (base_b, off_b) = split_base_const_offset(&wj.index);
                if base_a == base_b && off_a != off_b && is_unit_stride_local_base(&base_a) {
                    let diff = off_b.wrapping_sub(off_a);
                    let abs_diff = diff.unsigned_abs() as i128;
                    let wg_disjoint = match (self.wg_dims, peel_cast(&base_a)) {
                        (Some((wx, _, _)), SymIdx::Coord(GpuCoord::LocalX)) if wx > 0 => {
                            abs_diff >= wx as i128
                        }
                        (Some((_, wy, _)), SymIdx::Coord(GpuCoord::LocalY)) if wy > 0 => {
                            abs_diff >= wy as i128
                        }
                        (Some((_, _, wz)), SymIdx::Coord(GpuCoord::LocalZ)) if wz > 0 => {
                            abs_diff >= wz as i128
                        }
                        _ => false,
                    };
                    if wg_disjoint {
                        continue;
                    }
                    self.push_shared_race_diag(
                        wj.span,
                        format!(
                            "intra-workgroup shared-memory WAW race in `@gpu.kernel` `{}`: `{}` written at overlapping unit-stride local offsets (delta {}) without `gpu_barrier()`",
                            self.fn_name, wj.buf_name, diff
                        ),
                        vec![format!(
                            "conflicts with earlier write to `{}` at line {}",
                            wi.buf_name, wi.span.line
                        )],
                    );
                }
            }
        }

        // 2. RAW / WAR conflicts between writes in `w_epoch` and reads in `r_epoch`
        for w in w_sites {
            if w.epoch != w_epoch {
                continue;
            }
            for r in r_sites {
                if r.epoch != r_epoch || w.buf_id != r.buf_id {
                    continue;
                }
                if !cross_iteration && branch_paths_mutually_exclusive(&w.branch_path, &r.branch_path) {
                    continue;
                }
                if w.single_thread && r.single_thread {
                    continue;
                }
                if !w.single_thread && !r.single_thread && w.index == r.index {
                    continue;
                }
                if !w.single_thread
                    && !r.single_thread
                    && is_tree_reduce_disjoint(&w.index, &r.index, &w.upper_bounds)
                {
                    continue;
                }
                let detail = if cross_iteration {
                    "across loop iterations (missing trailing `gpu_barrier()` before next iteration overwrites shared memory)"
                } else {
                    "in the same barrier epoch (missing `gpu_barrier()` between write and cross-thread read)"
                };
                self.push_shared_race_diag(
                    r.span,
                    format!(
                        "intra-workgroup shared-memory RAW/WAR race in `@gpu.kernel` `{}`: read from `{}` conflicts with write at line {} {}",
                        self.fn_name, r.buf_name, w.span.line, detail
                    ),
                    vec![
                        "insert a workgroup-uniform `gpu_barrier()` between writing shared memory and reading elements written by other threads".into(),
                    ],
                );
            }
        }
    }

    pub(crate) fn check_shared_memory_epoch_races(&mut self) {
        let writes = self.shared_writes.clone();
        let reads = self.shared_reads.clone();
        let mut epochs = BTreeSet::new();
        for w in &writes {
            epochs.insert(w.epoch);
        }
        for ep in epochs {
            self.check_shared_epoch_pair_conflicts(&writes, &reads, ep, ep, false);
        }
    }

    pub(crate) fn mark_barrier_unproved(&mut self, reason: String) {
        if !self.barrier_unproved_reasons.contains(&reason) {
            self.barrier_unproved_reasons.push(reason);
        }
    }

    pub(crate) fn unsupported_shader_value(&mut self, span: Span, message: &str) {
        if self.emit_diags && self.seen_diags.insert(("E0844".into(), span.start, span.end)) {
            self.kernel_diags.push(Diagnostic {
                code: "E0844".into(),
                message: message.into(),
                span,
                notes: vec!["shader tuple matching supports scalar components of tuple literals".into()],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    pub(crate) fn check_match_value(&mut self, expr: &Expr, in_divergent: bool) -> (bool, SymIdx) {
        if let ExprKind::Tuple(elements) = &expr.kind {
            let (mut varies, mut has_global, mut has_local) = (false, false, false);
            for element in elements {
                let (v, sym) = self.check_match_value(element, in_divergent);
                let (g, l) = sym_coord_presence(&sym);
                varies |= v;
                has_global |= g;
                has_local |= l;
            }
            return (varies, SymIdx::Opaque { has_global, has_local });
        }
        self.check_expr(expr, in_divergent)
    }

    pub(crate) fn check_expr(&mut self, expr: &Expr, in_divergent: bool) -> (bool, SymIdx) {
        let eff_div = in_divergent || self.divergent_return || self.divergent_loop_exit;
        let opaque_none = || SymIdx::Opaque {
            has_global: false,
            has_local: false,
        };
        match &expr.kind {
            ExprKind::Int(n) => (false, SymIdx::Const(*n)),
            ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_) => (false, opaque_none()),
            ExprKind::Ident(s) => {
                if let Some(&id) = self.env.get(s) {
                    let varies = self.wg_varying.contains(&id);
                    let sym = self
                        .sym_store
                        .get(&id)
                        .cloned()
                        .unwrap_or_else(|| {
                            if varies {
                                SymIdx::Opaque {
                                    has_global: false,
                                    has_local: true,
                                }
                            } else {
                                SymIdx::Var(id, s.clone())
                            }
                        });
                    (varies, sym)
                } else {
                    (false, SymIdx::Var(usize::MAX, s.clone()))
                }
            }
            ExprKind::Call { callee, args } => {
                let mut any_arg_varies = false;
                let mut hg = false;
                let mut hl = false;
                match &callee.kind {
                    ExprKind::Ident(fname) => {
                        if fname == "gpu_barrier" {
                            if eff_div {
                                let reason = if self.divergent_return {
                                    "after thread-divergent early return"
                                } else if self.divergent_loop_exit {
                                    "inside loop with thread-divergent `break`/`continue`"
                                } else {
                                    "inside thread-dependent control flow"
                                };
                                self.push_barrier_diag(expr.span, reason);
                            } else {
                                self.barrier_epoch += 1;
                            }
                        } else if fname == "gpu_simd_barrier" {
                            self.barrier_epoch += 1;
                        } else if !is_known_safe_kernel_builtin(fname) {
                            self.mark_barrier_unproved(format!(
                                "unanalyzed call to `{}` at line {}",
                                fname, expr.span.line
                            ));
                        }
                        let is_builtin = is_known_safe_kernel_builtin(fname);
                        for a in args {
                            if !is_builtin
                                && let ExprKind::Ident(aname) = &a.value.kind
                                && let Some(&aid) = self.env.get(aname)
                                && self.shared_buffer_ids.contains(&aid)
                            {
                                self.shared_passed_to_helper = true;
                            }
                            let (av, asy) = self.check_expr(&a.value, in_divergent);
                            any_arg_varies |= av;
                            let (g, l) = sym_coord_presence(&asy);
                            hg |= g;
                            hl |= l;
                        }
                        if let Some(coord) = gpu_coord_of_builtin(fname) {
                            let varies = matches!(
                                coord,
                                GpuCoord::GlobalX
                                    | GpuCoord::GlobalY
                                    | GpuCoord::GlobalZ
                                    | GpuCoord::LocalX
                                    | GpuCoord::LocalY
                                    | GpuCoord::LocalZ
                            );
                            return (varies, SymIdx::Coord(coord));
                        }
                        if is_known_safe_kernel_builtin(fname) {
                            return (
                                any_arg_varies,
                                SymIdx::Opaque {
                                    has_global: hg,
                                    has_local: hl,
                                },
                            );
                        }
                        (
                            true,
                            SymIdx::Opaque {
                                has_global: hg,
                                has_local: hl,
                            },
                        )
                    }
                    ExprKind::Field { target, field }
                        if matches!(
                            field.as_str(),
                            "exp"
                                | "sqrt"
                                | "rsqrt"
                                | "cos"
                                | "sin"
                                | "pow"
                                | "tanh"
                                | "fma"
                                | "abs"
                                | "ln"
                                | "to_bits"
                                | "from_bits"
                                | "clz"
                                | "ctz"
                                | "popcnt"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "len"
                        ) =>
                    {
                        let (tv, tsy) = if matches!(&target.kind, ExprKind::Ident(tn) if tn == "Float32" || tn == "Float" || tn == "Int") {
                            (false, SymIdx::Opaque { has_global: false, has_local: false })
                        } else {
                            self.check_expr(target, in_divergent)
                        };
                        any_arg_varies |= tv;
                        let (tg, tl) = sym_coord_presence(&tsy);
                        hg |= tg;
                        hl |= tl;
                        for a in args {
                            let (av, asy) = self.check_expr(&a.value, in_divergent);
                            any_arg_varies |= av;
                            let (g, l) = sym_coord_presence(&asy);
                            hg |= g;
                            hl |= l;
                        }
                        (
                            any_arg_varies,
                            SymIdx::Opaque {
                                has_global: hg,
                                has_local: hl,
                            },
                        )
                    }
                    _ => {
                        self.mark_barrier_unproved(format!(
                            "unanalyzed indirect/method call at line {}",
                            expr.span.line
                        ));
                        let _ = self.check_expr(callee, in_divergent);
                        for a in args {
                            let (_, asy) = self.check_expr(&a.value, in_divergent);
                            let (g, l) = sym_coord_presence(&asy);
                            hg |= g;
                            hl |= l;
                        }
                        (
                            true,
                            SymIdx::Opaque {
                                has_global: hg,
                                has_local: hl,
                            },
                        )
                    }
                }
            }
            ExprKind::If { cond, then_block, else_branch } => {
                let (cond_varies, cond_sym) = self.check_expr(cond, in_divergent);
                let (g_single, g_lane, g_ubs) = self.extract_branch_guards(cond);
                let eff_div_after_cond =
                    in_divergent || self.divergent_return || self.divergent_loop_exit;
                let branch_div = eff_div_after_cond || cond_varies;
                let saved_env = self.env.clone();
                let saved_wg = self.wg_varying.clone();
                let saved_sym = self.sym_store.clone();
                let saved_ret = self.divergent_return;
                let saved_lexit = self.divergent_loop_exit;
                let saved_epoch = self.barrier_epoch;
                let saved_single = self.single_thread_guard;
                let saved_lane = self.lane_leader_guard;
                let saved_ubs_len = self.upper_bounds.len();
                let saved_bpath_len = self.branch_path.len();
                let if_id = self.next_if_id;
                self.next_if_id += 1;
                let entry_var_id = self.next_var_id;

                self.single_thread_guard = saved_single || g_single;
                self.lane_leader_guard = saved_lane || g_lane;
                self.upper_bounds.extend(g_ubs);
                if !branch_div {
                    self.branch_path.push((if_id, true));
                }
                let (then_v, then_s) = self.check_block(then_block, branch_div);
                let then_wg = self.wg_varying.clone();
                let then_sym = self.sym_store.clone();
                let then_ret = self.divergent_return;
                let then_lexit = self.divergent_loop_exit;
                let then_epoch = self.barrier_epoch;

                self.env = saved_env.clone();
                self.wg_varying = saved_wg.clone();
                self.sym_store = saved_sym.clone();
                self.divergent_return = saved_ret;
                self.divergent_loop_exit = saved_lexit;
                self.barrier_epoch = saved_epoch;
                self.single_thread_guard = saved_single;
                self.lane_leader_guard = saved_lane;
                self.upper_bounds.truncate(saved_ubs_len);
                self.branch_path.truncate(saved_bpath_len);

                let (else_v, else_s) = if let Some(eb) = else_branch {
                    if !branch_div {
                        self.branch_path.push((if_id, false));
                    }
                    let res = self.check_expr(eb, branch_div);
                    self.branch_path.truncate(saved_bpath_len);
                    self.prune_locals_from(entry_var_id);
                    res
                } else {
                    (false, opaque_none())
                };
                let else_wg = self.wg_varying.clone();
                let else_sym = self.sym_store.clone();
                let else_ret = self.divergent_return;
                let else_lexit = self.divergent_loop_exit;
                let else_epoch = self.barrier_epoch;
                self.barrier_epoch = then_epoch.max(else_epoch);

                // Merge post-branch state strictly over outer lexical `VarId`s (< entry_var_id).
                let mut merged_wg: BTreeSet<usize> = then_wg
                    .union(&else_wg)
                    .copied()
                    .filter(|&id| id < entry_var_id)
                    .collect();
                let mut mutated = BTreeSet::new();
                collect_mutated_outer_var_ids_in_block(then_block, &saved_env, &mut mutated);
                if let Some(eb) = else_branch {
                    collect_mutated_outer_var_ids_in_expr(eb, &saved_env, &mut mutated);
                }
                if branch_div {
                    for &id in &mutated {
                        merged_wg.insert(id);
                    }
                }
                let mut merged_sym = BTreeMap::new();
                for (&id, v) in &then_sym {
                    if id < entry_var_id
                        && else_sym.get(&id) == Some(v)
                        && !mutated.contains(&id)
                    {
                        merged_sym.insert(id, v.clone());
                    }
                }
                self.env = saved_env;
                self.wg_varying = merged_wg;
                self.sym_store = merged_sym;
                self.divergent_return = saved_ret || then_ret || else_ret;
                self.divergent_loop_exit = saved_lexit || then_lexit || else_lexit;

                let res_varies = branch_div || then_v || else_v;
                let res_sym = if !branch_div && else_branch.is_some() && then_s == else_s {
                    then_s
                } else {
                    let (gc, lc) = sym_coord_presence(&cond_sym);
                    let (gt, lt) = sym_coord_presence(&then_s);
                    let (ge, le) = sym_coord_presence(&else_s);
                    SymIdx::Opaque {
                        has_global: gc || gt || ge,
                        has_local: lc || lt || le,
                    }
                };
                (res_varies, res_sym)
            }
            ExprKind::Match { scrutinee, arms } => {
                let (scrut_varies, scrut_sym) = self.check_match_value(scrutinee, in_divergent);
                let eff_div_after_scrut =
                    in_divergent || self.divergent_return || self.divergent_loop_exit;
                let mut arm_div = eff_div_after_scrut || scrut_varies;
                let saved_env = self.env.clone();
                let mut fall_wg = self.wg_varying.clone();
                let mut fall_sym = self.sym_store.clone();
                let mut fall_ret = self.divergent_return;
                let mut fall_lexit = self.divergent_loop_exit;
                let entry_var_id = self.next_var_id;

                let mut union_wg: BTreeSet<usize> = if arms.is_empty() {
                    fall_wg.clone()
                } else {
                    BTreeSet::new()
                };
                let mut any_ret = fall_ret;
                let mut any_lexit = fall_lexit;
                let mut all_mutated = BTreeSet::new();
                let mut any_arm_varies = false;
                let (mut hg, mut hl) = sym_coord_presence(&scrut_sym);

                for arm in arms {
                    if arm.patterns.iter().any(|p|
                        !shader_pattern_supported(p, scrutinee, arm.patterns.len() > 1))
                    {
                        self.unsupported_shader_value(arm.span, "unsupported shader match pattern or scrutinee in @gpu.kernel");
                    }
                    self.env = saved_env.clone();
                    self.wg_varying = fall_wg.clone();
                    self.sym_store = fall_sym.clone();
                    self.divergent_return = fall_ret;
                    self.divergent_loop_exit = fall_lexit;

                    let mut pat_names = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bindings(p, &mut pat_names);
                    }
                    let mut arm_outer_env = saved_env.clone();
                    for name in &pat_names {
                        let id = self.alloc_var_id();
                        self.env.insert(name.clone(), id);
                        arm_outer_env.remove(name);
                        if scrut_varies {
                            self.wg_varying.insert(id);
                        }
                    }
                    if let Some(g) = &arm.guard {
                        let (gv, guard_sym) = self.check_expr(g, arm_div);
                        let (gg, gl) = sym_coord_presence(&guard_sym);
                        hg |= gg;
                        hl |= gl;
                        // The next arm is reached by pattern mismatch or by a false guard.
                        // Only the latter path executes the guard's writes and early exits.
                        let irrefutable = arm.patterns.iter().any(|p|
                            matches!(p, Pattern::Wildcard(_) | Pattern::Ident(_, _)));
                        if irrefutable {
                            fall_wg.clone_from(&self.wg_varying);
                            fall_sym.clone_from(&self.sym_store);
                        } else {
                            fall_wg.extend(self.wg_varying.iter().copied());
                            fall_sym.retain(|id, sym| self.sym_store.get(id) == Some(sym));
                        }
                        fall_wg.retain(|id| *id < entry_var_id);
                        fall_sym.retain(|id, _| *id < entry_var_id);
                        fall_ret |= self.divergent_return;
                        fall_lexit |= self.divergent_loop_exit;
                        if gv {
                            arm_div = true;
                        }
                        collect_mutated_outer_var_ids_in_expr(g, &arm_outer_env, &mut all_mutated);
                    }
                    let (bv, bs) = self.check_expr(&arm.body, arm_div);
                    any_arm_varies |= bv;
                    let (gb, lb) = sym_coord_presence(&bs);
                    hg |= gb;
                    hl |= lb;
                    collect_mutated_outer_var_ids_in_expr(&arm.body, &arm_outer_env, &mut all_mutated);
                    for &id in &self.wg_varying {
                        if id < entry_var_id {
                            union_wg.insert(id);
                        }
                    }
                    any_ret |= self.divergent_return;
                    any_lexit |= self.divergent_loop_exit;
                }

                if arm_div {
                    for &id in &all_mutated {
                        union_wg.insert(id);
                    }
                }
                let mut merged_sym = fall_sym;
                for &id in &all_mutated {
                    merged_sym.remove(&id);
                }
                self.env = saved_env;
                self.wg_varying = union_wg;
                self.sym_store = merged_sym;
                self.divergent_return = any_ret;
                self.divergent_loop_exit = any_lexit;

                (
                    arm_div || any_arm_varies,
                    SymIdx::Opaque {
                        has_global: hg,
                        has_local: hl,
                    },
                )
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                self.check_block(b, in_divergent)
            }
            ExprKind::Binary { op, left, right } => {
                let (lv, ls) = self.check_expr(left, in_divergent);
                if matches!(op, BinOp::And | BinOp::Or) {
                    let eff_div_after_left =
                        in_divergent || self.divergent_return || self.divergent_loop_exit;
                    let rhs_div = eff_div_after_left || lv;
                    let saved_env = self.env.clone();
                    let saved_wg = self.wg_varying.clone();
                    let saved_sym = self.sym_store.clone();
                    let saved_ret = self.divergent_return;
                    let saved_lexit = self.divergent_loop_exit;
                    let entry_var_id = self.next_var_id;

                    let (rv, rs) = self.check_expr(right, rhs_div);

                    let mut merged_wg: BTreeSet<usize> = saved_wg
                        .union(&self.wg_varying)
                        .copied()
                        .filter(|&id| id < entry_var_id)
                        .collect();
                    let mut mutated = BTreeSet::new();
                    collect_mutated_outer_var_ids_in_expr(right, &saved_env, &mut mutated);
                    if rhs_div {
                        for &id in &mutated {
                            merged_wg.insert(id);
                        }
                    }
                    let mut merged_sym = saved_sym;
                    for &id in &mutated {
                        merged_sym.remove(&id);
                    }
                    self.env = saved_env;
                    self.wg_varying = merged_wg;
                    self.sym_store = merged_sym;
                    self.divergent_return = saved_ret || self.divergent_return;
                    self.divergent_loop_exit = saved_lexit || self.divergent_loop_exit;

                    let sym = simplify_sym_binop(*op, ls, rs);
                    return (lv || rv, sym);
                }
                let (rv, rs) = self.check_expr(right, in_divergent);
                let sym = simplify_sym_binop(*op, ls, rs);
                let varies = if matches!(sym, SymIdx::Const(_)) {
                    false
                } else {
                    lv || rv
                };
                (varies, sym)
            }
            ExprKind::Unary { op, expr: inner } => {
                let (iv, isy) = self.check_expr(inner, in_divergent);
                if *op == UnOp::Neg {
                    let sym = match isy {
                        SymIdx::Const(n) => SymIdx::Const(n.wrapping_neg()),
                        other => SymIdx::Neg(Box::new(other)),
                    };
                    let varies = if matches!(sym, SymIdx::Const(_)) { false } else { iv };
                    (varies, sym)
                } else {
                    let (hg, hl) = sym_coord_presence(&isy);
                    (
                        iv,
                        SymIdx::Opaque {
                            has_global: hg,
                            has_local: hl,
                        },
                    )
                }
            }
            ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
                let (varies, sym) = self.check_expr(inner, in_divergent);
                // Constants and arithmetic made solely from integer coordinates are
                // already integers. Preserve their offsets for cross-site write checks.
                let index_identity = ty.display_name() == "Int" && !sym_contains_opaque_or_var(&sym);
                let sym = if index_identity { sym } else { SymIdx::Cast(ty.display_name(), Box::new(sym)) };
                (varies, sym)
            }
            ExprKind::Old(inner) => self.check_expr(inner, in_divergent),
            ExprKind::Field { target, field } => {
                let (tv, ts) = self.check_expr(target, in_divergent);
                let (hg, hl) = sym_coord_presence(&ts);
                let sym = if !hg && !hl {
                    if let SymIdx::Var(id, v) = ts {
                        SymIdx::Var(id, format!("{}.{}", v, field))
                    } else {
                        opaque_none()
                    }
                } else {
                    SymIdx::Opaque {
                        has_global: hg,
                        has_local: hl,
                    }
                };
                (tv, sym)
            }
            ExprKind::TupleIndex { target, .. } => {
                self.unsupported_shader_value(expr.span, "tuple projection in @gpu.kernel requires a materialized tuple");
                let (tv, ts) = self.check_expr(target, in_divergent);
                let (hg, hl) = sym_coord_presence(&ts);
                (
                    tv,
                    SymIdx::Opaque {
                        has_global: hg,
                        has_local: hl,
                    },
                )
            }
            ExprKind::Try(inner) | ExprKind::Await(inner) => {
                self.mark_barrier_unproved(format!(
                    "unsupported control-flow expression at line {}",
                    expr.span.line
                ));
                let (_, isy) = self.check_expr(inner, in_divergent);
                let (hg, hl) = sym_coord_presence(&isy);
                (
                    true,
                    SymIdx::Opaque {
                        has_global: hg,
                        has_local: hl,
                    },
                )
            }
            ExprKind::Index { target, index } => {
                let (tv, ts) = self.check_expr(target, in_divergent);
                let (iv, isy) = self.check_expr(index, in_divergent);
                if let ExprKind::Ident(buf_name) = &target.kind
                    && let Some(&buf_id) = self.env.get(buf_name)
                    && self.shared_buffer_ids.contains(&buf_id)
                {
                    self.record_shared_read(buf_id, buf_name, isy.clone(), expr.span);
                }
                let (gt, lt) = sym_coord_presence(&ts);
                let (gi, li) = sym_coord_presence(&isy);
                (
                    tv || iv,
                    SymIdx::Opaque {
                        has_global: gt || gi,
                        has_local: lt || li,
                    },
                )
            }
            ExprKind::Range { start, end } => {
                let (sv, ss) = self.check_expr(start, in_divergent);
                let (ev, es) = self.check_expr(end, in_divergent);
                let (gs, ls) = sym_coord_presence(&ss);
                let (ge, le) = sym_coord_presence(&es);
                (
                    sv || ev,
                    SymIdx::Opaque {
                        has_global: gs || ge,
                        has_local: ls || le,
                    },
                )
            }
            ExprKind::Tuple(_) => {
                self.unsupported_shader_value(expr.span, "materializing a tuple in @gpu.kernel is unsupported");
                self.check_match_value(expr, in_divergent)
            }
            ExprKind::List(es) => {
                let mut any_v = false;
                let mut hg = false;
                let mut hl = false;
                for e in es {
                    let (v, s) = self.check_expr(e, in_divergent);
                    any_v |= v;
                    let (g, l) = sym_coord_presence(&s);
                    hg |= g;
                    hl |= l;
                }
                (
                    any_v,
                    SymIdx::Opaque {
                        has_global: hg,
                        has_local: hl,
                    },
                )
            }
            ExprKind::ArrayRepeat { value, .. } => {
                let (v, s) = self.check_expr(value, in_divergent);
                let (hg, hl) = sym_coord_presence(&s);
                (
                    v,
                    SymIdx::Opaque {
                        has_global: hg,
                        has_local: hl,
                    },
                )
            }
            ExprKind::RecordLit { fields, .. } => {
                let mut any_v = false;
                let mut hg = false;
                let mut hl = false;
                for (_, val) in fields {
                    let (v, s) = self.check_expr(val, in_divergent);
                    any_v |= v;
                    let (g, l) = sym_coord_presence(&s);
                    hg |= g;
                    hl |= l;
                }
                (
                    any_v,
                    SymIdx::Opaque {
                        has_global: hg,
                        has_local: hl,
                    },
                )
            }
            ExprKind::Lambda { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. } => {
                self.mark_barrier_unproved(format!(
                    "unsupported expression in `@gpu.kernel` barrier analysis at line {}",
                    expr.span.line
                ));
                (true, opaque_none())
            }
            _ => (false, opaque_none()),
        }
    }

}
