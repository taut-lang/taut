use crate::gpu_graph_sym::*;
use crate::gpu_kernel_check::{KernelCheckState, KernelWriteSite};
use crate::{Diagnostic, ProofRecord, ProofTier};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

impl<'a> KernelCheckState<'a> {
    pub(crate) fn check_inout_write(&mut self, buf_name: &str, sidx: SymIdx, span: Span) {
        if !self.emit_diags {
            return;
        }
        let (has_global, has_local) = sym_coord_presence(&sidx);
        if !has_global && !has_local {
            self.push_write_diag(
                span,
                format!(
                    "potential GPU data race in `@gpu.kernel` `{}`: output buffer `{}` written at thread-invariant index",
                    self.fn_name, buf_name
                ),
                vec![
                    "writes to `inout` GPU output buffers must depend on a global thread coordinate (`gpu_global_id_*` or `gpu_group_id_*` + `gpu_local_id_*`)".into(),
                ],
            );
            return;
        }
        if !has_global && has_local {
            self.push_write_diag(
                span,
                format!(
                    "potential GPU data race in `@gpu.kernel` `{}`: output buffer `{}` indexed only by workgroup-local thread id (`gpu_local_id_*`), which collides across workgroups",
                    self.fn_name, buf_name
                ),
                vec![
                    "combine `gpu_group_id_*` with `gpu_local_id_*` or index by `gpu_global_id_*` when writing to global `inout` buffers".into(),
                ],
            );
            return;
        }
        if is_collapsing_projection(&sidx) {
            self.push_write_diag(
                span,
                format!(
                    "potential GPU data race in `@gpu.kernel` `{}`: output buffer `{}` written via non-injective index projection",
                    self.fn_name, buf_name
                ),
                vec![
                    "projections such as `i % k`, `i / k`, `i & mask`, or `i >> k` map distinct threads to the same output element".into(),
                ],
            );
            return;
        }
        self.write_sites.push(KernelWriteSite {
            buf_name: buf_name.to_string(),
            index: sidx,
            span,
        });
    }

    pub(crate) fn check_block(&mut self, blk: &Block, in_divergent: bool) -> (bool, SymIdx) {
        let saved_env = self.env.clone();
        let entry_var_id = self.next_var_id;

        for stmt in &blk.stmts {
            let eff_div = in_divergent || self.divergent_return || self.divergent_loop_exit;
            match stmt {
                Stmt::Let { name, value, .. } => {
                    let is_shared_alloc = matches!(
                        &value.kind,
                        ExprKind::Call { callee, .. }
                            if matches!(&callee.kind, ExprKind::Ident(fnm) if is_gpu_shared_alloc_builtin(fnm))
                    );
                    let (rhs_varies, sym_v) = self.check_expr(value, in_divergent);
                    let eff_div_after =
                        eff_div || self.divergent_return || self.divergent_loop_exit;
                    let is_provably_const = matches!(sym_v, SymIdx::Const(_));
                    let varies = if eff_div_after {
                        true
                    } else if is_provably_const {
                        false
                    } else {
                        rhs_varies
                    };
                    let id = self.alloc_var_id();
                    self.env.insert(name.clone(), id);
                    if is_shared_alloc {
                        self.shared_buffer_ids.insert(id);
                        self.shared_buf_names.insert(id, name.clone());
                        self.has_shared_memory = true;
                    }
                    if varies {
                        self.wg_varying.insert(id);
                    }
                    self.sym_store.insert(id, sym_v);
                }
                Stmt::LetTuple { names, value, span, .. } => {
                    self.unsupported_shader_value(*span, "tuple destructuring outside match is unsupported in @gpu.kernel");
                    let (rhs_varies, _) = self.check_expr(value, in_divergent);
                    let eff_div_after =
                        eff_div || self.divergent_return || self.divergent_loop_exit;
                    let varies = eff_div_after || rhs_varies;
                    for name in names {
                        let id = self.alloc_var_id();
                        self.env.insert(name.clone(), id);
                        if varies {
                            self.wg_varying.insert(id);
                        }
                    }
                }
                Stmt::LetRecord { fields, value, span, .. } => {
                    self.unsupported_shader_value(*span, "record destructuring is unsupported in @gpu.kernel");
                    let (rhs_varies, _) = self.check_expr(value, in_divergent);
                    let eff_div_after =
                        eff_div || self.divergent_return || self.divergent_loop_exit;
                    let varies = eff_div_after || rhs_varies;
                    for (_, bname, _) in fields {
                        if bname != "_" {
                            let id = self.alloc_var_id();
                            self.env.insert(bname.clone(), id);
                            if varies {
                                self.wg_varying.insert(id);
                            }
                        }
                    }
                }
                Stmt::Assign { target, op, value, span , .. } => {
                    if let ExprKind::Ident(lhs) = &target.kind {
                        let prev_id = self.env.get(lhs).copied();
                        let (rhs_varies, rhs_sym) = self.check_expr(value, in_divergent);
                        let eff_div_after =
                            eff_div || self.divergent_return || self.divergent_loop_exit;
                        if let Some(lhs_id) = prev_id {
                            let new_sym = match op {
                                AssignOp::Set => rhs_sym,
                                other => {
                                    let prev = self.sym_store.get(&lhs_id).cloned()
                                        .unwrap_or_else(|| SymIdx::Var(lhs_id, lhs.clone()));
                                    let bop = assign_op_to_binop(*other);
                                    simplify_sym_binop(bop, prev, rhs_sym)
                                }
                            };
                            let is_provably_const = matches!(new_sym, SymIdx::Const(_));
                            let varies = if eff_div_after {
                                true
                            } else if is_provably_const {
                                false
                            } else if *op == AssignOp::Set {
                                rhs_varies
                            } else {
                                self.wg_varying.contains(&lhs_id) || rhs_varies
                            };
                            if varies {
                                self.wg_varying.insert(lhs_id);
                            } else {
                                self.wg_varying.remove(&lhs_id);
                            }
                            self.sym_store.insert(lhs_id, new_sym);
                        }
                    } else if let ExprKind::Index { target: arr, index } = &target.kind {
                        let _ = self.check_expr(arr, in_divergent);
                        let (idx_varies, idx_sym) = self.check_expr(index, in_divergent);
                        let (rhs_varies, _) = self.check_expr(value, in_divergent);
                        let eff_div_after =
                            eff_div || self.divergent_return || self.divergent_loop_exit;
                        if let ExprKind::Ident(buf_name) = &arr.kind {
                            if let Some(&buf_id) = self.env.get(buf_name) {
                                if self.inout_buffer_ids.contains(&buf_id) {
                                    self.check_inout_write(buf_name, idx_sym.clone(), *span);
                                }
                                if self.shared_buffer_ids.contains(&buf_id) {
                                    if *op != AssignOp::Set {
                                        self.record_shared_read(buf_id, buf_name, idx_sym.clone(), *span);
                                    }
                                    self.check_shared_write(buf_id, buf_name, idx_sym, *span);
                                }
                            }
                        }
                        if eff_div_after || idx_varies || rhs_varies {
                            if let Some(root) = root_ident_of_lvalue(arr) {
                                if let Some(&root_id) = self.env.get(&root) {
                                    self.wg_varying.insert(root_id);
                                    self.sym_store.remove(&root_id);
                                }
                            }
                        }
                    } else {
                        let _ = self.check_expr(target, in_divergent);
                        let (rhs_varies, _) = self.check_expr(value, in_divergent);
                        let eff_div_after =
                            eff_div || self.divergent_return || self.divergent_loop_exit;
                        if eff_div_after || rhs_varies {
                            if let Some(root) = root_ident_of_lvalue(target) {
                                if let Some(&root_id) = self.env.get(&root) {
                                    self.wg_varying.insert(root_id);
                                    self.sym_store.remove(&root_id);
                                }
                            }
                        }
                    }
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        let _ = self.check_expr(v, in_divergent);
                    }
                    if eff_div || self.divergent_return || self.divergent_loop_exit {
                        self.divergent_return = true;
                    }
                }
                Stmt::Break { .. } => {
                    if eff_div && self.loop_depth > 0 {
                        self.divergent_loop_exit = true;
                    }
                    if self.loop_depth > 0 {
                        self.break_wgs.push(self.wg_varying.clone());
                    }
                }
                Stmt::Continue { .. } => {
                    if eff_div && self.loop_depth > 0 {
                        self.divergent_loop_exit = true;
                    }
                    if self.loop_depth > 0 {
                        self.continue_wgs.push(self.wg_varying.clone());
                    }
                }
                Stmt::While { cond, body, span, .. } => {
                    let loop_env = self.env.clone();
                    let loop_entry_var_id = self.next_var_id;
                    let mut mutated = BTreeSet::new();
                    collect_mutated_outer_var_ids_in_expr(cond, &loop_env, &mut mutated);
                    collect_mutated_outer_var_ids_in_block(body, &loop_env, &mut mutated);
                    for &id in &mutated {
                        self.sym_store.remove(&id);
                    }
                    let base_sym = self.sym_store.clone();
                    let saved_lexit = self.divergent_loop_exit;
                    let saved_emit = self.emit_diags;
                    let saved_epoch = self.barrier_epoch;
                    let saved_conts = std::mem::take(&mut self.continue_wgs);
                    let saved_breaks = std::mem::take(&mut self.break_wgs);

                    let max_iters = mutated.len().saturating_add(16);
                    let mut header_wg = self.wg_varying.clone();
                    let mut header_ret = self.divergent_return;
                    let mut header_lexit = false;
                    let mut header_loop_div = eff_div;
                    let mut all_breaks: Vec<BTreeSet<usize>> = Vec::new();
                    let mut converged = false;
                    let mut condition_exit_wg = BTreeSet::new();

                    self.loop_depth += 1;
                    self.emit_diags = false;
                    for _ in 0..max_iters {
                        self.env = loop_env.clone();
                        self.next_var_id = loop_entry_var_id;
                        self.wg_varying = header_wg.clone();
                        self.sym_store = base_sym.clone();
                        self.divergent_return = header_ret;
                        self.divergent_loop_exit = header_lexit;
                        self.barrier_epoch = saved_epoch;
                        self.continue_wgs.clear();
                        self.break_wgs.clear();

                        let (cond_varies, _) = self.check_expr(cond, header_loop_div);
                        condition_exit_wg.clone_from(&self.wg_varying);
                        let iter_div = header_loop_div
                            || cond_varies
                            || self.divergent_return
                            || self.divergent_loop_exit;
                        let _ = self.check_block(body, iter_div);

                        let mut next_wg = header_wg.clone();
                        next_wg.extend(
                            self.wg_varying
                                .iter()
                                .copied()
                                .filter(|&id| id < loop_entry_var_id),
                        );
                        for cwg in &self.continue_wgs {
                            next_wg.extend(cwg.iter().copied().filter(|&id| id < loop_entry_var_id));
                        }
                        let next_ret = header_ret || self.divergent_return;
                        let next_lexit = header_lexit || self.divergent_loop_exit;
                        let next_loop_div = iter_div || next_ret || next_lexit;

                        if next_wg == header_wg
                            && next_ret == header_ret
                            && next_lexit == header_lexit
                            && next_loop_div == header_loop_div
                        {
                            all_breaks = self.break_wgs.clone();
                            converged = true;
                            break;
                        }
                        header_wg = next_wg;
                        header_ret = next_ret;
                        header_lexit = next_lexit;
                        header_loop_div = next_loop_div;
                    }

                    if !converged {
                        self.mark_barrier_unproved(format!(
                            "loop uniformity fixed point at line {} did not converge",
                            span.line
                        ));
                        // Fail-closed: any barrier inside a non-converged loop cannot be confirmed uniform.
                        header_loop_div = true;
                        for &id in &mutated {
                            header_wg.insert(id);
                        }
                    }

                    // Final pass at fixed point to emit diagnostics & collect write sites.
                    self.emit_diags = saved_emit;
                    self.env = loop_env.clone();
                    self.next_var_id = loop_entry_var_id;
                    self.wg_varying = header_wg.clone();
                    self.sym_store = base_sym.clone();
                    self.divergent_return = header_ret;
                    self.divergent_loop_exit = header_lexit;
                    self.barrier_epoch = saved_epoch;
                    self.continue_wgs.clear();
                    self.break_wgs.clear();
                    if saved_emit {
                        let loop_start_epoch = self.barrier_epoch;
                        let w_start = self.shared_writes.len();
                        let r_start = self.shared_reads.len();
                        let _ = self.check_expr(cond, header_loop_div);
                        let _ = self.check_block(body, header_loop_div);
                        let loop_end_epoch = self.barrier_epoch;
                        if loop_end_epoch > loop_start_epoch {
                            let lw = self.shared_writes[w_start..].to_vec();
                            let lr = self.shared_reads[r_start..].to_vec();
                            self.check_shared_epoch_pair_conflicts(
                                &lw,
                                &lr,
                                loop_start_epoch,
                                loop_end_epoch,
                                true,
                            );
                        }
                        all_breaks = self.break_wgs.clone();
                    }

                    self.loop_depth -= 1;
                    let mut post_wg = header_wg;
                    post_wg.extend(condition_exit_wg.into_iter().filter(|id| *id < loop_entry_var_id));
                    post_wg.extend(
                        self.wg_varying
                            .iter()
                            .copied()
                            .filter(|&id| id < loop_entry_var_id),
                    );
                    for bwg in &all_breaks {
                        post_wg.extend(bwg.iter().copied().filter(|&id| id < loop_entry_var_id));
                    }
                    self.env = loop_env;
                    self.wg_varying = post_wg;
                    self.divergent_return = header_ret || self.divergent_return;
                    self.divergent_loop_exit = saved_lexit;
                    self.continue_wgs = saved_conts;
                    self.break_wgs = saved_breaks;
                    self.sym_store = base_sym;
                }
                Stmt::For { binding, iter, step, body, span, .. } => {
                    let (mut iter_varies, _) = self.check_expr(iter, in_divergent);
                    if let Some(se) = step {
                        let (sv, _) = self.check_expr(se, in_divergent);
                        iter_varies |= sv;
                    }
                    let outer_env = self.env.clone();
                    let for_outer_var_id = self.next_var_id;

                    let bind_names: Vec<String> = match binding {
                        ForBinding::Ident(s) => vec![s.clone()],
                        ForBinding::Tuple(vs) => vs.clone(),
                    };
                    let mut loop_env = outer_env.clone();
                    let mut bind_ids = Vec::with_capacity(bind_names.len());
                    for b in &bind_names {
                        let id = self.alloc_var_id();
                        loop_env.insert(b.clone(), id);
                        bind_ids.push(id);
                    }
                    let loop_body_start_id = self.next_var_id;

                    let mut mutated = BTreeSet::new();
                    collect_mutated_outer_var_ids_in_block(body, &loop_env, &mut mutated);
                    for &id in &mutated {
                        self.sym_store.remove(&id);
                    }
                    let base_sym = self.sym_store.clone();
                    let saved_lexit = self.divergent_loop_exit;
                    let saved_emit = self.emit_diags;
                    let saved_epoch = self.barrier_epoch;
                    let saved_conts = std::mem::take(&mut self.continue_wgs);
                    let saved_breaks = std::mem::take(&mut self.break_wgs);

                    let max_iters = mutated.len().saturating_add(16);
                    let iter_div =
                        eff_div || self.divergent_return || self.divergent_loop_exit || iter_varies;
                    let mut header_wg = self.wg_varying.clone();
                    if iter_div {
                        for &bid in &bind_ids {
                            header_wg.insert(bid);
                        }
                    }
                    let mut header_ret = self.divergent_return;
                    let mut header_lexit = false;
                    let mut header_loop_div = iter_div;
                    let mut all_breaks: Vec<BTreeSet<usize>> = Vec::new();
                    let mut converged = false;

                    self.loop_depth += 1;
                    self.emit_diags = false;
                    for _ in 0..max_iters {
                        self.env = loop_env.clone();
                        self.next_var_id = loop_body_start_id;
                        self.wg_varying = header_wg.clone();
                        self.sym_store = base_sym.clone();
                        self.divergent_return = header_ret;
                        self.divergent_loop_exit = header_lexit;
                        self.barrier_epoch = saved_epoch;
                        self.continue_wgs.clear();
                        self.break_wgs.clear();

                        let _ = self.check_block(body, header_loop_div);

                        let mut next_wg = header_wg.clone();
                        next_wg.extend(
                            self.wg_varying
                                .iter()
                                .copied()
                                .filter(|&id| id < loop_body_start_id),
                        );
                        for cwg in &self.continue_wgs {
                            next_wg.extend(cwg.iter().copied().filter(|&id| id < loop_body_start_id));
                        }
                        let next_ret = header_ret || self.divergent_return;
                        let next_lexit = header_lexit || self.divergent_loop_exit;
                        let next_loop_div = header_loop_div || next_ret || next_lexit;
                        if next_loop_div {
                            for &bid in &bind_ids {
                                next_wg.insert(bid);
                            }
                        }

                        if next_wg == header_wg
                            && next_ret == header_ret
                            && next_lexit == header_lexit
                            && next_loop_div == header_loop_div
                        {
                            all_breaks = self.break_wgs.clone();
                            converged = true;
                            break;
                        }
                        header_wg = next_wg;
                        header_ret = next_ret;
                        header_lexit = next_lexit;
                        header_loop_div = next_loop_div;
                    }

                    if !converged {
                        self.mark_barrier_unproved(format!(
                            "`for` loop uniformity fixed point at line {} did not converge",
                            span.line
                        ));
                        header_loop_div = true;
                        for &id in &mutated {
                            header_wg.insert(id);
                        }
                    }

                    self.emit_diags = saved_emit;
                    self.env = loop_env.clone();
                    self.next_var_id = loop_body_start_id;
                    self.wg_varying = header_wg.clone();
                    self.sym_store = base_sym.clone();
                    self.divergent_return = header_ret;
                    self.divergent_loop_exit = header_lexit;
                    self.barrier_epoch = saved_epoch;
                    self.continue_wgs.clear();
                    self.break_wgs.clear();
                    if saved_emit {
                        let loop_start_epoch = self.barrier_epoch;
                        let w_start = self.shared_writes.len();
                        let r_start = self.shared_reads.len();
                        let _ = self.check_block(body, header_loop_div);
                        let loop_end_epoch = self.barrier_epoch;
                        if loop_end_epoch > loop_start_epoch {
                            let lw = self.shared_writes[w_start..].to_vec();
                            let lr = self.shared_reads[r_start..].to_vec();
                            self.check_shared_epoch_pair_conflicts(
                                &lw,
                                &lr,
                                loop_start_epoch,
                                loop_end_epoch,
                                true,
                            );
                        }
                        all_breaks = self.break_wgs.clone();
                    }

                    self.loop_depth -= 1;
                    let mut post_wg: BTreeSet<usize> = header_wg
                        .into_iter()
                        .filter(|&id| id < for_outer_var_id)
                        .collect();
                    post_wg.extend(
                        self.wg_varying
                            .iter()
                            .copied()
                            .filter(|&id| id < for_outer_var_id),
                    );
                    for bwg in &all_breaks {
                        post_wg.extend(bwg.iter().copied().filter(|&id| id < for_outer_var_id));
                    }
                    self.env = outer_env;
                    self.wg_varying = post_wg;
                    self.divergent_return = header_ret || self.divergent_return;
                    self.divergent_loop_exit = saved_lexit;
                    self.continue_wgs = saved_conts;
                    self.break_wgs = saved_breaks;
                    self.sym_store = base_sym;
                    self.prune_locals_from(for_outer_var_id);
                }
                Stmt::Assert { cond, .. } => {
                    let _ = self.check_expr(cond, in_divergent);
                }
                Stmt::Phase { body, .. } => {
                    let _ = self.check_block(body, in_divergent);
                }
                Stmt::Defer { body, span } => {
                    self.mark_barrier_unproved(format!(
                        "`defer` in `@gpu.kernel` at line {} is not analyzed for barrier uniformity",
                        span.line
                    ));
                    let _ = self.check_block(body, in_divergent);
                }
                Stmt::Ghost { .. } => {}
                Stmt::Expr { expr, .. } => {
                    let _ = self.check_expr(expr, in_divergent);
                }
            }
        }
        let tail_res = if let Some(tail) = &blk.tail {
            self.check_expr(tail, in_divergent)
        } else {
            (
                false,
                SymIdx::Opaque {
                    has_global: false,
                    has_local: false,
                },
            )
        };

        // Restore enclosing lexical bindings and prune block-local `VarId`s so inner `let`
        // shadowing can never overwrite or erase outer variables' thread dependence.
        self.env = saved_env;
        self.prune_locals_from(entry_var_id);
        tail_res
    }

    pub(crate) fn check_cross_site_conflicts(&mut self) {
        let sites = self.write_sites.clone();
        for i in 0..sites.len() {
            for j in (i + 1)..sites.len() {
                if sites[i].buf_name != sites[j].buf_name {
                    continue;
                }
                if sites[i].span == sites[j].span {
                    continue;
                }
                let (base_a, off_a) = split_base_const_offset(&sites[i].index);
                let (base_b, off_b) = split_base_const_offset(&sites[j].index);
                if base_a == base_b && off_a != off_b && is_unit_stride_global_base(&base_a) {
                    let diff = off_b.wrapping_sub(off_a);
                    self.push_write_diag(
                        sites[j].span,
                        format!(
                            "potential cross-site GPU data race in `@gpu.kernel` `{}`: output buffer `{}` written at overlapping unit-stride indices (offset delta {})",
                            self.fn_name, sites[j].buf_name, diff
                        ),
                        vec![
                            format!(
                                "conflicts with earlier write to `{}` at line {}: thread `t` writing at offset {} collides with thread `t + ({})` writing at offset {}",
                                sites[i].buf_name, sites[i].span.line, off_b, diff, off_a
                            ),
                        ],
                    );
                } else if sites[i].index != sites[j].index
                    && (matches!(
                        base_a,
                        SymIdx::Coord(GpuCoord::GlobalX | GpuCoord::GlobalY | GpuCoord::GlobalZ)
                    ) || matches!(
                        base_b,
                        SymIdx::Coord(GpuCoord::GlobalX | GpuCoord::GlobalY | GpuCoord::GlobalZ)
                    ))
                {
                    self.push_write_diag(
                        sites[j].span,
                        format!(
                            "potential cross-site GPU data race in `@gpu.kernel` `{}`: output buffer `{}` written at distinct index expressions where one covers unit-stride global thread coordinates",
                            self.fn_name, sites[j].buf_name
                        ),
                        vec![
                            format!(
                                "conflicts with earlier write to `{}` at line {}: distinct write sites can alias the same element across threads",
                                sites[i].buf_name, sites[i].span.line
                            ),
                        ],
                    );
                }
            }
        }
    }
}

/// Statically checks `@gpu.kernel` safety properties with separate barrier and write reporting:
/// 1. `E0842`: Workgroup barrier uniformity (`gpu_barrier()` must be reached uniformly by all
///    threads in a workgroup, covering `if`/`else if`, `match`, nested expressions, loops, and
///    divergent early exits).
/// 2. `E0843`: Fail-closed pre-check rejecting known non-injective / colliding `inout` buffer
///    writes (thread-invariant indices, constant reassignment, workgroup-local-only indices,
///    collapsing `%`/`/`/`&`/`>>` projections, and overlapping unit-stride multi-site writes).
///    NOTE: Passing `E0843` pre-checks does NOT emit a formal disjoint-write race-freedom proof;
///    kernels with explicit grid dimensions additionally use pairwise SMT checks.
pub fn verify_gpu_kernel_safety(f: &FnDecl) -> (Vec<Diagnostic>, Vec<ProofRecord>) {
    let mut env = BTreeMap::new();
    let mut sym_store = BTreeMap::new();
    let mut inout_buffer_ids = BTreeSet::new();
    let mut next_var_id = 0usize;
    for p in &f.params {
        let id = next_var_id;
        next_var_id += 1;
        env.insert(p.name.clone(), id);
        sym_store.insert(id, SymIdx::Var(id, p.name.clone()));
        if p.is_inout
            && matches!(&p.ty, TypeExpr::Named { name, .. } if name == "List" || name == "Bytes")
        {
            inout_buffer_ids.insert(id);
        }
    }

    let mut st = KernelCheckState {
        fn_name: &f.name,
        wg_dims: extract_kernel_workgroup_dims(f),
        inout_buffer_ids,
        shared_buffer_ids: BTreeSet::new(),
        shared_buf_names: BTreeMap::new(),
        has_shared_memory: false,
        shared_passed_to_helper: false,
        env,
        next_var_id,
        wg_varying: BTreeSet::new(),
        sym_store,
        loop_depth: 0,
        barrier_epoch: 0,
        next_if_id: 0,
        branch_path: Vec::new(),
        single_thread_guard: false,
        lane_leader_guard: false,
        upper_bounds: Vec::new(),
        divergent_return: false,
        divergent_loop_exit: false,
        emit_diags: true,
        continue_wgs: Vec::new(),
        break_wgs: Vec::new(),
        barrier_unproved_reasons: Vec::new(),
        barrier_diags: Vec::new(),
        kernel_diags: Vec::new(),
        shared_diags: Vec::new(),
        write_sites: Vec::new(),
        shared_writes: Vec::new(),
        shared_reads: Vec::new(),
        seen_diags: BTreeSet::new(),
    };
    st.check_block(&f.body, false);
    st.check_cross_site_conflicts();
    st.check_shared_memory_epoch_races();

    let mut proofs = Vec::new();
    if st.barrier_diags.is_empty() && st.barrier_unproved_reasons.is_empty() {
        proofs.push(ProofRecord::new(
            format!(
                "@gpu.kernel barrier-uniformity check for `{}` (E0842: workgroup-uniform barriers)",
                f.name
            ),
            ProofTier::L0Fast,
            f.span,
            crate::ObligationKind::Safety,
            crate::ObligationCategory::OtherSafety,
            f.name.clone(),
            0,
        ));
    }
    if st.has_shared_memory
        && !st.shared_passed_to_helper
        && st.shared_diags.is_empty()
        && st.barrier_diags.is_empty()
        && st.barrier_unproved_reasons.is_empty()
    {
        proofs.push(ProofRecord::new(
            format!(
                "@gpu.kernel intra-workgroup shared-memory race-freedom proved for `{}` (E0845: injective/guarded writes & barrier-separated epochs)",
                f.name
            ),
            ProofTier::L0Fast,
            f.span,
            crate::ObligationKind::Safety,
            crate::ObligationCategory::OtherSafety,
            f.name.clone(),
            1,
        ));
    }

    let mut diags = st.barrier_diags;
    diags.extend(st.kernel_diags);
    if let Some(result) = crate::gpu_writes::verify(f) {
        diags.retain(|d| d.code != "E0843");
        match result {
            Ok(record) if diags.is_empty() && st.shared_diags.is_empty() => proofs.push(record),
            Ok(_) => {}
            Err(diag) => diags.push(diag),
        }
    }
    diags.extend(st.shared_diags);
    (diags, proofs)
}
