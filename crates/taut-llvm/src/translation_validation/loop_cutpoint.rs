use super::llvm_eval::{
    LlvmMemState, RET_FLAG_PTRTOINT, RET_FLAG_UNNAMED_ADDR, TvLlvmFn, canon_llvm_local_sym,
    check_ptrtoint_icmp, check_unnamed_addr_binop, check_unnamed_addr_cast,
    check_unnamed_addr_icmp, eval_llvm_agg_load, eval_llvm_agg_store, eval_llvm_block_with_assumes,
    eval_llvm_extractvalue, eval_llvm_gep, eval_llvm_insertvalue, eval_llvm_ptrtoint, eval_llvm_select, eval_llvm_slot_set_stmt,
    eval_llvm_value_expr, extract_llvm_ptr_operand, is_llvm_overflow_trap_block,
    is_llvm_preempt_poll_rhs, parse_llvm_bv64_bits, parse_llvm_direct_call, parse_llvm_operand,
    record_llvm_cast_flag_definedness, record_llvm_div_rem_definedness,
    record_llvm_icmp_samesign_definedness, scan_llvm_token, split_llvm_assignment,
    split_top_level_commas, strip_llvm_metadata, try_eval_llvm_intrinsic,
    try_eval_llvm_overflow_op_with_flag, try_match_canonical_preempt_poll,
};
use super::mir_eval::TvMirCtx;
use super::*;
use std::collections::BTreeSet;

// 4B. Unbounded Loop Inductive Cutpoint Equivalence (`∀ args, state : BV64`)
// =================================================================================================
//
// Proves bit-for-bit `QF_BV` equivalence across ALL `2^64` trip counts for single-loop functions
// (`while cond { body }`) by induction on the iteration count `t >= 0`:
//   1. Base entry:     pre-header state entering header `H` matches (`mir_init[k] == llvm_init[k]`).
//   2. Guard parity:   for arbitrary state `s`, `(mir_cond(s) != 0) <=> (llvm_cond(s) != 0)`.
//   3. Inductive step: under `mir_cond(s) != 0`, 1-step body `mir_next[k](s) == llvm_next[k](s)`.
//   4. Post-loop exit: under `mir_cond(s) == 0`, post-loop return `mir_exit(s) == llvm_exit(s)`.

fn llvm_alloca_to_var_name(alloca_reg: &str) -> Option<String> {
    let rest = alloca_reg.strip_prefix("%v_")?;
    let (var, suffix) = rest.rsplit_once('_')?;
    if !var.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
        Some(var.to_string())
    } else {
        None
    }
}

use super::loop_cutpoint_mir::{MirSegOut, eval_mir_header_cond, eval_mir_until};

pub(super) struct LlvmSegOut {
    pub(super) did_break: BvExpr,
    pub(super) loop_mem: Option<Box<LlvmMemState>>,
    pub(super) break_mem: Option<Box<LlvmMemState>>,
    pub(super) ret: Option<BvExpr>,
    pub(super) header_branch: Option<(BvExpr, String, String)>,
    pub(super) trap: BvExpr,
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn eval_llvm_segment_block_for_test(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label_init: &str,
    stop_label: Option<&str>,
    break_label: Option<&str>,
    regs: BTreeMap<String, BvExpr>,
    mem: Box<LlvmMemState>,
    assume_checks: &mut Vec<BvExpr>,
) -> Result<LlvmSegOut, String> {
    eval_llvm_segment_block(
        llvm_fns,
        blocks,
        label_init,
        stop_label,
        break_label,
        regs,
        BTreeMap::new(),
        mem,
        BvExpr::Const(1),
        assume_checks,
        0,
    )
}

fn merge_opt_llvm_mem(
    cond_bv: &BvExpr,
    mt: Option<Box<LlvmMemState>>,
    me: Option<Box<LlvmMemState>>,
) -> Result<Option<Box<LlvmMemState>>, String> {
    match (mt, me) {
        (Some(t), Some(e)) => Ok(Some(LlvmMemState::merge_branch_memories(
            cond_bv, &t, &e, true,
        )?)),
        (Some(t), None) => Ok(Some(t)),
        (None, Some(e)) => Ok(Some(e)),
        (None, None) => Ok(None),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_llvm_segment_block(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label_init: &str,
    stop_label: Option<&str>,
    break_label: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut ov_flags: BTreeMap<String, BvExpr>,
    mut mem: Box<LlvmMemState>,
    mut path_cond: BvExpr,
    assume_checks: &mut Vec<BvExpr>,
    mut depth: usize,
) -> Result<LlvmSegOut, String> {
    let mut cur_label = label_init.to_string();
    let mut cur_trap = BvExpr::Const(0);
    'cfg: loop {
    let label = cur_label.as_str();
    if depth > 256 {
        return Err("LLVM cutpoint segment exceeded depth".into());
    }
    if stop_label == Some(label) {
        return Ok(LlvmSegOut {
            did_break: BvExpr::Const(0),
            loop_mem: Some(mem),
            break_mem: None,
            ret: None,
            header_branch: None,
            trap: cur_trap,
        });
    }
    if break_label == Some(label) {
        return Ok(LlvmSegOut {
            did_break: BvExpr::Const(1),
            loop_mem: None,
            break_mem: Some(mem),
            ret: None,
            header_branch: None,
            trap: cur_trap,
        });
    }
    let lines = blocks
        .get(label)
        .ok_or_else(|| format!("missing LLVM block `%{}`", label))?;
    let mut idx = 0usize;
    while idx < lines.len() {
        let raw_line = &lines[idx];
        idx += 1;
        let line = strip_llvm_metadata(raw_line);
        let line_no_tail = line
            .strip_prefix("tail ")
            .or_else(|| line.strip_prefix("musttail "))
            .unwrap_or(line);
        if line_no_tail.starts_with("call void @llvm.assume(") {
            // NEVER ignore `@llvm.assume` in cutpoint segments! Record `(path_cond => cond != 0)`
            // as an explicit SMT proof obligation and fail closed if malformed.
            let Some((_, cargs, _)) = parse_llvm_direct_call(line_no_tail, &regs, &mut mem)? else {
                return Err(format!("{}malformed @llvm.assume in cutpoint: `{}`", TV_HARD_FAIL_PREFIX, line));
            };
            if cargs.len() != 1 {
                return Err(format!("{}unexpected @llvm.assume arity in cutpoint: `{}`", TV_HARD_FAIL_PREFIX, line));
            }
            let obligation = BvExpr::Ite(
                Box::new(path_cond.clone()),
                Box::new(BvExpr::Cmp(
                    "ne",
                    Box::new(cargs[0].clone()),
                    Box::new(BvExpr::Const(0)),
                )),
                Box::new(BvExpr::Const(1)),
            )
            .simplify();
            if obligation != BvExpr::Const(1) && !assume_checks.contains(&obligation) {
                assume_checks.push(obligation);
            }
            continue;
        }
        if line.is_empty()
            || line.starts_with(';')
            || line_no_tail.starts_with("call void @llvm.dbg.")
            || line_no_tail.starts_with("call void @llvm.lifetime.")
            || line_no_tail.starts_with("call void @taut_trace_push(")
            || line_no_tail.starts_with("call void @taut_trace_pop(")
            || line_no_tail.starts_with("call void @__tn_rc_inc(")
            || line_no_tail.starts_with("call void @__tn_rc_dec(")
            || line_no_tail.starts_with("call void @taut_rc_inc(")
            || line_no_tail.starts_with("call void @taut_rc_dec(")
            || line_no_tail.starts_with("call void @taut_rc_free_obj(")
            || line_no_tail.starts_with("call void @__tn_rc_set_rc_mask(")
        {
            continue;
        }
        if line_no_tail.starts_with("call void @taut_rt_overflow_trap(")
            || line_no_tail.starts_with("call void @taut_rt_assert_fail(")
            || line_no_tail.starts_with("call void @llvm.trap(")
        {
            let is_exit_seg = stop_label.is_none() && break_label.is_none();
            return Ok(LlvmSegOut {
                did_break: BvExpr::Const(0),
                loop_mem: if stop_label.is_some() && stop_label != Some("__HEADER_COND__") {
                    Some(mem)
                } else {
                    None
                },
                break_mem: None,
                ret: if is_exit_seg { Some(BvExpr::Const(0)) } else { None },
                header_branch: None,
                trap: BvExpr::Const(1),
            });
        }
        if line == "unreachable" {
            // Bare LLVM `unreachable` is Undefined Behavior, never a deterministic trap!
            let no_ub = BvExpr::BoolNot(Box::new(path_cond.clone())).simplify();
            if no_ub != BvExpr::Const(1) && !assume_checks.contains(&no_ub) {
                assume_checks.push(no_ub);
            }
            let is_exit_seg = stop_label.is_none() && break_label.is_none();
            return Ok(LlvmSegOut {
                did_break: BvExpr::Const(0),
                loop_mem: if stop_label.is_some() && stop_label != Some("__HEADER_COND__") {
                    Some(mem)
                } else {
                    None
                },
                break_mem: None,
                ret: if is_exit_seg { Some(BvExpr::Const(0)) } else { None },
                header_branch: None,
                trap: cur_trap,
            });
        }
        if line.starts_with("call void @__tn_slot_set_prim(")
            || line.starts_with("call void @__tn_slot_set(")
            || line.starts_with("call void @__tn_slot_set_rc(")
            || line.starts_with("call void @__tn_list_set_prim_unchecked(")
            || line.starts_with("call void @__tn_list_set_prim_nonnull(")
            || line.starts_with("call void @__tn_list_set_prim(")
        {
            if eval_llvm_slot_set_stmt(line, &regs, &mut mem)? {
                continue;
            }
        }
        if line.starts_with("ret ") {
            let rest = line.strip_prefix("ret ").unwrap().trim();
            let (r, ret_unnamed, ret_p2i) = if rest == "void" {
                (BvExpr::Const(0), false, false)
            } else if let Some((_, after_ty)) = scan_llvm_token(rest)
                && !after_ty.trim().is_empty()
            {
                let (rv, unt) = eval_llvm_value_expr(after_ty, &regs, &mut mem)?;
                let p2i = mem.is_operand_ptrtoint(after_ty.trim(), &rv);
                (rv, unt, p2i)
            } else {
                return Err(format!("malformed ret `{}`", line));
            };
            if stop_label.is_some() || break_label.is_some() {
                return Err("early ret in LLVM cutpoint segment".into());
            }
            let r_simp = r.simplify();
            if ret_unnamed || mem.expr_mentions_unnamed_addr(&r_simp) {
                return Err(format!(
                    "{}returning raw address of `unnamed_addr` global is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX
                ));
            }
            if ret_p2i || mem.expr_mentions_ptrtoint_addr(&r_simp) {
                return Err(format!(
                    "{}returning synthetic `ptrtoint` handle/address escapes abstract address domain (fail closed)",
                    TV_HARD_FAIL_PREFIX
                ));
            }
            return Ok(LlvmSegOut {
                did_break: BvExpr::Const(0),
                loop_mem: Some(mem),
                break_mem: None,
                ret: Some(r_simp),
                header_branch: None,
                trap: cur_trap,
            });
        }
        if let Some(rest) = line.strip_prefix("br label %") {
            let target = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
            if stop_label == Some(target) {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(0),
                    loop_mem: Some(mem),
                    break_mem: None,
                    ret: None,
                    header_branch: None,
                    trap: cur_trap,
                });
            }
            if break_label == Some(target) {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(1),
                    loop_mem: None,
                    break_mem: Some(mem),
                    ret: None,
                    header_branch: None,
                    trap: cur_trap,
                });
            }
            cur_label = target.to_string();
            depth += 1;
            continue 'cfg;
        }
        if let Some(rest) = line.strip_prefix("br i1 ") {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err(format!("malformed br i1 `{}`", line));
            }
            let cond_bv = parse_llvm_operand(parts[0], &regs)?.simplify();
            if mem.is_operand_unnamed_addr(parts[0], &cond_bv) {
                return Err(format!(
                    "{}branching (`br i1`) on `unnamed_addr` global address `{}` is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX, parts[0]
                ));
            }
            let t_lbl = parts[1].strip_prefix("label %").ok_or("bad then label")?.to_string();
            let e_lbl = parts[2].strip_prefix("label %").ok_or("bad else label")?.to_string();
            let t_is_trap = is_llvm_overflow_trap_block(blocks, &t_lbl);
            let e_is_trap = is_llvm_overflow_trap_block(blocks, &e_lbl);
            if t_is_trap && e_is_trap {
                let is_exit_seg = stop_label.is_none() && break_label.is_none();
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(0),
                    loop_mem: if stop_label.is_some() && stop_label != Some("__HEADER_COND__") {
                        Some(mem)
                    } else {
                        None
                    },
                    break_mem: None,
                    ret: if is_exit_seg { Some(BvExpr::Const(0)) } else { None },
                    header_branch: None,
                    trap: BvExpr::Const(1),
                });
            }
            if t_is_trap && !e_is_trap {
                let trap_if_taken =
                    BvExpr::Cmp("ne", Box::new(cond_bv.clone()), Box::new(BvExpr::Const(0)))
                        .simplify_shallow();
                cur_trap = bv_or_bool(cur_trap, trap_if_taken);
                path_cond = bv_and_bool(path_cond, BvExpr::BoolNot(Box::new(cond_bv)).simplify_shallow());
                cur_label = e_lbl;
                depth += 1;
                continue 'cfg;
            }
            if e_is_trap && !t_is_trap {
                let trap_if_false = BvExpr::BoolNot(Box::new(cond_bv.clone())).simplify_shallow();
                cur_trap = bv_or_bool(cur_trap, trap_if_false);
                path_cond = bv_and_bool(
                    path_cond,
                    BvExpr::Cmp("ne", Box::new(cond_bv), Box::new(BvExpr::Const(0))).simplify_shallow(),
                );
                cur_label = t_lbl;
                depth += 1;
                continue 'cfg;
            }
            if stop_label == Some("__HEADER_COND__") {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(0),
                    loop_mem: Some(mem),
                    break_mem: None,
                    ret: None,
                    header_branch: Some((cond_bv, t_lbl, e_lbl)),
                    trap: cur_trap,
                });
            }
            if let BvExpr::Const(cv) = cond_bv {
                let tgt = if cv != 0 { t_lbl } else { e_lbl };
                if stop_label == Some(tgt.as_str()) {
                    return Ok(LlvmSegOut {
                        did_break: BvExpr::Const(0),
                        loop_mem: Some(mem),
                        break_mem: None,
                        ret: None,
                        header_branch: None,
                        trap: cur_trap,
                    });
                }
                if break_label == Some(tgt.as_str()) {
                    return Ok(LlvmSegOut {
                        did_break: BvExpr::Const(1),
                        loop_mem: None,
                        break_mem: Some(mem),
                        ret: None,
                        header_branch: None,
                        trap: cur_trap,
                    });
                }
                cur_label = tgt;
                depth += 1;
                continue 'cfg;
            }
            let then_path = bv_and_bool(path_cond.clone(), cond_bv.clone());
            let else_path = bv_and_bool(path_cond, BvExpr::BoolNot(Box::new(cond_bv.clone())));
            let mut else_mem = mem.clone();
            let ot = eval_llvm_segment_block(
                llvm_fns,
                blocks,
                &t_lbl,
                stop_label,
                break_label,
                regs.clone(),
                ov_flags.clone(),
                mem,
                then_path,
                assume_checks,
                depth + 1,
            )?;
            // Advance monotonic aggregate/pointer ID counters in `else_mem` past `ot` so sibling
            // branches NEVER allocate colliding `agg_id`s or `ptr_id`s!
            if let Some(ref lm) = ot.loop_mem {
                else_mem.sync_sibling_alloc_state_from(lm);
            }
            if let Some(ref bm) = ot.break_mem {
                else_mem.sync_sibling_alloc_state_from(bm);
            }
            let oe = eval_llvm_segment_block(
                llvm_fns,
                blocks,
                &e_lbl,
                stop_label,
                break_label,
                regs,
                ov_flags,
                else_mem,
                else_path,
                assume_checks,
                depth + 1,
            )?;
            let did_break = if ot.did_break == oe.did_break {
                ot.did_break
            } else {
                BvExpr::Ite(
                    Box::new(cond_bv.clone()),
                    Box::new(ot.did_break),
                    Box::new(oe.did_break),
                )
                .simplify()
            };
            let loop_mem = merge_opt_llvm_mem(&cond_bv, ot.loop_mem, oe.loop_mem)?;
            let break_mem = merge_opt_llvm_mem(&cond_bv, ot.break_mem, oe.break_mem)?;
            let branch_trap = if ot.trap == oe.trap {
                ot.trap
            } else {
                BvExpr::Ite(Box::new(cond_bv.clone()), Box::new(ot.trap), Box::new(oe.trap))
                    .simplify_shallow()
            };
            let ret = match (ot.ret, oe.ret) {
                (Some(a), Some(b)) => Some(BvExpr::Ite(Box::new(cond_bv), Box::new(a), Box::new(b)).simplify()),
                (None, None) => None,
                _ => return Err("mismatched ret/continue in LLVM cutpoint branch".into()),
            };
            return Ok(LlvmSegOut {
                did_break,
                loop_mem,
                break_mem,
                ret,
                header_branch: None,
                trap: bv_or_bool(cur_trap, branch_trap),
            });
        }
        if let Some(rest) = line.strip_prefix("store ") {
            if eval_llvm_agg_store(rest, line, &mut mem)? {
                continue;
            }
            let parts = split_top_level_commas(rest);
            if parts.len() >= 2 {
                let (_, after_ty) =
                    scan_llvm_token(parts[0]).ok_or_else(|| format!("malformed store val: `{}`", line))?;
                let ptr_tok = extract_llvm_ptr_operand(parts[1], line)?;
                let (v, tainted) = eval_llvm_value_expr(after_ty, &regs, &mut mem)?;
                let val_flags = (if tainted { RET_FLAG_UNNAMED_ADDR } else { 0 })
                    | (if mem.is_operand_ptrtoint(after_ty.trim(), &v) { RET_FLAG_PTRTOINT } else { 0 });
                let (base, off) = mem.resolve_ptr(ptr_tok);
                mem.write_scalar_slot(&base, off, v.simplify(), val_flags);
                continue;
            }
        }
        if let Some((lhs, rhs)) = split_llvm_assignment(line) {
            let dst = canon_llvm_local_sym(lhs);
            let rhs = rhs.trim();
            if let Some(ov_res) = try_eval_llvm_overflow_op_with_flag(rhs, &regs, &ov_flags, &mem) {
                let (val, flag_opt, val_tainted) = ov_res?;
                if let Some(fv) = flag_opt {
                    let aid = mem.alloc_agg_id();
                    mem.agg_fields.insert((aid, 0), val.clone());
                    if val_tainted {
                        mem.unnamed_addr_agg_fields.insert((aid, 0));
                    }
                    mem.agg_fields.insert((aid, 1), fv.clone());
                    mem.agg_handles.insert(dst.clone(), BvExpr::Const(aid));
                    ov_flags.insert(dst.clone(), fv);
                } else {
                    ov_flags.remove(&dst);
                    mem.agg_handles.remove(&dst);
                }
                mem.set_reg_unnamed_addr(&dst, val_tainted);
                regs.insert(dst, val);
                continue;
            }
            let prev_dst_tainted = mem.unnamed_addr_regs.contains(&dst);
            let prev_dst_p2i = mem.ptrtoint_regs.contains(&dst);
            ov_flags.remove(&dst);
            mem.agg_handles.remove(&dst);
            mem.set_reg_taints(&dst, false, false);
            if rhs.starts_with("alloca ") {
                mem.ptr_map.insert(dst.clone(), (dst.clone(), 0));
                mem.slots.entry(dst).or_insert(BvExpr::Const(0));
                continue;
            }
            if rhs.starts_with("getelementptr") {
                let loc = eval_llvm_gep(rhs, &mem, &regs)?;
                mem.ptr_map.insert(dst, loc);
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("ptrtoint ") {
                if let Some((v, tainted)) = eval_llvm_ptrtoint(rest, &mut mem)? {
                    mem.set_reg_taints(&dst, tainted, true);
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("inttoptr ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let BvExpr::Const(hid) = parse_llvm_operand(toks[1], &regs)?.simplify()
                        && let Some(loc) = mem.resolve_handle_backing(hid)
                    {
                        mem.ptr_map.insert(dst, loc);
                        continue;
                    }
                    return Err(format!("unresolved inttoptr handle in cutpoint `{}`", line));
                }
            }
            if let Some((sym, cargs, arg_taints)) = parse_llvm_direct_call(rhs, &regs, &mut mem)? {
                if sym == "taut_rc_alloc" && cargs.len() >= 2 {
                    if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
                        let lu = (*nfields).max(0);
                        let cap = lu.max(1);
                        let (base, hid) = mem.alloc_synthetic_heap_base("enum");
                        mem.enum_tags.insert(hid, *tag);
                        mem.list_lens.insert(hid, lu);
                        mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(*tag));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(lu));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                        for fi in 0..cap.min(64) {
                            mem.slots.insert(LlvmMemState::slot_key(&base, 5 + fi), BvExpr::Const(0));
                            mem.enum_slots.insert((hid, fi), BvExpr::Const(0));
                        }
                        regs.insert(dst, BvExpr::Const(hid));
                        continue;
                    }
                }
                if matches!(sym.as_str(), "__tn_rc_ensure_unique" | "taut_rc_ensure_unique")
                    && cargs.len() == 1
                {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        let (base, new_hid) = mem.alloc_synthetic_heap_base("cow");
                        let tg_val = mem.enum_tags.get(old_hid).copied().unwrap_or(0);
                        let ll_val = mem.list_lens.get(old_hid).copied().unwrap_or(0);
                        let old_cap = mem
                            .ptr_handles
                            .get(old_hid)
                            .and_then(|(ob, oo)| mem.slots.get(&LlvmMemState::slot_key(ob, oo + 3)))
                            .and_then(|v| match v {
                                BvExpr::Const(c) => Some(*c),
                                _ => None,
                            })
                            .unwrap_or_else(|| ll_val.max(1))
                            .max(1);
                        mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(tg_val));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(ll_val));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(old_cap));
                        mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                        if let Some(&tg) = mem.enum_tags.get(old_hid) {
                            mem.enum_tags.insert(new_hid, tg);
                        }
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            mem.list_lens.insert(new_hid, ll);
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    let sk = LlvmMemState::slot_key(&base, 5 + idx_i);
                                    mem.slots.insert(sk.clone(), v.clone());
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                    if mem.unnamed_addr_enum_slots.contains(&(*old_hid, idx_i)) {
                                        mem.unnamed_addr_slots.insert(sk);
                                        mem.unnamed_addr_enum_slots.insert((new_hid, idx_i));
                                    }
                                }
                            }
                        }
                        regs.insert(dst, BvExpr::Const(new_hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_len" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(hid) {
                            regs.insert(dst, BvExpr::Const(ll));
                            continue;
                        }
                    }
                }
                if sym == "__tn_list_push" && cargs.len() == 2 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            let (base, new_hid) = mem.alloc_synthetic_heap_base("listpush");
                            if let Some(&tg) = mem.enum_tags.get(old_hid) {
                                mem.enum_tags.insert(new_hid, tg);
                            }
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    let sk = LlvmMemState::slot_key(&base, 5 + idx_i);
                                    mem.slots.insert(sk.clone(), v.clone());
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                    if mem.unnamed_addr_enum_slots.contains(&(*old_hid, idx_i)) {
                                        mem.unnamed_addr_slots.insert(sk);
                                        mem.unnamed_addr_enum_slots.insert((new_hid, idx_i));
                                    }
                                }
                            }
                            let new_sk = LlvmMemState::slot_key(&base, 5 + ll);
                            mem.slots.insert(new_sk.clone(), cargs[1].clone());
                            mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
                            let f1 = arg_taints.get(1).copied().unwrap_or(0);
                            if (f1 & RET_FLAG_UNNAMED_ADDR) != 0 {
                                mem.unnamed_addr_slots.insert(new_sk.clone());
                                mem.unnamed_addr_enum_slots.insert((new_hid, ll));
                            }
                            if (f1 & RET_FLAG_PTRTOINT) != 0 {
                                mem.ptrtoint_slots.insert(new_sk);
                            }
                            mem.list_lens.insert(new_hid, ll + 1);
                            regs.insert(dst, BvExpr::Const(new_hid));
                            continue;
                        }
                    }
                }
                if matches!(
                    sym.as_str(),
                    "__tn_list_get" | "__tn_list_get_unchecked" | "__tn_list_get_nonnull"
                ) && cargs.len() == 2
                {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                                let tainted = mem.unnamed_addr_enum_slots.contains(&(*hid, *sidx))
                                    || mem.expr_mentions_unnamed_addr(&v);
                                mem.set_reg_unnamed_addr(&dst, tainted);
                                regs.insert(dst, v);
                                continue;
                            }
                        } else if let Some(&ll) = mem.list_lens.get(hid) {
                            if ll > 0 {
                                if let Some(mut acc) = mem.enum_slots.get(&(*hid, ll - 1)).cloned() {
                                    let mut any_tainted =
                                        mem.unnamed_addr_enum_slots.contains(&(*hid, ll - 1));
                                    let mut ok_all = true;
                                    for idx_i in (0..ll - 1).rev() {
                                        if let Some(sv) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                            if mem.unnamed_addr_enum_slots.contains(&(*hid, idx_i)) {
                                                any_tainted = true;
                                            }
                                            let cond = BvExpr::Cmp(
                                                "eq",
                                                Box::new(cargs[1].clone()),
                                                Box::new(BvExpr::Const(idx_i)),
                                            );
                                            acc = BvExpr::Ite(
                                                Box::new(cond),
                                                Box::new(sv),
                                                Box::new(acc),
                                            )
                                            .simplify();
                                        } else {
                                            ok_all = false;
                                            break;
                                        }
                                    }
                                    if ok_all {
                                        let tainted =
                                            any_tainted || mem.expr_mentions_unnamed_addr(&acc);
                                        mem.set_reg_unnamed_addr(&dst, tainted);
                                        regs.insert(dst, acc);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                if sym == "__tn_rc_tag" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&tag) = mem.enum_tags.get(hid) {
                            regs.insert(dst, BvExpr::Const(tag));
                            continue;
                        }
                    }
                }
                if sym == "__tn_slot_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(sidx)) = (&cargs[0], &cargs[1]) {
                        if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                            let tainted = mem.unnamed_addr_enum_slots.contains(&(*hid, *sidx))
                                || mem.expr_mentions_unnamed_addr(&v);
                            mem.set_reg_unnamed_addr(&dst, tainted);
                            regs.insert(dst, v);
                            continue;
                        }
                    }
                }
                if sym == "__tn_record_new" {
                    let (base, hid) = mem.alloc_synthetic_heap_base("heaprec");
                    let cap = cargs
                        .first()
                        .and_then(|v| match v {
                            BvExpr::Const(n) => Some((*n).max(1)),
                            _ => None,
                        })
                        .unwrap_or(1);
                    mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(0));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(0));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                    for fi in 0..cap.min(64) {
                        mem.slots.insert(LlvmMemState::slot_key(&base, 5 + fi), BvExpr::Const(0));
                        mem.enum_slots.insert((hid, fi), BvExpr::Const(0));
                    }
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
                if sym == "__tn_record_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            let sk = LlvmMemState::slot_key(&base, off + 5 + *fidx);
                            if let Some(v) = mem.slots.get(&sk).cloned() {
                                let tainted = mem.unnamed_addr_slots.contains(&sk)
                                    || mem.expr_mentions_unnamed_addr(&v);
                                mem.set_reg_unnamed_addr(&dst, tainted);
                                regs.insert(dst, v);
                                continue;
                            }
                        }
                    }
                }
                if sym == "__tn_record_set" && cargs.len() == 3 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            let vt = arg_taints.get(2).copied().unwrap_or(0);
                            mem.write_scalar_slot(&base, off + 5 + *fidx, cargs[2].clone(), vt);
                            regs.insert(dst, BvExpr::Const(0));
                            continue;
                        }
                    }
                }
                if let Some(iv_res) =
                    try_eval_llvm_intrinsic(&sym, &cargs, &path_cond, assume_checks)
                {
                    let iv = iv_res?;
                    if arg_taints.iter().any(|&f| (f & RET_FLAG_UNNAMED_ADDR) != 0)
                        || cargs.iter().any(|a| mem.expr_mentions_unnamed_addr(a))
                    {
                        return Err(format!(
                            "{}address-dependent intrinsic `@{}` on `unnamed_addr` global is unspecified in LLVM (fail closed)",
                            TV_HARD_FAIL_PREFIX, sym
                        ));
                    }
                    let p2i = arg_taints.iter().any(|&f| (f & RET_FLAG_PTRTOINT) != 0)
                        || cargs.iter().any(|a| mem.expr_mentions_ptrtoint_addr(a));
                    mem.set_reg_ptrtoint(&dst, p2i);
                    regs.insert(dst, iv);
                    continue;
                }
                if let Some(callee_fn) = llvm_fns.get(&sym) {
                    if callee_fn.params.len() == cargs.len() {
                        let mut cregs = BTreeMap::new();
                        let mut cmem = mem.clone();
                        cmem.ptr_map.clear();
                        cmem.unnamed_addr_regs.clear();
                        cmem.ptrtoint_regs.clear();
                        cmem.wide65_regs.clear();
                        cmem.invalidated_scalar_bases.clear();
                        cmem.invalidated_agg_bases.clear();
                        cmem.invalidated_enum_tags.clear();
                        cmem.invalidated_list_lens.clear();
                        for ((p, av), &flags) in callee_fn
                            .params
                            .iter()
                            .zip(cargs.into_iter())
                            .zip(arg_taints.iter())
                        {
                            if (flags & RET_FLAG_PTRTOINT) != 0 || mem.expr_mentions_ptrtoint_addr(&av) {
                                cmem.ptrtoint_regs.insert(p.clone());
                            }
                            if (flags & RET_FLAG_UNNAMED_ADDR) != 0 {
                                cmem.unnamed_addr_regs.insert(p.clone());
                            }
                            cregs.insert(p.clone(), av);
                        }
                        let mut sb = 0usize;
                        let (res, callee_trap, cmem_out, callee_ret_flags) =
                            eval_llvm_block_with_assumes(
                                llvm_fns,
                                &callee_fn.blocks,
                                &callee_fn.entry_lbl,
                                None,
                                cregs,
                                BTreeMap::new(),
                                cmem,
                                &BTreeMap::new(),
                                0,
                                1,
                                &mut sb,
                                path_cond.clone(),
                                assume_checks,
                            )?;
                        cur_trap = bv_or_bool(cur_trap, callee_trap.clone());
                        path_cond = bv_and_bool(path_cond, BvExpr::BoolNot(Box::new(callee_trap)));
                        mem.apply_callee_heap_from(&cmem_out);
                        if rhs.contains("call {") || rhs.contains("call fastcc {") {
                            mem.agg_handles.insert(dst.clone(), res.simplify());
                            regs.remove(&dst);
                        } else {
                            mem.set_reg_taints(
                                &dst,
                                (callee_ret_flags & RET_FLAG_UNNAMED_ADDR) != 0,
                                (callee_ret_flags & RET_FLAG_PTRTOINT) != 0,
                            );
                            regs.insert(dst, res.simplify());
                        }
                        continue;
                    }
                }
                return Err(format!("unsupported LLVM call `@{}` in cutpoint", sym));
            }
            if is_llvm_preempt_poll_rhs(rhs) {
                if let Some(cont_lbl) =
                    try_match_canonical_preempt_poll(blocks, label, lines, idx, &dst)
                {
                    cur_label = cont_lbl;
                    depth += 1;
                    continue 'cfg;
                }
                return Err(format!(
                    "{}non-safepoint load from mutable global `@taut_preempt_flag` cannot be folded to 0 (fail closed)",
                    TV_HARD_FAIL_PREFIX
                ));
            }
            if let Some(rest) = rhs.strip_prefix("insertvalue ") {
                if eval_llvm_insertvalue(rest, &dst, &mut regs, &mut mem)? {
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("extractvalue ") {
                if eval_llvm_extractvalue(rest, &dst, &mut regs, &mut mem)? {
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("load ") {
                if eval_llvm_agg_load(rest, line, &dst, &mut regs, &mut mem)? {
                    continue;
                }
                let parts = split_top_level_commas(rest);
                if parts.len() >= 2 {
                    let ptr_tok = extract_llvm_ptr_operand(parts[1], line)?;
                    let (base, off) = mem.resolve_ptr(ptr_tok);
                    let key = LlvmMemState::slot_key(&base, off);
                    if base.starts_with('@')
                        && !mem.slots.contains_key(&key)
                        && !mem.has_agg_slot_for_base(&base)
                        && !mem.invalidated_scalar_bases.contains(&base)
                    {
                        let _ = mem.materialize_global_ptr_ex(&base);
                    }
                    if let Some(v) = mem.slots.get(&key).cloned() {
                        let tainted = mem.unnamed_addr_slots.contains(&key)
                            || mem.expr_mentions_unnamed_addr(&v);
                        let p2i = mem.ptrtoint_slots.contains(&key)
                            || mem.expr_mentions_ptrtoint_addr(&v);
                        mem.set_reg_taints(&dst, tainted, p2i);
                        regs.insert(dst, v);
                        continue;
                    }
                    if mem.has_agg_slot_for_base(&base) {
                        return Err(format!(
                            "{}scalar load from aggregate-clobbered slot `{}`",
                            TV_HARD_FAIL_PREFIX, ptr_tok
                        ));
                    }
                    if mem.invalidated_scalar_bases.contains(&base) {
                        return Err(format!(
                            "{}scalar load from invalidated slot `{}`",
                            TV_HARD_FAIL_PREFIX, ptr_tok
                        ));
                    }
                }
                return Err(format!("untracked load in cutpoint `{}`", line));
            }
            if let Some(rest) = rhs.strip_prefix("zext ").or_else(|| rhs.strip_prefix("sext ")).or_else(|| rhs.strip_prefix("trunc ")) {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let mut ti = 0usize;
                let mut has_nuw = false;
                let mut has_nsw = false;
                let mut has_nneg = false;
                while ti < toks.len() && matches!(toks[ti], "nneg" | "nuw" | "nsw") {
                    match toks[ti] {
                        "nuw" => has_nuw = true,
                        "nsw" => has_nsw = true,
                        "nneg" => has_nneg = true,
                        _ => {}
                    }
                    ti += 1;
                }
                if ti + 3 < toks.len() {
                    let v = parse_llvm_operand(toks[ti + 1], &regs)?;
                    check_unnamed_addr_cast(toks[ti + 1], &v, &mem)?;
                    let cast_p2i = mem.is_operand_ptrtoint(toks[ti + 1], &v);
                    let src_ty = toks[ti];
                    let dst_ty = toks[ti + 3];
                    let src_bits = parse_llvm_bv64_bits(src_ty)?;
                    let dst_bits = parse_llvm_bv64_bits(dst_ty)?;
                    let res = if rhs.starts_with("trunc ") {
                        record_llvm_cast_flag_definedness(
                            true,
                            has_nuw,
                            has_nsw,
                            false,
                            src_bits,
                            dst_bits,
                            &v,
                            &path_cond,
                            assume_checks,
                        );
                        // Exact low-bit extraction matching LLVM & `llvm_eval.rs`:
                        // `trunc i64 2 to i1` MUST yield `2 & 1 == 0`, NOT `2 != 0`!
                        BvExpr::CastInt { expr: Box::new(v), bits: dst_bits, signed: false }
                    } else if rhs.starts_with("sext ") {
                        BvExpr::CastInt { expr: Box::new(v), bits: src_bits, signed: true }
                    } else {
                        record_llvm_cast_flag_definedness(
                            false,
                            false,
                            false,
                            has_nneg,
                            src_bits,
                            dst_bits,
                            &v,
                            &path_cond,
                            assume_checks,
                        );
                        if src_bits == 1 {
                            BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
                        } else {
                            BvExpr::CastInt { expr: Box::new(v), bits: src_bits, signed: false }
                        }
                    };
                    mem.set_reg_ptrtoint(&dst, cast_p2i);
                    regs.insert(dst, res.simplify());
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("bitcast ") {
                // `bitcast i64 %x to double` or `bitcast double %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4
                    && matches!(
                        (toks[0], toks[3]),
                        ("i64", "double") | ("double", "i64")
                    )
                {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let tainted = (canon_llvm_local_sym(toks[1]) == dst && prev_dst_tainted)
                        || mem.is_operand_unnamed_addr(toks[1], &v);
                    let p2i = (canon_llvm_local_sym(toks[1]) == dst && prev_dst_p2i)
                        || mem.is_operand_ptrtoint(toks[1], &v);
                    mem.set_reg_taints(&dst, tainted, p2i);
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("fneg ") {
                // `fneg [fast-math flags...] double %x`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos + 1 < toks.len() {
                        let v = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        check_unnamed_addr_cast(toks[ty_pos + 1], &v, &mem)?;
                        regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("fcmp ") {
                // `fcmp [fast-math flags...] <pred> double %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos >= 1 && ty_pos + 2 < toks.len() {
                        let pred = toks[ty_pos - 1];
                        let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                        check_unnamed_addr_cast(toks[ty_pos + 1], &a, &mem)?;
                        check_unnamed_addr_cast(toks[ty_pos + 2], &b, &mem)?;
                        let smt_pred = match pred {
                            "oeq" => "oeq",
                            "une" => "une",
                            "olt" => "olt",
                            "ole" => "ole",
                            "ogt" => "ogt",
                            "oge" => "oge",
                            other => return Err(format!("unsupported fcmp pred `{}`", other)),
                        };
                        regs.insert(dst, BvExpr::FpCmp(smt_pred, Box::new(a), Box::new(b)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("icmp ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let mut ti = 0usize;
                let mut has_samesign = false;
                while ti < toks.len() && toks[ti] == "samesign" {
                    has_samesign = true;
                    ti += 1;
                }
                if ti + 3 < toks.len() {
                    let pred = toks[ti];
                    let bits = parse_llvm_bv64_bits(toks[ti + 1])?;
                    let raw_a = parse_llvm_operand(toks[ti + 2], &regs)?;
                    let raw_b = parse_llvm_operand(toks[ti + 3], &regs)?;
                    check_unnamed_addr_icmp(pred, toks[ti + 2], &raw_a, toks[ti + 3], &raw_b, &mem)?;
                    check_ptrtoint_icmp(pred, toks[ti + 2], &raw_a, toks[ti + 3], &raw_b, &mem)?;
                    if has_samesign {
                        record_llvm_icmp_samesign_definedness(
                            bits,
                            &raw_a,
                            &raw_b,
                            &path_cond,
                            assume_checks,
                        );
                    }
                    let is_signed_pred = matches!(pred, "slt" | "sle" | "sgt" | "sge");
                    let (a, b) = if bits < 64 {
                        (
                            BvExpr::CastInt {
                                expr: Box::new(raw_a),
                                bits,
                                signed: is_signed_pred,
                            }
                            .simplify(),
                            BvExpr::CastInt {
                                expr: Box::new(raw_b),
                                bits,
                                signed: is_signed_pred,
                            }
                            .simplify(),
                        )
                    } else {
                        (raw_a, raw_b)
                    };
                    let smt_pred = match pred {
                        "eq" => "eq",
                        "ne" => "ne",
                        "slt" => "bvslt",
                        "sle" => "bvsle",
                        "sgt" => "bvsgt",
                        "sge" => "bvsge",
                        "ult" => "bvult",
                        "ule" => "bvule",
                        "ugt" => "bvugt",
                        "uge" => "bvuge",
                        _ => return Err("unsupported icmp pred in cutpoint".into()),
                    };
                    regs.insert(dst, BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)).simplify());
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("select ") {
                if eval_llvm_select(rest, &dst, &mut regs, &mut mem)? {
                    continue;
                }
            }
            let toks: Vec<&str> = rhs.split_whitespace().collect();
            if !toks.is_empty() {
                let fp_op = match toks[0] {
                    "fadd" => Some("fp.add"),
                    "fsub" => Some("fp.sub"),
                    "fmul" => Some("fp.mul"),
                    "fdiv" => Some("fp.div"),
                    _ => None,
                };
                if let Some(fop) = fp_op {
                    if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                        if ty_pos + 2 < toks.len() {
                            let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                            let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                            check_unnamed_addr_cast(toks[ty_pos + 1], &a, &mem)?;
                            check_unnamed_addr_cast(toks[ty_pos + 2], &b, &mem)?;
                            regs.insert(dst, BvExpr::FpBin(fop, Box::new(a), Box::new(b)).simplify());
                            continue;
                        }
                    }
                }
                let smt_op = match toks[0] {
                    "add" => Some("bvadd"),
                    "sub" => Some("bvsub"),
                    "mul" => Some("bvmul"),
                    "sdiv" => Some("bvsdiv"),
                    "udiv" => Some("bvudiv"),
                    "srem" => Some("bvsrem"),
                    "urem" => Some("bvurem"),
                    "and" => Some("bvand"),
                    "or" => Some("bvor"),
                    "xor" => Some("bvxor"),
                    "shl" => Some("bvshl"),
                    "ashr" => Some("bvashr"),
                    "lshr" => Some("bvlshr"),
                    _ => None,
                };
                if let Some(sop) = smt_op {
                    let mut ti = 1usize;
                    while ti < toks.len() && matches!(toks[ti], "nsw" | "nuw" | "exact" | "disjoint") {
                        ti += 1;
                    }
                    if ti + 2 < toks.len() {
                        let bits = parse_llvm_bv64_bits(toks[ti])?;
                        let raw_a = parse_llvm_operand(toks[ti + 1], &regs)?;
                        let raw_b = parse_llvm_operand(toks[ti + 2], &regs)?;
                        let res_tainted = check_unnamed_addr_binop(
                            sop,
                            toks[ti + 1],
                            &raw_a,
                            toks[ti + 2],
                            &raw_b,
                            &mem,
                        )?;
                        let res_p2i = mem.is_operand_ptrtoint(toks[ti + 1], &raw_a)
                            || mem.is_operand_ptrtoint(toks[ti + 2], &raw_b);
                        let (a, b) = if bits < 64 {
                            let signed_in = matches!(sop, "bvashr" | "bvsdiv" | "bvsrem");
                            (
                                BvExpr::CastInt { expr: Box::new(raw_a), bits, signed: signed_in }.simplify(),
                                BvExpr::CastInt { expr: Box::new(raw_b), bits, signed: signed_in }.simplify(),
                            )
                        } else {
                            (raw_a, raw_b)
                        };
                        record_llvm_div_rem_definedness(sop, bits, &a, &b, &path_cond, assume_checks);
                        let out = BvExpr::Bin(sop, Box::new(a), Box::new(b));
                        let normed = if bits < 64 {
                            BvExpr::CastInt { expr: Box::new(out), bits, signed: false }.simplify()
                        } else {
                            out.simplify()
                        };
                        mem.set_reg_taints(&dst, res_tainted, res_p2i);
                        regs.insert(dst, normed);
                        continue;
                    }
                }
            }
            return Err(format!("unsupported LLVM inst in cutpoint: `{}`", line));
        }
        return Err(format!("unsupported LLVM stmt in cutpoint: `{}`", line));
    }
    return Err(format!("LLVM cutpoint block `%{}` lacked terminator", label));
    }
}

/// Encodes a pure scalar AST loop invariant expression (`0 <= i && i <= n`, `i >= 0`, etc.)
/// into an exact 64-bit `BvExpr` boolean predicate evaluated against `state`.
fn encode_loop_inv_scalar(
    expr: &taut_mir::MirScalarExpr,
    state: &BTreeMap<String, BvExpr>,
    entry_var_map: &BTreeMap<String, String>,
) -> Option<BvExpr> {
    use taut_mir::MirScalarExpr;
    use taut_syntax::{BinOp, UnOp};
    match expr {
        MirScalarExpr::Int(n) => Some(BvExpr::Const(*n)),
        MirScalarExpr::Bool(b) => Some(BvExpr::Const(if *b { 1 } else { 0 })),
        MirScalarExpr::Var(name) => {
            let slot = entry_var_map.get(name).unwrap_or(name);
            state.get(slot).cloned().or_else(|| state.get(name).cloned())
        }
        MirScalarExpr::Unary(op, inner) => {
            let v = encode_loop_inv_scalar(inner, state, entry_var_map)?;
            match op {
                UnOp::Neg => Some(BvExpr::Neg(Box::new(v)).simplify()),
                UnOp::BitNot => Some(BvExpr::BitNot(Box::new(v)).simplify()),
                UnOp::Not => Some(BvExpr::BoolNot(Box::new(v)).simplify()),
            }
        }
        MirScalarExpr::Binary(op, left, right) => {
            let l = encode_loop_inv_scalar(left, state, entry_var_map)?;
            let r = encode_loop_inv_scalar(right, state, entry_var_map)?;
            let e = match op {
                BinOp::Add => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                BinOp::Sub => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                BinOp::Mul => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                BinOp::Div => BvExpr::Bin("bvsdiv", Box::new(l), Box::new(r)),
                BinOp::Mod => BvExpr::Bin("bvsrem", Box::new(l), Box::new(r)),
                BinOp::BitAnd => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                BinOp::BitOr => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                BinOp::BitXor => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                BinOp::Shl => BvExpr::Bin("bvshl", Box::new(l), Box::new(r)),
                BinOp::Shr => BvExpr::Bin("bvashr", Box::new(l), Box::new(r)),
                BinOp::Eq => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                BinOp::Ne => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                BinOp::Lt => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                BinOp::Le => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                BinOp::Gt => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                BinOp::Ge => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                BinOp::And => BvExpr::Ite(
                    Box::new(l),
                    Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                    Box::new(BvExpr::Const(0)),
                ),
                BinOp::Or => BvExpr::Ite(
                    Box::new(l),
                    Box::new(BvExpr::Const(1)),
                    Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                ),
                BinOp::Implies => BvExpr::Ite(
                    Box::new(l),
                    Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                    Box::new(BvExpr::Const(1)),
                ),
                _ => return None,
            };
            Some(e.simplify())
        }
    }
}

fn encode_loop_inv_conjunction(
    invariants: &[taut_syntax::Expr],
    state: &BTreeMap<String, BvExpr>,
    entry_var_map: &BTreeMap<String, String>,
) -> Option<String> {
    if invariants.is_empty() {
        return None;
    }
    let mut parts = Vec::with_capacity(invariants.len());
    for inv in invariants {
        let se = taut_mir::MirScalarExpr::from_ast(inv)?;
        let bv = encode_loop_inv_scalar(&se, state, entry_var_map)?;
        parts.push(format!("(not (= {} #x0000000000000000))", bv.to_smt()));
    }
    if parts.len() == 1 {
        Some(parts.remove(0))
    } else {
        Some(format!("(and {})", parts.join(" ")))
    }
}

/// Attempts inductive loop-cutpoint `QF_BV` equivalence validation for a single-loop or
/// nested (bounded inner loop inside unbounded outer loop) function.
/// Proves Base Entry + Guard Parity + 1-Step Transition + Post-Loop Exit across all `2^64` trip counts!
pub(super) fn try_validate_unbounded_loop_cutpoint(
    mfn: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    llvm_sym: &str,
    fn_requires: &[BvExpr],
) -> Result<Option<TvStatus>, String> {
    if mfn
        .param_types
        .iter()
        .any(|t| !(t.is_int_like() || t.is_float_like() || *t == MirType::Bool))
        || !(mfn.ret_mir_ty.is_int_like()
            || mfn.ret_mir_ty.is_float_like()
            || matches!(mfn.ret_mir_ty, MirType::Bool | MirType::Unit))
        || mfn.blocks.is_empty()
    {
        return Ok(None);
    }

    // 1. Find MIR natural loop headers (blocks `H` with back-edge `B -> H` where `B >= H`).
    // Pick the outermost loop header (smallest block id); any inner bounded loops unroll inside the step!
    let mut mir_headers: Vec<u32> = Vec::new();
    for bb in &mfn.blocks {
        let targets: Vec<u32> = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![target.0],
            MirTerminator::Branch { then_bb, else_bb, .. } => vec![then_bb.0, else_bb.0],
            _ => vec![],
        };
        for t in targets {
            if t <= bb.id.0 && !mir_headers.contains(&t) {
                mir_headers.push(t);
            }
        }
    }
    let Some(&mir_hdr) = mir_headers.iter().min() else {
        return Ok(None);
    };

    // 2. Look up pre-parsed LLVM blocks and find outermost LLVM natural loop header.
    let Some(lfn) = llvm_fns.get(llvm_sym) else {
        return Ok(None);
    };
    if lfn.blocks.is_empty() || lfn.params.len() != mfn.params.len() {
        return Ok(None);
    }
    let entry_lbl = lfn.entry_lbl.clone();
    let block_order = &lfn.block_order;
    let blocks = &lfn.blocks;
    let mut llvm_headers: Vec<(usize, String)> = Vec::new();
    for (lbl, lines) in blocks {
        let cur_ord = block_order[lbl];
        for l in lines {
            let t = l.trim();
            if let Some(rest) = t.strip_prefix("br label %") {
                let dst = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
                if let Some(&dst_ord) = block_order.get(dst) {
                    if dst_ord <= cur_ord && !llvm_headers.iter().any(|(_, h)| h == dst) {
                        llvm_headers.push((dst_ord, dst.to_string()));
                    }
                }
            }
        }
    }
    llvm_headers.sort_by_key(|(ord, _)| *ord);
    let Some((_, llvm_hdr)) = llvm_headers.first() else {
        return Ok(None);
    };

    // 3. Evaluate pre-header (entry -> outermost loop header) in both MIR and LLVM IR.
    let mut init_mir_locals = BTreeMap::new();
    for (idx, (pname, _)) in mfn.params.iter().enumerate() {
        init_mir_locals.insert(pname.clone(), BvExpr::Param(idx));
    }
    let mut mir_recs = BTreeMap::new();
    let mut mir_enums = BTreeMap::new();
    let mut mir_next_rid = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut {
        loop_locals: Some(mir_pre),
        ret: None,
        trap: mir_pre_trap,
        ..
    }) = eval_mir_until(
        mfn,
        mir_ctx,
        0,
        Some(mir_hdr),
        None,
        init_mir_locals,
        BTreeMap::new(),
        &mut mir_recs,
        &mut mir_enums,
        &mut mir_next_rid,
        0,
    ) else {
        return Ok(None);
    };
    let mut init_llvm_regs = BTreeMap::new();
    for (idx, p) in lfn.params.iter().enumerate() {
        init_llvm_regs.insert(p.clone(), BvExpr::Param(idx));
    }
    let mut llvm_pre_assumes = Vec::new();
    let LlvmSegOut {
        loop_mem: Some(llvm_pre_mem),
        ret: None,
        header_branch: None,
        trap: llvm_pre_trap,
        ..
    } = (match eval_llvm_segment_block(
        llvm_fns,
        blocks,
        &entry_lbl,
        Some(llvm_hdr.as_str()),
        None,
        init_llvm_regs.clone(),
        BTreeMap::new(),
        Box::new(LlvmMemState::new_for_fn(lfn)),
        BvExpr::Const(1),
        &mut llvm_pre_assumes,
        0,
    ) {
        Ok(seg) => seg,
        Err(reason) => {
            // MIR already succeeded for the pre-header segment, so an unsupported instruction or
            // hard error in the matched LLVM pre-header MUST fail closed as `Mismatch`!
            return Ok(Some(TvStatus::Mismatch {
                counterexample: format!(
                    "LLVM cutpoint pre-loop failed on MIR-eligible loop: {}",
                    reason
                ),
            }));
        }
    }) else {
        return Ok(None);
    };

    // Map each MIR outer-loop-carried local variable name to its LLVM alloca `%v_<name>_<id>`.
    let mut var_to_alloca: BTreeMap<String, String> = BTreeMap::new();
    for reg in llvm_pre_mem.slots.keys() {
        if let Some(vname) = llvm_alloca_to_var_name(reg) {
            if mir_pre.contains_key(&vname) {
                var_to_alloca.insert(vname, reg.clone());
            }
        }
    }
    if var_to_alloca.len() != mir_pre.len() || var_to_alloca.is_empty() {
        return Ok(None);
    }

    // 4. Construct fresh symbolic loop-carried state variables `arg_{num_params + k}` for each variable.
    let num_params = mfn.params.len();
    let var_names: Vec<String> = var_to_alloca.keys().cloned().collect();
    let mut total_syms = num_params + var_names.len();
    let mut sym_mir_state: BTreeMap<String, BvExpr> = BTreeMap::new();
    // Preserve hoisted entry-block allocas (e.g. inner loop variables initialized inside the outer body).
    let mut sym_llvm_mem = llvm_pre_mem.clone();
    let tracked_allocas: BTreeSet<String> = var_to_alloca.values().cloned().collect();
    for (k, vname) in var_names.iter().enumerate() {
        let sym = BvExpr::Param(num_params + k);
        sym_mir_state.insert(vname.clone(), sym.clone());
        sym_llvm_mem.slots.insert(var_to_alloca[vname].clone(), sym);
    }

    // 5. Evaluate MIR Header Guard, 1-Step Body, and Exit from arbitrary symbolic state `s`.
    let Ok((mir_cond, mir_hdr_trap, mir_body_bb, mir_exit_bb)) =
        eval_mir_header_cond(mfn, mir_ctx, mir_hdr, &sym_mir_state)
    else {
        return Ok(None);
    };
    let mut step_recs = BTreeMap::new();
    let mut step_enums = BTreeMap::new();
    let mut step_rid = -0x7000_0000_0000_0001i64;
    let Ok(mir_step) = eval_mir_until(
        mfn,
        mir_ctx,
        mir_body_bb,
        Some(mir_hdr),
        Some(mir_exit_bb),
        sym_mir_state.clone(),
        BTreeMap::new(),
        &mut step_recs,
        &mut step_enums,
        &mut step_rid,
        0,
    ) else {
        return Ok(None);
    };
    if mir_step.ret.is_some() {
        return Ok(None);
    }
    let mut exit_recs = BTreeMap::new();
    let mut exit_enums = BTreeMap::new();
    let mut exit_rid = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut {
        ret: Some(mir_exit),
        trap: mir_exit_trap,
        ..
    }) = eval_mir_until(
        mfn,
        mir_ctx,
        mir_exit_bb,
        None,
        None,
        sym_mir_state.clone(),
        BTreeMap::new(),
        &mut exit_recs,
        &mut exit_enums,
        &mut exit_rid,
        0,
    ) else {
        return Ok(None);
    };

    // 6. Evaluate LLVM Header, 1-Step Body, and Post-Loop Exit, propagating header memory effects
    //    into BOTH `step` and `exit`, AND symbolizing any extra mutated LLVM loop-carried slots so
    //    LLVM can never unsoundly assume an untracked slot remained constant across iterations!
    let eval_llvm_cutpoint_segments = |base_mem: &LlvmMemState| -> Result<
        (
            BvExpr,
            BvExpr,
            Box<LlvmMemState>,
            String,
            Vec<BvExpr>,
            LlvmSegOut,
            Vec<BvExpr>,
            BvExpr,
            BvExpr,
            Vec<BvExpr>,
        ),
        String,
    > {
        let mut hdr_assumes = Vec::new();
        let hdr_out = eval_llvm_segment_block(
            llvm_fns,
            blocks,
            llvm_hdr,
            Some("__HEADER_COND__"),
            None,
            init_llvm_regs.clone(),
            BTreeMap::new(),
            Box::new(base_mem.clone()),
            BvExpr::Const(1),
            &mut hdr_assumes,
            0,
        )?;
        let (Some((cond, body_lbl, exit_lbl)), Some(hdr_mem), None) =
            (hdr_out.header_branch, hdr_out.loop_mem, hdr_out.ret)
        else {
            return Err(format!(
                "{}LLVM cutpoint header `{}` lacked conditional branch",
                TV_HARD_FAIL_PREFIX, llvm_hdr
            ));
        };
        let mut step_assumes = Vec::new();
        let step_out = eval_llvm_segment_block(
            llvm_fns,
            blocks,
            &body_lbl,
            Some(llvm_hdr.as_str()),
            Some(exit_lbl.as_str()),
            init_llvm_regs.clone(),
            BTreeMap::new(),
            hdr_mem.clone(),
            BvExpr::Const(1),
            &mut step_assumes,
            0,
        )?;
        if step_out.ret.is_some() || step_out.header_branch.is_some() {
            return Err("LLVM cutpoint body had early return or unexpected header branch".into());
        }
        let mut exit_assumes = Vec::new();
        let exit_out = eval_llvm_segment_block(
            llvm_fns,
            blocks,
            &exit_lbl,
            None,
            None,
            init_llvm_regs.clone(),
            BTreeMap::new(),
            hdr_mem.clone(),
            BvExpr::Const(1),
            &mut exit_assumes,
            0,
        )?;
        let (Some(exit_ret), None) = (exit_out.ret, exit_out.header_branch) else {
            return Err("LLVM cutpoint exit lacked return".into());
        };
        Ok((
            cond,
            hdr_out.trap,
            hdr_mem,
            exit_lbl,
            hdr_assumes,
            step_out,
            step_assumes,
            exit_ret,
            exit_out.trap,
            exit_assumes,
        ))
    };

    let (
        mut llvm_cond,
        mut llvm_hdr_trap,
        mut llvm_hdr_mem,
        mut llvm_exit_lbl,
        mut llvm_hdr_assumes,
        mut llvm_step,
        mut llvm_step_assumes,
        mut llvm_exit,
        mut llvm_exit_trap,
        mut llvm_exit_assumes,
    ) = match eval_llvm_cutpoint_segments(&sym_llvm_mem) {
        Ok(res) => res,
        Err(reason) => {
            // MIR succeeded for all 4 cutpoint segments, so an unsupported call / hard error
            // inside the matched LLVM loop cutpoint MUST fail closed as `Mismatch`!
            return Ok(Some(TvStatus::Mismatch {
                counterexample: format!(
                    "LLVM cutpoint segment failed on MIR-eligible loop: {}",
                    reason
                ),
            }));
        }
    };

    // Fixed-point discovery of ALL extra LLVM stack slots (`mem.slots`) AND mutable heap fields
    // (`mem.enum_slots`) outside `var_to_alloca` mutated directly or transitively across iterations
    // (e.g. `x = y = 0; loop { y = x; x = 1; }` or `__tn_slot_set_prim(h, 0, ...)`). Fails closed
    // if heap metadata (`list_lens`/`enum_tags`/`agg_slot_handles`) mutates or convergence fails!
    let mut symbolized_extra_slots: BTreeSet<String> = BTreeSet::new();
    let mut symbolized_extra_enum_slots: BTreeSet<(i64, i64)> = BTreeSet::new();
    let max_fp_iters = llvm_pre_mem.slots.len() + llvm_pre_mem.enum_slots.len() + 64;
    let mut converged = false;
    for _ in 0..max_fp_iters {
        let mut check_meta_unchanged = |m: &LlvmMemState| -> Result<(), String> {
            for (&hid, &ll) in &sym_llvm_mem.list_lens {
                if m.list_lens.get(&hid).copied() != Some(ll) {
                    return Err(format!(
                        "{}LLVM cutpoint loop mutates heap list_lens for handle {}",
                        TV_HARD_FAIL_PREFIX, hid
                    ));
                }
            }
            for (&hid, &ll) in &m.list_lens {
                if sym_llvm_mem.list_lens.get(&hid).copied() != Some(ll) {
                    return Err(format!(
                        "{}LLVM cutpoint loop introduces/mutates heap list_lens for handle {}",
                        TV_HARD_FAIL_PREFIX, hid
                    ));
                }
            }
            for (&hid, &tg) in &sym_llvm_mem.enum_tags {
                if m.enum_tags.get(&hid).copied() != Some(tg) {
                    return Err(format!(
                        "{}LLVM cutpoint loop mutates heap enum_tags for handle {}",
                        TV_HARD_FAIL_PREFIX, hid
                    ));
                }
            }
            for (&hid, &tg) in &m.enum_tags {
                if sym_llvm_mem.enum_tags.get(&hid).copied() != Some(tg) {
                    return Err(format!(
                        "{}LLVM cutpoint loop introduces/mutates heap enum_tags for handle {}",
                        TV_HARD_FAIL_PREFIX, hid
                    ));
                }
            }
            for (k, v) in &m.agg_slot_handles {
                if sym_llvm_mem.agg_slot_handles.get(k) != Some(v) {
                    return Err(format!(
                        "{}LLVM cutpoint loop mutates aggregate stack slot `{}`",
                        TV_HARD_FAIL_PREFIX, k
                    ));
                }
            }
            for (k, v) in &sym_llvm_mem.agg_slot_handles {
                if m.agg_slot_handles.get(k) != Some(v) {
                    return Err(format!(
                        "{}LLVM cutpoint loop invalidates aggregate stack slot `{}`",
                        TV_HARD_FAIL_PREFIX, k
                    ));
                }
            }
            Ok(())
        };
        if let Err(reason) = check_meta_unchanged(&llvm_hdr_mem)
            .and_then(|_| {
                llvm_step
                    .loop_mem
                    .as_deref()
                    .map_or(Ok(()), &mut check_meta_unchanged)
            })
            .and_then(|_| {
                llvm_step
                    .break_mem
                    .as_deref()
                    .map_or(Ok(()), &mut check_meta_unchanged)
            })
        {
            return Ok(Some(TvStatus::Mismatch {
                counterexample: reason,
            }));
        }

        let mut candidate_keys: BTreeSet<String> = llvm_pre_mem.slots.keys().cloned().collect();
        candidate_keys.extend(llvm_hdr_mem.slots.keys().cloned());
        if let Some(m) = &llvm_step.loop_mem {
            candidate_keys.extend(m.slots.keys().cloned());
        }
        if let Some(m) = &llvm_step.break_mem {
            candidate_keys.extend(m.slots.keys().cloned());
        }
        let mut newly_mutated: Vec<String> = Vec::new();
        for k in candidate_keys {
            if tracked_allocas.contains(&k) || symbolized_extra_slots.contains(&k) {
                continue;
            }
            let orig = sym_llvm_mem.slots.get(&k);
            let changed_hdr = llvm_hdr_mem.slots.get(&k) != orig;
            let changed_step = llvm_step
                .loop_mem
                .as_ref()
                .is_some_and(|m| m.slots.get(&k) != orig);
            let changed_brk = llvm_step
                .break_mem
                .as_ref()
                .is_some_and(|m| m.slots.get(&k) != orig);
            if changed_hdr || changed_step || changed_brk {
                newly_mutated.push(k);
            }
        }

        let mut candidate_enum_keys: BTreeSet<(i64, i64)> =
            llvm_pre_mem.enum_slots.keys().copied().collect();
        candidate_enum_keys.extend(llvm_hdr_mem.enum_slots.keys().copied());
        if let Some(m) = &llvm_step.loop_mem {
            candidate_enum_keys.extend(m.enum_slots.keys().copied());
        }
        if let Some(m) = &llvm_step.break_mem {
            candidate_enum_keys.extend(m.enum_slots.keys().copied());
        }
        let mut newly_mutated_enum: Vec<(i64, i64)> = Vec::new();
        for k in candidate_enum_keys {
            if symbolized_extra_enum_slots.contains(&k) {
                continue;
            }
            let orig = sym_llvm_mem.enum_slots.get(&k);
            let changed_hdr = llvm_hdr_mem.enum_slots.get(&k) != orig;
            let changed_step = llvm_step
                .loop_mem
                .as_ref()
                .is_some_and(|m| m.enum_slots.get(&k) != orig);
            let changed_brk = llvm_step
                .break_mem
                .as_ref()
                .is_some_and(|m| m.enum_slots.get(&k) != orig);
            if changed_hdr || changed_step || changed_brk {
                newly_mutated_enum.push(k);
            }
        }

        if newly_mutated.is_empty() && newly_mutated_enum.is_empty() {
            converged = true;
            break;
        }
        // Symbolize heap `enum_slots` first and keep any backed `mem.slots` key unified with the
        // exact same symbolic parameter!
        for (hid, sidx) in newly_mutated_enum {
            symbolized_extra_enum_slots.insert((hid, sidx));
            let sym = BvExpr::Param(total_syms);
            total_syms += 1;
            sym_llvm_mem.enum_slots.insert((hid, sidx), sym.clone());
            if let Some((base, off)) = sym_llvm_mem.ptr_handles.get(&hid).cloned() {
                let sk = LlvmMemState::slot_key(&base, off + 5 + sidx);
                if !tracked_allocas.contains(&sk) {
                    symbolized_extra_slots.insert(sk.clone());
                    sym_llvm_mem.slots.insert(sk, sym);
                }
            }
        }
        for k in newly_mutated {
            if symbolized_extra_slots.contains(&k) {
                continue;
            }
            symbolized_extra_slots.insert(k.clone());
            sym_llvm_mem.slots.insert(k, BvExpr::Param(total_syms));
            total_syms += 1;
        }
        match eval_llvm_cutpoint_segments(&sym_llvm_mem) {
            Ok((c, ht, hm, el, ha, st, sa, er, et, ea)) => {
                llvm_cond = c;
                llvm_hdr_trap = ht;
                llvm_hdr_mem = hm;
                llvm_exit_lbl = el;
                llvm_hdr_assumes = ha;
                llvm_step = st;
                llvm_step_assumes = sa;
                llvm_exit = er;
                llvm_exit_trap = et;
                llvm_exit_assumes = ea;
            }
            Err(reason) => {
                return Ok(Some(TvStatus::Mismatch {
                    counterexample: format!(
                        "LLVM cutpoint re-eval with live extra slots failed: {}",
                        reason
                    ),
                }));
            }
        }
    }
    if !converged {
        return Ok(Some(TvStatus::Mismatch {
            counterexample: format!(
                "{}LLVM cutpoint extra-slot fixed-point discovery did not converge within {} iterations",
                TV_HARD_FAIL_PREFIX, max_fp_iters
            ),
        }));
    }
    let _ = &llvm_hdr_mem;

    // 7. When the loop contains a `break`, evaluate the post-loop exit segment DIRECTLY from the
    //    actual break-out state (`mir_brk_st` / `llvm_brk_mem`) so break exits NEVER falsely
    //    assume the continuing-iteration loop invariant `inv_cur`!
    let mut mir_brk_exit_opt: Option<(BvExpr, BvExpr)> = None;
    let mut llvm_brk_exit_opt: Option<(BvExpr, BvExpr, Vec<BvExpr>)> = None;
    if let (Some(mir_brk_st), Some(llvm_brk_mem)) = (&mir_step.break_locals, &llvm_step.break_mem) {
        let mut bexit_recs = BTreeMap::new();
        let mut bexit_enums = BTreeMap::new();
        let mut bexit_rid = -0x7000_0000_0000_0001i64;
        let Ok(MirSegOut {
            ret: Some(m_be),
            trap: m_bt,
            ..
        }) = eval_mir_until(
            mfn,
            mir_ctx,
            mir_exit_bb,
            None,
            None,
            mir_brk_st.clone(),
            BTreeMap::new(),
            &mut bexit_recs,
            &mut bexit_enums,
            &mut bexit_rid,
            0,
        ) else {
            return Ok(None);
        };
        let mut brk_exit_assumes = Vec::new();
        match eval_llvm_segment_block(
            llvm_fns,
            blocks,
            &llvm_exit_lbl,
            None,
            None,
            init_llvm_regs,
            BTreeMap::new(),
            llvm_brk_mem.clone(),
            BvExpr::Const(1),
            &mut brk_exit_assumes,
            0,
        ) {
            Ok(LlvmSegOut {
                ret: Some(l_be),
                header_branch: None,
                trap: l_bt,
                ..
            }) => {
                mir_brk_exit_opt = Some((m_be, m_bt));
                llvm_brk_exit_opt = Some((l_be, l_bt, brk_exit_assumes));
            }
            Ok(_) => {
                return Ok(Some(TvStatus::Mismatch {
                    counterexample: "LLVM cutpoint break-exit lacked return".into(),
                }));
            }
            Err(reason) => {
                return Ok(Some(TvStatus::Mismatch {
                    counterexample: format!("LLVM cutpoint break-exit failed: {}", reason),
                }));
            }
        }
    }

    // 8. Discharge all inductive cutpoint obligations (base, guard, traps, assumes, break/continue
    // parity, loop-back step, break-out state, post-loop normal & break exits) in a single query!
    let mut uses_fp = mir_cond.uses_fp()
        || llvm_cond.uses_fp()
        || mir_step.did_break.uses_fp()
        || llvm_step.did_break.uses_fp()
        || mir_exit.uses_fp()
        || llvm_exit.uses_fp()
        || mir_pre_trap.uses_fp()
        || llvm_pre_trap.uses_fp()
        || mir_hdr_trap.uses_fp()
        || llvm_hdr_trap.uses_fp()
        || mir_step.trap.uses_fp()
        || llvm_step.trap.uses_fp()
        || mir_exit_trap.uses_fp()
        || llvm_exit_trap.uses_fp()
        || llvm_pre_assumes.iter().any(BvExpr::uses_fp)
        || llvm_hdr_assumes.iter().any(BvExpr::uses_fp)
        || llvm_step_assumes.iter().any(BvExpr::uses_fp)
        || llvm_exit_assumes.iter().any(BvExpr::uses_fp)
        || mir_brk_exit_opt
            .as_ref()
            .is_some_and(|(r, t)| r.uses_fp() || t.uses_fp())
        || llvm_brk_exit_opt
            .as_ref()
            .is_some_and(|(r, t, a)| r.uses_fp() || t.uses_fp() || a.iter().any(BvExpr::uses_fp));
    for vname in &var_names {
        if mir_pre[vname].uses_fp() || llvm_pre_mem.slots[&var_to_alloca[vname]].uses_fp() {
            uses_fp = true;
        }
        if let Some(m) = &mir_step.loop_locals {
            if m.get(vname).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &llvm_step.loop_mem {
            if m.slots.get(&var_to_alloca[vname]).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &mir_step.break_locals {
            if m.get(vname).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &llvm_step.break_mem {
            if m.slots.get(&var_to_alloca[vname]).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
    }

    let mut smt = String::with_capacity(2048);
    if uses_fp {
        smt.push_str("(set-logic QF_FPBV)\n");
    } else {
        smt.push_str("(set-logic QF_BV)\n");
    }
    for i in 0..total_syms {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    for (i, (_, pty)) in mfn.params.iter().enumerate() {
        match pty.as_str() {
            "Int8" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 56) ((_ extract 7 0) arg_{}))))\n",
                i, i
            )),
            "UInt8" | "Byte" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 56) ((_ extract 7 0) arg_{}))))\n",
                i, i
            )),
            "Int16" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 48) ((_ extract 15 0) arg_{}))))\n",
                i, i
            )),
            "UInt16" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 48) ((_ extract 15 0) arg_{}))))\n",
                i, i
            )),
            "Int32" | "CInt" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 32) ((_ extract 31 0) arg_{}))))\n",
                i, i
            )),
            "UInt32" | "CUInt" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 32) ((_ extract 31 0) arg_{}))))\n",
                i, i
            )),
            "Bool" => smt.push_str(&format!(
                "(assert (or (= arg_{} #x0000000000000000) (= arg_{} #x0000000000000001)))\n",
                i, i
            )),
            _ => {}
        }
    }
    for req in fn_requires {
        smt.push_str(&format!(
            "(assert (not (= {} #x0000000000000000)))\n",
            req.to_smt()
        ));
    }
    let check_non_vacuous = !fn_requires.is_empty();
    if check_non_vacuous {
        smt.push_str("(push 1)\n(check-sat)\n(pop 1)\n");
    }

    // Optional inductive loop invariant (`MirLoopInfo.invariants`):
    // Verified soundly inside the SAME `QF_BV` proof (Base `inv(pre)` AND Step
    // `inv(s) && mir_cond && !mir_brk => inv(next)`) before guarding cutpoint parity!
    let loop_inv_clauses: Option<(String, String, Option<String>)> = mfn
        .loops
        .iter()
        .find(|l| l.hdr_bb.0 == mir_hdr && !l.invariants.is_empty())
        .and_then(|linfo| {
            let inv_pre = encode_loop_inv_conjunction(&linfo.invariants, &mir_pre, &linfo.entry_var_map)?;
            let inv_cur =
                encode_loop_inv_conjunction(&linfo.invariants, &sym_mir_state, &linfo.entry_var_map)?;
            let inv_next = mir_step
                .loop_locals
                .as_ref()
                .and_then(|mn| encode_loop_inv_conjunction(&linfo.invariants, mn, &linfo.entry_var_map));
            Some((inv_pre, inv_cur, inv_next))
        });

    let mut disjuncts: Vec<String> = Vec::new();
    // Define exact trap predicates across all 4 cutpoint segments.
    smt.push_str(&format!(
        "(define-fun mir_pre_trap () Bool (not (= {} #x0000000000000000)))\n",
        mir_pre_trap.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_pre_trap () Bool (not (= {} #x0000000000000000)))\n",
        llvm_pre_trap.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun mir_hdr_trap () Bool (not (= {} #x0000000000000000)))\n",
        mir_hdr_trap.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_hdr_trap () Bool (not (= {} #x0000000000000000)))\n",
        llvm_hdr_trap.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun mir_step_trap () Bool (not (= {} #x0000000000000000)))\n",
        mir_step.trap.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_step_trap () Bool (not (= {} #x0000000000000000)))\n",
        llvm_step.trap.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun mir_exit_trap () Bool (not (= {} #x0000000000000000)))\n",
        mir_exit_trap.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_exit_trap () Bool (not (= {} #x0000000000000000)))\n",
        llvm_exit_trap.to_smt()
    ));

    // (a) Base entry trap, `@llvm.assume`/UB obligations, and state parity
    disjuncts.push("(not (= mir_pre_trap llvm_pre_trap))".into());
    for c in &llvm_pre_assumes {
        disjuncts.push(format!("(= {} #x0000000000000000)", c.to_smt()));
    }
    for vname in &var_names {
        let m0 = &mir_pre[vname];
        let l0 = &llvm_pre_mem.slots[&var_to_alloca[vname]];
        if m0 != l0 {
            disjuncts.push(format!(
                "(and (not mir_pre_trap) (not (= {} {})))",
                m0.to_smt(),
                l0.to_smt()
            ));
        }
    }
    // (b) Header guard trap, `@llvm.assume`/UB obligations, and guard parity
    smt.push_str(&format!(
        "(define-fun mir_cond () Bool (not (= {} #x0000000000000000)))\n",
        mir_cond.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_cond () Bool (not (= {} #x0000000000000000)))\n",
        llvm_cond.to_smt()
    ));
    let has_inv = if let Some((ref inv_pre, ref inv_cur, ref inv_next)) = loop_inv_clauses {
        smt.push_str(&format!("(define-fun inv_pre () Bool {})\n", inv_pre));
        smt.push_str(&format!("(define-fun inv_cur () Bool {})\n", inv_cur));
        // Prove base invariant holds whenever pre-header completes without trapping!
        disjuncts.push("(and (not mir_pre_trap) (not inv_pre))".into());
        if let Some(inext) = inv_next {
            smt.push_str(&format!("(define-fun inv_next () Bool {})\n", inext));
        }
        true
    } else {
        false
    };
    let guard_inv = |cond_expr: String| -> String {
        if has_inv {
            format!("(and inv_cur {})", cond_expr)
        } else {
            cond_expr
        }
    };
    disjuncts.push(guard_inv("(not (= mir_hdr_trap llvm_hdr_trap))".into()));
    for c in &llvm_hdr_assumes {
        disjuncts.push(guard_inv(format!("(= {} #x0000000000000000)", c.to_smt())));
    }
    disjuncts.push(guard_inv(
        "(and (not mir_hdr_trap) (not (= mir_cond llvm_cond)))".into(),
    ));

    // (c1) Body step trap parity, `@llvm.assume`/UB obligations, and Break-vs-Continue parity under `!mir_hdr_trap && mir_cond`
    let has_break = mir_step.break_locals.is_some() || llvm_step.break_mem.is_some();
    smt.push_str(&format!(
        "(define-fun mir_brk () Bool (not (= {} #x0000000000000000)))\n",
        mir_step.did_break.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_brk () Bool (not (= {} #x0000000000000000)))\n",
        llvm_step.did_break.to_smt()
    ));
    disjuncts.push(guard_inv(
        "(and (not mir_hdr_trap) mir_cond (not (= mir_step_trap llvm_step_trap)))".into(),
    ));
    for c in &llvm_step_assumes {
        disjuncts.push(guard_inv(format!(
            "(and (not mir_hdr_trap) mir_cond (= {} #x0000000000000000))",
            c.to_smt()
        )));
    }
    if has_inv && loop_inv_clauses.as_ref().is_some_and(|(_, _, n)| n.is_some()) {
        // Prove inductive preservation of invariant across 1 non-trapping loop step!
        disjuncts.push(
            "(and inv_cur (not mir_hdr_trap) mir_cond (not mir_step_trap) (not mir_brk) (not inv_next))".into(),
        );
    }
    if mir_step.did_break != llvm_step.did_break {
        disjuncts.push(guard_inv(
            "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) (not (= mir_brk llvm_brk)))".into(),
        ));
    }

    // (c2) Loop-back (latch/continue) state parity under `!mir_hdr_trap && mir_cond && !mir_step_trap && !mir_brk`
    if let (Some(mir_next), Some(llvm_next_mem)) = (&mir_step.loop_locals, &llvm_step.loop_mem) {
        for vname in &var_names {
            let mn = &mir_next[vname];
            let ln = &llvm_next_mem.slots[&var_to_alloca[vname]];
            if mn != ln {
                disjuncts.push(guard_inv(format!(
                    "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) (not mir_brk) (not (= {} {})))",
                    mn.to_smt(),
                    ln.to_smt()
                )));
            }
        }
    } else if mir_step.loop_locals.is_some() != llvm_step.loop_mem.is_some() {
        disjuncts.push(guard_inv(
            "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) (not mir_brk))".into(),
        ));
    }

    // (c3) Break-out state parity under `!mir_hdr_trap && mir_cond && !mir_step_trap && mir_brk`
    if let (Some(mir_brk_st), Some(llvm_brk_mem)) = (&mir_step.break_locals, &llvm_step.break_mem) {
        for vname in &var_names {
            let mb = &mir_brk_st[vname];
            let lb = &llvm_brk_mem.slots[&var_to_alloca[vname]];
            if mb != lb {
                disjuncts.push(guard_inv(format!(
                    "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) mir_brk (not (= {} {})))",
                    mb.to_smt(),
                    lb.to_smt()
                )));
            }
        }
    } else if mir_step.break_locals.is_some() != llvm_step.break_mem.is_some() {
        disjuncts.push(guard_inv(
            "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) mir_brk)".into(),
        ));
    }

    // (d) Post-loop exit trap, `@llvm.assume`/UB obligations, and return parity:
    //     1. Normal header exit (`!mir_hdr_trap && !mir_cond`): `inv_cur` holds inductively.
    //     2. Break exit (`!mir_hdr_trap && mir_cond && !mir_step_trap && mir_brk`): evaluated
    //        directly on the actual post-break state (`mir_brk_st` / `llvm_brk_mem`), NEVER
    //        assuming `inv_cur` still holds after `break`!
    smt.push_str(&format!("(define-fun mir_ret () (_ BitVec 64) {})\n", mir_exit.to_smt()));
    smt.push_str(&format!("(define-fun llvm_ret () (_ BitVec 64) {})\n", llvm_exit.to_smt()));
    disjuncts.push(guard_inv(
        "(and (not mir_hdr_trap) (not mir_cond) (not (= mir_exit_trap llvm_exit_trap)))".into(),
    ));
    for c in &llvm_exit_assumes {
        disjuncts.push(guard_inv(format!(
            "(and (not mir_hdr_trap) (not mir_cond) (= {} #x0000000000000000))",
            c.to_smt()
        )));
    }
    if mir_exit != llvm_exit {
        disjuncts.push(guard_inv(
            "(and (not mir_hdr_trap) (not mir_cond) (not mir_exit_trap) (not (= mir_ret llvm_ret)))".into(),
        ));
    }
    if let (Some((mir_be, mir_bt)), Some((llvm_be, llvm_bt, llvm_be_assumes))) =
        (&mir_brk_exit_opt, &llvm_brk_exit_opt)
    {
        smt.push_str(&format!(
            "(define-fun mir_brk_exit_trap () Bool (not (= {} #x0000000000000000)))\n",
            mir_bt.to_smt()
        ));
        smt.push_str(&format!(
            "(define-fun llvm_brk_exit_trap () Bool (not (= {} #x0000000000000000)))\n",
            llvm_bt.to_smt()
        ));
        smt.push_str(&format!(
            "(define-fun mir_brk_ret () (_ BitVec 64) {})\n",
            mir_be.to_smt()
        ));
        smt.push_str(&format!(
            "(define-fun llvm_brk_ret () (_ BitVec 64) {})\n",
            llvm_be.to_smt()
        ));
        disjuncts.push(guard_inv(
            "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) mir_brk (not (= mir_brk_exit_trap llvm_brk_exit_trap)))".into(),
        ));
        for c in llvm_be_assumes {
            disjuncts.push(guard_inv(format!(
                "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) mir_brk (= {} #x0000000000000000))",
                c.to_smt()
            )));
        }
        if mir_be != llvm_be {
            disjuncts.push(guard_inv(
                "(and (not mir_hdr_trap) mir_cond (not mir_step_trap) mir_brk (not mir_brk_exit_trap) (not (= mir_brk_ret llvm_brk_ret)))".into(),
            ));
        }
    } else if has_break {
        disjuncts.push("(not (= mir_exit_trap llvm_exit_trap))".into());
        for c in &llvm_exit_assumes {
            disjuncts.push(format!("(= {} #x0000000000000000)", c.to_smt()));
        }
        if mir_exit != llvm_exit {
            disjuncts.push("(and (not mir_exit_trap) (not (= mir_ret llvm_ret)))".into());
        }
    }

    smt.push_str(&format!("(assert (or {}))\n", disjuncts.join(" ")));
    smt.push_str("(check-sat)\n(get-value (mir_cond llvm_cond mir_ret llvm_ret))\n");

    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new("z3")
            .args(["-smt2", "-in", "-T:30"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("translation validation requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut lines = stdout.lines();
        if check_non_vacuous {
            let pre_sat = lines.next().unwrap_or("").trim();
            if pre_sat == "unsat" {
                return Ok(None);
            }
            if pre_sat != "sat" {
                return Ok(Some(TvStatus::Mismatch {
                    counterexample: format!(
                        "Z3 loop cutpoint precondition satisfiability check was inconclusive (`{}`)",
                        pre_sat
                    ),
                }));
            }
        }
        let first_line = lines.next().unwrap_or("").trim();
        match first_line {
            "unsat" => Ok(Some(TvStatus::ProvedEquivalent)),
            "sat" => {
                let model = lines.collect::<Vec<_>>().join(" ");
                Ok(Some(TvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                }))
            }
            other => Ok(Some(TvStatus::Mismatch {
                counterexample: format!(
                    "Z3 loop cutpoint equivalence check was inconclusive (`{}`)",
                    other
                ),
            })),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(None)
    }
}

