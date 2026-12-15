//! Pure-SSA Local Promotion, Diamond Select Emission, Raw Memory Lowering & Freeze Elimination.
//! Extracted from `ssa_opt.rs` to keep modules concise (`H15`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::ssa_opt::{BlockChainPlan, ChainStep, SsaLocalMode};
use super::types::*;

/// Compute fail-closed pure-SSA local variable promotions over the fused `BlockChainPlan`.
/// Eliminates redundant `stack_slot.noescape` declarations for read-only params, arm-private
/// swap temporaries, single-chain locals, and textually-ordered dominated single-store locals.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_ssa_locals(
    f: &MirFunction,
    plan: &BlockChainPlan,
    switch_plans: &BTreeMap<BlockId, SwitchPlan>,
    local_tys: &BTreeMap<String, KirScalar>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    exit_free_lists: &BTreeSet<String>,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
) -> BTreeMap<String, SsaLocalMode> {
    let mut result: BTreeMap<String, SsaLocalMode> = BTreeMap::new();
    let n_chains = plan.chains.len();
    if n_chains == 0 {
        return result;
    }
    let blk_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();

    // 1. Disqualify locals that structurally require a stack slot address.
    let mut disqualified: BTreeSet<String> = escaping_locals.clone();
    for pname in inout_param_map.keys() {
        disqualified.insert(pname.clone());
    }
    for lname in exit_free_lists {
        disqualified.insert(lname.clone());
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            disqualified.insert(ln.clone());
        }
    }
    for chain in &plan.chains {
        for step in &chain.steps {
            if let ChainStep::Block(bid) = step {
                for inst in &blk_by_id[bid].insts {
                    match inst {
                        MirInst::StoreIndex { target, .. } => {
                            disqualified.insert(target.clone());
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
                            if let Some(s) = inout_slot {
                                disqualified.insert(s.clone());
                            }
                            if let Some((s, _)) = inout_field {
                                disqualified.insert(s.clone());
                            }
                            if let Some(msig) = resolve_method_sig(
                                sigs,
                                val_ty_names.get(receiver).map(String::as_str),
                                method,
                            ) && msig.inout_indices.contains(&0)
                                && let Some(ln) = val_local_origin.get(receiver)
                            {
                                disqualified.insert(ln.clone());
                            }
                            for_each_method_extra_inout_local(
                                f,
                                *dst,
                                *receiver,
                                method,
                                args,
                                sigs,
                                val_ty_names,
                                val_local_origin,
                                |_, ln| {
                                    disqualified.insert(ln.to_string());
                                },
                            );
                        }
                        MirInst::Call { callee, args, .. } => {
                            // Indirect call via local function-pointer slot (`calls.rs:649`).
                            if local_tys.contains_key(callee) && !sigs.contains_key(callee) {
                                disqualified.insert(callee.clone());
                            }
                            if let Some(csig) = sigs.get(callee) {
                                for (ai, a) in args.iter().enumerate() {
                                    if csig.inout_indices.contains(&ai)
                                        && let Some(ln) = val_local_origin.get(a)
                                    {
                                        disqualified.insert(ln.clone());
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    // DEF-149 RC-safety: if a function mutates any container (`StoreIndex`, `list_pop_shrink`,
    // `list_clear`, `FieldStore`, `pop`, `clear`), keep pointer locals initialized from
    // `LoadIndex` / `FieldLoad` / `EnumFieldLoad` in their stack slot so `StoreLocal`'s
    // `kova_taut_rc_inc` executes BEFORE the container mutation drops the overwritten/popped slot!
    let mut has_container_mut = false;
    let mut borrowed_extract_vals: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadIndex { dst, .. }
                | MirInst::FieldLoad { dst, .. }
                | MirInst::EnumFieldLoad { dst, .. } => {
                    borrowed_extract_vals.insert(*dst);
                }
                MirInst::StoreIndex { .. } | MirInst::FieldStore { .. } => {
                    has_container_mut = true;
                }
                MirInst::Call { callee, .. }
                    if matches!(callee.as_str(), "list_pop_shrink" | "list_clear") =>
                {
                    has_container_mut = true;
                }
                MirInst::MethodCall { method, .. }
                    if matches!(method.as_str(), "pop" | "clear") =>
                {
                    has_container_mut = true;
                }
                _ => {}
            }
        }
    }
    if has_container_mut && !borrowed_extract_vals.is_empty() {
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && borrowed_extract_vals.contains(val)
                    && local_tys.get(name) == Some(&KirScalar::Ptr)
                {
                    disqualified.insert(name.clone());
                }
            }
        }
    }

    // 2. Compute exact dominator sets on the fused chain CFG (`0..n_chains`).
    let mut chain_preds: Vec<Vec<usize>> = vec![Vec::new(); n_chains];
    for (ci, chain) in plan.chains.iter().enumerate() {
        let mut add_edge = |tgt: BlockId| {
            if let Some(&ti) = plan.head_to_chain.get(&tgt) {
                chain_preds[ti].push(ci);
            }
        };
        if let Some(ov) = chain.override_jump {
            add_edge(ov);
        } else if let Some(sp) = switch_plans.get(&chain.tail_block) {
            add_edge(sp.default_bb);
            for (_, tb) in &sp.cases {
                add_edge(*tb);
            }
        } else {
            match &blk_by_id[&chain.tail_block].term {
                MirTerminator::Jump { target, .. } => add_edge(*target),
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    add_edge(*then_bb);
                    add_edge(*else_bb);
                }
                _ => {}
            }
        }
    }
    let dom = compute_chain_dominators(n_chains, &chain_preds);

    // 3. Record per-local read/write events across all fused chains.
    #[derive(Default)]
    struct LocalUsage {
        chains_touched: BTreeSet<usize>,
        read_chains: BTreeSet<usize>,
        /// `(chain_idx, step_idx, is_block_store)` for every write
        writes: Vec<(usize, usize, bool)>,
        /// For each chain, whether the FIRST access in that chain was a read (before any write).
        first_is_read: BTreeMap<usize, bool>,
        /// For a single block-write in `def_chain`, did any read in `def_chain` occur BEFORE it?
        read_before_write_in_chain: BTreeSet<usize>,
    }
    let mut usage: BTreeMap<String, LocalUsage> = BTreeMap::new();

    for (ci, chain) in plan.chains.iter().enumerate() {
        let mut written_in_chain: BTreeSet<String> = BTreeSet::new();
        for (si, step) in chain.steps.iter().enumerate() {
            match step {
                ChainStep::Block(bid) => {
                    for inst in &blk_by_id[bid].insts {
                        match inst {
                            MirInst::LoadLocal { name, .. } => {
                                let u = usage.entry(name.clone()).or_default();
                                u.chains_touched.insert(ci);
                                u.read_chains.insert(ci);
                                u.first_is_read.entry(ci).or_insert(true);
                                if !written_in_chain.contains(name) {
                                    u.read_before_write_in_chain.insert(ci);
                                }
                            }
                            MirInst::StoreLocal { name, .. } => {
                                let u = usage.entry(name.clone()).or_default();
                                u.chains_touched.insert(ci);
                                u.first_is_read.entry(ci).or_insert(false);
                                u.writes.push((ci, si, true));
                                written_in_chain.insert(name.clone());
                            }
                            _ => {}
                        }
                    }
                }
                ChainStep::SelectDiamond {
                    then_bb,
                    else_bb,
                    live_written,
                    needs_old_val,
                    ..
                } => {
                    let live_set: BTreeSet<&str> = live_written.iter().map(String::as_str).collect();
                    // Read-only captures inside diamond arms (not in `live_written`, read before any write in arm)
                    for arm_bid in std::iter::once(*then_bb).chain(*else_bb) {
                        let mut arm_written: BTreeSet<&str> = BTreeSet::new();
                        for inst in &blk_by_id[&arm_bid].insts {
                            match inst {
                                MirInst::LoadLocal { name, .. } => {
                                    if !arm_written.contains(name.as_str())
                                        && !live_set.contains(name.as_str())
                                    {
                                        let u = usage.entry(name.clone()).or_default();
                                        u.chains_touched.insert(ci);
                                        u.read_chains.insert(ci);
                                        u.first_is_read.entry(ci).or_insert(true);
                                        if !written_in_chain.contains(name) {
                                            u.read_before_write_in_chain.insert(ci);
                                        }
                                    }
                                }
                                MirInst::StoreLocal { name, .. } => {
                                    arm_written.insert(name.as_str());
                                }
                                _ => {}
                            }
                        }
                    }
                    // Old-value reads for `needs_old_val` BEFORE writing the `select` outputs
                    for ln in needs_old_val {
                        let u = usage.entry(ln.clone()).or_default();
                        u.chains_touched.insert(ci);
                        u.read_chains.insert(ci);
                        u.first_is_read.entry(ci).or_insert(true);
                        if !written_in_chain.contains(ln) {
                            u.read_before_write_in_chain.insert(ci);
                        }
                    }
                    // Select writebacks for `live_written`
                    for ln in live_written {
                        let u = usage.entry(ln.clone()).or_default();
                        u.chains_touched.insert(ci);
                        u.first_is_read.entry(ci).or_insert(false);
                        u.writes.push((ci, si, false));
                        written_in_chain.insert(ln.clone());
                    }
                }
            }
        }
    }

    let param_idx_map: BTreeMap<String, usize> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, _)| !inout_param_map.values().any(|v| v == pi))
        .map(|(pi, (pn, _))| (pn.clone(), pi))
        .collect();

    for lname in local_tys.keys() {
        if disqualified.contains(lname) {
            continue;
        }
        let u = usage.get(lname);
        if let Some(&pi) = param_idx_map.get(lname) {
            if u.is_none_or(|x| x.writes.is_empty()) {
                result.insert(lname.clone(), SsaLocalMode::ReadOnlyParam(pi));
            }
            continue;
        }
        let Some(u) = u else {
            result.insert(lname.clone(), SsaLocalMode::DeadOrArmPrivate);
            continue;
        };
        if u.chains_touched.is_empty() {
            result.insert(lname.clone(), SsaLocalMode::DeadOrArmPrivate);
            continue;
        }
        if u.chains_touched.len() == 1 {
            let ci = *u.chains_touched.iter().next().unwrap();
            if u.first_is_read.get(&ci) == Some(&false) {
                result.insert(lname.clone(), SsaLocalMode::SingleChain(ci));
                continue;
            }
        }
        if u.writes.len() == 1 {
            let (def_ci, _, is_block_store) = u.writes[0];
            if is_block_store && !u.read_before_write_in_chain.contains(&def_ci) {
                let all_dom_and_ordered = u.read_chains.iter().all(|&use_ci| {
                    use_ci == def_ci || (def_ci < use_ci && dom[use_ci].contains(&def_ci))
                });
                if all_dom_and_ordered {
                    result.insert(lname.clone(), SsaLocalMode::DominatedSingleStore(def_ci));
                }
            }
        }
    }

    result
}

/// Iterative bitset/BTreeSet dominator computation on chain indices `0..n`.
fn compute_chain_dominators(n: usize, preds: &[Vec<usize>]) -> Vec<BTreeSet<usize>> {
    let all: BTreeSet<usize> = (0..n).collect();
    let mut dom: Vec<BTreeSet<usize>> = (0..n)
        .map(|i| {
            if i == 0 {
                let mut s = BTreeSet::new();
                s.insert(0);
                s
            } else {
                all.clone()
            }
        })
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..n {
            if preds[i].is_empty() {
                continue;
            }
            let mut inter = dom[preds[i][0]].clone();
            for &p in &preds[i][1..] {
                inter.retain(|x| dom[p].contains(x));
            }
            inter.insert(i);
            if inter != dom[i] {
                dom[i] = inter;
                changed = true;
            }
        }
    }
    dom
}

pub(crate) fn inst_dst(inst: &MirInst) -> Option<MirVal> {
    match inst {
        MirInst::ConstInt { dst, .. }
        | MirInst::ConstFloat { dst, .. }
        | MirInst::ConstBool { dst, .. }
        | MirInst::ConstText { dst, .. }
        | MirInst::ConstCStr { dst, .. }
        | MirInst::ConstUnit { dst }
        | MirInst::LoadLocal { dst, .. }
        | MirInst::AllocTuple { dst, .. }
        | MirInst::TupleLoad { dst, .. }
        | MirInst::AllocRecord { dst, .. }
        | MirInst::FieldLoad { dst, .. }
        | MirInst::FieldStore { dst, .. }
        | MirInst::AllocEnum { dst, .. }
        | MirInst::AllocList { dst, .. }
        | MirInst::LoadIndex { dst, .. }
        | MirInst::EnumTagEq { dst, .. }
        | MirInst::EnumFieldLoad { dst, .. }
        | MirInst::UnaryOp { dst, .. }
        | MirInst::BinOp { dst, .. }
        | MirInst::CastInt { dst, .. }
        | MirInst::AddrOfLocal { dst, .. }
        | MirInst::MemLoad { dst, .. }
        | MirInst::Call { dst, .. }
        | MirInst::MethodCall { dst, .. } => Some(*dst),
        MirInst::StoreLocal { .. }
        | MirInst::StoreIndex { .. }
        | MirInst::MemStore { .. }
        | MirInst::RcMove { .. }
        | MirInst::DropLocal { .. }
        | MirInst::Trap { .. }
        | MirInst::Unsupported { .. } => None,
    }
}

pub(crate) fn visit_inst_uses(inst: &MirInst, mut f: impl FnMut(MirVal)) {
    match inst {
        MirInst::StoreLocal { val, .. } => f(*val),
        MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
            for e in elems {
                f(*e);
            }
        }
        MirInst::TupleLoad { target, .. }
        | MirInst::FieldLoad { target, .. }
        | MirInst::EnumTagEq { target, .. }
        | MirInst::EnumFieldLoad { target, .. } => f(*target),
        MirInst::AllocRecord { fields, .. } => {
            for (_, v) in fields {
                f(*v);
            }
        }
        MirInst::FieldStore { target, val, .. } => {
            f(*target);
            f(*val);
        }
        MirInst::AllocEnum { fields, .. } => {
            for v in fields {
                f(*v);
            }
        }
        MirInst::LoadIndex { target, index, .. } => {
            f(*target);
            f(*index);
        }
        MirInst::StoreIndex { index, val, .. } => {
            f(*index);
            f(*val);
        }
        MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => f(*operand),
        MirInst::BinOp { lhs, rhs, .. } => {
            f(*lhs);
            f(*rhs);
        }
        MirInst::MemLoad { ptr, .. } => f(*ptr),
        MirInst::MemStore { ptr, val, .. } => {
            f(*ptr);
            f(*val);
        }
        MirInst::Call { args, .. } => {
            for a in args {
                f(*a);
            }
        }
        MirInst::MethodCall { receiver, args, .. } => {
            f(*receiver);
            for a in args {
                f(*a);
            }
        }
        _ => {}
    }
}

pub(crate) fn visit_term_uses(term: &MirTerminator, mut f: impl FnMut(MirVal)) {
    match term {
        MirTerminator::Jump { args, .. } => {
            for a in args {
                f(*a);
            }
        }
        MirTerminator::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            f(*cond);
            for a in then_args.iter().chain(else_args.iter()) {
                f(*a);
            }
        }
        MirTerminator::Return(Some(v)) => f(*v),
        _ => {}
    }
}

/// Emit a pure, non-trapping `SelectDiamond` inline inside the current KIR basic block,
/// converting `if cond { then_bb } [else { else_bb }]` into branchless KIR `select.<ty>`
/// instructions with ZERO temporary stack slots for arm-private variables!
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_select_diamond(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    blk_by_id: &BTreeMap<BlockId, &BasicBlock>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    local_tys: &BTreeMap<String, KirScalar>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    ssa_local_vals: &mut BTreeMap<String, (String, KirScalar)>,
    ssa_locals: &BTreeMap<String, SsaLocalMode>,
    local_cmp_origin: &mut BTreeMap<String, (MirVal, MirVal)>,
    nsw_ops: &mut usize,
    cond: MirVal,
    invert_cond: bool,
    then_bb: BlockId,
    else_bb: Option<BlockId>,
    live_written: &[String],
    needs_old_val: &BTreeSet<String>,
) -> Result<(), String> {
    let mut creg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(cond),
        emitted_tys.get(&cond).copied().unwrap_or(KirScalar::I1),
        KirScalar::I1,
    );
    if invert_cond {
        let one = next_tmp("done");
        let inv = next_tmp("dinv");
        let _ = writeln!(body_out, "    {} = const.i1 1", one);
        let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", inv, creg, one);
        creg = inv;
    }

    // Helper: read current value of a local variable BEFORE/OUTSIDE arm overlay.
    let read_outer = |name: &str,
                      out: &mut String,
                      nt: &mut dyn FnMut(&str) -> String,
                      ssa_vals: &BTreeMap<String, (String, KirScalar)>|
     -> Result<(String, KirScalar), String> {
        if let Some((r, ty)) = ssa_vals.get(name) {
            return Ok((r.clone(), *ty));
        }
        if let Some((sreg, lty)) = slot_regs.get(name) {
            let lv = nt("dold");
            let _ = writeln!(out, "    {} = load.{} {}, align {}", lv, lty.kir_name(), sreg, lty.align());
            return Ok((lv, *lty));
        }
        Err(format!("Kova backend: diamond read of unknown local `{}`", name))
    };

    // 1. Capture pre-diamond values for every live-written local that needs its old value.
    let mut old_vals: BTreeMap<String, (String, KirScalar)> = BTreeMap::new();
    for ln in live_written {
        if needs_old_val.contains(ln) {
            let ov = read_outer(ln, body_out, next_tmp, ssa_local_vals)?;
            old_vals.insert(ln.clone(), ov);
        }
    }

    // 2. Emit pure instructions of one arm with an isolated `arm_env` local overlay.
    let emit_arm = |arm_bid: BlockId,
                        out: &mut String,
                        nt: &mut dyn FnMut(&str) -> String,
                        ub: &mut bool,
                        em_tys: &mut BTreeMap<MirVal, KirScalar>,
                        ssa_vals: &BTreeMap<String, (String, KirScalar)>,
                        nsw: &mut usize|
     -> Result<BTreeMap<String, (String, KirScalar)>, String> {
        let mut arm_env: BTreeMap<String, (String, KirScalar)> = old_vals.clone();
        for inst in &blk_by_id[&arm_bid].insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    let _ = writeln!(out, "    {} = const.i64 {}", reg_name(*dst), val);
                    em_tys.insert(*dst, KirScalar::I64);
                }
                MirInst::ConstFloat { dst, val } => {
                    let _ = writeln!(out, "    {} = const.f64 {}", reg_name(*dst), val.to_bits() as i64);
                    em_tys.insert(*dst, KirScalar::F64);
                }
                MirInst::ConstBool { dst, val } => {
                    let _ = writeln!(out, "    {} = const.i1 {}", reg_name(*dst), if *val { 1 } else { 0 });
                    em_tys.insert(*dst, KirScalar::I1);
                }
                MirInst::ConstUnit { dst } => {
                    let _ = writeln!(out, "    {} = const.i64 0", reg_name(*dst));
                    em_tys.insert(*dst, KirScalar::I64);
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    let (src_reg, src_ty) = if let Some(pair) = arm_env.get(name) {
                        pair.clone()
                    } else {
                        read_outer(name, out, nt, ssa_vals)?
                    };
                    let dty = val_tys.get(dst).copied().unwrap_or(src_ty);
                    let co = coerce_reg(out, &mut |p| nt(p), ub, src_reg, src_ty, dty);
                    let _ = writeln!(out, "    {} = freeze.{} {}", reg_name(*dst), dty.kir_name(), co);
                    em_tys.insert(*dst, dty);
                }
                MirInst::StoreLocal { name, val } => {
                    let lty = local_tys
                        .get(name)
                        .copied()
                        .or_else(|| em_tys.get(val).copied())
                        .unwrap_or(KirScalar::I64);
                    let have = em_tys.get(val).copied().unwrap_or(lty);
                    let vreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*val), have, lty);
                    arm_env.insert(name.clone(), (vreg, lty));
                }
                MirInst::UnaryOp { dst, op, operand, .. } => match op.as_str() {
                    "Neg" => {
                        let is_fp = val_tys.get(dst) == Some(&KirScalar::F64)
                            || em_tys.get(operand) == Some(&KirScalar::F64);
                        if is_fp {
                            let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let _ = writeln!(out, "    {} = fneg.f64 {}", reg_name(*dst), oreg);
                            em_tys.insert(*dst, KirScalar::F64);
                        } else {
                            let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            *nsw += 1;
                            let _ = writeln!(out, "    {} = neg.nsw.i64 {}", reg_name(*dst), oreg);
                            em_tys.insert(*dst, KirScalar::I64);
                        }
                    }
                    "Not" => {
                        let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::I1), KirScalar::I1);
                        let one = nt("one");
                        let _ = writeln!(out, "    {} = const.i1 1", one);
                        let _ = writeln!(out, "    {} = xor.i1 {}, {}", reg_name(*dst), oreg, one);
                        em_tys.insert(*dst, KirScalar::I1);
                    }
                    "BitNot" => {
                        let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let m1 = nt("m1");
                        let _ = writeln!(out, "    {} = const.i64 -1", m1);
                        let _ = writeln!(out, "    {} = xor.i64 {}, {}", reg_name(*dst), oreg, m1);
                        em_tys.insert(*dst, KirScalar::I64);
                    }
                    other => return Err(format!("Kova backend: unsupported diamond unary op `{}`", other)),
                },
                MirInst::BinOp { dst, op, lhs, rhs, ty, proved_no_overflow, .. } => {
                    let lt = em_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                    let rt = em_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                    let is_fp = lt == KirScalar::F64 || rt == KirScalar::F64;
                    let dreg = reg_name(*dst);
                    match op.as_str() {
                        "Add" | "Sub" | "Mul" if is_fp => {
                            let m = match op.as_str() { "Add" => "fadd", "Sub" => "fsub", _ => "fmul" };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::F64);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::F64);
                            let _ = writeln!(out, "    {} = {}.f64 {}, {}", dreg, m, lc, rc);
                            em_tys.insert(*dst, KirScalar::F64);
                        }
                        "Add" | "Sub" | "Mul" => {
                            let m = match op.as_str() { "Add" => "add", "Sub" => "sub", _ => "mul" };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::I64);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::I64);
                            let width = ty.int_spec();
                            match (width, *proved_no_overflow) {
                                (None | Some((64, true)), true) => {
                                    *nsw += 1;
                                    let _ = writeln!(out, "    {} = {}.nsw.i64 {}, {}", dreg, m, lc, rc);
                                }
                                (Some((64, false)), true) => {
                                    *nsw += 1;
                                    let _ = writeln!(out, "    {} = {}.nuw.i64 {}, {}", dreg, m, lc, rc);
                                }
                                _ => {
                                    let _ = writeln!(out, "    {} = {}.i64 {}, {}", dreg, m, lc, rc);
                                }
                            }
                            em_tys.insert(*dst, KirScalar::I64);
                        }
                        "BitAnd" | "BitOr" | "BitXor" => {
                            let m = match op.as_str() { "BitAnd" => "and", "BitOr" => "or", _ => "xor" };
                            let bty = if lt == KirScalar::I1 && rt == KirScalar::I1 { KirScalar::I1 } else { KirScalar::I64 };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, bty);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, bty);
                            let _ = writeln!(out, "    {} = {}.{} {}, {}", dreg, m, bty.kir_name(), lc, rc);
                            em_tys.insert(*dst, bty);
                        }
                        "And" | "Or" => {
                            let m = if op == "And" { "and" } else { "or" };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::I1);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::I1);
                            let _ = writeln!(out, "    {} = {}.i1 {}, {}", dreg, m, lc, rc);
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        "Implies" => {
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::I1);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::I1);
                            let one = nt("one");
                            let nl = nt("notl");
                            let _ = writeln!(out, "    {} = const.i1 1", one);
                            let _ = writeln!(out, "    {} = xor.i1 {}, {}", nl, lc, one);
                            let _ = writeln!(out, "    {} = or.i1 {}, {}", dreg, nl, rc);
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" if is_fp => {
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::F64);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::F64);
                            if op == "Ne" {
                                let eq_r = nt("feq");
                                let one = nt("one");
                                let _ = writeln!(out, "    {} = fcmp.oeq.i1 {}, {}", eq_r, lc, rc);
                                let _ = writeln!(out, "    {} = const.i1 1", one);
                                let _ = writeln!(out, "    {} = xor.i1 {}, {}", dreg, eq_r, one);
                            } else {
                                let p = match op.as_str() { "Eq" => "oeq", "Lt" => "olt", "Le" => "ole", "Gt" => "ogt", _ => "oge" };
                                let _ = writeln!(out, "    {} = fcmp.{}.i1 {}, {}", dreg, p, lc, rc);
                            }
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                            let p = match op.as_str() {
                                "Eq" => "eq", "Ne" => "ne", "Lt" => "slt", "Le" => "sle", "Gt" => "sgt",
                                "Ge" => "sge", "ULt" => "ult", "ULe" => "ule", "UGt" => "ugt", _ => "uge",
                            };
                            let cty = if lt == KirScalar::I1 && rt == KirScalar::I1 && matches!(op.as_str(), "Eq" | "Ne") {
                                KirScalar::I1
                            } else {
                                KirScalar::I64
                            };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, cty);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, cty);
                            let _ = writeln!(out, "    {} = icmp.{}.i1 {}, {}", dreg, p, lc, rc);
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        other => return Err(format!("Kova backend: unsupported diamond binop `{}`", other)),
                    }
                }
                MirInst::CastInt { dst, operand, bits, signed } => {
                    let oty = em_tys.get(operand).copied().unwrap_or(KirScalar::I64);
                    if oty == KirScalar::F64 {
                        let _ = writeln!(out, "    {} = fptosi.i64 {}", reg_name(*dst), reg_name(*operand));
                    } else {
                        let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), oty, KirScalar::I64);
                        match *bits {
                            64 => {
                                let _ = writeln!(out, "    {} = freeze.i64 {}", reg_name(*dst), oreg);
                            }
                            8 | 16 | 32 => {
                                let tr = nt("tr");
                                let ext_op = if *signed { "sext" } else { "zext" };
                                let _ = writeln!(out, "    {} = trunc.i{} {}", tr, bits, oreg);
                                let _ = writeln!(out, "    {} = {}.i64 {}", reg_name(*dst), ext_op, tr);
                            }
                            other => return Err(format!("Kova backend: unsupported diamond CastInt bits {}", other)),
                        }
                    }
                    em_tys.insert(*dst, KirScalar::I64);
                }
                MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
                other => return Err(format!("Kova backend: unexpected inst in diamond arm: {:?}", other)),
            }
        }
        Ok(arm_env)
    };

    let then_env = emit_arm(then_bb, body_out, next_tmp, used_bcast, emitted_tys, ssa_local_vals, nsw_ops)?;
    let else_env = if let Some(eb) = else_bb {
        emit_arm(eb, body_out, next_tmp, used_bcast, emitted_tys, ssa_local_vals, nsw_ops)?
    } else {
        old_vals.clone()
    };

    // 3. Merge every live-written local with a single branchless `select.<ty>`.
    for ln in live_written {
        let lty = local_tys.get(ln).copied().unwrap_or(KirScalar::I64);
        let (tr, tty) = then_env
            .get(ln)
            .or_else(|| old_vals.get(ln))
            .cloned()
            .ok_or_else(|| format!("Kova backend: diamond missing then val for `{}`", ln))?;
        let (er, ety) = else_env
            .get(ln)
            .or_else(|| old_vals.get(ln))
            .cloned()
            .ok_or_else(|| format!("Kova backend: diamond missing else val for `{}`", ln))?;
        let tco = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, tr, tty, lty);
        let eco = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, er, ety, lty);
        let sel = next_tmp("dsel");
        let _ = writeln!(
            body_out,
            "    {} = select.{} {}, {}, {}",
            sel,
            lty.kir_name(),
            creg,
            tco,
            eco
        );
        if ssa_locals.contains_key(ln) {
            ssa_local_vals.insert(ln.clone(), (sel, lty));
        } else if let Some((sreg, _)) = slot_regs.get(ln) {
            let _ = writeln!(body_out, "    store {}, {}, align {}", sreg, sel, lty.align());
        }
        local_cmp_origin.remove(ln);
    }

    Ok(())
}

/// Lower D-37 width-typed `MirInst::MemLoad` to native KIR `load[.volatile].<ty>`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mem_load_kir(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    ptr: MirVal,
    width_bytes: u8,
    signed: bool,
    is_float: bool,
    is_bool: bool,
    volatile: bool,
) {
    let preg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(ptr),
        emitted_tys.get(&ptr).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    let vflag = if volatile { ".volatile" } else { "" };
    if is_float && width_bytes == 4 {
        let raw_f = next_tmp("mlf32");
        let _ = writeln!(body_out, "    {} = load{}.f32 {}, align 4", raw_f, vflag, preg);
        let _ = writeln!(body_out, "    {} = fext.f64 {}", reg_name(dst), raw_f);
        emitted_tys.insert(dst, KirScalar::F64);
    } else if is_float {
        let _ = writeln!(body_out, "    {} = load{}.f64 {}, align 8", reg_name(dst), vflag, preg);
        emitted_tys.insert(dst, KirScalar::F64);
    } else if is_bool {
        let b = next_tmp("mlb");
        let bi = next_tmp("mlbi");
        let z = next_tmp("mlz");
        let _ = writeln!(body_out, "    {} = load{}.i8 {}, align 1", b, vflag, preg);
        let _ = writeln!(body_out, "    {} = zext.i64 {}", bi, b);
        let _ = writeln!(body_out, "    {} = const.i64 0", z);
        let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(dst), bi, z);
        emitted_tys.insert(dst, KirScalar::I1);
    } else if matches!(width_bytes, 1 | 2 | 4) {
        let bits = (width_bytes as usize) * 8;
        let ext_op = if signed { "sext" } else { "zext" };
        let raw_i = next_tmp("mli");
        let _ = writeln!(body_out, "    {} = load{}.i{} {}, align {}", raw_i, vflag, bits, preg, width_bytes);
        let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(dst), ext_op, raw_i);
        emitted_tys.insert(dst, KirScalar::I64);
    } else {
        let _ = writeln!(body_out, "    {} = load{}.i64 {}, align 8", reg_name(dst), vflag, preg);
        emitted_tys.insert(dst, KirScalar::I64);
    }
}

/// Lower D-37 width-typed `MirInst::MemStore` to native KIR `store[.volatile]`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mem_store_kir(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    ptr: MirVal,
    val: MirVal,
    width_bytes: u8,
    is_float: bool,
    volatile: bool,
) {
    let preg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(ptr),
        emitted_tys.get(&ptr).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    let vty = emitted_tys.get(&val).copied().unwrap_or(KirScalar::I64);
    let vflag = if volatile { ".volatile" } else { "" };
    if is_float && width_bytes == 4 {
        let fv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::F64);
        let f32_v = next_tmp("msf32");
        let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", f32_v, fv);
        let _ = writeln!(body_out, "    store{} {}, {}, align 4", vflag, preg, f32_v);
    } else if is_float {
        let fv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::F64);
        let _ = writeln!(body_out, "    store{} {}, {}, align 8", vflag, preg, fv);
    } else if matches!(width_bytes, 1 | 2 | 4) {
        let bits = (width_bytes as usize) * 8;
        let iv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::I64);
        let tr = next_tmp("mstr");
        let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, iv);
        let _ = writeln!(body_out, "    store{} {}, {}, align {}", vflag, preg, tr, width_bytes);
    } else {
        let iv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::I64);
        let _ = writeln!(body_out, "    store{} {}, {}, align 8", vflag, preg, iv);
    }
}

/// Eliminate pure SSA identity copy instructions (`%dst = freeze.<ty> %src`) within a single
/// emitted KIR function body by substituting `%dst -> %src` in all subsequent instructions.
///
/// Soundness: every `freeze` emitted by the Taut -> Kova lowering has identical source/dest
/// KIR scalar type and follows strict textual def-before-use SSA order. Eliminating them removes
/// redundant AArch64 `mov` instructions and preserves Kova shrink-wrapping, CSE, and LSR.
pub(crate) fn eliminate_kir_freezes(fn_text: &str) -> String {
    let mut aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut out = String::with_capacity(fn_text.len());
    for line in fn_text.split_inclusive('\n') {
        let trimmed = line.trim();
        if let Some((lhs_raw, rhs_raw)) = trimmed.split_once(" = ") {
            let lhs = lhs_raw.trim();
            if lhs.starts_with('%') && rhs_raw.starts_with("freeze.") {
                let mut parts = rhs_raw.split_whitespace();
                let _op = parts.next();
                if let (Some(src), None) = (parts.next(), parts.next())
                    && src.starts_with('%')
                {
                    let root = aliases.get(src).cloned().unwrap_or_else(|| src.to_string());
                    aliases.insert(lhs.to_string(), root);
                    continue;
                }
            }
            if !aliases.is_empty() {
                // Only rewrite `%reg` tokens on the RHS of `lhs = rhs`
                if let Some(eq_idx) = line.find(" = ") {
                    out.push_str(&line[..eq_idx + 3]);
                    rewrite_kir_regs(&line[eq_idx + 3..], &aliases, &mut out);
                    continue;
                }
            }
            out.push_str(line);
        } else if !aliases.is_empty()
            && !trimmed.starts_with("fn")
            && !trimmed.ends_with(':')
            && trimmed != "}"
        {
            rewrite_kir_regs(line, &aliases, &mut out);
        } else {
            out.push_str(line);
        }
    }
    out
}

fn rewrite_kir_regs(s: &str, aliases: &BTreeMap<String, String>, out: &mut String) {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut last = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
            }
            let tok = &s[start..i];
            if let Some(rep) = aliases.get(tok) {
                out.push_str(&s[last..start]);
                out.push_str(rep);
                last = i;
            }
        } else {
            i += 1;
        }
    }
    out.push_str(&s[last..]);
}
