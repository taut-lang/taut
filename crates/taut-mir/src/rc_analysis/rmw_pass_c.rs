//! Pass C of Zero-CoW RMW Move-Out Analysis: Direct Consuming Field Updates
//! (`root.f = push(root.f, v)`) with Flow-Insensitive Pre-Existing Alias Isolation
//! (`compute_local_alias_vals`) and Single-Predecessor Trap-Guard Chain Support.

use super::rmw_move_out::RmwMoveOutPolicy;
use crate::{BasicBlock, MirFunction, MirInst, MirTerminator, MirVal};
use std::collections::{BTreeMap, BTreeSet};

/// Computes a sound flow-insensitive over-approximation `(alias_vals, alias_slots)` of every SSA
/// value and local slot that may hold a handle, RC projection, container, or raw pointer derived
/// from `root_local` across `block_indices`.
pub fn compute_local_alias_vals(
    mfn: &MirFunction,
    block_indices: &[usize],
    id_to_bi: &BTreeMap<u32, usize>,
    is_val_rc: &dyn Fn(MirVal) -> bool,
    root_local: &str,
) -> (BTreeSet<MirVal>, BTreeSet<String>) {
    let mut alias_slots: BTreeSet<String> = BTreeSet::new();
    alias_slots.insert(root_local.to_string());
    let mut alias_vals: BTreeSet<MirVal> = BTreeSet::new();

    loop {
        let mut changed = false;
        for &bi in block_indices {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. }
                    | MirInst::AddrOfLocal { dst, name, .. } => {
                        if alias_slots.contains(name) && alias_vals.insert(*dst) {
                            changed = true;
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if alias_vals.contains(val) && alias_slots.insert(name.clone()) {
                            changed = true;
                        }
                    }
                    MirInst::FieldLoad { dst, target, .. }
                    | MirInst::LoadIndex { dst, target, .. }
                    | MirInst::TupleLoad { dst, target, .. }
                    | MirInst::EnumFieldLoad { dst, target, .. } => {
                        if alias_vals.contains(target)
                            && is_val_rc(*dst)
                            && alias_vals.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    MirInst::FieldStore { dst, .. }
                    | MirInst::AllocRecord { dst, .. }
                    | MirInst::AllocEnum { dst, .. }
                    | MirInst::AllocTuple { dst, .. }
                    | MirInst::AllocList { dst, .. } => {
                        if crate::verify::inst_uses(inst)
                            .iter()
                            .any(|u| alias_vals.contains(u))
                            && alias_vals.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    MirInst::Call { dst, .. }
                    | MirInst::MethodCall { dst, .. }
                    | MirInst::UnaryOp { dst, .. }
                    | MirInst::BinOp { dst, .. }
                    | MirInst::CastInt { dst, .. }
                    | MirInst::MemLoad { dst, .. } => {
                        if is_val_rc(*dst)
                            && crate::verify::inst_uses(inst)
                                .iter()
                                .any(|u| alias_vals.contains(u))
                            && alias_vals.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            for (tgt, edge_args) in crate::verify::terminator_edges(&bb.term) {
                if let Some(&tbi) = id_to_bi.get(&tgt.0) {
                    for (param, arg) in mfn.blocks[tbi].params.iter().zip(edge_args) {
                        if alias_vals.contains(arg) && alias_vals.insert(param.val) {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    (alias_vals, alias_slots)
}


#[allow(clippy::too_many_arguments)]
pub(super) fn run_pass_c_block(
    mfn: &MirFunction,
    block_indices: &[usize],
    bi: usize,
    bb: &BasicBlock,
    def_idx: &BTreeMap<MirVal, usize>,
    id_to_bi: &BTreeMap<u32, usize>,
    single_trap_pred: &BTreeMap<u32, u32>,
    val_use_counts: &BTreeMap<MirVal, usize>,
    val_local_origin: &BTreeMap<MirVal, String>,
    policy: &RmwMoveOutPolicy<'_>,
    root_alias_cache: &mut BTreeMap<String, (BTreeSet<MirVal>, BTreeSet<String>)>,
    out: &mut BTreeMap<MirVal, Vec<MirVal>>,
) {
    for (i_call, inst) in bb.insts.iter().enumerate() {
        let MirInst::Call {
            dst: call_dst,
            callee,
            args,
            ..
        } = inst
        else {
            continue;
        };
        if args.is_empty() || !(policy.is_consuming_first_arg)(callee) {
            continue;
        }
        let leaf_val = args[0];
        if out.contains_key(&leaf_val) || val_use_counts.get(&leaf_val).copied().unwrap_or(0) != 1 {
            continue;
        }

        let mut load_loc: Option<(usize, usize, Vec<usize>)> = None;
        if let Some(&i_load) = def_idx.get(&leaf_val)
            && i_load < i_call
            && (policy.leaf_supported)(&bb.insts[i_load], &[])
        {
            load_loc = Some((bi, i_load, vec![bi]));
        } else if policy.enable_single_trap_chains {
            let mut chain = vec![bi];
            let mut cur_id = bb.id.0;
            for _ in 0..8 {
                let Some(&pbid) = single_trap_pred.get(&cur_id) else {
                    break;
                };
                let Some(&pbi) = id_to_bi.get(&pbid) else {
                    break;
                };
                chain.push(pbi);
                if let Some((i_load, linst)) = mfn.blocks[pbi]
                    .insts
                    .iter()
                    .enumerate()
                    .find(|(_, li)| matches!(li, MirInst::FieldLoad { dst, .. } if *dst == leaf_val))
                {
                    if (policy.leaf_supported)(linst, &[]) {
                        chain.reverse();
                        load_loc = Some((pbi, i_load, chain));
                    }
                    break;
                }
                cur_id = pbid;
            }
        }
        let Some((load_bi, i_load, chain)) = load_loc else {
            continue;
        };
        let MirInst::FieldLoad { target, field, .. } = &mfn.blocks[load_bi].insts[i_load] else {
            continue;
        };
        let Some(root_local) = mfn.blocks[load_bi].insts[..i_load]
            .iter()
            .rev()
            .find_map(|ri| match ri {
                MirInst::LoadLocal { dst, name, .. } if dst == target => Some(name),
                _ => None,
            })
        else {
            continue;
        };

        let mut found_wb: Option<(usize, usize, usize)> = None;
        for (i_wb, winst) in bb.insts.iter().enumerate().skip(i_call + 1) {
            if let MirInst::FieldStore {
                dst: fs_dst,
                target: wb_t,
                field: wf,
                val: wb_v,
            } = winst
                && wf == field
                && *wb_v == *call_dst
                && let Some(&i_wb_root) = def_idx.get(wb_t)
                && matches!(&bb.insts[i_wb_root], MirInst::LoadLocal { name: ln, .. } if ln == root_local)
                && let Some(rel_store) = bb.insts[i_wb + 1..].iter().take(2).position(|si| {
                    matches!(si, MirInst::StoreLocal { name: sn, val: sv } if sn == root_local && *sv == *fs_dst)
                })
            {
                found_wb = Some((i_wb_root, i_wb, i_wb + 1 + rel_store));
                break;
            }
        }
        let Some((i_wb_root, i_wb, i_wb_store)) = found_wb else {
            continue;
        };

        let (alias_vals, alias_slots) = root_alias_cache
            .entry(root_local.clone())
            .or_insert_with(|| {
                compute_local_alias_vals(mfn, block_indices, id_to_bi, policy.is_val_rc, root_local)
            });
        let check_intervening = |cand_inst: &MirInst| -> bool {
            if crate::verify::inst_uses(cand_inst)
                .iter()
                .any(|u| u == target || alias_vals.contains(u))
            {
                return false;
            }
            match cand_inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. }
                | MirInst::DropLocal { name }
                | MirInst::StoreIndex { target: name, .. }
                | MirInst::RcMove { var: name, .. }
                    if name == root_local || alias_slots.contains(name) =>
                {
                    false
                }
                MirInst::Call { .. }
                | MirInst::MethodCall { .. }
                | MirInst::MemLoad { .. }
                | MirInst::MemStore { .. }
                | MirInst::Unsupported { .. } => false,
                _ => true,
            }
        };

        let mut safe = true;
        if chain.len() == 1 {
            for k in (i_load + 1)..i_wb {
                if k == i_wb_root || k == i_call {
                    continue;
                }
                if !check_intervening(&bb.insts[k]) {
                    safe = false;
                    break;
                }
            }
        } else {
            'chain_check: for (ci_pos, &cbi) in chain.iter().enumerate() {
                let cbb = &mfn.blocks[cbi];
                let start_k = if ci_pos == 0 { i_load + 1 } else { 0 };
                let end_k = if ci_pos + 1 == chain.len() {
                    i_wb
                } else {
                    cbb.insts.len()
                };
                for k in start_k..end_k {
                    if cbi == bi && (k == i_wb_root || k == i_call) {
                        continue;
                    }
                    if !check_intervening(&cbb.insts[k]) {
                        safe = false;
                        break 'chain_check;
                    }
                }
                if ci_pos + 1 < chain.len()
                    && let MirTerminator::Branch {
                        cond,
                        then_args,
                        else_args,
                        ..
                    } = &cbb.term
                    && (cond == target
                        || alias_vals.contains(cond)
                        || then_args
                            .iter()
                            .chain(else_args.iter())
                            .any(|u| u == target || alias_vals.contains(u)))
                {
                    safe = false;
                    break 'chain_check;
                }
            }
        }
        if safe {
            for k in (i_wb + 1)..i_wb_store {
                if !check_intervening(&bb.insts[k]) {
                    safe = false;
                    break;
                }
            }
        }
        if safe
            && !args[1..].iter().any(|a| {
                a == target
                    || alias_vals.contains(a)
                    || val_local_origin.get(a).map(String::as_str) == Some(root_local.as_str())
            })
        {
            out.insert(leaf_val, Vec::new());
        }
    }
}
