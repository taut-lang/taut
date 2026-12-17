//! Unified 3-Way Zero-CoW RMW & Nested `inout` Move-Out Load Analysis.
//!
//! Replaces three independent copies across `taut-kova` (`record_cow.rs`), `taut-llvm`
//! (`opt_passes.rs`), and `taut-codegen` (`rc_passes.rs`) with one canonical fail-closed MIR pass:
//! - **Pass A**: Explicit `MirFunction::inout_move_out_loads` (direct AST -> MIR lowering),
//!   with optional per-block field/index deduplication.
//! - **Pass B**: Lowered-AST RMW temporaries (`__io_val_*` / `__rmw_val_*`) enforcing the
//!   Zero-Hole-Observation Invariant and multi-arg `__io_val_*` field disjointness.
//! - **Pass C** (optional): Direct consuming field updates (`root.f = push(root.f, v)`) enforcing
//!   full flow-insensitive pre-existing alias isolation (`compute_local_alias_vals`) and optional
//!   single-predecessor pure trap-guard chains.

use super::cfg::{compute_single_trap_preds, compute_val_use_counts_in_blocks};
use super::rmw_pass_c::run_pass_c_block;
use crate::{MirFunction, MirInst, MirVal};
use std::collections::{BTreeMap, BTreeSet};

/// Policy callbacks & toggles parameterizing `find_rmw_move_out_loads` for LLVM, JIT, and Kova.
pub struct RmwMoveOutPolicy<'a> {
    /// Returns true if `inst` (`FieldLoad` / `LoadIndex`) with ordered `ancestors` above `target`
    /// is representable as a runtime move-out slot (`taut_rc_take_slot` / Kova `mo_uniq`).
    pub leaf_supported: &'a dyn Fn(&MirInst, &[MirVal]) -> bool,
    /// Returns true if `callee` consumes `args[0]` by ownership (used only when `enable_pass_c`).
    pub is_consuming_first_arg: &'a dyn Fn(&str) -> bool,
    /// Returns true if SSA value `v` holds an RC-managed handle (used by `compute_local_alias_vals`
    /// in Pass C).
    pub is_val_rc: &'a dyn Fn(MirVal) -> bool,
    /// Optional pre-computed `val -> local_name` origin map (Kova passes its direct `LoadLocal`
    /// origin table; LLVM/JIT pass `None` to compute transitive projection origins).
    pub override_val_local_origin: Option<&'a BTreeMap<MirVal, String>>,
    /// Optional pre-computed syntactic use counts per `MirVal`.
    pub precomputed_use_counts: Option<&'a BTreeMap<MirVal, usize>>,
    /// If true, Pass A skips duplicate `(target, field)` `FieldLoad`s and multiple `LoadIndex`es
    /// within the same basic block (Kova KIR invariant).
    pub dedup_pass_a_per_block: bool,
    /// If true, runs Pass C (`root.f = push(root.f, v)` direct consuming field update).
    pub enable_pass_c: bool,
    /// If true, Pass C also spans 1..=8-hop single-predecessor pure trap-guard chains.
    pub enable_single_trap_chains: bool,
}

#[derive(Clone)]
enum LeafKind {
    Field(String),
    Index(MirVal),
}

struct RmwCand {
    leaf_val: MirVal,
    tmp_name: String,
    root_local: String,
    ancestors: Vec<MirVal>,
    leaf_kind: LeafKind,
    i_store: usize,
    i_wb_root: usize,
    i_wb: usize,
}

/// Identifies RC `FieldLoad` / `LoadIndex` leaves eligible for zero-CoW move-out loads,
/// returning `leaf_dst -> ordered ancestor handles [root, ..., parent_of_target]`.
pub fn find_rmw_move_out_loads(
    mfn: &MirFunction,
    block_indices: &[usize],
    policy: &RmwMoveOutPolicy<'_>,
) -> BTreeMap<MirVal, Vec<MirVal>> {
    let mut out: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();

    // Pass A: Explicit `mfn.inout_move_out_loads`.
    if !mfn.inout_move_out_loads.is_empty() {
        for &bi in block_indices {
            let bb = &mfn.blocks[bi];
            let (load_idx_count, field_dup) = if policy.dedup_pass_a_per_block {
                let li_cnt = bb
                    .insts
                    .iter()
                    .filter(|inst| {
                        matches!(inst, MirInst::LoadIndex { dst, .. } if mfn.inout_move_out_loads.contains_key(dst))
                    })
                    .count();
                let mut seen: BTreeSet<(MirVal, String)> = BTreeSet::new();
                let mut dup: BTreeSet<(MirVal, String)> = BTreeSet::new();
                for inst in &bb.insts {
                    if let MirInst::FieldLoad {
                        dst, target, field, ..
                    } = inst
                        && mfn.inout_move_out_loads.contains_key(dst)
                        && !seen.insert((*target, field.clone()))
                    {
                        dup.insert((*target, field.clone()));
                    }
                }
                (li_cnt, dup)
            } else {
                (0, BTreeSet::new())
            };

            for inst in &bb.insts {
                let Some(dst) = (if policy.dedup_pass_a_per_block {
                    match inst {
                        MirInst::FieldLoad {
                            dst, target, field, ..
                        } if mfn.inout_move_out_loads.contains_key(dst)
                            && !field_dup.contains(&(*target, field.clone())) =>
                        {
                            Some(*dst)
                        }
                        MirInst::LoadIndex { dst, .. }
                            if mfn.inout_move_out_loads.contains_key(dst)
                                && load_idx_count <= 1 =>
                        {
                            Some(*dst)
                        }
                        _ => None,
                    }
                } else {
                    crate::verify::inst_def(inst)
                        .map(|(d, _)| d)
                        .filter(|d| mfn.inout_move_out_loads.contains_key(d))
                }) else {
                    continue;
                };
                let ancs = &mfn.inout_move_out_loads[&dst];
                if (policy.leaf_supported)(inst, ancs) {
                    out.insert(dst, ancs.clone());
                }
            }
        }
    }

    let has_rmw_tmp = block_indices.iter().any(|&bi| {
        mfn.blocks[bi].insts.iter().any(|inst| {
            matches!(inst, MirInst::StoreLocal { name, .. }
                if name.starts_with("__io_val_") || name.starts_with("__rmw_val_"))
        })
    });
    let has_consuming_call = policy.enable_pass_c
        && block_indices.iter().any(|&bi| {
            mfn.blocks[bi].insts.iter().any(|inst| {
                matches!(inst, MirInst::Call { callee, args, .. }
                    if !args.is_empty() && (policy.is_consuming_first_arg)(callee))
            })
        });
    if !has_rmw_tmp && !has_consuming_call {
        return out;
    }

    let owned_use_counts;
    let val_use_counts: &BTreeMap<MirVal, usize> = match policy.precomputed_use_counts {
        Some(m) => m,
        None => {
            owned_use_counts = compute_val_use_counts_in_blocks(mfn, block_indices);
            &owned_use_counts
        }
    };

    let owned_origins;
    let val_local_origin: &BTreeMap<MirVal, String> = match policy.override_val_local_origin {
        Some(m) => m,
        None => {
            let mut origins: BTreeMap<MirVal, String> = BTreeMap::new();
            for &bi in block_indices {
                for inst in &mfn.blocks[bi].insts {
                    match inst {
                        MirInst::LoadLocal { dst, name, .. } => {
                            origins.insert(*dst, name.clone());
                        }
                        MirInst::FieldLoad { dst, target, .. }
                        | MirInst::LoadIndex { dst, target, .. }
                        | MirInst::TupleLoad { dst, target, .. }
                        | MirInst::EnumFieldLoad { dst, target, .. } => {
                            if let Some(orig) = origins.get(target).cloned() {
                                origins.insert(*dst, orig);
                            }
                        }
                        _ => {}
                    }
                }
            }
            owned_origins = origins;
            &owned_origins
        }
    };

    let id_to_bi: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let single_trap_pred = if has_consuming_call && policy.enable_single_trap_chains {
        compute_single_trap_preds(mfn, block_indices)
    } else {
        BTreeMap::new()
    };
    let mut root_alias_cache: BTreeMap<String, (BTreeSet<MirVal>, BTreeSet<String>)> =
        BTreeMap::new();

    for &bi in block_indices {
        let bb = &mfn.blocks[bi];
        let mut def_idx: BTreeMap<MirVal, usize> = BTreeMap::new();
        for (ii, inst) in bb.insts.iter().enumerate() {
            let d_opt = match inst {
                MirInst::ConstInt { dst, .. }
                | MirInst::LoadLocal { dst, .. }
                | MirInst::FieldLoad { dst, .. }
                | MirInst::LoadIndex { dst, .. }
                | MirInst::FieldStore { dst, .. } => Some(*dst),
                _ => None,
            };
            if let Some(d) = d_opt {
                def_idx.insert(d, ii);
            }
        }
        let same_idx = |a: MirVal, b: MirVal| -> bool {
            if a == b {
                return true;
            }
            match (
                def_idx.get(&a).map(|&i| &bb.insts[i]),
                def_idx.get(&b).map(|&i| &bb.insts[i]),
            ) {
                (Some(MirInst::ConstInt { val: x, .. }), Some(MirInst::ConstInt { val: y, .. })) => {
                    x == y
                }
                (Some(MirInst::LoadLocal { name: x, .. }), Some(MirInst::LoadLocal { name: y, .. }))
                    if x == y && (x.starts_with("__io_idx_") || x.starts_with("__rmw_idx_")) =>
                {
                    true
                }
                _ => false,
            }
        };

        // Pass B: Lowered-AST RMW temporaries (`__io_val_*` and `__rmw_val_*`).
        if has_rmw_tmp {
            run_pass_b_block(
                mfn,
                bb,
                &def_idx,
                &same_idx,
                val_use_counts,
                val_local_origin,
                policy,
                &mut out,
            );
        }

        // Pass C: Direct consuming field updates (`root.f = push(root.f, v)`).
        if has_consuming_call {
            run_pass_c_block(
                mfn,
                block_indices,
                bi,
                bb,
                &def_idx,
                &id_to_bi,
                &single_trap_pred,
                val_use_counts,
                val_local_origin,
                policy,
                &mut root_alias_cache,
                &mut out,
            );
        }
    }

    out
}

#[allow(clippy::too_many_arguments)]
fn run_pass_b_block(
    mfn: &MirFunction,
    bb: &crate::BasicBlock,
    def_idx: &BTreeMap<MirVal, usize>,
    same_idx: &dyn Fn(MirVal, MirVal) -> bool,
    val_use_counts: &BTreeMap<MirVal, usize>,
    val_local_origin: &BTreeMap<MirVal, String>,
    policy: &RmwMoveOutPolicy<'_>,
    out: &mut BTreeMap<MirVal, Vec<MirVal>>,
) {
    let mut seen_tmp: BTreeSet<String> = BTreeSet::new();
    let mut cands: Vec<RmwCand> = Vec::new();

    for (i_store, inst) in bb.insts.iter().enumerate() {
        let MirInst::StoreLocal { name, val } = inst else {
            continue;
        };
        if !(name.starts_with("__io_val_") || name.starts_with("__rmw_val_")) {
            continue;
        }
        if !seen_tmp.insert(name.clone())
            || out.contains_key(val)
            || val_use_counts.get(val).copied().unwrap_or(0) != 1
        {
            continue;
        }
        let Some(&i_load) = def_idx.get(val) else {
            continue;
        };
        if i_load >= i_store {
            continue;
        }
        let leaf_inst = &bb.insts[i_load];
        let (target, leaf_kind) = match leaf_inst {
            MirInst::FieldLoad { target, field, .. } => (*target, LeafKind::Field(field.clone())),
            MirInst::LoadIndex { target, index, .. } => (*target, LeafKind::Index(*index)),
            _ => continue,
        };

        let mut rev_chain: Vec<MirVal> = Vec::new();
        let mut cur = target;
        let mut root_local_opt: Option<String> = None;
        for _ in 0..16 {
            let Some(&ci) = def_idx.get(&cur) else {
                break;
            };
            if ci >= i_load {
                break;
            }
            match &bb.insts[ci] {
                MirInst::LoadLocal { name: ln, .. } => {
                    rev_chain.push(cur);
                    root_local_opt = Some(ln.clone());
                    break;
                }
                MirInst::FieldLoad { target: t, .. } | MirInst::LoadIndex { target: t, .. } => {
                    rev_chain.push(cur);
                    cur = *t;
                }
                _ => break,
            }
        }
        let Some(root_local) = root_local_opt else {
            continue;
        };
        if root_local == *name {
            continue;
        }
        rev_chain.reverse();
        rev_chain.pop();
        let ancestors = rev_chain;
        if !(policy.leaf_supported)(leaf_inst, &ancestors) {
            continue;
        }

        let mut found_wb: Option<(usize, usize)> = None;
        for (i_wb, winst) in bb.insts.iter().enumerate().skip(i_store + 1) {
            let wb_root_opt = match (&leaf_kind, winst) {
                (
                    LeafKind::Field(lf),
                    MirInst::FieldStore {
                        target: wb_t,
                        field: wf,
                        val: wb_v,
                        ..
                    },
                ) if wf == lf => {
                    let v_is_tmp = def_idx.get(wb_v).is_some_and(|&vi| {
                        vi > i_store
                            && vi < i_wb
                            && matches!(&bb.insts[vi], MirInst::LoadLocal { name: ln, .. } if ln == name)
                    });
                    if !v_is_tmp {
                        None
                    } else {
                        let mut c = *wb_t;
                        let mut ridx: Option<usize> = None;
                        for _ in 0..16 {
                            let Some(&ci) = def_idx.get(&c) else {
                                break;
                            };
                            if ci <= i_store || ci >= i_wb {
                                break;
                            }
                            match &bb.insts[ci] {
                                MirInst::LoadLocal { name: ln, .. } if ln == &root_local => {
                                    ridx = Some(ci);
                                    break;
                                }
                                MirInst::LoadLocal { name: ln, .. }
                                    if ln.starts_with("__mir_rmw_")
                                        || ln.starts_with("__rmw_val_")
                                        || ln.starts_with("__rmw_cur_") =>
                                {
                                    if let Some(iv) =
                                        bb.insts[i_store + 1..ci].iter().rev().find_map(|si| {
                                            match si {
                                                MirInst::StoreLocal { name: sn, val: sv }
                                                    if sn == ln =>
                                                {
                                                    Some(*sv)
                                                }
                                                _ => None,
                                            }
                                        })
                                    {
                                        c = iv;
                                    } else {
                                        break;
                                    }
                                }
                                MirInst::FieldLoad { target: t, .. }
                                | MirInst::LoadIndex { target: t, .. } => c = *t,
                                _ => break,
                            }
                        }
                        ridx
                    }
                }
                (
                    LeafKind::Index(lidx),
                    MirInst::StoreIndex {
                        target: wb_slot,
                        index: widx,
                        val: wb_v,
                        ..
                    },
                ) if same_idx(*widx, *lidx) => {
                    let v_is_tmp = def_idx.get(wb_v).is_some_and(|&vi| {
                        vi > i_store
                            && vi < i_wb
                            && matches!(&bb.insts[vi], MirInst::LoadLocal { name: ln, .. } if ln == name)
                    });
                    if !v_is_tmp {
                        None
                    } else if wb_slot == &root_local {
                        Some(i_wb)
                    } else if wb_slot.starts_with("__mir_rmw_") {
                        if let Some(mut c) =
                            bb.insts[i_store + 1..i_wb].iter().rev().find_map(|si| match si {
                                MirInst::StoreLocal { name: sn, val: sv } if sn == wb_slot => {
                                    Some(*sv)
                                }
                                _ => None,
                            })
                        {
                            let mut ridx = None;
                            for _ in 0..16 {
                                let Some(&ci) = def_idx.get(&c) else {
                                    break;
                                };
                                if ci <= i_store || ci >= i_wb {
                                    break;
                                }
                                match &bb.insts[ci] {
                                    MirInst::LoadLocal { name: ln, .. } if ln == &root_local => {
                                        ridx = Some(ci);
                                        break;
                                    }
                                    MirInst::FieldLoad { target: t, .. }
                                    | MirInst::LoadIndex { target: t, .. } => c = *t,
                                    _ => break,
                                }
                            }
                            ridx
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(i_wb_root) = wb_root_opt {
                if !bb.insts[i_wb_root..i_wb]
                    .iter()
                    .any(|si| matches!(si, MirInst::Call { .. } | MirInst::MethodCall { .. }))
                {
                    found_wb = Some((i_wb_root, i_wb));
                }
                break;
            }
        }
        if let Some((i_wb_root, i_wb)) = found_wb {
            cands.push(RmwCand {
                leaf_val: *val,
                tmp_name: name.clone(),
                root_local,
                ancestors,
                leaf_kind,
                i_store,
                i_wb_root,
                i_wb,
            });
        }
    }

    for (ci, c) in cands.iter().enumerate() {
        let mut overlap_ok = true;
        if c.tmp_name.starts_with("__io_val_") {
            for (cj, o) in cands.iter().enumerate() {
                if ci == cj
                    || !o.tmp_name.starts_with("__io_val_")
                    || o.root_local != c.root_local
                {
                    continue;
                }
                if c.i_store < o.i_wb && o.i_store < c.i_wb {
                    match (&c.leaf_kind, &o.leaf_kind) {
                        (LeafKind::Field(f1), LeafKind::Field(f2))
                            if c.ancestors.is_empty() && o.ancestors.is_empty() && f1 != f2 => {}
                        _ => {
                            overlap_ok = false;
                            break;
                        }
                    }
                }
            }
        }
        if !overlap_ok {
            continue;
        }
        let allow_disjoint_field = match &c.leaf_kind {
            LeafKind::Field(lf) if c.ancestors.is_empty() => Some(lf.as_str()),
            _ => None,
        };
        let mut hole_safe = true;
        for k in (c.i_store + 1)..c.i_wb_root {
            match &bb.insts[k] {
                MirInst::Call { dst, args, .. } => {
                    if mfn
                        .call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == &c.root_local))
                        || args.iter().any(|a| {
                            val_local_origin.get(a).map(String::as_str)
                                == Some(c.root_local.as_str())
                        })
                    {
                        hole_safe = false;
                        break;
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if inout_slot.as_deref() == Some(c.root_local.as_str())
                        || inout_field.as_ref().is_some_and(|(s, _)| s == &c.root_local)
                        || mfn
                            .call_inout_writebacks
                            .get(dst)
                            .is_some_and(|ps| ps.iter().any(|(_, s)| s == &c.root_local))
                        || val_local_origin.get(receiver).map(String::as_str)
                            == Some(c.root_local.as_str())
                        || args.iter().any(|a| {
                            val_local_origin.get(a).map(String::as_str)
                                == Some(c.root_local.as_str())
                        })
                    {
                        hole_safe = false;
                        break;
                    }
                }
                MirInst::LoadLocal {
                    dst: ld, name: ln, ..
                } if ln == &c.root_local => {
                    let Some(lf) = allow_disjoint_field else {
                        hole_safe = false;
                        break;
                    };
                    let ok_use = val_use_counts.get(ld).copied().unwrap_or(0) == 1
                        && bb.insts[k + 1..c.i_wb_root].iter().any(|ui| match ui {
                            MirInst::FieldLoad {
                                target: t,
                                field: f2,
                                ..
                            }
                            | MirInst::FieldStore {
                                target: t,
                                field: f2,
                                ..
                            } => t == ld && f2 != lf,
                            _ => false,
                        });
                    if !ok_use {
                        hole_safe = false;
                        break;
                    }
                }
                MirInst::StoreLocal { name: ln, val: sv } if ln == &c.root_local => {
                    let Some(lf) = allow_disjoint_field else {
                        hole_safe = false;
                        break;
                    };
                    let ok_store = def_idx.get(sv).is_some_and(|&si| {
                        si > c.i_store
                            && si < k
                            && matches!(&bb.insts[si], MirInst::FieldStore { field: f2, .. } if f2 != lf)
                    });
                    if !ok_store {
                        hole_safe = false;
                        break;
                    }
                }
                MirInst::StoreIndex { target: slot, .. } if slot == &c.root_local => {
                    hole_safe = false;
                    break;
                }
                _ => {}
            }
        }
        if hole_safe {
            out.insert(c.leaf_val, c.ancestors.clone());
        }
    }
}

