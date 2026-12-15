//! Read-Only Local Alias Detection (Wave 9).
//!
//! Identifies single-block read-only local aliases `y = LoadLocal(x)` (e.g. compiler argument-spill
//! temporaries created before evaluating later `inout` arguments for `param_is_non_escaping_ro`
//! calls) so they avoid unnecessary COW `rc_inc`/`rc_dec` churn while `x` stays untouched.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirVal};

use super::ssa_promote::{inst_dst, visit_inst_uses, visit_term_uses};
use super::types::*;

/// Identifies single-block read-only local aliases `y = LoadLocal(x)` where:
/// - `y` has a single `StoreLocal(y, v)` in `def_bb` storing `v = LoadLocal(x)` (`x != y`,
///   defined earlier in the same `def_bb`, `val_live_local_copy.contains(v)`),
/// - `y` is non-param, non-escaping, non-`__mir_rmw_*`, and `!may_me.contains(y)`,
/// - every `LoadLocal(y)` and every transitively derived projection stays inside `def_bb`
///   at `ii > def_ii` (never crossing block boundaries or terminators), and
/// - `x` is untouched (no store, load, mutation, `inout` writeback, or value use rooted at `x`)
///   throughout `(load_x_ii + 1)..=max_use` (excluding `def_ii` itself).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_ro_local_aliases(
    f: &MirFunction,
    escaping_locals: &BTreeSet<String>,
    may_me: &BTreeSet<String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
) -> BTreeSet<String> {
    let mut res = BTreeSet::new();
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut load_def: BTreeMap<MirVal, (BlockId, usize, &str)> = BTreeMap::new();
    let mut stores_by_local: BTreeMap<&str, Vec<(BlockId, usize, MirVal)>> = BTreeMap::new();
    let mut loads_by_local: BTreeMap<&str, Vec<(BlockId, usize, MirVal)>> = BTreeMap::new();
    let mut blk_by_id: BTreeMap<BlockId, &BasicBlock> = BTreeMap::new();
    let mut val_in_term: BTreeSet<MirVal> = BTreeSet::new();
    let mut val_use_bb: BTreeMap<MirVal, Option<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        blk_by_id.insert(bb.id, bb);
        visit_term_uses(&bb.term, |u| {
            val_in_term.insert(u);
        });
        for (ii, inst) in bb.insts.iter().enumerate() {
            visit_inst_uses(inst, |u| {
                val_use_bb
                    .entry(u)
                    .and_modify(|slot| {
                        if *slot != Some(bb.id) {
                            *slot = None;
                        }
                    })
                    .or_insert(Some(bb.id));
            });
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    load_def.insert(*dst, (bb.id, ii, name.as_str()));
                    loads_by_local
                        .entry(name.as_str())
                        .or_default()
                        .push((bb.id, ii, *dst));
                }
                MirInst::StoreLocal { name, val } => {
                    stores_by_local
                        .entry(name.as_str())
                        .or_default()
                        .push((bb.id, ii, *val));
                }
                _ => {}
            }
        }
    }
    for (&y, stores) in &stores_by_local {
        if stores.len() != 1
            || param_names.contains(y)
            || y.starts_with("__mir_rmw_")
            || escaping_locals.contains(y)
            || may_me.contains(y)
        {
            continue;
        }
        let (def_bb, def_ii, v) = stores[0];
        let Some(&(load_bb, load_x_ii, x)) = load_def.get(&v) else {
            continue;
        };
        if load_bb != def_bb
            || load_x_ii >= def_ii
            || x == y
            || escaping_locals.contains(x)
            || !val_live_local_copy.contains(&v)
        {
            continue;
        }
        let Some(loads) = loads_by_local.get(y) else {
            continue;
        };
        if loads.is_empty() || !loads.iter().all(|&(b, u, _)| b == def_bb && u > def_ii) {
            continue;
        }
        let bb = blk_by_id[&def_bb];
        let mut y_vals: BTreeSet<MirVal> = loads.iter().map(|&(_, _, d)| d).collect();
        let mut ch = true;
        while ch {
            ch = false;
            for inst in &bb.insts {
                match inst {
                    MirInst::FieldLoad { dst, target, .. }
                    | MirInst::TupleLoad { dst, target, .. }
                    | MirInst::EnumFieldLoad { dst, target, .. }
                    | MirInst::LoadIndex { dst, target, .. }
                        if y_vals.contains(target) && y_vals.insert(*dst) =>
                    {
                        ch = true;
                    }
                    _ => {}
                }
            }
        }
        let escapes_bb = y_vals.iter().any(|u| {
            val_in_term.contains(u)
                || val_use_bb
                    .get(u)
                    .is_some_and(|only_bb| *only_bb != Some(def_bb))
        });
        if escapes_bb {
            continue;
        }
        let mut max_use = def_ii;
        for (ii, inst) in bb.insts.iter().enumerate() {
            let mut touches_y = inst_dst(inst).is_some_and(|d| y_vals.contains(&d));
            if !touches_y {
                visit_inst_uses(inst, |u| {
                    if y_vals.contains(&u) {
                        touches_y = true;
                    }
                });
            }
            if touches_y && ii > max_use {
                max_use = ii;
            }
        }
        let mut x_touched = false;
        for (ii, inst) in bb.insts.iter().enumerate() {
            if ii <= load_x_ii || ii > max_use || ii == def_ii {
                continue;
            }
            match inst {
                MirInst::StoreLocal { name, .. } | MirInst::LoadLocal { name, .. }
                    if name == x =>
                {
                    x_touched = true;
                }
                MirInst::StoreIndex { target, .. } if target == x => {
                    x_touched = true;
                }
                MirInst::Call { dst, .. } => {
                    if f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == x))
                    {
                        x_touched = true;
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
                    if inout_slot.as_deref() == Some(x)
                        || inout_field.as_ref().is_some_and(|(s, _)| s == x)
                        || f.call_inout_writebacks
                            .get(dst)
                            .is_some_and(|ps| ps.iter().any(|(_, s)| s == x))
                    {
                        x_touched = true;
                    }
                    if !x_touched {
                        for_each_method_extra_inout_local(
                            f,
                            *dst,
                            *receiver,
                            method,
                            args,
                            sigs,
                            val_ty_names,
                            val_local_origin,
                            |_, s| {
                                if s == x {
                                    x_touched = true;
                                }
                            },
                        );
                    }
                }
                _ => {}
            }
            if !x_touched {
                visit_inst_uses(inst, |u| {
                    if val_local_origin.get(&u).map(String::as_str) == Some(x) {
                        x_touched = true;
                    }
                });
            }
            if x_touched {
                break;
            }
        }
        if !x_touched {
            res.insert(y.to_string());
        }
    }
    res
}
