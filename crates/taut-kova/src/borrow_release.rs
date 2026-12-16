//! Read-Only Local Alias Detection (Wave 9).
//!
//! Identifies single-block read-only local aliases `y = LoadLocal(x)` (e.g. compiler argument-spill
//! temporaries created before evaluating later `inout` arguments for `param_is_non_escaping_ro`
//! calls) so they avoid unnecessary COW `rc_inc`/`rc_dec` churn while `x` stays untouched.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::rc_cleanup::{FreshCowTempPlan, is_fresh_cow_method};
use super::reclaim::{builtin_arg_is_non_escaping_ro, builtin_method_arg_is_non_escaping_ro};
use super::ssa_promote::{inst_dst, visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::is_non_escaping_readonly_sig;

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

/// Shared borrowing-instruction classification used by `validate.rs::compute_live_local_copies`,
/// `rec_rc.rs::compute_rec_rc_plan`, and `rc_cleanup.rs::compute_fresh_cow_temp_plan` so borrowed
/// projections, raw data pointers (`bytes_ptr`/`list_data_ptr`/`text_cstr_ptr`/`__kova_*`),
/// pointer arithmetic (`__ptr_add`/`wrapping_add`/`Add`/`Sub`), and integer-address casts never
/// lose their owning parent allocation.
#[derive(Debug, Clone, Copy)]
pub(crate) enum BorrowInstKind {
    /// Pointer-producing projection (`FieldLoad`/`TupleLoad`/`EnumFieldLoad`/`LoadIndex`).
    /// Only borrows heap storage when `dst` is `KirScalar::Ptr`.
    PtrProjection { dst: MirVal, parent: MirVal },
    /// Raw interior/data pointer extraction (`bytes_ptr`, `list_data_ptr`, `text_cstr_ptr`,
    /// `ptr_of`, `mut_ptr_of`, `as_ptr`, `as_cstr_ptr`, etc.). Preserves parent provenance even
    /// when `dst` is lowered to `i64`.
    RawPtrDerive { dst: MirVal, parent: MirVal },
    /// Pointer arithmetic or pointer/integer cast (`__ptr_add`, `ptr_add`, `ptr_offset`,
    /// `wrapping_add`, `wrapping_sub`, `CastInt`, `BinOp(Add|Sub|BitAnd|BitOr)`). Preserves
    /// parent provenance whenever a source operand is already `raw_ptr_derived` (or when `dst`
    /// itself is `KirScalar::Ptr` for pointer casts/offsets).
    PtrArithOrCast {
        dst: MirVal,
        srcs: [Option<MirVal>; 2],
        is_explicit_ptr_op: bool,
    },
}

/// Classify a single MIR instruction for borrowed pointer / provenance propagation.
pub(crate) fn classify_borrow_inst(inst: &MirInst) -> Option<BorrowInstKind> {
    match inst {
        MirInst::FieldLoad { dst, target, .. }
        | MirInst::TupleLoad { dst, target, .. }
        | MirInst::EnumFieldLoad { dst, target, .. }
        | MirInst::LoadIndex { dst, target, .. } => Some(BorrowInstKind::PtrProjection {
            dst: *dst,
            parent: *target,
        }),
        MirInst::Call {
            dst, callee, args, ..
        } => match callee.as_str() {
            "__closure_get" | "__cell_get" | "cell_get" if !args.is_empty() => {
                Some(BorrowInstKind::PtrProjection {
                    dst: *dst,
                    parent: args[0],
                })
            }
            "bytes_ptr"
            | "__kova_bytes_data_ptr"
            | "kova_taut_bytes_data_ptr"
            | "list_data_ptr"
            | "__kova_list_data_ptr"
            | "kova_taut_list_data_ptr"
            | "text_cstr_ptr"
            | "__kova_text_cstr_ptr"
            | "kova_taut_text_cstr_ptr"
            | "ptr_of"
            | "mut_ptr_of"
            | "raw_ptr_of"
            | "addr_of"
            | "__raw_ptr_of"
            | "Ptr.of"
            | "MutPtr.of"
            | "as_ptr"
            | "as_mut_ptr"
            | "as_cstr_ptr"
            | "raw_addr"
            | "ptr_cast"
                if !args.is_empty() =>
            {
                Some(BorrowInstKind::RawPtrDerive {
                    dst: *dst,
                    parent: args[0],
                })
            }
            "__ptr_add" | "ptr_add" | "__mir_ptr_add" | "ptr_offset" if !args.is_empty() => {
                Some(BorrowInstKind::PtrArithOrCast {
                    dst: *dst,
                    srcs: [Some(args[0]), args.get(1).copied()],
                    is_explicit_ptr_op: true,
                })
            }
            "__mir_to_int" | "__mir_to_uint" if !args.is_empty() => {
                Some(BorrowInstKind::PtrArithOrCast {
                    dst: *dst,
                    srcs: [Some(args[0]), None],
                    is_explicit_ptr_op: false,
                })
            }
            "wrapping_add" | "wrapping_sub" if args.len() >= 2 => {
                Some(BorrowInstKind::PtrArithOrCast {
                    dst: *dst,
                    srcs: [Some(args[0]), Some(args[1])],
                    is_explicit_ptr_op: false,
                })
            }
            c if !args.is_empty()
                && (c.ends_with("__as_ptr")
                    || c.ends_with("__as_mut_ptr")
                    || c.ends_with("__as_cstr_ptr")
                    || c.ends_with("__data_ptr")
                    || c.ends_with("__raw_addr")) =>
            {
                Some(BorrowInstKind::RawPtrDerive {
                    dst: *dst,
                    parent: args[0],
                })
            }
            c if args.len() >= 2
                && (c.ends_with("__wrapping_add")
                    || c.ends_with("__wrapping_sub")
                    || c.ends_with("__offset")) =>
            {
                Some(BorrowInstKind::PtrArithOrCast {
                    dst: *dst,
                    srcs: [Some(args[0]), Some(args[1])],
                    is_explicit_ptr_op: c.ends_with("__offset"),
                })
            }
            _ => None,
        },
        MirInst::MethodCall {
            dst,
            receiver,
            method,
            args,
            ..
        } => match method.as_str() {
            "as_ptr"
            | "as_mut_ptr"
            | "as_cstr_ptr"
            | "ptr"
            | "mut_ptr"
            | "raw_addr"
            | "addr"
            | "cast" => Some(BorrowInstKind::RawPtrDerive {
                dst: *dst,
                parent: *receiver,
            }),
            "offset" | "add" | "sub" => Some(BorrowInstKind::PtrArithOrCast {
                dst: *dst,
                srcs: [Some(*receiver), args.first().copied()],
                is_explicit_ptr_op: true,
            }),
            "wrapping_add" | "wrapping_sub" => Some(BorrowInstKind::PtrArithOrCast {
                dst: *dst,
                srcs: [Some(*receiver), args.first().copied()],
                is_explicit_ptr_op: false,
            }),
            _ => None,
        },
        MirInst::CastInt { dst, operand, .. } => Some(BorrowInstKind::PtrArithOrCast {
            dst: *dst,
            srcs: [Some(*operand), None],
            is_explicit_ptr_op: false,
        }),
        MirInst::BinOp {
            dst, op, lhs, rhs, ..
        } if matches!(op.as_str(), "Add" | "Sub" | "BitAnd" | "BitOr") => {
            Some(BorrowInstKind::PtrArithOrCast {
                dst: *dst,
                srcs: [Some(*lhs), Some(*rhs)],
                is_explicit_ptr_op: false,
            })
        }
        _ => None,
    }
}

/// Resolve the callee `FnSig` for a `MirInst::Call`, including statically known
/// `__call_closure(clo, a1, ...)` calls whose `args[0]` has nominal type `Closure[csym]`.
/// Because closure functions take `(env, a1, ...)`, `args[ai]` maps 1:1 to `csig` param `ai`.
fn resolve_call_or_closure_sig<'a>(
    callee: &str,
    args: &[MirVal],
    sigs: &'a BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
) -> Option<&'a FnSig> {
    if callee == "__call_closure" {
        let clo = args.first()?;
        let tn = val_ty_names.get(clo)?;
        let csym = super::types::extract_generic_arg(tn, "Closure", 0)?;
        return sigs.get(&csym);
    }
    sigs.get(callee)
}

/// If `inst` is a `Call` or `MethodCall` to a function/method whose `raw_ptr_return_param_mask`
/// indicates it may return a raw interior/data pointer derived from one or more arguments, returns
/// `Some((dst, parent_arg_vals))`. Shared across `reclaim.rs`, `validate.rs`, `borrow_release.rs`,
/// and `rec_rc.rs`.
pub(crate) fn raw_ptr_return_parents(
    inst: &MirInst,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
) -> Option<(MirVal, Vec<MirVal>)> {
    match inst {
        MirInst::Call {
            dst, callee, args, ..
        } => {
            let csig = resolve_call_or_closure_sig(callee, args, sigs, val_ty_names)?;
            if csig.raw_ptr_return_param_mask == 0 {
                return None;
            }
            let ps: Vec<MirVal> = args
                .iter()
                .enumerate()
                .filter(|(ai, _)| csig.param_returns_raw_ptr(*ai))
                .map(|(_, &a)| a)
                .collect();
            (!ps.is_empty()).then_some((*dst, ps))
        }
        MirInst::MethodCall {
            dst,
            receiver,
            method,
            args,
            ..
        } => {
            let msig = resolve_method_sig(
                sigs,
                val_ty_names.get(receiver).map(String::as_str),
                method,
            )?;
            if msig.raw_ptr_return_param_mask == 0 {
                return None;
            }
            let mut ps = Vec::new();
            if msig.param_returns_raw_ptr(0) {
                ps.push(*receiver);
            }
            for (ai, &a) in args.iter().enumerate() {
                if msig.param_returns_raw_ptr(1 + ai) {
                    ps.push(a);
                }
            }
            (!ps.is_empty()).then_some((*dst, ps))
        }
        _ => None,
    }
}

/// True iff `inst` stores raw-pointer value `u` into raw memory (`MemStore.val`, `ptr_write`,
/// `volatile_write`, `__kova_ptr_write_*`, or `Ptr.write`), escaping the derived address.
pub(crate) fn inst_stores_raw_ptr(inst: &MirInst, u: MirVal) -> bool {
    match inst {
        MirInst::MemStore { val, .. } => *val == u,
        MirInst::Call { callee, args, .. } => {
            args.get(1) == Some(&u)
                && (callee.starts_with("__kova_ptr_write_")
                    || callee.starts_with("__kova_volatile_write_")
                    || matches!(callee.as_str(), "ptr_write" | "volatile_write"))
        }
        MirInst::MethodCall { method, args, .. } => {
            args.first() == Some(&u) && matches!(method.as_str(), "write" | "volatile_write")
        }
        _ => false,
    }
}

/// True iff `inst` is a pure read-only dereference/null-check of raw-pointer argument `u`
/// (`ptr_read`/`volatile_read`/`ptr_is_null` or method `read`/`volatile_read`/`is_null`).
pub(crate) fn inst_is_readonly_raw_ptr_use(inst: &MirInst, u: MirVal) -> bool {
    match inst {
        MirInst::Call { callee, args, .. } => {
            args.first() == Some(&u)
                && args.len() == 1
                && (callee.starts_with("__kova_ptr_read_")
                    || callee.starts_with("__kova_volatile_read_")
                    || matches!(
                        callee.as_str(),
                        "ptr_read" | "volatile_read" | "ptr_is_null"
                    ))
        }
        MirInst::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            *receiver == u
                && args.is_empty()
                && matches!(method.as_str(), "read" | "volatile_read" | "is_null")
        }
        _ => false,
    }
}

/// True iff parameter `pi` of `sig` can carry a raw pointer or integer address representation
/// (`Ptr[T]`, `MutPtr[T]`, `CStr`, or 64-bit integer address types like `Int`/`USize`).
pub(crate) fn is_raw_ptr_param_ty(sig: &FnSig, pi: usize) -> bool {
    let ptn = sig.param_ty_names.get(pi).map(String::as_str).unwrap_or("");
    let pbase = strip_type_generics(ptn);
    matches!(pbase.as_str(), "Ptr" | "MutPtr" | "CStr")
        || (sig.params.get(pi) == Some(&KirScalar::I64)
            && matches!(
                pbase.as_str(),
                "Int" | "Int64" | "UInt64" | "USize" | "ISize" | "CSize"
            ))
}

/// True iff `inst` passes `u` to a resolved user function/method parameter whose `FnSig` marks
/// that parameter as raw-pointer-escaping or impure raw-pointer-returning (`param_unsafe_raw_ptr`).
pub(crate) fn call_arg_escapes_raw_ptr(
    inst: &MirInst,
    u: MirVal,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
) -> bool {
    match inst {
        MirInst::Call { callee, args, .. } => {
            resolve_call_or_closure_sig(callee, args, sigs, val_ty_names).is_some_and(|csig| {
                args.iter()
                    .enumerate()
                    .any(|(ai, &a)| a == u && csig.param_unsafe_raw_ptr(ai))
            })
        }
        MirInst::MethodCall {
            receiver,
            method,
            args,
            ..
        } => resolve_method_sig(
            sigs,
            val_ty_names.get(receiver).map(String::as_str),
            method,
        )
        .is_some_and(|msig| {
            (*receiver == u && msig.param_unsafe_raw_ptr(0))
                || args
                    .iter()
                    .enumerate()
                    .any(|(ai, &a)| a == u && msig.param_unsafe_raw_ptr(1 + ai))
        }),
        _ => false,
    }
}

/// True iff `inst` passes raw-pointer-derived value `u` to a call/method argument that may escape
/// the raw pointer. Resolved `FnSig` escape/RO masks ALWAYS take precedence over name-based
/// heuristics (preventing user wrappers named `*_as_ptr`/`raw_addr`/`get` from bypassing escapes).
pub(crate) fn raw_ptr_escapes_in_call(
    inst: &MirInst,
    u: MirVal,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
) -> bool {
    match inst {
        MirInst::Call { callee, args, .. } => {
            if let Some(csig) = resolve_call_or_closure_sig(callee, args, sigs, val_ty_names) {
                return args.iter().enumerate().any(|(ai, &a)| {
                    if a != u {
                        return false;
                    }
                    let safe = !csig.inout_indices.contains(&ai)
                        && !csig.param_unsafe_raw_ptr(ai)
                        && (csig.param_is_non_escaping_ro(ai)
                            || csig.param_pure_returns_raw_ptr(ai));
                    !safe
                });
            }
            if inst_is_readonly_raw_ptr_use(inst, u)
                || matches!(
                    classify_borrow_inst(inst),
                    Some(BorrowInstKind::PtrArithOrCast { .. } | BorrowInstKind::RawPtrDerive { .. })
                )
            {
                return false;
            }
            args.iter()
                .enumerate()
                .any(|(ai, &a)| a == u && !builtin_arg_is_non_escaping_ro(callee, ai))
        }
        MirInst::MethodCall {
            receiver,
            method,
            args,
            inout_slot,
            inout_field,
            ..
        } => {
            if let Some(s) = resolve_method_sig(
                sigs,
                val_ty_names.get(receiver).map(String::as_str),
                method,
            ) {
                if *receiver == u {
                    let recv_safe = inout_slot.is_none()
                        && inout_field.is_none()
                        && !s.inout_indices.contains(&0)
                        && !s.param_unsafe_raw_ptr(0)
                        && (s.param_is_non_escaping_ro(0)
                            || s.param_pure_returns_raw_ptr(0));
                    if !recv_safe {
                        return true;
                    }
                }
                return args.iter().enumerate().any(|(ai, &a)| {
                    if a != u {
                        return false;
                    }
                    let pidx = 1 + ai;
                    let safe = !s.inout_indices.contains(&pidx)
                        && !s.param_unsafe_raw_ptr(pidx)
                        && (s.param_is_non_escaping_ro(pidx)
                            || s.param_pure_returns_raw_ptr(pidx));
                    !safe
                });
            }
            if inst_is_readonly_raw_ptr_use(inst, u)
                || is_readonly_method_name(method)
                || matches!(
                    classify_borrow_inst(inst),
                    Some(BorrowInstKind::PtrArithOrCast { .. } | BorrowInstKind::RawPtrDerive { .. })
                )
            {
                return false;
            }
            if *receiver == u
                && !(inout_slot.is_none()
                    && inout_field.is_none()
                    && builtin_method_arg_is_non_escaping_ro(method, 0))
            {
                return true;
            }
            args.iter()
                .enumerate()
                .any(|(ai, &a)| a == u && !builtin_method_arg_is_non_escaping_ro(method, 1 + ai))
        }
        _ => false,
    }
}

/// Shared raw-pointer taint propagation step for `reclaim.rs::compute_params_non_escaping_ro` and
/// `closure_capture_is_ro`. Returns:
/// - `Some((true, false))` if `inst` was handled as a non-mutating raw-ptr derive/arith/cast/RO
///   use or pure raw-ptr-returning call (propagating taint into `tainted_vals` & `tainted_raw_ptrs`),
/// - `Some((false, raw_escaped))` if `inst` mutated/escaped a tainted value (`raw_escaped = true`
///   when a raw pointer itself escaped into raw memory or a raw-ptr-escaping callee),
/// - `None` if caller should fall through to its standard instruction handling.
#[allow(clippy::too_many_arguments)]
pub(crate) fn step_raw_ptr_taint_inst(
    f: &MirFunction,
    inst: &MirInst,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    shell_only: bool,
    tainted_locals: &BTreeSet<String>,
    tainted_raw_ptr_locals: &BTreeSet<String>,
    tainted_vals: &mut BTreeSet<MirVal>,
    tainted_raw_ptrs: &mut BTreeSet<MirVal>,
    tchanged: &mut bool,
) -> Option<(bool, bool)> {
    if let MirInst::MethodCall {
        dst,
        inout_slot,
        inout_field,
        ..
    } = inst
        && (inout_slot.as_ref().is_some_and(|s| tainted_locals.contains(s))
            || inout_field
                .as_ref()
                .is_some_and(|(s, _)| tainted_locals.contains(s))
            || f.call_inout_writebacks
                .get(dst)
                .is_some_and(|ps| ps.iter().any(|(_, s)| tainted_locals.contains(s))))
    {
        let raw_esc = inout_slot
            .as_ref()
            .is_some_and(|s| tainted_raw_ptr_locals.contains(s))
            || inout_field
                .as_ref()
                .is_some_and(|(s, _)| tainted_raw_ptr_locals.contains(s))
            || f.call_inout_writebacks
                .get(dst)
                .is_some_and(|ps| ps.iter().any(|(_, s)| tainted_raw_ptr_locals.contains(s)));
        return Some((false, raw_esc));
    }
    if let MirInst::Call { dst, .. } = inst
        && f.call_inout_writebacks
            .get(dst)
            .is_some_and(|ps| ps.iter().any(|(_, s)| tainted_locals.contains(s)))
    {
        let raw_esc = f
            .call_inout_writebacks
            .get(dst)
            .is_some_and(|ps| ps.iter().any(|(_, s)| tainted_raw_ptr_locals.contains(s)));
        return Some((false, raw_esc));
    }
    if let Some(bk) = classify_borrow_inst(inst) {
        match bk {
            BorrowInstKind::RawPtrDerive { dst, parent } => {
                let is_user_fn = match inst {
                    MirInst::Call { callee, args, .. } => {
                        sigs.contains_key(callee) || args.len() != 1
                    }
                    MirInst::MethodCall {
                        receiver,
                        method,
                        args,
                        ..
                    } => {
                        resolve_method_sig(
                            sigs,
                            val_ty_names.get(receiver).map(String::as_str),
                            method,
                        )
                        .is_some()
                            || !args.is_empty()
                    }
                    _ => true,
                };
                if !is_user_fn && tainted_vals.contains(&parent) {
                    if tainted_raw_ptrs.insert(dst) {
                        *tchanged = true;
                    }
                    if tainted_vals.insert(dst) {
                        *tchanged = true;
                    }
                    return Some((true, false));
                }
            }
            BorrowInstKind::PtrArithOrCast {
                dst,
                srcs,
                is_explicit_ptr_op,
            } => {
                let hit = srcs.into_iter().flatten().any(|s| {
                    tainted_raw_ptrs.contains(&s)
                        || (is_explicit_ptr_op && tainted_vals.contains(&s))
                });
                if hit {
                    if tainted_raw_ptrs.insert(dst) {
                        *tchanged = true;
                    }
                    if tainted_vals.insert(dst) {
                        *tchanged = true;
                    }
                    return Some((true, false));
                }
            }
            BorrowInstKind::PtrProjection { .. } => {}
        }
    }
    match inst {
        MirInst::Call {
            dst, callee, args, ..
        } => {
            if args.len() == 1
                && tainted_raw_ptrs.contains(&args[0])
                && inst_is_readonly_raw_ptr_use(inst, args[0])
            {
                return Some((true, false));
            }
            if let Some(csig) = resolve_call_or_closure_sig(callee, args, sigs, val_ty_names) {
                let tainted_idxs: Vec<usize> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| tainted_vals.contains(a))
                    .map(|(ai, _)| ai)
                    .collect();
                let returns_raw = csig.raw_ptr_return_param_mask != 0
                    && tainted_idxs.iter().any(|&ai| csig.param_returns_raw_ptr(ai));
                let escapes_raw = csig.raw_ptr_escape_param_mask != 0
                    && tainted_idxs.iter().any(|&ai| csig.param_escapes_raw_ptr(ai));
                if returns_raw || escapes_raw {
                    if returns_raw {
                        if tainted_raw_ptrs.insert(*dst) {
                            *tchanged = true;
                        }
                        if tainted_vals.insert(*dst) {
                            *tchanged = true;
                        }
                    }
                    let all_pure = !escapes_raw
                        && tainted_idxs.iter().all(|&ai| {
                            let ro = if shell_only {
                                csig.param_is_shell_non_escaping_ro(ai)
                            } else {
                                csig.param_is_non_escaping_ro(ai)
                            };
                            !csig.param_unsafe_raw_ptr(ai)
                                && (ro || csig.param_pure_returns_raw_ptr(ai))
                        });
                    let any_raw_arg =
                        escapes_raw || tainted_idxs.iter().any(|&ai| tainted_raw_ptrs.contains(&args[ai]));
                    return Some((all_pure, !all_pure && any_raw_arg));
                }
            }
        }
        MirInst::MethodCall {
            dst,
            receiver,
            method,
            args,
            ..
        } => {
            if args.is_empty()
                && tainted_raw_ptrs.contains(receiver)
                && inst_is_readonly_raw_ptr_use(inst, *receiver)
            {
                return Some((true, false));
            }
            if let Some(msig) = resolve_method_sig(
                sigs,
                val_ty_names.get(receiver).map(String::as_str),
                method,
            ) {
                let recv_t = tainted_vals.contains(receiver);
                let arg_ts: Vec<usize> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| tainted_vals.contains(a))
                    .map(|(ai, _)| ai)
                    .collect();
                let returns_raw = msig.raw_ptr_return_param_mask != 0
                    && ((recv_t && msig.param_returns_raw_ptr(0))
                        || arg_ts.iter().any(|&ai| msig.param_returns_raw_ptr(1 + ai)));
                let escapes_raw = msig.raw_ptr_escape_param_mask != 0
                    && ((recv_t && msig.param_escapes_raw_ptr(0))
                        || arg_ts.iter().any(|&ai| msig.param_escapes_raw_ptr(1 + ai)));
                if returns_raw || escapes_raw {
                    if returns_raw {
                        if tainted_raw_ptrs.insert(*dst) {
                            *tchanged = true;
                        }
                        if tainted_vals.insert(*dst) {
                            *tchanged = true;
                        }
                    }
                    let recv_ok = !recv_t
                        || (!msig.param_unsafe_raw_ptr(0)
                            && ((if shell_only {
                                msig.param_is_shell_non_escaping_ro(0)
                            } else {
                                msig.param_is_non_escaping_ro(0)
                            }) || msig.param_pure_returns_raw_ptr(0)));
                    let args_ok = arg_ts.iter().all(|&ai| {
                        let pidx = 1 + ai;
                        let ro = if shell_only {
                            msig.param_is_shell_non_escaping_ro(pidx)
                        } else {
                            msig.param_is_non_escaping_ro(pidx)
                        };
                        !msig.param_unsafe_raw_ptr(pidx)
                            && (ro || msig.param_pure_returns_raw_ptr(pidx))
                    });
                    let all_pure = !escapes_raw && recv_ok && args_ok;
                    let any_raw_arg = escapes_raw
                        || (recv_t && tainted_raw_ptrs.contains(receiver))
                        || arg_ts.iter().any(|&ai| tainted_raw_ptrs.contains(&args[ai]));
                    return Some((all_pure, !all_pure && any_raw_arg));
                }
            }
        }
        _ => {}
    }
    None
}

/// CFG-reachable block IDs from `f.blocks[0]`, stopping before unreachable post-trap terminators.
pub(crate) fn compute_reachable_block_ids(f: &MirFunction) -> BTreeSet<BlockId> {
    let mut reach = BTreeSet::new();
    let Some(entry) = f.blocks.first() else {
        return reach;
    };
    let by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut stack = vec![entry.id];
    while let Some(bid) = stack.pop() {
        if !reach.insert(bid) {
            continue;
        }
        let Some(bb) = by_id.get(&bid) else {
            continue;
        };
        if block_always_traps(bb) {
            continue;
        }
        match &bb.term {
            MirTerminator::Jump { target, .. } => stack.push(*target),
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                stack.push(*then_bb);
                stack.push(*else_bb);
            }
            _ => {}
        }
    }
    reach
}

/// True if `bb` unconditionally traps before reaching `bb.term`.
pub(crate) fn block_always_traps(bb: &BasicBlock) -> bool {
    let mut const_false: BTreeSet<MirVal> = BTreeSet::new();
    for inst in &bb.insts {
        match inst {
            MirInst::ConstBool { dst, val: false } => {
                const_false.insert(*dst);
            }
            MirInst::Trap { .. } => return true,
            MirInst::Unsupported { reason, .. }
                if reason == "non-exhaustive match fallthrough" =>
            {
                return true;
            }
            MirInst::Call { callee, args, .. }
                if callee == "__mir_assert"
                    && args.len() == 1
                    && const_false.contains(&args[0]) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Compute exact dominator sets `doms[b]` for all blocks in `reachable` using the
/// Cooper–Harvey–Kennedy (2001) fast iterative immediate-dominator algorithm in reverse
/// postorder (`O(N)` average time and zero `BTreeSet` intersections per fixed-point iteration).
///
/// Exact semantic parity with iterative set-intersection dominators is preserved even when
/// `reachable` contains arbitrary cycles, irreducible multi-entry loops, or disconnected blocks.
pub(crate) fn compute_exact_dominators(
    f: &MirFunction,
    reachable: &BTreeSet<BlockId>,
) -> BTreeMap<BlockId, BTreeSet<BlockId>> {
    let mut doms: BTreeMap<BlockId, BTreeSet<BlockId>> = BTreeMap::new();
    let Some(entry_bb) = f.blocks.first().map(|b| b.id) else {
        return doms;
    };
    if reachable.is_empty() {
        return doms;
    }

    // Build compact dense indices `0..n_reach` for every block in `reachable`.
    let reach_vec: Vec<BlockId> = reachable.iter().copied().collect();
    let n_reach = reach_vec.len();
    let mut id_to_dense: std::collections::HashMap<BlockId, usize> =
        std::collections::HashMap::with_capacity(n_reach * 2);
    for (i, &bid) in reach_vec.iter().enumerate() {
        id_to_dense.insert(bid, i);
    }

    // Build successor & predecessor adjacency lists restricted to `reachable`.
    let mut succs: Vec<[usize; 2]> = vec![[usize::MAX, usize::MAX]; n_reach];
    let mut succ_lens: Vec<u8> = vec![0; n_reach];
    let mut raw_preds: Vec<Vec<usize>> = vec![Vec::new(); n_reach];
    for bb in &f.blocks {
        let Some(&u) = id_to_dense.get(&bb.id) else {
            continue;
        };
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if let Some(&v) = id_to_dense.get(target) {
                    succs[u][0] = v;
                    succ_lens[u] = 1;
                    raw_preds[v].push(u);
                }
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                let mut len = 0u8;
                if let Some(&v) = id_to_dense.get(then_bb) {
                    succs[u][len as usize] = v;
                    len += 1;
                    raw_preds[v].push(u);
                }
                if let Some(&v) = id_to_dense.get(else_bb) {
                    succs[u][len as usize] = v;
                    len += 1;
                    raw_preds[v].push(u);
                }
                succ_lens[u] = len;
            }
            _ => {}
        }
    }

    // Compute DFS reverse postorder (RPO) from `entry_bb` restricted to `reachable`.
    let mut rpo: Vec<usize> = Vec::with_capacity(n_reach);
    if let Some(&entry_dense) = id_to_dense.get(&entry_bb) {
        let mut visited = vec![false; n_reach];
        let mut stack: Vec<(usize, u8)> = Vec::with_capacity(n_reach.min(256));
        visited[entry_dense] = true;
        stack.push((entry_dense, 0));
        while let Some((u, next_child)) = stack.pop() {
            let slen = succ_lens[u];
            if next_child < slen {
                stack.push((u, next_child + 1));
                let v = succs[u][next_child as usize];
                if !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                rpo.push(u);
            }
        }
        rpo.reverse();
    }

    let n_rpo = rpo.len();
    let mut dense_to_rpo: Vec<usize> = vec![usize::MAX; n_reach];
    for (ri, &di) in rpo.iter().enumerate() {
        dense_to_rpo[di] = ri;
    }

    // Cooper–Harvey–Kennedy iterative immediate dominator solver in RPO indices (`0` = entry).
    if n_rpo > 0 {
        let mut rpo_preds: Vec<Vec<usize>> = vec![Vec::new(); n_rpo];
        for (ri, &di) in rpo.iter().enumerate() {
            for &p_dense in &raw_preds[di] {
                let pr = dense_to_rpo[p_dense];
                if pr != usize::MAX {
                    rpo_preds[ri].push(pr);
                }
            }
        }

        let mut idom: Vec<usize> = vec![usize::MAX; n_rpo];
        idom[0] = 0;

        #[inline]
        fn intersect(mut b1: usize, mut b2: usize, idom: &[usize]) -> usize {
            while b1 != b2 {
                while b1 > b2 {
                    b1 = idom[b1];
                }
                while b2 > b1 {
                    b2 = idom[b2];
                }
            }
            b1
        }

        let mut changed = true;
        while changed {
            changed = false;
            for i in 1..n_rpo {
                let mut new_idom = usize::MAX;
                for &p in &rpo_preds[i] {
                    if idom[p] != usize::MAX {
                        new_idom = if new_idom == usize::MAX {
                            p
                        } else {
                            intersect(p, new_idom, &idom)
                        };
                    }
                }
                if new_idom != usize::MAX && idom[i] != new_idom {
                    idom[i] = new_idom;
                    changed = true;
                }
            }
        }

        // Materialize exact dominator set `doms[b] = {b, idom(b), ..., entry_bb}` in O(depth).
        for i in 0..n_rpo {
            let mut s = BTreeSet::new();
            let mut cur = i;
            loop {
                s.insert(reach_vec[rpo[cur]]);
                if cur == 0 || idom[cur] == cur || idom[cur] == usize::MAX {
                    break;
                }
                cur = idom[cur];
            }
            doms.insert(reach_vec[rpo[i]], s);
        }
    }

    // Preserve exact original semantics for any blocks passed in `reachable` that are not
    // reachable from `entry_bb` (unreachable cycles / disconnected nodes in synthetic tests).
    if n_rpo < n_reach {
        let mut disc: Vec<usize> = Vec::with_capacity(n_reach - n_rpo);
        for di in 0..n_reach {
            if dense_to_rpo[di] == usize::MAX {
                disc.push(di);
                doms.insert(reach_vec[di], reachable.clone());
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &di in &disc {
                let b = reach_vec[di];
                let ps = &raw_preds[di];
                if ps.is_empty() {
                    continue;
                }
                let mut new_dom: Option<BTreeSet<BlockId>> = None;
                for &p_dense in ps {
                    let p_bid = reach_vec[p_dense];
                    if let Some(pd) = doms.get(&p_bid) {
                        new_dom = Some(match new_dom {
                            None => pd.clone(),
                            Some(cur) => cur.intersection(pd).copied().collect(),
                        });
                    }
                }
                if let Some(mut nd) = new_dom {
                    nd.insert(b);
                    if doms.get(&b) != Some(&nd) {
                        doms.insert(b, nd);
                        changed = true;
                    }
                }
            }
        }
    }

    doms
}

/// Exact CFG dataflow + transitive borrowed-child/raw-ptr provenance planner for fresh SSA COW
/// temporaries (`FreshCowTempPlan`), supporting:
/// - Item 2 / Item 8: `LoadIndex` (including pointer-valued elements like `make_text_list()[0]`)
///   and raw-pointer derivations (`as_ptr`/`bytes_ptr`/`list_data_ptr`/pointer arithmetic/casts)
///   keep their owning fresh COW parent alive through every transitive dependent use, then release
///   the parent cleanly after the final use (or right after `Return`/`Jump`/`Branch` `rc_inc`!).
/// - Item 7: Exact forward MUST-unconsumed + backward MAY-reach-use across arbitrary multi-pred
///   joins, partial-consume diamonds, loops, and early-exit `?` paths, emitting sole-pred
///   `on_branch_entry`, `after_inst`, `before_term_cow_drops`, or edge-specific
///   `jump_edge_cow_drops`/`branch_edge_cow_drops`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_fresh_cow_drops(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    cow_def_site: &BTreeMap<MirVal, (BlockId, Option<usize>)>,
    escaping_locals: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
    plan: &mut FreshCowTempPlan,
) {
    if cow_def_site.is_empty() {
        return;
    }

    // 1. Propagate borrowed-child & raw-pointer provenance across projections, pointer arithmetic,
    //    casts, raw-pointer local aliases, and non-promoted `BlockParam`s.
    let mut borrowed_parents: BTreeMap<MirVal, BTreeSet<MirVal>> = BTreeMap::new();
    let mut raw_ptr_derived: BTreeSet<MirVal> = BTreeSet::new();
    let mut local_raw_ptr_parents: BTreeMap<String, BTreeSet<MirVal>> = BTreeMap::new();
    let bb_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match classify_borrow_inst(inst) {
                Some(BorrowInstKind::PtrProjection { dst, parent }) => {
                    if !cow_def_site.contains_key(&dst) {
                        borrowed_parents.entry(dst).or_default().insert(parent);
                    }
                }
                Some(BorrowInstKind::RawPtrDerive { dst, parent }) => {
                    raw_ptr_derived.insert(dst);
                    borrowed_parents.entry(dst).or_default().insert(parent);
                }
                _ => {}
            }
        }
    }
    let mut prov_changed = true;
    while prov_changed {
        prov_changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let Some((dst, ps)) = raw_ptr_return_parents(inst, sigs, val_ty_names) {
                    for p in ps {
                        if raw_ptr_derived.contains(&p)
                            || cow_def_site.contains_key(&p)
                            || borrowed_parents.contains_key(&p)
                        {
                            if raw_ptr_derived.insert(dst) {
                                prov_changed = true;
                            }
                            if borrowed_parents.entry(dst).or_default().insert(p) {
                                prov_changed = true;
                            }
                        }
                    }
                }
                match inst {
                    MirInst::StoreLocal { name, val } => {
                        if raw_ptr_derived.contains(val) {
                            let ent = local_raw_ptr_parents.entry(name.clone()).or_default();
                            if ent.insert(*val) {
                                prov_changed = true;
                            }
                        }
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        if let Some(ps) = local_raw_ptr_parents.get(name) {
                            if raw_ptr_derived.insert(*dst) {
                                prov_changed = true;
                            }
                            let ent = borrowed_parents.entry(*dst).or_default();
                            for &p in ps {
                                if ent.insert(p) {
                                    prov_changed = true;
                                }
                            }
                        }
                    }
                    _ => {
                        if let Some(BorrowInstKind::PtrArithOrCast {
                            dst,
                            srcs,
                            is_explicit_ptr_op,
                        }) = classify_borrow_inst(inst)
                        {
                            for s in srcs.into_iter().flatten() {
                                let is_raw = raw_ptr_derived.contains(&s);
                                let is_tracked = is_raw
                                    || (is_explicit_ptr_op
                                        && (cow_def_site.contains_key(&s)
                                            || borrowed_parents.contains_key(&s)));
                                if is_tracked {
                                    if raw_ptr_derived.insert(dst) {
                                        prov_changed = true;
                                    }
                                    if borrowed_parents.entry(dst).or_default().insert(s) {
                                        prov_changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut prop_edge = |target: BlockId, args: &[MirVal]| {
                let Some(tbb) = bb_by_id.get(&target) else {
                    return;
                };
                for (k, &a) in args.iter().enumerate() {
                    let Some(bp) = tbb.params.get(k) else {
                        continue;
                    };
                    if bp.val == a || cow_def_site.contains_key(&bp.val) {
                        continue;
                    }
                    if raw_ptr_derived.contains(&a) {
                        if raw_ptr_derived.insert(bp.val) {
                            prov_changed = true;
                        }
                        if borrowed_parents.entry(bp.val).or_default().insert(a) {
                            prov_changed = true;
                        }
                    } else if borrowed_parents.contains_key(&a)
                        && borrowed_parents.entry(bp.val).or_default().insert(a)
                    {
                        prov_changed = true;
                    }
                }
            };
            match &bb.term {
                MirTerminator::Jump { target, args } => prop_edge(*target, args),
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    prop_edge(*then_bb, then_args);
                    prop_edge(*else_bb, else_args);
                }
                _ => {}
            }
        }
    }

    let collect_cow_ancestors = |start: MirVal| -> Vec<MirVal> {
        let mut out = Vec::new();
        let Some(first_ps) = borrowed_parents.get(&start) else {
            return out;
        };
        let mut seen: BTreeSet<MirVal> = BTreeSet::new();
        seen.insert(start);
        let mut stk: Vec<MirVal> = first_ps.iter().copied().collect();
        while let Some(cur) = stk.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if cow_def_site.contains_key(&cur) {
                out.push(cur);
            }
            if let Some(ps) = borrowed_parents.get(&cur) {
                for &p in ps {
                    if !seen.contains(&p) {
                        stk.push(p);
                    }
                }
            }
        }
        out
    };

    // 2. Collect direct & transitive borrowed uses per fresh COW value.
    struct CowUseAcc<'a> {
        cow_def_site: &'a BTreeMap<MirVal, (BlockId, Option<usize>)>,
        all_use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>>,
        inst_non_ro_ubs: BTreeMap<MirVal, BTreeSet<BlockId>>,
        edge_consumed: BTreeMap<MirVal, BTreeSet<(BlockId, u8)>>,
        last_use_in_bb: BTreeMap<(MirVal, BlockId), usize>,
        term_ro_use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>>,
        used_any: BTreeSet<MirVal>,
    }
    impl CowUseAcc<'_> {
        fn note_inst(&mut self, v: MirVal, bid: BlockId, ii: usize, ro: bool) {
            if !self.cow_def_site.contains_key(&v) {
                return;
            }
            self.used_any.insert(v);
            self.all_use_blocks.entry(v).or_default().insert(bid);
            if ro {
                self.last_use_in_bb.insert((v, bid), ii);
            } else {
                self.inst_non_ro_ubs.entry(v).or_default().insert(bid);
            }
        }
        fn note_term_ro(&mut self, v: MirVal, bid: BlockId) {
            if !self.cow_def_site.contains_key(&v) {
                return;
            }
            self.used_any.insert(v);
            self.all_use_blocks.entry(v).or_default().insert(bid);
            self.term_ro_use_blocks.entry(v).or_default().insert(bid);
        }
        fn note_edge_cons(&mut self, v: MirVal, bid: BlockId, ekind: u8) {
            if !self.cow_def_site.contains_key(&v) {
                return;
            }
            self.used_any.insert(v);
            self.all_use_blocks.entry(v).or_default().insert(bid);
            self.edge_consumed.entry(v).or_default().insert((bid, ekind));
        }
    }
    let dead_bparams = taut_mir::perceus::compute_dead_block_params(f);
    let blk_by_id_dead: BTreeMap<BlockId, &taut_mir::BasicBlock> =
        f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut acc = CowUseAcc {
        cow_def_site,
        all_use_blocks: BTreeMap::new(),
        inst_non_ro_ubs: BTreeMap::new(),
        edge_consumed: BTreeMap::new(),
        last_use_in_bb: BTreeMap::new(),
        term_ro_use_blocks: BTreeMap::new(),
        used_any: BTreeSet::new(),
    };

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::BinOp { op, lhs, rhs, .. } => {
                    let ro = matches!(
                        op.as_str(),
                        "Concat" | "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge"
                    );
                    acc.note_inst(*lhs, bb.id, ii, ro);
                    acc.note_inst(*rhs, bb.id, ii, ro);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    // Item 8: pointer-valued indexing on a fresh list is RO; derived child
                    // provenance keeps `target` alive until the child's final dependent use.
                    acc.note_inst(*target, bb.id, ii, true);
                    acc.note_inst(*index, bb.id, ii, true);
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    let wb_idxs: BTreeSet<usize> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().map(|(i, _)| *i).collect())
                        .unwrap_or_default();
                    let raw_ptr_parent = match classify_borrow_inst(inst) {
                        Some(BorrowInstKind::RawPtrDerive { parent, .. }) => Some(parent),
                        _ => None,
                    };
                    let csig_opt = sigs.get(callee);
                    let list_filled_val = matches!(callee.as_str(), "list_filled" | "List.filled");
                    let known_closure_sig = if callee == "__call_closure" {
                        resolve_call_or_closure_sig(callee, args, sigs, val_ty_names)
                    } else {
                        None
                    };
                    let opaque_closure_args_non_raw = callee == "__call_closure"
                        && known_closure_sig.is_none()
                        && val_ty_names
                            .get(dst)
                            .is_some_and(|rt| !super::types::ty_may_contain_raw_ptr(rt, meta))
                        && val_ty_names
                            .get(&args[0])
                            .and_then(|tn| super::types::extract_fn_sig_ty_names(tn))
                            .is_some_and(|(ptys, ret_tn)| {
                                !super::types::ty_may_contain_raw_ptr(&ret_tn, meta)
                                    && ptys.len() == args.len().saturating_sub(1)
                                    && ptys.iter().zip(args[1..].iter()).all(|(pt, av)| {
                                        !super::types::ty_may_contain_raw_ptr(pt, meta)
                                            && val_ty_names.get(av).is_none_or(|at| {
                                                !super::types::ty_may_contain_raw_ptr(at, meta)
                                            })
                                    })
                            });
                    for (ai, a) in args.iter().enumerate() {
                        let any_indirect_raw_ptr_at_ai = opaque_closure_args_non_raw
                            && sigs.values().any(|s| {
                                s.uses_borrowed_cow_params
                                    && s.params.len() == args.len()
                                    && (s.param_returns_raw_ptr(ai) || s.param_escapes_raw_ptr(ai))
                            });
                        let closure_arg_ro = callee == "__call_closure"
                            && (known_closure_sig
                                .is_some_and(|csig| !csig.param_unsafe_raw_ptr(ai))
                                || (opaque_closure_args_non_raw && !any_indirect_raw_ptr_at_ai));
                        let ro = !wb_idxs.contains(&ai)
                            && !csig_opt.is_some_and(|csig| csig.param_unsafe_raw_ptr(ai))
                            && ((csig_opt.is_none() && raw_ptr_parent == Some(*a))
                                || closure_arg_ro
                                || (matches!(callee.as_str(), "__cell_set" | "cell_set") && ai == 0)
                                || (list_filled_val && ai == 1)
                                || (csig_opt.is_none()
                                    && callee != "__call_closure"
                                    && builtin_arg_is_non_escaping_ro(callee, ai))
                                || csig_opt.is_some_and(|csig| {
                                    !csig.inout_indices.contains(&ai)
                                        && (csig.uses_borrowed_cow_params
                                            || is_non_escaping_readonly_sig(csig)
                                            || csig.param_is_non_escaping_ro(ai)
                                            || csig.param_pure_returns_raw_ptr(ai))
                                }));
                        acc.note_inst(*a, bb.id, ii, ro);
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
                    let wb_idxs: BTreeSet<usize> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().map(|(i, _)| *i).collect())
                        .unwrap_or_default();
                    let raw_ptr_parent = match classify_borrow_inst(inst) {
                        Some(BorrowInstKind::RawPtrDerive { parent, .. }) => Some(parent),
                        _ => None,
                    };
                    let msig = resolve_method_sig(
                        sigs,
                        val_ty_names.get(receiver).map(String::as_str),
                        method,
                    );
                    let recv_ro = inout_slot.is_none()
                        && inout_field.is_none()
                        && !wb_idxs.contains(&0)
                        && !msig.is_some_and(|s| s.param_unsafe_raw_ptr(0))
                        && ((msig.is_none() && raw_ptr_parent == Some(*receiver))
                            || is_readonly_method_name(method)
                            || is_fresh_cow_method(method)
                            || (msig.is_none() && builtin_method_arg_is_non_escaping_ro(method, 0))
                            || msig.is_some_and(|s| {
                                !s.inout_indices.contains(&0)
                                    && (s.uses_borrowed_cow_params
                                        || is_non_escaping_readonly_sig(s)
                                        || s.param_is_non_escaping_ro(0)
                                        || s.param_pure_returns_raw_ptr(0))
                            }));
                    acc.note_inst(*receiver, bb.id, ii, recv_ro);
                    for (ai, a) in args.iter().enumerate() {
                        let arg_ro_builtin =
                            msig.is_none() && builtin_method_arg_is_non_escaping_ro(method, 1 + ai);
                        let aro = !wb_idxs.contains(&(1 + ai))
                            && !msig.is_some_and(|s| s.param_unsafe_raw_ptr(1 + ai))
                            && (is_readonly_method_name(method)
                                || arg_ro_builtin
                                || msig.is_some_and(|s| {
                                    !s.inout_indices.contains(&(1 + ai))
                                        && (s.uses_borrowed_cow_params
                                            || is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(1 + ai)
                                            || s.param_pure_returns_raw_ptr(1 + ai))
                                }));
                        acc.note_inst(*a, bb.id, ii, aro);
                    }
                }
                _ => {
                    visit_inst_uses(inst, |v| acc.note_inst(v, bb.id, ii, false));
                }
            }
            // Transitive borrowed-descendant & raw-pointer uses keep fresh COW ancestors alive.
            let raw_ptr_escapes_here = matches!(
                inst,
                MirInst::AllocRecord { .. }
                    | MirInst::AllocEnum { .. }
                    | MirInst::AllocList { .. }
                    | MirInst::AllocTuple { .. }
                    | MirInst::FieldStore { .. }
                    | MirInst::StoreIndex { .. }
            ) || matches!(
                inst,
                MirInst::StoreLocal { name, .. } if escaping_locals.contains(name)
            );
            visit_inst_uses(inst, |u| {
                let ancs = collect_cow_ancestors(u);
                if ancs.is_empty() {
                    return;
                }
                let ro = !(raw_ptr_derived.contains(&u)
                    && (raw_ptr_escapes_here
                        || inst_stores_raw_ptr(inst, u)
                        || raw_ptr_escapes_in_call(inst, u, sigs, val_ty_names)));
                for anc in ancs {
                    acc.note_inst(anc, bb.id, ii, ro);
                }
            });
        }

        match &bb.term {
            MirTerminator::Return(Some(rv)) => {
                acc.note_inst(*rv, bb.id, 0, false);
                let is_raw = raw_ptr_derived.contains(rv);
                for anc in collect_cow_ancestors(*rv) {
                    if is_raw {
                        acc.note_inst(anc, bb.id, 0, false);
                    } else {
                        acc.note_term_ro(anc, bb.id);
                    }
                }
            }
            MirTerminator::Jump { target, args } => {
                let tparams = blk_by_id_dead
                    .get(target)
                    .map(|t| t.params.as_slice())
                    .unwrap_or(&[]);
                for (i, &a) in args.iter().enumerate() {
                    if tparams.get(i).is_some_and(|bp| dead_bparams.contains(&bp.val)) {
                        acc.note_term_ro(a, bb.id);
                    } else {
                        acc.note_edge_cons(a, bb.id, 0);
                    }
                    for anc in collect_cow_ancestors(a) {
                        acc.note_term_ro(anc, bb.id);
                    }
                }
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                acc.note_term_ro(*cond, bb.id);
                for anc in collect_cow_ancestors(*cond) {
                    acc.note_term_ro(anc, bb.id);
                }
                for (ekind, tgt, args) in [
                    (1u8, *then_bb, then_args.as_slice()),
                    (2u8, *else_bb, else_args.as_slice()),
                ] {
                    let tparams = blk_by_id_dead
                        .get(&tgt)
                        .map(|t| t.params.as_slice())
                        .unwrap_or(&[]);
                    for (i, &a) in args.iter().enumerate() {
                        if tparams.get(i).is_some_and(|bp| dead_bparams.contains(&bp.val)) {
                            acc.note_term_ro(a, bb.id);
                        } else {
                            acc.note_edge_cons(a, bb.id, ekind);
                        }
                        for anc in collect_cow_ancestors(a) {
                            acc.note_term_ro(anc, bb.id);
                        }
                    }
                }
            }
            MirTerminator::Return(None) | MirTerminator::Unreachable => {}
        }
    }
    let CowUseAcc {
        all_use_blocks,
        inst_non_ro_ubs,
        edge_consumed,
        last_use_in_bb,
        term_ro_use_blocks,
        used_any,
        ..
    } = acc;

    // 3. `0`-use discarded fresh COW values -> drop immediately after def (or block entry).
    for (&v, &(dbid, dii_opt)) in cow_def_site {
        if !used_any.contains(&v) {
            if let Some(dii) = dii_opt {
                plan.after_def_discard.insert((dbid, dii), v);
            } else {
                let entry = plan.on_branch_entry.entry(dbid).or_default();
                if !entry.contains(&v) {
                    entry.push(v);
                }
            }
        }
    }

    // 4. Build reachable CFG, trapping set, predecessor counts, and exact dominators.
    let reachable = compute_reachable_block_ids(f);
    let trapping: BTreeSet<BlockId> = f
        .blocks
        .iter()
        .filter(|b| block_always_traps(b))
        .map(|b| b.id)
        .collect();
    let mut pred_count: BTreeMap<BlockId, usize> = BTreeMap::new();
    let mut succ_edges: BTreeMap<BlockId, Vec<(u8, BlockId)>> = BTreeMap::new();
    let mut pred_edges: BTreeMap<BlockId, Vec<(BlockId, u8)>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        let edges: Vec<(u8, BlockId)> = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![(0, *target)],
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => vec![(1, *then_bb), (2, *else_bb)],
            _ => Vec::new(),
        };
        for &(ek, s) in &edges {
            *pred_count.entry(s).or_insert(0) += 1;
            if !trapping.contains(&bb.id) {
                pred_edges.entry(s).or_default().push((bb.id, ek));
            }
        }
        succ_edges.insert(bb.id, edges);
    }

    let doms = compute_exact_dominators(f, &reachable);
    if doms.is_empty() {
        return;
    }

    // 5. Unified forward MUST-unconsumed + backward MAY-reach-use across joins for every used temp.
    let push_edge_drop = |plan: &mut FreshCowTempPlan,
                          pred_bb: BlockId,
                          ekind: u8,
                          target_bb: BlockId,
                          v: MirVal| {
        if trapping.contains(&target_bb) {
            return;
        }
        if pred_count.get(&target_bb) == Some(&1) {
            let entry = plan.on_branch_entry.entry(target_bb).or_default();
            if !entry.contains(&v) {
                entry.push(v);
            }
        } else {
            match ekind {
                0 => {
                    let entry = plan.jump_edge_cow_drops.entry(pred_bb).or_default();
                    if !entry.contains(&v) {
                        entry.push(v);
                    }
                }
                1 => {
                    let entry = plan.branch_edge_cow_drops.entry(pred_bb).or_default();
                    if !entry.0.contains(&v) {
                        entry.0.push(v);
                    }
                }
                _ => {
                    let entry = plan.branch_edge_cow_drops.entry(pred_bb).or_default();
                    if !entry.1.contains(&v) {
                        entry.1.push(v);
                    }
                }
            }
        }
    };

    for (&v, &(def_bb, def_ii_opt)) in cow_def_site {
        if !used_any.contains(&v) || !reachable.contains(&def_bb) || trapping.contains(&def_bb) {
            continue;
        }
        let Some(all_ubs) = all_use_blocks.get(&v) else {
            continue;
        };
        let dom_region: BTreeSet<BlockId> = reachable
            .iter()
            .copied()
            .filter(|b| !trapping.contains(b) && doms.get(b).is_some_and(|d| d.contains(&def_bb)))
            .collect();
        let inst_cons = inst_non_ro_ubs.get(&v);
        let edge_cons = edge_consumed.get(&v);
        let is_inst_cons = |b: BlockId| inst_cons.is_some_and(|s| s.contains(&b));
        let is_edge_cons = |p: BlockId, ek: u8| edge_cons.is_some_and(|s| s.contains(&(p, ek)));

        // Non-dominating raw-pointer / borrowed-descendant join reclamation: when a branch-local
        // fresh COW temp's uses extend past `dom_region(def_bb)` into a join (and `v` is never
        // consumed/escaped), back `v` with a zero-initialized entry carrier slot `%cow_own_<v>`
        // and drop+zero it at the exact post-join deadness frontier (`live=0`, zero UAF!).
        let has_non_dom_use = all_ubs
            .iter()
            .any(|ub| !dom_region.contains(ub) && !trapping.contains(ub));
        if has_non_dom_use && inst_cons.is_none() && edge_cons.is_none() {
            let strict_doms_of_def: BTreeSet<BlockId> = doms
                .get(&def_bb)
                .map(|d| d.iter().copied().filter(|&x| x != def_bb).collect())
                .unwrap_or_default();
            let val_has_anc_v =
                |x: MirVal| x == v || collect_cow_ancestors(x).contains(&v);
            let back_edge_carries = f.blocks.iter().any(|bb| {
                let check = |tgt: BlockId, args: &[MirVal]| {
                    strict_doms_of_def.contains(&tgt) && args.iter().any(|&a| val_has_anc_v(a))
                };
                match &bb.term {
                    MirTerminator::Jump { target, args } => check(*target, args),
                    MirTerminator::Branch {
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                        ..
                    } => check(*then_bb, then_args) || check(*else_bb, else_args),
                    _ => false,
                }
            });
            if !back_edge_carries {
                let mut carrier_region: BTreeSet<BlockId> = BTreeSet::new();
                let mut bfs = vec![def_bb];
                while let Some(cur) = bfs.pop() {
                    if !reachable.contains(&cur)
                        || trapping.contains(&cur)
                        || !carrier_region.insert(cur)
                    {
                        continue;
                    }
                    for &(_, s) in succ_edges.get(&cur).map(Vec::as_slice).unwrap_or(&[]) {
                        if !strict_doms_of_def.contains(&s) && !carrier_region.contains(&s) {
                            bfs.push(s);
                        }
                    }
                }
                let back_targets: BTreeSet<BlockId> = carrier_region
                    .iter()
                    .flat_map(|b| succ_edges.get(b).map(Vec::as_slice).unwrap_or(&[]))
                    .map(|&(_, s)| s)
                    .filter(|s| strict_doms_of_def.contains(s))
                    .collect();
                // Reject if any local holding a descendant of `v` is live-in at a loop back-edge
                // target `h` (meaning the derived raw pointer could survive into a later iteration
                // without being overwritten first!).
                let local_carries_back = if back_targets.is_empty() {
                    false
                } else {
                    local_raw_ptr_parents
                        .iter()
                        .filter(|(_, lps)| lps.iter().any(|&lp| val_has_anc_v(lp)))
                        .any(|(lname, _)| {
                            let mut ue_use: BTreeSet<BlockId> = BTreeSet::new();
                            let mut killed: BTreeSet<BlockId> = BTreeSet::new();
                            for bb in &f.blocks {
                                if !reachable.contains(&bb.id) {
                                    continue;
                                }
                                let mut defined = false;
                                for inst in &bb.insts {
                                    match inst {
                                        MirInst::LoadLocal { name, .. }
                                            if name == lname && !defined =>
                                        {
                                            ue_use.insert(bb.id);
                                        }
                                        MirInst::StoreLocal { name, .. } if name == lname => {
                                            defined = true;
                                        }
                                        _ => {}
                                    }
                                }
                                if defined {
                                    killed.insert(bb.id);
                                }
                            }
                            let mut live_in: BTreeSet<BlockId> = ue_use.clone();
                            let mut lchg = true;
                            while lchg {
                                lchg = false;
                                for &b in &reachable {
                                    if live_in.contains(&b) || killed.contains(&b) {
                                        continue;
                                    }
                                    let any_s = succ_edges
                                        .get(&b)
                                        .map(Vec::as_slice)
                                        .unwrap_or(&[])
                                        .iter()
                                        .any(|&(_, s)| live_in.contains(&s));
                                    if any_s {
                                        live_in.insert(b);
                                        lchg = true;
                                    }
                                }
                            }
                            back_targets.iter().any(|h| live_in.contains(h))
                        })
                };
                // Reject live cycles returning to `def_bb` inside `carrier_region`.
                let mut def_in_cycle = local_carries_back;
                let mut cyc_seen: BTreeSet<BlockId> = BTreeSet::new();
                let mut cyc_stk: Vec<BlockId> = succ_edges
                    .get(&def_bb)
                    .map(|es| {
                        es.iter()
                            .map(|&(_, s)| s)
                            .filter(|s| carrier_region.contains(s))
                            .collect()
                    })
                    .unwrap_or_default();
                while let Some(cur) = cyc_stk.pop() {
                    if cur == def_bb {
                        def_in_cycle = true;
                        break;
                    }
                    if !cyc_seen.insert(cur) {
                        continue;
                    }
                    for &(_, s) in succ_edges.get(&cur).map(Vec::as_slice).unwrap_or(&[]) {
                        if carrier_region.contains(&s) && !cyc_seen.contains(&s) {
                            cyc_stk.push(s);
                        }
                    }
                }
                let trap_succs: BTreeSet<BlockId> = carrier_region
                    .iter()
                    .flat_map(|b| succ_edges.get(b).map(Vec::as_slice).unwrap_or(&[]))
                    .map(|&(_, s)| s)
                    .filter(|s| trapping.contains(s))
                    .collect();
                let all_uses_covered = all_ubs
                    .iter()
                    .all(|ub| carrier_region.contains(ub) || trap_succs.contains(ub));
                if !def_in_cycle && all_uses_covered {
                    let mut c_in: BTreeMap<BlockId, bool> = carrier_region
                        .iter()
                        .chain(trap_succs.iter())
                        .map(|&b| (b, all_ubs.contains(&b)))
                        .collect();
                    let mut c_out: BTreeMap<BlockId, bool> = carrier_region
                        .iter()
                        .chain(trap_succs.iter())
                        .map(|&b| (b, false))
                        .collect();
                    let mut c_changed = true;
                    while c_changed {
                        c_changed = false;
                        for &b in &carrier_region {
                            let edges = succ_edges.get(&b).map(Vec::as_slice).unwrap_or(&[]);
                            let rout = edges.iter().any(|&(_, s)| {
                                s != def_bb
                                    && !strict_doms_of_def.contains(&s)
                                    && c_in.get(&s).copied().unwrap_or(false)
                            });
                            let rin = all_ubs.contains(&b) || rout;
                            if c_out.get(&b).copied() != Some(rout)
                                || c_in.get(&b).copied() != Some(rin)
                            {
                                c_out.insert(b, rout);
                                c_in.insert(b, rin);
                                c_changed = true;
                            }
                        }
                    }
                    plan.carrier_slots.insert(v);
                    if let Some(dii) = def_ii_opt {
                        plan.carrier_store_after_inst.insert((def_bb, dii), v);
                    } else {
                        let ent = plan.carrier_store_on_entry.entry(def_bb).or_default();
                        if !ent.contains(&v) {
                            ent.push(v);
                        }
                    }
                    let term_ro = term_ro_use_blocks.get(&v);
                    for &b in &carrier_region {
                        if b != def_bb && !c_in.get(&b).copied().unwrap_or(false) {
                            continue;
                        }
                        let edges = succ_edges.get(&b).map(Vec::as_slice).unwrap_or(&[]);
                        let rout = c_out.get(&b).copied().unwrap_or(false);
                        if !rout {
                            if term_ro.is_some_and(|s| s.contains(&b)) {
                                let entry = plan.before_term_cow_drops.entry(b).or_default();
                                if !entry.contains(&v) {
                                    entry.push(v);
                                }
                            } else if let Some(&last_ii) = last_use_in_bb.get(&(v, b)) {
                                let entry = plan.after_inst.entry((b, last_ii)).or_default();
                                if !entry.contains(&v) {
                                    entry.push(v);
                                }
                            } else {
                                let entry = plan.before_term_cow_drops.entry(b).or_default();
                                if !entry.contains(&v) {
                                    entry.push(v);
                                }
                            }
                        } else {
                            for &(ek, s) in edges {
                                let s_live = s != def_bb
                                    && !strict_doms_of_def.contains(&s)
                                    && c_in.get(&s).copied().unwrap_or(false);
                                if !s_live {
                                    push_edge_drop(plan, b, ek, s, v);
                                }
                            }
                        }
                    }
                    continue;
                }
            }
        }

        // Greatest fixpoint: MUST-unconsumed inside `dom_region`.
        let mut uncons_in: BTreeMap<BlockId, bool> =
            dom_region.iter().map(|&b| (b, true)).collect();
        let mut uncons_out: BTreeMap<BlockId, bool> = dom_region
            .iter()
            .map(|&b| (b, !is_inst_cons(b)))
            .collect();
        let mut u_changed = true;
        while u_changed {
            u_changed = false;
            for &b in &dom_region {
                if b == def_bb {
                    continue;
                }
                let ps = pred_edges.get(&b).map(Vec::as_slice).unwrap_or(&[]);
                let nin = !ps.is_empty()
                    && ps.iter().all(|&(p, ek)| {
                        dom_region.contains(&p)
                            && uncons_out.get(&p).copied().unwrap_or(false)
                            && !is_edge_cons(p, ek)
                    });
                let nout = nin && !is_inst_cons(b);
                if uncons_in.get(&b).copied() != Some(nin)
                    || uncons_out.get(&b).copied() != Some(nout)
                {
                    uncons_in.insert(b, nin);
                    uncons_out.insert(b, nout);
                    u_changed = true;
                }
            }
        }

        // Least fixpoint: MAY-reach-any-use over ALL reachable blocks (never crossing back to
        // `def_bb`, and never propagating past trapping blocks while preserving pre-trap uses
        // inside them and uses across non-dominating joins!).
        let mut can_reach_in: BTreeMap<BlockId, bool> = reachable
            .iter()
            .map(|&b| (b, all_ubs.contains(&b)))
            .collect();
        let mut can_reach_out: BTreeMap<BlockId, bool> =
            reachable.iter().map(|&b| (b, false)).collect();
        let mut r_changed = true;
        while r_changed {
            r_changed = false;
            for &b in &reachable {
                let rout = if trapping.contains(&b) {
                    false
                } else {
                    let edges = succ_edges.get(&b).map(Vec::as_slice).unwrap_or(&[]);
                    edges.iter().any(|&(_, s)| {
                        s != def_bb && can_reach_in.get(&s).copied().unwrap_or(false)
                    })
                };
                let rin = all_ubs.contains(&b) || rout;
                if can_reach_out.get(&b).copied() != Some(rout)
                    || can_reach_in.get(&b).copied() != Some(rin)
                {
                    can_reach_out.insert(b, rout);
                    can_reach_in.insert(b, rin);
                    r_changed = true;
                }
            }
        }

        // Emit drops at the exact deadness frontier where `uncons_out[b]` holds.
        let term_ro = term_ro_use_blocks.get(&v);
        for &b in &dom_region {
            if !uncons_out.get(&b).copied().unwrap_or(false) {
                continue;
            }
            if b != def_bb && !can_reach_in.get(&b).copied().unwrap_or(false) {
                continue;
            }
            let edges = succ_edges.get(&b).map(Vec::as_slice).unwrap_or(&[]);
            let any_edge_cons = edges.iter().any(|&(ek, _)| is_edge_cons(b, ek));
            let rout = can_reach_out.get(&b).copied().unwrap_or(false);
            if !rout && !any_edge_cons {
                if term_ro.is_some_and(|s| s.contains(&b)) {
                    let entry = plan.before_term_cow_drops.entry(b).or_default();
                    if !entry.contains(&v) {
                        entry.push(v);
                    }
                } else if let Some(&last_ii) = last_use_in_bb.get(&(v, b)) {
                    let entry = plan.after_inst.entry((b, last_ii)).or_default();
                    if !entry.contains(&v) {
                        entry.push(v);
                    }
                } else {
                    let entry = plan.before_term_cow_drops.entry(b).or_default();
                    if !entry.contains(&v) {
                        entry.push(v);
                    }
                }
            } else {
                for &(ek, s) in edges {
                    if is_edge_cons(b, ek) {
                        continue;
                    }
                    let s_live = s != def_bb
                        && can_reach_in.get(&s).copied().unwrap_or(false);
                    if !s_live {
                        push_edge_drop(plan, b, ek, s, v);
                    }
                }
            }
        }
    }
}
