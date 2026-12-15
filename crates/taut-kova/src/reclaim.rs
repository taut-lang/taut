//! Fail-Closed Heap Reclamation & Ownership Analyses for the Taut -> Kova KIR Backend.
//!
//! All passes here strictly preserve Taut's MVS copy-on-write and zero-UAF invariants:
//! 1. `compute_fresh_enum_return_fns`: interprocedural fixpoint identifying functions that
//!    exclusively return freshly heap-allocated enums (`AllocEnum` / forwarding calls).
//! 2. `compute_freeable_enum_load_sites`: per-`EnumFieldLoad` CFG forward-deadness check
//!    authorizing immediate `@kova_taut_free_words` on non-escaping single-unwrap `Result`/`Option`.
//! 3. `compute_field_store_reclaim_sites`: per-site `FieldStore` analysis authorizing safe
//!    `rc_dec` of overwritten COW `List`/`Bytes` record fields when no raw alias remains live.
//! 4. `compute_reclaim_overwrite_locals`: local/`inout` COW slot ownership analysis authorizing
//!    `StoreLocal` `rc_dec` of overwritten owned handles paired with dead-move slot zeroing.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::flat_enum::FlatEnumRegistry;
use super::prep::KovaProgramMeta;
use super::ssa_opt::{visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::is_non_escaping_readonly_sig;

/// True if builtin `callee` neither mutates nor escapes argument `arg_idx` (read-only borrow,
/// e.g. `src` in `bytes_append_range(dst, src, start, count)` or `bytes_push_text(dst, s)`).
pub(crate) fn builtin_arg_is_non_escaping_ro(callee: &str, arg_idx: usize) -> bool {
    if is_readonly_builtin_name(callee) {
        return true;
    }
    match callee {
        "bytes_append_range"
        | "bytes_append"
        | "bytes_push_text"
        | "bytes_write_text"
        | "list_extend"
        | "buf_push"
        | "buf_push_str"
        | "buf_push_text"
        | "buf_push_slice"
        | "buf_push_bytes_range" => arg_idx == 1,
        "str_concat"
        | "text_concat"
        | "__mir_str_concat"
        | "bytes_eq_range"
        | "str_eq"
        | "str_cmp"
        | "bytes_eq"
        | "str_starts_with"
        | "str_ends_with"
        | "str_contains"
        | "__taut_assert_eq_str"
        | "__taut_assert_eq_text"
        | "str_index_of"
        | "str_last_index_of"
        | "str_split"
        | "text_split"
        | "sys_write_file"
        | "sys_fs_write_bytes"
        | "sys_fs_rename" => arg_idx <= 1,
        "str_replace_all" | "text_replace_all" => arg_idx <= 2,
        "__mir_slice"
        | "bytes_from_text"
        | "text_to_bytes"
        | "text_from_bytes"
        | "bytes_to_text"
        | "bytes_to_hex"
        | "bytes_copy_slice"
        | "bytes_slice"
        | "bytes_slice_to_text"
        | "str_slice"
        | "text_slice"
        | "str_trim"
        | "str_to_lower"
        | "str_to_upper"
        | "list_slice"
        | "list_clone"
        | "bytes_clone"
        | "text_clone"
        | "cstr_to_text"
        | "print"
        | "println"
        | "__print_text"
        | "__print_text_part"
        | "Console.print"
        | "Console.println"
        | "Console.eprint"
        | "Console.eprintln"
        | "sys_read_file"
        | "sys_fs_read_bytes"
        | "sys_fs_read_file_bytes"
        | "sys_fs_stat"
        | "sys_fs_exists"
        | "sys_fs_mkdir"
        | "sys_fs_remove"
        | "sys_exec"
        | "sys_exec_args"
        | "sys_exec_stderr"
        | "sys_env"
        | "mutex_get"
        | "mutex_set"
        | "mutex_lock"
        | "mutex_unlock"
        | "taut_mutex_get"
        | "taut_mutex_set"
        | "atomic_load"
        | "atomic_store"
        | "atomic_add"
        | "atomic_sub"
        | "atomic_cas"
        | "atomic_cas_val"
        | "atomic_xchg"
        | "atomic_fetch_add"
        | "taut_atomic_load"
        | "taut_atomic_store"
        | "taut_atomic_add"
        | "taut_atomic_cas"
        | "chan_send"
        | "chan_try_send"
        | "chan_recv"
        | "chan_try_recv"
        | "chan_close"
        | "chan_is_closed"
        | "chan_len"
        | "weak_new"
        | "weak_upgrade"
        | "weak_is_alive"
        | "taut_weak_new"
        | "taut_weak_upgrade"
        | "taut_weak_is_alive"
        | "__call_closure"
        | "__cell_get"
        | "cell_get"
        | "thread_spawn"
        | "taut_thread_spawn"
        | "blocking_spawn"
        | "taut_blocking_spawn_closure"
        | "__mir_format_str" => arg_idx == 0,
        _ => false,
    }
}

/// True if builtin container method `method` (when no user `FnSig` exists) borrows parameter
/// `arg_idx` read-only without consuming or escaping it (`arg_idx == 0` is the receiver,
/// `arg_idx == 1 + i` is `args[i]`).
pub(crate) fn builtin_method_arg_is_non_escaping_ro(method: &str, arg_idx: usize) -> bool {
    if is_readonly_method_name(method) {
        return true;
    }
    match method {
        "to_bytes" | "to_text" | "to_hex" | "trim" | "to_lower" | "to_upper" | "slice"
        | "copy_slice" | "clone" | "as_cstr_ptr" => arg_idx == 0,
        "split" => arg_idx <= 1,
        "replace_all" => arg_idx <= 2,
        "append" | "append_range" | "push_text" | "write_text" | "extend" => arg_idx == 1,
        _ => false,
    }
}

/// Identify synchronous non-escaping closure parameter positions (`sync_closure_params`):
/// bit `ci` is set for function `g` iff non-`inout` `Ptr` parameter `ci` is NEVER reassigned,
/// address-taken, stored, returned, or escaped, and is ONLY ever consumed as `args[0]` of
/// `__call_closure` (or forwarded to another `sync_closure_params` position).
fn compute_sync_closure_params<'a>(
    funcs: &[&'a MirFunction],
    sigs: &BTreeMap<String, FnSig>,
) -> BTreeMap<&'a str, u64> {
    let mut masks: BTreeMap<&'a str, u64> = BTreeMap::new();
    for f in funcs {
        if let Some(sig) = sigs.get(&f.name) {
            let mut m = 0u64;
            for (pi, pty) in sig.params.iter().enumerate() {
                if pi < 64 && *pty == KirScalar::Ptr && !sig.inout_indices.contains(&pi) {
                    m |= 1u64 << pi;
                }
            }
            if m != 0 {
                masks.insert(f.name.as_str(), m);
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for f in funcs {
            let cur = masks.get(f.name.as_str()).copied().unwrap_or(0);
            if cur == 0 {
                continue;
            }
            let mut clear = 0u64;
            for pi in 0..f.params.len().min(64) {
                if ((cur >> pi) & 1) == 0 {
                    continue;
                }
                let pname = f.params[pi].0.as_str();
                let mut pvals: BTreeSet<MirVal> = BTreeSet::new();
                let mut safe = true;
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        match inst {
                            MirInst::LoadLocal { dst, name, .. } if name == pname => {
                                pvals.insert(*dst);
                            }
                            MirInst::StoreLocal { name, .. }
                            | MirInst::AddrOfLocal { name, .. }
                            | MirInst::StoreIndex { target: name, .. }
                                if name == pname =>
                            {
                                safe = false;
                            }
                            MirInst::MethodCall { dst, inout_slot, inout_field, .. }
                                if inout_slot.as_deref() == Some(pname)
                                    || inout_field.as_ref().is_some_and(|(s, _)| s == pname)
                                    || f.call_inout_writebacks
                                        .get(dst)
                                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == pname)) =>
                            {
                                safe = false;
                            }
                            MirInst::Call { dst, .. }
                                if f.call_inout_writebacks
                                    .get(dst)
                                    .is_some_and(|ps| ps.iter().any(|(_, s)| s == pname)) =>
                            {
                                safe = false;
                            }
                            _ => {}
                        }
                    }
                }
                if !safe {
                    clear |= 1u64 << pi;
                    continue;
                }
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        match inst {
                            MirInst::Call { callee, args, .. } => {
                                for (ai, a) in args.iter().enumerate() {
                                    if !pvals.contains(a) {
                                        continue;
                                    }
                                    let ok = (callee == "__call_closure" && ai == 0)
                                        || masks
                                            .get(callee.as_str())
                                            .is_some_and(|cm| ai < 64 && ((cm >> ai) & 1) != 0);
                                    if !ok {
                                        safe = false;
                                    }
                                }
                            }
                            _ => {
                                visit_inst_uses(inst, |v| {
                                    if pvals.contains(&v) {
                                        safe = false;
                                    }
                                });
                            }
                        }
                    }
                    visit_term_uses(&bb.term, |v| {
                        if pvals.contains(&v) {
                            safe = false;
                        }
                    });
                }
                if !safe {
                    clear |= 1u64 << pi;
                }
            }
            if clear != 0 {
                if let Some(m) = masks.get_mut(f.name.as_str()) {
                    *m &= !clear;
                    changed = true;
                }
            }
        }
    }
    masks
}

/// True iff every syntactic use of `clo_val` in `f` passes it exclusively to a verified
/// synchronous non-escaping closure parameter position in `sync_closure_params`.
fn closure_val_only_sync_consumed(
    f: &MirFunction,
    clo_val: MirVal,
    sync_closure_params: &BTreeMap<&str, u64>,
) -> bool {
    let mut ok = true;
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { callee, args, .. } => {
                    for (ai, a) in args.iter().enumerate() {
                        if *a == clo_val
                            && !sync_closure_params
                                .get(callee.as_str())
                                .is_some_and(|cm| ai < 64 && ((cm >> ai) & 1) != 0)
                        {
                            ok = false;
                        }
                    }
                }
                _ => {
                    visit_inst_uses(inst, |v| {
                        if v == clo_val {
                            ok = false;
                        }
                    });
                }
            }
        }
        visit_term_uses(&bb.term, |v| {
            if v == clo_val {
                ok = false;
            }
        });
    }
    ok
}

/// True if `LoadIndex` on `target_tn` returns an independent copy or static `.rodata` singleton
/// with zero heap aliasing into `target` (flat-POD records, flat enums, `Bytes`, `Text`).
fn load_index_is_independent_copy(
    target_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    flat_pod_list_words_if_enabled(target_tn, flat_pod_enabled, meta).is_some()
        || flat_enums.is_flat_enum_list(target_tn)
        || is_known_byte_seq_ty_name(target_tn)
}

/// Fail-closed check that closure body `cf` never mutates or escapes capture slot `slot`
/// (and never escapes its environment pointer `param 0` outside `__closure_get`).
#[allow(clippy::too_many_arguments)]
fn closure_capture_is_ro(
    cf: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    const_ints: &BTreeMap<MirVal, i64>,
    slot: i64,
    sigs: &BTreeMap<String, FnSig>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    let Some((env_name, _)) = cf.params.first() else {
        return false;
    };
    let inout_names: BTreeSet<&str> = cf
        .inout_params
        .iter()
        .filter_map(|&pi| cf.params.get(pi).map(|(n, _)| n.as_str()))
        .collect();
    if inout_names.contains(env_name.as_str()) {
        return false;
    }
    let mut env_vals: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &cf.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { dst, name, .. } if name == env_name => {
                    env_vals.insert(*dst);
                }
                MirInst::StoreLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. }
                | MirInst::StoreIndex { target: name, .. }
                    if name == env_name =>
                {
                    return false;
                }
                _ => {}
            }
        }
    }
    let mut tainted_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut tainted_locals: BTreeSet<String> = BTreeSet::new();
    for bb in &cf.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { dst, callee, args, .. }
                    if callee == "__closure_get" && args.len() == 2 && env_vals.contains(&args[0]) =>
                {
                    if env_vals.contains(&args[1]) {
                        return false;
                    }
                    let Some(&idx) = const_ints.get(&args[1]) else {
                        return false;
                    };
                    if idx == slot {
                        tainted_vals.insert(*dst);
                    }
                }
                _ => {
                    let mut bad_env = false;
                    visit_inst_uses(inst, |v| {
                        if env_vals.contains(&v) {
                            bad_env = true;
                        }
                    });
                    if bad_env {
                        return false;
                    }
                }
            }
        }
        let mut bad_env = false;
        visit_term_uses(&bb.term, |v| {
            if env_vals.contains(&v) {
                bad_env = true;
            }
        });
        if bad_env {
            return false;
        }
    }
    if tainted_vals.is_empty() {
        return true;
    }
    let is_ptr_like = |v: MirVal| val_tys.get(&v).copied().unwrap_or(KirScalar::Ptr) == KirScalar::Ptr;
    let mut tainted_raw_ptrs: BTreeSet<MirVal> = BTreeSet::new();
    let mut tainted_raw_ptr_locals: BTreeSet<String> = BTreeSet::new();
    let mut tchanged = true;
    while tchanged {
        tchanged = false;
        for bb in &cf.blocks {
            for inst in &bb.insts {
                if let Some((ok, _)) = super::borrow_release::step_raw_ptr_taint_inst(
                    cf, inst, sigs, val_ty_names, false, &tainted_locals,
                    &tainted_raw_ptr_locals, &mut tainted_vals, &mut tainted_raw_ptrs, &mut tchanged,
                ) {
                    if !ok {
                        return false;
                    }
                    continue;
                }
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        if tainted_raw_ptr_locals.contains(name) {
                            if tainted_raw_ptrs.insert(*dst) { tchanged = true; }
                            if tainted_vals.insert(*dst) { tchanged = true; }
                        } else if tainted_locals.contains(name) && tainted_vals.insert(*dst) {
                            tchanged = true;
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if tainted_vals.contains(val) {
                            if inout_names.contains(name.as_str()) {
                                return false;
                            }
                            if tainted_raw_ptrs.contains(val)
                                && tainted_raw_ptr_locals.insert(name.clone())
                            {
                                tchanged = true;
                            }
                            if tainted_locals.insert(name.clone()) {
                                tchanged = true;
                            }
                        }
                    }
                    MirInst::FieldLoad { dst, target, .. }
                    | MirInst::TupleLoad { dst, target, .. }
                    | MirInst::EnumFieldLoad { dst, target, .. } => {
                        if tainted_vals.contains(target)
                            && is_ptr_like(*dst)
                            && tainted_vals.insert(*dst)
                        {
                            tchanged = true;
                        }
                    }
                    MirInst::LoadIndex { dst, target, .. } => {
                        if tainted_vals.contains(target)
                            && is_ptr_like(*dst)
                            && !load_index_is_independent_copy(
                                val_ty_names.get(target).map(String::as_str),
                                flat_pod_enabled,
                                flat_enums,
                                meta,
                            )
                            && tainted_vals.insert(*dst)
                        {
                            tchanged = true;
                        }
                    }
                    MirInst::StoreIndex { target, val, .. } => {
                        if tainted_locals.contains(target) || tainted_vals.contains(val) {
                            return false;
                        }
                    }
                    MirInst::FieldStore { target, val, .. } => {
                        if tainted_vals.contains(target) || tainted_vals.contains(val) {
                            return false;
                        }
                    }
                    MirInst::MemStore { ptr, val, .. } => {
                        if tainted_vals.contains(ptr) || tainted_vals.contains(val) {
                            return false;
                        }
                    }
                    MirInst::AllocRecord { fields, .. } => {
                        if fields.iter().any(|(_, fv)| tainted_vals.contains(fv)) {
                            return false;
                        }
                    }
                    MirInst::AllocEnum { fields, .. } => {
                        if fields.iter().any(|fv| tainted_vals.contains(fv)) {
                            return false;
                        }
                    }
                    MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                        if elems.iter().any(|ev| tainted_vals.contains(ev)) {
                            return false;
                        }
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        let tainted_idxs: Vec<usize> = args
                            .iter()
                            .enumerate()
                            .filter(|(_, a)| tainted_vals.contains(a))
                            .map(|(ai, _)| ai)
                            .collect();
                        if tainted_idxs.is_empty() {
                            continue;
                        }
                        if let Some(csig) = sigs.get(callee) {
                            if tainted_idxs.iter().all(|&ai| csig.param_is_non_escaping_ro(ai)) {
                            } else if csig.is_pure_readonly && csig.inout_indices.is_empty() {
                                if is_ptr_like(*dst) && tainted_vals.insert(*dst) {
                                    tchanged = true;
                                }
                            } else {
                                return false;
                            }
                        } else if tainted_idxs
                            .iter()
                            .all(|&ai| builtin_arg_is_non_escaping_ro(callee, ai))
                        {
                        } else {
                            return false;
                        }
                    }
                    MirInst::MethodCall { dst, receiver, method, args, inout_slot, inout_field, .. } => {
                        if inout_slot.as_ref().is_some_and(|s| tainted_locals.contains(s))
                            || inout_field.as_ref().is_some_and(|(s, _)| tainted_locals.contains(s))
                            || cf.call_inout_writebacks
                                .get(dst)
                                .is_some_and(|ps| ps.iter().any(|(_, s)| tainted_locals.contains(s)))
                        {
                            return false;
                        }
                        let recv_t = tainted_vals.contains(receiver);
                        let arg_ts: Vec<usize> = args
                            .iter()
                            .enumerate()
                            .filter(|(_, a)| tainted_vals.contains(a))
                            .map(|(ai, _)| ai)
                            .collect();
                        if !recv_t && arg_ts.is_empty() {
                            continue;
                        }
                        if is_readonly_method_name(method) {
                        } else if let Some(msig) = resolve_method_sig(
                            sigs,
                            val_ty_names.get(receiver).map(String::as_str),
                            method,
                        ) {
                            let recv_ok = !recv_t || msig.param_is_non_escaping_ro(0);
                            let args_ok = arg_ts.iter().all(|&ai| msig.param_is_non_escaping_ro(1 + ai));
                            if recv_ok && args_ok {
                            } else if msig.is_pure_readonly && msig.inout_indices.is_empty() {
                                if is_ptr_like(*dst) && tainted_vals.insert(*dst) {
                                    tchanged = true;
                                }
                            } else {
                                return false;
                            }
                        } else {
                            return false;
                        }
                    }
                    MirInst::AddrOfLocal { name, .. } => {
                        if tainted_locals.contains(name) {
                            return false;
                        }
                    }
                    _ => {}
                }
            }
            match &bb.term {
                MirTerminator::Return(Some(rv)) => {
                    if tainted_vals.contains(rv) {
                        return false;
                    }
                }
                MirTerminator::Jump { target, args } => {
                    if let Some(tbb) = cf.blocks.iter().find(|b| b.id == *target) {
                        for (a, p) in args.iter().zip(tbb.params.iter()) {
                            if tainted_raw_ptrs.contains(a) && tainted_raw_ptrs.insert(p.val) {
                                tchanged = true;
                            }
                            if tainted_vals.contains(a) && tainted_vals.insert(p.val) {
                                tchanged = true;
                            }
                        }
                    }
                }
                MirTerminator::Branch { then_bb, then_args, else_bb, else_args, .. } => {
                    for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                        if let Some(tbb) = cf.blocks.iter().find(|b| b.id == tgt) {
                            for (a, p) in a_list.iter().zip(tbb.params.iter()) {
                                if tainted_raw_ptrs.contains(a) && tainted_raw_ptrs.insert(p.val) {
                                    tchanged = true;
                                }
                                if tainted_vals.contains(a) && tainted_vals.insert(p.val) {
                                    tchanged = true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    true
}

/// Fail-closed per-parameter fixpoint computing `FnSig::non_escaping_ro_param_mask`:
/// bit `pi` is set iff non-`inout` pointer parameter `pi` (and every pointer transitively loaded
/// from it) is NEVER mutated, NEVER stored into any heap/container/`inout` slot, NEVER passed to
/// an escaping/mutating callee parameter, and NEVER returned.
///
/// Works for BOTH read-only functions (`LinearMemory.check_range -> Result[Int, WasmError]`) AND
/// `inout` methods with read-only source arguments (`Bytes.append_range(inout self, src, ...)`,
/// `AsyncByteStream.write_chunk(inout self, data)`, `LinearMemory.write_bytes_at(inout self, ..., src)`),
/// eliminating spurious `rc_inc` leaks and `self[-8] = 2` CoW poisoning across all callers!
pub(crate) fn compute_params_non_escaping_ro(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &mut BTreeMap<String, FnSig>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
) {
    let fn_by_name: BTreeMap<&str, usize> = funcs
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    let mut const_texts: Vec<BTreeMap<MirVal, String>> = Vec::with_capacity(funcs.len());
    let mut const_ints: Vec<BTreeMap<MirVal, i64>> = Vec::with_capacity(funcs.len());
    for f in funcs {
        let mut ct = BTreeMap::new();
        let mut ci = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstText { dst, val } => {
                        ct.insert(*dst, val.clone());
                    }
                    MirInst::ConstInt { dst, val } => {
                        ci.insert(*dst, *val);
                    }
                    _ => {}
                }
            }
        }
        const_texts.push(ct);
        const_ints.push(ci);
    }
    let sync_closure_params = compute_sync_closure_params(funcs, sigs);

    for f in funcs {
        if let Some(sig) = sigs.get_mut(&f.name) {
            let mut mask = 0u64;
            for (pi, pty) in sig.params.iter().enumerate() {
                if pi < 64
                    && (*pty == KirScalar::Ptr
                        || super::borrow_release::is_raw_ptr_param_ty(sig, pi))
                    && !sig.inout_indices.contains(&pi)
                {
                    mask |= 1u64 << pi;
                }
            }
            sig.non_escaping_ro_param_mask = mask;
            sig.shell_non_escaping_ro_mask = mask;
        }
    }

    for shell_only in [false, true] {
    let mut changed = true;
    let mut raw_changed_prev = true;
    while changed {
        changed = false;
        let mut raw_changed_this = false;
        for (fi, f) in funcs.iter().enumerate() {
            let Some(sig) = sigs.get(&f.name) else {
                continue;
            };
            let cur_mask = if shell_only {
                sig.shell_non_escaping_ro_mask
            } else {
                sig.non_escaping_ro_param_mask
            };
            let cur_pure_raw = sig.pure_raw_ptr_return_mask;
            if cur_mask == 0 && (shell_only || (!raw_changed_prev && cur_pure_raw == 0)) {
                continue;
            }
            let (val_tys, _, val_ty_names, _) = &inferred_funcs[fi];
            let inout_names: BTreeSet<&str> = f
                .params
                .iter()
                .enumerate()
                .filter(|(pi, _)| sig.inout_indices.contains(pi))
                .map(|(_, (n, _))| n.as_str())
                .collect();
            let is_ptr_like =
                |v: MirVal| val_tys.get(&v).copied().unwrap_or(KirScalar::Ptr) == KirScalar::Ptr;

            let mut clear_mask = 0u64;
            let mut add_raw_mask = 0u64;
            let mut set_pure_raw_mask = 0u64;
            let mut clear_pure_raw_mask = 0u64;
            let mut add_raw_esc_mask = 0u64;
            for pi in 0..f.params.len().min(64) {
                let bit_live = ((cur_mask >> pi) & 1) != 0;
                let is_raw_param = super::borrow_release::is_raw_ptr_param_ty(sig, pi);
                let scan_raw = !shell_only
                    && (sig.params.get(pi) == Some(&KirScalar::Ptr) || is_raw_param)
                    && !sig.inout_indices.contains(&pi)
                    && (raw_changed_prev || ((cur_pure_raw >> pi) & 1) != 0);
                if !bit_live && !scan_raw {
                    continue;
                }
                let mut tainted_locals: BTreeSet<String> = BTreeSet::new();
                let mut tainted_vals: BTreeSet<MirVal> = BTreeSet::new();
                let mut tainted_raw_ptrs: BTreeSet<MirVal> = BTreeSet::new();
                let mut tainted_raw_ptr_locals: BTreeSet<String> = BTreeSet::new();
                tainted_locals.insert(f.params[pi].0.clone());
                if is_raw_param {
                    tainted_raw_ptr_locals.insert(f.params[pi].0.clone());
                }

                let mut mutated_or_escaped = false;
                let mut raw_ptr_escaped_non_ret = false;
                let mut returns_raw_ptr = false;
                let mut tchanged = true;
                while tchanged
                    && !(mutated_or_escaped
                        && (shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret)))
                {
                    tchanged = false;
                    'scan: for bb in &f.blocks {
                        for inst in &bb.insts {
                            if let Some((ok, raw_esc)) =
                                super::borrow_release::step_raw_ptr_taint_inst(
                                    f, inst, sigs, val_ty_names, shell_only, &tainted_locals,
                                    &tainted_raw_ptr_locals, &mut tainted_vals,
                                    &mut tainted_raw_ptrs, &mut tchanged,
                                )
                            {
                                if !ok {
                                    mutated_or_escaped = true;
                                    raw_ptr_escaped_non_ret |= raw_esc;
                                    if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) {
                                        break 'scan;
                                    }
                                }
                                continue;
                            }
                            match inst {
                                MirInst::LoadLocal { dst, name, .. } => {
                                    if tainted_raw_ptr_locals.contains(name) {
                                        if tainted_raw_ptrs.insert(*dst) { tchanged = true; }
                                        if tainted_vals.insert(*dst) { tchanged = true; }
                                    } else if tainted_locals.contains(name)
                                        && is_ptr_like(*dst)
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::StoreLocal { name, val } => {
                                    if tainted_vals.contains(val) {
                                        if inout_names.contains(name.as_str()) {
                                            mutated_or_escaped = true;
                                            raw_ptr_escaped_non_ret |= tainted_raw_ptrs.contains(val);
                                            if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                        }
                                        if tainted_raw_ptrs.contains(val)
                                            && tainted_raw_ptr_locals.insert(name.clone())
                                        {
                                            tchanged = true;
                                        }
                                        if tainted_locals.insert(name.clone()) {
                                            tchanged = true;
                                        }
                                    }
                                }
                                MirInst::FieldLoad { dst, target, .. }
                                | MirInst::TupleLoad { dst, target, .. }
                                | MirInst::EnumFieldLoad { dst, target, .. } => {
                                    if !shell_only
                                        && tainted_vals.contains(target)
                                        && is_ptr_like(*dst)
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::LoadIndex { dst, target, .. } => {
                                    if !shell_only
                                        && tainted_vals.contains(target)
                                        && is_ptr_like(*dst)
                                        && !load_index_is_independent_copy(
                                            val_ty_names.get(target).map(String::as_str),
                                            flat_pod_enabled,
                                            flat_enums,
                                            meta,
                                        )
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::StoreIndex { target, val, .. } => {
                                    if tainted_locals.contains(target) || tainted_vals.contains(val) {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= tainted_raw_ptrs.contains(val);
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::FieldStore { target, val, .. } => {
                                    if tainted_vals.contains(target) || tainted_vals.contains(val) {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= tainted_raw_ptrs.contains(val);
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::MemStore { ptr, val, .. } => {
                                    if tainted_vals.contains(ptr) || tainted_vals.contains(val) {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= tainted_raw_ptrs.contains(val);
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::AllocRecord { fields, .. } => {
                                    if fields.iter().any(|(_, fv)| tainted_vals.contains(fv)) {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= fields.iter().any(|(_, fv)| tainted_raw_ptrs.contains(fv));
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::AllocEnum { fields, .. } => {
                                    if fields.iter().any(|fv| tainted_vals.contains(fv)) {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= fields.iter().any(|fv| tainted_raw_ptrs.contains(fv));
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::AllocList { elems, .. }
                                | MirInst::AllocTuple { elems, .. } => {
                                    if elems.iter().any(|ev| tainted_vals.contains(ev)) {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= elems.iter().any(|ev| tainted_raw_ptrs.contains(ev));
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::Call { dst, callee, args, .. } => {
                                    let tainted_idxs: Vec<usize> = args
                                        .iter()
                                        .enumerate()
                                        .filter(|(_, a)| tainted_vals.contains(a))
                                        .map(|(ai, _)| ai)
                                        .collect();
                                    if tainted_idxs.is_empty() {
                                        continue;
                                    }
                                    if let Some(csig) = sigs.get(callee) {
                                        let all_ro = tainted_idxs.iter().all(|&ai| {
                                            if shell_only {
                                                csig.param_is_shell_non_escaping_ro(ai)
                                            } else {
                                                csig.param_is_non_escaping_ro(ai)
                                            }
                                        });
                                        if all_ro {
                                        } else if csig.is_pure_readonly && csig.inout_indices.is_empty() {
                                            if is_ptr_like(*dst) && tainted_vals.insert(*dst) {
                                                tchanged = true;
                                            }
                                        } else {
                                            mutated_or_escaped = true;
                                            raw_ptr_escaped_non_ret |= tainted_idxs.iter().any(|&ai| tainted_raw_ptrs.contains(&args[ai]));
                                            if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                        }
                                    } else if !shell_only
                                        && callee == "__make_closure"
                                        && args.len() >= 2
                                        && tainted_idxs.iter().all(|&ai| ai >= 2)
                                        && closure_val_only_sync_consumed(f, *dst, &sync_closure_params)
                                        && const_texts[fi]
                                            .get(&args[0])
                                            .and_then(|cf_nm| fn_by_name.get(cf_nm.as_str()).copied())
                                            .is_some_and(|cfi| {
                                                let (ref c_tys, _, ref c_tnames, _) = inferred_funcs[cfi];
                                                tainted_idxs.iter().all(|&ai| {
                                                    closure_capture_is_ro(
                                                        funcs[cfi], c_tys, c_tnames, &const_ints[cfi],
                                                        (ai - 1) as i64, sigs, flat_pod_enabled, flat_enums, meta,
                                                    )
                                                })
                                            })
                                    {
                                    } else if tainted_idxs
                                        .iter()
                                        .all(|&ai| builtin_arg_is_non_escaping_ro(callee, ai))
                                    {
                                    } else if let Some((_, eret)) =
                                        meta.and_then(|m| m.extern_fns.get(callee))
                                    {
                                        mutated_or_escaped = true;
                                        if eret.as_deref().is_some_and(|r| {
                                            matches!(strip_type_generics(r).as_str(), "Ptr" | "MutPtr" | "CStr")
                                        }) && tainted_idxs.iter().any(|&ai| tainted_raw_ptrs.contains(&args[ai])) {
                                            tchanged |= tainted_raw_ptrs.insert(*dst) | tainted_vals.insert(*dst);
                                        }
                                        if shell_only { break 'scan; }
                                    } else if !shell_only
                                        && callee == "__call_closure"
                                        && is_std_ffi_scoped_view_fn(&f.name)
                                    {
                                        mutated_or_escaped = true;
                                    } else {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= tainted_idxs.iter().any(|&ai| tainted_raw_ptrs.contains(&args[ai]));
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::MethodCall {
                                    dst, receiver, method, args, inout_slot, inout_field, ..
                                } => {
                                    if inout_slot.as_ref().is_some_and(|s| tainted_locals.contains(s))
                                        || inout_field.as_ref().is_some_and(|(s, _)| tainted_locals.contains(s))
                                        || f.call_inout_writebacks.get(dst).is_some_and(|ps| ps.iter().any(|(_, s)| tainted_locals.contains(s)))
                                    {
                                        mutated_or_escaped = true;
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                    let recv_t = tainted_vals.contains(receiver);
                                    let arg_ts: Vec<usize> = args
                                        .iter()
                                        .enumerate()
                                        .filter(|(_, a)| tainted_vals.contains(a))
                                        .map(|(ai, _)| ai)
                                        .collect();
                                    if !recv_t && arg_ts.is_empty() {
                                        continue;
                                    }
                                    if is_readonly_method_name(method) {
                                    } else if let Some(msig) = resolve_method_sig(
                                        sigs, val_ty_names.get(receiver).map(String::as_str), method,
                                    ) {
                                        let recv_ok = !recv_t
                                            || if shell_only { msig.param_is_shell_non_escaping_ro(0) } else { msig.param_is_non_escaping_ro(0) };
                                        let args_ok = arg_ts.iter().all(|&ai| {
                                            if shell_only { msig.param_is_shell_non_escaping_ro(1 + ai) } else { msig.param_is_non_escaping_ro(1 + ai) }
                                        });
                                        if recv_ok && args_ok {
                                        } else if msig.is_pure_readonly && msig.inout_indices.is_empty() {
                                            if is_ptr_like(*dst) && tainted_vals.insert(*dst) { tchanged = true; }
                                        } else {
                                            mutated_or_escaped = true;
                                            raw_ptr_escaped_non_ret |= (recv_t && tainted_raw_ptrs.contains(receiver))
                                                || arg_ts.iter().any(|&ai| tainted_raw_ptrs.contains(&args[ai]));
                                            if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                        }
                                    } else {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= (recv_t && tainted_raw_ptrs.contains(receiver))
                                            || arg_ts.iter().any(|&ai| tainted_raw_ptrs.contains(&args[ai]));
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                MirInst::AddrOfLocal { name, .. } => {
                                    if tainted_locals.contains(name) {
                                        mutated_or_escaped = true;
                                        raw_ptr_escaped_non_ret |= tainted_raw_ptr_locals.contains(name);
                                        if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                    }
                                }
                                _ => {}
                            }
                        }
                        match &bb.term {
                            MirTerminator::Return(Some(rv)) => {
                                if tainted_raw_ptrs.contains(rv) {
                                    returns_raw_ptr = true;
                                    if shell_only || (mutated_or_escaped && raw_ptr_escaped_non_ret) { break 'scan; }
                                } else if tainted_vals.contains(rv) {
                                    mutated_or_escaped = true;
                                    if shell_only || (returns_raw_ptr && raw_ptr_escaped_non_ret) { break 'scan; }
                                }
                            }
                            MirTerminator::Jump { target, args } => {
                                if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                                    for (a, p) in args.iter().zip(tbb.params.iter()) {
                                        if tainted_raw_ptrs.contains(a) {
                                            if tainted_raw_ptrs.insert(p.val) { tchanged = true; }
                                            if tainted_vals.insert(p.val) { tchanged = true; }
                                        } else if tainted_vals.contains(a)
                                            && is_ptr_like(p.val)
                                            && tainted_vals.insert(p.val)
                                        {
                                            tchanged = true;
                                        }
                                    }
                                }
                            }
                            MirTerminator::Branch {
                                then_bb, then_args, else_bb, else_args, ..
                            } => {
                                for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == tgt) {
                                        for (a, p) in a_list.iter().zip(tbb.params.iter()) {
                                            if tainted_raw_ptrs.contains(a) {
                                                if tainted_raw_ptrs.insert(p.val) { tchanged = true; }
                                                if tainted_vals.insert(p.val) { tchanged = true; }
                                            } else if tainted_vals.contains(a)
                                                && is_ptr_like(p.val)
                                                && tainted_vals.insert(p.val)
                                            {
                                                tchanged = true;
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if (mutated_or_escaped || returns_raw_ptr) && bit_live {
                    clear_mask |= 1u64 << pi;
                }
                if !shell_only {
                    if raw_ptr_escaped_non_ret {
                        add_raw_esc_mask |= 1u64 << pi;
                    }
                    if returns_raw_ptr {
                        add_raw_mask |= 1u64 << pi;
                        if !mutated_or_escaped && !raw_ptr_escaped_non_ret {
                            set_pure_raw_mask |= 1u64 << pi;
                        } else {
                            clear_pure_raw_mask |= 1u64 << pi;
                        }
                    }
                }
            }
            if let Some(sig_mut) = sigs.get_mut(&f.name) {
                if clear_mask != 0 {
                    if shell_only {
                        sig_mut.shell_non_escaping_ro_mask &= !clear_mask;
                    } else {
                        sig_mut.non_escaping_ro_param_mask &= !clear_mask;
                    }
                    changed = true;
                }
                if !shell_only {
                    let new_raw = sig_mut.raw_ptr_return_param_mask | add_raw_mask;
                    let new_esc = sig_mut.raw_ptr_escape_param_mask | add_raw_esc_mask;
                    let new_pure =
                        (sig_mut.pure_raw_ptr_return_mask | set_pure_raw_mask)
                            & !clear_pure_raw_mask
                            & !new_esc;
                    if new_raw != sig_mut.raw_ptr_return_param_mask
                        || new_pure != sig_mut.pure_raw_ptr_return_mask
                        || new_esc != sig_mut.raw_ptr_escape_param_mask
                    {
                        sig_mut.raw_ptr_return_param_mask = new_raw;
                        sig_mut.pure_raw_ptr_return_mask = new_pure;
                        sig_mut.raw_ptr_escape_param_mask = new_esc;
                        changed = true;
                        raw_changed_this = true;
                    }
                }
            }
        }
        raw_changed_prev = raw_changed_this;
    }
    }
}

/// True if non-`inout` argument `a` at parameter index `param_idx` of `csig` can safely omit
/// `rc_inc` and `mark_record_shared` (never mutated, never escapes, and never aliases an `inout`
/// argument of the same call).
#[allow(clippy::too_many_arguments)]
pub(crate) fn call_arg_is_non_escaping_ro(
    csig: &FnSig,
    param_idx: usize,
    a: MirVal,
    args: &[MirVal],
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> bool {
    if csig.param_unsafe_raw_ptr(param_idx) {
        return false;
    }
    if is_non_escaping_readonly_sig(csig) {
        return true;
    }
    if !csig.param_is_non_escaping_ro(param_idx) && !csig.param_pure_returns_raw_ptr(param_idx) {
        return false;
    }
    let mut inout_locals: Vec<&str> = Vec::new();
    for &ii_idx in &csig.inout_indices {
        if let Some(av) = args.get(ii_idx) {
            if let Some(ln) = val_local_origin.get(av) {
                inout_locals.push(ln.as_str());
            } else if let Some((ft, _)) = val_field_origin.get(av)
                && let Some(ln) = val_local_origin.get(ft)
            {
                inout_locals.push(ln.as_str());
            }
        }
    }
    !call_arg_aliases_inout(a, &inout_locals, val_local_origin, val_field_origin)
}

/// True if argument `a` at parameter index `param_idx` of `msig` (`MethodCall`) can safely omit
/// `rc_inc` and `mark_record_shared`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn method_arg_is_non_escaping_ro(
    msig: &FnSig,
    param_idx: usize,
    a: MirVal,
    receiver: MirVal,
    args: &[MirVal],
    inout_slot: Option<&str>,
    inout_field: Option<(&str, &str)>,
    wb_map: &BTreeMap<usize, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> bool {
    if msig.param_unsafe_raw_ptr(param_idx) {
        return false;
    }
    if is_non_escaping_readonly_sig(msig) {
        return true;
    }
    if !msig.param_is_non_escaping_ro(param_idx) && !msig.param_pure_returns_raw_ptr(param_idx) {
        return false;
    }
    let mut inout_locals: Vec<&str> = Vec::new();
    if msig.inout_indices.contains(&0) {
        if let Some(sn) = inout_slot {
            inout_locals.push(sn);
        } else if let Some((sn, _)) = inout_field {
            inout_locals.push(sn);
        } else if let Some(ln) = val_local_origin.get(&receiver) {
            inout_locals.push(ln.as_str());
        } else if let Some((ft, _)) = val_field_origin.get(&receiver)
            && let Some(ln) = val_local_origin.get(ft)
        {
            inout_locals.push(ln.as_str());
        }
    }
    for &ii_idx in &msig.inout_indices {
        if ii_idx == 0 {
            continue;
        }
        if let Some(sn) = wb_map.get(&ii_idx) {
            inout_locals.push(sn.as_str());
        } else if let Some(av) = args.get(ii_idx - 1) {
            if let Some(ln) = val_local_origin.get(av) {
                inout_locals.push(ln.as_str());
            } else if let Some((ft, _)) = val_field_origin.get(av)
                && let Some(ln) = val_local_origin.get(ft)
            {
                inout_locals.push(ln.as_str());
            }
        }
    }
    !call_arg_aliases_inout(a, &inout_locals, val_local_origin, val_field_origin)
}

/// True if argument `a` may alias an `inout` receiver/argument of the same call.
pub(crate) fn call_arg_aliases_inout(
    a: MirVal,
    inout_locals: &[&str],
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> bool {
    if inout_locals.is_empty() {
        return false;
    }
    if let Some(ln) = val_local_origin.get(&a)
        && inout_locals.contains(&ln.as_str())
    {
        return true;
    }
    if let Some((parent, _)) = val_field_origin.get(&a)
        && let Some(pln) = val_local_origin.get(parent)
        && inout_locals.contains(&pln.as_str())
    {
        return true;
    }
    false
}

pub(crate) use super::borrow_release::{block_always_traps, compute_reachable_block_ids};

/// Fail-closed fixpoint identifying Taut functions whose every reachable `Return(Some(rv))`
/// returns a freshly heap-allocated enum (`MirInst::AllocEnum`, forwarding call to another
/// function in this set, or `BlockParam` whose every incoming edge is fresh, with zero aliasing
/// escapes). Safe for callers to `kova_taut_free_words` after a single moving `EnumFieldLoad`
/// unwrap (or on discarded `Result`/`Option` returns).
pub(crate) fn compute_fresh_enum_return_fns(
    funcs: &[&MirFunction],
    sigs: &BTreeMap<String, FnSig>,
    dead_return_fns: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut fresh_fns: BTreeSet<String> = funcs
        .iter()
        .filter(|f| {
            sigs.get(&f.name).is_some_and(|s| s.ret == KirRet::Scalar(KirScalar::Ptr))
                && !dead_return_fns.contains(&f.name)
        })
        .map(|f| f.name.clone())
        .collect();
    let reachable_per_fn: Vec<BTreeSet<BlockId>> =
        funcs.iter().map(|f| compute_reachable_block_ids(f)).collect();
    let mut changed = true;
    while changed {
        changed = false;
        let mut drop_fns: Vec<String> = Vec::new();
        for (fi, f) in funcs.iter().enumerate() {
            if !fresh_fns.contains(&f.name) {
                continue;
            }
            let reachable = &reachable_per_fn[fi];
            let mut local_fresh: BTreeSet<MirVal> = BTreeSet::new();
            let mut escaped: BTreeSet<MirVal> = BTreeSet::new();
            let mut has_ret = false;
            // Track return-only local slots (`var r = Ok(...); return r` / `match` result temps):
            // a non-param, non-address-taken local whose EVERY reachable `LoadLocal` flows ONLY
            // into `Return(Some(dst))` cannot alias across calls or loop iterations.
            let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
            let mut bad_ret_locals: BTreeSet<String> = BTreeSet::new();
            let mut ret_local_stores: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
            let mut ret_local_loads: BTreeMap<MirVal, String> = BTreeMap::new();
            let mut val_non_store_use: BTreeSet<MirVal> = BTreeSet::new();
            let mut val_store_count: BTreeMap<MirVal, usize> = BTreeMap::new();
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) {
                    continue;
                }
                for inst in &bb.insts {
                    match inst {
                        MirInst::LoadLocal { dst, name, .. } => {
                            if param_names.contains(name.as_str()) {
                                bad_ret_locals.insert(name.clone());
                            } else {
                                ret_local_loads.insert(*dst, name.clone());
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            if param_names.contains(name.as_str()) {
                                bad_ret_locals.insert(name.clone());
                            } else {
                                ret_local_stores.entry(name.clone()).or_default().push(*val);
                                *val_store_count.entry(*val).or_insert(0) += 1;
                            }
                        }
                        MirInst::AddrOfLocal { name, .. }
                        | MirInst::StoreIndex { target: name, .. } => {
                            bad_ret_locals.insert(name.clone());
                            visit_inst_uses(inst, |v| {
                                val_non_store_use.insert(v);
                            });
                        }
                        MirInst::MethodCall { dst, inout_slot, inout_field, .. } => {
                            if let Some(s) = inout_slot {
                                bad_ret_locals.insert(s.clone());
                            }
                            if let Some((s, _)) = inout_field {
                                bad_ret_locals.insert(s.clone());
                            }
                            if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                                for (_, s) in pairs {
                                    bad_ret_locals.insert(s.clone());
                                }
                            }
                            visit_inst_uses(inst, |v| {
                                val_non_store_use.insert(v);
                            });
                        }
                        MirInst::Call { dst, .. } => {
                            if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                                for (_, s) in pairs {
                                    bad_ret_locals.insert(s.clone());
                                }
                            }
                            visit_inst_uses(inst, |v| {
                                val_non_store_use.insert(v);
                            });
                        }
                        MirInst::EnumTagEq { .. } => {}
                        _ => {
                            visit_inst_uses(inst, |v| {
                                val_non_store_use.insert(v);
                            });
                        }
                    }
                }
                match &bb.term {
                    MirTerminator::Return(Some(_)) => {}
                    _ => {
                        visit_term_uses(&bb.term, |v| {
                            val_non_store_use.insert(v);
                        });
                    }
                }
            }
            for (ld_val, lname) in &ret_local_loads {
                if val_non_store_use.contains(ld_val) || val_store_count.contains_key(ld_val) {
                    bad_ret_locals.insert(lname.clone());
                }
            }
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) {
                    continue;
                }
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocEnum { dst, .. } => {
                            local_fresh.insert(*dst);
                        }
                        MirInst::Call { dst, callee, .. } if fresh_fns.contains(callee) => {
                            local_fresh.insert(*dst);
                        }
                        MirInst::MethodCall { dst, method, .. } => {
                            let suffix = format!("__{}", method);
                            let mut any = false;
                            let mut all_fresh = true;
                            for sname in sigs.keys() {
                                if sname.starts_with("__m__") && sname.ends_with(&suffix) {
                                    any = true;
                                    if !fresh_fns.contains(sname) {
                                        all_fresh = false;
                                        break;
                                    }
                                }
                            }
                            if any && all_fresh {
                                local_fresh.insert(*dst);
                            }
                            visit_inst_uses(inst, |v| {
                                escaped.insert(v);
                            });
                        }
                        MirInst::StoreLocal { name, val }
                            if !bad_ret_locals.contains(name)
                                && !val_non_store_use.contains(val)
                                && val_store_count.get(val).copied().unwrap_or(0) == 1 => {}
                        MirInst::EnumTagEq { .. } => {}
                        _ => {
                            visit_inst_uses(inst, |v| {
                                escaped.insert(v);
                            });
                        }
                    }
                }
            }
            // Propagate freshness through return-only locals whose EVERY stored value is fresh & unescaped.
            for (ld_val, lname) in &ret_local_loads {
                if !bad_ret_locals.contains(lname)
                    && let Some(stores) = ret_local_stores.get(lname)
                    && !stores.is_empty()
                    && stores.iter().all(|v| local_fresh.contains(v) && !escaped.contains(v))
                {
                    local_fresh.insert(*ld_val);
                }
            }
            // Propagate `local_fresh` through CFG merge `BlockParam`s when EVERY reachable
            // incoming argument to that parameter is an unescaped fresh enum!
            let mut incoming: BTreeMap<(BlockId, usize), Vec<MirVal>> = BTreeMap::new();
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || block_always_traps(bb) {
                    continue;
                }
                match &bb.term {
                    MirTerminator::Jump { target, args } => {
                        for (k, a) in args.iter().enumerate() {
                            incoming.entry((*target, k)).or_default().push(*a);
                        }
                    }
                    MirTerminator::Branch {
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                        ..
                    } => {
                        for (k, a) in then_args.iter().enumerate() {
                            incoming.entry((*then_bb, k)).or_default().push(*a);
                        }
                        for (k, a) in else_args.iter().enumerate() {
                            incoming.entry((*else_bb, k)).or_default().push(*a);
                        }
                    }
                    _ => {}
                }
            }
            let mut phi_changed = true;
            while phi_changed {
                phi_changed = false;
                for bb in &f.blocks {
                    if !reachable.contains(&bb.id) {
                        continue;
                    }
                    for (k, p) in bb.params.iter().enumerate() {
                        if local_fresh.contains(&p.val) {
                            continue;
                        }
                        if let Some(in_args) = incoming.get(&(bb.id, k))
                            && !in_args.is_empty()
                            && in_args
                                .iter()
                                .all(|a| local_fresh.contains(a) && !escaped.contains(a))
                        {
                            local_fresh.insert(p.val);
                            phi_changed = true;
                        }
                    }
                }
            }
            let mut ok = true;
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || block_always_traps(bb) {
                    continue;
                }
                if let MirTerminator::Return(opt) = &bb.term {
                    has_ret = true;
                    if !matches!(opt, Some(rv) if local_fresh.contains(rv) && !escaped.contains(rv)) {
                        ok = false;
                        break;
                    }
                }
            }
            if !has_ret || !ok {
                drop_fns.push(f.name.clone());
            }
        }
        for df in drop_fns {
            if fresh_fns.remove(&df) {
                changed = true;
            }
        }
    }
    fresh_fns
}

/// Complete fail-closed reclamation plan for non-escaping freshly heap-allocated enums (`Option` /
/// `Result` from `AllocEnum` or `fresh_enum_return_fns`):
/// - `after_field_load`: free enum shell right after its last `EnumFieldLoad` (e.g. `Some(v)`/`Err(e)`).
/// - `after_tag_eq`: free enum shell right after its last `EnumTagEq` when no payload load is reachable.
/// - `on_branch_entry`: free enum shell at entry to a sole-predecessor branch target where the enum is
///   dead (e.g. `Ok(())` or `None` arm when the sibling arm unwraps via `EnumFieldLoad`).
#[derive(Debug, Default)]
pub(crate) struct FreeableEnumPlan {
    pub(crate) after_field_load: BTreeSet<(BlockId, usize)>,
    pub(crate) after_tag_eq: BTreeSet<(BlockId, usize)>,
    pub(crate) on_branch_entry: BTreeMap<BlockId, Vec<MirVal>>,
}

/// Compute exact reclamation sites for non-escaping freshly heap-allocated enums across both
/// payload-unwrapping (`EnumFieldLoad`) and tag-only (`EnumTagEq` / `Ok(())` / `None`) paths.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_freeable_enum_plan(
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    dead_return_enum_allocs: &BTreeSet<MirVal>,
    fresh_enum_return_fns: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> FreeableEnumPlan {
    let mut plan = FreeableEnumPlan::default();
    if !uses_taut_rt {
        return plan;
    }
    let mut def_bb_of: BTreeMap<MirVal, BlockId> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocEnum { dst, fields, .. }
                    if !fields.is_empty() && !dead_return_enum_allocs.contains(dst) =>
                {
                    def_bb_of.insert(*dst, bb.id);
                }
                MirInst::LoadIndex { dst, target, .. }
                    if flat_enums.is_scalar_payload_list(val_ty_names.get(target).map(String::as_str)) =>
                {
                    // `kova_taut_flat_enum_load` returns a fresh `hdr=1` box for payload variants
                    // (or `.rodata` `hdr=0` singleton for unit variants, safely ignored by `free_words`).
                    def_bb_of.insert(*dst, bb.id);
                }
                MirInst::Call { dst, callee, .. } if fresh_enum_return_fns.contains(callee) => {
                    def_bb_of.insert(*dst, bb.id);
                }
                MirInst::MethodCall { dst, receiver, method, .. } => {
                    if let Some(rname) = val_ty_names.get(receiver).map(|s| strip_type_generics(s)) {
                        if fresh_enum_return_fns.contains(&format!("__m__{}__{}", rname, method)) {
                            def_bb_of.insert(*dst, bb.id);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if def_bb_of.is_empty() {
        return plan;
    }

    // Track only candidates whose EVERY use is `EnumTagEq` or `EnumFieldLoad` (zero escapes!).
    let mut bad: BTreeSet<MirVal> = BTreeSet::new();
    let mut use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>> = BTreeMap::new();
    let mut last_use_in_bb: BTreeMap<(MirVal, BlockId), usize> = BTreeMap::new();
    let mut val_use_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut target_enum_loads_in_bb: BTreeMap<(BlockId, MirVal), usize> = BTreeMap::new();
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            visit_inst_uses(inst, |v| {
                *val_use_counts.entry(v).or_insert(0) += 1;
            });
            match inst {
                MirInst::EnumTagEq { target, .. } => {
                    if def_bb_of.contains_key(target) {
                        use_blocks.entry(*target).or_default().insert(bb.id);
                        last_use_in_bb.insert((*target, bb.id), ii);
                    }
                }
                MirInst::EnumFieldLoad { target, .. } => {
                    if def_bb_of.contains_key(target) {
                        use_blocks.entry(*target).or_default().insert(bb.id);
                        last_use_in_bb.insert((*target, bb.id), ii);
                        *target_enum_loads_in_bb.entry((bb.id, *target)).or_insert(0) += 1;
                    }
                }
                _ => {
                    visit_inst_uses(inst, |v| {
                        if def_bb_of.contains_key(&v) {
                            bad.insert(v);
                        }
                    });
                }
            }
        }
        visit_term_uses(&bb.term, |v| {
            *val_use_counts.entry(v).or_insert(0) += 1;
            if def_bb_of.contains_key(&v) {
                bad.insert(v);
            }
        });
    }

    let mut pred_count: BTreeMap<BlockId, usize> = BTreeMap::new();
    let succs: BTreeMap<BlockId, Vec<BlockId>> = f
        .blocks
        .iter()
        .map(|b| {
            let ss = match &b.term {
                MirTerminator::Jump { target, .. } => vec![*target],
                MirTerminator::Branch { then_bb, else_bb, .. } => vec![*then_bb, *else_bb],
                _ => Vec::new(),
            };
            for &s in &ss {
                *pred_count.entry(s).or_insert(0) += 1;
            }
            (b.id, ss)
        })
        .collect();

    let is_live_from = |starts: &[BlockId], def_bb: BlockId, ubs: &BTreeSet<BlockId>| -> bool {
        let mut visited: BTreeSet<BlockId> = BTreeSet::new();
        let mut stack: Vec<BlockId> = starts.to_vec();
        while let Some(cur) = stack.pop() {
            if cur == def_bb || !visited.insert(cur) {
                continue;
            }
            if ubs.contains(&cur) {
                return true;
            }
            if let Some(ns) = succs.get(&cur) {
                stack.extend(ns.iter().copied());
            }
        }
        false
    };

    // Exclude any enum whose `EnumFieldLoad` extracts a borrowed (non-moving) `Ptr` payload
    // (e.g. nested pattern `Ok(JInt(n))` or multi-use/multi-field unwrap): hand it to `RecRcPlan`,
    // which tracks transitive `borrowed_parents` so the parent enum is never dropped while a
    // borrowed child payload is still live!
    let enum_has_at_most_one_field = |tn_opt: Option<&str>| -> bool {
        let Some(tn) = tn_opt else {
            return false;
        };
        let base = strip_type_generics(tn);
        if matches!(base.as_str(), "Option" | "Result") {
            return true;
        }
        let Some(m) = meta else {
            return false;
        };
        let mut saw_any = false;
        for ((ename, _), flds) in &m.enum_variant_fields {
            if *ename == base || strip_type_generics(ename) == base {
                saw_any = true;
                if flds.len() > 1 {
                    return false;
                }
            }
        }
        saw_any
    };
    for bb in &f.blocks {
        let ss = succs.get(&bb.id).map(Vec::as_slice).unwrap_or(&[]);
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::EnumFieldLoad { dst, target, .. } = inst
                && let Some(&def_bb) = def_bb_of.get(target)
                && !bad.contains(target)
                && val_tys.get(dst) == Some(&KirScalar::Ptr)
            {
                let is_moving_shell_free = last_use_in_bb.get(&(*target, bb.id)) == Some(&ii)
                    && !is_live_from(ss, def_bb, &use_blocks[target])
                    && val_use_counts.get(dst).copied().unwrap_or(0) <= 1
                    && target_enum_loads_in_bb.get(&(bb.id, *target)).copied().unwrap_or(0) == 1
                    && enum_has_at_most_one_field(val_ty_names.get(target).map(String::as_str));
                if !is_moving_shell_free {
                    bad.insert(*target);
                }
            }
        }
    }

    for bb in &f.blocks {
        let mut freed_in_bb: BTreeSet<MirVal> = BTreeSet::new();
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::EnumFieldLoad { target, .. } => {
                    if let Some(&def_bb) = def_bb_of.get(target)
                        && !bad.contains(target)
                        && last_use_in_bb.get(&(*target, bb.id)) == Some(&ii)
                    {
                        let ss = succs.get(&bb.id).map(Vec::as_slice).unwrap_or(&[]);
                        if !is_live_from(ss, def_bb, &use_blocks[target]) {
                            plan.after_field_load.insert((bb.id, ii));
                            freed_in_bb.insert(*target);
                        }
                    }
                }
                MirInst::EnumTagEq { target, .. } => {
                    if let Some(&def_bb) = def_bb_of.get(target)
                        && !bad.contains(target)
                        && last_use_in_bb.get(&(*target, bb.id)) == Some(&ii)
                    {
                        let ss = succs.get(&bb.id).map(Vec::as_slice).unwrap_or(&[]);
                        if !is_live_from(ss, def_bb, &use_blocks[target]) {
                            plan.after_tag_eq.insert((bb.id, ii));
                            freed_in_bb.insert(*target);
                        }
                    }
                }
                _ => {}
            }
        }
        // Asymmetric branch reclamation: e.g. `match res { Ok(()) => ..., Err(e) => ... }` where
        // `bb` checks `EnumTagEq(res, Ok)`, `err_bb` unwraps via `EnumFieldLoad` (freeing `res`),
        // and `ok_bb` has sole predecessor `bb` with zero uses of `res`!
        if let MirTerminator::Branch { then_bb, else_bb, .. } = &bb.term
            && then_bb != else_bb
        {
            for (&(target, ub), _) in &last_use_in_bb {
                if ub != bb.id || bad.contains(&target) || freed_in_bb.contains(&target) {
                    continue;
                }
                let Some(&def_bb) = def_bb_of.get(&target) else {
                    continue;
                };
                let ubs = &use_blocks[&target];
                let then_live = is_live_from(&[*then_bb], def_bb, ubs);
                let else_live = is_live_from(&[*else_bb], def_bb, ubs);
                if then_live && !else_live && pred_count.get(else_bb) == Some(&1) {
                    plan.on_branch_entry.entry(*else_bb).or_default().push(target);
                } else if else_live && !then_live && pred_count.get(then_bb) == Some(&1) {
                    plan.on_branch_entry.entry(*then_bb).or_default().push(target);
                }
            }
        }
    }
    plan
}

/// Fail-closed per-site backward CFG liveness analysis identifying `FieldStore` instructions that
/// overwrite a `List` / `Bytes` record field where NO un-`rc_inc`'d `FieldLoad` of that field
/// (nor any transitive pointer alias via `BlockParam`, non-`rc_inc`'d local, or derived load) is
/// live strictly after the `FieldStore` (and the store is not an RMW/move-out writeback). Safe to
/// emit `kova_taut_rc_dec_if_rec_unique(orig_rec, oldf, new_val)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_field_store_reclaim_sites(
    f: &MirFunction,
    layouts: &LayoutTables,
    sigs: &BTreeMap<String, FnSig>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_borrowed_extract: &BTreeSet<MirVal>,
    param_borrowed_ro_locals: &BTreeSet<String>,
    field_rmw_call_dsts: &BTreeSet<MirVal>,
    field_rmw_guarded_parent: &BTreeMap<MirVal, MirVal>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<MirVal> {
    let mut out = BTreeSet::new();
    if !uses_taut_rt {
        return out;
    }
    let is_rc_buf = |tn: Option<&str>| -> bool {
        is_known_list_ty_name(tn)
            || flat_pod_list_words_if_enabled(tn, flat_pod_enabled, meta).is_some()
            || tn.is_some_and(|t| {
                matches!(
                    strip_type_generics(t).as_str(),
                    "Bytes"
                        | "Text"
                        | "Mutex"
                        | "Channel"
                        | "AtomicInt"
                        | "Weak"
                        | "RwLock"
                        | "CondVar"
                        | "Arena"
                        | "BytesSlice"
                        | "StringBuf"
                )
            })
    };
    let is_rc_store_ok = |name: &str, val: MirVal| -> bool {
        if name.starts_with("__mir_rmw_")
            || param_borrowed_ro_locals.contains(name)
            || !val_borrowed_extract.contains(&val)
        {
            return false;
        }
        let tn = local_ty_names
            .get(name)
            .or_else(|| val_ty_names.get(&val))
            .map(String::as_str);
        is_rc_buf(tn)
    };

    // 1. Collect candidate non-RMW `FieldStore` instructions grouped by `(rec_base, field)`.
    //    Keying by `(rec_base, field)` prevents unrelated record types that happen to share a
    //    field name (e.g. `AstUnit.stmts: List[AstStmt]` vs `AstStmt.stmts: List[Int]`) from
    //    spuriously blocking old-field reclamation across each other.
    let mut cands_by_field: BTreeMap<(Option<String>, String), Vec<(usize, usize, MirVal)>> =
        BTreeMap::new();
    for (bi, bb) in f.blocks.iter().enumerate() {
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::FieldStore { dst, target, field, val } = inst {
                if val_local_origin.get(val).is_some_and(|s| {
                    s.starts_with("__mir_rmw_")
                        || s.starts_with("__io_val_")
                        || s.starts_with("__rmw_val_")
                }) || field_rmw_call_dsts.contains(val)
                    || field_rmw_guarded_parent.contains_key(val)
                {
                    continue;
                }
                let rec_tn = val_ty_names.get(target).map(String::as_str);
                let rec_base = rec_tn.map(strip_type_generics);
                let field_tn = layouts.field_type_name(rec_tn, field);
                let val_tn = val_ty_names
                    .get(val)
                    .or_else(|| val_local_origin.get(val).and_then(|ln| local_ty_names.get(ln)))
                    .map(String::as_str);
                if is_rc_buf(field_tn.as_deref()) || (field_tn.is_none() && is_rc_buf(val_tn)) {
                    cands_by_field
                        .entry((rec_base, field.clone()))
                        .or_default()
                        .push((bi, ii, *dst));
                }
            }
        }
    }
    if cands_by_field.is_empty() {
        return out;
    }

    let n_blks = f.blocks.len();
    let bid_to_idx: BTreeMap<BlockId, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, bb)| (bb.id, i))
        .collect();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n_blks];
    for (bi, bb) in f.blocks.iter().enumerate() {
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if let Some(&ti) = bid_to_idx.get(target) {
                    succs[bi].push(ti);
                }
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                if let Some(&ti) = bid_to_idx.get(then_bb) {
                    succs[bi].push(ti);
                }
                if let Some(&ei) = bid_to_idx.get(else_bb)
                    && !succs[bi].contains(&ei)
                {
                    succs[bi].push(ei);
                }
            }
            _ => {}
        }
    }

    // Precompute per-MirVal whether EVERY use is a `rc_inc`-protected `StoreLocal`.
    let mut non_rc_store_used: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst {
                if !is_rc_store_ok(name, *val) {
                    non_rc_store_used.insert(*val);
                }
            } else {
                visit_inst_uses(inst, |v| {
                    non_rc_store_used.insert(v);
                });
            }
        }
        visit_term_uses(&bb.term, |v| {
            non_rc_store_used.insert(v);
        });
    }

    let is_ptr_like =
        |v: MirVal| val_tys.get(&v).copied().unwrap_or(KirScalar::Ptr) == KirScalar::Ptr;

    for ((rec_base, field), cands) in &cands_by_field {
        // 2. Collect all un-`rc_inc`'d `FieldLoad`s of `(rec_base, field)` and transitively derived aliases.
        let mut unsafe_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut unsafe_locals: BTreeSet<String> = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::FieldLoad { dst, target, field: fl_f, .. } = inst
                    && fl_f == field
                    && val_borrowed_extract.contains(dst)
                    && non_rc_store_used.contains(dst)
                {
                    let fl_rec_base = val_ty_names.get(target).map(|s| strip_type_generics(s));
                    if rec_base.is_none()
                        || fl_rec_base.is_none()
                        || fl_rec_base.as_deref() == rec_base.as_deref()
                    {
                        unsafe_vals.insert(*dst);
                    }
                }
            }
        }
        let mut pchanged = true;
        while pchanged {
            pchanged = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::StoreLocal { name, val } => {
                            if unsafe_vals.contains(val)
                                && !is_rc_store_ok(name, *val)
                                && unsafe_locals.insert(name.clone())
                            {
                                pchanged = true;
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            if unsafe_locals.contains(name) && unsafe_vals.insert(*dst) {
                                pchanged = true;
                            }
                        }
                        MirInst::LoadIndex { dst, target, .. }
                        | MirInst::FieldLoad { dst, target, .. }
                        | MirInst::TupleLoad { dst, target, .. }
                        | MirInst::EnumFieldLoad { dst, target, .. } => {
                            if unsafe_vals.contains(target)
                                && is_ptr_like(*dst)
                                && unsafe_vals.insert(*dst)
                            {
                                pchanged = true;
                            }
                        }
                        MirInst::Call { dst, callee, args, .. } => {
                            if !sigs.contains_key(callee)
                                && !is_readonly_builtin_name(callee)
                                && is_ptr_like(*dst)
                                && args.iter().any(|a| unsafe_vals.contains(a))
                                && unsafe_vals.insert(*dst)
                            {
                                pchanged = true;
                            }
                        }
                        _ => {}
                    }
                }
                match &bb.term {
                    MirTerminator::Jump { target, args } => {
                        if let Some(&ti) = bid_to_idx.get(target) {
                            for (a, p) in args.iter().zip(f.blocks[ti].params.iter()) {
                                if unsafe_vals.contains(a) && unsafe_vals.insert(p.val) {
                                    pchanged = true;
                                }
                            }
                        }
                    }
                    MirTerminator::Branch { then_bb, then_args, else_bb, else_args, .. } => {
                        for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                            if let Some(&ti) = bid_to_idx.get(&tgt) {
                                for (a, p) in a_list.iter().zip(f.blocks[ti].params.iter()) {
                                    if unsafe_vals.contains(a) && unsafe_vals.insert(p.val) {
                                        pchanged = true;
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        if unsafe_vals.is_empty() && unsafe_locals.is_empty() {
            for &(_, _, dst) in cands {
                out.insert(dst);
            }
            continue;
        }

        // 3. Exact backward CFG liveness over `(unsafe_vals, unsafe_locals)`.
        let mut val_bit: BTreeMap<MirVal, usize> = BTreeMap::new();
        let mut loc_bit: BTreeMap<&str, usize> = BTreeMap::new();
        for &v in &unsafe_vals {
            let id = val_bit.len();
            val_bit.insert(v, id);
        }
        let base_loc = val_bit.len();
        for ln in &unsafe_locals {
            let id = base_loc + loc_bit.len();
            loc_bit.insert(ln.as_str(), id);
        }
        let n_words = (base_loc + loc_bit.len()).div_ceil(64).max(1);

        let step_inst_bwd = |inst: &MirInst, live: &mut [u64]| {
            if let Some(d) = super::ssa_promote::inst_dst(inst)
                && let Some(&b) = val_bit.get(&d)
            {
                live[b >> 6] &= !(1u64 << (b & 63));
            }
            if let MirInst::StoreLocal { name, .. } = inst
                && let Some(&b) = loc_bit.get(name.as_str())
            {
                live[b >> 6] &= !(1u64 << (b & 63));
            }
            visit_inst_uses(inst, |v| {
                if let Some(&b) = val_bit.get(&v) {
                    live[b >> 6] |= 1u64 << (b & 63);
                }
            });
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreIndex { target: name, .. }
                | MirInst::AddrOfLocal { name, .. } => {
                    if let Some(&b) = loc_bit.get(name.as_str()) {
                        live[b >> 6] |= 1u64 << (b & 63);
                    }
                }
                MirInst::MethodCall { dst, inout_slot, inout_field, .. } => {
                    if let Some(s) = inout_slot
                        && let Some(&b) = loc_bit.get(s.as_str())
                    {
                        live[b >> 6] |= 1u64 << (b & 63);
                    }
                    if let Some((s, _)) = inout_field
                        && let Some(&b) = loc_bit.get(s.as_str())
                    {
                        live[b >> 6] |= 1u64 << (b & 63);
                    }
                    if let Some(ps) = f.call_inout_writebacks.get(dst) {
                        for (_, s) in ps {
                            if let Some(&b) = loc_bit.get(s.as_str()) {
                                live[b >> 6] |= 1u64 << (b & 63);
                            }
                        }
                    }
                }
                MirInst::Call { dst, .. } => {
                    if let Some(ps) = f.call_inout_writebacks.get(dst) {
                        for (_, s) in ps {
                            if let Some(&b) = loc_bit.get(s.as_str()) {
                                live[b >> 6] |= 1u64 << (b & 63);
                            }
                        }
                    }
                }
                _ => {}
            }
        };

        let mut live_in: Vec<Vec<u64>> = vec![vec![0u64; n_words]; n_blks];
        let mut live_out: Vec<Vec<u64>> = vec![vec![0u64; n_words]; n_blks];
        let mut cur = vec![0u64; n_words];
        let mut df_changed = true;
        while df_changed {
            df_changed = false;
            for bi in (0..n_blks).rev() {
                cur.fill(0);
                for &si in &succs[bi] {
                    for w in 0..n_words {
                        cur[w] |= live_in[si][w];
                    }
                }
                live_out[bi].copy_from_slice(&cur);
                visit_term_uses(&f.blocks[bi].term, |v| {
                    if let Some(&b) = val_bit.get(&v) {
                        cur[b >> 6] |= 1u64 << (b & 63);
                    }
                });
                for inst in f.blocks[bi].insts.iter().rev() {
                    step_inst_bwd(inst, &mut cur);
                }
                for p in &f.blocks[bi].params {
                    if let Some(&b) = val_bit.get(&p.val) {
                        cur[b >> 6] &= !(1u64 << (b & 63));
                    }
                }
                if cur != live_in[bi] {
                    live_in[bi].copy_from_slice(&cur);
                    df_changed = true;
                }
            }
        }

        // 4. Authorize every candidate `FieldStore` where NO unsafe alias is live strictly after it.
        let mut cands_by_blk: BTreeMap<usize, BTreeMap<usize, MirVal>> = BTreeMap::new();
        for &(bi, ii, dst) in cands {
            cands_by_blk.entry(bi).or_default().insert(ii, dst);
        }
        for (bi, idx_map) in cands_by_blk {
            cur.copy_from_slice(&live_out[bi]);
            visit_term_uses(&f.blocks[bi].term, |v| {
                if let Some(&b) = val_bit.get(&v) {
                    cur[b >> 6] |= 1u64 << (b & 63);
                }
            });
            for (ii, inst) in f.blocks[bi].insts.iter().enumerate().rev() {
                if let Some(&dst) = idx_map.get(&ii)
                    && cur.iter().all(|&w| w == 0)
                {
                    out.insert(dst);
                }
                step_inst_bwd(inst, &mut cur);
            }
        }
    }
    out
}

/// Returns the flat-POD record key declared for `(rec_name, field)` in `meta.record_fields`, if any.
pub(crate) fn flat_pod_record_field_key(
    meta: &KovaProgramMeta,
    rec_name: &str,
    field: &str,
    enabled: &BTreeSet<String>,
) -> Option<String> {
    let base = strip_type_generics(rec_name);
    let fields = meta
        .record_fields
        .get(rec_name)
        .or_else(|| meta.record_fields.get(&base))?;
    let (_, fty) = fields.iter().find(|(fnm, _)| fnm == field)?;
    let elem = extract_generic_arg(fty, "List", 0)?;
    if enabled.contains(&elem) {
        Some(elem)
    } else {
        let short = strip_type_generics(&elem);
        enabled.contains(&short).then_some(short)
    }
}

/// Fail-closed fixpoint identifying non-escaping read-only locals (`!may_mutate_or_escape_locals`)
/// whose EVERY `StoreLocal` stores a field/index projection rooted solely in immutable non-`inout`
/// parameters of `f`. Under MVS, the caller guarantees those parameters stay alive and immutable
/// across `f`, so these cursor locals need zero `rc_inc` and zero overwrite/exit `rc_dec`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_param_borrowed_ro_locals(
    f: &MirFunction,
    escaping_locals: &BTreeSet<String>,
    may_mutate_or_escape_locals: &BTreeSet<String>,
    val_ty_names: &BTreeMap<MirVal, String>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
) -> BTreeSet<String> {
    let inout_set: BTreeSet<usize> = f.inout_params.iter().copied().collect();
    let mut mutated_params: BTreeSet<String> = BTreeSet::new();
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut local_stores: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    load_local_of.insert(*dst, name.clone());
                }
                MirInst::StoreLocal { name, val } => {
                    mutated_params.insert(name.clone());
                    local_stores.entry(name.clone()).or_default().push(*val);
                }
                MirInst::StoreIndex { target, .. } => {
                    mutated_params.insert(target.clone());
                }
                MirInst::MethodCall { dst, inout_slot, inout_field, .. } => {
                    if let Some(sn) = inout_slot {
                        mutated_params.insert(sn.clone());
                    }
                    if let Some((sn, _)) = inout_field {
                        mutated_params.insert(sn.clone());
                    }
                    if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in pairs {
                            mutated_params.insert(sn.clone());
                        }
                    }
                }
                MirInst::Call { dst, .. } => {
                    if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in pairs {
                            mutated_params.insert(sn.clone());
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::FieldStore { target, .. } = inst
                && let Some(ln) = load_local_of.get(target)
            {
                mutated_params.insert(ln.clone());
            }
        }
    }

    let immut_params: BTreeSet<String> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, (nm, _))| {
            !inout_set.contains(pi)
                && !escaping_locals.contains(nm)
                && !mutated_params.contains(nm)
        })
        .map(|(_, (nm, _))| nm.clone())
        .collect();
    if immut_params.is_empty() {
        return BTreeSet::new();
    }

    let all_param_names: BTreeSet<&str> = f.params.iter().map(|(nm, _)| nm.as_str()).collect();
    let mut ro_locals: BTreeSet<String> = immut_params.clone();
    let mut rooted_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        if ro_locals.contains(name) && rooted_vals.insert(*dst) {
                            changed = true;
                        }
                    }
                    MirInst::FieldLoad { dst, target, .. }
                    | MirInst::TupleLoad { dst, target, .. }
                    | MirInst::EnumFieldLoad { dst, target, .. } => {
                        if rooted_vals.contains(target) && rooted_vals.insert(*dst) {
                            changed = true;
                        }
                    }
                    MirInst::LoadIndex { dst, target, .. } => {
                        if rooted_vals.contains(target)
                            && !load_index_is_independent_copy(
                                val_ty_names.get(target).map(String::as_str),
                                flat_pod_enabled,
                                flat_enums,
                                meta,
                            )
                            && rooted_vals.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        for (lname, vals) in &local_stores {
            if ro_locals.contains(lname)
                || all_param_names.contains(lname.as_str())
                || lname.starts_with("__mir_rmw_")
                || escaping_locals.contains(lname)
                || may_mutate_or_escape_locals.contains(lname)
                || vals.is_empty()
            {
                continue;
            }
            if vals.iter().all(|v| rooted_vals.contains(v)) && ro_locals.insert(lname.clone()) {
                changed = true;
            }
        }
    }
    ro_locals.retain(|ln| !all_param_names.contains(ln.as_str()));
    ro_locals
}
