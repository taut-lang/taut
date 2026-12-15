//! Pure MIR Optimization Analysis Passes (`opt_passes.rs`).
//!
//! Zero AST (`ExprKind` / `Stmt`) dependencies: derives all 5 high-impact LLVM AOT
//! optimizations exclusively from SSA `taut_mir::MirFunction` + `MirFnTypeTable`:
//! 1. Fused zero-alloc flat-POD `push(xs, PodRec { ... })`, `xs[i] = PodRec { ... }`,
//!    `sret` return-record fusion, and direct `xs[j].field` loads (`fused_pod_allocs`, `fused_pod_loads`).
//! 2. Non-escaping `@ffi.repr(C)` / `@ffi.packed` stack promotion (`stack_cstruct_locals`).
//! 3. Loop-level `(len, cap)` register cache on flat-POD `push` loops (`flat_pod_loops`).
//! 4. Non-escaping POD `sret` call-site locals (`stack_pod_sret_locals`, `sret_call_targets`).
//! 5. Direct unboxed `Option[Scalar]` call sites & return elision (`unboxed_opt_calls`, `direct_opt_ret_allocs`).

use super::types::{ListFlatKind, MirFnTypeTable, MirValKind, is_pod_record_layout};
use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UseSite {
    Inst(u32, usize),
    TermReturn(u32),
    TermOther(u32),
}

/// Loop-level `(len, cap)` register-cache plan for a flat-POD `List[PodRec]` local.
#[derive(Debug, Clone)]
pub(super) struct FlatPodLoopCache {
    pub(super) list_local: String,
    pub(super) layout: FlatPodLayout,
    pub(super) header_bb: u32,
    pub(super) preheader_bb: u32,
    pub(super) body_bbs: BTreeSet<u32>,
    pub(super) push_vals: BTreeSet<MirVal>,
}

/// Complete pure-MIR optimization plan computed once per `MirFunction` before `MirRcPlan`.
#[derive(Debug, Default)]
pub(super) struct MirOptPlan {
    /// Fused zero-alloc `AllocRecord` of a flat POD record (sole use is flat-POD `push`,
    /// flat-POD `StoreIndex`, or `Return` inside an `sret` specialization).
    pub(super) fused_pod_allocs: BTreeMap<MirVal, (String, Vec<(String, MirVal)>)>,
    /// Fused zero-alloc `LoadIndex` on a flat-POD list whose ALL uses are same-block `FieldLoad`s.
    pub(super) fused_pod_loads: BTreeMap<MirVal, (String, FlatPodLayout)>,
    /// Non-escaping `@ffi.repr(C)` / `@ffi.packed` stack-promoted locals (`local -> record_name`).
    pub(super) stack_cstruct_locals: BTreeMap<String, String>,
    /// `AllocRecord` vals initializing a `stack_cstruct_locals` local in-place.
    pub(super) cstruct_alloc_into_local: BTreeMap<MirVal, String>,
    /// `FieldStore` vals updating a `stack_cstruct_locals` local in-place.
    pub(super) cstruct_fstore_local: BTreeMap<MirVal, String>,
    /// Loop-level `(len, cap)` register caches on flat-POD `push` loops.
    pub(super) flat_pod_loops: Vec<FlatPodLoopCache>,
    /// Non-escaping POD record locals populated via `sret` calls (`local -> (rec_name, layout)`).
    pub(super) stack_pod_sret_locals: BTreeMap<String, (String, LlvmRecordLayout)>,
    /// `Call` vals writing directly into a `stack_pod_sret_locals` local via `sret`.
    pub(super) sret_call_targets: BTreeMap<MirVal, String>,
    /// `AllocRecord` vals writing directly into a `stack_pod_sret_locals` local.
    pub(super) pod_alloc_into_sret_local: BTreeMap<MirVal, String>,
    /// Direct `Option[Scalar]` calls invoking `@taut_fn.<name>.opt_unboxed` without boxing.
    pub(super) unboxed_opt_calls: BTreeMap<MirVal, String>,
    /// Inside an `opt_unboxed_ret` callee: `AllocEnum("Option", "Some"|"None", ...)` whose
    /// sole use is `Return(Some(dst))` -> `(is_some, payload_val)`.
    pub(super) direct_opt_ret_allocs: BTreeMap<MirVal, (bool, Option<MirVal>)>,
    /// Zero-CoW move-out loads (`@taut_rc_take_slot`): maps leaf `FieldLoad`/`LoadIndex` `dst`
    /// to its ancestor `MirVal` handles `[root, ..., parent_of_target]`. Merges direct
    /// `mfn.inout_move_out_loads` with lowered `__io_val_*`/`__rmw_val_*` RMW temporaries
    /// verified against the Zero-Hole-Observation Invariant.
    pub(super) rmw_move_out_loads: BTreeMap<MirVal, Vec<MirVal>>,
}

impl MirOptPlan {
    /// True if `v` has no heap `TautObj*` allocation (elided/stack-promoted/unboxed).
    pub(super) fn is_elided_heap_val(&self, v: MirVal) -> bool {
        self.fused_pod_allocs.contains_key(&v)
            || self.fused_pod_loads.contains_key(&v)
            || self.cstruct_alloc_into_local.contains_key(&v)
            || self.cstruct_fstore_local.contains_key(&v)
            || self.sret_call_targets.contains_key(&v)
            || self.pod_alloc_into_sret_local.contains_key(&v)
            || self.unboxed_opt_calls.contains_key(&v)
            || self.direct_opt_ret_allocs.contains_key(&v)
    }

    /// True if local slot `name` is stack-promoted without any heap `TautObj*` handle.
    pub(super) fn is_stack_promoted_local(&self, name: &str) -> bool {
        self.stack_cstruct_locals.contains_key(name)
            || self.stack_pod_sret_locals.contains_key(name)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn analyze(
        f: &FnDecl,
        mfn: &MirFunction,
        reachable: &[usize],
        types: &MirFnTypeTable,
        records: &BTreeMap<String, LlvmRecordLayout>,
        sret_pod_fns: &BTreeMap<String, LlvmRecordLayout>,
        opt_unboxed_fns: &BTreeSet<String>,
        opt_unboxed_methods: &BTreeMap<String, super::opt_abi::OptUnboxedMethodKind>,
        sret_lay: Option<&LlvmRecordLayout>,
        opt_unboxed_ret: bool,
    ) -> Self {
        let mut plan = Self::default();
        if mfn.blocks.is_empty() || reachable.is_empty() {
            return plan;
        }

        let id_to_idx: BTreeMap<u32, usize> = mfn
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id.0, i))
            .collect();
        let param_names: BTreeSet<&str> = f.params.iter().map(|p| p.name.as_str()).collect();

        // 0. Build def/use maps across all reachable blocks.
        let mut def_inst: BTreeMap<MirVal, (u32, usize)> = BTreeMap::new();
        let mut val_uses: BTreeMap<MirVal, Vec<UseSite>> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            let bid = bb.id.0;
            for (ii, inst) in bb.insts.iter().enumerate() {
                if let Some((d, _)) = taut_mir::verify::inst_def(inst) {
                    def_inst.insert(d, (bid, ii));
                }
                for u in taut_mir::verify::inst_uses(inst) {
                    val_uses.entry(u).or_default().push(UseSite::Inst(bid, ii));
                }
            }
            match &bb.term {
                MirTerminator::Return(Some(v)) => {
                    val_uses.entry(*v).or_default().push(UseSite::TermReturn(bid));
                }
                MirTerminator::Jump { args, .. } => {
                    for a in args {
                        val_uses.entry(*a).or_default().push(UseSite::TermOther(bid));
                    }
                }
                MirTerminator::Branch {
                    cond,
                    then_args,
                    else_args,
                    ..
                } => {
                    val_uses.entry(*cond).or_default().push(UseSite::TermOther(bid));
                    for a in then_args.iter().chain(else_args.iter()) {
                        val_uses.entry(*a).or_default().push(UseSite::TermOther(bid));
                    }
                }
                MirTerminator::Return(None) | MirTerminator::Unreachable => {}
            }
        }

        // 1a. Fused zero-alloc flat-POD `AllocRecord` (`push`, `StoreIndex`, `sret` return).
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                if let MirInst::AllocRecord {
                    dst,
                    record,
                    fields,
                    ..
                } = inst
                    && records.get(record).is_some_and(is_pod_record_layout)
                    && let Some(uses) = val_uses.get(dst)
                    && uses.len() == 1
                {
                    let fuse = match uses[0] {
                        UseSite::Inst(ubb, uii) => {
                            let uinst = &mfn.blocks[id_to_idx[&ubb]].insts[uii];
                            match uinst {
                                MirInst::Call { callee, args, .. }
                                    if matches!(callee.as_str(), "push" | "list_push")
                                        && args.len() == 2
                                        && args[1] == *dst =>
                                {
                                    matches!(
                                        types.val_kinds.get(&args[0]),
                                        Some(MirValKind::List {
                                            flat: ListFlatKind::Pod { record_name, .. },
                                            ..
                                        }) if record_name == record
                                    )
                                }
                                MirInst::StoreIndex { target, val, .. } if *val == *dst => {
                                    matches!(
                                        types.slot_kinds.get(target),
                                        Some(MirValKind::List {
                                            flat: ListFlatKind::Pod { record_name, .. },
                                            ..
                                        }) if record_name == record
                                    )
                                }
                                _ => false,
                            }
                        }
                        UseSite::TermReturn(_) => sret_lay.is_some_and(|sl| {
                            records.get(record).is_some_and(|rl| rl.fields.len() == sl.fields.len())
                        }),
                        UseSite::TermOther(_) => false,
                    };
                    if fuse {
                        plan.fused_pod_allocs
                            .insert(*dst, (record.clone(), fields.clone()));
                    }
                }
            }
        }

        // 1b. Fused zero-alloc flat-POD `LoadIndex` -> same-block `FieldLoad` (`insts[j].op`).
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            let bid = bb.id.0;
            for (ii, inst) in bb.insts.iter().enumerate() {
                if let MirInst::LoadIndex { dst, target, .. } = inst
                    && let Some(MirValKind::List {
                        flat: ListFlatKind::Pod {
                            record_name,
                            layout,
                        },
                        ..
                    }) = types.val_kinds.get(target)
                    && let Some(uses) = val_uses.get(dst)
                    && !uses.is_empty()
                {
                    let mut max_uii = ii;
                    let all_same_bb_fload = uses.iter().all(|u| {
                        if let UseSite::Inst(ubb, uii) = *u
                            && ubb == bid
                            && uii > ii
                            && let MirInst::FieldLoad { target: t, .. } = &bb.insts[uii]
                            && *t == *dst
                        {
                            max_uii = max_uii.max(uii);
                            true
                        } else {
                            false
                        }
                    });
                    if all_same_bb_fload {
                        let list_local = types.load_local_names.get(target).map(String::as_str);
                        let safe_window = bb.insts[ii + 1..max_uii].iter().all(|mid| match mid {
                            MirInst::StoreIndex { target: sn, .. } => Some(sn.as_str()) != list_local,
                            MirInst::StoreLocal { name, .. } => Some(name.as_str()) != list_local,
                            MirInst::Call { callee, .. } => matches!(
                                callee.as_str(),
                                "len"
                                    | "wrapping_add"
                                    | "wrapping_sub"
                                    | "wrapping_mul"
                                    | "saturating_add"
                                    | "saturating_sub"
                                    | "saturating_mul"
                                    | "__mir_to_int"
                                    | "__mir_to_float"
                                    | "__mir_to_f32"
                                    | "__mir_assert"
                            ),
                            MirInst::MethodCall { .. } | MirInst::DropLocal { .. } => false,
                            _ => true,
                        });
                        if safe_window {
                            plan.fused_pod_loads
                                .insert(*dst, (record_name.clone(), layout.clone()));
                        }
                    }
                }
            }
        }

        // 2. Non-escaping `@ffi.repr(C)` / `@ffi.packed` stack promotion (`run_pkt`).
        for (lname, kind) in &types.slot_kinds {
            let MirValKind::Record {
                name: rname,
                is_c_struct: true,
            } = kind
            else {
                continue;
            };
            if param_names.contains(lname.as_str())
                || types.addr_taken_locals.contains_key(lname)
                || !records.get(rname).is_some_and(|r| r.c_layout.is_some())
            {
                continue;
            }
            let mut ok = true;
            let mut has_alloc = false;
            let mut alloc_vals: Vec<MirVal> = Vec::new();
            let mut fstore_vals: Vec<MirVal> = Vec::new();

            'check_cstruct: for &bi in reachable {
                for inst in &mfn.blocks[bi].insts {
                    match inst {
                        MirInst::StoreIndex { target: name, .. } if name == lname => {
                            ok = false;
                            break 'check_cstruct;
                        }
                        MirInst::AddrOfLocal { name, .. } if name == lname => {}
                        MirInst::StoreLocal { name, val } if name == lname => {
                            let Some(&(dbb, dii)) = def_inst.get(val) else {
                                ok = false;
                                break 'check_cstruct;
                            };
                            if val_uses.get(val).map_or(0, Vec::len) != 1 {
                                ok = false;
                                break 'check_cstruct;
                            }
                            match &mfn.blocks[id_to_idx[&dbb]].insts[dii] {
                                MirInst::AllocRecord { record, .. } if record == rname => {
                                    has_alloc = true;
                                    alloc_vals.push(*val);
                                }
                                MirInst::FieldStore { target, .. }
                                    if types.load_local_names.get(target).map(String::as_str)
                                        == Some(lname.as_str()) =>
                                {
                                    fstore_vals.push(*val);
                                }
                                _ => {
                                    ok = false;
                                    break 'check_cstruct;
                                }
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } if name == lname => {
                            let Some(uses) = val_uses.get(dst) else {
                                continue;
                            };
                            for u in uses {
                                let UseSite::Inst(ubb, uii) = *u else {
                                    ok = false;
                                    break 'check_cstruct;
                                };
                                match &mfn.blocks[id_to_idx[&ubb]].insts[uii] {
                                    MirInst::FieldLoad { target, .. } if *target == *dst => {}
                                    MirInst::Call { callee, args, .. }
                                        if matches!(
                                            callee.as_str(),
                                            "ptr_of"
                                                | "mut_ptr_of"
                                                | "__ptr_of"
                                                | "__mut_ptr_of"
                                                | "Ptr.of"
                                                | "MutPtr.of"
                                        ) && args.len() == 1
                                            && args[0] == *dst => {}
                                    MirInst::FieldStore {
                                        dst: fs_dst,
                                        target,
                                        val,
                                        ..
                                    } if *target == *dst && *val != *dst => {
                                        let fs_uses = val_uses.get(fs_dst);
                                        let stored_back = fs_uses.is_some_and(|fu| {
                                            fu.len() == 1
                                                && matches!(fu[0], UseSite::Inst(sbb, sii)
                                                    if matches!(&mfn.blocks[id_to_idx[&sbb]].insts[sii],
                                                        MirInst::StoreLocal { name: sn, val: sv }
                                                        if sn == lname && *sv == *fs_dst))
                                        });
                                        if !stored_back {
                                            ok = false;
                                            break 'check_cstruct;
                                        }
                                    }
                                    _ => {
                                        ok = false;
                                        break 'check_cstruct;
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if ok && has_alloc {
                plan.stack_cstruct_locals.insert(lname.clone(), rname.clone());
                for av in alloc_vals {
                    plan.cstruct_alloc_into_local.insert(av, lname.clone());
                }
                for fv in fstore_vals {
                    plan.cstruct_fstore_local.insert(fv, lname.clone());
                }
            }
        }

        // 3. Non-escaping POD `sret` call-site locals (`let p = spin_pair(5); p.a + p.b`).
        for (lname, kind) in &types.slot_kinds {
            let MirValKind::Record {
                name: rname,
                is_c_struct: false,
            } = kind
            else {
                continue;
            };
            let Some(lay) = records.get(rname) else {
                continue;
            };
            if !is_pod_record_layout(lay)
                || param_names.contains(lname.as_str())
                || types.addr_taken_locals.contains_key(lname)
            {
                continue;
            }
            let mut ok = true;
            let mut sret_calls: Vec<MirVal> = Vec::new();
            let mut pod_allocs: Vec<MirVal> = Vec::new();

            'check_sret: for &bi in reachable {
                for inst in &mfn.blocks[bi].insts {
                    match inst {
                        MirInst::AddrOfLocal { name, .. } | MirInst::StoreIndex { target: name, .. }
                            if name == lname =>
                        {
                            ok = false;
                            break 'check_sret;
                        }
                        MirInst::StoreLocal { name, val } if name == lname => {
                            let Some(&(dbb, dii)) = def_inst.get(val) else {
                                ok = false;
                                break 'check_sret;
                            };
                            if val_uses.get(val).map_or(0, Vec::len) != 1 {
                                ok = false;
                                break 'check_sret;
                            }
                            match &mfn.blocks[id_to_idx[&dbb]].insts[dii] {
                                MirInst::Call { callee, .. }
                                    if sret_pod_fns.get(callee).is_some_and(|sl| {
                                        sl.fields.len() == lay.fields.len()
                                    }) =>
                                {
                                    sret_calls.push(*val);
                                }
                                MirInst::AllocRecord { record, .. }
                                    if record == rname && !plan.fused_pod_allocs.contains_key(val) =>
                                {
                                    pod_allocs.push(*val);
                                }
                                _ => {
                                    ok = false;
                                    break 'check_sret;
                                }
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } if name == lname => {
                            let Some(uses) = val_uses.get(dst) else {
                                continue;
                            };
                            for u in uses {
                                let UseSite::Inst(ubb, uii) = *u else {
                                    ok = false;
                                    break 'check_sret;
                                };
                                if !matches!(
                                    &mfn.blocks[id_to_idx[&ubb]].insts[uii],
                                    MirInst::FieldLoad { target, .. } if *target == *dst
                                ) {
                                    ok = false;
                                    break 'check_sret;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if ok && !sret_calls.is_empty() {
                plan.stack_pod_sret_locals
                    .insert(lname.clone(), (rname.clone(), lay.clone()));
                for cv in sret_calls {
                    plan.sret_call_targets.insert(cv, lname.clone());
                }
                for av in pod_allocs {
                    plan.pod_alloc_into_sret_local.insert(av, lname.clone());
                }
            }
        }

        // 4. Direct unboxed `Option[Scalar]` call sites (`match spin_opt(4) { ... }`).
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let MirInst::Call { dst, callee, .. } = inst
                    && opt_unboxed_fns.contains(callee)
                    && let Some(uses) = val_uses.get(dst)
                    && !uses.is_empty()
                {
                    let all_match_uses = uses.iter().all(|u| match *u {
                        UseSite::Inst(ubb, uii) => match &mfn.blocks[id_to_idx[&ubb]].insts[uii] {
                            MirInst::EnumTagEq {
                                target, variant, ..
                            } => *target == *dst && matches!(variant.as_str(), "Some" | "None"),
                            MirInst::EnumFieldLoad { target, index, .. } => {
                                *target == *dst && *index == 0
                            }
                            MirInst::Call { callee: mc, args, .. } => {
                                if let Some(&kind) = opt_unboxed_methods.get(mc) {
                                    match kind {
                                        super::opt_abi::OptUnboxedMethodKind::IsSome
                                        | super::opt_abi::OptUnboxedMethodKind::IsNone => {
                                            args.len() == 1 && args[0] == *dst
                                        }
                                        super::opt_abi::OptUnboxedMethodKind::UnwrapOr => {
                                            args.len() == 2 && args[0] == *dst && args[1] != *dst
                                        }
                                    }
                                } else {
                                    false
                                }
                            }
                            _ => false,
                        },
                        _ => false,
                    });
                    if all_match_uses {
                        plan.unboxed_opt_calls.insert(*dst, callee.clone());
                    }
                }
            }
        }

        // 4b. Inside `opt_unboxed_ret` callees: elide `Some(v)`/`None` heap alloc on direct Return.
        if opt_unboxed_ret {
            for &bi in reachable {
                for inst in &mfn.blocks[bi].insts {
                    if let MirInst::AllocEnum {
                        dst,
                        enum_name,
                        variant,
                        fields,
                        ..
                    } = inst
                        && enum_name == "Option"
                        && ((variant == "Some" && fields.len() == 1)
                            || (variant == "None" && fields.is_empty()))
                        && let Some(uses) = val_uses.get(dst)
                        && uses.len() == 1
                        && matches!(uses[0], UseSite::TermReturn(_))
                    {
                        plan.direct_opt_ret_allocs
                            .insert(*dst, (variant == "Some", fields.first().copied()));
                    }
                }
            }
        }

        // 5. Loop-level `(len, cap)` register cache on flat-POD `push` loops (`push_multi_grow`).
        plan.flat_pod_loops = find_flat_pod_push_loops(
            mfn,
            reachable,
            &id_to_idx,
            &param_names,
            types,
            &plan.fused_pod_allocs,
            &val_uses,
        );

        // 6. Zero-CoW nested `inout` / RMW move-out loads (`@taut_rc_take_slot`).
        plan.rmw_move_out_loads =
            find_rmw_move_out_loads(mfn, reachable, types, &plan.stack_cstruct_locals, &val_uses);

        plan
    }
}

/// Computes natural loops over reachable MIR blocks and identifies flat-POD `List[PodRec]` locals
/// whose ONLY operation inside a loop is `xs = push(xs, PodRec { ... })` (never read in cond/body).
fn find_flat_pod_push_loops(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_idx: &BTreeMap<u32, usize>,
    param_names: &BTreeSet<&str>,
    types: &MirFnTypeTable,
    fused_pod_allocs: &BTreeMap<MirVal, (String, Vec<(String, MirVal)>)>,
    val_uses: &BTreeMap<MirVal, Vec<UseSite>>,
) -> Vec<FlatPodLoopCache> {
    let reach_ids: Vec<u32> = reachable.iter().map(|&bi| mfn.blocks[bi].id.0).collect();
    let reach_set: BTreeSet<u32> = reach_ids.iter().copied().collect();
    let entry_id = reach_ids[0];

    // Build predecessor lists over reachable CFG.
    let mut preds: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &bi in reachable {
        let bid = mfn.blocks[bi].id.0;
        preds.entry(bid).or_default();
        for (tgt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[bi].term) {
            if reach_set.contains(&tgt.0) {
                preds.entry(tgt.0).or_default().push(bid);
            }
        }
    }

    // Iterative dominator sets (`dom[b]`).
    let mut dom: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for &bid in &reach_ids {
        if bid == entry_id {
            let mut s = BTreeSet::new();
            s.insert(entry_id);
            dom.insert(bid, s);
        } else {
            dom.insert(bid, reach_set.clone());
        }
    }
    for _ in 0..32 {
        let mut changed = false;
        for &bid in &reach_ids {
            if bid == entry_id {
                continue;
            }
            let ps = &preds[&bid];
            if ps.is_empty() {
                continue;
            }
            let mut inter = dom[&ps[0]].clone();
            for &p in &ps[1..] {
                inter.retain(|x| dom[&p].contains(x));
            }
            inter.insert(bid);
            if inter != dom[&bid] {
                dom.insert(bid, inter);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Discover natural loops by header (`tail -> header` where `header in dom[tail]`).
    let mut loops_by_hdr: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for &bi in reachable {
        let tail = mfn.blocks[bi].id.0;
        for (tgt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[bi].term) {
            let hdr = tgt.0;
            if dom.get(&tail).is_some_and(|d| d.contains(&hdr)) {
                let body = loops_by_hdr.entry(hdr).or_default();
                body.insert(hdr);
                if body.insert(tail) {
                    let mut q = VecDeque::new();
                    q.push_back(tail);
                    while let Some(cur) = q.pop_front() {
                        for &p in preds.get(&cur).into_iter().flatten() {
                            if body.insert(p) {
                                q.push_back(p);
                            }
                        }
                    }
                }
            }
        }
    }

    let mut result = Vec::new();
    let mut claimed_locals: BTreeSet<String> = BTreeSet::new();

    for (header_bb, body_bbs) in loops_by_hdr {
        // Require a unique external preheader block that ends with `Jump { target: header_bb }`.
        let ext_preds: Vec<u32> = preds
            .get(&header_bb)
            .into_iter()
            .flatten()
            .copied()
            .filter(|p| !body_bbs.contains(p))
            .collect();
        if ext_preds.len() != 1 {
            continue;
        }
        let preheader_bb = ext_preds[0];
        if !matches!(
            mfn.blocks[id_to_idx[&preheader_bb]].term,
            MirTerminator::Jump { target, .. } if target.0 == header_bb
        ) {
            continue;
        }
        // Only cache non-nested inner loops (no inner backedge headers other than `header_bb`).
        // Check each flat-POD `List[PodRec]` local touched in `body_bbs`.
        for (lname, kind) in &types.slot_kinds {
            let MirValKind::List {
                flat: ListFlatKind::Pod { layout, .. },
                ..
            } = kind
            else {
                continue;
            };
            if param_names.contains(lname.as_str())
                || claimed_locals.contains(lname)
                || layout.fields.is_empty()
                || types.addr_taken_locals.contains_key(lname)
            {
                continue;
            }
            // Reject if `header_bb` touches `lname` at all (e.g., `while len(xs) < n`).
            let hdr_touches = mfn.blocks[id_to_idx[&header_bb]]
                .insts
                .iter()
                .any(|inst| inst_mentions_local(inst, lname));
            if hdr_touches {
                continue;
            }

            // Verify EVERY touch of `lname` inside `body_bbs` is strictly
            // `ld = LoadLocal(lname); p = Call("push"|"list_push", [ld, fused_pod]); StoreLocal(lname, p)`.
            let mut ok = true;
            let mut push_vals: BTreeSet<MirVal> = BTreeSet::new();
            let mut expected_stores: BTreeSet<MirVal> = BTreeSet::new();
            'scan_body: for &bbid in &body_bbs {
                if bbid == header_bb {
                    continue;
                }
                for inst in &mfn.blocks[id_to_idx[&bbid]].insts {
                    match inst {
                        MirInst::LoadLocal { dst, name, .. } if name == lname => {
                            let Some(uses) = val_uses.get(dst) else {
                                ok = false;
                                break 'scan_body;
                            };
                            if uses.len() != 1 {
                                ok = false;
                                break 'scan_body;
                            }
                            let UseSite::Inst(ubb, uii) = uses[0] else {
                                ok = false;
                                break 'scan_body;
                            };
                            if !body_bbs.contains(&ubb) {
                                ok = false;
                                break 'scan_body;
                            }
                            match &mfn.blocks[id_to_idx[&ubb]].insts[uii] {
                                MirInst::Call {
                                    dst: pdst,
                                    callee,
                                    args,
                                    ..
                                } if matches!(callee.as_str(), "push" | "list_push")
                                    && args.len() == 2
                                    && args[0] == *dst
                                    && fused_pod_allocs.contains_key(&args[1]) =>
                                {
                                    // Push result's sole use must be `StoreLocal(lname, pdst)` inside `body_bbs`.
                                    let p_stored_back = val_uses.get(pdst).is_some_and(|pu| {
                                        pu.len() == 1
                                            && matches!(pu[0], UseSite::Inst(sbb, sii)
                                                if body_bbs.contains(&sbb)
                                                && matches!(&mfn.blocks[id_to_idx[&sbb]].insts[sii],
                                                    MirInst::StoreLocal { name: sn, val: sv }
                                                    if sn == lname && *sv == *pdst))
                                    });
                                    if !p_stored_back {
                                        ok = false;
                                        break 'scan_body;
                                    }
                                    push_vals.insert(*pdst);
                                    expected_stores.insert(*pdst);
                                }
                                _ => {
                                    ok = false;
                                    break 'scan_body;
                                }
                            }
                        }
                        MirInst::StoreLocal { name, val } if name == lname => {
                            // Checked below against `expected_stores` once all loads scanned.
                            let _ = val;
                        }
                        MirInst::StoreIndex { target, .. }
                        | MirInst::AddrOfLocal { name: target, .. }
                        | MirInst::DropLocal { name: target }
                            if target == lname =>
                        {
                            ok = false;
                            break 'scan_body;
                        }
                        _ => {}
                    }
                }
            }
            if !ok || push_vals.is_empty() {
                continue;
            }
            // Confirm every `StoreLocal(lname, val)` inside `body_bbs` came from a verified push!
            let all_stores_verified = body_bbs.iter().all(|&bbid| {
                mfn.blocks[id_to_idx[&bbid]].insts.iter().all(|inst| match inst {
                    MirInst::StoreLocal { name, val } if name == lname => {
                        expected_stores.contains(val)
                    }
                    _ => true,
                })
            });
            if !all_stores_verified {
                continue;
            }

            claimed_locals.insert(lname.clone());
            result.push(FlatPodLoopCache {
                list_local: lname.clone(),
                layout: layout.clone(),
                header_bb,
                preheader_bb,
                body_bbs: body_bbs.clone(),
                push_vals,
            });
        }
    }

    result
}

fn inst_mentions_local(inst: &MirInst, lname: &str) -> bool {
    match inst {
        MirInst::LoadLocal { name, .. }
        | MirInst::StoreLocal { name, .. }
        | MirInst::AddrOfLocal { name, .. }
        | MirInst::DropLocal { name }
        | MirInst::StoreIndex { target: name, .. } => name == lname,
        _ => false,
    }
}

/// Precomputes single-predecessor pure trap-guard edges (`bb_id -> pred_bb_id`), where `pred_bb_id`
/// is the sole CFG predecessor of `bb_id`, `bb_id` is not the entry block and has no block params,
/// and `pred_bb_id` ends in a `Branch` whose other arm is a pure `MirInst::Trap` / `Unreachable`
/// abort block. Every non-aborting execution leaving `pred_bb_id` executes `bb_id` exactly once.
pub(super) fn compute_single_trap_preds(
    mfn: &MirFunction,
    reachable: &[usize],
) -> BTreeMap<u32, u32> {
    let mut single_trap_pred: BTreeMap<u32, u32> = BTreeMap::new();
    let Some(entry_blk) = mfn.blocks.first() else {
        return single_trap_pred;
    };
    let entry_id = entry_blk.id.0;
    let id_to_bi: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let mut preds: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &bi in reachable {
        let from_id = mfn.blocks[bi].id.0;
        for (tgt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[bi].term) {
            preds.entry(tgt.0).or_default().push(from_id);
        }
    }
    let is_pure_trap_blk = |bid: u32| -> bool {
        id_to_bi.get(&bid).copied().is_some_and(|idx| {
            let b = &mfn.blocks[idx];
            b.insts.first().is_some_and(|i| matches!(i, MirInst::Trap { .. }))
                || (b.insts.is_empty() && matches!(b.term, MirTerminator::Unreachable))
        })
    };
    for (&tid, ps) in &preds {
        if tid == entry_id || ps.len() != 1 {
            continue;
        }
        let pbid = ps[0];
        if pbid == tid {
            continue;
        }
        let (Some(&tbi), Some(&pbi)) = (id_to_bi.get(&tid), id_to_bi.get(&pbid)) else {
            continue;
        };
        if !mfn.blocks[tbi].params.is_empty() {
            continue;
        }
        if let MirTerminator::Branch {
            then_bb, else_bb, ..
        } = &mfn.blocks[pbi].term
        {
            let other_id = if then_bb.0 == tid {
                Some(else_bb.0)
            } else if else_bb.0 == tid {
                Some(then_bb.0)
            } else {
                None
            };
            if let Some(oid) = other_id
                && is_pure_trap_blk(oid)
            {
                single_trap_pred.insert(tid, pbid);
            }
        }
    }
    single_trap_pred
}

/// If `use_bid` is reached from `def_bid` strictly along `single_trap_pred` edges (1..=8 hops),
/// returns the ordered block-ID chain `[def_bid, ..., use_bid]`.
pub(super) fn single_trap_chain(
    single_trap_pred: &BTreeMap<u32, u32>,
    def_bid: u32,
    use_bid: u32,
) -> Option<Vec<u32>> {
    if def_bid == use_bid {
        return None;
    }
    let mut chain = vec![use_bid];
    let mut cur = use_bid;
    for _ in 0..8 {
        let &pbid = single_trap_pred.get(&cur)?;
        chain.push(pbid);
        if pbid == def_bid {
            chain.reverse();
            return Some(chain);
        }
        cur = pbid;
    }
    None
}

/// Computes a sound flow-insensitive over-approximation `(alias_vals, alias_slots)` of every SSA
/// value and local slot that may hold a handle, RC projection, container, or raw pointer derived
/// from `root_local` across all reachable blocks (including pre-existing `LoadLocal(root_local)`
/// borrows, `BlockParam` merges, `AddrOfLocal`, container wraps, and `StoreLocal` copies).
fn compute_local_alias_vals(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bi: &BTreeMap<u32, usize>,
    types: &MirFnTypeTable,
    root_local: &str,
) -> (BTreeSet<MirVal>, BTreeSet<String>) {
    let mut alias_slots: BTreeSet<String> = BTreeSet::new();
    alias_slots.insert(root_local.to_string());
    let mut alias_vals: BTreeSet<MirVal> = BTreeSet::new();

    loop {
        let mut changed = false;
        for &bi in reachable {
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
                            && types.is_val_rc(*dst)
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
                        if taut_mir::verify::inst_uses(inst)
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
                        if types.is_val_rc(*dst)
                            && taut_mir::verify::inst_uses(inst)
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
            for (tgt, edge_args) in taut_mir::verify::terminator_edges(&bb.term) {
                if let Some(&tbi) = id_to_bi.get(&tgt.0) {
                    for (param, arg) in mfn.blocks[tbi].params.iter().zip(edge_args) {
                        if alias_vals.contains(&arg) && alias_vals.insert(param.val) {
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

/// Identifies RC `FieldLoad` / `LoadIndex` leaves eligible for zero-CoW `@taut_rc_take_slot`:
/// merges explicit `mfn.inout_move_out_loads` with lowered `__io_val_*`/`__rmw_val_*` RMW
/// temporaries while strictly enforcing the Zero-Hole-Observation Invariant.
fn find_rmw_move_out_loads(
    mfn: &MirFunction,
    reachable: &[usize],
    types: &MirFnTypeTable,
    stack_cstruct_locals: &BTreeMap<String, String>,
    val_uses: &BTreeMap<MirVal, Vec<UseSite>>,
) -> BTreeMap<MirVal, Vec<MirVal>> {
    let mut out: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    let leaf_supported = |inst: &MirInst| -> bool {
        match inst {
            MirInst::FieldLoad { dst, target, .. } => {
                if !types.is_val_rc(*dst) {
                    return false;
                }
                if types
                    .load_local_names
                    .get(target)
                    .is_some_and(|ln| stack_cstruct_locals.contains_key(ln))
                {
                    return false;
                }
                !matches!(
                    types.val_kinds.get(target),
                    Some(MirValKind::Record {
                        is_c_struct: true,
                        ..
                    })
                )
            }
            MirInst::LoadIndex { dst, target, .. } => {
                types.is_val_rc(*dst)
                    && matches!(
                        types.val_kinds.get(target),
                        Some(MirValKind::List {
                            flat: ListFlatKind::RcPtr,
                            ..
                        })
                    )
            }
            _ => false,
        }
    };

    // Pass A: Explicit `mfn.inout_move_out_loads`.
    if !mfn.inout_move_out_loads.is_empty() {
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let Some((dst, _)) = taut_mir::verify::inst_def(inst)
                    && let Some(ancs) = mfn.inout_move_out_loads.get(&dst)
                    && leaf_supported(inst)
                {
                    out.insert(dst, ancs.clone());
                }
            }
        }
    }

    // Pass B: Lowered-AST RMW temporaries (`__io_val_*` and `__rmw_val_*`).
    let has_rmw_tmp = reachable.iter().any(|&bi| {
        mfn.blocks[bi].insts.iter().any(|inst| {
            matches!(inst, MirInst::StoreLocal { name, .. }
                if name.starts_with("__io_val_") || name.starts_with("__rmw_val_"))
        })
    });
    let has_consuming_call = reachable.iter().any(|&bi| {
        mfn.blocks[bi].insts.iter().any(|inst| {
            matches!(inst, MirInst::Call { callee, args, .. }
                if !args.is_empty() && super::rc::is_consuming_first_arg_call(callee))
        })
    });
    if !has_rmw_tmp && !has_consuming_call {
        return out;
    }

    // Trace each SSA value back to the local slot it originated from (for hole-observation safety).
    let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    val_local_origin.insert(*dst, name.clone());
                }
                MirInst::FieldLoad { dst, target, .. }
                | MirInst::LoadIndex { dst, target, .. }
                | MirInst::TupleLoad { dst, target, .. }
                | MirInst::EnumFieldLoad { dst, target, .. } => {
                    if let Some(orig) = val_local_origin.get(target).cloned() {
                        val_local_origin.insert(*dst, orig);
                    }
                }
                _ => {}
            }
        }
    }

    #[derive(Clone)]
    enum LeafKind {
        Field(String),
        Index(MirVal),
    }
    struct Cand {
        leaf_val: MirVal,
        tmp_name: String,
        root_local: String,
        ancestors: Vec<MirVal>,
        leaf_kind: LeafKind,
        i_store: usize,
        i_wb_root: usize,
        i_wb: usize,
    }

    let id_to_bi: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let single_trap_pred = compute_single_trap_preds(mfn, reachable);
    let mut root_alias_cache: BTreeMap<String, (BTreeSet<MirVal>, BTreeSet<String>)> =
        BTreeMap::new();

    for &bi in reachable {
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

        let mut seen_tmp: BTreeSet<String> = BTreeSet::new();
        let mut cands: Vec<Cand> = Vec::new();

        for (i_store, inst) in bb.insts.iter().enumerate() {
            let MirInst::StoreLocal { name, val } = inst else {
                continue;
            };
            if !(name.starts_with("__io_val_") || name.starts_with("__rmw_val_")) {
                continue;
            }
            if !seen_tmp.insert(name.clone()) {
                continue;
            }
            if out.contains_key(val) || val_uses.get(val).map_or(0, Vec::len) != 1 {
                continue;
            }
            let Some(&i_load) = def_idx.get(val) else {
                continue;
            };
            if i_load >= i_store {
                continue;
            }
            let leaf_inst = &bb.insts[i_load];
            if !leaf_supported(leaf_inst) {
                continue;
            }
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

            // Locate matching writeback `i_wb > i_store` in `bb`.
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
                                        let init_v = bb.insts[i_store + 1..ci]
                                            .iter()
                                            .rev()
                                            .find_map(|si| match si {
                                                MirInst::StoreLocal { name: sn, val: sv }
                                                    if sn == ln =>
                                                {
                                                    Some(*sv)
                                                }
                                                _ => None,
                                            });
                                        if let Some(iv) = init_v {
                                            c = iv;
                                        } else {
                                            break;
                                        }
                                    }
                                    MirInst::FieldLoad { target: t, .. }
                                    | MirInst::LoadIndex { target: t, .. } => {
                                        c = *t;
                                    }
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
                            let init_v = bb.insts[i_store + 1..i_wb].iter().rev().find_map(|si| {
                                match si {
                                    MirInst::StoreLocal { name: sn, val: sv } if sn == wb_slot => {
                                        Some(*sv)
                                    }
                                    _ => None,
                                }
                            });
                            if let Some(mut c) = init_v {
                                let mut ridx: Option<usize> = None;
                                for _ in 0..16 {
                                    let Some(&ci) = def_idx.get(&c) else {
                                        break;
                                    };
                                    if ci <= i_store || ci >= i_wb {
                                        break;
                                    }
                                    match &bb.insts[ci] {
                                        MirInst::LoadLocal { name: ln, .. }
                                            if ln == &root_local =>
                                        {
                                            ridx = Some(ci);
                                            break;
                                        }
                                        MirInst::FieldLoad { target: t, .. }
                                        | MirInst::LoadIndex { target: t, .. } => {
                                            c = *t;
                                        }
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
                    let has_call_in_wb = bb.insts[i_wb_root..i_wb].iter().any(|si| {
                        matches!(si, MirInst::Call { .. } | MirInst::MethodCall { .. })
                    });
                    if !has_call_in_wb {
                        found_wb = Some((i_wb_root, i_wb));
                    }
                    break;
                }
            }
            let Some((i_wb_root, i_wb)) = found_wb else {
                continue;
            };
            cands.push(Cand {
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

        // Validate Zero-Hole-Observation Invariant & multi-arg `__io_val_*` disjointness.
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
                    let overlaps = c.i_store < o.i_wb && o.i_store < c.i_wb;
                    if !overlaps {
                        continue;
                    }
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
                    MirInst::LoadLocal { dst: ld, name: ln, .. } if ln == &c.root_local => {
                        let Some(lf) = allow_disjoint_field else {
                            hole_safe = false;
                            break;
                        };
                        let ok_use = val_uses.get(ld).map_or(0, Vec::len) == 1
                            && bb.insts[k + 1..c.i_wb_root].iter().any(|ui| match ui {
                                MirInst::FieldLoad { target: t, field: f2, .. }
                                | MirInst::FieldStore { target: t, field: f2, .. } => {
                                    t == ld && f2 != lf
                                }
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

        // Pass C: Direct consuming field update (`root.f = push(root.f, v)` / `list_pop_shrink(root.f)`):
        // move `root.f` out via `@taut_rc_take_slot` iff ZERO instructions between `FieldLoad` and
        // `FieldStore` can observe or mutate `root` (preserves arg eval order & zero-hole invariant!).
        // Also spans single-predecessor pure trap-guard chains (e.g. checked narrowing casts inside
        // `self.back = push(self.back, target as Int32)`) because taking the trap arm aborts immediately
        // without observing the field hole.
        if has_consuming_call {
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
                if args.is_empty() || !super::rc::is_consuming_first_arg_call(callee) {
                    continue;
                }
                let leaf_val = args[0];
                if out.contains_key(&leaf_val) || val_uses.get(&leaf_val).map_or(0, Vec::len) != 1 {
                    continue;
                }
                // Locate `leaf_val = FieldLoad(target, field)` either in `bb` before `i_call`
                // or in a dominating single-predecessor pure trap-guard ancestor block.
                let mut load_loc: Option<(usize, usize, Vec<usize>)> = None;
                if let Some(&i_load) = def_idx.get(&leaf_val)
                    && i_load < i_call
                    && leaf_supported(&bb.insts[i_load])
                {
                    load_loc = Some((bi, i_load, vec![bi]));
                } else {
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
                            if leaf_supported(linst) {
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
                // Must be stored straight back to `root_local.field` in `bb` right after `i_call`.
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
                // Zero-Hole-Observation safety: no instruction strictly between `(load_bi, i_load)`
                // and `(bi, i_wb_store)` (except `i_wb_root`, `i_call`, and `i_wb` itself) may
                // observe, alias, or mutate `root_local` — including via ANY pre-existing borrowed
                // SSA alias (`a = LoadLocal(root_local)` defined earlier, `BlockParam`, RC projection,
                // container wrap, or `StoreLocal` copy)!
                let (alias_vals, alias_slots) = root_alias_cache
                    .entry(root_local.clone())
                    .or_insert_with(|| {
                        compute_local_alias_vals(mfn, reachable, &id_to_bi, types, root_local)
                    });
                let check_intervening = |cand_inst: &MirInst| -> bool {
                    if taut_mir::verify::inst_uses(cand_inst)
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
                        | MirInst::Unsupported { .. } => {
                            // Reject any intervening call, raw memory access, or unsupported op
                            // (e.g. `push(b.xs, replace_buf(b))`!).
                            false
                        }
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
                            || val_local_origin.get(a).map(String::as_str)
                                == Some(root_local.as_str())
                    })
                {
                    out.insert(leaf_val, Vec::new());
                }
            }
        }
    }
    out
}
