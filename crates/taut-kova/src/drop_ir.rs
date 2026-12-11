//! Unified MIR Perceus Integration & Pure-KIR Recursive Aggregate Drop Emission.
//!
//! Bridges `taut_mir::perceus` (`compute_mir_perceus_plan` + `audit_mir_perceus_plan`) into the
//! Kova KIR backend:
//! 1. `RecordDropGraph`: transitive fixpoint over `KovaProgramMeta` identifying every heap record
//!    with direct OR nested COW (`List`/`Bytes`) fields (`depth >= 1`, e.g. `HttpRequest ->
//!    AsyncByteStream -> Bytes`).
//! 2. Pure-KIR recursive drop helpers `@__kova_drop_rec_<Rec>(ptr<as0> %p, ptr<as0> %keep) -> ()`:
//!    - Zero additional C runtime glue (`kova_taut_rc_dec` + `kova_taut_free_words` only).
//!    - Respects the 3-bit pre-header (`ptr[-8]`): drops iff `(hdr & 1) != 0` (`1` = heap unique,
//!      `3` = heap slot-owned, `5` = stack `agg_slots`), sets `hdr = 0` before recursion (cycle-safe
//!      and idempotent), and frees the heap shell iff `(hdr & 4) == 0` (never frees stack slots!).
//! 3. `build_kova_perceus_plan`: runs the unified `taut_mir::perceus` pass + fail-closed static
//!    CFG ownership auditor (`audit_mir_perceus_plan`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::perceus::{
    MirOwnKind, MirPerceusEnv, MirPerceusPlan, audit_mir_perceus_plan, compute_mir_perceus_plan,
};
use taut_mir::{MirFunction, MirInst, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::containers::StackArrayPlan;
use super::prep::KovaProgramMeta;
use super::ssa_opt::{BlockChainPlan, ChainStep};
use super::types::*;
use super::validate::{MvsCowInfo, is_cow_rc_ty};

/// Drop layout descriptor for a single heap record type with direct or transitive COW fields.
#[derive(Debug, Clone)]
pub(crate) struct RecordDropDescriptor {
    pub(crate) canonical_name: String,
    pub(crate) helper_name: String,
    /// Direct `List`/`Bytes` field slot indices dropped via `@kova_taut_rc_dec`.
    pub(crate) cow_slots: Vec<usize>,
    /// Direct nested heap-record field `(slot_idx, child_canonical_name)` dropped recursively.
    pub(crate) nested_rec_slots: Vec<(usize, String)>,
}

pub(crate) const FLAT_SHELL_DROP_KEY: &str = "__kova_flat_shell";

/// Program-wide transitive record drop graph built once per module from `KovaProgramMeta`.
#[derive(Debug, Default)]
pub(crate) struct RecordDropGraph {
    pub(crate) descriptors: BTreeMap<String, RecordDropDescriptor>,
    /// Known heap records with zero direct or transitive COW fields (reclaim shell via `@__kova_drop_flat_shell`).
    pub(crate) flat_shell_records: BTreeSet<String>,
}

fn sanitize_drop_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

impl RecordDropGraph {
    pub(crate) fn build(
        meta: Option<&KovaProgramMeta>,
        flat_pod_enabled: &BTreeSet<String>,
        layouts: &LayoutTables,
        unboxed_scalar_records: &BTreeSet<String>,
    ) -> Self {
        let mut graph = Self::default();
        let Some(m) = meta else {
            return graph;
        };

        // 1. Collect direct COW slots and candidate nested heap-record slots for each record.
        let mut direct_cow: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut raw_nested: BTreeMap<String, Vec<(usize, String)>> = BTreeMap::new();
        for (rname, fields) in &m.record_fields {
            if !layouts.is_known_heap_record(Some(rname.as_str()), unboxed_scalar_records) {
                continue;
            }
            let mut cows = Vec::new();
            let mut nested = Vec::new();
            for (slot, (_, fty)) in fields.iter().enumerate() {
                let fty_s = fty.trim();
                if is_cow_rc_ty(Some(fty_s), flat_pod_enabled, Some(m)) {
                    cows.push(slot);
                } else if layouts.is_known_heap_record(Some(fty_s), unboxed_scalar_records) {
                    let target_key = if m.record_fields.contains_key(fty_s) {
                        Some(fty_s.to_string())
                    } else {
                        let base = strip_type_generics(fty_s);
                        m.record_fields.contains_key(&base).then_some(base)
                    };
                    if let Some(ck) = target_key {
                        nested.push((slot, ck));
                    }
                }
            }
            direct_cow.insert(rname.clone(), cows);
            raw_nested.insert(rname.clone(), nested);
        }

        // 2. Monotone fixpoint: `needs_drop[R] = !direct_cow[R].is_empty() || exists child. needs_drop[child]`.
        let mut needs_drop: BTreeSet<String> = direct_cow
            .iter()
            .filter(|(_, cows)| !cows.is_empty())
            .map(|(k, _)| k.clone())
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for (rname, nested) in &raw_nested {
                if !needs_drop.contains(rname)
                    && nested.iter().any(|(_, child)| needs_drop.contains(child))
                {
                    needs_drop.insert(rname.clone());
                    changed = true;
                }
            }
        }

        // 3. Build descriptors for every transitively droppable record.
        for rname in &needs_drop {
            let cows = direct_cow.get(rname).cloned().unwrap_or_default();
            let nested: Vec<(usize, String)> = raw_nested
                .get(rname)
                .map(|v| {
                    v.iter()
                        .filter(|(_, c)| needs_drop.contains(c))
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            let helper_name = format!("__kova_drop_rec_{}", sanitize_drop_ident(rname));
            graph.descriptors.insert(
                rname.clone(),
                RecordDropDescriptor {
                    canonical_name: rname.clone(),
                    helper_name,
                    cow_slots: cows,
                    nested_rec_slots: nested,
                },
            );
        }
        // 4. Register every 0-COW-field heap record into `flat_shell_records` and provide a single
        //    shared `@__kova_drop_flat_shell` helper so pure-scalar heap records & fresh-enum shells
        //    allocated inside loops are reclaimed deterministically on overwrite & scope exit.
        for rname in direct_cow.keys() {
            if !needs_drop.contains(rname) {
                graph.flat_shell_records.insert(rname.clone());
            }
        }
        graph.descriptors.insert(
            FLAT_SHELL_DROP_KEY.to_string(),
            RecordDropDescriptor {
                canonical_name: FLAT_SHELL_DROP_KEY.to_string(),
                helper_name: "__kova_drop_flat_shell".to_string(),
                cow_slots: Vec::new(),
                nested_rec_slots: Vec::new(),
            },
        );
        graph
    }

    pub(crate) fn is_flat_shell_record(&self, rec_tn: Option<&str>) -> bool {
        let Some(tn) = rec_tn.map(str::trim) else {
            return false;
        };
        if self.flat_shell_records.contains(tn) {
            return true;
        }
        let base = strip_type_generics(tn);
        self.flat_shell_records.contains(&base)
    }

    pub(crate) fn descriptor_for(&self, rec_tn: Option<&str>) -> Option<&RecordDropDescriptor> {
        let tn = rec_tn?.trim();
        self.descriptors.get(tn).or_else(|| {
            let base = strip_type_generics(tn);
            self.descriptors.get(&base)
        })
    }

    /// Emits pure-KIR definitions for all referenced `@__kova_drop_rec_<Rec>` helpers (closing
    /// transitively over nested child records) and registers only `@kova_taut_rc_dec` and
    /// `@kova_taut_free_words` in `extern_decls`.
    pub(crate) fn emit_needed_helpers(
        &self,
        needed_roots: &BTreeSet<String>,
        extern_decls: &mut BTreeMap<String, String>,
        out: &mut String,
    ) {
        if needed_roots.is_empty() {
            return;
        }
        let mut closed: BTreeSet<String> = needed_roots.clone();
        let mut work: Vec<String> = needed_roots.iter().cloned().collect();
        while let Some(rn) = work.pop() {
            if let Some(desc) = self.descriptors.get(&rn) {
                for (_, child) in &desc.nested_rec_slots {
                    if closed.insert(child.clone()) {
                        work.push(child.clone());
                    }
                }
            }
        }
        let mut need_rc_dec = false;
        let mut need_free_words = false;
        for rn in &closed {
            let Some(desc) = self.descriptors.get(rn) else {
                continue;
            };
            need_free_words = true;
            if !desc.cow_slots.is_empty() {
                need_rc_dec = true;
            }
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>, ptr<as0>, i64) -> () cc(c) {{",
                desc.helper_name
            );
            out.push_str(
                "entry(ptr<as0> %p, ptr<as0> %keep, i64 %is_child):\n\
                 \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                 \x20   store %b, %p, align 8\n\
                 \x20   %pi = load.i64 %b, align 8\n\
                 \x20   %z = const.i64 0\n\
                 \x20   %isn = icmp.eq.i1 %pi, %z\n\
                 \x20   br %isn, done(), chk_keep()\n\
                 chk_keep():\n\
                 \x20   store %b, %keep, align 8\n\
                 \x20   %ki = load.i64 %b, align 8\n\
                 \x20   %same = icmp.eq.i1 %pi, %ki\n\
                 \x20   br %same, done(), chk_hdr()\n\
                 chk_hdr():\n\
                 \x20   %m8 = const.i64 -8\n\
                 \x20   %hp = ptr_add.ptr<as0> %p, %m8\n\
                 \x20   %hdr = load.i64 %hp, align 8\n\
                 \x20   %c1 = const.i64 1\n\
                 \x20   %ch_eq = icmp.ne.i1 %is_child, %z\n\
                 \x20   br %ch_eq, chk_child(), chk_local()\n\
                 chk_local():\n\
                 \x20   %c3 = const.i64 3\n\
                 \x20   %lbits = and.i64 %hdr, %c3\n\
                 \x20   %lok = icmp.eq.i1 %lbits, %c1\n\
                 \x20   br %lok, do_drop(), done()\n\
                 chk_child():\n\
                 \x20   %u = and.i64 %hdr, %c1\n\
                 \x20   %ok = icmp.ne.i1 %u, %z\n\
                 \x20   br %ok, do_drop(), done()\n\
                 do_drop():\n\
                 \x20   store %hp, %z, align 8\n",
            );
            for (idx, &slot) in desc.cow_slots.iter().enumerate() {
                let _ = writeln!(out, "    %co{} = const.i64 {}", idx, slot * 8);
                let _ = writeln!(out, "    %cp{} = ptr_add.ptr<as0> %p, %co{}", idx, idx);
                let _ = writeln!(out, "    %cv{} = load.ptr<as0> %cp{}, align 8", idx, idx);
                let _ = writeln!(out, "    call.void @kova_taut_rc_dec(%cv{})", idx);
            }
            if !desc.nested_rec_slots.is_empty() {
                out.push_str(
                    "    store %b, %z, align 8\n\
                     \x20   %np = load.ptr<as0> %b, align 8\n",
                );
                for (idx, (slot, child_rn)) in desc.nested_rec_slots.iter().enumerate() {
                    if let Some(cdesc) = self.descriptors.get(child_rn) {
                        let _ = writeln!(out, "    %no{} = const.i64 {}", idx, slot * 8);
                        let _ = writeln!(out, "    %np{} = ptr_add.ptr<as0> %p, %no{}", idx, idx);
                        let _ = writeln!(out, "    %nv{} = load.ptr<as0> %np{}, align 8", idx, idx);
                        let _ = writeln!(
                            out,
                            "    call.void @{}(%nv{}, %np, %c1)",
                            cdesc.helper_name, idx
                        );
                    }
                }
            }
            out.push_str(
                "    %c4 = const.i64 4\n\
                 \x20   %stk = and.i64 %hdr, %c4\n\
                 \x20   %is_heap = icmp.eq.i1 %stk, %z\n\
                 \x20   br %is_heap, do_free(), done()\n\
                 do_free():\n\
                 \x20   store %hp, %c1, align 8\n\
                 \x20   call.void @kova_taut_free_words(%p)\n\
                 \x20   jmp done()\n\
                 done():\n\
                 \x20   ret\n\
                 }\n",
            );
        }
        if need_rc_dec {
            extern_decls.insert(
                "kova_taut_rc_dec".to_string(),
                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
            );
        }
        if need_free_words {
            extern_decls.insert(
                "kova_taut_free_words".to_string(),
                "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
            );
        }
    }
}

/// Builds and statically audits the unified `MirPerceusPlan` for function `f`.
///
/// Runs BEFORE `compute_ssa_locals` so managed loop-body `CowContainer` and `OwnedRecord` locals
/// receive zero-initialized stack slots and automatic overwrite + scope-exit drops.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_kova_perceus_plan(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    chain_plan: &BlockChainPlan,
    local_tys: &BTreeMap<String, KirScalar>,
    local_ty_names: &BTreeMap<String, String>,
    val_ty_names: &BTreeMap<MirVal, String>,
    stack_arrays: &StackArrayPlan,
    escaping_locals: &BTreeSet<String>,
    unique_local_lists: &BTreeSet<String>,
    entry_unique_inout_lists: &BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    fresh_enum_return_fns: &BTreeSet<String>,
    first_bb_is_targeted: bool,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> Result<MirPerceusPlan, String> {
    if !uses_taut_rt {
        return Ok(MirPerceusPlan::default());
    }
    let is_rc_buf = |tn: Option<&str>| -> bool {
        is_known_list_ty_name(tn)
            || flat_pod_list_words_if_enabled(tn, flat_pod_enabled, meta).is_some()
            || tn.is_some_and(|t| strip_type_generics(t) == "Bytes")
    };

    // Track whether a record local ever receives a non-borrowed-extract value (e.g. `AllocRecord`,
    // `Call`, `MethodCall`, `FieldStore`, `EnumFieldLoad`). Borrow-only record aliases (like
    // `let x = arr[i]`) are left to their owner so we never spuriously share nested fields.
    // Also track `Option`/`Result` locals whose EVERY store is a fresh unaliased enum allocation.
    let mut fresh_enum_vals: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocEnum { dst, .. } => {
                    fresh_enum_vals.insert(*dst);
                }
                MirInst::Call { dst, callee, .. } if fresh_enum_return_fns.contains(callee) => {
                    fresh_enum_vals.insert(*dst);
                }
                MirInst::MethodCall { dst, receiver, method, .. } => {
                    if let Some(rname) = val_ty_names.get(receiver).map(|s| strip_type_generics(s))
                        && fresh_enum_return_fns.contains(&format!("__m__{}__{}", rname, method))
                    {
                        fresh_enum_vals.insert(*dst);
                    }
                }
                _ => {}
            }
        }
    }
    let mut rec_has_owned_store: BTreeSet<String> = BTreeSet::new();
    let mut enum_local_has_store: BTreeSet<String> = BTreeSet::new();
    let mut enum_local_non_fresh_store: BTreeSet<String> = BTreeSet::new();
    let mut live_copy_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if !mvs_cow.val_borrowed_extract.contains(val) {
                        rec_has_owned_store.insert(name.clone());
                    }
                    enum_local_has_store.insert(name.clone());
                    if !fresh_enum_vals.contains(val) {
                        enum_local_non_fresh_store.insert(name.clone());
                    }
                }
                MirInst::LoadLocal { dst, name, .. } if val_live_local_copy.contains(dst) => {
                    live_copy_local_of.insert(*dst, name.clone());
                }
                _ => {}
            }
        }
    }

    let mut env = MirPerceusEnv {
        live_local_copies: val_live_local_copy.clone(),
        borrowed_extracts: mvs_cow.val_borrowed_extract.clone(),
        entry_block_targeted: first_bb_is_targeted,
        fn_has_mutation: mvs_cow.fn_has_mutation,
        may_mutate_or_escape_locals: mvs_cow.may_mutate_or_escape_locals.clone(),
        unique_local_lists: unique_local_lists.clone(),
        ..MirPerceusEnv::default()
    };

    for ch in &chain_plan.chains {
        for step in &ch.steps {
            if let ChainStep::SelectDiamond { live_written, .. } = step {
                env.excluded_locals.extend(live_written.iter().cloned());
            }
        }
    }
    env.excluded_locals.extend(stack_arrays.locals.keys().cloned());
    env.excluded_locals.extend(escaping_locals.iter().cloned());
    env.excluded_locals
        .extend(entry_unique_inout_lists.iter().cloned());

    // Populate exact per-call-site non-escaping read-only borrow positions from `sigs` & builtins
    // BEFORE deciding `Option`/`Result` shell ownership so we can fail-closed on any live copy
    // that escapes without a `mark_shared` header update.
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::Call { callee, args, .. } => {
                    for ai in 0..args.len() {
                        let ro = is_readonly_builtin_name(callee)
                            || sigs.get(callee).is_some_and(|csig| {
                                super::validate::is_non_escaping_readonly_sig(csig)
                                    || csig.param_is_non_escaping_ro(ai)
                            });
                        if ro {
                            env.non_escaping_ro_call_args.insert((bb.id, ii, ai));
                        }
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    let msig = resolve_method_sig(
                        sigs,
                        val_ty_names.get(receiver).map(String::as_str),
                        method,
                    );
                    let recv_ro = inout_slot.is_none()
                        && inout_field.is_none()
                        && (is_readonly_method_name(method)
                            || msig.is_some_and(|s| {
                                super::validate::is_non_escaping_readonly_sig(s)
                                    || s.param_is_non_escaping_ro(0)
                            }));
                    if recv_ro {
                        env.non_escaping_ro_call_args.insert((bb.id, ii, 0));
                    }
                    for ai in 0..args.len() {
                        let aro = is_readonly_method_name(method)
                            || msig.is_some_and(|s| {
                                super::validate::is_non_escaping_readonly_sig(s)
                                    || s.param_is_non_escaping_ro(1 + ai)
                            });
                        if aro {
                            env.non_escaping_ro_call_args.insert((bb.id, ii, 1 + ai));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Unlike heap records, `Option`/`Result` enums never execute `emit_mark_record_shared` (since
    // fieldless singletons live in `.rodata`). Fail-closed: exclude any enum local whose live copy
    // is ever consumed by a non-read-only instruction or terminator.
    let mut enum_local_live_copy_escapes: BTreeSet<String> = BTreeSet::new();
    let mut note_live_escape = |v: MirVal| {
        if let Some(ln) = live_copy_local_of.get(&v) {
            enum_local_live_copy_escapes.insert(ln.clone());
        }
    };
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::EnumTagEq { .. }
                | MirInst::EnumFieldLoad { .. }
                | MirInst::FieldLoad { .. }
                | MirInst::TupleLoad { .. }
                | MirInst::LoadIndex { .. }
                | MirInst::BinOp { .. }
                | MirInst::UnaryOp { .. }
                | MirInst::CastInt { .. } => {}
                MirInst::Call { args, .. } => {
                    for (ai, a) in args.iter().enumerate() {
                        if !env.non_escaping_ro_call_args.contains(&(bb.id, ii, ai)) {
                            note_live_escape(*a);
                        }
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if inout_slot.is_some()
                        || inout_field.is_some()
                        || !env.non_escaping_ro_call_args.contains(&(bb.id, ii, 0))
                    {
                        note_live_escape(*receiver);
                    }
                    for (ai, a) in args.iter().enumerate() {
                        if !env.non_escaping_ro_call_args.contains(&(bb.id, ii, 1 + ai)) {
                            note_live_escape(*a);
                        }
                    }
                }
                _ => {
                    super::ssa_opt::visit_inst_uses(inst, |v| note_live_escape(v));
                }
            }
        }
        super::ssa_opt::visit_term_uses(&bb.term, |v| note_live_escape(v));
    }

    for (name, &lty) in local_tys {
        if lty != KirScalar::Ptr || name.starts_with("__mir_rmw_") {
            continue;
        }
        let tn = local_ty_names.get(name).map(String::as_str);
        if is_rc_buf(tn) {
            env.local_own_kind
                .insert(name.clone(), MirOwnKind::CowContainer);
        } else if let Some(desc) = record_drop_graph.descriptor_for(tn)
            && rec_has_owned_store.contains(name)
        {
            env.local_own_kind.insert(
                name.clone(),
                MirOwnKind::OwnedRecord(desc.canonical_name.clone()),
            );
        } else if record_drop_graph.is_flat_shell_record(tn) && rec_has_owned_store.contains(name) {
            env.local_own_kind.insert(
                name.clone(),
                MirOwnKind::OwnedRecord(FLAT_SHELL_DROP_KEY.to_string()),
            );
        } else if tn.is_some_and(|t| matches!(strip_type_generics(t).as_str(), "Option" | "Result"))
            && enum_local_has_store.contains(name)
            && !enum_local_non_fresh_store.contains(name)
            && !enum_local_live_copy_escapes.contains(name)
        {
            env.local_own_kind.insert(
                name.clone(),
                MirOwnKind::OwnedRecord(FLAT_SHELL_DROP_KEY.to_string()),
            );
        }
    }

    let plan = compute_mir_perceus_plan(f, &env);
    if let Err(errs) = audit_mir_perceus_plan(f, &env, &plan) {
        return Err(format!(
            "Kova backend: MIR Perceus ownership audit failed in `{}`: {}",
            f.name,
            errs.join("; ")
        ));
    }
    Ok(plan)
}

/// Compact forward may-be-initialized bitset dataflow over `exit_drops` locals.
/// For every block `b`, `out[b]` tracks the exact subset of `exit_drops` locals that MAY hold
/// a non-NULL pointer at `b`'s terminator (handling `StoreLocal`, `MethodCall` `inout_slot`
/// writebacks, and `dead_move_zero_sites` slot zeroing). Eliminates O(|locals| × |returns|)
/// drop-call explosion in large multi-arm match dispatchers while preserving exact reclamation.
#[derive(Debug, Default)]
pub(crate) struct ExitDropLiveness {
    name_to_idx: BTreeMap<String, usize>,
    bid_to_out: BTreeMap<taut_mir::BlockId, Vec<u64>>,
    live_overwrite_stores: BTreeSet<(taut_mir::BlockId, usize)>,
}

impl ExitDropLiveness {
    pub(crate) fn compute(
        f: &MirFunction,
        exit_drops: &BTreeMap<String, MirOwnKind>,
        overwrite_drops: &BTreeMap<String, MirOwnKind>,
        inout_param_names: &BTreeMap<String, usize>,
        dead_move_zero_sites: &BTreeSet<MirVal>,
    ) -> Self {
        let mut res = Self::default();
        if (exit_drops.is_empty() && overwrite_drops.is_empty()) || f.blocks.is_empty() {
            return res;
        }
        for name in exit_drops.keys().chain(overwrite_drops.keys()) {
            if !res.name_to_idx.contains_key(name) {
                let idx = res.name_to_idx.len();
                res.name_to_idx.insert(name.clone(), idx);
            }
        }
        let n_bits = res.name_to_idx.len();
        let words = (n_bits + 63) / 64;
        let n_blks = f.blocks.len();
        let mut bid_to_pos: BTreeMap<taut_mir::BlockId, usize> = BTreeMap::new();
        for (i, bb) in f.blocks.iter().enumerate() {
            bid_to_pos.insert(bb.id, i);
        }

        let mut entry_init = vec![0u64; words];
        for pname in inout_param_names.keys() {
            if let Some(&idx) = res.name_to_idx.get(pname) {
                entry_init[idx >> 6] |= 1u64 << (idx & 63);
            }
        }

        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n_blks];
        let mut gen_bits: Vec<Vec<u64>> = vec![vec![0u64; words]; n_blks];
        let mut kill_bits: Vec<Vec<u64>> = vec![vec![0u64; words]; n_blks];

        let set_gen = |g: &mut [u64], k: &mut [u64], idx: usize| {
            let w = idx >> 6;
            let mask = 1u64 << (idx & 63);
            g[w] |= mask;
            k[w] &= !mask;
        };
        let set_kill = |g: &mut [u64], k: &mut [u64], idx: usize| {
            let w = idx >> 6;
            let mask = 1u64 << (idx & 63);
            k[w] |= mask;
            g[w] &= !mask;
        };

        for (bi, bb) in f.blocks.iter().enumerate() {
            for inst in &bb.insts {
                match inst {
                    MirInst::StoreLocal { name, .. } => {
                        if let Some(&idx) = res.name_to_idx.get(name) {
                            set_gen(&mut gen_bits[bi], &mut kill_bits[bi], idx);
                        }
                    }
                    MirInst::MethodCall {
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        if let Some(name) = inout_slot.as_deref()
                            && let Some(&idx) = res.name_to_idx.get(name)
                        {
                            set_gen(&mut gen_bits[bi], &mut kill_bits[bi], idx);
                        }
                        if let Some((name, _)) = inout_field.as_ref()
                            && let Some(&idx) = res.name_to_idx.get(name)
                        {
                            set_gen(&mut gen_bits[bi], &mut kill_bits[bi], idx);
                        }
                    }
                    MirInst::LoadLocal { dst, name, .. }
                        if dead_move_zero_sites.contains(dst) =>
                    {
                        if let Some(&idx) = res.name_to_idx.get(name) {
                            set_kill(&mut gen_bits[bi], &mut kill_bits[bi], idx);
                        }
                    }
                    _ => {}
                }
            }
            match &bb.term {
                taut_mir::MirTerminator::Jump { target, .. } => {
                    if let Some(&ti) = bid_to_pos.get(target) {
                        preds[ti].push(bi);
                    }
                }
                taut_mir::MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    if let Some(&ti) = bid_to_pos.get(then_bb) {
                        preds[ti].push(bi);
                    }
                    if let Some(&ei) = bid_to_pos.get(else_bb) {
                        preds[ei].push(bi);
                    }
                }
                _ => {}
            }
        }

        let mut out_bits: Vec<Vec<u64>> = gen_bits.clone();
        for w in 0..words {
            out_bits[0][w] = (entry_init[w] & !kill_bits[0][w]) | gen_bits[0][w];
        }
        let mut changed = true;
        while changed {
            changed = false;
            for bi in 0..n_blks {
                for w in 0..words {
                    let mut in_w = if bi == 0 { entry_init[w] } else { 0u64 };
                    for &p in &preds[bi] {
                        in_w |= out_bits[p][w];
                    }
                    let new_out = (in_w & !kill_bits[bi][w]) | gen_bits[bi][w];
                    if new_out != out_bits[bi][w] {
                        out_bits[bi][w] = new_out;
                        changed = true;
                    }
                }
            }
        }

        // Compute exact per-StoreLocal overwrite liveness: skip redundant overwrite drops when
        // the slot is guaranteed NULL along every path reaching this instruction!
        let mut cur = vec![0u64; words];
        for (bi, bb) in f.blocks.iter().enumerate() {
            for w in 0..words {
                let mut in_w = if bi == 0 { entry_init[w] } else { 0u64 };
                for &p in &preds[bi] {
                    in_w |= out_bits[p][w];
                }
                cur[w] = in_w;
            }
            for (ii, inst) in bb.insts.iter().enumerate() {
                match inst {
                    MirInst::StoreLocal { name, .. } => {
                        if let Some(&idx) = res.name_to_idx.get(name) {
                            let w = idx >> 6;
                            let mask = 1u64 << (idx & 63);
                            if (cur[w] & mask) != 0 {
                                res.live_overwrite_stores.insert((bb.id, ii));
                            }
                            cur[w] |= mask;
                        }
                    }
                    MirInst::MethodCall {
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        if let Some(name) = inout_slot.as_deref()
                            && let Some(&idx) = res.name_to_idx.get(name)
                        {
                            cur[idx >> 6] |= 1u64 << (idx & 63);
                        }
                        if let Some((name, _)) = inout_field.as_ref()
                            && let Some(&idx) = res.name_to_idx.get(name)
                        {
                            cur[idx >> 6] |= 1u64 << (idx & 63);
                        }
                    }
                    MirInst::LoadLocal { dst, name, .. }
                        if dead_move_zero_sites.contains(dst) =>
                    {
                        if let Some(&idx) = res.name_to_idx.get(name) {
                            cur[idx >> 6] &= !(1u64 << (idx & 63));
                        }
                    }
                    _ => {}
                }
            }
        }

        // Restrict `is_empty_at` mask to actual `exit_drops` bits so overwrite-only `inout` params
        // never block tailcalls in return blocks!
        let mut exit_mask = vec![0u64; words];
        for name in exit_drops.keys() {
            if let Some(&idx) = res.name_to_idx.get(name) {
                exit_mask[idx >> 6] |= 1u64 << (idx & 63);
            }
        }
        for (bi, bb) in f.blocks.iter().enumerate() {
            let mut bits = std::mem::take(&mut out_bits[bi]);
            for w in 0..words {
                bits[w] &= exit_mask[w];
            }
            res.bid_to_out.insert(bb.id, bits);
        }
        res
    }

    pub(crate) fn is_live_at(&self, bid: taut_mir::BlockId, name: &str) -> bool {
        let Some(&idx) = self.name_to_idx.get(name) else {
            return false;
        };
        let Some(bits) = self.bid_to_out.get(&bid) else {
            return true;
        };
        let w = idx >> 6;
        bits.get(w).is_some_and(|&word| (word & (1u64 << (idx & 63))) != 0)
    }

    pub(crate) fn is_empty_at(&self, bid: taut_mir::BlockId) -> bool {
        self.bid_to_out
            .get(&bid)
            .is_none_or(|bits| bits.iter().all(|&w| w == 0))
    }

    pub(crate) fn overwrite_may_be_live(&self, bid: taut_mir::BlockId, ii: usize) -> bool {
        self.live_overwrite_stores.contains(&(bid, ii))
    }
}

/// Emits a drop call for a managed slot (`CowContainer` -> `@kova_taut_rc_dec`; `OwnedRecord` ->
/// `@__kova_drop_rec_<Rec>(old_s, keep_reg)`), registering the needed helper in
/// `needed_rec_drop_helpers`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_drop_managed_slot(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    sreg: &str,
    kind: &MirOwnKind,
    keep_reg: Option<&str>,
) {
    match kind {
        MirOwnKind::CowContainer => {
            extern_decls.insert(
                "kova_taut_rc_dec".to_string(),
                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
            );
            let old_s = next_tmp("olds");
            let _ = writeln!(
                body_out,
                "    {} = load.ptr<as0> {}, align 8\n    call.void @kova_taut_rc_dec({})",
                old_s, sreg, old_s
            );
        }
        MirOwnKind::OwnedRecord(rec_name) => {
            let Some(desc) = record_drop_graph.descriptors.get(rec_name) else {
                return;
            };
            needed_rec_drop_helpers.insert(rec_name.clone());
            let old_s = next_tmp("oldr");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", old_s, sreg);
            let kreg = if let Some(kr) = keep_reg {
                kr.to_string()
            } else {
                *used_bcast = true;
                let z = next_tmp("znp");
                let np = next_tmp("np");
                let _ = writeln!(
                    body_out,
                    "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8",
                    z, z, np
                );
                np
            };
            let zflag = next_tmp("dch");
            let _ = writeln!(
                body_out,
                "    {} = const.i64 0\n    call.void @{}({}, {}, {})",
                zflag, desc.helper_name, old_s, kreg, zflag
            );
        }
    }
}
