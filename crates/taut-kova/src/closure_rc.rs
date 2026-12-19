//! Perceus RC & Custom-Drop Lifecycle for Closures (`TAG_CLOSURE = 11` / custom tags)
//! and Mutable Capture Cells (`TAG_CELL = 24` / custom tags) (`DEF-175` P1-2).
//!
//! Ordinary `TautObj*` captures at slots `1..62` use `TautObj.rc_mask` directly (zero
//! registration overhead). Captures requiring Kova `@__kova_drop_*` helpers (`List[BoxedRec]`,
//! `Channel[Managed]`, boxed `Record`/`Tuple`/`Enum`, flat-shell records/enums) OR `TautObj*`
//! captures at slots `>= 63` allocate with a deterministic custom tag `>= 50_000` and register
//! a pure-KIR destructor `@__kova_drop_{clo,cell}_<id>(i64) -> (i64)` via `taut_rc_register_drop`,
//! so generic `taut_rc_dec` anywhere (including indirect calls, `List[fn(...)]`, `Cell`, and
//! `thread_spawn`) drops every captured element cleanly with `live=0`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

use super::drop_ir::{
    CHAN_DROP_KEY_PREFIX, COW_ELEM_DROP_KEY, FLAT_SHELL_DROP_KEY, LIST_DROP_KEY_PREFIX,
    RecordDropGraph, canonical_tuple_drop_key,
};
use super::prep::KovaProgramMeta;
use super::rc_cleanup::{ENUM_DROP_KEY_PREFIX, EnumPayloadDropKind};
use super::rec_rc::RecRcPlan;
use super::record_cow::{emit_cow_rc_inc, emit_rec_rc_inc};
use super::types::{KirScalar, LayoutTables, coerce_reg, extract_generic_arg, reg_name};
use super::validate::{MvsCowInfo, is_cow_rc_ty};

const CUSTOM_TAUT_OBJ_TAG_BASE: i64 = 50_000;

/// Collect every `MirVal` (transitively back through `LoadLocal`/`StoreLocal`) captured into a
/// heap closure (`__make_closure`) or mutable capture cell (`__cell_new`/`__cell_set`).
/// Records flowing into closures/cells MUST NOT be stack-promoted (`agg_slots` with `hdr = -2`),
/// since `@kova_taut_rec_rc_inc` is a no-op on `-2` and escaping closures would stack-UAF!
pub(crate) fn compute_closure_or_cell_captured_vals(f: &MirFunction) -> BTreeSet<MirVal> {
    let mut vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut locals: BTreeSet<String> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::Call { callee, args, .. } = inst {
                if callee == "__make_closure" && args.len() > 2 {
                    vals.extend(args[2..].iter().copied());
                } else if callee == "__cell_new" && !args.is_empty() {
                    vals.insert(args[0]);
                } else if callee == "__cell_set" && args.len() == 2 {
                    vals.insert(args[1]);
                } else if callee == "rc_freeze_immortal" && !args.is_empty() {
                    vals.insert(args[0]);
                }
            }
        }
    }
    if vals.is_empty() {
        return vals;
    }
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } if vals.contains(dst) => {
                        if locals.insert(name.clone()) {
                            changed = true;
                        }
                    }
                    MirInst::StoreLocal { name, val } if locals.contains(name) => {
                        if vals.insert(*val) {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    vals
}

/// How a single captured closure slot or `Cell[T]` payload must be destroyed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CapturedDropAction {
    /// Non-managed scalar / primitive / raw pointer.
    None,
    /// Self-contained `TautObj*` (`Text`, `Bytes`, `List[Scalar/Text/Bytes/FlatPod]`,
    /// `Closure`, `Cell`, etc.) destroyed via `taut_rc_dec` / `rc_mask`.
    StandardTautObj,
    /// Kova-managed container/aggregate requiring a generated 1-arg void `@__kova_drop_*` helper:
    /// `(needed_root_key, helper_fn_name, is_cow_taut_obj)`.
    CustomHelper(String, String, bool),
}

/// Returns `true` iff any function in the module invokes a thread/task spawning primitive,
/// requiring cross-thread shared-RC promotion / freezing on closures that may cross threads
/// (`DEF-175` R3 P1-2).
fn module_uses_concurrency(funcs: &[&MirFunction]) -> bool {
    let is_spawn_name = |name: &str| -> bool {
        let base = name.split("__mono__").next().unwrap_or(name);
        let base = base.rsplit("__").next().unwrap_or(base);
        let base = base.rsplit('.').next().unwrap_or(base);
        matches!(
            base,
            "thread_spawn"
                | "taut_thread_spawn"
                | "thread_start"
                | "blocking_spawn"
                | "taut_blocking_spawn_closure"
                | "sched_spawn"
                | "taut_sched_spawn"
                | "spawn"
                | "spawn_blocking"
                | "spawn_detached"
        )
    };
    funcs.iter().any(|f| {
        f.blocks.iter().any(|bb| {
            bb.insts.iter().any(|inst| match inst {
                MirInst::Call { callee, .. } => is_spawn_name(callee),
                MirInst::MethodCall { method, .. } => is_spawn_name(method),
                _ => false,
            })
        })
    })
}

/// Fail-closed intra-procedural escape check for a closure value `clo_dst`: returns `false` ONLY
/// when `clo_dst` is strictly invoked synchronously (`__call_closure` arg 0) or passed to a
/// verified lexical `std/ffi/ffi.taut` scoped view, and never escapes to any other call, return,
/// or container/memory store (so it cannot reach `thread_spawn` / `blocking_spawn`).
fn closure_val_may_cross_thread(
    f: &MirFunction,
    clo_dst: MirVal,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    let mut vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut locals: BTreeSet<String> = BTreeSet::new();
    vals.insert(clo_dst);
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::StoreLocal { name, val } if vals.contains(val) => {
                        if locals.insert(name.clone()) {
                            changed = true;
                        }
                    }
                    MirInst::LoadLocal { dst, name, .. } if locals.contains(name) => {
                        if vals.insert(*dst) {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                        for (a, bp) in args.iter().zip(tbb.params.iter()) {
                            if vals.contains(a) && vals.insert(bp.val) {
                                changed = true;
                            }
                        }
                    }
                }
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                        if let Some(tbb) = f.blocks.iter().find(|b| b.id == tgt) {
                            for (a, bp) in a_list.iter().zip(tbb.params.iter()) {
                                if vals.contains(a) && vals.insert(bp.val) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { .. } | MirInst::LoadLocal { .. } => {}
                MirInst::Call { callee, args, .. } => {
                    for (ai, a) in args.iter().enumerate() {
                        if !vals.contains(a) {
                            continue;
                        }
                        let sync_safe = (callee == "__call_closure" && ai == 0)
                            || meta.is_some_and(|m| m.std_ffi_scoped_view_fns.contains(callee));
                        if !sync_safe {
                            return true;
                        }
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    if vals.contains(receiver) || args.iter().any(|a| vals.contains(a)) {
                        return true;
                    }
                }
                MirInst::FieldStore { val, .. }
                | MirInst::StoreIndex { val, .. }
                | MirInst::MemStore { val, .. } => {
                    if vals.contains(val) {
                        return true;
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    if fields.iter().any(|(_, fv)| vals.contains(fv)) {
                        return true;
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    if fields.iter().any(|fv| vals.contains(fv)) {
                        return true;
                    }
                }
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    if elems.iter().any(|ev| vals.contains(ev)) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        if let MirTerminator::Return(Some(rv)) = &bb.term
            && vals.contains(rv)
        {
            return true;
        }
    }
    false
}

pub(crate) fn detect_module_uses_concurrency(funcs: &[&MirFunction]) -> bool {
    module_uses_concurrency(funcs)
}

/// Deduplicated registry of module-level `@__kova_drop_{clo,cell}_<id>` destructors registered
/// with `taut_rc_register_drop(tag, fn_ptr, 0)`.
#[derive(Debug, Default)]
pub(crate) struct CustomTautObjDropRegistry {
    /// `(is_cell, [(field_slot, helper_fn_name)]) -> (custom_tag, destructor_sym)`
    entries: BTreeMap<(bool, Vec<(usize, String)>), (i64, String)>,
    ordered: Vec<(bool, Vec<(usize, String)>, i64, String)>,
    pub(crate) module_uses_concurrency: bool,
    content_addressed: bool,
}

impl CustomTautObjDropRegistry {
    pub(crate) fn new(funcs: &[&MirFunction]) -> Self {
        Self {
            module_uses_concurrency: module_uses_concurrency(funcs),
            content_addressed: false,
            ..Self::default()
        }
    }

    pub(crate) fn new_content_addressed(uses_concurrency: bool) -> Self {
        Self {
            module_uses_concurrency: uses_concurrency,
            content_addressed: true,
            ..Self::default()
        }
    }

    pub(crate) fn register_cell(&mut self, helper_fn_name: String) -> (i64, String) {
        self.register_impl(true, vec![(0, helper_fn_name)])
    }

    pub(crate) fn register_closure(&mut self, slot_helpers: Vec<(usize, String)>) -> (i64, String) {
        self.register_impl(false, slot_helpers)
    }

    fn register_impl(
        &mut self,
        is_cell: bool,
        slot_helpers: Vec<(usize, String)>,
    ) -> (i64, String) {
        let key = (is_cell, slot_helpers);
        if let Some(existing) = self.entries.get(&key) {
            return existing.clone();
        }
        let (tag, sym) = if self.content_addressed {
            use sha2::{Digest, Sha256};
            let mut h = Sha256::new();
            h.update(if is_cell { &b"cell\0"[..] } else { &b"clo\0"[..] });
            for (slot, helper) in &key.1 {
                h.update((*slot as u64).to_le_bytes());
                h.update(helper.as_bytes());
                h.update(b"\0");
            }
            let dig = h.finalize();
            let raw = u64::from_le_bytes([
                dig[0], dig[1], dig[2], dig[3], dig[4], dig[5], dig[6], dig[7],
            ]);
            let tag = CUSTOM_TAUT_OBJ_TAG_BASE + ((raw & 0x0000_FFFF_FFFF_FFFF) as i64);
            let hex: String = dig.iter().take(6).map(|b| format!("{:02x}", b)).collect();
            let sym = if is_cell {
                format!("__kova_drop_cell_{}", hex)
            } else {
                format!("__kova_drop_clo_{}", hex)
            };
            (tag, sym)
        } else {
            let id = self.ordered.len();
            let tag = CUSTOM_TAUT_OBJ_TAG_BASE + id as i64;
            let sym = if is_cell {
                format!("__kova_drop_cell_{}", id)
            } else {
                format!("__kova_drop_clo_{}", id)
            };
            (tag, sym)
        };
        self.ordered.push((key.0, key.1.clone(), tag, sym.clone()));
        self.entries.insert(key, (tag, sym.clone()));
        (tag, sym)
    }

    pub(crate) fn emit_definitions(
        &self,
        extern_decls: &mut BTreeMap<String, String>,
        out: &mut String,
    ) {
        for (_, slot_helpers, _, sym) in &self.ordered {
            let _ = writeln!(out, "\nfn @{}(i64) -> (i64) cc(c) {{", sym);
            out.push_str(
                "entry(i64 %raw):\n\
                 \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                 \x20   store %b, %raw, align 8\n\
                 \x20   %p = load.ptr<as0> %b, align 8\n",
            );
            for (di, (slot, helper)) in slot_helpers.iter().enumerate() {
                if helper == "kova_taut_rc_dec" {
                    extern_decls.insert(
                        "kova_taut_rc_dec".to_string(),
                        "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                    );
                }
                let off_bytes = 40 + slot * 8;
                let _ = writeln!(
                    out,
                    "    %o_{di} = const.i64 {off_bytes}\n\
                     \x20   %fp_{di} = ptr_add.ptr<as0> %p, %o_{di}\n\
                     \x20   %fv_{di} = load.ptr<as0> %fp_{di}, align 8\n\
                     \x20   call.void @{helper}(%fv_{di})"
                );
            }
            out.push_str("    %z = const.i64 0\n    ret %z\n}\n");
        }
    }
}

/// Resolve the child freeze key for a `List[elem_key]` element (handling COW `TautObj`, `Channel`,
/// nested `List[...]`, boxed `Enum`, boxed `Record`, and `FlatShell` without misclassifying
/// `TautObj*` elements as boxed records!).
fn freeze_work_key_for_list_elem(graph: &RecordDropGraph, ek: &str) -> String {
    if ek == COW_ELEM_DROP_KEY
        || ek.starts_with(CHAN_DROP_KEY_PREFIX)
        || ek.starts_with(LIST_DROP_KEY_PREFIX)
        || graph.enum_descriptors.contains_key(ek)
    {
        ek.to_string()
    } else if let Some(dk) = graph.elem_drop_descriptor_key(ek) {
        dk.to_string()
    } else {
        FLAT_SHELL_DROP_KEY.to_string()
    }
}

/// Unified transitive immortal-freeze / thread-share helper emitter for `Record`, `Tuple`,
/// `List[...]`, `Enum`, `Channel[...]`, `Cow`, and `FlatShell` (used by `static_globals` and
/// cross-thread closure capture freezing `DEF-175` R3 P1-2).
pub(crate) fn emit_needed_freeze_helpers(
    graph: &RecordDropGraph,
    roots: &BTreeSet<String>,
    extern_decls: &mut BTreeMap<String, String>,
    out: &mut String,
) {
    if roots.is_empty() {
        return;
    }
    let mut needed_rec: BTreeSet<String> = BTreeSet::new();
    let mut needed_list: BTreeSet<String> = BTreeSet::new();
    let mut needed_enum: BTreeSet<String> = BTreeSet::new();
    let mut need_flat_shell = false;
    let mut need_chan_shared = false;
    let mut need_cow_freeze_fn = false;
    let mut work: Vec<String> = roots.iter().cloned().collect();
    while let Some(k) = work.pop() {
        if k == FLAT_SHELL_DROP_KEY {
            need_flat_shell = true;
            continue;
        }
        if k == COW_ELEM_DROP_KEY {
            need_cow_freeze_fn = true;
            continue;
        }
        if k.starts_with(CHAN_DROP_KEY_PREFIX) {
            need_chan_shared = true;
            continue;
        }
        if let Some(ek) = k.strip_prefix(LIST_DROP_KEY_PREFIX) {
            if needed_list.insert(ek.to_string()) {
                work.push(freeze_work_key_for_list_elem(graph, ek));
            }
            continue;
        }
        if k.starts_with(ENUM_DROP_KEY_PREFIX) {
            if needed_enum.insert(k.clone())
                && let Some(desc) = graph.enum_descriptors.get(&k)
            {
                for (_, drops) in &desc.variant_arms {
                    for (_, kind) in drops {
                        match kind {
                            EnumPayloadDropKind::Cow => {}
                            EnumPayloadDropKind::Chan(_) => need_chan_shared = true,
                            EnumPayloadDropKind::ListRec(ek) => {
                                work.push(RecordDropGraph::list_drop_root_key(ek));
                            }
                            EnumPayloadDropKind::Rec(rk) => work.push(rk.clone()),
                            EnumPayloadDropKind::Enum(cek) => work.push(cek.clone()),
                        }
                    }
                }
            }
            continue;
        }
        if !needed_rec.insert(k.clone()) {
            continue;
        }
        if let Some(desc) = graph.descriptors.get(&k) {
            for (_, ek) in &desc.list_rec_slots {
                work.push(RecordDropGraph::list_drop_root_key(ek));
            }
            if !desc.chan_slots.is_empty() {
                need_chan_shared = true;
            }
            for (_, child) in &desc.nested_rec_slots {
                work.push(child.clone());
            }
            for (_, ek) in &desc.enum_slots {
                work.push(ek.clone());
            }
        } else {
            need_flat_shell = true;
        }
    }

    let mut need_rc_freeze = false;
    let mut need_rc_mark_shared = false;

    if need_chan_shared {
        need_rc_mark_shared = true;
        out.push_str(
            "\nfn @__kova_freeze_chan_shared(ptr<as0>) -> () cc(c) {\n\
             entry(ptr<as0> %p):\n\
             \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             \x20   store %b, %p, align 8\n\
             \x20   %pi = load.i64 %b, align 8\n\
             \x20   call.void @taut_rc_mark_shared(%pi)\n\
             \x20   ret\n\
             }\n",
        );
    }
    if need_cow_freeze_fn {
        need_rc_freeze = true;
        out.push_str(
            "\nfn @__kova_freeze_cow_immortal(ptr<as0>) -> () cc(c) {\n\
             entry(ptr<as0> %p):\n\
             \x20   %f = call.ptr<as0> @kova_taut_rc_freeze_immortal(%p)\n\
             \x20   ret\n\
             }\n",
        );
    }
    if need_flat_shell {
        out.push_str(
            "\nfn @__kova_freeze_flat_shell(ptr<as0>) -> () cc(c) {\n\
             entry(ptr<as0> %p):\n\
             \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             \x20   store %b, %p, align 8\n\
             \x20   %pi = load.i64 %b, align 8\n\
             \x20   %z = const.i64 0\n\
             \x20   %isn = icmp.eq.i1 %pi, %z\n\
             \x20   br %isn, done(), chk_hdr()\n\
             chk_hdr():\n\
             \x20   %m8 = const.i64 -8\n\
             \x20   %hp = ptr_add.ptr<as0> %p, %m8\n\
             \x20   %hdr = load.i64 %hp, align 8\n\
             \x20   %cm4 = const.i64 -4\n\
             \x20   %alr = icmp.eq.i1 %hdr, %cm4\n\
             \x20   %is0 = icmp.eq.i1 %hdr, %z\n\
             \x20   %skip = or.i1 %alr, %is0\n\
             \x20   br %skip, done(), set_imm()\n\
             set_imm():\n\
             \x20   store %hp, %cm4, align 8\n\
             \x20   jmp done()\n\
             done():\n\
             \x20   ret\n\
             }\n",
        );
    }
    for k in &needed_rec {
        let Some(desc) = graph.descriptors.get(k) else {
            continue;
        };
        let fhelper = RecordDropGraph::freeze_helper_name_for_key(k);
        let _ = writeln!(
            out,
            "\nfn @{fhelper}(ptr<as0>) -> () cc(c) {{\n\
             entry(ptr<as0> %p):\n\
             \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             \x20   store %b, %p, align 8\n\
             \x20   %pi = load.i64 %b, align 8\n\
             \x20   %z = const.i64 0\n\
             \x20   %isn = icmp.eq.i1 %pi, %z\n\
             \x20   br %isn, done(), chk_hdr()\n\
             chk_hdr():\n\
             \x20   %m8 = const.i64 -8\n\
             \x20   %hp = ptr_add.ptr<as0> %p, %m8\n\
             \x20   %hdr = load.i64 %hp, align 8\n\
             \x20   %cm4 = const.i64 -4\n\
             \x20   %alr = icmp.eq.i1 %hdr, %cm4\n\
             \x20   %is0 = icmp.eq.i1 %hdr, %z\n\
             \x20   %skip = or.i1 %alr, %is0\n\
             \x20   br %skip, done(), do_freeze()\n\
             do_freeze():\n\
             \x20   store %hp, %cm4, align 8"
        );
        for (ci, &slot) in desc.cow_slots.iter().enumerate() {
            need_rc_freeze = true;
            let off = slot * 8;
            let _ = writeln!(
                out,
                "    %co{ci} = const.i64 {off}\n    %cp{ci} = ptr_add.ptr<as0> %p, %co{ci}\n    %cv{ci} = load.ptr<as0> %cp{ci}, align 8\n    %cf{ci} = call.ptr<as0> @kova_taut_rc_freeze_immortal(%cv{ci})"
            );
        }
        for (li, (slot, ek)) in desc.list_rec_slots.iter().enumerate() {
            let lfh = RecordDropGraph::freeze_helper_name_for_key(
                &RecordDropGraph::list_drop_root_key(ek),
            );
            let off = slot * 8;
            let _ = writeln!(
                out,
                "    %lo{li} = const.i64 {off}\n    %lp{li} = ptr_add.ptr<as0> %p, %lo{li}\n    %lv{li} = load.ptr<as0> %lp{li}, align 8\n    call.void @{lfh}(%lv{li})"
            );
        }
        for (chi, (slot, _)) in desc.chan_slots.iter().enumerate() {
            let off = slot * 8;
            let _ = writeln!(
                out,
                "    %ho{chi} = const.i64 {off}\n    %hp{chi} = ptr_add.ptr<as0> %p, %ho{chi}\n    %hv{chi} = load.ptr<as0> %hp{chi}, align 8\n    call.void @__kova_freeze_chan_shared(%hv{chi})"
            );
        }
        for (ni, (slot, child_k)) in desc.nested_rec_slots.iter().enumerate() {
            let cfh = if graph.descriptors.contains_key(child_k) {
                RecordDropGraph::freeze_helper_name_for_key(child_k)
            } else {
                "__kova_freeze_flat_shell".to_string()
            };
            let off = slot * 8;
            let _ = writeln!(
                out,
                "    %no{ni} = const.i64 {off}\n    %np{ni} = ptr_add.ptr<as0> %p, %no{ni}\n    %nv{ni} = load.ptr<as0> %np{ni}, align 8\n    call.void @{cfh}(%nv{ni})"
            );
        }
        for (ei, (slot, ek)) in desc.enum_slots.iter().enumerate() {
            let efh = RecordDropGraph::freeze_helper_name_for_key(ek);
            let off = slot * 8;
            let _ = writeln!(
                out,
                "    %eo{ei} = const.i64 {off}\n    %ep{ei} = ptr_add.ptr<as0> %p, %eo{ei}\n    %ev{ei} = load.ptr<as0> %ep{ei}, align 8\n    call.void @{efh}(%ev{ei})"
            );
        }
        out.push_str("    jmp done()\ndone():\n    ret\n}\n");
    }
    for ekey in &needed_enum {
        let sym = RecordDropGraph::freeze_helper_name_for_key(ekey);
        let _ = writeln!(
            out,
            "\nfn @{sym}(ptr<as0>) -> () cc(c) {{\n\
             entry(ptr<as0> %p):\n\
             \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             \x20   store %b, %p, align 8\n\
             \x20   %pi = load.i64 %b, align 8\n\
             \x20   %z = const.i64 0\n\
             \x20   %isn = icmp.eq.i1 %pi, %z\n\
             \x20   br %isn, done(), chk_hdr()\n\
             chk_hdr():\n\
             \x20   %m8 = const.i64 -8\n\
             \x20   %hp = ptr_add.ptr<as0> %p, %m8\n\
             \x20   %hdr = load.i64 %hp, align 8\n\
             \x20   %cm4 = const.i64 -4\n\
             \x20   %alr = icmp.eq.i1 %hdr, %cm4\n\
             \x20   %is0 = icmp.eq.i1 %hdr, %z\n\
             \x20   %skip = or.i1 %alr, %is0\n\
             \x20   br %skip, done(), do_freeze()\n\
             do_freeze():\n\
             \x20   store %hp, %cm4, align 8"
        );
        if let Some(desc) = graph.enum_descriptors.get(ekey)
            && !desc.variant_arms.is_empty()
        {
            out.push_str("    %tag = load.i64 %p, align 8\n");
            for (ai, (vtag, drops)) in desc.variant_arms.iter().enumerate() {
                let hit_lbl = format!("arm_hit_{ai}");
                let next_lbl = if ai + 1 == desc.variant_arms.len() {
                    "done".to_string()
                } else {
                    format!("arm_chk_{}", ai + 1)
                };
                if ai > 0 {
                    let _ = writeln!(out, "arm_chk_{ai}():");
                }
                let _ = writeln!(
                    out,
                    "    %wt_{ai} = const.i64 {vtag}\n    %eq_{ai} = icmp.eq.i1 %tag, %wt_{ai}\n    br %eq_{ai}, {hit_lbl}(), {next_lbl}()"
                );
                let _ = writeln!(out, "{hit_lbl}():");
                for (di, (fi, kind)) in drops.iter().enumerate() {
                    let off_bytes = (*fi + 1) * 8;
                    let _ = writeln!(
                        out,
                        "    %eo_{ai}_{di} = const.i64 {off_bytes}\n    %ep_{ai}_{di} = ptr_add.ptr<as0> %p, %eo_{ai}_{di}\n    %ev_{ai}_{di} = load.ptr<as0> %ep_{ai}_{di}, align 8"
                    );
                    match kind {
                        EnumPayloadDropKind::Cow => {
                            need_rc_freeze = true;
                            let _ = writeln!(
                                out,
                                "    %ef_{ai}_{di} = call.ptr<as0> @kova_taut_rc_freeze_immortal(%ev_{ai}_{di})"
                            );
                        }
                        EnumPayloadDropKind::Chan(_) => {
                            let _ = writeln!(
                                out,
                                "    call.void @__kova_freeze_chan_shared(%ev_{ai}_{di})"
                            );
                        }
                        EnumPayloadDropKind::ListRec(ek) => {
                            let lfh = RecordDropGraph::freeze_helper_name_for_key(
                                &RecordDropGraph::list_drop_root_key(ek),
                            );
                            let _ = writeln!(out, "    call.void @{lfh}(%ev_{ai}_{di})");
                        }
                        EnumPayloadDropKind::Rec(rk) => {
                            let rfh = RecordDropGraph::freeze_helper_name_for_key(rk);
                            let _ = writeln!(out, "    call.void @{rfh}(%ev_{ai}_{di})");
                        }
                        EnumPayloadDropKind::Enum(child_ek) => {
                            let cfh = RecordDropGraph::freeze_helper_name_for_key(child_ek);
                            let _ = writeln!(out, "    call.void @{cfh}(%ev_{ai}_{di})");
                        }
                    }
                }
                out.push_str("    jmp done()\n");
            }
        } else {
            out.push_str("    jmp done()\n");
        }
        out.push_str("done():\n    ret\n}\n");
    }
    for ek in &needed_list {
        need_rc_freeze = true;
        let lfh = RecordDropGraph::freeze_helper_name_for_key(
            &RecordDropGraph::list_drop_root_key(ek),
        );
        let child_key = freeze_work_key_for_list_elem(graph, ek);
        let efh = RecordDropGraph::freeze_helper_name_for_key(&child_key);
        let _ = writeln!(
            out,
            "\nfn @{lfh}(ptr<as0>) -> () cc(c) {{\n\
             entry(ptr<as0> %p):\n\
             \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             \x20   store %b, %p, align 8\n\
             \x20   %pi = load.i64 %b, align 8\n\
             \x20   %z = const.i64 0\n\
             \x20   %isn = icmp.eq.i1 %pi, %z\n\
             \x20   br %isn, done(), do_list()\n\
             do_list():\n\
             \x20   %fp = call.ptr<as0> @kova_taut_rc_freeze_immortal(%p)\n\
             \x20   %c8 = const.i64 8\n\
             \x20   %tp = ptr_add.ptr<as0> %p, %c8\n\
             \x20   %tag = load.i64 %tp, align 8\n\
             \x20   %c4 = const.i64 4\n\
             \x20   %is_l = icmp.eq.i1 %tag, %c4\n\
             \x20   br %is_l, loop_init(), done()\n\
             loop_init():\n\
             \x20   %c16 = const.i64 16\n\
             \x20   %lp = ptr_add.ptr<as0> %p, %c16\n\
             \x20   %ln = load.i64 %lp, align 8\n\
             \x20   %c40 = const.i64 40\n\
             \x20   %data = ptr_add.ptr<as0> %p, %c40\n\
             \x20   %c1 = const.i64 1\n\
             \x20   jmp loop_hdr(%z)\n\
             loop_hdr(i64 %i):\n\
             \x20   %lt = icmp.slt.i1 %i, %ln\n\
             \x20   br %lt, loop_body(), done()\n\
             loop_body():\n\
             \x20   %c3 = const.i64 3\n\
             \x20   %off = shl.i64 %i, %c3\n\
             \x20   %ep = ptr_add.ptr<as0> %data, %off\n\
             \x20   %ev = load.ptr<as0> %ep, align 8\n\
             \x20   call.void @{efh}(%ev)\n\
             \x20   %ni = add.nsw.i64 %i, %c1\n\
             \x20   jmp loop_hdr(%ni)\n\
             done():\n\
             \x20   ret\n\
             }}"
        );
    }
    if need_rc_freeze {
        extern_decls.insert(
            "kova_taut_rc_freeze_immortal".to_string(),
            "extern fn @kova_taut_rc_freeze_immortal(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
        );
    }
    if need_rc_mark_shared {
        extern_decls.insert(
            "taut_rc_mark_shared".to_string(),
            "extern fn @taut_rc_mark_shared(i64) -> () cc(c)".to_string(),
        );
    }
}

/// Classify how a value of `(scalar, ty_name)` captured in a closure or stored in a `Cell[T]`
/// should be dropped.
#[allow(clippy::too_many_arguments)]
pub(crate) fn classify_captured_drop_action(
    ty_scalar: KirScalar,
    ty_name: Option<&str>,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> CapturedDropAction {
    if !uses_taut_rt || ty_scalar != KirScalar::Ptr {
        return CapturedDropAction::None;
    }
    if is_cow_rc_ty(ty_name, flat_pod_enabled, meta) {
        if let Some(ek) = record_drop_graph.list_elem_rec_key(ty_name, flat_pod_enabled) {
            return CapturedDropAction::CustomHelper(
                RecordDropGraph::list_drop_root_key(&ek),
                RecordDropGraph::list_drop_helper_name(&ek),
                true,
            );
        }
        if let Some(ck) = record_drop_graph.chan_elem_drop_key(ty_name, flat_pod_enabled) {
            return CapturedDropAction::CustomHelper(
                RecordDropGraph::chan_drop_root_key(&ck),
                RecordDropGraph::chan_drop_helper_name(&ck),
                true,
            );
        }
        return CapturedDropAction::StandardTautObj;
    }
    if let Some(desc) = record_drop_graph.descriptor_for(ty_name) {
        return CapturedDropAction::CustomHelper(
            desc.canonical_name.clone(),
            desc.helper_name.clone(),
            false,
        );
    }
    if let Some(tkey) = ty_name.and_then(canonical_tuple_drop_key) {
        if let Some(desc) = record_drop_graph.descriptors.get(&tkey) {
            return CapturedDropAction::CustomHelper(tkey, desc.helper_name.clone(), false);
        }
        return CapturedDropAction::CustomHelper(
            FLAT_SHELL_DROP_KEY.to_string(),
            "__kova_drop_flat_shell".to_string(),
            false,
        );
    }
    if let Some(ekey) = record_drop_graph.enum_drop_key_for(ty_name)
        && let Some(edesc) = record_drop_graph.enum_descriptors.get(&ekey)
    {
        return CapturedDropAction::CustomHelper(ekey, edesc.helper_name.clone(), false);
    }
    if record_drop_graph.is_flat_shell_record(ty_name)
        || record_drop_graph.is_flat_shell_boxed_enum(ty_name)
    {
        return CapturedDropAction::CustomHelper(
            FLAT_SHELL_DROP_KEY.to_string(),
            "__kova_drop_flat_shell".to_string(),
            false,
        );
    }
    CapturedDropAction::None
}

/// Emit `__make_closure` with full Perceus RC + custom-drop support for `List[BoxedRec]`,
/// `Channel[Managed]`, boxed `Record`/`Tuple`/`Enum`, and `>= 63` captures.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_make_closure(
    f: &MirFunction,
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    needed_rec_freeze_helpers: &mut BTreeSet<String>,
    custom_taut_drops: &mut CustomTautObjDropRegistry,
    record_drop_graph: &RecordDropGraph,
    rec_rc: &RecRcPlan,
    layouts: &LayoutTables,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    dst: MirVal,
    kir_sym: &str,
    caps: &[MirVal],
) {
    let mut clo_rc_mask: u64 = 0;
    let mut custom_slot_helpers: Vec<(usize, String)> = Vec::new();
    let mut cap_actions: Vec<CapturedDropAction> = Vec::with_capacity(caps.len());
    let mut cell_custom_roots: Vec<Option<String>> = Vec::with_capacity(caps.len());
    for (ki, cap) in caps.iter().enumerate() {
        let slot = ki + 1;
        let cty = emitted_tys.get(cap).copied().unwrap_or(KirScalar::I64);
        let ctn = val_ty_names.get(cap).map(String::as_str);
        let action = classify_captured_drop_action(
            cty,
            ctn,
            record_drop_graph,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        );
        let cell_inner_root = ctn
            .and_then(|t| extract_generic_arg(t, "Cell", 0))
            .and_then(|inner_tn| {
                match classify_captured_drop_action(
                    KirScalar::Ptr,
                    Some(&inner_tn),
                    record_drop_graph,
                    flat_pod_enabled,
                    meta,
                    uses_taut_rt,
                ) {
                    CapturedDropAction::CustomHelper(root_key, _, _) => Some(root_key),
                    _ => None,
                }
            });
        match &action {
            CapturedDropAction::None => {}
            CapturedDropAction::StandardTautObj => {
                if slot < 63 {
                    clo_rc_mask |= 1u64 << slot;
                } else {
                    custom_slot_helpers.push((slot, "kova_taut_rc_dec".to_string()));
                }
            }
            CapturedDropAction::CustomHelper(root_key, helper_name, _) => {
                needed_rec_drop_helpers.insert(root_key.clone());
                custom_slot_helpers.push((slot, helper_name.clone()));
            }
        }
        cap_actions.push(action);
        cell_custom_roots.push(cell_inner_root);
    }
    let has_custom_cell_cap = cell_custom_roots.iter().any(Option::is_some);
    let mt_share_custom_caps = uses_taut_rt
        && custom_taut_drops.module_uses_concurrency
        && (!custom_slot_helpers.is_empty() || has_custom_cell_cap)
        && closure_val_may_cross_thread(f, dst, meta);

    extern_decls.insert(
        "kova_taut_closure_set".to_string(),
        "extern fn @kova_taut_closure_set(ptr<as0>, i64, i64) -> () cc(c)".to_string(),
    );
    let nw = next_tmp("cnw");
    let clo = next_tmp("clo");
    let _ = writeln!(body_out, "    {} = const.i64 {}", nw, 1 + caps.len());
    if custom_slot_helpers.is_empty() {
        extern_decls.insert(
            "kova_taut_closure_alloc".to_string(),
            "extern fn @kova_taut_closure_alloc(i64) -> (ptr<as0>) cc(c)".to_string(),
        );
        let _ = writeln!(
            body_out,
            "    {} = call.ptr<as0> @kova_taut_closure_alloc({})",
            clo, nw
        );
    } else {
        let (ctag, drop_sym) = custom_taut_drops.register_closure(custom_slot_helpers);
        extern_decls.insert(
            "kova_taut_closure_alloc_tagged".to_string(),
            "extern fn @kova_taut_closure_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c)"
                .to_string(),
        );
        let tag_r = next_tmp("ctag");
        let dfp = next_tmp("cdfp");
        let _ = writeln!(body_out, "    {} = const.i64 {}", tag_r, ctag);
        let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", dfp, drop_sym);
        let dfp_i64 = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            dfp,
            KirScalar::Ptr,
            KirScalar::I64,
        );
        let _ = writeln!(
            body_out,
            "    {} = call.ptr<as0> @kova_taut_closure_alloc_tagged({}, {}, {})",
            clo, tag_r, nw, dfp_i64
        );
    }

    let fp = next_tmp("cfp");
    let z0 = next_tmp("cz0");
    let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", fp, kir_sym);
    let fp_i64 = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        fp,
        KirScalar::Ptr,
        KirScalar::I64,
    );
    let _ = writeln!(body_out, "    {} = const.i64 0", z0);
    let _ = writeln!(
        body_out,
        "    call.void @kova_taut_closure_set({}, {}, {})",
        clo, z0, fp_i64
    );

    for (ki, cap) in caps.iter().enumerate() {
        let ci_r = next_tmp("cidx");
        let cty = emitted_tys.get(cap).copied().unwrap_or(KirScalar::I64);
        let ctn = val_ty_names.get(cap).map(String::as_str);
        if uses_taut_rt
            && cty == KirScalar::Ptr
            && (val_live_local_copy.contains(cap) || mvs_cow.val_borrowed_extract.contains(cap))
        {
            emit_cow_rc_inc(
                body_out,
                extern_decls,
                &reg_name(*cap),
                ctn,
                flat_pod_enabled,
                meta,
            );
        }
        if cty == KirScalar::Ptr && !rec_rc.is_owned_move(cap) {
            emit_rec_rc_inc(
                body_out,
                extern_decls,
                &reg_name(*cap),
                ctn,
                layouts,
                unboxed_scalar_records,
                uses_taut_rt,
            );
        }
        let cv_i64 = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(*cap),
            cty,
            KirScalar::I64,
        );
        // R3/R4 P1-2: Promote captures NOT covered by `clo_rc_mask` (`slot >= 63` `StandardTautObj`,
        // `Channel[Managed]`, `List[BoxedRec]`, boxed `Record`/`Tuple`/`Enum`, and `Cell[CustomHelper]`
        // payloads whose `cell->rc_mask == 0`) to thread-safe RC / immortal freeze BEFORE publishing
        // into a closure that may cross threads!
        if mt_share_custom_caps {
            let slot = ki + 1;
            match &cap_actions[ki] {
                CapturedDropAction::StandardTautObj if slot >= 63 => {
                    extern_decls.insert(
                        "taut_rc_mark_shared".to_string(),
                        "extern fn @taut_rc_mark_shared(i64) -> () cc(c)".to_string(),
                    );
                    let _ = writeln!(body_out, "    call.void @taut_rc_mark_shared({})", cv_i64);
                }
                CapturedDropAction::CustomHelper(root_key, _, _) => {
                    if root_key.starts_with(CHAN_DROP_KEY_PREFIX) {
                        extern_decls.insert(
                            "taut_rc_mark_shared".to_string(),
                            "extern fn @taut_rc_mark_shared(i64) -> () cc(c)".to_string(),
                        );
                        let _ = writeln!(body_out, "    call.void @taut_rc_mark_shared({})", cv_i64);
                    } else {
                        needed_rec_freeze_helpers.insert(root_key.clone());
                        let fh = RecordDropGraph::freeze_helper_name_for_key(root_key);
                        let _ = writeln!(body_out, "    call.void @{}({})", fh, reg_name(*cap));
                    }
                }
                _ => {}
            }
            if let Some(inner_root) = &cell_custom_roots[ki] {
                let cap_ptr = coerce_reg(
                    body_out,
                    &mut |p| next_tmp(p),
                    used_bcast,
                    reg_name(*cap),
                    cty,
                    KirScalar::Ptr,
                );
                let c40 = next_tmp("cc40");
                let cfp = next_tmp("ccfp");
                let cfv = next_tmp("ccfv");
                let _ = writeln!(body_out, "    {} = const.i64 40", c40);
                let _ = writeln!(
                    body_out,
                    "    {} = ptr_add.ptr<as0> {}, {}",
                    cfp, cap_ptr, c40
                );
                let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cfv, cfp);
                if inner_root.starts_with(CHAN_DROP_KEY_PREFIX) {
                    let cfv_i64 = coerce_reg(
                        body_out,
                        &mut |p| next_tmp(p),
                        used_bcast,
                        cfv,
                        KirScalar::Ptr,
                        KirScalar::I64,
                    );
                    extern_decls.insert(
                        "taut_rc_mark_shared".to_string(),
                        "extern fn @taut_rc_mark_shared(i64) -> () cc(c)".to_string(),
                    );
                    let _ = writeln!(body_out, "    call.void @taut_rc_mark_shared({})", cfv_i64);
                } else {
                    needed_rec_freeze_helpers.insert(inner_root.clone());
                    let fh = RecordDropGraph::freeze_helper_name_for_key(inner_root);
                    let _ = writeln!(body_out, "    call.void @{}({})", fh, cfv);
                }
            }
        }
        let _ = writeln!(body_out, "    {} = const.i64 {}", ci_r, ki + 1);
        let _ = writeln!(
            body_out,
            "    call.void @kova_taut_closure_set({}, {}, {})",
            clo, ci_r, cv_i64
        );
    }

    if clo_rc_mask != 0 {
        let moff = next_tmp("cmo");
        let mptr = next_tmp("cmp");
        let mval = next_tmp("cmv");
        let _ = writeln!(body_out, "    {} = const.i64 32", moff);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", mptr, clo, moff);
        let _ = writeln!(body_out, "    {} = const.i64 {}", mval, clo_rc_mask as i64);
        let _ = writeln!(body_out, "    store {}, {}, align 8", mptr, mval);
    }
    let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(dst), clo);
    emitted_tys.insert(dst, KirScalar::Ptr);
}

/// Emit `__cell_new` with full Perceus RC + custom-drop support for `Cell[List[BoxedRec]]`,
/// `Cell[Channel[Managed]]`, and `Cell[BoxedRec/Tuple/Enum]`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_cell_new(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    custom_taut_drops: &mut CustomTautObjDropRegistry,
    record_drop_graph: &RecordDropGraph,
    rec_rc: &RecRcPlan,
    layouts: &LayoutTables,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    dst: MirVal,
    init_val: MirVal,
) {
    let vty = emitted_tys.get(&init_val).copied().unwrap_or(KirScalar::I64);
    let cell_inner_tn = val_ty_names
        .get(&dst)
        .and_then(|t| extract_generic_arg(t, "Cell", 0));
    let val_tn = val_ty_names.get(&init_val).map(String::as_str);
    let action_val = classify_captured_drop_action(
        vty,
        val_tn,
        record_drop_graph,
        flat_pod_enabled,
        meta,
        uses_taut_rt,
    );
    let action = match (&action_val, cell_inner_tn.as_deref()) {
        (CapturedDropAction::CustomHelper(..), _) => action_val,
        (_, Some(itn)) => {
            let act_inner = classify_captured_drop_action(
                vty,
                Some(itn),
                record_drop_graph,
                flat_pod_enabled,
                meta,
                uses_taut_rt,
            );
            if matches!(act_inner, CapturedDropAction::CustomHelper(..)) {
                act_inner
            } else {
                action_val
            }
        }
        _ => action_val,
    };
    let eff_tn = cell_inner_tn.as_deref().or(val_tn);

    if uses_taut_rt
        && vty == KirScalar::Ptr
        && (val_live_local_copy.contains(&init_val) || mvs_cow.val_borrowed_extract.contains(&init_val))
    {
        emit_cow_rc_inc(
            body_out,
            extern_decls,
            &reg_name(init_val),
            eff_tn,
            flat_pod_enabled,
            meta,
        );
    }
    if vty == KirScalar::Ptr && !rec_rc.is_owned_move(&init_val) {
        emit_rec_rc_inc(
            body_out,
            extern_decls,
            &reg_name(init_val),
            eff_tn,
            layouts,
            unboxed_scalar_records,
            uses_taut_rt,
        );
    }
    let stored = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(init_val),
        vty,
        KirScalar::I64,
    );
    let cell = next_tmp("cell");
    match action {
        CapturedDropAction::CustomHelper(root_key, helper_name, _) => {
            needed_rec_drop_helpers.insert(root_key);
            let (ctag, drop_sym) = custom_taut_drops.register_cell(helper_name);
            extern_decls.insert(
                "kova_taut_cell_alloc_tagged".to_string(),
                "extern fn @kova_taut_cell_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c)"
                    .to_string(),
            );
            let tag_r = next_tmp("ctag");
            let dfp = next_tmp("cdfp");
            let _ = writeln!(body_out, "    {} = const.i64 {}", tag_r, ctag);
            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", dfp, drop_sym);
            let dfp_i64 = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                dfp,
                KirScalar::Ptr,
                KirScalar::I64,
            );
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_cell_alloc_tagged({}, {}, {})",
                cell, tag_r, dfp_i64, stored
            );
        }
        CapturedDropAction::StandardTautObj | CapturedDropAction::None => {
            extern_decls.insert(
                "kova_taut_cell_alloc".to_string(),
                "extern fn @kova_taut_cell_alloc(i64, i64) -> (ptr<as0>) cc(c)".to_string(),
            );
            let rc_f = next_tmp("crc");
            let is_std = matches!(action, CapturedDropAction::StandardTautObj);
            let _ = writeln!(body_out, "    {} = const.i64 {}", rc_f, if is_std { 1 } else { 0 });
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_cell_alloc({}, {})",
                cell, rc_f, stored
            );
        }
    }
    let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(dst), cell);
    emitted_tys.insert(dst, KirScalar::Ptr);
}

/// Emit `__cell_set` with full Perceus RC + custom-drop old-value destruction.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_cell_set(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    needed_rec_freeze_helpers: &mut BTreeSet<String>,
    module_uses_concurrency: bool,
    record_drop_graph: &RecordDropGraph,
    rec_rc: &RecRcPlan,
    layouts: &LayoutTables,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    dst: MirVal,
    cell_val: MirVal,
    new_val: MirVal,
) {
    let cp = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(cell_val),
        emitted_tys.get(&cell_val).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    let vty = emitted_tys.get(&new_val).copied().unwrap_or(KirScalar::I64);
    let cell_inner_tn = val_ty_names
        .get(&cell_val)
        .and_then(|t| extract_generic_arg(t, "Cell", 0));
    let val_tn = val_ty_names.get(&new_val).map(String::as_str);
    let act_inner = cell_inner_tn.as_deref().map(|itn| {
        classify_captured_drop_action(
            vty,
            Some(itn),
            record_drop_graph,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        )
    });
    let action = match act_inner {
        Some(a @ CapturedDropAction::CustomHelper(..)) => a,
        _ => classify_captured_drop_action(
            vty,
            val_tn,
            record_drop_graph,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        ),
    };
    let eff_tn = cell_inner_tn.as_deref().or(val_tn);

    if uses_taut_rt
        && vty == KirScalar::Ptr
        && (val_live_local_copy.contains(&new_val) || mvs_cow.val_borrowed_extract.contains(&new_val))
    {
        emit_cow_rc_inc(
            body_out,
            extern_decls,
            &reg_name(new_val),
            eff_tn,
            flat_pod_enabled,
            meta,
        );
    }
    if vty == KirScalar::Ptr && !rec_rc.is_owned_move(&new_val) {
        emit_rec_rc_inc(
            body_out,
            extern_decls,
            &reg_name(new_val),
            eff_tn,
            layouts,
            unboxed_scalar_records,
            uses_taut_rt,
        );
    }
    let stored = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(new_val),
        vty,
        KirScalar::I64,
    );
    if let CapturedDropAction::CustomHelper(root_key, helper_name, _) = action {
        needed_rec_drop_helpers.insert(root_key.clone());
        if uses_taut_rt && module_uses_concurrency {
            if root_key.starts_with(CHAN_DROP_KEY_PREFIX) {
                extern_decls.insert(
                    "taut_rc_mark_shared".to_string(),
                    "extern fn @taut_rc_mark_shared(i64) -> () cc(c)".to_string(),
                );
                let _ = writeln!(body_out, "    call.void @taut_rc_mark_shared({})", stored);
            } else {
                let nv_ptr = coerce_reg(
                    body_out,
                    &mut |p| next_tmp(p),
                    used_bcast,
                    reg_name(new_val),
                    vty,
                    KirScalar::Ptr,
                );
                needed_rec_freeze_helpers.insert(root_key.clone());
                let fh = RecordDropGraph::freeze_helper_name_for_key(&root_key);
                let _ = writeln!(body_out, "    call.void @{}({})", fh, nv_ptr);
            }
        }
        let c40 = next_tmp("c40");
        let fp = next_tmp("cfp");
        let oldp = next_tmp("cold");
        let _ = writeln!(body_out, "    {} = const.i64 40", c40);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fp, cp, c40);
        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", oldp, fp);
        let _ = writeln!(body_out, "    store {}, {}, align 8", fp, stored);
        let _ = writeln!(body_out, "    call.void @{}({})", helper_name, oldp);
    } else {
        extern_decls.insert(
            "kova_taut_cell_set_val".to_string(),
            "extern fn @kova_taut_cell_set_val(ptr<as0>, i64) -> () cc(c)".to_string(),
        );
        let _ = writeln!(
            body_out,
            "    call.void @kova_taut_cell_set_val({}, {})",
            cp, stored
        );
    }
    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(dst));
    emitted_tys.insert(dst, KirScalar::I64);
}
