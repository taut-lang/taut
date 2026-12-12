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

/// Drop layout descriptor for a single heap record type with direct or transitive COW/record fields.
#[derive(Debug, Clone)]
pub(crate) struct RecordDropDescriptor {
    pub(crate) canonical_name: String,
    pub(crate) helper_name: String,
    /// Direct non-record `List`/`Bytes`/`Text` field slot indices dropped via `@kova_taut_rc_dec`.
    pub(crate) cow_slots: Vec<usize>,
    /// Direct `List[ElemRec]` field `(slot_idx, elem_canonical_name)` dropped via `@__kova_drop_list_<ElemRec>`.
    pub(crate) list_rec_slots: Vec<(usize, String)>,
    /// Direct nested heap-record field `(slot_idx, child_descriptor_key)` dropped recursively.
    pub(crate) nested_rec_slots: Vec<(usize, String)>,
}

pub(crate) const FLAT_SHELL_DROP_KEY: &str = "__kova_flat_shell";
pub(crate) const LIST_DROP_KEY_PREFIX: &str = "__list__";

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

        // 1. Collect direct COW slots, `List[BoxedRec]` slots, and nested heap-record slots.
        let mut direct_cow: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut direct_list_rec: BTreeMap<String, Vec<(usize, String)>> = BTreeMap::new();
        let mut raw_nested: BTreeMap<String, Vec<(usize, String)>> = BTreeMap::new();
        let resolve_heap_rec_key = |ty_s: &str| -> Option<String> {
            let t = ty_s.trim();
            if !layouts.is_known_heap_record(Some(t), unboxed_scalar_records) {
                return None;
            }
            if m.record_fields.contains_key(t) {
                Some(t.to_string())
            } else {
                let base = strip_type_generics(t);
                m.record_fields.contains_key(&base).then_some(base)
            }
        };
        for (rname, fields) in &m.record_fields {
            if !layouts.is_known_heap_record(Some(rname.as_str()), unboxed_scalar_records) {
                continue;
            }
            let mut cows = Vec::new();
            let mut list_recs = Vec::new();
            let mut nested = Vec::new();
            for (slot, (_, fty)) in fields.iter().enumerate() {
                let fty_s = fty.trim();
                if is_cow_rc_ty(Some(fty_s), flat_pod_enabled, Some(m)) {
                    let list_elem_rec = extract_generic_arg(fty_s, "List", 0).and_then(|elem| {
                        let e = elem.trim();
                        let eb = strip_type_generics(e);
                        if flat_pod_enabled.contains(e) || flat_pod_enabled.contains(&eb) {
                            return None;
                        }
                        resolve_heap_rec_key(e)
                    });
                    if let Some(ek) = list_elem_rec {
                        list_recs.push((slot, ek));
                    } else {
                        cows.push(slot);
                    }
                } else if let Some(ck) = resolve_heap_rec_key(fty_s) {
                    nested.push((slot, ck));
                }
            }
            direct_cow.insert(rname.clone(), cows);
            direct_list_rec.insert(rname.clone(), list_recs);
            raw_nested.insert(rname.clone(), nested);
        }

        // 2. Every heap record with ANY COW field, `List[Rec]` field, OR nested heap-record field
        //    gets its own recursive `@__kova_drop_rec_<R>` descriptor (so pure nested records like
        //    `ValType -> RefType -> HeapType` recursively free all owned child shells!).
        let mut needs_drop: BTreeSet<String> = BTreeSet::new();
        for rname in direct_cow.keys() {
            let has_cow = direct_cow.get(rname).is_some_and(|v| !v.is_empty());
            let has_lrec = direct_list_rec.get(rname).is_some_and(|v| !v.is_empty());
            let has_nested = raw_nested.get(rname).is_some_and(|v| !v.is_empty());
            if has_cow || has_lrec || has_nested {
                needs_drop.insert(rname.clone());
            }
        }

        // 3. Build descriptors for every composite droppable record (mapping leaf child records
        //    to `FLAT_SHELL_DROP_KEY` so `@__kova_drop_flat_shell` frees them cleanly).
        for rname in &needs_drop {
            let cows = direct_cow.get(rname).cloned().unwrap_or_default();
            let lrecs = direct_list_rec.get(rname).cloned().unwrap_or_default();
            let nested: Vec<(usize, String)> = raw_nested
                .get(rname)
                .map(|v| {
                    v.iter()
                        .map(|(slot, c)| {
                            let target = if needs_drop.contains(c) {
                                c.clone()
                            } else {
                                FLAT_SHELL_DROP_KEY.to_string()
                            };
                            (*slot, target)
                        })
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
                    list_rec_slots: lrecs,
                    nested_rec_slots: nested,
                },
            );
        }
        // 4. Register every 0-COW / 0-nested leaf heap record into `flat_shell_records` and provide
        //    a single shared `@__kova_drop_flat_shell` helper.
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
                list_rec_slots: Vec::new(),
                nested_rec_slots: Vec::new(),
            },
        );
        graph
    }

    pub(crate) fn list_drop_helper_name(elem_key: &str) -> String {
        format!("__kova_drop_list_{}", sanitize_drop_ident(elem_key))
    }

    pub(crate) fn list_drop_root_key(elem_key: &str) -> String {
        format!("{}{}", LIST_DROP_KEY_PREFIX, elem_key)
    }

    /// If `list_tn` is `List[ElemRec]` where `ElemRec` is a boxed heap record (not flat-POD),
    /// returns `Some(canonical_elem_key)` whose drop helper is `@__kova_drop_list_<ElemRec>`.
    pub(crate) fn list_elem_rec_key(
        &self,
        list_tn: Option<&str>,
        flat_pod_enabled: &BTreeSet<String>,
    ) -> Option<String> {
        let tn = list_tn?.trim();
        let elem = extract_generic_arg(tn, "List", 0)?;
        let e = elem.trim();
        let base = strip_type_generics(e);
        if flat_pod_enabled.contains(e) || flat_pod_enabled.contains(&base) {
            return None;
        }
        if self.descriptors.contains_key(e) || self.flat_shell_records.contains(e) {
            Some(e.to_string())
        } else if self.descriptors.contains_key(&base) || self.flat_shell_records.contains(&base) {
            Some(base)
        } else {
            None
        }
    }

    /// Returns the descriptor key (`canonical_name` or `FLAT_SHELL_DROP_KEY`) for a boxed record key.
    pub(crate) fn elem_drop_descriptor_key<'a>(&self, elem_key: &'a str) -> Option<&'a str> {
        if self.descriptors.contains_key(elem_key) {
            Some(elem_key)
        } else if self.flat_shell_records.contains(elem_key) {
            Some(FLAT_SHELL_DROP_KEY)
        } else {
            None
        }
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
        let mut closed_recs: BTreeSet<String> = BTreeSet::new();
        let mut closed_lists: BTreeSet<String> = BTreeSet::new();
        let mut work: Vec<String> = needed_roots.iter().cloned().collect();
        while let Some(item) = work.pop() {
            if let Some(elem_key) = item.strip_prefix(LIST_DROP_KEY_PREFIX) {
                if closed_lists.insert(elem_key.to_string()) {
                    if let Some(dk) = self.elem_drop_descriptor_key(elem_key) {
                        work.push(dk.to_string());
                    }
                }
            } else if closed_recs.insert(item.clone()) {
                if let Some(desc) = self.descriptors.get(&item) {
                    for (_, child) in &desc.nested_rec_slots {
                        if !closed_recs.contains(child) {
                            work.push(child.clone());
                        }
                    }
                    for (_, elem_key) in &desc.list_rec_slots {
                        if !closed_lists.contains(elem_key) {
                            work.push(Self::list_drop_root_key(elem_key));
                        }
                    }
                }
            }
        }
        let mut need_rc_dec = !closed_lists.is_empty();
        let mut need_free_words = false;
        for rn in &closed_recs {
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
                 \x20   br %lok, do_drop(), chk_borrow()\n\
                 chk_borrow():\n\
                 \x20   %c7 = const.i64 7\n\
                 \x20   %b7 = and.i64 %hdr, %c7\n\
                 \x20   %c2 = const.i64 2\n\
                 \x20   %is_b = icmp.eq.i1 %b7, %c2\n\
                 \x20   br %is_b, chk_bk(), done()\n\
                 chk_bk():\n\
                 \x20   %sh3 = const.i64 3\n\
                 \x20   %bk = ashr.i64 %hdr, %sh3\n\
                 \x20   %has_bk = icmp.sgt.i1 %bk, %z\n\
                 \x20   br %has_bk, dec_borrow(), done()\n\
                 dec_borrow():\n\
                 \x20   %bk1 = sub.i64 %bk, %c1\n\
                 \x20   %bk_z = icmp.eq.i1 %bk1, %z\n\
                 \x20   br %bk_z, restore_slot(), store_bk()\n\
                 restore_slot():\n\
                 \x20   store %hp, %c3, align 8\n\
                 \x20   jmp done()\n\
                 store_bk():\n\
                 \x20   %bk_s = shl.i64 %bk1, %sh3\n\
                 \x20   %bk_h = or.i64 %bk_s, %c2\n\
                 \x20   store %hp, %bk_h, align 8\n\
                 \x20   jmp done()\n\
                 chk_child():\n\
                 \x20   %u = and.i64 %hdr, %c1\n\
                 \x20   %ok = icmp.ne.i1 %u, %z\n\
                 \x20   br %ok, do_drop(), chk_child_borrow()\n\
                 chk_child_borrow():\n\
                 \x20   %cb_c7 = const.i64 7\n\
                 \x20   %cb7 = and.i64 %hdr, %cb_c7\n\
                 \x20   %cb_c2 = const.i64 2\n\
                 \x20   %cb_is = icmp.eq.i1 %cb7, %cb_c2\n\
                 \x20   br %cb_is, chk_child_bk(), done()\n\
                 chk_child_bk():\n\
                 \x20   %cb_sh = const.i64 3\n\
                 \x20   %cb_k = ashr.i64 %hdr, %cb_sh\n\
                 \x20   %cb_pos = icmp.sgt.i1 %cb_k, %z\n\
                 \x20   br %cb_pos, handoff_child(), done()\n\
                 handoff_child():\n\
                 \x20   %cb_one = icmp.eq.i1 %cb_k, %c1\n\
                 \x20   br %cb_one, promote_sole(), poison_multi()\n\
                 promote_sole():\n\
                 \x20   store %hp, %c1, align 8\n\
                 \x20   jmp done()\n\
                 poison_multi():\n\
                 \x20   store %hp, %cb_c2, align 8\n\
                 \x20   jmp done()\n\
                 do_drop():\n\
                 \x20   store %hp, %z, align 8\n",
            );
            for (idx, &slot) in desc.cow_slots.iter().enumerate() {
                let _ = writeln!(out, "    %co{} = const.i64 {}", idx, slot * 8);
                let _ = writeln!(out, "    %cp{} = ptr_add.ptr<as0> %p, %co{}", idx, idx);
                let _ = writeln!(out, "    %cv{} = load.ptr<as0> %cp{}, align 8", idx, idx);
                let _ = writeln!(out, "    call.void @kova_taut_rc_dec(%cv{})", idx);
            }
            for (idx, (slot, elem_key)) in desc.list_rec_slots.iter().enumerate() {
                let lhelper = Self::list_drop_helper_name(elem_key);
                let _ = writeln!(out, "    %lo{} = const.i64 {}", idx, slot * 8);
                let _ = writeln!(out, "    %lp{} = ptr_add.ptr<as0> %p, %lo{}", idx, idx);
                let _ = writeln!(out, "    %lv{} = load.ptr<as0> %lp{}, align 8", idx, idx);
                let _ = writeln!(out, "    call.void @{}(%lv{}, %keep)", lhelper, idx);
            }
            for (idx, (slot, child_rn)) in desc.nested_rec_slots.iter().enumerate() {
                if let Some(cdesc) = self.descriptors.get(child_rn) {
                    let _ = writeln!(out, "    %no{} = const.i64 {}", idx, slot * 8);
                    let _ = writeln!(out, "    %np{} = ptr_add.ptr<as0> %p, %no{}", idx, idx);
                    let _ = writeln!(out, "    %nv{} = load.ptr<as0> %np{}, align 8", idx, idx);
                    let _ = writeln!(
                        out,
                        "    call.void @{}(%nv{}, %keep, %c1)",
                        cdesc.helper_name, idx
                    );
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
        for elem_key in &closed_lists {
            let Some(dk) = self.elem_drop_descriptor_key(elem_key) else {
                continue;
            };
            let Some(edesc) = self.descriptors.get(dk) else {
                continue;
            };
            let lhelper = Self::list_drop_helper_name(elem_key);
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>, ptr<as0>) -> () cc(c) {{\n\
                 entry(ptr<as0> %p, ptr<as0> %keep):\n\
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
                 \x20   br %same, done(), chk_rc()\n\
                 chk_rc():\n\
                 \x20   %rc = load.i64 %p, align 8\n\
                 \x20   %pos = icmp.sgt.i1 %rc, %z\n\
                 \x20   br %pos, chk_rc32(), do_dec()\n\
                 chk_rc32():\n\
                 \x20   %m32 = const.i64 4294967295\n\
                 \x20   %rc32 = and.i64 %rc, %m32\n\
                 \x20   %c1 = const.i64 1\n\
                 \x20   %is_u = icmp.eq.i1 %rc32, %c1\n\
                 \x20   br %is_u, chk_tag(), do_dec()\n\
                 chk_tag():\n\
                 \x20   %c8 = const.i64 8\n\
                 \x20   %tp = ptr_add.ptr<as0> %p, %c8\n\
                 \x20   %tag = load.i64 %tp, align 8\n\
                 \x20   %c4 = const.i64 4\n\
                 \x20   %is_l = icmp.eq.i1 %tag, %c4\n\
                 \x20   br %is_l, loop_init(), do_dec()\n\
                 loop_init():\n\
                 \x20   %c16 = const.i64 16\n\
                 \x20   %lp = ptr_add.ptr<as0> %p, %c16\n\
                 \x20   %ln = load.i64 %lp, align 8\n\
                 \x20   %c40 = const.i64 40\n\
                 \x20   %data = ptr_add.ptr<as0> %p, %c40\n\
                 \x20   jmp loop_hdr(%z)\n\
                 loop_hdr(i64 %i):\n\
                 \x20   %lt = icmp.slt.i1 %i, %ln\n\
                 \x20   br %lt, loop_body(), do_dec()\n\
                 loop_body():\n\
                 \x20   %c3 = const.i64 3\n\
                 \x20   %off = shl.i64 %i, %c3\n\
                 \x20   %ep = ptr_add.ptr<as0> %data, %off\n\
                 \x20   %ev = load.ptr<as0> %ep, align 8\n\
                 \x20   call.void @{}(%ev, %keep, %c1)\n\
                 \x20   %ni = add.nsw.i64 %i, %c1\n\
                 \x20   jmp loop_hdr(%ni)\n\
                 do_dec():\n\
                 \x20   call.void @kova_taut_rc_dec(%p)\n\
                 \x20   jmp done()\n\
                 done():\n\
                 \x20   ret\n\
                 }}",
                lhelper, edesc.helper_name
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

    pub(crate) fn freeze_helper_name_for_key(key: &str) -> String {
        if key == FLAT_SHELL_DROP_KEY {
            "__kova_freeze_flat_shell".to_string()
        } else if let Some(ek) = key.strip_prefix(LIST_DROP_KEY_PREFIX) {
            format!("__kova_freeze_list_{}", sanitize_drop_ident(ek))
        } else {
            format!("__kova_freeze_rec_{}", sanitize_drop_ident(key))
        }
    }

    /// Emits pure-KIR recursive immortal-freeze helpers (`@__kova_freeze_rec_<R>`,
    /// `@__kova_freeze_list_<E>`, `@__kova_freeze_flat_shell`) marking Kova heap records with
    /// `KOVA_REC_IMMORTAL = -4` and freezing all reachable Perceus `TautObj*` fields via
    /// `@kova_taut_rc_freeze_immortal`.
    pub(crate) fn emit_needed_freeze_helpers(
        &self,
        roots: &BTreeSet<String>,
        extern_decls: &mut BTreeMap<String, String>,
        out: &mut String,
    ) {
        if roots.is_empty() {
            return;
        }
        let mut needed_rec: BTreeSet<String> = BTreeSet::new();
        let mut needed_list: BTreeSet<String> = BTreeSet::new();
        let mut need_flat_shell = false;
        let mut work: Vec<String> = roots.iter().cloned().collect();
        while let Some(k) = work.pop() {
            if k == FLAT_SHELL_DROP_KEY {
                need_flat_shell = true;
                continue;
            }
            if let Some(ek) = k.strip_prefix(LIST_DROP_KEY_PREFIX) {
                if needed_list.insert(ek.to_string()) {
                    if let Some(dk) = self.elem_drop_descriptor_key(ek) {
                        work.push(dk.to_string());
                    } else {
                        need_flat_shell = true;
                    }
                }
                continue;
            }
            if !needed_rec.insert(k.clone()) {
                continue;
            }
            if let Some(desc) = self.descriptors.get(&k) {
                for (_, ek) in &desc.list_rec_slots {
                    work.push(Self::list_drop_root_key(ek));
                }
                for (_, child) in &desc.nested_rec_slots {
                    work.push(child.clone());
                }
            } else {
                need_flat_shell = true;
            }
        }
        let mut need_rc_freeze = false;
        if need_flat_shell {
            let _ = writeln!(
                out,
                "\nfn @__kova_freeze_flat_shell(ptr<as0>) -> () cc(c) {{\n\
                 entry(ptr<as0> %p):\n\
                 \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                 \x20   store %b, %p, align 8\n\
                 \x20   %pi = load.i64 %b, align 8\n\
                 \x20   %z = const.i64 0\n\
                 \x20   %isn = icmp.eq.i1 %pi, %z\n\
                 \x20   br %isn, done(), set_imm()\n\
                 set_imm():\n\
                 \x20   %m8 = const.i64 -8\n\
                 \x20   %hp = ptr_add.ptr<as0> %p, %m8\n\
                 \x20   %cm4 = const.i64 -4\n\
                 \x20   store %hp, %cm4, align 8\n\
                 \x20   jmp done()\n\
                 done():\n\
                 \x20   ret\n\
                 }}"
            );
        }
        for k in &needed_rec {
            let Some(desc) = self.descriptors.get(k) else {
                continue;
            };
            let fhelper = Self::freeze_helper_name_for_key(k);
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>) -> () cc(c) {{\n\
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
                 \x20   %already = icmp.eq.i1 %hdr, %cm4\n\
                 \x20   br %already, done(), do_freeze()\n\
                 do_freeze():\n\
                 \x20   store %hp, %cm4, align 8",
                fhelper
            );
            for (ci, &slot) in desc.cow_slots.iter().enumerate() {
                need_rc_freeze = true;
                let _ = writeln!(
                    out,
                    "    %co{ci} = const.i64 {off}\n    %cp{ci} = ptr_add.ptr<as0> %p, %co{ci}\n    %cv{ci} = load.ptr<as0> %cp{ci}, align 8\n    %cf{ci} = call.ptr<as0> @kova_taut_rc_freeze_immortal(%cv{ci})",
                    ci = ci,
                    off = slot * 8
                );
            }
            for (li, (slot, ek)) in desc.list_rec_slots.iter().enumerate() {
                let lfh = Self::freeze_helper_name_for_key(&Self::list_drop_root_key(ek));
                let _ = writeln!(
                    out,
                    "    %lo{li} = const.i64 {off}\n    %lp{li} = ptr_add.ptr<as0> %p, %lo{li}\n    %lv{li} = load.ptr<as0> %lp{li}, align 8\n    call.void @{lfh}(%lv{li})",
                    li = li,
                    off = slot * 8,
                    lfh = lfh
                );
            }
            for (ni, (slot, child_k)) in desc.nested_rec_slots.iter().enumerate() {
                let cfh = if self.descriptors.contains_key(child_k) {
                    Self::freeze_helper_name_for_key(child_k)
                } else {
                    "__kova_freeze_flat_shell".to_string()
                };
                let _ = writeln!(
                    out,
                    "    %no{ni} = const.i64 {off}\n    %np{ni} = ptr_add.ptr<as0> %p, %no{ni}\n    %nv{ni} = load.ptr<as0> %np{ni}, align 8\n    call.void @{cfh}(%nv{ni})",
                    ni = ni,
                    off = slot * 8,
                    cfh = cfh
                );
            }
            let _ = writeln!(out, "    jmp done()\ndone():\n    ret\n}}");
        }
        for ek in &needed_list {
            need_rc_freeze = true;
            let lfh = Self::freeze_helper_name_for_key(&Self::list_drop_root_key(ek));
            let efh = self
                .elem_drop_descriptor_key(ek)
                .map(Self::freeze_helper_name_for_key)
                .unwrap_or_else(|| "__kova_freeze_flat_shell".to_string());
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>) -> () cc(c) {{\n\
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
                 \x20   call.void @{}(%ev)\n\
                 \x20   %ni = add.nsw.i64 %i, %c1\n\
                 \x20   jmp loop_hdr(%ni)\n\
                 done():\n\
                 \x20   ret\n\
                 }}",
                lfh, efh
            );
        }
        if need_rc_freeze {
            extern_decls.insert(
                "kova_taut_rc_freeze_immortal".to_string(),
                "extern fn @kova_taut_rc_freeze_immortal(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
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
    flat_enums: &super::flat_enum::FlatEnumRegistry,
    record_drop_graph: &RecordDropGraph,
    fresh_enum_return_fns: &BTreeSet<String>,
    flat_pod_boxed_loads: &BTreeSet<MirVal>,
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
                MirInst::LoadIndex { dst, target, .. }
                    if flat_enums.is_scalar_payload_list(val_ty_names.get(target).map(String::as_str)) =>
                {
                    // `kova_taut_flat_enum_load` returns a fresh `hdr=1` box (or `.rodata` `hdr=0` singleton).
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
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut direct_slot_extracts: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    load_local_of.insert(*dst, name.clone());
                }
                MirInst::LoadIndex { dst, .. } | MirInst::FieldLoad { dst, .. } => {
                    direct_slot_extracts.insert(*dst);
                }
                _ => {}
            }
        }
    }
    let is_cow_rec_local = |ln: &str| {
        !param_names.contains(ln)
            && record_drop_graph
                .descriptor_for(local_ty_names.get(ln).map(String::as_str))
                .is_some()
    };
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if !mvs_cow.val_borrowed_extract.contains(val)
                        || flat_pod_boxed_loads.contains(val)
                        || (mvs_cow.fn_has_mutation
                            && direct_slot_extracts.contains(val)
                            && is_cow_rec_local(name)
                            && !mvs_cow.dead_ro_rec_locals.contains(name)
                            && !mvs_cow.param_borrowed_ro_locals.contains(name))
                    {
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
                MirInst::MethodCall { dst, inout_slot, inout_field, .. } => {
                    if let Some(sn) = inout_slot && is_cow_rec_local(sn) {
                        rec_has_owned_store.insert(sn.clone());
                    }
                    if let Some((sn, _)) = inout_field && is_cow_rec_local(sn) {
                        rec_has_owned_store.insert(sn.clone());
                    }
                    if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in pairs {
                            if is_cow_rec_local(sn) {
                                rec_has_owned_store.insert(sn.clone());
                            }
                        }
                    }
                }
                MirInst::Call { dst, .. } => {
                    if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in pairs {
                            if is_cow_rec_local(sn) {
                                rec_has_owned_store.insert(sn.clone());
                            }
                        }
                    }
                }
                MirInst::FieldStore { target, .. } => {
                    if let Some(ln) = load_local_of.get(target) && is_cow_rec_local(ln) {
                        rec_has_owned_store.insert(ln.clone());
                    }
                }
                _ => {}
            }
        }
        if mvs_cow.fn_has_mutation
            && let taut_mir::MirTerminator::Return(Some(rv)) = &bb.term
            && let Some(ln) = load_local_of.get(rv)
            && is_cow_rec_local(ln)
        {
            rec_has_owned_store.insert(ln.clone());
        }
    }

    let mut borrowed_extracts = mvs_cow.val_borrowed_extract.clone();
    for bv in flat_pod_boxed_loads {
        borrowed_extracts.remove(bv);
    }
    let mut env = MirPerceusEnv {
        live_local_copies: val_live_local_copy.clone(),
        borrowed_extracts,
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
    env.excluded_locals
        .extend(mvs_cow.param_borrowed_ro_locals.iter().cloned());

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

    let known_enum_names: BTreeSet<&str> = meta
        .map(|m| m.enum_variant_fields.keys().map(|(e, _)| e.as_str()).collect())
        .unwrap_or_default();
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
        } else if tn.is_some_and(|t| {
            let b = strip_type_generics(t);
            matches!(b.as_str(), "Option" | "Result") || known_enum_names.contains(b.as_str())
        })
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
                    MirInst::Call { dst, .. } => {
                        if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                            for (_, name) in pairs {
                                if let Some(&idx) = res.name_to_idx.get(name) {
                                    set_gen(&mut gen_bits[bi], &mut kill_bits[bi], idx);
                                }
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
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
                        if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                            for (_, name) in pairs {
                                if let Some(&idx) = res.name_to_idx.get(name) {
                                    set_gen(&mut gen_bits[bi], &mut kill_bits[bi], idx);
                                }
                            }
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
                    MirInst::Call { dst, .. } => {
                        if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                            for (_, name) in pairs {
                                if let Some(&idx) = res.name_to_idx.get(name) {
                                    cur[idx >> 6] |= 1u64 << (idx & 63);
                                }
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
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
                        if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                            for (_, name) in pairs {
                                if let Some(&idx) = res.name_to_idx.get(name) {
                                    cur[idx >> 6] |= 1u64 << (idx & 63);
                                }
                            }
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
    slot_ty_name: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    kind: &MirOwnKind,
    keep_reg: Option<&str>,
) {
    match kind {
        MirOwnKind::CowContainer => {
            let old_s = next_tmp("olds");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", old_s, sreg);
            if let Some(elem_key) = record_drop_graph.list_elem_rec_key(slot_ty_name, flat_pod_enabled) {
                needed_rec_drop_helpers.insert(RecordDropGraph::list_drop_root_key(&elem_key));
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
                let lhelper = RecordDropGraph::list_drop_helper_name(&elem_key);
                let _ = writeln!(body_out, "    call.void @{}({}, {})", lhelper, old_s, kreg);
            } else {
                extern_decls.insert(
                    "kova_taut_rc_dec".to_string(),
                    "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec({})", old_s);
            }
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

/// Reclaims a completely discarded (`!used_vals.contains(dst)`) fresh `Result[T, E]` or
/// `Option[T]` heap allocation, recursively dropping any COW container or COW-bearing record
/// payload (`is_child = 1`, matching `hdr == 3` slot-owned payloads) before freeing the shell.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_drop_discarded_fresh_enum(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    ret_ty_name: &str,
    enum_reg: &str,
) {
    let base = strip_type_generics(ret_ty_name);
    let mut arms: Vec<(i64, Option<String>)> = Vec::new();
    let classify_payload = |ty_s: &str| -> Option<Option<String>> {
        if is_cow_rc_ty(Some(ty_s), flat_pod_enabled, meta) {
            if let Some(ek) = record_drop_graph.list_elem_rec_key(Some(ty_s), flat_pod_enabled) {
                Some(Some(RecordDropGraph::list_drop_root_key(&ek)))
            } else {
                Some(None)
            }
        } else if let Some(desc) = record_drop_graph.descriptor_for(Some(ty_s)) {
            Some(Some(desc.canonical_name.clone()))
        } else if record_drop_graph.is_flat_shell_record(Some(ty_s)) {
            Some(Some(FLAT_SHELL_DROP_KEY.to_string()))
        } else {
            None
        }
    };
    if base == "Result" {
        if let (Some(&ok_t), Some(t_ty)) = (
            layouts.variant_tag.get("Ok"),
            extract_generic_arg(ret_ty_name, "Result", 0),
        ) {
            if let Some(kind) = classify_payload(t_ty.as_str()) {
                arms.push((ok_t, kind));
            }
        }
        if let (Some(&err_t), Some(e_ty)) = (
            layouts.variant_tag.get("Err"),
            extract_generic_arg(ret_ty_name, "Result", 1),
        ) {
            if let Some(kind) = classify_payload(e_ty.as_str()) {
                arms.push((err_t, kind));
            }
        }
    } else if base == "Option"
        && let (Some(&some_t), Some(t_ty)) = (
            layouts.variant_tag.get("Some"),
            extract_generic_arg(ret_ty_name, "Option", 0),
        )
    {
        if let Some(kind) = classify_payload(t_ty.as_str()) {
            arms.push((some_t, kind));
        }
    }

    if !arms.is_empty() {
        let tag_r = next_tmp("detag");
        let _ = writeln!(body_out, "    {} = load.invariant.i64 {}, align 8", tag_r, enum_reg);
        let done_lbl = format!("dedone_{}_{}", bb_id, *split_counter);
        *split_counter += 1;
        for (ai, (vtag, rec_opt)) in arms.iter().enumerate() {
            let sid = *split_counter;
            *split_counter += 1;
            let hit_lbl = format!("dehit_{}_{}", bb_id, sid);
            let next_lbl = if ai + 1 == arms.len() {
                done_lbl.clone()
            } else {
                format!("denxt_{}_{}", bb_id, sid)
            };
            let wt = next_tmp("dewt");
            let eq = next_tmp("deeq");
            let _ = writeln!(
                body_out,
                "    {} = const.i64 {}\n    {} = icmp.eq.i1 {}, {}\n    br {}, {}(), {}()",
                wt, vtag, eq, tag_r, wt, eq, hit_lbl, next_lbl
            );
            let _ = writeln!(body_out, "{}():", hit_lbl);
            let poff = next_tmp("deoff");
            let pptr = next_tmp("deptr");
            let pval = next_tmp("deval");
            let _ = writeln!(
                body_out,
                "    {} = const.i64 8\n    {} = ptr_add.ptr<as0> {}, {}\n    {} = load.ptr<as0> {}, align 8",
                poff, pptr, enum_reg, poff, pval, pptr
            );
            if let Some(rname) = rec_opt {
                if let Some(elem_key) = rname.strip_prefix(LIST_DROP_KEY_PREFIX) {
                    needed_rec_drop_helpers.insert(rname.clone());
                    *used_bcast = true;
                    let z = next_tmp("dez");
                    let np = next_tmp("denp");
                    let lhelper = RecordDropGraph::list_drop_helper_name(elem_key);
                    let _ = writeln!(
                        body_out,
                        "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    call.void @{}({}, {})",
                        z, z, np, lhelper, pval, np
                    );
                } else if let Some(desc) = record_drop_graph.descriptors.get(rname) {
                    needed_rec_drop_helpers.insert(rname.clone());
                    *used_bcast = true;
                    let z = next_tmp("dez");
                    let np = next_tmp("denp");
                    let c1 = next_tmp("dec1");
                    let _ = writeln!(
                        body_out,
                        "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    {} = const.i64 1\n    call.void @{}({}, {}, {})",
                        z, z, np, c1, desc.helper_name, pval, np, c1
                    );
                }
            } else {
                extern_decls.insert(
                    "kova_taut_rc_dec".to_string(),
                    "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec({})", pval);
            }
            let _ = writeln!(body_out, "    jmp {}()", done_lbl);
            if ai + 1 != arms.len() {
                let _ = writeln!(body_out, "{}():", next_lbl);
            }
        }
        let _ = writeln!(body_out, "{}():", done_lbl);
    }

    extern_decls.insert(
        "kova_taut_free_words".to_string(),
        "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
    );
    let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", enum_reg);
}

/// Emits a concise, ownership-preserving KIR body for `List.pop` on `List[BoxedRec]`:
/// pops via `@kova_taut_list_pop_rec(%p0)` so unique-list pops transfer `ptr[-8] == 3`
/// (`SLOT_OWNED`) directly into `Option.Some(elem)` without poisoning the element to `2`,
/// while shared-list pops mark `elem[-8] = 2` and CoW-shrink the list.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_emit_list_pop_rec_fn(
    f: &MirFunction,
    sig: &FnSig,
    layouts: &LayoutTables,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    enum_tag_blob_cache: &mut BTreeMap<i64, String>,
    data_blobs: &mut Vec<(String, Vec<u8>)>,
    extern_decls: &mut BTreeMap<String, String>,
    body_out: &mut String,
    uses_taut_rt: bool,
) -> bool {
    if !uses_taut_rt
        || !(f.name.starts_with("__m__List__pop__") || f.name.starts_with("__tn_bi_List_pop__"))
        || sig.params.len() != 1
        || sig.params[0] != KirScalar::Ptr
        || !sig.inout_indices.contains(&0)
        || sig.ret != KirRet::Scalar(KirScalar::Ptr)
        || strip_type_generics(&sig.ret_ty_name) != "Option"
    {
        return false;
    }
    let list_tn = sig.param_ty_names.first().map(String::as_str);
    if record_drop_graph
        .list_elem_rec_key(list_tn, flat_pod_enabled)
        .is_none()
    {
        return false;
    }
    let (Some(&none_tag), Some(&some_tag)) = (
        layouts.variant_tag.get("None"),
        layouts.variant_tag.get("Some"),
    ) else {
        return false;
    };
    let none_sym = if let Some(existing) = enum_tag_blob_cache.get(&none_tag) {
        existing.clone()
    } else {
        let name = format!("__kova_enum_tag_{}", none_tag);
        let mut blob = Vec::with_capacity(16);
        blob.extend_from_slice(&0i64.to_le_bytes());
        blob.extend_from_slice(&none_tag.to_le_bytes());
        data_blobs.push((name.clone(), blob));
        enum_tag_blob_cache.insert(none_tag, name.clone());
        name
    };
    extern_decls.insert(
        "kova_taut_list_pop_rec".to_string(),
        "extern fn @kova_taut_list_pop_rec(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
    );
    extern_decls.insert(
        "kova_taut_alloc_words".to_string(),
        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    let _ = writeln!(
        body_out,
        "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(c) {{\n\
         entry(noalias ptr<as0> %p0):\n\
         \x20   %elem = call.ptr<as0> @kova_taut_list_pop_rec(%p0)\n\
         \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
         \x20   store %b, %elem, align 8\n\
         \x20   %ei = load.i64 %b, align 8\n\
         \x20   %z = const.i64 0\n\
         \x20   %isn = icmp.eq.i1 %ei, %z\n\
         \x20   br %isn, none_bb(), some_bb()\n\
         none_bb():\n\
         \x20   %etraw = sym_addr.ptr<as0> @{}\n\
         \x20   %c8 = const.i64 8\n\
         \x20   %nonep = ptr_add.ptr<as0> %etraw, %c8\n\
         \x20   ret %nonep\n\
         some_bb():\n\
         \x20   %nw = const.i64 2\n\
         \x20   %box = call.ptr<as0> @kova_taut_alloc_words(%nw)\n\
         \x20   %stag = const.i64 {}\n\
         \x20   store %box, %stag, align 8\n\
         \x20   %o8 = const.i64 8\n\
         \x20   %ep = ptr_add.ptr<as0> %box, %o8\n\
         \x20   store %ep, %elem, align 8\n\
         \x20   ret %box\n\
         }}",
        sig.kir_name, none_sym, some_tag
    );
    true
}

/// Computes exact per-`MirVal` syntactic use counts across all instructions and terminators.
pub(crate) fn compute_val_use_counts(f: &MirFunction) -> BTreeMap<MirVal, usize> {
    let mut counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            super::ssa_opt::visit_inst_uses(inst, |v| {
                *counts.entry(v).or_insert(0) += 1;
            });
        }
        super::ssa_opt::visit_term_uses(&bb.term, |v| {
            *counts.entry(v).or_insert(0) += 1;
        });
    }
    counts
}

/// Identifies fresh single-use temporary `MirVal`s that are NEVER stored into a local slot and
/// can be safely reclaimed immediately after a read-only call or flat-POD value-copy push:
/// - `fresh_temp_recs`: `AllocRecord` (not stack-slotted) or `Call`/`MethodCall` returning a
///   boxed heap record (whose runtime `ptr[-8] & 3 == 1` guard fails closed if ever shared).
/// - `fresh_temp_lists`: `AllocList` (not stack-array) guaranteed to hold `rc == 1`.
pub(crate) fn compute_fresh_temp_vals(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_use_counts: &BTreeMap<MirVal, usize>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    inline_pod_fields: &BTreeMap<MirVal, Vec<MirVal>>,
    agg_slots: &BTreeMap<MirVal, String>,
    stack_arrays: &StackArrayPlan,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) -> (BTreeSet<MirVal>, BTreeSet<MirVal>, BTreeSet<MirVal>) {
    let mut recs = BTreeSet::new();
    let mut lists = BTreeSet::new();
    let mut enums = BTreeSet::new();
    if !uses_taut_rt {
        return (recs, lists, enums);
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, .. }
                | MirInst::Call { dst, .. }
                | MirInst::MethodCall { dst, .. } => {
                    if val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && !mvs_cow.val_borrowed_extract.contains(dst)
                        && !borrowed_flat_loads.contains(dst)
                        && !inline_pod_fields.contains_key(dst)
                        && !agg_slots.contains_key(dst)
                    {
                        let tn = val_ty_names.get(dst).map(String::as_str);
                        if layouts.is_known_heap_record(tn, unboxed_scalar_records) {
                            recs.insert(*dst);
                        }
                    }
                }
                MirInst::AllocEnum { dst, fields, .. } if !fields.is_empty() => {
                    if val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && !mvs_cow.val_borrowed_extract.contains(dst)
                        && !agg_slots.contains_key(dst)
                    {
                        enums.insert(*dst);
                    }
                }
                MirInst::AllocList { dst, .. } => {
                    if val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && !mvs_cow.val_borrowed_extract.contains(dst)
                        && !stack_arrays.init_allocs.contains_key(dst)
                    {
                        lists.insert(*dst);
                    }
                }
                _ => {}
            }
        }
    }
    (recs, lists, enums)
}

/// Identifies unused (`!used_vals.contains(param.val)`) pointer `BlockParam`s (such as the
/// discarded `?` unwrap merge value in `discard pop_expect(...)?`) whose EVERY incoming edge
/// transfers exclusive ownership (`dead_move_zero_sites` or `fresh_temp_recs`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_unused_owned_block_params(
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    perceus_plan: &MirPerceusPlan,
    fresh_temp_recs: &BTreeSet<MirVal>,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    uses_taut_rt: bool,
) -> BTreeMap<taut_mir::BlockId, Vec<(MirVal, String)>> {
    let mut res: BTreeMap<taut_mir::BlockId, Vec<(MirVal, String)>> = BTreeMap::new();
    if !uses_taut_rt || f.blocks.len() <= 1 {
        return res;
    }
    let mut incoming: BTreeMap<(taut_mir::BlockId, usize), Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        match &bb.term {
            taut_mir::MirTerminator::Jump { target, args } => {
                for (pi, a) in args.iter().enumerate() {
                    incoming.entry((*target, pi)).or_default().push(*a);
                }
            }
            taut_mir::MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (pi, a) in then_args.iter().enumerate() {
                    incoming.entry((*then_bb, pi)).or_default().push(*a);
                }
                for (pi, a) in else_args.iter().enumerate() {
                    incoming.entry((*else_bb, pi)).or_default().push(*a);
                }
            }
            _ => {}
        }
    }
    for bb in f.blocks.iter().skip(1) {
        for (pi, p) in bb.params.iter().enumerate() {
            if mvs_cow.used_vals.contains(&p.val)
                || val_tys.get(&p.val).copied() != Some(KirScalar::Ptr)
            {
                continue;
            }
            let Some(args) = incoming.get(&(bb.id, pi)) else {
                continue;
            };
            if args.is_empty() {
                continue;
            }
            let all_moved_owned = args.iter().all(|a| {
                !val_live_local_copy.contains(a)
                    && !mvs_cow.val_borrowed_extract.contains(a)
                    && (perceus_plan.dead_move_zero_sites.contains(a)
                        || fresh_temp_recs.contains(a))
            });
            if !all_moved_owned {
                continue;
            }
            let tn = val_ty_names.get(&p.val).map(String::as_str);
            let drop_key = if let Some(ek) = record_drop_graph.list_elem_rec_key(tn, flat_pod_enabled) {
                Some(RecordDropGraph::list_drop_root_key(&ek))
            } else if let Some(desc) = record_drop_graph.descriptor_for(tn) {
                Some(desc.canonical_name.clone())
            } else if record_drop_graph.is_flat_shell_record(tn) {
                Some(FLAT_SHELL_DROP_KEY.to_string())
            } else {
                None
            };
            if let Some(dk) = drop_key {
                res.entry(bb.id).or_default().push((p.val, dk));
            }
        }
    }
    res
}

/// Drops a single unstored fresh temporary value (`fresh_temp_recs` / `fresh_temp_lists`) passed
/// to a verified non-escaping read-only call argument position.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_drop_dead_ro_temp_val(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    val: MirVal,
    val_tn: Option<&str>,
    is_temp_rec: bool,
    is_temp_list: bool,
) {
    if is_temp_rec {
        let dk = if let Some(desc) = record_drop_graph.descriptor_for(val_tn) {
            Some(desc.canonical_name.as_str())
        } else if record_drop_graph.is_flat_shell_record(val_tn) {
            Some(FLAT_SHELL_DROP_KEY)
        } else {
            None
        };
        if let Some(key) = dk
            && let Some(desc) = record_drop_graph.descriptors.get(key)
        {
            needed_rec_drop_helpers.insert(key.to_string());
            *used_bcast = true;
            let z = next_tmp("rtz");
            let np = next_tmp("rtnp");
            let c0 = next_tmp("rtc0");
            let _ = writeln!(
                body_out,
                "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    {} = const.i64 0\n    call.void @{}({}, {}, {})",
                z, z, np, c0, desc.helper_name, reg_name(val), np, c0
            );
        }
    } else if is_temp_list {
        if let Some(ek) = record_drop_graph.list_elem_rec_key(val_tn, flat_pod_enabled) {
            needed_rec_drop_helpers.insert(RecordDropGraph::list_drop_root_key(&ek));
            *used_bcast = true;
            let z = next_tmp("ltz");
            let np = next_tmp("ltnp");
            let lhelper = RecordDropGraph::list_drop_helper_name(&ek);
            let _ = writeln!(
                body_out,
                "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    call.void @{}({}, {})",
                z, z, np, lhelper, reg_name(val), np
            );
        } else {
            extern_decls.insert(
                "kova_taut_rc_dec".to_string(),
                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
            );
            let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec({})", reg_name(val));
        }
    }
}

/// Promotes non-escaping `OwnedRecord` locals that `taut_mir::perceus` already zero-initialized in
/// `overwrite_drop_locals` (e.g., `var tmp = FuncBody.empty(-1)` in `decode_const_expr` whose
/// `rc_inc`'d sub-field `tmp.code` is returned) into `exit_drops` when the record handle itself
/// never escapes into another local, container, or non-RO call.
pub(crate) fn collect_safe_non_escaping_record_exit_drops(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    perceus_plan: &MirPerceusPlan,
    inout_param_map: &BTreeMap<String, usize>,
    escaping_locals: &BTreeSet<String>,
    first_bb_is_targeted: bool,
) -> Vec<(String, MirOwnKind)> {
    let mut extra = Vec::new();
    if first_bb_is_targeted {
        return extra;
    }
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    for (lname, kind) in &perceus_plan.overwrite_drop_locals {
        if !matches!(kind, MirOwnKind::OwnedRecord(_) | MirOwnKind::CowContainer)
            || perceus_plan.exit_drop_locals.contains_key(lname)
            || inout_param_map.contains_key(lname)
            || escaping_locals.contains(lname)
            || param_names.contains(lname.as_str())
        {
            continue;
        }
        let mut lvals: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst
                    && name == lname
                {
                    lvals.insert(*dst);
                }
            }
        }
        let mut safe = true;
        'blk: for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::FieldLoad { target, .. } if lvals.contains(target) => {}
                    MirInst::LoadIndex { target, index, .. }
                        if matches!(kind, MirOwnKind::CowContainer)
                            && lvals.contains(target)
                            && !lvals.contains(index) => {}
                    MirInst::StoreIndex { target, index, val, .. }
                        if matches!(kind, MirOwnKind::CowContainer)
                            && target == lname
                            && !lvals.contains(index)
                            && !lvals.contains(val) => {}
                    MirInst::FieldStore { target, val, .. } => {
                        if lvals.contains(val) || lvals.contains(target) {
                            safe = false;
                            break 'blk;
                        }
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        let wb_map: BTreeMap<usize, &str> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|ps| ps.iter().map(|(i, s)| (*i, s.as_str())).collect())
                            .unwrap_or_default();
                        for (ai, a) in args.iter().enumerate() {
                            if !lvals.contains(a) {
                                continue;
                            }
                            let is_self_wb = wb_map.get(&ai) == Some(&lname.as_str());
                            let is_ro = is_readonly_builtin_name(callee)
                                || sigs.get(callee).is_some_and(|csig| {
                                    super::validate::is_non_escaping_readonly_sig(csig)
                                        || csig.param_is_non_escaping_ro(ai)
                                });
                            if !is_self_wb && !is_ro {
                                safe = false;
                                break 'blk;
                            }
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
                        let wb_map: BTreeMap<usize, &str> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|ps| ps.iter().map(|(i, s)| (*i, s.as_str())).collect())
                            .unwrap_or_default();
                        let msig = resolve_method_sig(
                            sigs,
                            val_ty_names.get(receiver).map(String::as_str),
                            method,
                        );
                        if lvals.contains(receiver) {
                            let is_self_io = inout_slot.as_deref() == Some(lname.as_str())
                                || inout_field
                                    .as_ref()
                                    .is_some_and(|(s, _)| s == lname.as_str());
                            let is_ro = inout_slot.is_none()
                                && inout_field.is_none()
                                && (is_readonly_method_name(method)
                                    || msig.is_some_and(|s| {
                                        super::validate::is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(0)
                                    }));
                            if !is_self_io && !is_ro {
                                safe = false;
                                break 'blk;
                            }
                        }
                        for (ai, a) in args.iter().enumerate() {
                            if !lvals.contains(a) {
                                continue;
                            }
                            let is_self_wb = wb_map.get(&(1 + ai)) == Some(&lname.as_str());
                            let is_ro = is_readonly_method_name(method)
                                || msig.is_some_and(|s| {
                                    super::validate::is_non_escaping_readonly_sig(s)
                                        || s.param_is_non_escaping_ro(1 + ai)
                                });
                            if !is_self_wb && !is_ro {
                                safe = false;
                                break 'blk;
                            }
                        }
                    }
                    _ => {
                        super::ssa_opt::visit_inst_uses(inst, |v| {
                            if lvals.contains(&v) {
                                safe = false;
                            }
                        });
                        if !safe {
                            break 'blk;
                        }
                    }
                }
            }
            match &bb.term {
                taut_mir::MirTerminator::Return(Some(rv)) => {
                    if matches!(kind, MirOwnKind::CowContainer) && lvals.contains(rv) {
                        safe = false;
                        break 'blk;
                    }
                }
                _ => {
                    super::ssa_opt::visit_term_uses(&bb.term, |v| {
                        if lvals.contains(&v) {
                            safe = false;
                        }
                    });
                    if !safe {
                        break 'blk;
                    }
                }
            }
        }
        if safe {
            extra.push((lname.clone(), kind.clone()));
        }
    }
    extra
}

/// Identifies single-init non-loop local `CowContainer` (`List`/`Bytes`) variables (e.g.
/// `var args_ord List[VSlot] = []` in `emit_jit_call_op` passed as `inout` to `emit_load_call_args`)
/// that `taut_mir::perceus` omitted from `exit_drop_locals` due to user-`Call` `inout` writebacks,
/// yet never escape the local slot and are 100% sound to `rc_dec` (or `@__kova_drop_list_*`) at exit.
#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_safe_non_escaping_cow_local_exit_drops(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    local_ty_names: &BTreeMap<String, String>,
    val_ty_names: &BTreeMap<MirVal, String>,
    perceus_plan: &MirPerceusPlan,
    exit_free_lists: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    escaping_locals: &BTreeSet<String>,
    stack_arrays: &StackArrayPlan,
    entry_unique_inout_lists: &BTreeSet<String>,
    param_borrowed_ro_locals: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    first_bb_is_targeted: bool,
    uses_taut_rt: bool,
) -> Vec<String> {
    let mut extra = Vec::new();
    if !uses_taut_rt || first_bb_is_targeted {
        return extra;
    }
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut alloc_lists: BTreeSet<MirVal> = BTreeSet::new();
    let mut stores_by_local: BTreeMap<String, Vec<(taut_mir::BlockId, MirVal)>> = BTreeMap::new();
    let mut loads_by_local: BTreeMap<String, BTreeSet<MirVal>> = BTreeMap::new();
    let mut succs: BTreeMap<taut_mir::BlockId, Vec<taut_mir::BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocList { dst, .. } if !stack_arrays.init_allocs.contains_key(dst) => {
                    alloc_lists.insert(*dst);
                }
                MirInst::StoreLocal { name, val } => {
                    stores_by_local.entry(name.clone()).or_default().push((bb.id, *val));
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    loads_by_local.entry(name.clone()).or_default().insert(*dst);
                }
                _ => {}
            }
        }
        let ss = match &bb.term {
            taut_mir::MirTerminator::Jump { target, .. } => vec![*target],
            taut_mir::MirTerminator::Branch { then_bb, else_bb, .. } => vec![*then_bb, *else_bb],
            _ => Vec::new(),
        };
        succs.insert(bb.id, ss);
    }

    let can_reach_self = |start: taut_mir::BlockId| -> bool {
        let mut vis = BTreeSet::new();
        let mut stack: Vec<taut_mir::BlockId> = succs.get(&start).cloned().unwrap_or_default();
        while let Some(cur) = stack.pop() {
            if cur == start {
                return true;
            }
            if vis.insert(cur)
                && let Some(ns) = succs.get(&cur)
            {
                stack.extend(ns.iter().copied());
            }
        }
        false
    };

    for (lname, tn) in local_ty_names {
        let is_rc_buf = is_known_list_ty_name(Some(tn.as_str()))
            || flat_pod_list_words_if_enabled(Some(tn.as_str()), flat_pod_enabled, meta).is_some()
            || strip_type_generics(tn) == "Bytes";
        if !is_rc_buf
            || param_names.contains(lname.as_str())
            || inout_param_map.contains_key(lname)
            || escaping_locals.contains(lname)
            || stack_arrays.locals.contains_key(lname)
            || entry_unique_inout_lists.contains(lname)
            || exit_free_lists.contains(lname)
            || param_borrowed_ro_locals.contains(lname)
            || perceus_plan.exit_drop_locals.contains_key(lname)
            || perceus_plan.overwrite_drop_locals.contains_key(lname)
        {
            continue;
        }
        let Some(stores) = stores_by_local.get(lname) else {
            continue;
        };
        if stores.len() != 1 || !alloc_lists.contains(&stores[0].1) || can_reach_self(stores[0].0) {
            continue;
        }
        let empty = BTreeSet::new();
        let lvals = loads_by_local.get(lname).unwrap_or(&empty);
        let mut safe = true;
        'blk: for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadIndex { target, index, .. }
                        if lvals.contains(target) && !lvals.contains(index) => {}
                    MirInst::StoreIndex { target, index, val, .. }
                        if target == lname && !lvals.contains(index) && !lvals.contains(val) => {}
                    MirInst::Call { dst, callee, args, .. } => {
                        let wb_map: BTreeMap<usize, &str> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|ps| ps.iter().map(|(i, s)| (*i, s.as_str())).collect())
                            .unwrap_or_default();
                        for (ai, a) in args.iter().enumerate() {
                            if !lvals.contains(a) {
                                continue;
                            }
                            let is_self_wb = wb_map.get(&ai) == Some(&lname.as_str());
                            let is_ro = is_readonly_builtin_name(callee)
                                || sigs.get(callee).is_some_and(|csig| {
                                    super::validate::is_non_escaping_readonly_sig(csig)
                                        || csig.param_is_non_escaping_ro(ai)
                                });
                            if !is_self_wb && !is_ro {
                                safe = false;
                                break 'blk;
                            }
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
                        let wb_map: BTreeMap<usize, &str> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|ps| ps.iter().map(|(i, s)| (*i, s.as_str())).collect())
                            .unwrap_or_default();
                        let msig = resolve_method_sig(
                            sigs,
                            val_ty_names.get(receiver).map(String::as_str),
                            method,
                        );
                        if lvals.contains(receiver) {
                            let is_self_io = inout_slot.as_deref() == Some(lname.as_str());
                            let is_ro = inout_slot.is_none()
                                && inout_field.is_none()
                                && (is_readonly_method_name(method)
                                    || msig.is_some_and(|s| {
                                        super::validate::is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(0)
                                    }));
                            if !is_self_io && !is_ro {
                                safe = false;
                                break 'blk;
                            }
                        }
                        for (ai, a) in args.iter().enumerate() {
                            if !lvals.contains(a) {
                                continue;
                            }
                            let is_self_wb = wb_map.get(&(1 + ai)) == Some(&lname.as_str());
                            let is_ro = is_readonly_method_name(method)
                                || msig.is_some_and(|s| {
                                    super::validate::is_non_escaping_readonly_sig(s)
                                        || s.param_is_non_escaping_ro(1 + ai)
                                });
                            if !is_self_wb && !is_ro {
                                safe = false;
                                break 'blk;
                            }
                        }
                    }
                    _ => {
                        super::ssa_opt::visit_inst_uses(inst, |v| {
                            if lvals.contains(&v) {
                                safe = false;
                            }
                        });
                        if !safe {
                            break 'blk;
                        }
                    }
                }
            }
            super::ssa_opt::visit_term_uses(&bb.term, |v| {
                if lvals.contains(&v) {
                    safe = false;
                }
            });
            if !safe {
                break 'blk;
            }
        }
        if safe {
            extra.push(lname.clone());
        }
    }
    extra
}
