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

/// Strips module prefixes (`bi.BigInt`, `std.encoding.json.JsonValue`) everywhere inside a type
/// string — including nested generic & tuple args (`Result[(bi.BigInt, bi.BigInt), KernelErr]`) —
/// so drop descriptors & lookups match across cross-module imports.
pub(crate) fn normalize_drop_ty_name(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut tok = String::new();
    let flush = |tok: &mut String, out: &mut String| {
        if !tok.is_empty() {
            let short = tok.rsplit('.').next().unwrap_or(tok.as_str());
            out.push_str(short);
            tok.clear();
        }
    };
    for ch in raw.trim().chars() {
        if ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.') {
            tok.push(ch);
        } else {
            flush(&mut tok, &mut out);
            out.push(ch);
        }
    }
    flush(&mut tok, &mut out);
    out
}

/// Extract element type names from `Tuple[A, B, ...]` or `(A, B, ...)` (excluding unit `()`).
pub(crate) fn extract_tuple_elem_types(raw_ty: &str) -> Option<Vec<String>> {
    let t = raw_ty.trim();
    let inner = t
        .strip_prefix("Tuple[")
        .and_then(|s| s.strip_suffix(']'))
        .or_else(|| {
            if t.contains(',') {
                t.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
            } else {
                None
            }
        })?;
    let mut parts: Vec<String> = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let p = inner[start..i].trim();
                if !p.is_empty() {
                    parts.push(p.to_string());
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    (!parts.is_empty()).then_some(parts)
}

/// Canonical `RecordDropGraph.descriptors` key (`__tuple__(A, B, ...)`) for any tuple type string,
/// normalized across `Tuple[A, B]` vs `(A, B)` syntax and module-qualified element types.
pub(crate) fn canonical_tuple_drop_key(raw_ty: &str) -> Option<String> {
    let norm = normalize_drop_ty_name(raw_ty);
    let elems = extract_tuple_elem_types(&norm)?;
    Some(format!("__tuple__({})", elems.join(", ")))
}

/// Drop layout descriptor for a single heap record type with direct or transitive COW/record fields.
#[derive(Debug, Clone)]
pub(crate) struct RecordDropDescriptor {
    pub(crate) canonical_name: String,
    pub(crate) helper_name: String,
    /// Direct non-record `List`/`Bytes`/`Text` field slot indices dropped via `@kova_taut_rc_dec`.
    pub(crate) cow_slots: Vec<usize>,
    /// Direct `List[ElemRec]` field `(slot_idx, elem_canonical_name)` dropped via `@__kova_drop_list_<ElemRec>`.
    pub(crate) list_rec_slots: Vec<(usize, String)>,
    /// Direct `Channel[Elem]` field `(slot_idx, elem_key)` drained & dropped via `@__kova_drop_chan_<Elem>`.
    pub(crate) chan_slots: Vec<(usize, String)>,
    /// Direct nested heap-record field `(slot_idx, child_descriptor_key)` dropped recursively.
    pub(crate) nested_rec_slots: Vec<(usize, String)>,
    /// Direct non-POD enum field `(slot_idx, enum_descriptor_key)` dropped via `@__kova_drop_enum_*`.
    pub(crate) enum_slots: Vec<(usize, String)>,
}

pub(crate) const FLAT_SHELL_DROP_KEY: &str = "__kova_flat_shell";
pub(crate) const LIST_DROP_KEY_PREFIX: &str = "__list__";
pub(crate) const CHAN_DROP_KEY_PREFIX: &str = "__chan__";
pub(crate) const COW_ELEM_DROP_KEY: &str = "__cow__";
pub(crate) const POP_DROP_LIST_KEY_PREFIX: &str = "__pop_drop_list__";

/// Program-wide transitive record & enum drop graph built once per module from `KovaProgramMeta`.
#[derive(Debug, Default)]
pub(crate) struct RecordDropGraph {
    pub(crate) descriptors: BTreeMap<String, RecordDropDescriptor>,
    /// Known heap records with zero direct or transitive COW fields (reclaim shell via `@__kova_drop_flat_shell`).
    pub(crate) flat_shell_records: BTreeSet<String>,
    /// Non-POD enum drop descriptors (`__enum__<CanonicalTy>` -> `@__kova_drop_enum_<Key>`).
    pub(crate) enum_descriptors: BTreeMap<String, super::rc_cleanup::EnumDropDescriptor>,
    /// Known boxed ADT enum base/short names (from `LayoutTables::boxed_enum_names`) so boxed
    /// scalar-payload enums (`Option[Int]`, `Result[Int, Int]`, etc.) fall back to
    /// `FLAT_SHELL_DROP_KEY` in `List[E]` & `Channel[E]` instead of leaking heap shells.
    pub(crate) boxed_enum_names: BTreeSet<String>,
    /// Integer/unit-only scalar types (from `LayoutTables::int_scalar_types`) excluded from boxed enum fallback.
    pub(crate) int_scalar_types: BTreeSet<String>,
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
        graph.boxed_enum_names = layouts.boxed_enum_names.clone();
        graph.int_scalar_types = layouts.int_scalar_types.clone();
        graph.descriptors.insert(
            FLAT_SHELL_DROP_KEY.to_string(),
            RecordDropDescriptor {
                canonical_name: FLAT_SHELL_DROP_KEY.to_string(),
                helper_name: "__kova_drop_flat_shell".to_string(),
                cow_slots: Vec::new(),
                list_rec_slots: Vec::new(),
                chan_slots: Vec::new(),
                nested_rec_slots: Vec::new(),
                enum_slots: Vec::new(),
            },
        );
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
                let norm = normalize_drop_ty_name(t);
                if !layouts.is_known_heap_record(Some(norm.as_str()), unboxed_scalar_records) {
                    return None;
                }
                if m.record_fields.contains_key(&norm) {
                    return Some(norm);
                }
                let nb = strip_type_generics(&norm);
                return m.record_fields.contains_key(&nb).then_some(nb);
            }
            if m.record_fields.contains_key(t) {
                Some(t.to_string())
            } else {
                let base = strip_type_generics(t);
                if m.record_fields.contains_key(&base) {
                    Some(base)
                } else {
                    let norm = normalize_drop_ty_name(t);
                    if m.record_fields.contains_key(&norm) {
                        Some(norm)
                    } else {
                        let nb = strip_type_generics(&norm);
                        m.record_fields.contains_key(&nb).then_some(nb)
                    }
                }
            }
        };
        fn resolve_nested_list_rec_elem_key(
            fty_s: &str,
            flat_pod_enabled: &BTreeSet<String>,
            resolve_rec: &dyn Fn(&str) -> Option<String>,
        ) -> Option<String> {
            let elem = extract_generic_arg(fty_s, "List", 0)?;
            let e = elem.trim();
            let eb = strip_type_generics(e);
            if flat_pod_enabled.contains(e) || flat_pod_enabled.contains(&eb) {
                return None;
            }
            if let Some(rk) = resolve_rec(e) {
                Some(rk)
            } else if let Some(inner_ek) =
                resolve_nested_list_rec_elem_key(e, flat_pod_enabled, resolve_rec)
            {
                Some(RecordDropGraph::list_drop_root_key(&inner_ek))
            } else {
                None
            }
        }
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
                    let list_elem_rec = resolve_nested_list_rec_elem_key(
                        fty_s,
                        flat_pod_enabled,
                        &resolve_heap_rec_key,
                    );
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
                    chan_slots: Vec::new(),
                    nested_rec_slots: nested,
                    enum_slots: Vec::new(),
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
        graph
    }

    pub(crate) fn list_drop_helper_name(elem_key: &str) -> String {
        format!("__kova_drop_list_{}", sanitize_drop_ident(elem_key))
    }

    pub(crate) fn list_drop_root_key(elem_key: &str) -> String {
        format!("{}{}", LIST_DROP_KEY_PREFIX, elem_key)
    }

    pub(crate) fn chan_drop_helper_name(elem_key: &str) -> String {
        format!("__kova_drop_chan_{}", sanitize_drop_ident(elem_key))
    }

    pub(crate) fn chan_drop_root_key(elem_key: &str) -> String {
        format!("{}{}", CHAN_DROP_KEY_PREFIX, elem_key)
    }

    pub(crate) fn pop_drop_list_helper_name(elem_key: &str) -> String {
        format!("__kova_drop_pop_list_{}", sanitize_drop_ident(elem_key))
    }

    pub(crate) fn pop_drop_list_root_key(elem_key: &str) -> String {
        format!("{}{}", POP_DROP_LIST_KEY_PREFIX, elem_key)
    }

    /// If `chan_tn` is `Channel[Elem]` where `Elem` is a managed/droppable type (COW, `List[...]`,
    /// `Channel[...]`, heap record, tuple, or non-POD enum), returns `Some(elem_key)` whose
    /// draining drop helper is `@__kova_drop_chan_<elem_key>`.
    pub(crate) fn chan_elem_drop_key(
        &self,
        chan_tn: Option<&str>,
        flat_pod_enabled: &BTreeSet<String>,
    ) -> Option<String> {
        let tn = chan_tn?.trim();
        let elem = extract_generic_arg(tn, "Channel", 0)?;
        let e = elem.trim();
        let base = strip_type_generics(e);
        let norm = normalize_drop_ty_name(e);
        let norm_base = strip_type_generics(&norm);
        if let Some(lek) = self.list_elem_rec_key(Some(e), flat_pod_enabled) {
            Some(Self::list_drop_root_key(&lek))
        } else if let Some(cek) = self.chan_elem_drop_key(Some(e), flat_pod_enabled) {
            Some(Self::chan_drop_root_key(&cek))
        } else if is_cow_rc_ty(Some(e), flat_pod_enabled, None) {
            Some(COW_ELEM_DROP_KEY.to_string())
        } else if self.descriptors.contains_key(e) || self.flat_shell_records.contains(e) {
            Some(e.to_string())
        } else if self.descriptors.contains_key(&base) || self.flat_shell_records.contains(&base) {
            Some(base)
        } else if self.descriptors.contains_key(&norm) || self.flat_shell_records.contains(&norm) {
            Some(norm)
        } else if self.descriptors.contains_key(&norm_base)
            || self.flat_shell_records.contains(&norm_base)
        {
            Some(norm_base)
        } else if let Some(tkey) = canonical_tuple_drop_key(e) {
            if self.descriptors.contains_key(&tkey) {
                Some(tkey)
            } else {
                Some(FLAT_SHELL_DROP_KEY.to_string())
            }
        } else if let Some(ek) = self.enum_drop_key_for(Some(e)) {
            Some(ek)
        } else if self.is_flat_shell_boxed_enum(Some(e)) {
            Some(FLAT_SHELL_DROP_KEY.to_string())
        } else {
            None
        }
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
        let norm = normalize_drop_ty_name(e);
        let norm_base = strip_type_generics(&norm);
        if flat_pod_enabled.contains(e)
            || flat_pod_enabled.contains(&base)
            || flat_pod_enabled.contains(&norm)
            || flat_pod_enabled.contains(&norm_base)
        {
            return None;
        }
        if self.descriptors.contains_key(e) || self.flat_shell_records.contains(e) {
            Some(e.to_string())
        } else if self.descriptors.contains_key(&base) || self.flat_shell_records.contains(&base) {
            Some(base)
        } else if self.descriptors.contains_key(&norm) || self.flat_shell_records.contains(&norm) {
            Some(norm)
        } else if self.descriptors.contains_key(&norm_base)
            || self.flat_shell_records.contains(&norm_base)
        {
            Some(norm_base)
        } else if let Some(tkey) = canonical_tuple_drop_key(e) {
            if self.descriptors.contains_key(&tkey) {
                Some(tkey)
            } else {
                Some(FLAT_SHELL_DROP_KEY.to_string())
            }
        } else if let Some(inner_ek) = self.list_elem_rec_key(Some(e), flat_pod_enabled) {
            Some(Self::list_drop_root_key(&inner_ek))
        } else if let Some(cek) = self.chan_elem_drop_key(Some(e), flat_pod_enabled) {
            Some(Self::chan_drop_root_key(&cek))
        } else if let Some(ek) = self.enum_drop_key_for(Some(e)) {
            Some(ek)
        } else if self.is_flat_shell_boxed_enum(Some(e)) {
            Some(FLAT_SHELL_DROP_KEY.to_string())
        } else {
            None
        }
    }

    /// True iff `ty_name` is a boxed heap ADT enum whose variants carry only scalar/non-droppable
    /// payloads (e.g. `Option[Int]`, `Result[Int, Int]`), so its heap shell drops via `@__kova_drop_flat_shell`.
    pub(crate) fn is_flat_shell_boxed_enum(&self, ty_name: Option<&str>) -> bool {
        let Some(tn) = ty_name.map(str::trim) else {
            return false;
        };
        if tn.is_empty() || self.enum_drop_key_for(Some(tn)).is_some() {
            return false;
        }
        let norm = normalize_drop_ty_name(tn);
        let base = strip_type_generics(&norm);
        let short = base.rsplit('.').next().unwrap_or(&base);
        !self.int_scalar_types.contains(&base)
            && !self.int_scalar_types.contains(short)
            && (self.boxed_enum_names.contains(&base) || self.boxed_enum_names.contains(short))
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

    /// Returns `(helper_fn_name, closure_work_key)` for a `List[BoxedRec]`, `List[BoxedEnum]`,
    /// `Channel[Elem]`, or nested `List[List[BoxedRec/Enum]]` element key.
    pub(crate) fn elem_drop_helper_and_work_key(&self, elem_key: &str) -> Option<(String, String)> {
        if elem_key == COW_ELEM_DROP_KEY {
            Some(("kova_taut_rc_dec".to_string(), COW_ELEM_DROP_KEY.to_string()))
        } else if let Some(inner_ck) = elem_key.strip_prefix(CHAN_DROP_KEY_PREFIX) {
            Some((Self::chan_drop_helper_name(inner_ck), elem_key.to_string()))
        } else if let Some(inner_ek) = elem_key.strip_prefix(LIST_DROP_KEY_PREFIX) {
            Some((Self::list_drop_helper_name(inner_ek), elem_key.to_string()))
        } else if let Some(edesc) = self.enum_descriptors.get(elem_key) {
            Some((edesc.helper_name.clone(), elem_key.to_string()))
        } else if let Some(dk) = self.elem_drop_descriptor_key(elem_key)
            && let Some(rdesc) = self.descriptors.get(dk)
        {
            Some((rdesc.helper_name.clone(), dk.to_string()))
        } else {
            None
        }
    }

    pub(crate) fn is_flat_shell_record(&self, rec_tn: Option<&str>) -> bool {
        let Some(tn) = rec_tn.map(str::trim) else {
            return false;
        };
        if let Some(tkey) = canonical_tuple_drop_key(tn) {
            return !self.descriptors.contains_key(&tkey);
        }
        if self.flat_shell_records.contains(tn) {
            return true;
        }
        let base = strip_type_generics(tn);
        if self.flat_shell_records.contains(&base) {
            return true;
        }
        let norm = normalize_drop_ty_name(tn);
        let norm_base = strip_type_generics(&norm);
        self.flat_shell_records.contains(&norm) || self.flat_shell_records.contains(&norm_base)
    }

    pub(crate) fn descriptor_for(&self, rec_tn: Option<&str>) -> Option<&RecordDropDescriptor> {
        let tn = rec_tn?.trim();
        if let Some(tkey) = canonical_tuple_drop_key(tn) {
            return self.descriptors.get(&tkey);
        }
        self.descriptors
            .get(tn)
            .or_else(|| {
                let base = strip_type_generics(tn);
                self.descriptors.get(&base)
            })
            .or_else(|| {
                let short = tn.rsplit('.').next().unwrap_or(tn);
                self.descriptors.get(short)
            })
            .or_else(|| {
                let norm = normalize_drop_ty_name(tn);
                self.descriptors
                    .get(&norm)
                    .or_else(|| self.descriptors.get(&strip_type_generics(&norm)))
            })
    }

    pub(crate) fn enum_drop_key_for(&self, tn: Option<&str>) -> Option<String> {
        let t = tn?.trim();
        let key = super::rc_cleanup::enum_drop_key(t);
        if self.enum_descriptors.contains_key(&key) {
            return Some(key);
        }
        let base = strip_type_generics(t);
        let bkey = super::rc_cleanup::enum_drop_key(&base);
        if self.enum_descriptors.contains_key(&bkey) {
            return Some(bkey);
        }
        // Strip module qualifiers inside generic arguments too (e.g. `Option[bi.BigInt]`,
        // `Result[(bi.BigInt, bi.BigInt), KernelErr]`, `json.JsonValue`).
        let norm = normalize_drop_ty_name(t);
        let nkey = super::rc_cleanup::enum_drop_key(&norm);
        self.enum_descriptors.contains_key(&nkey).then_some(nkey)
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
        let mut closed_chans: BTreeSet<String> = BTreeSet::new();
        let mut closed_pop_lists: BTreeSet<String> = BTreeSet::new();
        let mut closed_enums: BTreeSet<String> = BTreeSet::new();
        let mut work: Vec<String> = needed_roots.iter().cloned().collect();
        while let Some(item) = work.pop() {
            if item == COW_ELEM_DROP_KEY {
                continue;
            } else if item.starts_with(super::rc_cleanup::ENUM_DROP_KEY_PREFIX) {
                if closed_enums.insert(item.clone())
                    && let Some(edesc) = self.enum_descriptors.get(&item)
                {
                    for (_, drops) in &edesc.variant_arms {
                        for (_, kind) in drops {
                            match kind {
                                super::rc_cleanup::EnumPayloadDropKind::Cow => {}
                                super::rc_cleanup::EnumPayloadDropKind::ListRec(ek) => {
                                    if !closed_lists.contains(ek) {
                                        work.push(Self::list_drop_root_key(ek));
                                    }
                                }
                                super::rc_cleanup::EnumPayloadDropKind::Chan(ck) => {
                                    if !closed_chans.contains(ck) {
                                        work.push(Self::chan_drop_root_key(ck));
                                    }
                                }
                                super::rc_cleanup::EnumPayloadDropKind::Rec(rk) => {
                                    if !closed_recs.contains(rk) {
                                        work.push(rk.clone());
                                    }
                                }
                                super::rc_cleanup::EnumPayloadDropKind::Enum(ek) => {
                                    if !closed_enums.contains(ek) {
                                        work.push(ek.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            } else if let Some(elem_key) = item.strip_prefix(POP_DROP_LIST_KEY_PREFIX) {
                if closed_pop_lists.insert(elem_key.to_string())
                    && let Some((_, wk)) = self.elem_drop_helper_and_work_key(elem_key)
                {
                    work.push(wk);
                }
            } else if let Some(elem_key) = item.strip_prefix(LIST_DROP_KEY_PREFIX) {
                if closed_lists.insert(elem_key.to_string())
                    && let Some((_, wk)) = self.elem_drop_helper_and_work_key(elem_key)
                {
                    work.push(wk);
                }
            } else if let Some(elem_key) = item.strip_prefix(CHAN_DROP_KEY_PREFIX) {
                if closed_chans.insert(elem_key.to_string())
                    && let Some((_, wk)) = self.elem_drop_helper_and_work_key(elem_key)
                {
                    work.push(wk);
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
                    for (_, ck) in &desc.chan_slots {
                        if !closed_chans.contains(ck) {
                            work.push(Self::chan_drop_root_key(ck));
                        }
                    }
                    for (_, ekey) in &desc.enum_slots {
                        if !closed_enums.contains(ekey) {
                            work.push(ekey.clone());
                        }
                    }
                }
            }
        }
        let mut need_rc_dec = !closed_lists.is_empty() || !closed_chans.is_empty();
        let mut need_libc_free = false;
        for rn in &closed_recs {
            let Some(desc) = self.descriptors.get(rn) else {
                continue;
            };
            need_libc_free = true;
            if !desc.cow_slots.is_empty() {
                need_rc_dec = true;
            }
            let _ = writeln!(out, "\nfn @{}(ptr<as0>) -> () cc(c) {{", desc.helper_name);
            out.push_str(
                "entry(ptr<as0> %p):\n\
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
                 \x20   %c1 = const.i64 1\n\
                 \x20   %is1 = icmp.eq.i1 %hdr, %c1\n\
                 \x20   br %is1, do_drop(), chk_shared()\n\
                 chk_shared():\n\
                 \x20   %gt1 = icmp.sgt.i1 %hdr, %c1\n\
                 \x20   br %gt1, dec_only(), chk_stack()\n\
                 dec_only():\n\
                 \x20   %nh = sub.i64 %hdr, %c1\n\
                 \x20   store %hp, %nh, align 8\n\
                 \x20   jmp done()\n\
                 chk_stack():\n\
                 \x20   %cm2 = const.i64 -2\n\
                 \x20   %is_stk = icmp.eq.i1 %hdr, %cm2\n\
                 \x20   br %is_stk, do_drop(), done()\n\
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
                let _ = writeln!(out, "    call.void @{}(%lv{})", lhelper, idx);
            }
            for (idx, (slot, elem_key)) in desc.chan_slots.iter().enumerate() {
                let chelper = Self::chan_drop_helper_name(elem_key);
                let _ = writeln!(out, "    %cho{} = const.i64 {}", idx, slot * 8);
                let _ = writeln!(out, "    %chp{} = ptr_add.ptr<as0> %p, %cho{}", idx, idx);
                let _ = writeln!(out, "    %chv{} = load.ptr<as0> %chp{}, align 8", idx, idx);
                let _ = writeln!(out, "    call.void @{}(%chv{})", chelper, idx);
            }
            for (idx, (slot, child_rn)) in desc.nested_rec_slots.iter().enumerate() {
                if let Some(cdesc) = self.descriptors.get(child_rn) {
                    let _ = writeln!(out, "    %no{} = const.i64 {}", idx, slot * 8);
                    let _ = writeln!(out, "    %np{} = ptr_add.ptr<as0> %p, %no{}", idx, idx);
                    let _ = writeln!(out, "    %nv{} = load.ptr<as0> %np{}, align 8", idx, idx);
                    let _ = writeln!(out, "    call.void @{}(%nv{})", cdesc.helper_name, idx);
                }
            }
            for (idx, (slot, ekey)) in desc.enum_slots.iter().enumerate() {
                if let Some(edesc) = self.enum_descriptors.get(ekey) {
                    let _ = writeln!(out, "    %eo{} = const.i64 {}", idx, slot * 8);
                    let _ = writeln!(out, "    %ep{} = ptr_add.ptr<as0> %p, %eo{}", idx, idx);
                    let _ = writeln!(out, "    %ev{} = load.ptr<as0> %ep{}, align 8", idx, idx);
                    let _ = writeln!(out, "    call.void @{}(%ev{})", edesc.helper_name, idx);
                }
            }
            out.push_str(
                "    br %is1, do_free(), done()\n\
                 do_free():\n\
                 \x20   call.void @kova_taut_libc_free(%hp)\n\
                 \x20   jmp done()\n\
                 done():\n\
                 \x20   ret\n\
                 }\n",
            );
        }
        for elem_key in &closed_lists {
            let Some((ehelper, _)) = self.elem_drop_helper_and_work_key(elem_key) else {
                continue;
            };
            let lhelper = Self::list_drop_helper_name(elem_key);
            let elem_call = format!("    call.void @{}(%ev)", ehelper);
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>) -> () cc(c) {{\n\
                 entry(ptr<as0> %p):\n\
                 \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                 \x20   store %b, %p, align 8\n\
                 \x20   %pi = load.i64 %b, align 8\n\
                 \x20   %z = const.i64 0\n\
                 \x20   %isn = icmp.eq.i1 %pi, %z\n\
                 \x20   br %isn, done(), chk_rc()\n\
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
                 {}\n\
                 \x20   %ni = add.nsw.i64 %i, %c1\n\
                 \x20   jmp loop_hdr(%ni)\n\
                 do_dec():\n\
                 \x20   call.void @kova_taut_rc_dec(%p)\n\
                 \x20   jmp done()\n\
                 done():\n\
                 \x20   ret\n\
                 }}",
                lhelper, elem_call
            );
        }
        for elem_key in &closed_chans {
            let Some((ehelper, _)) = self.elem_drop_helper_and_work_key(elem_key) else {
                continue;
            };
            let chelper = Self::chan_drop_helper_name(elem_key);
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>) -> () cc(c) {{\n\
                 entry(ptr<as0> %p):\n\
                 \x20   %last = call.i64 @kova_taut_rc_dec_unless_last(%p)\n\
                 \x20   %z = const.i64 0\n\
                 \x20   %go = icmp.ne.i1 %last, %z\n\
                 \x20   br %go, drain_init(), done()\n\
                 drain_init():\n\
                 \x20   %slot = stack_slot.noescape.ptr<as0> 8, align 8\n\
                 \x20   jmp drain_loop()\n\
                 drain_loop():\n\
                 \x20   %has = call.i64 @kova_taut_chan_drain_next(%p, %slot)\n\
                 \x20   %ok = icmp.ne.i1 %has, %z\n\
                 \x20   br %ok, drain_body(), do_dec()\n\
                 drain_body():\n\
                 \x20   %ev = load.ptr<as0> %slot, align 8\n\
                 \x20   call.void @{}(%ev)\n\
                 \x20   jmp drain_loop()\n\
                 do_dec():\n\
                 \x20   call.void @kova_taut_rc_dec(%p)\n\
                 \x20   jmp done()\n\
                 done():\n\
                 \x20   ret\n\
                 }}",
                chelper, ehelper
            );
        }
        for elem_key in &closed_pop_lists {
            if let Some((ehelper, _)) = self.elem_drop_helper_and_work_key(elem_key) {
                let phelper = Self::pop_drop_list_helper_name(elem_key);
                super::kir_bridge::emit_pop_drop_list_helper(
                    out,
                    extern_decls,
                    &phelper,
                    &ehelper,
                    elem_key.starts_with(LIST_DROP_KEY_PREFIX)
                        || elem_key.starts_with(CHAN_DROP_KEY_PREFIX),
                );
            }
        }
        for en in &closed_enums {
            if let Some(edesc) = self.enum_descriptors.get(en) {
                need_libc_free = true;
                if edesc.variant_arms.iter().any(|(_, ds)| {
                    ds.iter()
                        .any(|(_, k)| matches!(k, super::rc_cleanup::EnumPayloadDropKind::Cow))
                }) {
                    need_rc_dec = true;
                }
                super::rc_cleanup::emit_enum_drop_helper(edesc, self, &self.enum_descriptors, out);
            }
        }
        if !closed_chans.is_empty() {
            extern_decls.insert(
                "kova_taut_rc_dec_unless_last".to_string(),
                "extern fn @kova_taut_rc_dec_unless_last(ptr<as0>) -> (i64) cc(c)".to_string(),
            );
            extern_decls.insert(
                "kova_taut_chan_drain_next".to_string(),
                "extern fn @kova_taut_chan_drain_next(ptr<as0>, ptr<as0>) -> (i64) cc(c)".to_string(),
            );
        }
        if need_rc_dec {
            extern_decls.insert(
                "kova_taut_rc_dec".to_string(),
                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
            );
        }
        if need_libc_free {
            extern_decls.insert(
                "kova_taut_libc_free".to_string(),
                "extern fn @kova_taut_libc_free(ptr<as0>) -> () cc(c)".to_string(),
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
    pre_promoted_cow_bparams: &super::rc_cleanup::PrePromotedCowBlockParams,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &super::flat_enum::FlatEnumRegistry,
    record_drop_graph: &RecordDropGraph,
    _fresh_enum_return_fns: &BTreeSet<String>,
    flat_pod_boxed_loads: &BTreeSet<MirVal>,
    stack_only_flat_vals: &BTreeSet<MirVal>,
    first_bb_is_targeted: bool,
    allow_owned_value_params: bool,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> Result<(MirPerceusPlan, Vec<String>), String> {
    if !uses_taut_rt {
        return Ok((MirPerceusPlan::default(), Vec::new()));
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
    let is_rc_rec_or_enum = |tn: Option<&str>| -> bool {
        !is_rc_buf(tn) && layouts.is_known_heap_record_or_enum(tn, unboxed_scalar_records)
    };

    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut local_has_non_stack_store: BTreeSet<String> = BTreeSet::new();
    let mut mutated_locals: BTreeSet<String> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                load_local_of.insert(*dst, name.clone());
            }
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    mutated_locals.insert(name.clone());
                    if !stack_only_flat_vals.contains(val) {
                        local_has_non_stack_store.insert(name.clone());
                    }
                }
                MirInst::FieldStore { target, .. } => {
                    if let Some(ln) = load_local_of.get(target) {
                        mutated_locals.insert(ln.clone());
                        local_has_non_stack_store.insert(ln.clone());
                    }
                }
                MirInst::MethodCall {
                    dst,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if let Some(sn) = inout_slot {
                        mutated_locals.insert(sn.clone());
                        local_has_non_stack_store.insert(sn.clone());
                    }
                    if let Some((sn, _)) = inout_field {
                        mutated_locals.insert(sn.clone());
                        local_has_non_stack_store.insert(sn.clone());
                    }
                    if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in pairs {
                            mutated_locals.insert(sn.clone());
                            local_has_non_stack_store.insert(sn.clone());
                        }
                    }
                }
                MirInst::Call { dst, .. } => {
                    if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in pairs {
                            mutated_locals.insert(sn.clone());
                            local_has_non_stack_store.insert(sn.clone());
                        }
                    }
                }
                _ => {}
            }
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
        edge_shared_record_args: mvs_cow
            .edge_mark_rec_shared
            .values()
            .flatten()
            .chain(pre_promoted_cow_bparams.jump_edge_cow_rc_inc.values().flatten())
            .chain(
                pre_promoted_cow_bparams
                    .branch_edge_cow_rc_inc
                    .values()
                    .flat_map(|(t, e)| t.iter().chain(e.iter())),
            )
            .copied()
            .collect(),
        rec_rc_mode: true,
        ..MirPerceusEnv::default()
    };
    let mut mutated_borrowed_rec_params: Vec<String> = Vec::new();
    let inout_set: BTreeSet<usize> = f.inout_params.iter().copied().collect();
    if !first_bb_is_targeted {
        if allow_owned_value_params
            && let Some(fsig) = sigs.get(&f.name)
            && !super::validate::is_non_escaping_readonly_sig(fsig)
        {
            for (pi, (pname, _)) in f.params.iter().enumerate() {
                if !fsig.inout_indices.contains(&pi)
                    && fsig.params.get(pi) == Some(&KirScalar::Ptr)
                    && !fsig.param_is_non_escaping_ro(pi)
                    && !fsig.param_returns_raw_ptr(pi)
                    && !fsig.param_escapes_raw_ptr(pi)
                    && is_rc_buf(local_ty_names.get(pname).map(String::as_str))
                {
                    env.owned_value_params.insert(pname.clone());
                }
            }
        }
        // Any non-`inout` heap-record/boxed-enum param mutated inside `f` acquires `+1` via
        // entry `@kova_taut_rec_rc_inc` so CoW/overwrite/exit drops stay 100% balanced.
        for (pi, (pname, _)) in f.params.iter().enumerate() {
            if !inout_set.contains(&pi)
                && local_tys.get(pname) == Some(&KirScalar::Ptr)
                && mutated_locals.contains(pname)
                && is_rc_rec_or_enum(local_ty_names.get(pname).map(String::as_str))
            {
                env.owned_value_params.insert(pname.clone());
                mutated_borrowed_rec_params.push(pname.clone());
            }
        }
    }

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
    // `inout` params of heap-record / boxed-enum type are managed directly by `RecRcPlan`
    // (`inplace_unmanaged_field_stores` + `is_inout_rec_reassign` in `lower.rs`), NEVER by
    // `perceus_plan.overwrite_drop_locals` or `dead_move_zero_sites` (prevents double-drop!).
    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi)
            && is_rc_rec_or_enum(local_ty_names.get(pname).map(String::as_str))
        {
            env.excluded_locals.insert(pname.clone());
        }
    }

    // Under true Perceus RC, EVERY by-value (non-`inout`) heap-record & boxed-enum call argument
    // is borrowed (excluding container-consuming ops like `push`, `__make_closure`, `__cell_*`).
    let is_rec_enum_arg = |v: MirVal| -> bool {
        let tn = load_local_of
            .get(&v)
            .and_then(|ln| local_ty_names.get(ln))
            .or_else(|| val_ty_names.get(&v))
            .map(String::as_str);
        is_rc_rec_or_enum(tn)
    };
    let is_consuming_builtin = |callee: &str| -> bool {
        matches!(
            callee,
            "push" | "list_push" | "__make_closure" | "__cell_new" | "__cell_set"
        )
    };
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::Call { dst, callee, args, .. } => {
                    let is_flat_val_copy_push = callee == "push"
                        && args.len() == 2
                        && val_ty_names.get(&args[0]).map(String::as_str).is_some_and(|lt| {
                            flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta).is_some()
                                || flat_enums.is_flat_enum_list(Some(lt))
                        });
                    let wb_locals: BTreeSet<&str> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().map(|(_, s)| s.as_str()).collect())
                        .unwrap_or_default();
                    for (ai, a) in args.iter().enumerate() {
                        let is_inout_a = sigs
                            .get(callee)
                            .is_some_and(|csig| csig.inout_indices.contains(&ai))
                            || load_local_of
                                .get(a)
                                .is_some_and(|ln| wb_locals.contains(ln.as_str()));
                        let unsafe_raw = sigs
                            .get(callee)
                            .is_some_and(|csig| csig.param_unsafe_raw_ptr(ai));
                        let rec_borrowed = !is_inout_a
                            && !unsafe_raw
                            && is_rec_enum_arg(*a)
                            && (!is_consuming_builtin(callee) || is_flat_val_copy_push);
                        let is_non_consuming_builtin_arg =
                            (matches!(callee.as_str(), "list_filled" | "List.filled") && ai == 1)
                                || (!sigs.contains_key(callee)
                                    && matches!(
                                        super::borrow_release::classify_borrow_inst(inst),
                                        Some(super::borrow_release::BorrowInstKind::RawPtrDerive {
                                            parent,
                                            ..
                                        }) if parent == *a
                                    ));
                        let ro = !unsafe_raw
                            && (is_readonly_builtin_name(callee)
                                || super::reclaim::builtin_arg_is_non_escaping_ro(callee, ai)
                                || is_non_consuming_builtin_arg
                                || (is_flat_val_copy_push && ai == 1)
                                || rec_borrowed
                                || (!is_inout_a
                                    && sigs.get(callee).is_some_and(|csig| {
                                        csig.uses_borrowed_cow_params
                                            || super::validate::is_non_escaping_readonly_sig(csig)
                                            || csig.param_is_non_escaping_ro(ai)
                                            || csig.param_pure_returns_raw_ptr(ai)
                                    })));
                        if ro {
                            env.non_escaping_ro_call_args.insert((bb.id, ii, ai));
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
                    let msig = resolve_method_sig(
                        sigs,
                        val_ty_names.get(receiver).map(String::as_str),
                        method,
                    );
                    let mut wb_locals: BTreeSet<&str> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().map(|(_, s)| s.as_str()).collect())
                        .unwrap_or_default();
                    if let Some(s) = inout_slot {
                        wb_locals.insert(s.as_str());
                    }
                    if let Some((s, _)) = inout_field {
                        wb_locals.insert(s.as_str());
                    }
                    let recv_is_inout = inout_slot.is_some()
                        || inout_field.is_some()
                        || msig.is_some_and(|s| s.inout_indices.contains(&0))
                        || load_local_of
                            .get(receiver)
                            .is_some_and(|ln| wb_locals.contains(ln.as_str()));
                    let recv_ro = !recv_is_inout
                        && !msig.is_some_and(|s| s.param_unsafe_raw_ptr(0))
                        && (is_readonly_method_name(method)
                            || (msig.is_none()
                                && super::reclaim::builtin_method_arg_is_non_escaping_ro(method, 0))
                            || is_rec_enum_arg(*receiver)
                            || msig.is_some_and(|s| {
                                s.uses_borrowed_cow_params
                                    || super::validate::is_non_escaping_readonly_sig(s)
                                    || s.param_is_non_escaping_ro(0)
                                    || s.param_pure_returns_raw_ptr(0)
                            }));
                    if recv_ro {
                        env.non_escaping_ro_call_args.insert((bb.id, ii, 0));
                    }
                    let is_flat_val_copy_push = method == "push"
                        && args.len() == 1
                        && val_ty_names.get(receiver).map(String::as_str).is_some_and(|lt| {
                            flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta).is_some()
                                || flat_enums.is_flat_enum_list(Some(lt))
                        });
                    for (ai, a) in args.iter().enumerate() {
                        let arg_is_inout = msig.is_some_and(|s| s.inout_indices.contains(&(1 + ai)))
                            || load_local_of
                                .get(a)
                                .is_some_and(|ln| wb_locals.contains(ln.as_str()));
                        let rec_borrowed = !arg_is_inout
                            && is_rec_enum_arg(*a)
                            && (method != "push" || is_flat_val_copy_push);
                        let aro = !msig.is_some_and(|s| s.param_unsafe_raw_ptr(1 + ai))
                            && (is_readonly_method_name(method)
                                || (msig.is_none()
                                    && super::reclaim::builtin_method_arg_is_non_escaping_ro(
                                        method,
                                        1 + ai,
                                    ))
                                || (is_flat_val_copy_push && ai == 0)
                                || rec_borrowed
                                || (!arg_is_inout
                                    && msig.is_some_and(|s| {
                                        s.uses_borrowed_cow_params
                                            || super::validate::is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(1 + ai)
                                            || s.param_pure_returns_raw_ptr(1 + ai)
                                    })));
                        if aro {
                            env.non_escaping_ro_call_args.insert((bb.id, ii, 1 + ai));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    for (name, &lty) in local_tys {
        if lty != KirScalar::Ptr || name.starts_with("__mir_rmw_") {
            continue;
        }
        let tn = local_ty_names.get(name).map(String::as_str);
        if is_rc_buf(tn) {
            env.local_own_kind
                .insert(name.clone(), MirOwnKind::CowContainer);
        } else if let Some(desc) = record_drop_graph.descriptor_for(tn) {
            env.local_own_kind.insert(
                name.clone(),
                MirOwnKind::OwnedRecord(desc.canonical_name.clone()),
            );
        } else if let Some(ekey) = record_drop_graph.enum_drop_key_for(tn) {
            env.local_own_kind
                .insert(name.clone(), MirOwnKind::OwnedRecord(ekey));
        } else if (record_drop_graph.is_flat_shell_record(tn)
            || layouts.is_known_heap_record_or_enum(tn, unboxed_scalar_records))
            && local_has_non_stack_store.contains(name)
        {
            // Keep stack-only flat-POD locals (e.g. `let ins = ops[pc]` in `wasmvm`) out of
            // `perceus_plan` so hot loops stay 100% SROA/LICM clean with 0 flat-shell drops.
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
    Ok((plan, mutated_borrowed_rec_params))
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
        for pname in inout_param_names
            .keys()
            .chain(f.params.iter().map(|(pn, _)| pn))
        {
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
    let _ = (used_bcast, keep_reg);
    match kind {
        MirOwnKind::CowContainer => {
            let old_s = next_tmp("olds");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", old_s, sreg);
            if let Some(elem_key) = record_drop_graph.list_elem_rec_key(slot_ty_name, flat_pod_enabled) {
                needed_rec_drop_helpers.insert(RecordDropGraph::list_drop_root_key(&elem_key));
                let lhelper = RecordDropGraph::list_drop_helper_name(&elem_key);
                let _ = writeln!(body_out, "    call.void @{}({})", lhelper, old_s);
            } else if let Some(elem_key) = record_drop_graph.chan_elem_drop_key(slot_ty_name, flat_pod_enabled) {
                needed_rec_drop_helpers.insert(RecordDropGraph::chan_drop_root_key(&elem_key));
                let chelper = RecordDropGraph::chan_drop_helper_name(&elem_key);
                let _ = writeln!(body_out, "    call.void @{}({})", chelper, old_s);
            } else {
                extern_decls.insert(
                    "kova_taut_rc_dec".to_string(),
                    "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec({})", old_s);
            }
        }
        MirOwnKind::OwnedRecord(rec_name) => {
            let helper_name = if let Some(desc) = record_drop_graph.descriptors.get(rec_name) {
                desc.helper_name.as_str()
            } else if let Some(edesc) = record_drop_graph.enum_descriptors.get(rec_name) {
                edesc.helper_name.as_str()
            } else {
                return;
            };
            needed_rec_drop_helpers.insert(rec_name.clone());
            let old_s = next_tmp("oldr");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", old_s, sreg);
            let _ = writeln!(body_out, "    call.void @{}({})", helper_name, old_s);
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
        let mut fs_dsts: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst
                    && name == lname
                {
                    lvals.insert(*dst);
                } else if let MirInst::FieldStore { dst, .. } = inst {
                    fs_dsts.insert(*dst);
                }
            }
        }
        let mut fs_non_self_store: BTreeSet<MirVal> = BTreeSet::new();
        if !fs_dsts.is_empty() {
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::StoreLocal { name, .. } = inst
                        && name == lname
                    {
                        continue;
                    }
                    super::ssa_opt::visit_inst_uses(inst, |v| {
                        if fs_dsts.contains(&v) {
                            fs_non_self_store.insert(v);
                        }
                    });
                }
                super::ssa_opt::visit_term_uses(&bb.term, |v| {
                    if fs_dsts.contains(&v) {
                        fs_non_self_store.insert(v);
                    }
                });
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
                    MirInst::FieldStore { dst, target, val, .. } => {
                        if lvals.contains(val)
                            || (lvals.contains(target) && fs_non_self_store.contains(dst))
                        {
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
                            let is_cow_rec = matches!(kind, MirOwnKind::OwnedRecord(rn) if rn != FLAT_SHELL_DROP_KEY);
                            let is_ro = is_readonly_builtin_name(callee)
                                || super::reclaim::builtin_arg_is_non_escaping_ro(callee, ai)
                                || sigs.get(callee).is_some_and(|csig| {
                                    (!csig.inout_indices.contains(&ai)
                                        && csig.uses_borrowed_cow_params
                                        && !csig.param_unsafe_raw_ptr(ai))
                                        || super::validate::is_non_escaping_readonly_sig(csig)
                                        || csig.param_is_non_escaping_ro(ai)
                                        || (is_cow_rec && csig.param_is_shell_non_escaping_ro(ai))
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
                            let is_cow_rec = matches!(kind, MirOwnKind::OwnedRecord(rn) if rn != FLAT_SHELL_DROP_KEY);
                            let is_ro = inout_slot.is_none()
                                && inout_field.is_none()
                                && (is_readonly_method_name(method)
                                    || msig.is_some_and(|s| {
                                        super::validate::is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(0)
                                            || (is_cow_rec && s.param_is_shell_non_escaping_ro(0))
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
                            let is_cow_rec = matches!(kind, MirOwnKind::OwnedRecord(rn) if rn != FLAT_SHELL_DROP_KEY);
                            let is_ro = is_readonly_method_name(method)
                                || msig.is_some_and(|s| {
                                    super::validate::is_non_escaping_readonly_sig(s)
                                        || s.param_is_non_escaping_ro(1 + ai)
                                        || (is_cow_rec && s.param_is_shell_non_escaping_ro(1 + ai))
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
    fresh_cow_return_fns: &BTreeSet<String>,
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
    let stack_arr_init_set: BTreeSet<MirVal> = stack_arrays.init_allocs.keys().copied().collect();
    let mut fresh_cow_inits: BTreeSet<MirVal> = BTreeSet::new();
    let mut stores_by_local: BTreeMap<String, Vec<(taut_mir::BlockId, MirVal)>> = BTreeMap::new();
    let mut loads_by_local: BTreeMap<String, BTreeSet<MirVal>> = BTreeMap::new();
    let mut succs: BTreeMap<taut_mir::BlockId, Vec<taut_mir::BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let Some(dv) = super::rc_cleanup::inst_produces_fresh_cow(
                inst,
                val_ty_names,
                fresh_cow_return_fns,
                &stack_arr_init_set,
            ) {
                fresh_cow_inits.insert(dv);
            }
            match inst {
                MirInst::ConstText { dst, .. } => {
                    fresh_cow_inits.insert(*dst);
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
            || matches!(
                strip_type_generics(tn).as_str(),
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
            );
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
        if stores.len() != 1 || !fresh_cow_inits.contains(&stores[0].1) || can_reach_self(stores[0].0) {
            continue;
        }
        let empty = BTreeSet::new();
        let lvals = loads_by_local.get(lname).unwrap_or(&empty);
        let mut safe = true;
        'blk: for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::BinOp { op, lhs, rhs, .. }
                        if matches!(
                            op.as_str(),
                            "Concat" | "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge"
                        ) && (lvals.contains(lhs) || lvals.contains(rhs)) => {}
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
                                || super::reclaim::builtin_arg_is_non_escaping_ro(callee, ai)
                                || sigs.get(callee).is_some_and(|csig| {
                                    (!csig.inout_indices.contains(&ai)
                                        && csig.uses_borrowed_cow_params
                                        && !csig.param_unsafe_raw_ptr(ai))
                                        || super::validate::is_non_escaping_readonly_sig(csig)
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
                                    || super::rc_cleanup::is_fresh_cow_method(method)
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
                            let arg_ro_builtin = matches!(
                                method.as_str(),
                                "append" | "append_range" | "push_text" | "write_text" | "extend"
                            ) && ai == 0;
                            let is_ro = is_readonly_method_name(method)
                                || arg_ro_builtin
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
