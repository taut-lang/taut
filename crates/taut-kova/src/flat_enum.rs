//! Flat `List[Enum]` (Pure-Unit & Small Fixed-Scalar-Payload), Packed `TAG_LIST_FLAT_POD`
//! Layouts (`Instr` 40B -> 24B, `VSlot` 64B -> 56B), and Dead Unpacked Tuple Reclamation.
//!
//! All representations here are strictly fail-closed:
//! - Pure-unit enums (`FlatEnumKind::Unit`): stored as contiguous 4-byte `i32` tags inside
//!   `TAG_LIST_FLAT_I32` (`tag = 19`), materialized back to `.rodata` pointers via O(1)
//!   arithmetic on `@__kova_enum_unit_pool` (ZERO heap allocations, ZERO drops!).
//! - Small fixed-scalar-payload enums (`FlatEnumKind::ScalarPayload`, `<= 3` scalar payload
//!   fields, `nwords = 1 + max_fields <= 4`): stored inline inside `TAG_LIST_FLAT_POD`
//!   (`tag = 21`, `nwords * 8` bytes/element) with a per-enum `uint8_t` variant-word table so
//!   shorter/unit variants never over-read memory (100% ASan+UBSan safe!).
//! - Packed `TAG_LIST_FLAT_POD` records: narrows `Bool`/`Int8`/`UInt8`/`Int16`/`UInt16`/
//!   `Int32`/`UInt32`/`Float32` fields to C-aligned compact offsets (padded to 8B stride),
//!   reusing existing `__kova_mk_flat_pod_push_<stride_words>` microkernels and zero-copy
//!   narrow loads on `borrowed_flat_loads`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::microkernel::MicrokernelSet;
use super::prep::KovaProgramMeta;
use super::ssa_opt::{visit_inst_uses, visit_term_uses};
use super::types::*;

/// Compact representation kind for an eligible `List[Enum]`.
#[derive(Debug, Clone)]
pub(crate) enum FlatEnumKind {
    /// Every variant has 0 payload fields -> 4-byte `i32` tag in `TAG_LIST_FLAT_I32` (`tag = 19`).
    Unit,
    /// At least 1 variant has 1..=3 pure-scalar payload fields -> contiguous `nwords * 8` bytes
    /// in `TAG_LIST_FLAT_POD` (`tag = 21`), with `tag_words[tag] = 1 + variant_fields`.
    ScalarPayload {
        nwords: usize,
        table_sym: String,
        tag_words: Vec<u8>,
    },
}

/// Module-wide fail-closed registry of enums eligible for flat `List[Enum]` storage.
#[derive(Debug, Default)]
pub(crate) struct FlatEnumRegistry {
    /// Enum canonical/short name -> flat storage kind.
    pub(crate) enabled: BTreeMap<String, FlatEnumKind>,
    /// Maximum tag value across all variants in `LayoutTables` (size of `@__kova_enum_unit_pool`).
    pub(crate) max_unit_tag: usize,
    /// Set to `true` whenever any function references `@__kova_enum_unit_pool`.
    pub(crate) needs_unit_pool: bool,
    /// Table symbols (`@__kova_enum_tw_<E>`) actually referenced by emitted KIR.
    pub(crate) used_tables: BTreeMap<String, Vec<u8>>,
}

impl FlatEnumRegistry {
    pub(crate) fn lookup_list_elem(&self, list_ty_name: Option<&str>) -> Option<&FlatEnumKind> {
        let tn = list_ty_name?;
        let elem = extract_generic_arg(tn, "List", 0)?;
        if let Some(k) = self.enabled.get(&elem) {
            return Some(k);
        }
        let short = strip_type_generics(&elem);
        self.enabled.get(&short)
    }

    pub(crate) fn is_flat_enum_list(&self, list_ty_name: Option<&str>) -> bool {
        self.lookup_list_elem(list_ty_name).is_some()
    }

    pub(crate) fn is_scalar_payload_list(&self, list_ty_name: Option<&str>) -> bool {
        matches!(
            self.lookup_list_elem(list_ty_name),
            Some(FlatEnumKind::ScalarPayload { .. })
        )
    }

    pub(crate) fn mark_unit_pool_used(&mut self) {
        self.needs_unit_pool = true;
    }

    pub(crate) fn mark_table_used(&mut self, sym: &str, bytes: &[u8]) {
        self.used_tables
            .entry(sym.to_string())
            .or_insert_with(|| bytes.to_vec());
    }

    /// Emit `@__kova_enum_unit_pool` and any referenced `@__kova_enum_tw_*` blobs into `data_blobs`.
    pub(crate) fn emit_data_blobs(&self, data_blobs: &mut Vec<(String, Vec<u8>)>) {
        if self.needs_unit_pool {
            let count = (self.max_unit_tag + 1).max(1);
            let mut blob = Vec::with_capacity(count * 16);
            for tag in 0..count {
                blob.extend_from_slice(&0i64.to_le_bytes());
                blob.extend_from_slice(&(tag as i64).to_le_bytes());
            }
            data_blobs.push(("__kova_enum_unit_pool".to_string(), blob));
        }
        for (sym, bytes) in &self.used_tables {
            data_blobs.push((sym.clone(), bytes.clone()));
        }
    }
}

fn is_pure_non_rc_scalar_ty(ty_s: &str, meta: &KovaProgramMeta) -> bool {
    let t = ty_s.trim();
    let short = t.rsplit('.').next().unwrap_or(t);
    matches!(
        short,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "ISize"
            | "USize"
            | "Bool"
            | "Float"
            | "Float32"
            | "Float64"
            | "Char"
    ) || meta.int_scalar_types.contains(t)
        || meta.int_scalar_types.contains(short)
}

fn sanitize_sym_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn flat_enum_key_of_list_ty(tn: &str, cands: &BTreeMap<String, FlatEnumKind>) -> Option<String> {
    let elem = extract_generic_arg(tn, "List", 0)?;
    if cands.contains_key(&elem) {
        return Some(elem);
    }
    let short = strip_type_generics(&elem);
    if cands.contains_key(&short) {
        return Some(short);
    }
    None
}

/// Module-wide fail-closed eligibility analysis for flat `List[Enum]` (both pure-unit and small
/// fixed-scalar-payload enums). Mirrors `compute_flat_pod_enabled` so mixed/generic/erased uses
/// cleanly fall back to boxed `List[Ptr]`.
pub(crate) fn compute_flat_enum_registry(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> FlatEnumRegistry {
    let mut reg = FlatEnumRegistry::default();
    if !uses_taut_rt {
        return reg;
    }
    let Some(m) = meta else {
        return reg;
    };
    if m.enum_variant_fields.is_empty() {
        return reg;
    }

    let max_tag = layouts
        .variant_tag
        .values()
        .copied()
        .filter(|&t| t >= 0)
        .max()
        .unwrap_or(0) as usize;
    reg.max_unit_tag = max_tag;
    // Keep unit pool compact (< 64 KB).
    if max_tag > 4095 {
        return reg;
    }

    // Group declared variants by enum name.
    let mut by_enum: BTreeMap<String, Vec<(String, Vec<String>)>> = BTreeMap::new();
    for ((ename, vname), vfields) in &m.enum_variant_fields {
        let base = strip_type_generics(ename);
        if matches!(base.as_str(), "Option" | "Result") {
            continue;
        }
        if m.int_scalar_types.contains(ename) || m.int_scalar_types.contains(&base) {
            continue;
        }
        by_enum
            .entry(ename.clone())
            .or_default()
            .push((vname.clone(), vfields.clone()));
    }

    let mut candidates: BTreeMap<String, FlatEnumKind> = BTreeMap::new();
    for (ename, variants) in &by_enum {
        if variants.is_empty() {
            continue;
        }
        let max_fields = variants.iter().map(|(_, fs)| fs.len()).max().unwrap_or(0);
        if max_fields > 3 {
            continue;
        }
        let all_scalar = variants
            .iter()
            .all(|(_, fs)| fs.iter().all(|ft| is_pure_non_rc_scalar_ty(ft, m)));
        if !all_scalar {
            continue;
        }
        // Check whether every variant appearing in MIR has a non-negative tag in `layouts`.
        let kind = if max_fields == 0 {
            FlatEnumKind::Unit
        } else {
            let nwords = 1 + max_fields;
            let mut tag_words = vec![1u8; max_tag + 1];
            let mut ok = true;
            for (vname, fs) in variants {
                if let Some(&t) = layouts.variant_tag.get(vname) {
                    if t < 0 || (t as usize) > max_tag {
                        ok = false;
                        break;
                    }
                    tag_words[t as usize] = (1 + fs.len()) as u8;
                }
            }
            if !ok {
                continue;
            }
            let short = ename.rsplit('.').next().unwrap_or(ename);
            FlatEnumKind::ScalarPayload {
                nwords,
                table_sym: format!("__kova_enum_tw_{}", sanitize_sym_ident(short)),
                tag_words,
            }
        };
        let short = ename.rsplit('.').next().unwrap_or(ename).to_string();
        candidates.insert(ename.clone(), kind.clone());
        candidates.entry(short).or_insert(kind);
    }

    // Seed only enums actually appearing inside some `List[E]` in the reachable module.
    let mut active: BTreeMap<String, FlatEnumKind> = BTreeMap::new();
    for (_, _, val_ty_names, local_ty_names) in inferred_funcs {
        for tn in val_ty_names.values().chain(local_ty_names.values()) {
            if let Some(ek) = flat_enum_key_of_list_ty(tn, &candidates) {
                if let Some(kind) = candidates.get(&ek) {
                    active.insert(ek, kind.clone());
                }
            }
        }
    }
    if active.is_empty() {
        return reg;
    }

    let list_of_flat = |tn: &str, act: &BTreeMap<String, FlatEnumKind>| -> Option<String> {
        extract_generic_arg(tn, "List", 0).and_then(|inner| flat_enum_key_of_list_ty(&inner, act))
    };
    let rec_field_flat = |rname: &str, fname: &str, act: &BTreeMap<String, FlatEnumKind>| -> Option<String> {
        let base = strip_type_generics(rname);
        let fields = m.record_fields.get(rname).or_else(|| m.record_fields.get(&base))?;
        let (_, fty) = fields.iter().find(|(n, _)| n == fname)?;
        flat_enum_key_of_list_ty(fty, act)
    };
    let enum_slot_flat = |enum_tn: &str, variant: &str, fi: usize, act: &BTreeMap<String, FlatEnumKind>| -> Option<String> {
        let base = strip_type_generics(enum_tn);
        let slot_ty = if base == "Option" && variant == "Some" && fi == 0 {
            extract_generic_arg(enum_tn, "Option", 0)
        } else if base == "Result" && variant == "Ok" && fi == 0 {
            extract_generic_arg(enum_tn, "Result", 0)
        } else if base == "Result" && variant == "Err" && fi == 0 {
            extract_generic_arg(enum_tn, "Result", 1)
        } else {
            m.enum_variant_fields
                .get(&(base, variant.to_string()))
                .and_then(|fs| fs.get(fi))
                .cloned()
        };
        slot_ty.and_then(|t| flat_enum_key_of_list_ty(&t, act))
    };

    let mut changed = true;
    while changed && !active.is_empty() {
        changed = false;
        let mut to_remove: Vec<String> = Vec::new();
        for (fi, f) in funcs.iter().enumerate() {
            let (val_tys, _, val_ty_names, local_ty_names) = &inferred_funcs[fi];
            let val_flat = |v: &MirVal, act: &BTreeMap<String, FlatEnumKind>| -> Option<String> {
                val_ty_names
                    .get(v)
                    .and_then(|tn| flat_enum_key_of_list_ty(tn, act))
            };
            let val_list_of = |v: &MirVal, act: &BTreeMap<String, FlatEnumKind>| -> Option<String> {
                val_ty_names.get(v).and_then(|tn| list_of_flat(tn, act))
            };
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocList { dst, elems } => {
                            let dst_nested = val_list_of(dst, &active);
                            for ev in elems {
                                if let Some(k) = val_flat(ev, &active)
                                    && dst_nested.as_deref() != Some(k.as_str())
                                {
                                    to_remove.push(k);
                                }
                            }
                            if let Some(k) = val_flat(dst, &active) {
                                for ev in elems {
                                    if val_tys.get(ev).copied() != Some(KirScalar::Ptr) {
                                        to_remove.push(k.clone());
                                    }
                                }
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            let lr = local_ty_names
                                .get(name)
                                .and_then(|tn| flat_enum_key_of_list_ty(tn, &active));
                            let vr = val_flat(val, &active);
                            if lr != vr {
                                if let Some(k) = lr { to_remove.push(k); }
                                if let Some(k) = vr { to_remove.push(k); }
                            }
                        }
                        MirInst::LoadIndex { dst, target, .. } => {
                            if let Some(k) = val_flat(target, &active) {
                                if val_tys.get(dst).copied() != Some(KirScalar::Ptr) {
                                    to_remove.push(k);
                                }
                            } else if let Some(k) = val_list_of(target, &active)
                                && val_flat(dst, &active).as_deref() != Some(k.as_str())
                            {
                                to_remove.push(k);
                            }
                        }
                        MirInst::StoreIndex { target, val, .. } => {
                            let tr = local_ty_names
                                .get(target)
                                .and_then(|tn| flat_enum_key_of_list_ty(tn, &active));
                            let t_nested = local_ty_names
                                .get(target)
                                .and_then(|tn| list_of_flat(tn, &active));
                            if let Some(k) = tr {
                                if val_tys.get(val).copied() != Some(KirScalar::Ptr) {
                                    to_remove.push(k);
                                }
                            } else if let Some(k) = t_nested {
                                if val_flat(val, &active).as_deref() != Some(k.as_str()) {
                                    to_remove.push(k);
                                }
                            } else if let Some(k) = val_flat(val, &active) {
                                to_remove.push(k);
                            }
                        }
                        MirInst::AllocTuple { elems, .. } => {
                            for ev in elems {
                                if let Some(k) = val_flat(ev, &active) {
                                    to_remove.push(k);
                                }
                            }
                        }
                        MirInst::AllocRecord { record, fields, .. } => {
                            for (fname, fv) in fields {
                                let exp = rec_field_flat(record, fname, &active);
                                let got = val_flat(fv, &active);
                                if exp != got {
                                    if let Some(k) = exp { to_remove.push(k); }
                                    if let Some(k) = got { to_remove.push(k); }
                                }
                            }
                        }
                        MirInst::FieldStore { target, field, val, .. } => {
                            let exp = val_ty_names
                                .get(target)
                                .and_then(|tn| rec_field_flat(tn, field, &active));
                            let got = val_flat(val, &active);
                            if exp != got {
                                if let Some(k) = exp { to_remove.push(k); }
                                if let Some(k) = got { to_remove.push(k); }
                            }
                        }
                        MirInst::FieldLoad { dst, target, field, .. } => {
                            if let Some(k) = val_ty_names
                                .get(target)
                                .and_then(|tn| rec_field_flat(tn, field, &active))
                                && val_flat(dst, &active).as_deref() != Some(k.as_str())
                            {
                                to_remove.push(k);
                            }
                        }
                        MirInst::AllocEnum { dst, variant, fields, .. } => {
                            let dst_tn = val_ty_names.get(dst).map(String::as_str);
                            for (ei, fv) in fields.iter().enumerate() {
                                let exp = dst_tn.and_then(|tn| enum_slot_flat(tn, variant, ei, &active));
                                let got = val_flat(fv, &active);
                                if exp != got {
                                    if let Some(k) = exp { to_remove.push(k); }
                                    if let Some(k) = got { to_remove.push(k); }
                                }
                            }
                        }
                        MirInst::EnumFieldLoad { dst, target, index, .. } => {
                            if let Some(ttn) = val_ty_names.get(target) {
                                let base = strip_type_generics(ttn);
                                if base == "Option" && *index == 0 {
                                    if let Some(k) = extract_generic_arg(ttn, "Option", 0)
                                        .and_then(|t| flat_enum_key_of_list_ty(&t, &active))
                                        && val_flat(dst, &active).as_deref() != Some(k.as_str())
                                    {
                                        to_remove.push(k);
                                    }
                                } else if base == "Result" && *index == 0 {
                                    let ok_k = extract_generic_arg(ttn, "Result", 0)
                                        .and_then(|t| flat_enum_key_of_list_ty(&t, &active));
                                    let err_k = extract_generic_arg(ttn, "Result", 1)
                                        .and_then(|t| flat_enum_key_of_list_ty(&t, &active));
                                    if ok_k.is_some() || err_k.is_some() {
                                        let dtn = val_ty_names.get(dst).map(String::as_str);
                                        if dtn.is_none() || dtn.is_some_and(|t| strip_type_generics(t) == "List") {
                                            let got = val_flat(dst, &active);
                                            if got != ok_k && got != err_k {
                                                if let Some(k) = ok_k { to_remove.push(k); }
                                                if let Some(k) = err_k { to_remove.push(k); }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        MirInst::MemStore { val, .. } => {
                            if let Some(k) = val_flat(val, &active) {
                                to_remove.push(k);
                            }
                        }
                        MirInst::BinOp { lhs, rhs, .. } => {
                            if let Some(k) = val_flat(lhs, &active) {
                                to_remove.push(k);
                            }
                            if let Some(k) = val_flat(rhs, &active) {
                                to_remove.push(k);
                            }
                        }
                        MirInst::Call { dst, callee, args, .. } => {
                            let is_builtin_ok = (matches!(
                                callee.as_str(),
                                "len" | "is_empty" | "__mir_len" | "list_pop_shrink" | "list_clear"
                            ) && args.len() == 1)
                                || (matches!(callee.as_str(), "push" | "__mir_push") && args.len() == 2);
                            if is_builtin_ok {
                                if matches!(callee.as_str(), "push" | "__mir_push") {
                                    if let Some(k) = val_flat(&args[0], &active)
                                        && val_tys.get(&args[1]).copied() != Some(KirScalar::Ptr)
                                    {
                                        to_remove.push(k);
                                    }
                                    if let Some(k) = val_flat(&args[1], &active)
                                        && val_list_of(&args[0], &active).as_deref()
                                            != Some(k.as_str())
                                    {
                                        to_remove.push(k);
                                    }
                                }
                            } else if let Some(csig) = sigs.get(callee) {
                                for (ai, a) in args.iter().enumerate() {
                                    let pa = csig
                                        .param_ty_names
                                        .get(ai)
                                        .and_then(|tn| flat_enum_key_of_list_ty(tn, &active));
                                    let aa = val_flat(a, &active);
                                    if pa != aa {
                                        if let Some(k) = pa { to_remove.push(k); }
                                        if let Some(k) = aa { to_remove.push(k); }
                                    }
                                }
                                let ret_k = flat_enum_key_of_list_ty(&csig.ret_ty_name, &active);
                                let dst_k = val_flat(dst, &active);
                                if ret_k != dst_k {
                                    if let Some(k) = ret_k { to_remove.push(k); }
                                    if let Some(k) = dst_k { to_remove.push(k); }
                                }
                            } else {
                                // `List.filled`, `__mir_slice`, `extern "C"`, closures, etc.: fail closed!
                                for a in args {
                                    if let Some(k) = val_flat(a, &active) {
                                        to_remove.push(k);
                                    }
                                }
                                if let Some(k) = val_flat(dst, &active) {
                                    to_remove.push(k);
                                }
                            }
                        }
                        MirInst::MethodCall { dst, receiver, method, args, .. } => {
                            let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                            let recv_k = val_flat(receiver, &active);
                            let recv_nested = val_list_of(receiver, &active);
                            if let Some(k) = &recv_k {
                                if matches!(method.as_str(), "len" | "is_empty" | "clear") {
                                    // Directly supported via tag=19 / tag=21 runtime.
                                } else if method == "push" && args.len() == 1 {
                                    if args
                                        .first()
                                        .and_then(|v| val_tys.get(v).copied())
                                        != Some(KirScalar::Ptr)
                                    {
                                        to_remove.push(k.clone());
                                    }
                                } else if let Some(msig) = resolve_method_sig(sigs, recv_tn, method) {
                                    let p0 = msig
                                        .param_ty_names
                                        .first()
                                        .and_then(|tn| flat_enum_key_of_list_ty(tn, &active));
                                    if p0.as_deref() != Some(k.as_str()) {
                                        to_remove.push(k.clone());
                                    }
                                    let ret_k = flat_enum_key_of_list_ty(&msig.ret_ty_name, &active);
                                    let dst_k = val_flat(dst, &active);
                                    if ret_k != dst_k {
                                        if let Some(rk) = ret_k { to_remove.push(rk); }
                                        if let Some(dk) = dst_k { to_remove.push(dk); }
                                    }
                                } else {
                                    to_remove.push(k.clone());
                                }
                            }
                            for (ai, a) in args.iter().enumerate() {
                                if let Some(k) = val_flat(a, &active) {
                                    if method == "push" && ai == 0 && recv_nested.as_deref() == Some(k.as_str()) {
                                        continue;
                                    }
                                    let ok = resolve_method_sig(sigs, recv_tn, method).is_some_and(|msig| {
                                        msig.param_ty_names
                                            .get(1 + ai)
                                            .and_then(|tn| flat_enum_key_of_list_ty(tn, &active))
                                            .as_deref()
                                            == Some(k.as_str())
                                    });
                                    if !ok {
                                        to_remove.push(k);
                                    }
                                }
                            }
                            if recv_k.is_none()
                                && let Some(k) = val_flat(dst, &active)
                            {
                                let ok = resolve_method_sig(sigs, recv_tn, method).is_some_and(|msig| {
                                    flat_enum_key_of_list_ty(&msig.ret_ty_name, &active).as_deref()
                                        == Some(k.as_str())
                                });
                                if !ok {
                                    to_remove.push(k);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                // Check terminators: Return & BlockParam merges must preserve list type consistency.
                match &bb.term {
                    MirTerminator::Return(Some(rv)) => {
                        let sig_ret = sigs
                            .get(&f.name)
                            .and_then(|s| flat_enum_key_of_list_ty(&s.ret_ty_name, &active));
                        let rv_k = val_flat(rv, &active);
                        if sig_ret != rv_k {
                            if let Some(k) = sig_ret { to_remove.push(k); }
                            if let Some(k) = rv_k { to_remove.push(k); }
                        }
                    }
                    MirTerminator::Jump { target, args } => {
                        if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                            for (a, p) in args.iter().zip(tbb.params.iter()) {
                                let ak = val_flat(a, &active);
                                let pk = val_flat(&p.val, &active);
                                if ak != pk {
                                    if let Some(k) = ak { to_remove.push(k); }
                                    if let Some(k) = pk { to_remove.push(k); }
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
                        for (tgt, al) in [(*then_bb, then_args), (*else_bb, else_args)] {
                            if let Some(tbb) = f.blocks.iter().find(|b| b.id == tgt) {
                                for (a, p) in al.iter().zip(tbb.params.iter()) {
                                    let ak = val_flat(a, &active);
                                    let pk = val_flat(&p.val, &active);
                                    if ak != pk {
                                        if let Some(k) = ak { to_remove.push(k); }
                                        if let Some(k) = pk { to_remove.push(k); }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for k in to_remove {
            let short = strip_type_generics(&k);
            if active.remove(&k).is_some() {
                changed = true;
            }
            if active.remove(&short).is_some() {
                changed = true;
            }
        }
    }

    reg.enabled = active;
    reg
}

/// Emit KIR converting an `i64` unit enum tag register `%tag` into its `.rodata` enum pointer
/// (`ptr_add(@__kova_enum_unit_pool, tag * 16 + 8)` — zero malloc, zero memory loads!).
pub(crate) fn emit_unit_enum_tag_to_ptr(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    tag_reg: &str,
    dst_reg: &str,
    flat_enums: &mut FlatEnumRegistry,
) {
    flat_enums.mark_unit_pool_used();
    let pool = next_tmp("upool");
    let c4 = next_tmp("uc4");
    let sh = next_tmp("ush");
    let c8 = next_tmp("uc8");
    let off = next_tmp("uoff");
    let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @__kova_enum_unit_pool", pool);
    let _ = writeln!(body_out, "    {} = const.i64 4", c4);
    let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, tag_reg, c4);
    let _ = writeln!(body_out, "    {} = const.i64 8", c8);
    let _ = writeln!(body_out, "    {} = add.i64 {}, {}", off, sh, c8);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dst_reg, pool, off);
}

/// Emit `AllocList` for a flat `List[Enum]` (`Unit` -> `tag=19` i32 list; `ScalarPayload` -> `tag=21`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_flat_enum_alloc_list(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    microkernels: &mut MicrokernelSet,
    flat_enums: &mut FlatEnumRegistry,
    kind: &FlatEnumKind,
    dst: MirVal,
    elems: &[MirVal],
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    fresh_temp_enums: &BTreeSet<MirVal>,
) {
    match kind {
        FlatEnumKind::Unit => {
            extern_decls.insert(
                "kova_taut_flat_i32_list_new".to_string(),
                "extern fn @kova_taut_flat_i32_list_new(i64) -> (ptr<as0>) cc(c)".to_string(),
            );
            let cap_r = next_tmp("fecap");
            let mut cur = next_tmp("felst");
            let _ = writeln!(body_out, "    {} = const.i64 {}", cap_r, elems.len().max(8));
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_flat_i32_list_new({})",
                cur, cap_r
            );
            if !elems.is_empty() {
                let mk = microkernels.require("__kova_mk_flat_i32_push");
                for ev in elems {
                    let evp = coerce_reg(
                        body_out,
                        next_tmp,
                        used_bcast,
                        reg_name(*ev),
                        emitted_tys.get(ev).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let tag = next_tmp("fetag");
                    let nxt = next_tmp("felst");
                    let _ = writeln!(body_out, "    {} = load.invariant.i64 {}, align 8", tag, evp);
                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", nxt, mk, cur, tag);
                    cur = nxt;
                }
            }
            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(dst), cur);
        }
        FlatEnumKind::ScalarPayload { nwords, table_sym, tag_words } => {
            flat_enums.mark_table_used(table_sym, tag_words);
            extern_decls.insert(
                "kova_taut_flat_pod_list_new".to_string(),
                "extern fn @kova_taut_flat_pod_list_new(i64) -> (ptr<as0>) cc(c)".to_string(),
            );
            let nw_r = next_tmp("fenw");
            let mut cur = next_tmp("felst");
            let _ = writeln!(body_out, "    {} = const.i64 {}", nw_r, nwords);
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_flat_pod_list_new({})",
                cur, nw_r
            );
            if !elems.is_empty() {
                extern_decls.insert(
                    "kova_taut_flat_enum_push".to_string(),
                    "extern fn @kova_taut_flat_enum_push(ptr<as0>, i64, ptr<as0>, ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                );
                let tbl = next_tmp("fetbl");
                let tlen = next_tmp("fetln");
                let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", tbl, table_sym);
                let _ = writeln!(body_out, "    {} = const.i64 {}", tlen, tag_words.len());
                for ev in elems {
                    let evp = coerce_reg(
                        body_out,
                        next_tmp,
                        used_bcast,
                        reg_name(*ev),
                        emitted_tys.get(ev).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let nxt = next_tmp("felst");
                    let _ = writeln!(
                        body_out,
                        "    {} = call.ptr<as0> @kova_taut_flat_enum_push({}, {}, {}, {}, {})",
                        nxt, cur, nw_r, evp, tbl, tlen
                    );
                    if fresh_temp_enums.contains(ev) {
                        extern_decls.insert(
                            "kova_taut_free_words".to_string(),
                            "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                        );
                        let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", evp);
                    }
                    cur = nxt;
                }
            }
            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(dst), cur);
        }
    }
}

/// Emit `LoadIndex` on a flat `List[Enum]`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_flat_enum_load_index(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    extern_decls: &mut BTreeMap<String, String>,
    flat_enums: &mut FlatEnumRegistry,
    kind: &FlatEnumKind,
    bb_id: u32,
    treg: &str,
    ireg: &str,
    dst: MirVal,
    proved_in_bounds: bool,
    len_is_inv: bool,
) {
    if !proved_in_bounds {
        let sid = *split_counter;
        *split_counter += 1;
        let c16 = next_tmp("c16");
        let lp = next_tmp("lp");
        let ln = next_tmp("ln");
        let ok = next_tmp("ok");
        let ok_lbl = format!("fe_ok_{}_{}", bb_id, sid);
        let oob_lbl = format!("fe_oob_{}_{}", bb_id, sid);
        let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
        let _ = writeln!(body_out, "    {} = const.i64 16", c16);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, treg, c16);
        let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", ok, ireg, ln);
        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", ok, oob_lbl, ok_lbl);
        let _ = writeln!(body_out, "{}():", oob_lbl);
        let _ = writeln!(body_out, "    trap 2");
        let _ = writeln!(body_out, "{}():", ok_lbl);
    }
    match kind {
        FlatEnumKind::Unit => {
            let c40 = next_tmp("fec40");
            let data = next_tmp("fedata");
            let c2 = next_tmp("fec2");
            let sh = next_tmp("fesh");
            let ep = next_tmp("feep");
            let raw32 = next_tmp("feraw");
            let tag64 = next_tmp("fetag");
            let _ = writeln!(body_out, "    {} = const.i64 40", c40);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, treg, c40);
            let _ = writeln!(body_out, "    {} = const.i64 2", c2);
            let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, ireg, c2);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
            let _ = writeln!(body_out, "    {} = load.i32 {}, align 4", raw32, ep);
            let _ = writeln!(body_out, "    {} = zext.i64 {}", tag64, raw32);
            emit_unit_enum_tag_to_ptr(body_out, next_tmp, &tag64, &reg_name(dst), flat_enums);
        }
        FlatEnumKind::ScalarPayload { nwords, table_sym, tag_words } => {
            flat_enums.mark_unit_pool_used();
            flat_enums.mark_table_used(table_sym, tag_words);
            extern_decls.insert(
                "kova_taut_flat_enum_load".to_string(),
                "extern fn @kova_taut_flat_enum_load(ptr<as0>, ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
            );
            let c64 = next_tmp("fec64");
            let data = next_tmp("fedata");
            let eb = next_tmp("feeb");
            let boff = next_tmp("feoff");
            let ep = next_tmp("feep");
            let tbl = next_tmp("fetbl");
            let tlen = next_tmp("fetln");
            let pool = next_tmp("fepool");
            let _ = writeln!(body_out, "    {} = const.i64 64", c64);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, treg, c64);
            let _ = writeln!(body_out, "    {} = const.i64 {}", eb, nwords * 8);
            let _ = writeln!(body_out, "    {} = mul.nsw.i64 {}, {}", boff, ireg, eb);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, boff);
            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", tbl, table_sym);
            let _ = writeln!(body_out, "    {} = const.i64 {}", tlen, tag_words.len());
            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @__kova_enum_unit_pool", pool);
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_flat_enum_load({}, {}, {}, {})",
                reg_name(dst),
                ep,
                tbl,
                tlen,
                pool
            );
        }
    }
}

/// Emit `StoreIndex` on a flat `List[Enum]`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_flat_enum_store_index(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    extern_decls: &mut BTreeMap<String, String>,
    microkernels: &mut MicrokernelSet,
    flat_enums: &mut FlatEnumRegistry,
    kind: &FlatEnumKind,
    bb_id: u32,
    cur_p: &str,
    slot_reg: &str,
    ireg: &str,
    vreg: &str,
    proved_in_bounds: bool,
    len_is_inv: bool,
    is_unique_owned: bool,
    free_temp_val: bool,
) {
    match kind {
        FlatEnumKind::Unit => {
            let tag = next_tmp("fetag");
            let _ = writeln!(body_out, "    {} = load.invariant.i64 {}, align 8", tag, vreg);
            let spec = FlatScalarSpec {
                elem_bytes: 4,
                shift: 2,
                cap_shift: 1,
                is_signed: false,
                kir_ty: "i32",
                align: 4,
                key: "i32",
            };
            super::analysis_emit::emit_flat_scalar_store_index(
                body_out,
                next_tmp,
                microkernels,
                split_counter,
                bb_id,
                slot_reg,
                cur_p,
                ireg,
                &tag,
                spec,
                proved_in_bounds,
                len_is_inv,
                is_unique_owned,
            );
        }
        FlatEnumKind::ScalarPayload { nwords, table_sym, tag_words } => {
            flat_enums.mark_table_used(table_sym, tag_words);
            extern_decls.insert(
                "kova_taut_flat_enum_set".to_string(),
                "extern fn @kova_taut_flat_enum_set(ptr<as0>, i64, i64, ptr<as0>, ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
            );
            let nw = next_tmp("fenw");
            let tbl = next_tmp("fetbl");
            let tlen = next_tmp("fetln");
            let upd = next_tmp("feupd");
            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords);
            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", tbl, table_sym);
            let _ = writeln!(body_out, "    {} = const.i64 {}", tlen, tag_words.len());
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_flat_enum_set({}, {}, {}, {}, {}, {})",
                upd, cur_p, ireg, nw, vreg, tbl, tlen
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", slot_reg, upd);
            if free_temp_val {
                extern_decls.insert(
                    "kova_taut_free_words".to_string(),
                    "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", vreg);
            }
        }
    }
}

/// Emit `push` onto a flat `List[Enum]`, returning the updated list pointer in `dst_reg`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_flat_enum_push(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    extern_decls: &mut BTreeMap<String, String>,
    microkernels: &mut MicrokernelSet,
    flat_enums: &mut FlatEnumRegistry,
    kind: &FlatEnumKind,
    list_ptr: &str,
    elem_ptr: &str,
    dst_reg: &str,
    is_uniq_push: bool,
    free_temp_elem: bool,
) {
    match kind {
        FlatEnumKind::Unit => {
            let tag = next_tmp("fetag");
            let _ = writeln!(body_out, "    {} = load.invariant.i64 {}, align 8", tag, elem_ptr);
            let mkn = if is_uniq_push {
                "__kova_mk_flat_i32_push_uniq"
            } else {
                "__kova_mk_flat_i32_push"
            };
            let mk = microkernels.require(mkn);
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @{}({}, {})",
                dst_reg, mk, list_ptr, tag
            );
        }
        FlatEnumKind::ScalarPayload { nwords, table_sym, tag_words } => {
            flat_enums.mark_table_used(table_sym, tag_words);
            extern_decls.insert(
                "kova_taut_flat_enum_push".to_string(),
                "extern fn @kova_taut_flat_enum_push(ptr<as0>, i64, ptr<as0>, ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
            );
            let nw = next_tmp("fenw");
            let tbl = next_tmp("fetbl");
            let tlen = next_tmp("fetln");
            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords);
            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", tbl, table_sym);
            let _ = writeln!(body_out, "    {} = const.i64 {}", tlen, tag_words.len());
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_flat_enum_push({}, {}, {}, {}, {})",
                dst_reg, list_ptr, nw, elem_ptr, tbl, tlen
            );
            if free_temp_elem {
                extern_decls.insert(
                    "kova_taut_free_words".to_string(),
                    "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", elem_ptr);
            }
        }
    }
}

// =================================================================================================
// Packed Byte Layout for `TAG_LIST_FLAT_POD` Records (`Instr`: 40B -> 24B, `VSlot`: 64B -> 56B!)
// =================================================================================================

#[derive(Debug, Clone)]
pub(crate) struct PackedFieldSpec {
    pub(crate) word_idx: usize,
    pub(crate) byte_off: usize,
    pub(crate) byte_size: usize,
    pub(crate) signed: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct PackedPodLayout {
    pub(crate) stride_words: usize,
    pub(crate) stride_bytes: usize,
    pub(crate) fields: Vec<PackedFieldSpec>,
}

fn scalar_field_pack_info(ty_s: &str) -> (usize, bool) {
    let s = ty_s.trim().rsplit('.').next().unwrap_or(ty_s.trim());
    match s {
        "Bool" => (1, false),
        "Int8" => (1, true),
        "UInt8" => (1, false),
        "Int16" => (2, true),
        "UInt16" => (2, false),
        "Int32" => (4, true),
        "UInt32" => (4, false),
        "Float" | "Float32" | "Float64" => (8, false),
        _ => (8, true),
    }
}

/// Computes compact 8-byte-aligned packed layouts for every `flat_pod_records` entry whose narrow
/// fields shrink total word count (`stride_words < unpacked_words`).
pub(crate) fn compute_packed_pod_layouts(
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> BTreeMap<String, PackedPodLayout> {
    let mut out = BTreeMap::new();
    let Some(m) = meta else {
        return out;
    };
    for rname in flat_pod_enabled {
        let short = strip_type_generics(rname);
        let Some(fields) = m
            .record_fields
            .get(rname)
            .or_else(|| m.record_fields.get(&short))
        else {
            continue;
        };
        let unpacked_words = fields.len();
        if unpacked_words <= 1 {
            continue;
        }
        let mut specs: Vec<PackedFieldSpec> = fields
            .iter()
            .enumerate()
            .map(|(wi, (_, ft))| {
                let (sz, signed) = scalar_field_pack_info(ft);
                PackedFieldSpec {
                    word_idx: wi,
                    byte_off: 0,
                    byte_size: sz,
                    signed,
                }
            })
            .collect();
        // Sort by alignment/size descending so fields pack densely with natural alignment.
        specs.sort_by(|a, b| b.byte_size.cmp(&a.byte_size).then(a.word_idx.cmp(&b.word_idx)));
        let mut off = 0usize;
        for sp in &mut specs {
            let align = sp.byte_size;
            off = (off + align - 1) & !(align - 1);
            sp.byte_off = off;
            off += sp.byte_size;
        }
        let stride_bytes = ((off + 7) & !7).max(8);
        let stride_words = stride_bytes / 8;
        if stride_words < unpacked_words {
            // Re-sort by `word_idx` for O(1) direct indexing `layout.fields[slot]`.
            specs.sort_by_key(|sp| sp.word_idx);
            let layout = PackedPodLayout {
                stride_words,
                stride_bytes,
                fields: specs,
            };
            out.insert(rname.clone(), layout.clone());
            out.entry(short).or_insert(layout);
        }
    }
    out
}

pub(crate) fn packed_pod_for_list<'a>(
    list_ty_name: Option<&str>,
    packed_layouts: &'a BTreeMap<String, PackedPodLayout>,
) -> Option<&'a PackedPodLayout> {
    let tn = list_ty_name?;
    let elem = extract_generic_arg(tn, "List", 0)?;
    packed_layouts
        .get(&elem)
        .or_else(|| packed_layouts.get(&strip_type_generics(&elem)))
}

pub(crate) fn packed_pod_for_rec<'a>(
    rec_ty_name: Option<&str>,
    packed_layouts: &'a BTreeMap<String, PackedPodLayout>,
) -> Option<&'a PackedPodLayout> {
    let tn = rec_ty_name?;
    packed_layouts
        .get(tn)
        .or_else(|| packed_layouts.get(&strip_type_generics(tn)))
}

/// Returns the actual flat-buffer stride word count (`stride_words` if packed, else `unpacked_words`).
pub(crate) fn flat_pod_stride_words(
    list_ty_name: Option<&str>,
    unpacked_words: usize,
    packed_layouts: &BTreeMap<String, PackedPodLayout>,
) -> usize {
    packed_pod_for_list(list_ty_name, packed_layouts)
        .map(|p| p.stride_words)
        .unwrap_or(unpacked_words)
}

fn emit_narrow_store(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    dst_base: &str,
    sp: &PackedFieldSpec,
    val_i64: &str,
) {
    let dp = if sp.byte_off == 0 {
        dst_base.to_string()
    } else {
        let co = next_tmp("pko");
        let p = next_tmp("pkp");
        let _ = writeln!(body_out, "    {} = const.i64 {}", co, sp.byte_off);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, dst_base, co);
        p
    };
    match sp.byte_size {
        1 => {
            let tr = next_tmp("pkb");
            let _ = writeln!(body_out, "    {} = trunc.i8 {}", tr, val_i64);
            let _ = writeln!(body_out, "    store {}, {}, align 1", dp, tr);
        }
        2 => {
            let tr = next_tmp("pkh");
            let _ = writeln!(body_out, "    {} = trunc.i16 {}", tr, val_i64);
            let _ = writeln!(body_out, "    store {}, {}, align 2", dp, tr);
        }
        4 => {
            let tr = next_tmp("pkw");
            let _ = writeln!(body_out, "    {} = trunc.i32 {}", tr, val_i64);
            let _ = writeln!(body_out, "    store {}, {}, align 4", dp, tr);
        }
        _ => {
            let _ = writeln!(body_out, "    store {}, {}, align 8", dp, val_i64);
        }
    }
}

/// Packs an unpacked `nwords * 8`-byte record pointer `src_rec_ptr` into a fresh stack slot
/// of `layout.stride_bytes`, returning the stack slot register name.
pub(crate) fn emit_pack_pod_from_ptr_to_slot(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    src_rec_ptr: &str,
    layout: &PackedPodLayout,
) -> String {
    let slot = next_tmp("pkbuf");
    let _ = writeln!(
        body_out,
        "    {} = stack_slot.noescape.ptr<as0> {}, align 8",
        slot, layout.stride_bytes
    );
    // Zero-init all stride words so padding bytes are deterministic (clean for ASan/UBSan).
    let z = next_tmp("pkz");
    let _ = writeln!(body_out, "    {} = const.i64 0", z);
    for w in 0..layout.stride_words {
        if w == 0 {
            let _ = writeln!(body_out, "    store {}, {}, align 8", slot, z);
        } else {
            let zo = next_tmp("pkzo");
            let zp = next_tmp("pkzp");
            let _ = writeln!(body_out, "    {} = const.i64 {}", zo, w * 8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", zp, slot, zo);
            let _ = writeln!(body_out, "    store {}, {}, align 8", zp, z);
        }
    }
    for sp in &layout.fields {
        let src_p = if sp.word_idx == 0 {
            src_rec_ptr.to_string()
        } else {
            let so = next_tmp("pkso");
            let p = next_tmp("pksp");
            let _ = writeln!(body_out, "    {} = const.i64 {}", so, sp.word_idx * 8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, src_rec_ptr, so);
            p
        };
        let v = next_tmp("pkv");
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", v, src_p);
        emit_narrow_store(body_out, next_tmp, &slot, sp, &v);
    }
    slot
}

/// Packs inline register field values `fvals` directly into `dst_base` (either a stack slot or
/// an in-place flat-POD element pointer), optionally skipping words in `skip_words`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_pack_pod_fvals_into(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    dst_base: &str,
    fvals: &[MirVal],
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    layout: &PackedPodLayout,
    skip_words: Option<&BTreeSet<usize>>,
) {
    for (wi, fv) in fvals.iter().enumerate() {
        if skip_words.is_some_and(|s| s.contains(&wi)) {
            continue;
        }
        let Some(sp) = layout.fields.get(wi) else {
            continue;
        };
        let fty = emitted_tys.get(fv).copied().unwrap_or(KirScalar::I64);
        let v64 = coerce_reg(body_out, next_tmp, used_bcast, reg_name(*fv), fty, KirScalar::I64);
        emit_narrow_store(body_out, next_tmp, dst_base, sp, &v64);
    }
}

/// Unpacks a packed `stride_bytes` element at `src_packed` into an unpacked `nwords * 8` record at `dst_rec`.
pub(crate) fn emit_unpack_pod_from_packed(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    src_packed: &str,
    dst_rec: &str,
    layout: &PackedPodLayout,
) {
    for sp in &layout.fields {
        let sp_ptr = if sp.byte_off == 0 {
            src_packed.to_string()
        } else {
            let co = next_tmp("upo");
            let p = next_tmp("upp");
            let _ = writeln!(body_out, "    {} = const.i64 {}", co, sp.byte_off);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, src_packed, co);
            p
        };
        let val64 = match sp.byte_size {
            1 => {
                let raw = next_tmp("upb");
                let ext = next_tmp("upx");
                let _ = writeln!(body_out, "    {} = load.i8 {}, align 1", raw, sp_ptr);
                let op = if sp.signed { "sext.i64" } else { "zext.i64" };
                let _ = writeln!(body_out, "    {} = {} {}", ext, op, raw);
                ext
            }
            2 => {
                let raw = next_tmp("uph");
                let ext = next_tmp("upx");
                let _ = writeln!(body_out, "    {} = load.i16 {}, align 2", raw, sp_ptr);
                let op = if sp.signed { "sext.i64" } else { "zext.i64" };
                let _ = writeln!(body_out, "    {} = {} {}", ext, op, raw);
                ext
            }
            4 => {
                let raw = next_tmp("upw");
                let ext = next_tmp("upx");
                let _ = writeln!(body_out, "    {} = load.i32 {}, align 4", raw, sp_ptr);
                let op = if sp.signed { "sext.i64" } else { "zext.i64" };
                let _ = writeln!(body_out, "    {} = {} {}", ext, op, raw);
                ext
            }
            _ => {
                let raw = next_tmp("upq");
                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", raw, sp_ptr);
                raw
            }
        };
        let dp = if sp.word_idx == 0 {
            dst_rec.to_string()
        } else {
            let doff = next_tmp("updo");
            let p = next_tmp("updp");
            let _ = writeln!(body_out, "    {} = const.i64 {}", doff, sp.word_idx * 8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, dst_rec, doff);
            p
        };
        let _ = writeln!(body_out, "    store {}, {}, align 8", dp, val64);
    }
}

/// Zero-copy narrow field load from a `borrowed_flat_loads` pointer pointing into a packed
/// `TAG_LIST_FLAT_POD` element (`let ins = code[pc]; ins.op`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_packed_pod_field_load(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    treg: &str,
    slot: usize,
    dst: MirVal,
    dty: KirScalar,
    layout: &PackedPodLayout,
) {
    let sp = &layout.fields[slot];
    let fp = if sp.byte_off == 0 {
        treg.to_string()
    } else {
        let co = next_tmp("pfo");
        let p = next_tmp("pfp");
        let _ = writeln!(body_out, "    {} = const.i64 {}", co, sp.byte_off);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, treg, co);
        p
    };
    match (sp.byte_size, dty) {
        (1, KirScalar::I1) => {
            let b = next_tmp("pfb");
            let z = next_tmp("pfz");
            let _ = writeln!(body_out, "    {} = load.i8 {}, align 1", b, fp);
            let _ = writeln!(body_out, "    {} = const.i8 0", z);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(dst), b, z);
        }
        (1, KirScalar::I64) => {
            let b = next_tmp("pfb");
            let _ = writeln!(body_out, "    {} = load.i8 {}, align 1", b, fp);
            let op = if sp.signed { "sext.i64" } else { "zext.i64" };
            let _ = writeln!(body_out, "    {} = {} {}", reg_name(dst), op, b);
        }
        (2, KirScalar::I64) => {
            let h = next_tmp("pfh");
            let _ = writeln!(body_out, "    {} = load.i16 {}, align 2", h, fp);
            let op = if sp.signed { "sext.i64" } else { "zext.i64" };
            let _ = writeln!(body_out, "    {} = {} {}", reg_name(dst), op, h);
        }
        (4, KirScalar::I64) => {
            let w = next_tmp("pfw");
            let _ = writeln!(body_out, "    {} = load.i32 {}, align 4", w, fp);
            let op = if sp.signed { "sext.i64" } else { "zext.i64" };
            let _ = writeln!(body_out, "    {} = {} {}", reg_name(dst), op, w);
        }
        (_, _) => {
            let _ = writeln!(
                body_out,
                "    {} = load.{} {}, align {}",
                reg_name(dst),
                dty.kir_name(),
                fp,
                dty.align()
            );
        }
    }
}

// =================================================================================================
// Dead Unpacked Fresh Tuple Reclamation (`decode_memarg` / `block_sig_kinds` Tuple Shells!)
// =================================================================================================

/// Interprocedural fixpoint identifying functions whose direct return value OR `Result.Ok` /
/// `Option.Some` payload is ALWAYS a freshly heap-allocated `AllocTuple` (never aliased).
pub(crate) fn compute_fresh_tuple_return_fns(
    funcs: &[&MirFunction],
    uses_taut_rt: bool,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut direct_fns: BTreeSet<String> = BTreeSet::new();
    let mut wrapped_fns: BTreeSet<String> = BTreeSet::new();
    if !uses_taut_rt {
        return (direct_fns, wrapped_fns);
    }
    for f in funcs {
        let mut has_alloc_tuple = false;
        for bb in &f.blocks {
            if bb.insts.iter().any(|i| matches!(i, MirInst::AllocTuple { .. })) {
                has_alloc_tuple = true;
                break;
            }
        }
        if !has_alloc_tuple {
            continue;
        }
        // Single-pass conservative check: every non-trapping `Return(Some(rv))` returns either
        // an unescaped local `AllocTuple` (direct) or `AllocEnum("Ok"|"Some", [unescaped AllocTuple])`
        // (or `Err`/`None` variant).
        let mut fresh_tups: BTreeSet<MirVal> = BTreeSet::new();
        let mut fresh_ok_enums: BTreeSet<MirVal> = BTreeSet::new();
        let mut tup_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::AllocTuple { dst, .. } = inst {
                    fresh_tups.insert(*dst);
                }
                visit_inst_uses(inst, |v| {
                    *tup_uses.entry(v).or_insert(0) += 1;
                });
            }
            visit_term_uses(&bb.term, |v| {
                *tup_uses.entry(v).or_insert(0) += 1;
            });
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::AllocEnum { dst, variant, fields, .. } = inst {
                    if matches!(variant.as_str(), "Ok" | "Some")
                        && fields.len() == 1
                        && fresh_tups.contains(&fields[0])
                        && tup_uses.get(&fields[0]).copied().unwrap_or(0) == 1
                    {
                        fresh_ok_enums.insert(*dst);
                    } else if matches!(variant.as_str(), "Err" | "None") {
                        fresh_ok_enums.insert(*dst);
                    }
                }
            }
        }
        let mut all_direct = true;
        let mut all_wrapped = true;
        let mut saw_ret = false;
        for bb in &f.blocks {
            if let MirTerminator::Return(opt) = &bb.term {
                saw_ret = true;
                match opt {
                    Some(rv) => {
                        if !(fresh_tups.contains(rv) && tup_uses.get(rv).copied().unwrap_or(0) == 1)
                        {
                            all_direct = false;
                        }
                        if !fresh_ok_enums.contains(rv) {
                            all_wrapped = false;
                        }
                    }
                    None => {
                        all_direct = false;
                        all_wrapped = false;
                    }
                }
            }
        }
        if saw_ret && all_direct {
            direct_fns.insert(f.name.clone());
        }
        if saw_ret && all_wrapped {
            wrapped_fns.insert(f.name.clone());
        }
    }
    (direct_fns, wrapped_fns)
}

/// Computes `(BlockId, inst_idx)` sites of the LAST `TupleLoad` on a non-escaping freshly
/// heap-allocated `Tuple` (from `AllocTuple`, direct fresh-tuple `Call`, or `Result`/`Option`
/// unwrap of a `wrapped_fresh_tuple_fns` call, including single-hop `BlockParam` `?` merges!),
/// authorizing immediate `@kova_taut_free_words(%tup)` right after that last `TupleLoad`.
pub(crate) fn compute_freeable_tuple_load_sites(
    f: &MirFunction,
    fresh_tuple_direct_fns: &BTreeSet<String>,
    fresh_tuple_wrapped_fns: &BTreeSet<String>,
    val_ty_names: &BTreeMap<MirVal, String>,
    agg_slots: &BTreeMap<MirVal, String>,
    uses_taut_rt: bool,
) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    if !uses_taut_rt {
        return out;
    }
    let mut fresh_tups: BTreeSet<MirVal> = BTreeSet::new();
    let mut wrapped_enums: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocTuple { dst, .. } if !agg_slots.contains_key(dst) => {
                    fresh_tups.insert(*dst);
                }
                MirInst::Call { dst, callee, .. } => {
                    if fresh_tuple_direct_fns.contains(callee) {
                        fresh_tups.insert(*dst);
                    }
                    if fresh_tuple_wrapped_fns.contains(callee) {
                        wrapped_enums.insert(*dst);
                    }
                }
                _ => {}
            }
        }
    }
    // Single-pass extraction from `wrapped_enums` via `EnumFieldLoad` (when destination is a Tuple)
    // and propagation across single-store temp locals (`?` desugaring & `let (a, b) = call()`)
    // and all-fresh `BlockParam`s!
    let is_tuple_tn = |tn: &str| {
        let t = tn.trim();
        t.starts_with("Tuple") || t.starts_with('(')
    };
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::EnumFieldLoad { dst, target, index: 0, .. } = inst
                && wrapped_enums.contains(target)
                && val_ty_names.get(dst).is_some_and(|tn| is_tuple_tn(tn))
            {
                fresh_tups.insert(*dst);
            }
        }
    }
    let mut incoming: BTreeMap<(BlockId, usize), Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                for (k, a) in args.iter().enumerate() {
                    incoming.entry((*target, k)).or_default().push(*a);
                }
            }
            MirTerminator::Branch { then_bb, then_args, else_bb, else_args, .. } => {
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
    // Count how many times each local is stored & each MirVal is used (only sole-owner 1-use forwards!).
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut local_stores: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    let mut val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst {
                local_stores.entry(name.clone()).or_default().push(*val);
            }
            visit_inst_uses(inst, |v| {
                *val_uses.entry(v).or_insert(0) += 1;
            });
        }
        visit_term_uses(&bb.term, |v| {
            *val_uses.entry(v).or_insert(0) += 1;
        });
    }
    let mut fresh_tup_locals: BTreeSet<String> = BTreeSet::new();
    let mut pchanged = true;
    while pchanged {
        pchanged = false;
        for (lname, vals) in &local_stores {
            if !param_names.contains(lname.as_str())
                && vals.len() == 1
                && val_uses.get(&vals[0]).copied().unwrap_or(0) == 1
                && fresh_tups.contains(&vals[0])
                && fresh_tup_locals.insert(lname.clone())
            {
                pchanged = true;
            }
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst
                    && fresh_tup_locals.contains(name)
                    && fresh_tups.insert(*dst)
                {
                    pchanged = true;
                }
            }
            for (k, p) in bb.params.iter().enumerate() {
                if let Some(in_a) = incoming.get(&(bb.id, k))
                    && !in_a.is_empty()
                    && in_a
                        .iter()
                        .all(|a| fresh_tups.contains(a) && val_uses.get(a).copied().unwrap_or(0) == 1)
                    && fresh_tups.insert(p.val)
                {
                    pchanged = true;
                }
            }
        }
    }
    if fresh_tups.is_empty() {
        return out;
    }

    // Track single-block `TupleLoad`-only fresh tuples:
    // 1. Direct SSA `tv` (used ONLY in `TupleLoad` in one block, zero other uses).
    // 2. Single-store temp local `ln` (stored ONCE from `tv`, every `LoadLocal(ln)` used ONLY in
    //    `TupleLoad` in one block — frees at the LAST `TupleLoad` of any `LoadLocal(ln)`!).
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && fresh_tup_locals.contains(name)
            {
                load_local_of.insert(*dst, name.clone());
            }
        }
    }
    let mut only_loads_bb: BTreeMap<MirVal, Option<(BlockId, usize)>> = BTreeMap::new();
    let mut bad_val: BTreeSet<MirVal> = BTreeSet::new();
    let mut local_only_loads_bb: BTreeMap<String, Option<(BlockId, usize)>> = BTreeMap::new();
    let mut bad_local: BTreeSet<String> = BTreeSet::new();
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::TupleLoad { target, .. } => {
                    if let Some(ln) = load_local_of.get(target) {
                        let e = local_only_loads_bb.entry(ln.clone()).or_insert(None);
                        match e {
                            None => *e = Some((bb.id, ii)),
                            Some((pbb, pii)) if *pbb == bb.id => *pii = (*pii).max(ii),
                            Some(_) => {
                                bad_local.insert(ln.clone());
                            }
                        }
                        continue;
                    }
                    if fresh_tups.contains(target) {
                        let entry = only_loads_bb.entry(*target).or_insert(None);
                        match entry {
                            None => *entry = Some((bb.id, ii)),
                            Some((prev_bb, prev_ii)) if *prev_bb == bb.id => {
                                *prev_ii = (*prev_ii).max(ii);
                            }
                            Some(_) => {
                                bad_val.insert(*target);
                            }
                        }
                        continue;
                    }
                }
                MirInst::StoreLocal { name, val } if fresh_tup_locals.contains(name) => {
                    // Consuming `val` into its single-store temp local transfers ownership to `name`.
                    bad_val.insert(*val);
                    continue;
                }
                MirInst::AddrOfLocal { name, .. } if fresh_tup_locals.contains(name) => {
                    bad_local.insert(name.clone());
                    continue;
                }
                _ => {}
            }
            visit_inst_uses(inst, |v| {
                if let Some(ln) = load_local_of.get(&v) {
                    bad_local.insert(ln.clone());
                }
                if fresh_tups.contains(&v) {
                    bad_val.insert(v);
                }
            });
        }
        visit_term_uses(&bb.term, |v| {
            if let Some(ln) = load_local_of.get(&v) {
                bad_local.insert(ln.clone());
            }
            if fresh_tups.contains(&v) {
                bad_val.insert(v);
            }
        });
    }
    for (tv, site_opt) in only_loads_bb {
        if !bad_val.contains(&tv)
            && let Some(site) = site_opt
        {
            out.insert(site);
        }
    }
    for (ln, site_opt) in local_only_loads_bb {
        if !bad_local.contains(&ln)
            && let Some(site) = site_opt
        {
            out.insert(site);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_pod_layout_shrinks_instr_to_24b_and_vslot_to_56b() {
        let mut meta = KovaProgramMeta::default();
        meta.record_fields.insert(
            "Instr".to_string(),
            vec![
                ("op".into(), "UInt16".into()),
                ("aux".into(), "UInt16".into()),
                ("offset".into(), "Int32".into()),
                ("imm_a".into(), "Int64".into()),
                ("imm_b".into(), "Int64".into()),
            ],
        );
        meta.record_fields.insert(
            "VSlot".to_string(),
            vec![
                ("kind".into(), "Int".into()),
                ("reg".into(), "Int".into()),
                ("const_val".into(), "UInt64".into()),
                ("is64".into(), "Bool".into()),
                ("ubound".into(), "Int64".into()),
                ("shift_kind".into(), "Int".into()),
                ("shift_amt".into(), "Int".into()),
                ("nonnull".into(), "Bool".into()),
            ],
        );
        meta.record_fields.insert(
            "WideInts".to_string(),
            vec![("a".into(), "Int".into()), ("b".into(), "Int".into())],
        );
        let enabled: BTreeSet<String> = ["Instr", "VSlot", "WideInts"]
            .into_iter()
            .map(String::from)
            .collect();
        let packed = compute_packed_pod_layouts(&enabled, Some(&meta));
        let instr = packed.get("Instr").expect("Instr must pack");
        assert_eq!(instr.stride_bytes, 24);
        assert_eq!(instr.stride_words, 3);
        assert_eq!(instr.fields.len(), 5);
        assert_eq!(instr.fields[0].byte_size, 2);
        assert!(!instr.fields[0].signed);
        assert_eq!(instr.fields[2].byte_size, 4);
        assert!(instr.fields[2].signed);

        let vslot = packed.get("VSlot").expect("VSlot must pack");
        assert_eq!(vslot.stride_bytes, 56);
        assert_eq!(vslot.stride_words, 7);

        assert!(
            !packed.contains_key("WideInts"),
            "all-64-bit POD records must stay on unpacked path"
        );
    }
}
