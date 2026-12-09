//! Pure-Rust `taut-mir` -> Kova KIR v0.1 Lowering Pass.
//!
//! Maps Taut's verified Block-Parameter SSA MIR directly to Kova's canonical `.kir` format:
//! - Preserves formal overflow proofs (`proved_no_overflow` -> `add.nsw.i64` vs `add.ovf.i64`)
//! - Supports `Int`, `Bool`, IEEE-754 `Float` (`f64`), static `.rodata` `Text`, arbitrary `>8` args
//! - Supports zero-heap stack-allocated POD `Record`, `Tuple`, `Enum` & `inout` parameters
//! - Automatically promotes directly-returned user calls with matching signatures to `tailcall`
//! - Lowers `__mir_assert` to conditional `br` -> `trap 1`
//! - Lowers scalar/float/text `print` intrinsics to universal Ring 1 `extern fn @kova_rt_*`
//! - Fails closed cleanly on constructs outside Kova's zero-GC stack/scalar core (e.g. heap `List`)

use super::prep::KovaProgramMeta;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};

#[derive(Debug, Clone)]
pub struct KirEmitOptions {
    pub module_name: String,
    pub checked_overflow: bool,
    /// When true, renames `fn main` to `@taut_main` so a host entry stub can invoke it.
    pub rename_main_for_c_entry: bool,
    /// Optional root functions for reachability pruning (e.g. `vec!["main"]`); `None` emits all.
    pub root_fns: Option<Vec<String>>,
    /// Optional AST metadata (per-record layouts, user `extern "C"` signatures).
    pub meta: Option<KovaProgramMeta>,
}

impl Default for KirEmitOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            checked_overflow: true,
            rename_main_for_c_entry: false,
            root_fns: None,
            meta: None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct KirModuleOutput {
    pub kir_text: String,
    pub entry_fn: Option<String>,
    pub entry_returns_unit: bool,
    pub entry_returns_bool: bool,
    pub entry_returns_float: bool,
    pub has_rodata: bool,
    pub uses_taut_rt: bool,
    pub emitted_fns: Vec<String>,
    pub extern_fns: Vec<String>,
    pub nsw_ops: usize,
    pub ovf_ops: usize,
    pub tailcalls: usize,
    pub switches: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KirScalar {
    I64,
    I1,
    F64,
    Ptr,
}

impl KirScalar {
    fn kir_name(self) -> &'static str {
        match self {
            KirScalar::I64 => "i64",
            KirScalar::I1 => "i1",
            KirScalar::F64 => "f64",
            KirScalar::Ptr => "ptr<as0>",
        }
    }

    fn align(self) -> usize {
        match self {
            KirScalar::I64 | KirScalar::F64 | KirScalar::Ptr => 8,
            KirScalar::I1 => 1,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KirRet {
    Void,
    Scalar(KirScalar),
}

fn sanitize_kir_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for (i, ch) in name.chars().enumerate() {
        let ok = ch.is_ascii_alphanumeric() || ch == '_' || (i > 0 && ch == '.');
        if ok {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("fn_{}", out)
    } else {
        out
    }
}

fn escape_kir_bytes(raw: &[u8]) -> String {
    let mut out = String::with_capacity(raw.len() + 16);
    for &b in raw {
        match b {
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x20..=0x7e => out.push(b as char),
            _ => {
                let _ = write!(out, "\\x{:02x}", b);
            }
        }
    }
    out
}

fn mir_ty_to_kir_scalar(ty: MirType) -> KirScalar {
    match ty {
        MirType::Int | MirType::Unit => KirScalar::I64,
        MirType::Bool => KirScalar::I1,
        MirType::Float => KirScalar::F64,
        MirType::Text | MirType::Any => KirScalar::Ptr,
    }
}

fn mir_ty_to_kir_ret(ty: MirType) -> KirRet {
    match ty {
        MirType::Unit => KirRet::Void,
        other => KirRet::Scalar(mir_ty_to_kir_scalar(other)),
    }
}

fn strip_type_generics(raw: &str) -> String {
    let trimmed = raw.trim();
    let base = trimmed.split('[').next().unwrap_or(trimmed).trim();
    base.rsplit('.').next().unwrap_or(base).to_string()
}

fn ty_name_to_kir_scalar(raw: &str) -> KirScalar {
    match strip_type_generics(raw).as_str() {
        "Bool" => KirScalar::I1,
        "Float" | "Float32" | "Float64" => KirScalar::F64,
        "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32" | "UInt64"
        | "NonNegative" | "NonZero" | "Positive" | "Unit" => KirScalar::I64,
        _ => KirScalar::Ptr,
    }
}

fn ty_name_to_kir_ret(raw: Option<&str>) -> KirRet {
    match raw {
        None => KirRet::Void,
        Some(s) if strip_type_generics(s) == "Unit" => KirRet::Void,
        Some(s) => KirRet::Scalar(ty_name_to_kir_scalar(s)),
    }
}

fn ty_specificity(s: &str) -> u8 {
    let t = s.trim();
    if t.is_empty() || t == "Any" {
        return 0;
    }
    if matches!(t, "List" | "Tuple" | "Option" | "Result") {
        return 1;
    }
    if t.contains('[') {
        if t.matches('[').count() >= 2 {
            4
        } else {
            3
        }
    } else {
        2
    }
}

fn merge_ty_name<K: Ord>(map: &mut BTreeMap<K, String>, key: K, candidate: &str) {
    let cand = candidate.trim();
    let cand_spec = ty_specificity(cand);
    if cand_spec == 0 {
        return;
    }
    let cur_spec = map.get(&key).map(|s| ty_specificity(s)).unwrap_or(0);
    if cand_spec > cur_spec {
        map.insert(key, cand.to_string());
    }
}

fn extract_generic_arg(raw: &str, wrapper: &str, arg_idx: usize) -> Option<String> {
    let trimmed = raw.trim();
    let open = trimmed.find('[')?;
    let close = trimmed.rfind(']')?;
    let head = trimmed[..open].trim().rsplit('.').next().unwrap_or("");
    if head != wrapper || close <= open {
        return None;
    }
    let inner = &trimmed[open + 1..close];
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(inner[start..i].trim().to_string());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(inner[start..].trim().to_string());
    parts.get(arg_idx).cloned().filter(|s| !s.is_empty())
}

fn extract_tuple_elem(raw: &str, idx: usize) -> Option<String> {
    if let Some(s) = extract_generic_arg(raw, "Tuple", idx) {
        return Some(s);
    }
    let trimmed = raw.trim();
    if trimmed.starts_with('(') && trimmed.ends_with(')') && trimmed.len() > 2 {
        let inner = &trimmed[1..trimmed.len() - 1];
        let mut parts = Vec::new();
        let mut depth = 0usize;
        let mut start = 0usize;
        for (i, ch) in inner.char_indices() {
            match ch {
                '[' | '(' => depth += 1,
                ']' | ')' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    parts.push(inner[start..i].trim().to_string());
                    start = i + 1;
                }
                _ => {}
            }
        }
        parts.push(inner[start..].trim().to_string());
        return parts.get(idx).cloned().filter(|s| !s.is_empty());
    }
    None
}

#[derive(Debug, Clone)]
struct FnSig {
    kir_name: String,
    params: Vec<KirScalar>,
    param_ty_names: Vec<String>,
    inout_indices: BTreeSet<usize>,
    ret: KirRet,
    ret_ty_name: String,
}

#[derive(Debug, Default)]
struct LayoutTables {
    /// Per-record ordered field definitions (`record_name -> [(field_name, field_type_name)]`).
    record_fields: BTreeMap<String, Vec<(String, String)>>,
    /// Fallback field name -> deterministic 8-byte slot index (when receiver record type is unknown).
    field_index: BTreeMap<String, usize>,
    /// Variant name -> deterministic integer tag (0, 1, 2, ...).
    variant_tag: BTreeMap<String, i64>,
}

impl LayoutTables {
    fn collect(funcs: &[&MirFunction], meta: Option<&KovaProgramMeta>) -> Self {
        let mut tables = Self::default();
        if let Some(m) = meta {
            for (rname, fields) in &m.record_fields {
                tables.record_fields.insert(rname.clone(), fields.clone());
            }
        }
        for f in funcs {
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocRecord { record, fields, .. } => {
                            let entry = tables.record_fields.entry(record.clone()).or_default();
                            for (fname, _) in fields {
                                if !entry.iter().any(|(n, _)| n == fname) {
                                    entry.push((fname.clone(), String::new()));
                                }
                            }
                        }
                        MirInst::AllocEnum { variant, .. } | MirInst::EnumTagEq { variant, .. } => {
                            let next = tables.variant_tag.len() as i64;
                            tables.variant_tag.entry(variant.clone()).or_insert(next);
                        }
                        _ => {}
                    }
                }
            }
        }
        // Populate fallback global field index map (used only when record type is unknown)
        for fields in tables.record_fields.values() {
            for (idx, (fname, _)) in fields.iter().enumerate() {
                tables.field_index.entry(fname.clone()).or_insert(idx);
            }
        }
        tables
    }

    fn field_slot_checked(
        &mut self,
        fn_name: &str,
        rec_name: Option<&str>,
        field: &str,
    ) -> Result<usize, String> {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                    return Ok(pos);
                }
            }
        }
        // Fail-closed gate: if multiple records define `field` at DIFFERENT offsets, refuse to guess!
        let mut candidates: Vec<(&str, usize)> = Vec::new();
        for (rname, fields) in &self.record_fields {
            if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                candidates.push((rname.as_str(), pos));
            }
        }
        if !candidates.is_empty() {
            let first_idx = candidates[0].1;
            if candidates.iter().all(|(_, idx)| *idx == first_idx) {
                return Ok(first_idx);
            }
            return Err(format!(
                "Kova backend: ambiguous field `.{}` in `{}` (inferred receiver `{:?}`, disagreeing records {:?})",
                field, fn_name, rec_name, candidates
            ));
        }
        Ok(self.field_slot(field))
    }

    fn field_slot_for(&mut self, rec_name: Option<&str>, field: &str) -> usize {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                    return pos;
                }
            }
        }
        let mut unique_idx: Option<usize> = None;
        let mut count = 0usize;
        for fields in self.record_fields.values() {
            if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                unique_idx = Some(pos);
                count += 1;
            }
        }
        if count == 1 {
            if let Some(idx) = unique_idx {
                return idx;
            }
        }
        self.field_slot(field)
    }

    fn record_word_count(&mut self, rec_name: &str, fields: &[(String, MirVal)]) -> usize {
        let clean = strip_type_generics(rec_name);
        let decl_len = self.record_fields.get(&clean).map(|v| v.len()).unwrap_or(0);
        let max_slot = fields
            .iter()
            .map(|(fname, _)| self.field_slot_for(Some(&clean), fname) + 1)
            .max()
            .unwrap_or(1);
        decl_len.max(max_slot).max(1)
    }

    fn field_type_name(&self, rec_name: Option<&str>, field: &str) -> Option<String> {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some((_, ty)) = fields.iter().find(|(n, _)| n == field) {
                    if !ty.is_empty() {
                        return Some(ty.clone());
                    }
                }
            }
        }
        None
    }

    fn field_slot(&mut self, field: &str) -> usize {
        if let Some(&idx) = self.field_index.get(field) {
            return idx;
        }
        let next = self.field_index.len();
        self.field_index.insert(field.to_string(), next);
        next
    }

    fn tag_for(&mut self, variant: &str) -> i64 {
        if let Some(&t) = self.variant_tag.get(variant) {
            return t;
        }
        let next = self.variant_tag.len() as i64;
        self.variant_tag.insert(variant.to_string(), next);
        next
    }
}

fn resolve_method_sig<'a>(
    sigs: &'a BTreeMap<String, FnSig>,
    recv_ty: Option<&str>,
    method: &str,
) -> Option<&'a FnSig> {
    if let Some(rt) = recv_ty {
        let clean = strip_type_generics(rt);
        let exact = format!("__m__{}__{}", clean, method);
        if let Some(s) = sigs.get(&exact) {
            return Some(s);
        }
        let exact2 = format!("{}__{}", clean, method);
        if let Some(s) = sigs.get(&exact2) {
            return Some(s);
        }
    }
    let suffix = format!("__{}", method);
    sigs.get(method)
        .or_else(|| sigs.iter().find(|(k, _)| k.ends_with(&suffix)).map(|(_, s)| s))
}

fn select_reachable_functions<'a>(
    mir: &'a MirProgram,
    root_fns: Option<&[String]>,
) -> Vec<&'a MirFunction> {
    let Some(roots) = root_fns else {
        return mir.functions.iter().collect();
    };
    let fn_map: BTreeMap<&str, &MirFunction> = mir
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut queue: VecDeque<&str> = VecDeque::new();
    for r in roots {
        if fn_map.contains_key(r.as_str()) && visited.insert(r.as_str()) {
            queue.push_back(r.as_str());
        }
    }
    while let Some(name) = queue.pop_front() {
        let Some(mf) = fn_map.get(name) else {
            continue;
        };
        let mut const_texts: BTreeMap<MirVal, &str> = BTreeMap::new();
        for bb in &mf.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstText { dst, val } => {
                        const_texts.insert(*dst, val.as_str());
                    }
                    MirInst::Call { callee, args, .. } => {
                        if (callee == "__kova_fn_ptr" || callee == "__make_closure")
                            && !args.is_empty()
                        {
                            if let Some(&target_fn) = const_texts.get(&args[0]) {
                                if fn_map.contains_key(target_fn) && visited.insert(target_fn) {
                                    queue.push_back(target_fn);
                                }
                            }
                        } else if fn_map.contains_key(callee.as_str()) && visited.insert(callee.as_str()) {
                            queue.push_back(callee.as_str());
                        }
                    }
                    MirInst::MethodCall { method, .. } => {
                        if fn_map.contains_key(method.as_str()) && visited.insert(method.as_str()) {
                            queue.push_back(method.as_str());
                        }
                        let suffix = format!("__{}", method);
                        for &fname in fn_map.keys() {
                            if fname.ends_with(&suffix) && visited.insert(fname) {
                                queue.push_back(fname);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    mir.functions
        .iter()
        .filter(|f| visited.contains(f.name.as_str()))
        .collect()
}

/// Infer concrete `KirScalar` AND nominal type names (for per-record layouts & exact method dispatch)
/// for every `MirVal` and local variable slot in `f`.
fn infer_func_types(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    meta: Option<&KovaProgramMeta>,
) -> (
    BTreeMap<MirVal, KirScalar>,
    BTreeMap<String, KirScalar>,
    BTreeMap<MirVal, String>,
    BTreeMap<String, String>,
) {
    let mut local_tys: BTreeMap<String, KirScalar> = BTreeMap::new();
    let mut local_ty_names: BTreeMap<String, String> = BTreeMap::new();
    if let Some(m_locals) = meta.and_then(|m| m.fn_local_tys.get(&f.name)) {
        for (lname, tname) in m_locals {
            merge_ty_name(&mut local_ty_names, lname.clone(), tname);
        }
    }
    for ((pname, pty_name), pty) in f.params.iter().zip(f.param_types.iter()) {
        local_tys.insert(pname.clone(), mir_ty_to_kir_scalar(*pty));
        let clean = pty_name.trim().to_string();
        if !clean.is_empty() {
            merge_ty_name(&mut local_ty_names, pname.clone(), &clean);
        }
    }
    for (lname, lty) in &f.local_types {
        if *lty != MirType::Any {
            local_tys.entry(lname.clone()).or_insert(mir_ty_to_kir_scalar(*lty));
        }
    }

    // Track per-block enum variant narrowing (`EnumTagEq { dst: cond, target, variant }` + `Branch`)
    let mut bb_variant: BTreeMap<(BlockId, MirVal), String> = BTreeMap::new();
    let mut tag_eq_map: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::EnumTagEq { dst, target, variant } = inst {
                tag_eq_map.insert(*dst, (*target, variant.clone()));
            }
        }
    }
    for bb in &f.blocks {
        if let MirTerminator::Branch { cond, then_bb, .. } = &bb.term {
            if let Some((target, variant)) = tag_eq_map.get(cond) {
                bb_variant.insert((*then_bb, *target), variant.clone());
            }
        }
    }

    let mut val_tys: BTreeMap<MirVal, KirScalar> = BTreeMap::new();
    let mut val_ty_names: BTreeMap<MirVal, String> = BTreeMap::new();
    for (v, ty) in &f.val_types {
        if *ty != MirType::Any {
            val_tys.insert(*v, mir_ty_to_kir_scalar(*ty));
        }
    }

    for _ in 0..10 {
        for bb in &f.blocks {
            for bp in &bb.params {
                if bp.ty != MirType::Any {
                    val_tys.insert(bp.val, mir_ty_to_kir_scalar(bp.ty));
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, .. } | MirInst::ConstUnit { dst } => {
                        val_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::ConstFloat { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::F64);
                    }
                    MirInst::ConstBool { dst, .. } | MirInst::EnumTagEq { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::I1);
                    }
                    MirInst::ConstText { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, "Text");
                    }
                    MirInst::AllocRecord { dst, record, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, record.trim());
                    }
                    MirInst::AllocEnum { dst, enum_name, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, enum_name.trim());
                    }
                    MirInst::AllocList { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        let mut inferred = false;
                        for ev in elems {
                            if let Some(etn) = val_ty_names.get(ev).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("List[{}]", etn));
                                    inferred = true;
                                    break;
                                }
                            }
                        }
                        if !inferred {
                            merge_ty_name(&mut val_ty_names, *dst, "List");
                        }
                    }
                    MirInst::AllocTuple { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        if !elems.is_empty() {
                            let parts: Vec<String> = elems
                                .iter()
                                .map(|ev| {
                                    if let Some(etn) = val_ty_names.get(ev) {
                                        etn.clone()
                                    } else {
                                        match val_tys.get(ev).copied() {
                                            Some(KirScalar::I1) => "Bool".to_string(),
                                            Some(KirScalar::F64) => "Float".to_string(),
                                            Some(KirScalar::I64) => "Int".to_string(),
                                            _ => "Any".to_string(),
                                        }
                                    }
                                })
                                .collect();
                            merge_ty_name(&mut val_ty_names, *dst, &format!("Tuple[{}]", parts.join(", ")));
                        } else {
                            merge_ty_name(&mut val_ty_names, *dst, "Tuple");
                        }
                    }
                    MirInst::FieldStore { dst, target, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            merge_ty_name(&mut val_ty_names, *dst, &tn);
                        }
                    }
                    MirInst::LoadIndex { dst, target, index, .. } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        val_tys.entry(*index).or_insert(KirScalar::I64);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            if strip_type_generics(&tn) == "Bytes" || strip_type_generics(&tn) == "Text" {
                                val_tys.insert(*dst, KirScalar::I64);
                            } else if let Some(elem_tn) = extract_generic_arg(&tn, "List", 0) {
                                merge_ty_name(&mut val_ty_names, *dst, &elem_tn);
                                val_tys.insert(*dst, ty_name_to_kir_scalar(&elem_tn));
                            }
                        }
                    }
                    MirInst::StoreIndex { target, index, val, .. } => {
                        local_tys.entry(target.clone()).or_insert(KirScalar::Ptr);
                        val_tys.entry(*index).or_insert(KirScalar::I64);
                        if let Some(etn) = val_ty_names.get(val).cloned() {
                            if ty_specificity(&etn) >= 2 {
                                merge_ty_name(&mut local_ty_names, target.clone(), &format!("List[{}]", etn));
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        args,
                        ty,
                        ..
                    } => {
                        if method == "push" && args.len() == 1 {
                            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    merge_ty_name(&mut val_ty_names, *receiver, &format!("List[{}]", etn));
                                }
                            }
                        }
                        let recv_tn = val_ty_names.get(receiver).cloned();
                        if !matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits") {
                            val_tys.entry(*receiver).or_insert(KirScalar::Ptr);
                        }
                        let kt = match method.as_str() {
                            "len" | "byte_at" | "read_u16_le" | "read_u32_le" | "read_u64_le"
                            | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits" => {
                                KirScalar::I64
                            }
                            "is_empty" | "is_ok" | "is_some" | "is_null" | "starts_with"
                            | "ends_with" => KirScalar::I1,
                            "to_bytes" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Bytes");
                                KirScalar::Ptr
                            }
                            "to_text" | "display" | "trim" | "finish" | "message" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                                KirScalar::Ptr
                            }
                            "get" | "pop" | "last" => {
                                if let Some(etn) = recv_tn
                                    .as_deref()
                                    .and_then(|t| extract_generic_arg(t, "List", 0))
                                {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("Option[{}]", etn));
                                }
                                KirScalar::Ptr
                            }
                            _ => {
                                if let Some(sig) = resolve_method_sig(sigs, recv_tn.as_deref(), method) {
                                    if !sig.ret_ty_name.is_empty() {
                                        merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                                    }
                                    match sig.ret {
                                        KirRet::Void => KirScalar::I64,
                                        KirRet::Scalar(s) => s,
                                    }
                                } else {
                                    mir_ty_to_kir_scalar(*ty)
                                }
                            }
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::CastInt { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::FieldLoad { dst, target, field, ty, .. } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        let target_tn = val_ty_names.get(target).map(|s| s.as_str());
                        if let Some(ftn) = layouts.field_type_name(target_tn, field) {
                            if !ftn.is_empty() {
                                merge_ty_name(&mut val_ty_names, *dst, &ftn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(ty_name_to_kir_scalar(&ftn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::TupleLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            if let Some(etn) = extract_tuple_elem(&tn, *index) {
                                merge_ty_name(&mut val_ty_names, *dst, &etn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(ty_name_to_kir_scalar(&etn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::EnumFieldLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            let base = strip_type_generics(&tn);
                            let vname = bb_variant.get(&(bb.id, *target)).map(|s| s.as_str());
                            let inferred = if base == "Option" {
                                extract_generic_arg(&tn, "Option", 0)
                            } else if base == "Result" {
                                match vname {
                                    Some("Err") => extract_generic_arg(&tn, "Result", 1),
                                    _ => extract_generic_arg(&tn, "Result", 0),
                                }
                            } else if let Some(vn) = vname {
                                meta.and_then(|m| {
                                    m.enum_variant_fields
                                        .get(&(base.clone(), vn.to_string()))
                                        .and_then(|fs| fs.get(*index))
                                        .map(|s| s.clone())
                                })
                            } else {
                                None
                            };
                            if let Some(ftn) = inferred {
                                merge_ty_name(&mut val_ty_names, *dst, &ftn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(ty_name_to_kir_scalar(&ftn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::UnaryOp { dst, op, operand, ty } => {
                        let kt = if op == "Not" {
                            KirScalar::I1
                        } else if *ty == MirType::Float
                            || val_tys.get(operand) == Some(&KirScalar::F64)
                        {
                            KirScalar::F64
                        } else {
                            KirScalar::I64
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                        if op == "Concat" {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            val_tys.entry(*lhs).or_insert(KirScalar::Ptr);
                            val_tys.entry(*rhs).or_insert(KirScalar::Ptr);
                            if let Some(ltn) = val_ty_names.get(lhs).cloned().filter(|t| t.starts_with("List[")) {
                                merge_ty_name(&mut val_ty_names, *dst, &ltn);
                            } else if let Some(rtn) = val_ty_names.get(rhs).cloned().filter(|t| t.starts_with("List[")) {
                                merge_ty_name(&mut val_ty_names, *dst, &rtn);
                            } else {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            }
                        } else {
                            let is_fp = *ty == MirType::Float
                                || val_tys.get(lhs) == Some(&KirScalar::F64)
                                || val_tys.get(rhs) == Some(&KirScalar::F64);
                            let is_logic = matches!(op.as_str(), "And" | "Or" | "Implies");
                            let kt = match op.as_str() {
                                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                                | "UGe" | "And" | "Or" | "Implies" => KirScalar::I1,
                                _ if is_fp => KirScalar::F64,
                                _ => KirScalar::I64,
                            };
                            val_tys.insert(*dst, kt);
                            if is_logic {
                                val_tys.entry(*lhs).or_insert(KirScalar::I1);
                                val_tys.entry(*rhs).or_insert(KirScalar::I1);
                            } else if is_fp {
                                val_tys.entry(*lhs).or_insert(KirScalar::F64);
                                val_tys.entry(*rhs).or_insert(KirScalar::F64);
                            } else if !matches!(op.as_str(), "Eq" | "Ne") {
                                val_tys.entry(*lhs).or_insert(KirScalar::I64);
                                val_tys.entry(*rhs).or_insert(KirScalar::I64);
                            } else if let Some(&lt) = val_tys.get(lhs) {
                                val_tys.entry(*rhs).or_insert(lt);
                            } else if let Some(&rt) = val_tys.get(rhs) {
                                val_tys.entry(*lhs).or_insert(rt);
                            }
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(&vt) = val_tys.get(val) {
                            local_tys.entry(name.clone()).or_insert(vt);
                        } else if let Some(&lt) = local_tys.get(name) {
                            val_tys.entry(*val).or_insert(lt);
                        }
                        if let Some(tn) = val_ty_names.get(val).cloned() {
                            merge_ty_name(&mut local_ty_names, name.clone(), &tn);
                        }
                        if let Some(tn) = local_ty_names.get(name).cloned() {
                            merge_ty_name(&mut val_ty_names, *val, &tn);
                        }
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        if let Some(&lt) = local_tys.get(name) {
                            val_tys.insert(*dst, lt);
                        } else if let Some(&dt) = val_tys.get(dst) {
                            local_tys.insert(name.clone(), dt);
                        } else if *ty != MirType::Any {
                            let kt = mir_ty_to_kir_scalar(*ty);
                            local_tys.insert(name.clone(), kt);
                            val_tys.insert(*dst, kt);
                        }
                        if let Some(tn) = local_ty_names.get(name).cloned() {
                            merge_ty_name(&mut val_ty_names, *dst, &tn);
                        }
                        if let Some(tn) = val_ty_names.get(dst).cloned() {
                            merge_ty_name(&mut local_ty_names, name.clone(), &tn);
                        }
                    }
                    MirInst::Call { dst, callee, args, ty } => {
                        if matches!(callee.as_str(), "push" | "__tn_bi_List_push") && args.len() == 2 {
                            if let Some(etn) = val_ty_names.get(&args[1]).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    let lt = format!("List[{}]", etn);
                                    merge_ty_name(&mut val_ty_names, args[0], &lt);
                                    merge_ty_name(&mut val_ty_names, *dst, &lt);
                                }
                            }
                        } else if matches!(callee.as_str(), "list_filled" | "List.filled") && args.len() == 2 {
                            if let Some(etn) = val_ty_names.get(&args[1]).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("List[{}]", etn));
                                }
                            }
                        } else if matches!(callee.as_str(), "list_pop_shrink" | "__mir_slice") && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &tn);
                            }
                        }
                        if let Some(sig) = sigs.get(callee) {
                            for (ai, a) in args.iter().enumerate() {
                                if !sig.inout_indices.contains(&ai) {
                                    if let Some(&pt) = sig.params.get(ai) {
                                        val_tys.entry(*a).or_insert(pt);
                                    }
                                    if let Some(ptn) = sig.param_ty_names.get(ai) {
                                        if !ptn.is_empty() {
                                            merge_ty_name(&mut val_ty_names, *a, ptn);
                                        }
                                    }
                                }
                            }
                            if !sig.ret_ty_name.is_empty() {
                                merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                            }
                            let kt = match sig.ret {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if let Some((_, ret_opt)) =
                            meta.and_then(|m| m.extern_fns.get(callee))
                        {
                            let kt = match ty_name_to_kir_ret(ret_opt.as_deref()) {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if matches!(
                            callee.as_str(),
                            "__mir_to_float"
                                | "int_to_float"
                                | "int_to_f32"
                                | "__mir_to_f32"
                                | "float_to_f32"
                                | "f32_to_f64"
                                | "Float.from_bits"
                                | "f64_from_bits"
                                | "Float32.from_bits"
                                | "f32_from_bits"
                                | "parse_float"
                                | "parse_f32"
                        ) {
                            val_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(callee.as_str(), "float_is_nan" | "is_finite") {
                            val_tys.insert(*dst, KirScalar::I1);
                        } else if matches!(
                            callee.as_str(),
                            "push"
                                | "list_filled"
                                | "List.filled"
                                | "list_pop_shrink"
                                | "Bytes.new"
                                | "Bytes.filled"
                                | "bytes_new"
                                | "bytes_filled"
                                | "bytes_set"
                                | "bytes_push"
                                | "bytes_append"
                                | "bytes_ptr"
                                | "text_cstr_ptr"
                                | "list_data_ptr"
                                | "bytes_push_u32_be"
                                | "bytes_push_u64_be"
                                | "text_to_bytes"
                                | "bytes_to_text"
                                | "Text.from_int"
                                | "Text.from_float"
                                | "Text.from_byte"
                                | "Text.from_cstr"
                                | "int_to_text"
                                | "float_to_text"
                                | "f32_to_text"
                                | "float_fmt_fixed"
                                | "byte_to_text"
                                | "int_fmt_radix"
                                | "__mir_slice"
                                | "__kova_bytes_data_ptr"
                                | "__kova_text_cstr_ptr"
                                | "__kova_list_data_ptr"
                                | "__kova_fn_ptr"
                                | "__make_closure"
                                | "__cell_new"
                        ) {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            if matches!(callee.as_str(), "Bytes.new" | "Bytes.filled" | "bytes_new" | "text_to_bytes") {
                                merge_ty_name(&mut val_ty_names, *dst, "Bytes");
                            } else if matches!(callee.as_str(), "bytes_to_text" | "Text.from_int" | "Text.from_float" | "Text.from_byte" | "Text.from_cstr" | "int_to_text" | "float_to_text" | "f32_to_text" | "float_fmt_fixed" | "byte_to_text" | "int_fmt_radix") {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            }
                        } else if matches!(
                            callee.as_str(),
                            "__mir_assert"
                                | "__print_int"
                                | "__print_bool"
                                | "__print_float"
                                | "__print_text"
                                | "__print_int_part"
                                | "__print_bool_part"
                                | "__print_text_part"
                                | "print"
                                | "println"
                                | "Console.print"
                                | "Console.println"
                                | "Console.eprint"
                                | "Console.eprintln"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "__mir_to_int"
                                | "float_to_int"
                                | "f32_to_bits"
                                | "f64_to_bits"
                                | "float_bits"
                                | "ctz"
                                | "popcnt"
                                | "len"
                                | "list_elem_stride"
                                | "byte_at"
                                | "bytes_get"
                                | "bytes_read_u32_be"
                                | "__cell_set"
                        ) {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if let Some(spec) = taut_lower::common::CORE_SYSCALLS
                            .iter()
                            .find(|s| s.taut_name == callee.as_str() && !s.c_symbol.is_empty())
                        {
                            let kt = if spec.returns_rc || spec.returns_text {
                                KirScalar::Ptr
                            } else if spec.returns_float {
                                KirScalar::F64
                            } else if spec.ret_ty == "Bool" {
                                KirScalar::I1
                            } else {
                                KirScalar::I64
                            };
                            val_tys.insert(*dst, kt);
                            if spec.returns_text {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            }
                        } else {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    _ => {}
                }
            }
            // Propagate argument types & nominal type names BOTH forward & backward across CFG edges!
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                        for (a, p) in args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
                }
                MirTerminator::Branch {
                    cond,
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                } => {
                    val_tys.entry(*cond).or_insert(KirScalar::I1);
                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == *then_bb) {
                        for (a, p) in then_args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
                    if let Some(ebb) = f.blocks.iter().find(|b| b.id == *else_bb) {
                        for (a, p) in else_args.iter().zip(ebb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
                }
                MirTerminator::Return(Some(rv)) => {
                    if let Some(fsig) = sigs.get(&f.name) {
                        if let KirRet::Scalar(rs) = fsig.ret {
                            val_tys.entry(*rv).or_insert(rs);
                        }
                        if !fsig.ret_ty_name.is_empty() {
                            merge_ty_name(&mut val_ty_names, *rv, &fsig.ret_ty_name);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Guarantee every referenced local slot has a concrete KIR type
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. } | MirInst::StoreLocal { name, .. } => {
                    local_tys.entry(name.clone()).or_insert(KirScalar::I64);
                }
                _ => {}
            }
        }
    }

    (val_tys, local_tys, val_ty_names, local_ty_names)
}

fn reachable_block_ids(f: &MirFunction) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    let Some(entry) = f.blocks.first() else {
        return visited;
    };
    let mut queue = VecDeque::new();
    visited.insert(entry.id);
    queue.push_back(entry.id);
    let blk_map: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    while let Some(bid) = queue.pop_front() {
        let Some(bb) = blk_map.get(&bid) else {
            continue;
        };
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if visited.insert(*target) {
                    queue.push_back(*target);
                }
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                if visited.insert(*then_bb) {
                    queue.push_back(*then_bb);
                }
                if visited.insert(*else_bb) {
                    queue.push_back(*else_bb);
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    visited
}

fn is_kir_tailcall_chain(
    bb: &BasicBlock,
    call_idx: usize,
    dst: MirVal,
    caller_ret: KirRet,
    blk_by_id: &BTreeMap<BlockId, &BasicBlock>,
) -> bool {
    if bb.insts[call_idx + 1..]
        .iter()
        .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
    {
        return false;
    }
    let mut tracked = Some(dst);
    let mut cur_term = &bb.term;
    for _ in 0..8 {
        match cur_term {
            MirTerminator::Return(Some(rv)) => {
                return match caller_ret {
                    KirRet::Void => true,
                    KirRet::Scalar(_) => tracked == Some(*rv),
                };
            }
            MirTerminator::Return(None) => return caller_ret == KirRet::Void,
            MirTerminator::Jump { target, args } => {
                let Some(next_bb) = blk_by_id.get(target) else {
                    return false;
                };
                if next_bb
                    .insts
                    .iter()
                    .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
                {
                    return false;
                }
                if args.len() != next_bb.params.len() {
                    return false;
                }
                if let Some(tv) = tracked {
                    if let Some(pos) = args.iter().position(|a| *a == tv) {
                        tracked = Some(next_bb.params[pos].val);
                    } else {
                        tracked = None;
                    }
                }
                cur_term = &next_bb.term;
            }
            _ => return false,
        }
    }
    false
}

fn reg_name(v: MirVal) -> String {
    format!("%m{}", v.0)
}

fn coerce_reg<F: FnMut(&str) -> String>(
    out: &mut String,
    fresh: &mut F,
    used_bcast: &mut bool,
    reg: String,
    have: KirScalar,
    want: KirScalar,
) -> String {
    if have == want {
        return reg;
    }
    match (have, want) {
        (KirScalar::I1, KirScalar::I64) => {
            let t = fresh("cz");
            let _ = writeln!(out, "    {} = zext.i64 {}", t, reg);
            t
        }
        (KirScalar::I64, KirScalar::I1) => {
            let z = fresh("cz0");
            let t = fresh("cb");
            let _ = writeln!(out, "    {} = const.i64 0", z);
            let _ = writeln!(out, "    {} = icmp.ne.i1 {}, {}", t, reg, z);
            t
        }
        (KirScalar::I1, KirScalar::Ptr | KirScalar::F64) => {
            *used_bcast = true;
            let z = fresh("cz");
            let t = fresh("cbc");
            let _ = writeln!(out, "    {} = zext.i64 {}", z, reg);
            let _ = writeln!(out, "    store %bcast, {}, align 8", z);
            let _ = writeln!(
                out,
                "    {} = load.{} %bcast, align {}",
                t,
                want.kir_name(),
                want.align()
            );
            t
        }
        (KirScalar::Ptr | KirScalar::F64, KirScalar::I1) => {
            *used_bcast = true;
            let iv = fresh("ci");
            let z = fresh("cz0");
            let t = fresh("cb");
            let _ = writeln!(out, "    store %bcast, {}, align 8", reg);
            let _ = writeln!(out, "    {} = load.i64 %bcast, align 8", iv);
            let _ = writeln!(out, "    {} = const.i64 0", z);
            let _ = writeln!(out, "    {} = icmp.ne.i1 {}, {}", t, iv, z);
            t
        }
        _ => {
            *used_bcast = true;
            let t = fresh("cbc");
            let _ = writeln!(out, "    store %bcast, {}, align 8", reg);
            let _ = writeln!(
                out,
                "    {} = load.{} %bcast, align {}",
                t,
                want.kir_name(),
                want.align()
            );
            t
        }
    }
}

fn emit_ext_call<F: FnMut(&str) -> String>(
    out: &mut String,
    fresh: &mut F,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    sym: &str,
    param_tys: &[KirScalar],
    ret_ty: KirRet,
    args: &[MirVal],
) {
    let p_str: Vec<&str> = param_tys.iter().map(|t| t.kir_name()).collect();
    let r_str = match ret_ty {
        KirRet::Void => String::new(),
        KirRet::Scalar(s) => s.kir_name().to_string(),
    };
    extern_decls.entry(sym.to_string()).or_insert_with(|| {
        format!("extern fn @{}({}) -> ({}) cc(c)", sym, p_str.join(", "), r_str)
    });
    let mut cargs = Vec::with_capacity(args.len());
    for (ai, a) in args.iter().enumerate() {
        let want = param_tys.get(ai).copied().unwrap_or(KirScalar::I64);
        let have = emitted_tys.get(a).copied().unwrap_or(want);
        cargs.push(coerce_reg(out, fresh, used_bcast, reg_name(*a), have, want));
    }
    match ret_ty {
        KirRet::Void => {
            let _ = writeln!(out, "    call.void @{}({})", sym, cargs.join(", "));
            let _ = writeln!(out, "    {} = const.i64 0", reg_name(dst));
            emitted_tys.insert(dst, KirScalar::I64);
        }
        KirRet::Scalar(s) => {
            let _ = writeln!(out, "    {} = call.{} @{}({})", reg_name(dst), s.kir_name(), sym, cargs.join(", "));
            emitted_tys.insert(dst, s);
        }
    }
}

fn blk_label(id: BlockId) -> String {
    format!("bb{}", id.0)
}

fn detect_uses_taut_rt(funcs: &[&MirFunction]) -> bool {
    for f in funcs {
        let returns_ptr = mir_ty_to_kir_ret(f.ret_mir_ty) == KirRet::Scalar(KirScalar::Ptr);
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::AllocList { .. }
                    | MirInst::LoadIndex { .. }
                    | MirInst::StoreIndex { .. }
                    | MirInst::MethodCall { .. } => return true,
                    MirInst::BinOp { op, .. } if op == "Concat" => return true,
                    MirInst::Call { callee, .. }
                        if matches!(
                            callee.as_str(),
                            "push"
                                | "list_filled"
                                | "List.filled"
                                | "list_pop_shrink"
                                | "Bytes.new"
                                | "Bytes.filled"
                                | "bytes_new"
                                | "bytes_filled"
                                | "bytes_set"
                                | "bytes_get"
                                | "bytes_push"
                                | "bytes_append"
                                | "bytes_ptr"
                                | "text_cstr_ptr"
                                | "list_data_ptr"
                                | "bytes_to_text"
                                | "text_to_bytes"
                                | "byte_at"
                                | "bytes_push_u32_be"
                                | "bytes_push_u64_be"
                                | "bytes_read_u32_be"
                                | "__make_closure"
                                | "__call_closure"
                                | "__closure_get"
                                | "__cell_new"
                                | "__cell_get"
                                | "__cell_set"
                                | "Text.from_int"
                                | "Text.from_float"
                                | "Text.from_byte"
                                | "Text.from_cstr"
                                | "int_to_text"
                                | "float_to_text"
                                | "f32_to_text"
                                | "float_fmt_fixed"
                                | "byte_to_text"
                                | "int_fmt_radix"
                                | "parse_float"
                                | "parse_f32"
                                | "f32_to_bits"
                                | "f64_to_bits"
                                | "float_bits"
                                | "Float.from_bits"
                                | "f64_from_bits"
                                | "Float32.from_bits"
                                | "f32_from_bits"
                                | "float_to_f32"
                                | "ctz"
                                | "popcnt"
                                | "__mir_slice"
                                | "__kova_bytes_data_ptr"
                                | "__kova_text_cstr_ptr"
                                | "__kova_list_data_ptr"
                                | "Console.print"
                                | "Console.println"
                                | "Console.eprint"
                                | "Console.eprintln"
                        ) || (!matches!(callee.as_str(), "int_to_float" | "float_to_int")
                            && taut_lower::common::CORE_SYSCALLS
                                .iter()
                                .any(|s| s.taut_name == callee.as_str() && !s.c_symbol.is_empty())) =>
                    {
                        return true;
                    }
                    MirInst::AllocRecord { .. }
                    | MirInst::AllocTuple { .. }
                    | MirInst::AllocEnum { .. }
                        if returns_ptr =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

/// Detect `>= 3`-way integer equality `Branch` chains (`if x == C0 -> t0 else if x == C1 -> t1 ...`)
/// so Kova lowers them to O(1) PC-relative jump tables (`OP_SWITCH`)!
struct SwitchPlan {
    scrut: MirVal,
    default_bb: BlockId,
    cases: Vec<(i64, BlockId)>,
    absorbed_blocks: BTreeSet<BlockId>,
}

fn detect_switch_plans(
    f: &MirFunction,
    reachable: &BTreeSet<BlockId>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
) -> BTreeMap<BlockId, SwitchPlan> {
    let blk_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    // Count incoming edges per block so we ONLY absorb intermediate chain blocks with pred_count == 1
    let mut pred_count: BTreeMap<BlockId, usize> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                *pred_count.entry(*target).or_insert(0) += 1;
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                *pred_count.entry(*then_bb).or_insert(0) += 1;
                *pred_count.entry(*else_bb).or_insert(0) += 1;
            }
            _ => {}
        }
    }

    // Helper: check if `bb` ends with `Branch { cond, then_bb, then_args: [], else_bb, else_args: [] }`
    // where `cond` is `BinOp { op: "Eq", lhs, rhs }` comparing an `i64` scrutinee against an `i64` constant!
    let extract_eq_branch = |bb: &BasicBlock, allow_other_insts: bool| -> Option<(MirVal, i64, BlockId, BlockId)> {
        let MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } = &bb.term
        else {
            return None;
        };
        if !then_args.is_empty() || !else_args.is_empty() {
            return None;
        }
        let mut const_ints: BTreeMap<MirVal, i64> = BTreeMap::new();
        let mut eq_pair: Option<(MirVal, MirVal)> = None;
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    const_ints.insert(*dst, *val);
                }
                MirInst::BinOp { dst, op, lhs, rhs, .. } if dst == cond && op == "Eq" => {
                    eq_pair = Some((*lhs, *rhs));
                }
                MirInst::RcMove { .. } => {}
                _ if !allow_other_insts => return None,
                _ => {}
            }
        }
        let (lhs, rhs) = eq_pair?;
        let (scrut, cval) = if let Some(&c) = const_ints.get(&rhs) {
            (lhs, c)
        } else if let Some(&c) = const_ints.get(&lhs) {
            (rhs, c)
        } else {
            return None;
        };
        if val_tys.get(&scrut).copied().unwrap_or(KirScalar::I64) != KirScalar::I64 {
            return None;
        }
        if cval < i32::MIN as i64 || cval > i32::MAX as i64 {
            return None;
        }
        Some((scrut, cval, *then_bb, *else_bb))
    };

    let mut plans: BTreeMap<BlockId, SwitchPlan> = BTreeMap::new();
    let mut globally_absorbed: BTreeSet<BlockId> = BTreeSet::new();

    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || globally_absorbed.contains(&bb.id) {
            continue;
        }
        let Some((scrut, c0, t0, mut next_else)) = extract_eq_branch(bb, true) else {
            continue;
        };
        let mut cases = vec![(c0, t0)];
        let mut seen_vals = BTreeSet::new();
        seen_vals.insert(c0);
        let mut absorbed = BTreeSet::new();

        while cases.len() < 256 {
            if globally_absorbed.contains(&next_else) || absorbed.contains(&next_else) {
                break;
            }
            if pred_count.get(&next_else).copied().unwrap_or(0) != 1 {
                break;
            }
            let Some(ebb) = blk_by_id.get(&next_else) else {
                break;
            };
            if !ebb.params.is_empty() {
                break;
            }
            let Some((escrut, ck, tk, nelse)) = extract_eq_branch(ebb, false) else {
                break;
            };
            if escrut != scrut || !seen_vals.insert(ck) {
                break;
            }
            absorbed.insert(next_else);
            cases.push((ck, tk));
            next_else = nelse;
        }

        // Only emit OP_SWITCH when >= 3 cases and default target has 0 block params!
        let default_ok = blk_by_id
            .get(&next_else)
            .is_some_and(|db| db.params.is_empty());
        if cases.len() >= 3 && default_ok {
            for &ab in &absorbed {
                globally_absorbed.insert(ab);
            }
            plans.insert(
                bb.id,
                SwitchPlan {
                    scrut,
                    default_bb: next_else,
                    cases,
                    absorbed_blocks: absorbed,
                },
            );
        }
    }

    plans
}

pub fn emit_kir_from_mir(
    mir: &MirProgram,
    opts: &KirEmitOptions,
) -> Result<KirModuleOutput, String> {
    let funcs = select_reachable_functions(mir, opts.root_fns.as_deref());
    if funcs.is_empty() {
        return Err("Kova backend: no reachable MIR functions to emit".to_string());
    }

    let uses_taut_rt = detect_uses_taut_rt(&funcs)
        || opts
            .meta
            .as_ref()
            .is_some_and(|m| !m.extern_fns.is_empty() || !m.c_sources.is_empty());
    let mut layouts = LayoutTables::collect(&funcs, opts.meta.as_ref());

    // Build signature table for all selected functions first
    let mut sigs: BTreeMap<String, FnSig> = BTreeMap::new();
    let mut entry_fn: Option<String> = None;
    let mut entry_returns_unit = false;
    let mut entry_returns_bool = false;
    let mut entry_returns_float = false;

    for f in &funcs {
        let inout_indices: BTreeSet<usize> = f.inout_params.iter().copied().collect();
        let kir_name = if f.name == "main" && opts.rename_main_for_c_entry {
            "taut_main".to_string()
        } else {
            sanitize_kir_ident(&f.name)
        };
        let mut params = Vec::with_capacity(f.param_types.len());
        for (idx, pty) in f.param_types.iter().enumerate() {
            if inout_indices.contains(&idx) {
                params.push(KirScalar::Ptr);
            } else {
                params.push(mir_ty_to_kir_scalar(*pty));
            }
        }
        let ret = mir_ty_to_kir_ret(f.ret_mir_ty);
        if f.name == "main" {
            entry_fn = Some(kir_name.clone());
            entry_returns_unit = ret == KirRet::Void;
            entry_returns_bool = ret == KirRet::Scalar(KirScalar::I1);
            entry_returns_float = ret == KirRet::Scalar(KirScalar::F64);
        }
        let param_ty_names: Vec<String> = f.params.iter().map(|(_, t)| t.trim().to_string()).collect();
        let mir_ret_tn = f.ret_ty.trim().to_string();
        let meta_ret_tn = opts
            .meta
            .as_ref()
            .and_then(|m| m.fn_ret_tys.get(&f.name))
            .cloned()
            .unwrap_or_default();
        let ret_ty_name = if ty_specificity(&meta_ret_tn) > ty_specificity(&mir_ret_tn) {
            meta_ret_tn
        } else {
            mir_ret_tn
        };
        sigs.insert(
            f.name.clone(),
            FnSig {
                kir_name,
                params,
                param_ty_names,
                inout_indices,
                ret,
                ret_ty_name,
            },
        );
    }

    let mut extern_decls: BTreeMap<String, String> = BTreeMap::new();
    let mut data_blobs: Vec<(String, Vec<u8>)> = Vec::new();
    let mut str_blob_cache: BTreeMap<String, String> = BTreeMap::new();
    let mut body_out = String::new();
    let mut emitted_fns = Vec::new();
    let mut nsw_ops = 0usize;
    let mut ovf_ops = 0usize;
    let mut tailcalls = 0usize;
    let mut switches = 0usize;

    for f in &funcs {
        let sig = sigs[&f.name].clone();
        let (val_tys, local_tys, val_ty_names, local_ty_names) =
            infer_func_types(f, &sigs, &layouts, opts.meta.as_ref());
        let mut const_text_vals: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut val_field_origin: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstText { dst, val } => {
                        const_text_vals.insert(*dst, val.clone());
                    }
                    MirInst::FieldLoad { dst, target, field, .. } => {
                        val_field_origin.insert(*dst, (*target, field.clone()));
                    }
                    _ => {}
                }
            }
        }
        let reachable = reachable_block_ids(f);
        let switch_plans = detect_switch_plans(f, &reachable, &val_tys);
        let mut all_absorbed: BTreeSet<BlockId> = BTreeSet::new();
        for sp in switch_plans.values() {
            for &ab in &sp.absorbed_blocks {
                all_absorbed.insert(ab);
            }
        }
        let Some(first_bb) = f.blocks.first() else {
            return Err(format!("MIR function `{}` has no basic blocks", f.name));
        };
        if !first_bb.params.is_empty() {
            return Err(format!(
                "MIR function `{}` entry block unexpectedly has {} block params",
                f.name,
                first_bb.params.len()
            ));
        }

        let param_list: Vec<&str> = sig.params.iter().map(|s| s.kir_name()).collect();
        let ret_str = match sig.ret {
            KirRet::Void => String::new(),
            KirRet::Scalar(s) => s.kir_name().to_string(),
        };
        let _ = writeln!(
            body_out,
            "\nfn @{}({}) -> ({}) cc(c) {{",
            sig.kir_name,
            param_list.join(", "),
            ret_str
        );

        let entry_params: Vec<String> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, s)| format!("{} %p{}", s.kir_name(), i))
            .collect();
        let _ = writeln!(body_out, "entry({}):", entry_params.join(", "));

        // Map `inout` param names directly to their incoming `ptr<as0>` parameter!
        let mut inout_param_map: BTreeMap<String, usize> = BTreeMap::new();
        for (pi, (pname, _)) in f.params.iter().enumerate() {
            if sig.inout_indices.contains(&pi) {
                inout_param_map.insert(pname.clone(), pi);
            }
        }

        let mut slot_regs: BTreeMap<String, (String, KirScalar)> = BTreeMap::new();
        for (slot_idx, (lname, &lty)) in local_tys.iter().enumerate() {
            if let Some(&pi) = inout_param_map.get(lname) {
                slot_regs.insert(lname.clone(), (format!("%p{}", pi), lty));
            } else {
                let sreg = format!("%slot{}", slot_idx);
                let _ = writeln!(body_out, "    {} = stack_slot.noescape.ptr<as0> 8, align 8", sreg);
                slot_regs.insert(lname.clone(), (sreg, lty));
            }
        }
        for (pi, (pname, _)) in f.params.iter().enumerate() {
            if !sig.inout_indices.contains(&pi) {
                let (sreg, lty) = &slot_regs[pname];
                let _ = writeln!(body_out, "    store {}, %p{}, align {}", sreg, pi, lty.align());
            }
        }

        // Pre-allocate entry-block stack slots for POD aggregate allocations when NOT using heap runtime!
        let mut agg_slots: BTreeMap<MirVal, String> = BTreeMap::new();
        if !uses_taut_rt {
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || all_absorbed.contains(&bb.id) {
                    continue;
                }
                for inst in &bb.insts {
                    let slot_bytes = match inst {
                        MirInst::AllocTuple { dst, elems } => Some((*dst, elems.len().max(1) * 8)),
                        MirInst::AllocRecord { dst, record, fields, .. } => {
                            let words = layouts.record_word_count(record, fields);
                            Some((*dst, words * 8))
                        }
                        MirInst::AllocEnum { dst, fields, .. } => {
                            Some((*dst, (fields.len() + 1) * 8))
                        }
                        _ => None,
                    };
                    if let Some((dst, nbytes)) = slot_bytes {
                        let sname = format!("%agg_{}", dst.0);
                        let _ = writeln!(
                            body_out,
                            "    {} = stack_slot.noescape.ptr<as0> {}, align 8",
                            sname, nbytes
                        );
                        agg_slots.insert(dst, sname);
                    }
                }
            }
        }

        let mut inout_spill_slots: BTreeMap<(MirVal, usize), String> = BTreeMap::new();
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) || all_absorbed.contains(&bb.id) {
                continue;
            }
            for inst in &bb.insts {
                if let MirInst::Call { dst, callee, args, .. } = inst {
                    if let Some(csig) = sigs.get(callee) {
                        let wb_map: BTreeMap<usize, String> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|pairs| pairs.iter().cloned().collect())
                            .unwrap_or_default();
                        for (ai, a) in args.iter().enumerate() {
                            if csig.inout_indices.contains(&ai)
                                && !wb_map.contains_key(&ai)
                                && !val_field_origin.contains_key(a)
                            {
                                let sname = format!("%iosp_{}_{}", dst.0, ai);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = stack_slot.noescape.ptr<as0> 8, align 8",
                                    sname
                                );
                                inout_spill_slots.insert((*dst, ai), sname);
                            }
                        }
                    }
                }
            }
        }

        let bcast_insert_pos = body_out.len();
        let mut used_bcast = false;
        let _ = writeln!(body_out, "    jmp {}()", blk_label(first_bb.id));

        let mut tmp_counter = 0usize;
        let mut next_tmp = |prefix: &str| -> String {
            let id = tmp_counter;
            tmp_counter += 1;
            format!("%{}_{}", prefix, id)
        };
        let mut split_counter = 0usize;
        let blk_by_id: BTreeMap<BlockId, &BasicBlock> =
            f.blocks.iter().map(|b| (b.id, b)).collect();
        let mut emitted_tys: BTreeMap<MirVal, KirScalar> = val_tys.clone();
        for bb in &f.blocks {
            for bp in &bb.params {
                let kt = val_tys.get(&bp.val).copied().unwrap_or(KirScalar::I64);
                emitted_tys.insert(bp.val, kt);
            }
        }

        for bb in &f.blocks {
            if !reachable.contains(&bb.id) || all_absorbed.contains(&bb.id) {
                continue;
            }
            let bparams: Vec<String> = bb
                .params
                .iter()
                .map(|bp| {
                    let kt = val_tys.get(&bp.val).copied().unwrap_or(KirScalar::I64);
                    format!("{} {}", kt.kir_name(), reg_name(bp.val))
                })
                .collect();
            let _ = writeln!(body_out, "{}({}):", blk_label(bb.id), bparams.join(", "));

            // Detect tail-call opportunity (never tailcall across inout params or stack-arg calls!)
            let tailcall_idx: Option<usize> = bb
                .insts
                .iter()
                .rposition(|inst| !matches!(inst, MirInst::RcMove { .. }))
                .filter(|&idx| {
                    if let MirInst::Call { dst, callee, args, .. } = &bb.insts[idx] {
                        args.len() <= 8
                            && sig.inout_indices.is_empty()
                            && sigs.get(callee).is_some_and(|csig| {
                                csig.inout_indices.is_empty()
                                    && csig.ret == sig.ret
                                    && is_kir_tailcall_chain(bb, idx, *dst, sig.ret, &blk_by_id)
                            })
                    } else {
                        false
                    }
                });

            let mut emitted_tail = false;

            for (ii, inst) in bb.insts.iter().enumerate() {
                if tailcall_idx == Some(ii) {
                    if let MirInst::Call { callee, args, .. } = inst {
                        let csig = &sigs[callee];
                        let mut arg_s = Vec::with_capacity(args.len());
                        for (ai, a) in args.iter().enumerate() {
                            let have = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                            let want = csig.params.get(ai).copied().unwrap_or(have);
                            arg_s.push(coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(*a),
                                have,
                                want,
                            ));
                        }
                        let _ = writeln!(
                            body_out,
                            "    tailcall @{}({})",
                            csig.kir_name,
                            arg_s.join(", ")
                        );
                        tailcalls += 1;
                        emitted_tail = true;
                        break;
                    }
                }

                match inst {
                    MirInst::ConstInt { dst, val } => {
                        let _ = writeln!(body_out, "    {} = const.i64 {}", reg_name(*dst), val);
                    }
                    MirInst::ConstFloat { dst, val } => {
                        let bits = val.to_bits() as i64;
                        let _ = writeln!(body_out, "    {} = const.f64 {}", reg_name(*dst), bits);
                    }
                    MirInst::ConstBool { dst, val } => {
                        let _ = writeln!(
                            body_out,
                            "    {} = const.i1 {}",
                            reg_name(*dst),
                            if *val { 1 } else { 0 }
                        );
                    }
                    MirInst::ConstText { dst, val } => {
                        let raw = val.as_bytes();
                        if uses_taut_rt {
                            let sym = if let Some(existing) = str_blob_cache.get(val) {
                                existing.clone()
                            } else {
                                let name = format!("str_{}", data_blobs.len());
                                let mut payload = raw.to_vec();
                                payload.push(0); // NUL terminator for safe C interop
                                data_blobs.push((name.clone(), payload));
                                str_blob_cache.insert(val.clone(), name.clone());
                                name
                            };
                            extern_decls.insert(
                                "kova_taut_text_new".to_string(),
                                "extern fn @kova_taut_text_new(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let raw_p = next_tmp("tptr");
                            let len_r = next_tmp("tlen");
                            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", raw_p, sym);
                            let _ = writeln!(body_out, "    {} = const.i64 {}", len_r, raw.len());
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @kova_taut_text_new({}, {})",
                                reg_name(*dst),
                                raw_p,
                                len_r
                            );
                        } else {
                            let sym = if let Some(existing) = str_blob_cache.get(val) {
                                existing.clone()
                            } else {
                                let name = format!("str_{}", data_blobs.len());
                                let mut payload = Vec::with_capacity(8 + raw.len());
                                payload.extend_from_slice(&(raw.len() as u64).to_le_bytes());
                                payload.extend_from_slice(raw);
                                data_blobs.push((name.clone(), payload));
                                str_blob_cache.insert(val.clone(), name.clone());
                                name
                            };
                            let _ = writeln!(
                                body_out,
                                "    {} = sym_addr.ptr<as0> @{}",
                                reg_name(*dst),
                                sym
                            );
                        }
                    }
                    MirInst::ConstUnit { dst } => {
                        let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let dty = val_tys.get(dst).copied().unwrap_or(*lty);
                        if *lty == dty {
                            let _ = writeln!(
                                body_out,
                                "    {} = load.{} {}, align {}",
                                reg_name(*dst),
                                lty.kir_name(),
                                sreg,
                                lty.align()
                            );
                        } else {
                            let raw_v = next_tmp("ll");
                            let _ = writeln!(
                                body_out,
                                "    {} = load.{} {}, align {}",
                                raw_v,
                                lty.kir_name(),
                                sreg,
                                lty.align()
                            );
                            let co = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                raw_v,
                                *lty,
                                dty,
                            );
                            let _ = writeln!(
                                body_out,
                                "    {} = freeze.{} {}",
                                reg_name(*dst),
                                dty.kir_name(),
                                co
                            );
                        }
                        emitted_tys.insert(*dst, dty);
                    }
                    MirInst::StoreLocal { name, val } => {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let have = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                        let vreg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*val),
                            have,
                            *lty,
                        );
                        let _ = writeln!(
                            body_out,
                            "    store {}, {}, align {}",
                            sreg,
                            vreg,
                            lty.align()
                        );
                    }
                    MirInst::AllocTuple { dst, elems } => {
                        let sname = if uses_taut_rt {
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nw = next_tmp("nw");
                            let base = next_tmp("hagg");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, elems.len().max(1));
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", base, nw);
                            base
                        } else {
                            agg_slots[dst].clone()
                        };
                        for (ei, ev) in elems.iter().enumerate() {
                            let off = next_tmp("toff");
                            let ptr = next_tmp("tptr");
                            let ety = val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = const.i64 {}", off, ei * 8);
                            let _ = writeln!(
                                body_out,
                                "    {} = ptr_add.ptr<as0> {}, {}",
                                ptr, sname, off
                            );
                            let _ = writeln!(
                                body_out,
                                "    store {}, {}, align {}",
                                ptr,
                                reg_name(*ev),
                                ety.align()
                            );
                        }
                        let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sname);
                    }
                    MirInst::TupleLoad { dst, target, index, .. } => {
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let off = next_tmp("toff");
                        let ptr = next_tmp("tptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, index * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, treg, off);
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                        emitted_tys.insert(*dst, dty);
                    }
                    MirInst::AllocRecord { dst, record, fields, .. } => {
                        let sname = if uses_taut_rt {
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nwords = layouts.record_word_count(record, fields);
                            let nw = next_tmp("nw");
                            let base = next_tmp("hagg");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", base, nw);
                            base
                        } else {
                            agg_slots[dst].clone()
                        };
                        for (fname, fv) in fields {
                            let slot = layouts.field_slot_for(Some(record), fname);
                            let off = next_tmp("foff");
                            let ptr = next_tmp("fptr");
                            let fty = val_tys.get(fv).copied().unwrap_or(KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                            let _ = writeln!(
                                body_out,
                                "    {} = ptr_add.ptr<as0> {}, {}",
                                ptr, sname, off
                            );
                            let _ = writeln!(
                                body_out,
                                "    store {}, {}, align {}",
                                ptr,
                                reg_name(*fv),
                                fty.align()
                            );
                        }
                        let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sname);
                    }
                    MirInst::FieldLoad { dst, target, field, .. } => {
                        let rec_tn = val_ty_names.get(target).map(|s| s.as_str());
                        let slot = layouts.field_slot_checked(&f.name, rec_tn, field)?;
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let off = next_tmp("foff");
                        let ptr = next_tmp("fptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, treg, off);
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                        emitted_tys.insert(*dst, dty);
                    }
                    MirInst::FieldStore { dst, target, field, val } => {
                        let rec_tn = val_ty_names.get(target).map(|s| s.as_str());
                        let slot = layouts.field_slot_checked(&f.name, rec_tn, field)?;
                        let vty = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let off = next_tmp("foff");
                        let ptr = next_tmp("fptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, treg, off);
                        let _ = writeln!(
                            body_out,
                            "    store {}, {}, align {}",
                            ptr,
                            reg_name(*val),
                            vty.align()
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = freeze.ptr<as0> {}",
                            reg_name(*dst),
                            treg
                        );
                        emitted_tys.insert(*dst, KirScalar::Ptr);
                    }
                    MirInst::AllocEnum { dst, variant, fields, .. } => {
                        let sname = if uses_taut_rt {
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nw = next_tmp("nw");
                            let base = next_tmp("hagg");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, fields.len() + 1);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", base, nw);
                            base
                        } else {
                            agg_slots[dst].clone()
                        };
                        let tag = layouts.tag_for(variant);
                        let tag_reg = next_tmp("etag");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", tag_reg, tag);
                        let _ = writeln!(body_out, "    store {}, {}, align 8", sname, tag_reg);
                        for (ei, ev) in fields.iter().enumerate() {
                            let off = next_tmp("eoff");
                            let ptr = next_tmp("eptr");
                            let ety = val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = const.i64 {}", off, (ei + 1) * 8);
                            let _ = writeln!(
                                body_out,
                                "    {} = ptr_add.ptr<as0> {}, {}",
                                ptr, sname, off
                            );
                            let _ = writeln!(
                                body_out,
                                "    store {}, {}, align {}",
                                ptr,
                                reg_name(*ev),
                                ety.align()
                            );
                        }
                        let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sname);
                    }
                    MirInst::AllocList { dst, elems } => {
                        extern_decls.insert(
                            "kova_taut_list_new".to_string(),
                            "extern fn @kova_taut_list_new(i64) -> (ptr<as0>) cc(c)".to_string(),
                        );
                        let cap_r = next_tmp("lcap");
                        let mut cur = next_tmp("lst");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", cap_r, elems.len().max(4));
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_list_new({})", cur, cap_r);
                        for ev in elems {
                            let ety = val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                            let nxt = next_tmp("lst");
                            match ety {
                                KirScalar::Ptr => {
                                    extern_decls.insert(
                                        "kova_taut_push_ptr".to_string(),
                                        "extern fn @kova_taut_push_ptr(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_ptr({}, {})",
                                        nxt,
                                        cur,
                                        reg_name(*ev)
                                    );
                                }
                                KirScalar::F64 => {
                                    extern_decls.insert(
                                        "kova_taut_push_f64".to_string(),
                                        "extern fn @kova_taut_push_f64(ptr<as0>, f64) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_f64({}, {})",
                                        nxt,
                                        cur,
                                        reg_name(*ev)
                                    );
                                }
                                KirScalar::I1 => {
                                    extern_decls.insert(
                                        "kova_taut_push_i64".to_string(),
                                        "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let z = next_tmp("bz");
                                    let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(*ev));
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_i64({}, {})",
                                        nxt, cur, z
                                    );
                                }
                                KirScalar::I64 => {
                                    extern_decls.insert(
                                        "kova_taut_push_i64".to_string(),
                                        "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_i64({}, {})",
                                        nxt,
                                        cur,
                                        reg_name(*ev)
                                    );
                                }
                            }
                            cur = nxt;
                        }
                        let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), cur);
                    }
                    MirInst::LoadIndex { dst, target, index, .. } => {
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let ireg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*index),
                            emitted_tys.get(index).copied().unwrap_or(KirScalar::I64),
                            KirScalar::I64,
                        );
                        match dty {
                            KirScalar::Ptr => {
                                extern_decls.insert(
                                    "kova_taut_index_get_ptr".to_string(),
                                    "extern fn @kova_taut_index_get_ptr(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.ptr<as0> @kova_taut_index_get_ptr({}, {})",
                                    reg_name(*dst),
                                    treg,
                                    ireg
                                );
                            }
                            KirScalar::F64 => {
                                extern_decls.insert(
                                    "kova_taut_index_get_f64".to_string(),
                                    "extern fn @kova_taut_index_get_f64(ptr<as0>, i64) -> (f64) cc(c)".to_string(),
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.f64 @kova_taut_index_get_f64({}, {})",
                                    reg_name(*dst),
                                    treg,
                                    ireg
                                );
                            }
                            KirScalar::I1 => {
                                extern_decls.insert(
                                    "kova_taut_index_get_i64".to_string(),
                                    "extern fn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                                );
                                let raw_v = next_tmp("igv");
                                let zero = next_tmp("iz");
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.i64 @kova_taut_index_get_i64({}, {})",
                                    raw_v,
                                    treg,
                                    ireg
                                );
                                let _ = writeln!(body_out, "    {} = const.i64 0", zero);
                                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), raw_v, zero);
                            }
                            KirScalar::I64 => {
                                extern_decls.insert(
                                    "kova_taut_index_get_i64".to_string(),
                                    "extern fn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.i64 @kova_taut_index_get_i64({}, {})",
                                    reg_name(*dst),
                                    treg,
                                    ireg
                                );
                            }
                        }
                        emitted_tys.insert(*dst, dty);
                    }
                    MirInst::StoreIndex { target, index, val, .. } => {
                        let Some((sreg, _)) = slot_regs.get(target) else {
                            return Err(format!("Kova backend: StoreIndex on unknown local `{}` in `{}`", target, f.name));
                        };
                        let cur_p = next_tmp("curp");
                        let upd_p = next_tmp("updp");
                        let ireg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*index), emitted_tys.get(index).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let vty = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur_p, sreg);
                        match vty {
                            KirScalar::Ptr => {
                                extern_decls.insert("kova_taut_index_set_ptr".to_string(), "extern fn @kova_taut_index_set_ptr(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)".to_string());
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_ptr({}, {}, {})", upd_p, cur_p, ireg, reg_name(*val));
                            }
                            KirScalar::F64 => {
                                extern_decls.insert("kova_taut_index_set_f64".to_string(), "extern fn @kova_taut_index_set_f64(ptr<as0>, i64, f64) -> (ptr<as0>) cc(c)".to_string());
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_f64({}, {}, {})", upd_p, cur_p, ireg, reg_name(*val));
                            }
                            KirScalar::I1 => {
                                extern_decls.insert("kova_taut_index_set_i64".to_string(), "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string());
                                let z = next_tmp("bz");
                                let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(*val));
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_i64({}, {}, {})", upd_p, cur_p, ireg, z);
                            }
                            KirScalar::I64 => {
                                extern_decls.insert("kova_taut_index_set_i64".to_string(), "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string());
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_i64({}, {}, {})", upd_p, cur_p, ireg, reg_name(*val));
                            }
                        }
                        let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
                    }
                    MirInst::EnumTagEq { dst, target, variant } => {
                        let tag = layouts.tag_for(variant);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let loaded = next_tmp("ltag");
                        let want = next_tmp("wtag");
                        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", loaded, treg);
                        let _ = writeln!(body_out, "    {} = const.i64 {}", want, tag);
                        let _ = writeln!(
                            body_out,
                            "    {} = icmp.eq.i1 {}, {}",
                            reg_name(*dst),
                            loaded,
                            want
                        );
                        emitted_tys.insert(*dst, KirScalar::I1);
                    }
                    MirInst::EnumFieldLoad { dst, target, index, .. } => {
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let off = next_tmp("eoff");
                        let ptr = next_tmp("eptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, (index + 1) * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, treg, off);
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                        emitted_tys.insert(*dst, dty);
                    }
                    MirInst::UnaryOp { dst, op, operand, .. } => match op.as_str() {
                        "Neg" => {
                            let is_fp = val_tys.get(dst) == Some(&KirScalar::F64)
                                || emitted_tys.get(operand) == Some(&KirScalar::F64);
                            if is_fp {
                                let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                                let _ = writeln!(body_out, "    {} = fneg.f64 {}", reg_name(*dst), oreg);
                                emitted_tys.insert(*dst, KirScalar::F64);
                            } else {
                                let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                                let use_nsw = !opts.checked_overflow || f.proved_no_overflow_vals.contains(dst);
                                if use_nsw {
                                    nsw_ops += 1;
                                    let _ = writeln!(body_out, "    {} = neg.nsw.i64 {}", reg_name(*dst), oreg);
                                } else {
                                    ovf_ops += 1;
                                    let _ = writeln!(body_out, "    {} = neg.ovf.i64 {}", reg_name(*dst), oreg);
                                }
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                        }
                        "Not" => {
                            let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::I1), KirScalar::I1);
                            let one = next_tmp("one");
                            let _ = writeln!(body_out, "    {} = const.i1 1", one);
                            let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", reg_name(*dst), oreg, one);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        }
                        "BitNot" => {
                            let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let m1 = next_tmp("m1");
                            let _ = writeln!(body_out, "    {} = const.i64 -1", m1);
                            let _ = writeln!(body_out, "    {} = xor.i64 {}, {}", reg_name(*dst), oreg, m1);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        }
                        other => {
                            return Err(format!("Kova backend: unsupported unary op `{}` in `{}`", other, f.name));
                        }
                    },
                    MirInst::BinOp {
                        dst,
                        op,
                        lhs,
                        rhs,
                        proved_no_overflow,
                        ..
                    } => {
                        let lreg = reg_name(*lhs);
                        let rreg = reg_name(*rhs);
                        let dreg = reg_name(*dst);
                        let lt_em = emitted_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                        let rt_em = emitted_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                        let is_fp = lt_em == KirScalar::F64 || rt_em == KirScalar::F64;
                        let use_nsw = !opts.checked_overflow || *proved_no_overflow;
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" if is_fp => {
                                let mnem = match op.as_str() {
                                    "Add" => "fadd",
                                    "Sub" => "fsub",
                                    _ => "fmul",
                                };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::F64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::F64);
                                let _ = writeln!(body_out, "    {} = {}.f64 {}, {}", dreg, mnem, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::F64);
                            }
                            "Div" if is_fp => {
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::F64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::F64);
                                let _ = writeln!(body_out, "    {} = fdiv.f64 {}, {}", dreg, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::F64);
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" if is_fp => {
                                let pred = match op.as_str() {
                                    "Eq" => "oeq",
                                    "Ne" => "one",
                                    "Lt" => "olt",
                                    "Le" => "ole",
                                    "Gt" => "ogt",
                                    _ => "oge",
                                };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::F64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::F64);
                                let _ = writeln!(body_out, "    {} = fcmp.{}.i1 {}, {}", dreg, pred, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Add" | "Sub" | "Mul" => {
                                let mnem = match op.as_str() {
                                    "Add" => "add",
                                    "Sub" => "sub",
                                    _ => "mul",
                                };
                                let flag = if use_nsw { nsw_ops += 1; "nsw" } else { ovf_ops += 1; "ovf" };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = {}.{}.i64 {}, {}", dreg, mnem, flag, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                            "Div" | "UDiv" | "Mod" | "UMod" | "Shl" | "Shr" | "UShr" => {
                                let mnem = match op.as_str() {
                                    "Div" => "sdiv",
                                    "UDiv" => "udiv",
                                    "Mod" => "srem",
                                    "UMod" => "urem",
                                    "Shl" => "shl",
                                    "Shr" => "ashr",
                                    _ => "lshr",
                                };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                            "BitAnd" | "BitOr" | "BitXor" => {
                                let mnem = match op.as_str() {
                                    "BitAnd" => "and",
                                    "BitOr" => "or",
                                    _ => "xor",
                                };
                                let bty = if lt_em == KirScalar::I1 && rt_em == KirScalar::I1 { KirScalar::I1 } else { KirScalar::I64 };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, bty);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, bty);
                                let _ = writeln!(body_out, "    {} = {}.{} {}, {}", dreg, mnem, bty.kir_name(), lc, rc);
                                emitted_tys.insert(*dst, bty);
                            }
                            "And" | "Or" => {
                                let mnem = if op == "And" { "and" } else { "or" };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I1);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I1);
                                let _ = writeln!(body_out, "    {} = {}.i1 {}, {}", dreg, mnem, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Implies" => {
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I1);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I1);
                                let one = next_tmp("one");
                                let nl = next_tmp("notl");
                                let _ = writeln!(body_out, "    {} = const.i1 1", one);
                                let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", nl, lc, one);
                                let _ = writeln!(body_out, "    {} = or.i1 {}, {}", dreg, nl, rc);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Concat" => {
                                extern_decls.insert(
                                    "kova_taut_text_concat".to_string(),
                                    "extern fn @kova_taut_text_concat(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                                );
                                let lco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.ptr<as0> @kova_taut_text_concat({}, {})",
                                    dreg, lco, rco
                                );
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                            }
                            "Eq" | "Ne"
                                if uses_taut_rt
                                    && (emitted_tys.get(lhs) == Some(&KirScalar::Ptr)
                                        || emitted_tys.get(rhs) == Some(&KirScalar::Ptr)) =>
                            {
                                extern_decls.insert(
                                    "kova_taut_ptr_eq".to_string(),
                                    "extern fn @kova_taut_ptr_eq(ptr<as0>, ptr<as0>) -> (i64) cc(c)".to_string(),
                                );
                                let lco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let eq_v = next_tmp("peq");
                                let zero = next_tmp("pz");
                                let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_ptr_eq({}, {})", eq_v, lco, rco);
                                let _ = writeln!(body_out, "    {} = const.i64 0", zero);
                                let pred = if op == "Eq" { "ne" } else { "eq" };
                                let _ = writeln!(body_out, "    {} = icmp.{}.i1 {}, {}", dreg, pred, eq_v, zero);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                            | "UGe" => {
                                let pred = match op.as_str() {
                                    "Eq" => "eq",
                                    "Ne" => "ne",
                                    "Lt" => "slt",
                                    "Le" => "sle",
                                    "Gt" => "sgt",
                                    "Ge" => "sge",
                                    "ULt" => "ult",
                                    "ULe" => "ule",
                                    "UGt" => "ugt",
                                    _ => "uge",
                                };
                                let lt = emitted_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                                let rt = emitted_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                                let cmp_ty = if lt == KirScalar::I1 && rt == KirScalar::I1 && matches!(op.as_str(), "Eq" | "Ne") {
                                    KirScalar::I1
                                } else {
                                    KirScalar::I64
                                };
                                let lco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt, cmp_ty);
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt, cmp_ty);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = icmp.{}.i1 {}, {}",
                                    dreg, pred, lco, rco
                                );
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            other => {
                                return Err(format!(
                                    "Kova backend: unsupported binop `{}` in `{}`",
                                    other, f.name
                                ));
                            }
                        }
                    }
                    MirInst::CastInt {
                        dst,
                        operand,
                        bits,
                        signed,
                    } => {
                        let dreg = reg_name(*dst);
                        let oty = emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64);
                        if oty == KirScalar::F64 {
                            let _ = writeln!(body_out, "    {} = fptosi.i64 {}", dreg, reg_name(*operand));
                        } else {
                            let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), oty, KirScalar::I64);
                            match *bits {
                                64 => {
                                    let _ = writeln!(body_out, "    {} = freeze.i64 {}", dreg, oreg);
                                }
                                8 | 16 | 32 => {
                                    let tr = next_tmp("tr");
                                    let ext_op = if *signed { "sext" } else { "zext" };
                                    let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, oreg);
                                    let _ = writeln!(body_out, "    {} = {}.i64 {}", dreg, ext_op, tr);
                                }
                                other => {
                                    return Err(format!("Kova backend: unsupported CastInt bit width {} in `{}`", other, f.name));
                                }
                            }
                        }
                        emitted_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        if callee == "__mir_assert" && args.len() == 1 {
                            let sid = split_counter;
                            split_counter += 1;
                            let trap_lbl = format!("assert_trap_{}_{}", bb.id.0, sid);
                            let cont_lbl = format!("assert_ok_{}_{}", bb.id.0, sid);
                            let creg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I1), KirScalar::I1);
                            let _ = writeln!(body_out, "    br {}, {}(), {}()", creg, cont_lbl, trap_lbl);
                            let _ = writeln!(body_out, "{}():", trap_lbl);
                            let _ = writeln!(body_out, "    trap 1");
                            let _ = writeln!(body_out, "{}():", cont_lbl);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "__print_text" | "__print_text_part") && args.len() == 1 {
                            if uses_taut_rt {
                                let ext_name = if callee == "__print_text_part" { "kova_taut_print_text" } else { "kova_taut_println_text" };
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::Ptr], KirRet::Void, args);
                            } else {
                                let ext_name = if callee == "__print_text_part" { "kova_rt_print_str" } else { "kova_rt_println_str" };
                                extern_decls.insert(ext_name.to_string(), format!("extern fn @{}(ptr<as0>, i64) -> () cc(c)", ext_name));
                                let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let slen = next_tmp("slen");
                                let off8 = next_tmp("off8");
                                let sptr = next_tmp("sptr");
                                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", slen, p0);
                                let _ = writeln!(body_out, "    {} = const.i64 8", off8);
                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, p0, off8);
                                let _ = writeln!(body_out, "    call.void @{}({}, {})", ext_name, sptr, slen);
                                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                        } else if callee == "__print_float" && args.len() == 1 {
                            let ext_name = if uses_taut_rt { "kova_taut_println_f64" } else { "kova_rt_println_f64" };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::F64], KirRet::Void, args);
                        } else if matches!(callee.as_str(), "__print_int" | "print" | "println" | "__print_int_part") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if arg_ty == KirScalar::Ptr {
                                if uses_taut_rt {
                                    emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_println_text", &[KirScalar::Ptr], KirRet::Void, args);
                                } else {
                                    extern_decls.insert("kova_rt_println_str".to_string(), "extern fn @kova_rt_println_str(ptr<as0>, i64) -> () cc(c)".to_string());
                                    let slen = next_tmp("slen");
                                    let off8 = next_tmp("off8");
                                    let sptr = next_tmp("sptr");
                                    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", slen, reg_name(args[0]));
                                    let _ = writeln!(body_out, "    {} = const.i64 8", off8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, reg_name(args[0]), off8);
                                    let _ = writeln!(body_out, "    call.void @kova_rt_println_str({}, {})", sptr, slen);
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                    emitted_tys.insert(*dst, KirScalar::I64);
                                }
                            } else if arg_ty == KirScalar::F64 {
                                let ext_name = if uses_taut_rt { "kova_taut_println_f64" } else { "kova_rt_println_f64" };
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::F64], KirRet::Void, args);
                            } else {
                                let (ext_name, pty) = if uses_taut_rt {
                                    match (callee.as_str(), arg_ty) {
                                        ("__print_int_part", _) => ("kova_taut_print_i64", KirScalar::I64),
                                        (_, KirScalar::I1) => ("kova_taut_println_bool", KirScalar::I1),
                                        _ => ("kova_taut_println_i64", KirScalar::I64),
                                    }
                                } else {
                                    match (callee.as_str(), arg_ty) {
                                        ("__print_int_part", _) => ("kova_rt_print_i64", KirScalar::I64),
                                        (_, KirScalar::I1) => ("kova_rt_println_bool", KirScalar::I1),
                                        _ => ("kova_rt_println_i64", KirScalar::I64),
                                    }
                                };
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[pty], KirRet::Void, args);
                            }
                        } else if matches!(callee.as_str(), "__print_bool" | "__print_bool_part") && args.len() == 1 {
                            let ext_name = if uses_taut_rt {
                                if callee == "__print_bool_part" { "kova_taut_print_bool" } else { "kova_taut_println_bool" }
                            } else if callee == "__print_bool_part" {
                                "kova_rt_print_bool"
                            } else {
                                "kova_rt_println_bool"
                            };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::I1], KirRet::Void, args);
                        } else if matches!(callee.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
                            let op = match callee.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let a0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", reg_name(*dst), op, a0, a1);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "__mir_to_float" | "int_to_float") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if arg_ty == KirScalar::F64 {
                                let _ = writeln!(body_out, "    {} = freeze.f64 {}", reg_name(*dst), reg_name(args[0]));
                            } else {
                                let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = sitofp.f64 {}", reg_name(*dst), ic);
                            }
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(callee.as_str(), "__mir_to_int" | "float_to_int") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            match arg_ty {
                                KirScalar::I1 => {
                                    let _ = writeln!(body_out, "    {} = zext.i64 {}", reg_name(*dst), reg_name(args[0]));
                                }
                                KirScalar::F64 => {
                                    let _ = writeln!(body_out, "    {} = fptosi.i64 {}", reg_name(*dst), reg_name(args[0]));
                                }
                                _ => {
                                    let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
                                    let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), ic);
                                }
                            }
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "len" && args.len() == 1 {
                            if uses_taut_rt {
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_len", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::I64), args);
                            } else {
                                let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", reg_name(*dst), p0);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                        } else if callee == "push" && args.len() == 2 {
                            let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                            match vty {
                                KirScalar::Ptr => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_ptr", &[KirScalar::Ptr, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args),
                                KirScalar::F64 => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_f64", &[KirScalar::Ptr, KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args),
                                _ => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args),
                            }
                        } else if matches!(callee.as_str(), "List.filled" | "list_filled") && args.len() == 2 {
                            let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                            match vty {
                                KirScalar::Ptr => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_list_filled_ptr", &[KirScalar::I64, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args),
                                _ => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_list_filled_i64", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args),
                            }
                        } else if callee == "list_pop_shrink" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_list_pop_shrink", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "panic" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_panic", &[KirScalar::Ptr], KirRet::Void, args);
                        } else if callee == "Bytes.new" && args.is_empty() {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new", &[], KirRet::Scalar(KirScalar::Ptr), &[]);
                        } else if callee == "Bytes.filled" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_filled", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "Text.from_int" | "int_to_text") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_int_to_text", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "f32_to_bits" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f32_to_bits", &[KirScalar::F64], KirRet::Scalar(KirScalar::I64), args);
                        } else if matches!(callee.as_str(), "f64_to_bits" | "float_bits") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f64_to_bits", &[KirScalar::F64], KirRet::Scalar(KirScalar::I64), args);
                        } else if matches!(callee.as_str(), "Float.from_bits" | "f64_from_bits") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f64_from_bits", &[KirScalar::I64], KirRet::Scalar(KirScalar::F64), args);
                        } else if matches!(callee.as_str(), "Float32.from_bits" | "f32_from_bits") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f32_from_bits", &[KirScalar::I64], KirRet::Scalar(KirScalar::F64), args);
                        } else if callee == "float_to_f32" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f32_round", &[KirScalar::F64], KirRet::Scalar(KirScalar::F64), args);
                        } else if callee == "f32_to_f64" && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let _ = writeln!(body_out, "    {} = freeze.f64 {}", reg_name(*dst), ac);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(callee.as_str(), "int_to_f32" | "__mir_to_f32") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            let fp = if arg_ty == KirScalar::F64 {
                                reg_name(args[0])
                            } else {
                                let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
                                let t = next_tmp("f32c");
                                let _ = writeln!(body_out, "    {} = sitofp.f64 {}", t, ic);
                                t
                            };
                            extern_decls.insert(
                                "kova_taut_f32_round".to_string(),
                                "extern fn @kova_taut_f32_round(f64) -> (f64) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.f64 @kova_taut_f32_round({})", reg_name(*dst), fp);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if callee == "float_is_nan" && args.len() == 1 {
                            let fc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let eq_r = next_tmp("feq");
                            let one = next_tmp("one");
                            let _ = writeln!(body_out, "    {} = fcmp.oeq.i1 {}, {}", eq_r, fc, fc);
                            let _ = writeln!(body_out, "    {} = const.i1 1", one);
                            let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", reg_name(*dst), eq_r, one);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        } else if callee == "is_finite" && args.len() == 1 {
                            let fc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let diff = next_tmp("fdiff");
                            let zero = next_tmp("fzero");
                            let _ = writeln!(body_out, "    {} = fsub.f64 {}, {}", diff, fc, fc);
                            let _ = writeln!(body_out, "    {} = const.f64 0", zero);
                            let _ = writeln!(body_out, "    {} = fcmp.oeq.i1 {}, {}", reg_name(*dst), diff, zero);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        } else if callee == "float_fmt_fixed" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_float_fmt_fixed", &[KirScalar::F64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "Text.from_float" | "float_to_text") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_float_to_text", &[KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "f32_to_text" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f32_to_text", &[KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "parse_float" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_parse_float", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::F64), args);
                        } else if callee == "parse_f32" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_parse_f32", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::F64), args);
                        } else if matches!(callee.as_str(), "Text.from_byte" | "byte_to_text") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_byte_to_text", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "Text.from_cstr" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_text_from_cstr", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "__mir_slice" && args.len() == 3 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_slice", &[KirScalar::Ptr, KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(
                            callee.as_str(),
                            "__kova_bytes_data_ptr"
                                | "bytes_ptr"
                                | "__kova_text_cstr_ptr"
                                | "text_cstr_ptr"
                                | "__kova_list_data_ptr"
                                | "list_data_ptr"
                        ) && args.len() == 1
                        {
                            let cfn = match callee.as_str() {
                                "__kova_bytes_data_ptr" | "bytes_ptr" => "kova_taut_bytes_data_ptr",
                                "__kova_text_cstr_ptr" | "text_cstr_ptr" => "kova_taut_text_cstr_ptr",
                                _ => "kova_taut_list_data_ptr",
                            };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, cfn, &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "list_elem_stride" && args.len() == 1 {
                            let _ = writeln!(body_out, "    {} = const.i64 8", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "bytes_filled" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_filled", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_set" && args.len() == 3 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_index_set_i64", &[KirScalar::Ptr, KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "__make_closure" && args.len() >= 2 {
                            let csym = const_text_vals
                                .get(&args[0])
                                .ok_or_else(|| format!("Kova backend: `__make_closure` missing const fn name in `{}`", f.name))?;
                            let kir_sym = sigs
                                .get(csym)
                                .map(|s| s.kir_name.clone())
                                .unwrap_or_else(|| sanitize_kir_ident(csym));
                            let caps = &args[2..];
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nw = next_tmp("cnw");
                            let clo = next_tmp("clo");
                            let fp = next_tmp("cfp");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, 1 + caps.len());
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", clo, nw);
                            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", fp, kir_sym);
                            let _ = writeln!(body_out, "    store {}, {}, align 8", clo, fp);
                            for (ki, cap) in caps.iter().enumerate() {
                                let off = next_tmp("coff");
                                let ptr = next_tmp("cptr");
                                let cty = emitted_tys.get(cap).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = const.i64 {}", off, (ki + 1) * 8);
                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, clo, off);
                                let _ = writeln!(body_out, "    store {}, {}, align {}", ptr, reg_name(*cap), cty.align());
                            }
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), clo);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if callee == "__closure_get" && args.len() == 2 {
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let envp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let idxr = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let sh3 = next_tmp("sh3");
                            let off = next_tmp("eoff");
                            let ptr = next_tmp("eptr");
                            let _ = writeln!(body_out, "    {} = const.i64 3", sh3);
                            let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", off, idxr, sh3);
                            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, envp, off);
                            let _ = writeln!(body_out, "    {} = load.{} {}, align {}", reg_name(*dst), dty.kir_name(), ptr, dty.align());
                            emitted_tys.insert(*dst, dty);
                        } else if callee == "__call_closure" && !args.is_empty() {
                            let clo = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let fp = next_tmp("cfp");
                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", fp, clo);
                            let mut call_args_s = Vec::with_capacity(args.len());
                            call_args_s.push(clo);
                            for a in &args[1..] {
                                call_args_s.push(reg_name(*a));
                            }
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let _ = writeln!(
                                body_out,
                                "    {} = call_indirect.{} {}({})",
                                reg_name(*dst),
                                dty.kir_name(),
                                fp,
                                call_args_s.join(", ")
                            );
                            emitted_tys.insert(*dst, dty);
                        } else if callee == "__cell_new" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nw = next_tmp("cnw");
                            let cell = next_tmp("cell");
                            let vty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = const.i64 1", nw);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", cell, nw);
                            let _ = writeln!(body_out, "    store {}, {}, align {}", cell, reg_name(args[0]), vty.align());
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), cell);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if callee == "__cell_get" && args.len() == 1 {
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let cp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let _ = writeln!(body_out, "    {} = load.{} {}, align {}", reg_name(*dst), dty.kir_name(), cp, dty.align());
                            emitted_tys.insert(*dst, dty);
                        } else if callee == "__cell_set" && args.len() == 2 {
                            let cp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                            let _ = writeln!(body_out, "    store {}, {}, align {}", cp, reg_name(args[1]), vty.align());
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "__kova_fn_ptr" && args.len() == 1 {
                            let target_name = const_text_vals
                                .get(&args[0])
                                .ok_or_else(|| format!("Kova backend: `__kova_fn_ptr` requires const fn name in `{}`", f.name))?;
                            let kir_sym = sigs
                                .get(target_name)
                                .map(|s| s.kir_name.clone())
                                .unwrap_or_else(|| sanitize_kir_ident(target_name));
                            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", reg_name(*dst), kir_sym);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if matches!(
                            callee.as_str(),
                            "Console.print" | "Console.println" | "Console.eprint" | "Console.eprintln"
                        ) && args.len() == 1
                        {
                            let cfn = match callee.as_str() {
                                "Console.print" => "kova_taut_print_text",
                                "Console.println" => "kova_taut_println_text",
                                "Console.eprint" => "kova_taut_eprint_text",
                                _ => "kova_taut_eprintln_text",
                            };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, cfn, &[KirScalar::Ptr], KirRet::Void, args);
                        } else if matches!(callee.as_str(), "byte_at" | "bytes_get") && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_index_get_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
                        } else if callee == "text_to_bytes" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_text_to_bytes", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_to_text" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_to_text", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_new" && args.len() <= 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new", &[], KirRet::Scalar(KirScalar::Ptr), &[]);
                        } else if callee == "bytes_push" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_append" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_append", &[KirScalar::Ptr, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if let Some(csig) = sigs.get(callee) {
                            let wb_map: BTreeMap<usize, String> = f
                                .call_inout_writebacks
                                .get(dst)
                                .map(|pairs| pairs.iter().cloned().collect())
                                .unwrap_or_default();
                            let mut arg_s = Vec::with_capacity(args.len());
                            for (ai, a) in args.iter().enumerate() {
                                if csig.inout_indices.contains(&ai) {
                                    if let Some(slot_name) = wb_map.get(&ai) {
                                        let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                            format!("Kova backend: unknown inout slot `{}` in `{}`", slot_name, f.name)
                                        })?;
                                        arg_s.push(sreg.clone());
                                    } else if let Some((ftarget, fname)) = val_field_origin.get(a) {
                                        let rec_tn = val_ty_names.get(ftarget).map(|s| s.as_str());
                                        let fslot = layouts.field_slot_checked(&f.name, rec_tn, fname)?;
                                        let off = next_tmp("ioff");
                                        let fptr = next_tmp("ifptr");
                                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                        let _ = writeln!(
                                            body_out,
                                            "    {} = ptr_add.ptr<as0> {}, {}",
                                            fptr,
                                            reg_name(*ftarget),
                                            off
                                        );
                                        arg_s.push(fptr);
                                    } else if let Some(sp) = inout_spill_slots.get(&(*dst, ai)) {
                                        let aty = val_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                        let _ = writeln!(
                                            body_out,
                                            "    store {}, {}, align {}",
                                            sp,
                                            reg_name(*a),
                                            aty.align()
                                        );
                                        arg_s.push(sp.clone());
                                    } else {
                                        arg_s.push(reg_name(*a));
                                    }
                                } else {
                                    let have = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                    let want = csig.params.get(ai).copied().unwrap_or(have);
                                    arg_s.push(coerce_reg(
                                        &mut body_out,
                                        &mut next_tmp,
                                        &mut used_bcast,
                                        reg_name(*a),
                                        have,
                                        want,
                                    ));
                                }
                            }
                            match csig.ret {
                                KirRet::Void => {
                                    let _ = writeln!(
                                        body_out,
                                        "    call.void @{}({})",
                                        csig.kir_name,
                                        arg_s.join(", ")
                                    );
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                    emitted_tys.insert(*dst, KirScalar::I64);
                                }
                                KirRet::Scalar(s) => {
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.{} @{}({})",
                                        reg_name(*dst),
                                        s.kir_name(),
                                        csig.kir_name,
                                        arg_s.join(", ")
                                    );
                                    emitted_tys.insert(*dst, s);
                                }
                            }
                        } else if let Some((eparams, eret)) =
                            opts.meta.as_ref().and_then(|m| m.extern_fns.get(callee))
                        {
                            let p_tys: Vec<KirScalar> = args
                                .iter()
                                .enumerate()
                                .map(|(ai, a)| {
                                    eparams
                                        .get(ai)
                                        .map(|s| ty_name_to_kir_scalar(s))
                                        .unwrap_or_else(|| emitted_tys.get(a).copied().unwrap_or(KirScalar::I64))
                                })
                                .collect();
                            let kir_ret = ty_name_to_kir_ret(eret.as_deref());
                            let esym = sanitize_kir_ident(callee);
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, &esym, &p_tys, kir_ret, args);
                        } else if let Some((sreg, _)) = slot_regs.get(callee) {
                            let fptr = next_tmp("fnptr");
                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", fptr, sreg);
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let call_args_s: Vec<String> = args.iter().map(|a| reg_name(*a)).collect();
                            let _ = writeln!(
                                body_out,
                                "    {} = call_indirect.{} {}({})",
                                reg_name(*dst),
                                dty.kir_name(),
                                fptr,
                                call_args_s.join(", ")
                            );
                            emitted_tys.insert(*dst, dty);
                        } else if let Some(spec) = taut_lower::common::CORE_SYSCALLS
                            .iter()
                            .find(|s| s.taut_name == callee.as_str() && !s.c_symbol.is_empty() && s.arity == args.len())
                        {
                            // All `taut_*` C runtime syscalls uniformly accept `int64_t` parameters!
                            // Declaring uniform `(i64, ...)` avoids cross-callsite signature conflicts.
                            let param_tys_s = vec!["i64"; args.len()];
                            let mut call_args_s = Vec::with_capacity(args.len());
                            for a in args {
                                let aty = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                call_args_s.push(coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*a),
                                    aty,
                                    KirScalar::I64,
                                ));
                            }
                            let c_ret_kir = if spec.returns_rc || spec.returns_text {
                                KirScalar::Ptr
                            } else {
                                KirScalar::I64
                            };
                            extern_decls.entry(spec.c_symbol.to_string()).or_insert_with(|| {
                                format!(
                                    "extern fn @{}({}) -> ({}) cc(c)",
                                    spec.c_symbol,
                                    param_tys_s.join(", "),
                                    c_ret_kir.kir_name()
                                )
                            });
                            if spec.ret_ty == "Bool" {
                                let raw_r = next_tmp("csb");
                                let zero = next_tmp("csz");
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.i64 @{}({})",
                                    raw_r,
                                    spec.c_symbol,
                                    call_args_s.join(", ")
                                );
                                let _ = writeln!(body_out, "    {} = const.i64 0", zero);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = icmp.ne.i1 {}, {}",
                                    reg_name(*dst),
                                    raw_r,
                                    zero
                                );
                                emitted_tys.insert(*dst, KirScalar::I1);
                            } else if spec.returns_float {
                                extern_decls.insert(
                                    "kova_taut_f64_from_bits".to_string(),
                                    "extern fn @kova_taut_f64_from_bits(i64) -> (f64) cc(c)".to_string(),
                                );
                                let raw_r = next_tmp("csf");
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.i64 @{}({})",
                                    raw_r,
                                    spec.c_symbol,
                                    call_args_s.join(", ")
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.f64 @kova_taut_f64_from_bits({})",
                                    reg_name(*dst),
                                    raw_r
                                );
                                emitted_tys.insert(*dst, KirScalar::F64);
                            } else {
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.{} @{}({})",
                                    reg_name(*dst),
                                    c_ret_kir.kir_name(),
                                    spec.c_symbol,
                                    call_args_s.join(", ")
                                );
                                emitted_tys.insert(*dst, c_ret_kir);
                            }
                        } else {
                            return Err(format!(
                                "Kova backend: unsupported callee `{}` in `{}`",
                                callee, f.name
                            ));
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
                        let rreg = reg_name(*receiver);
                        let mut updated_recv: Option<String> = None;

                        if method == "push" && args.len() == 1 {
                            let vty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            let upd = next_tmp("pushr");
                            match vty {
                                KirScalar::Ptr => {
                                    extern_decls.insert(
                                        "kova_taut_push_ptr".to_string(),
                                        "extern fn @kova_taut_push_ptr(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_ptr({}, {})",
                                        upd, rreg, reg_name(args[0])
                                    );
                                }
                                KirScalar::F64 => {
                                    extern_decls.insert(
                                        "kova_taut_push_f64".to_string(),
                                        "extern fn @kova_taut_push_f64(ptr<as0>, f64) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_f64({}, {})",
                                        upd, rreg, reg_name(args[0])
                                    );
                                }
                                KirScalar::I1 => {
                                    extern_decls.insert(
                                        "kova_taut_push_i64".to_string(),
                                        "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let z = next_tmp("bz");
                                    let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(args[0]));
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_i64({}, {})",
                                        upd, rreg, z
                                    );
                                }
                                KirScalar::I64 => {
                                    extern_decls.insert(
                                        "kova_taut_push_i64".to_string(),
                                        "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_push_i64({}, {})",
                                        upd, rreg, reg_name(args[0])
                                    );
                                }
                            }
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "len" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_len".to_string(),
                                "extern fn @kova_taut_len(ptr<as0>) -> (i64) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_len({})", reg_name(*dst), rreg);
                        } else if method == "is_empty" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_len".to_string(),
                                "extern fn @kova_taut_len(ptr<as0>) -> (i64) cc(c)".to_string(),
                            );
                            let lv = next_tmp("lenv");
                            let z = next_tmp("lz");
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_len({})", lv, rreg);
                            let _ = writeln!(body_out, "    {} = const.i64 0", z);
                            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", reg_name(*dst), lv, z);
                        } else if method == "append" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_append".to_string(),
                                "extern fn @kova_taut_bytes_append(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("app");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @kova_taut_bytes_append({}, {})",
                                upd, rreg, reg_name(args[0])
                            );
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "to_bytes" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_text_to_bytes".to_string(),
                                "extern fn @kova_taut_text_to_bytes(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_text_to_bytes({})", reg_name(*dst), rreg);
                        } else if method == "to_text" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_bytes_to_text".to_string(),
                                "extern fn @kova_taut_bytes_to_text(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_to_text({})", reg_name(*dst), rreg);
                        } else if method == "push_u16_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_push_u16_le".to_string(),
                                "extern fn @kova_taut_bytes_push_u16_le(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("pu16");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_push_u16_le({}, {})", upd, rreg, reg_name(args[0]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "push_u32_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_push_u32_le".to_string(),
                                "extern fn @kova_taut_bytes_push_u32_le(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("pu32");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @kova_taut_bytes_push_u32_le({}, {})",
                                upd, rreg, reg_name(args[0])
                            );
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "push_u64_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_push_u64_le".to_string(),
                                "extern fn @kova_taut_bytes_push_u64_le(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("pu64");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_push_u64_le({}, {})", upd, rreg, reg_name(args[0]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "write_u16_le" && args.len() == 2 {
                            extern_decls.insert(
                                "kova_taut_bytes_write_u16_le".to_string(),
                                "extern fn @kova_taut_bytes_write_u16_le(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("wu16");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_write_u16_le({}, {}, {})", upd, rreg, reg_name(args[0]), reg_name(args[1]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "write_u32_le" && args.len() == 2 {
                            extern_decls.insert(
                                "kova_taut_bytes_write_u32_le".to_string(),
                                "extern fn @kova_taut_bytes_write_u32_le(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("wu32");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_write_u32_le({}, {}, {})", upd, rreg, reg_name(args[0]), reg_name(args[1]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "write_u64_le" && args.len() == 2 {
                            extern_decls.insert(
                                "kova_taut_bytes_write_u64_le".to_string(),
                                "extern fn @kova_taut_bytes_write_u64_le(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("wu64");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_write_u64_le({}, {}, {})", upd, rreg, reg_name(args[0]), reg_name(args[1]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "read_u16_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_read_u16_le".to_string(),
                                "extern fn @kova_taut_bytes_read_u16_le(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_bytes_read_u16_le({}, {})", reg_name(*dst), rreg, reg_name(args[0]));
                        } else if method == "read_u32_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_read_u32_le".to_string(),
                                "extern fn @kova_taut_bytes_read_u32_le(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                            );
                            let _ = writeln!(
                                body_out,
                                "    {} = call.i64 @kova_taut_bytes_read_u32_le({}, {})",
                                reg_name(*dst),
                                rreg,
                                reg_name(args[0])
                            );
                        } else if method == "read_u64_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_read_u64_le".to_string(),
                                "extern fn @kova_taut_bytes_read_u64_le(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_bytes_read_u64_le({}, {})", reg_name(*dst), rreg, reg_name(args[0]));
                        } else if method == "pop" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_list_last_i64".to_string(),
                                "extern fn @kova_taut_list_last_i64(ptr<as0>) -> (i64) cc(c)".to_string(),
                            );
                            extern_decls.insert(
                                "kova_taut_list_pop_shrink".to_string(),
                                "extern fn @kova_taut_list_pop_shrink(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("popr");
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_list_last_i64({})", reg_name(*dst), rreg);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_list_pop_shrink({})", upd, rreg);
                            updated_recv = Some(upd);
                        } else if method == "clear" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_list_clear".to_string(),
                                "extern fn @kova_taut_list_clear(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("clrr");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_list_clear({})", upd, rreg);
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 1 {
                            let op = match method.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", reg_name(*dst), op, rreg, reg_name(args[0]));
                        } else if method == "to_bits" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_f64_to_bits".to_string(),
                                "extern fn @kova_taut_f64_to_bits(f64) -> (i64) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_f64_to_bits({})", reg_name(*dst), rreg);
                        } else if method == "byte_at" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_index_get_i64".to_string(),
                                "extern fn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                            );
                            let _ = writeln!(
                                body_out,
                                "    {} = call.i64 @kova_taut_index_get_i64({}, {})",
                                reg_name(*dst),
                                rreg,
                                reg_name(args[0])
                            );
                        } else {
                            // Exact type-aware `impl` method lookup (`__m__<Type>__<method>`)!
                            let recv_tn = val_ty_names.get(receiver).map(|s| s.as_str());
                            let Some(msig) = resolve_method_sig(&sigs, recv_tn, method) else {
                                return Err(format!(
                                    "Kova backend: unsupported method `.{}` (recv={:?}) in `{}`",
                                    method, recv_tn, f.name
                                ));
                            };
                            let mut call_args = Vec::with_capacity(1 + args.len());
                            if msig.inout_indices.contains(&0) {
                                if let Some(slot_name) = inout_slot {
                                    let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                        format!("Kova backend: unknown inout_slot `{}`", slot_name)
                                    })?;
                                    call_args.push(sreg.clone());
                                } else if let Some((slot_name, fname)) = inout_field {
                                    let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                        format!("Kova backend: unknown inout_field slot `{}`", slot_name)
                                    })?;
                                    let rec_p = next_tmp("recp");
                                    let foff = next_tmp("foff");
                                    let fptr = next_tmp("fptr");
                                    let slot_tn = local_ty_names.get(slot_name).map(|s| s.as_str());
                                    let fslot = layouts.field_slot_checked(&f.name, slot_tn, fname)?;
                                    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", rec_p, sreg);
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", foff, fslot * 8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, rec_p, foff);
                                    call_args.push(fptr);
                                } else if let Some((ftarget, fname)) = val_field_origin.get(receiver) {
                                    let rec_tn = val_ty_names.get(ftarget).map(|s| s.as_str());
                                    let fslot = layouts.field_slot_checked(&f.name, rec_tn, fname)?;
                                    let off = next_tmp("ioff");
                                    let fptr = next_tmp("ifptr");
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, reg_name(*ftarget), off);
                                    call_args.push(fptr);
                                } else {
                                    call_args.push(rreg.clone());
                                }
                            } else {
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg.clone(), emitted_tys.get(receiver).copied().unwrap_or(KirScalar::Ptr), msig.params.first().copied().unwrap_or(KirScalar::Ptr));
                                call_args.push(rco);
                            }
                            for (ai, a) in args.iter().enumerate() {
                                let have = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                let want = msig.params.get(1 + ai).copied().unwrap_or(have);
                                call_args.push(coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*a), have, want));
                            }
                            match msig.ret {
                                KirRet::Void => {
                                    let _ = writeln!(body_out, "    call.void @{}({})", msig.kir_name, call_args.join(", "));
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                    emitted_tys.insert(*dst, KirScalar::I64);
                                }
                                KirRet::Scalar(s) => {
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.{} @{}({})",
                                        reg_name(*dst),
                                        s.kir_name(),
                                        msig.kir_name,
                                        call_args.join(", ")
                                    );
                                    emitted_tys.insert(*dst, s);
                                }
                            }
                        }

                        if let Some(new_r) = updated_recv {
                            if let Some(slot_name) = inout_slot {
                                if let Some((sreg, _)) = slot_regs.get(slot_name) {
                                    let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, new_r);
                                }
                            } else if let Some((slot_name, fname)) = inout_field {
                                if let Some((sreg, _)) = slot_regs.get(slot_name) {
                                    let rec_p = next_tmp("recp");
                                    let foff = next_tmp("foff");
                                    let fptr = next_tmp("fptr");
                                    let slot_tn = local_ty_names.get(slot_name).map(|s| s.as_str());
                                    let fslot = layouts.field_slot_checked(&f.name, slot_tn, fname)?;
                                    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", rec_p, sreg);
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", foff, fslot * 8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, rec_p, foff);
                                    let _ = writeln!(body_out, "    store {}, {}, align 8", fptr, new_r);
                                }
                            }
                        }
                    }
                    MirInst::RcMove { .. } => {}
                    MirInst::Trap { .. } => {
                        let _ = writeln!(body_out, "    trap 3");
                        emitted_tail = true;
                        break;
                    }
                    MirInst::Unsupported { reason, .. }
                        if reason == "non-exhaustive match fallthrough" =>
                    {
                        // `taut-verify` already statically proved Maranget exhaustiveness;
                        // emit a fail-closed hardware trap terminating this unreachable path!
                        let _ = writeln!(body_out, "    trap 3");
                        emitted_tail = true;
                        break;
                    }
                    MirInst::Unsupported { reason, .. } => {
                        return Err(format!(
                            "Kova backend: MIR contains unsupported construct in `{}`: {}",
                            f.name, reason
                        ));
                    }
                }
            }

            if !emitted_tail {
                if let Some(sp) = switch_plans.get(&bb.id) {
                    let sreg = coerce_reg(
                        &mut body_out,
                        &mut next_tmp,
                        &mut used_bcast,
                        reg_name(sp.scrut),
                        emitted_tys.get(&sp.scrut).copied().unwrap_or(KirScalar::I64),
                        KirScalar::I64,
                    );
                    let case_parts: Vec<String> = sp
                        .cases
                        .iter()
                        .map(|(cv, tb)| format!("{} => {}()", cv, blk_label(*tb)))
                        .collect();
                    let _ = writeln!(
                        body_out,
                        "    switch {}, {}(), [{}]",
                        sreg,
                        blk_label(sp.default_bb),
                        case_parts.join(", ")
                    );
                    switches += 1;
                } else {
                    match &bb.term {
                        MirTerminator::Jump { target, args } => {
                            let tparams = blk_by_id.get(target).map(|b| &b.params);
                            let mut a = Vec::with_capacity(args.len());
                            for (ai, v) in args.iter().enumerate() {
                                let have = emitted_tys.get(v).copied().unwrap_or(KirScalar::I64);
                                let want = tparams
                                    .and_then(|ps| ps.get(ai))
                                    .and_then(|p| val_tys.get(&p.val).copied())
                                    .unwrap_or(have);
                                a.push(coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*v),
                                    have,
                                    want,
                                ));
                            }
                            let _ = writeln!(body_out, "    jmp {}({})", blk_label(*target), a.join(", "));
                        }
                        MirTerminator::Branch {
                            cond,
                            then_bb,
                            then_args,
                            else_bb,
                            else_args,
                        } => {
                            let creg = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(*cond),
                                emitted_tys.get(cond).copied().unwrap_or(KirScalar::I1),
                                KirScalar::I1,
                            );
                            let tparams = blk_by_id.get(then_bb).map(|b| &b.params);
                            let mut ta = Vec::with_capacity(then_args.len());
                            for (ai, v) in then_args.iter().enumerate() {
                                let have = emitted_tys.get(v).copied().unwrap_or(KirScalar::I64);
                                let want = tparams
                                    .and_then(|ps| ps.get(ai))
                                    .and_then(|p| val_tys.get(&p.val).copied())
                                    .unwrap_or(have);
                                ta.push(coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*v),
                                    have,
                                    want,
                                ));
                            }
                            let eparams = blk_by_id.get(else_bb).map(|b| &b.params);
                            let mut ea = Vec::with_capacity(else_args.len());
                            for (ai, v) in else_args.iter().enumerate() {
                                let have = emitted_tys.get(v).copied().unwrap_or(KirScalar::I64);
                                let want = eparams
                                    .and_then(|ps| ps.get(ai))
                                    .and_then(|p| val_tys.get(&p.val).copied())
                                    .unwrap_or(have);
                                ea.push(coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*v),
                                    have,
                                    want,
                                ));
                            }
                            let _ = writeln!(
                                body_out,
                                "    br {}, {}({}), {}({})",
                                creg,
                                blk_label(*then_bb),
                                ta.join(", "),
                                blk_label(*else_bb),
                                ea.join(", ")
                            );
                        }
                        MirTerminator::Return(opt_val) => match sig.ret {
                            KirRet::Void => {
                                let _ = writeln!(body_out, "    ret");
                            }
                            KirRet::Scalar(want_s) => {
                                if let Some(rv) = opt_val {
                                    let have = emitted_tys.get(rv).copied().unwrap_or(want_s);
                                    let rco = coerce_reg(
                                        &mut body_out,
                                        &mut next_tmp,
                                        &mut used_bcast,
                                        reg_name(*rv),
                                        have,
                                        want_s,
                                    );
                                    let _ = writeln!(body_out, "    ret {}", rco);
                                } else {
                                    let _ = writeln!(body_out, "    trap 2");
                                }
                            }
                        },
                        MirTerminator::Unreachable => {
                            let _ = writeln!(body_out, "    unreachable");
                        }
                    }
                }
            }
        }

        if used_bcast {
            body_out.insert_str(
                bcast_insert_pos,
                "    %bcast = stack_slot.noescape.ptr<as0> 8, align 8\n",
            );
        }
        let _ = writeln!(body_out, "}}");
        emitted_fns.push(sig.kir_name);
    }

    let mut kir_text = String::with_capacity(body_out.len() + 256);
    let _ = writeln!(kir_text, "module \"{}\"", opts.module_name);
    let has_rodata = !data_blobs.is_empty();
    for (dname, payload) in &data_blobs {
        let _ = writeln!(
            kir_text,
            "data @{} = \"{}\", align 8",
            dname,
            escape_kir_bytes(payload)
        );
    }
    let mut extern_fns = Vec::new();
    for (name, decl) in &extern_decls {
        let _ = writeln!(kir_text, "{}", decl);
        extern_fns.push(name.clone());
    }
    kir_text.push_str(&body_out);

    Ok(KirModuleOutput {
        kir_text,
        entry_fn,
        entry_returns_unit,
        entry_returns_bool,
        entry_returns_float,
        has_rodata,
        uses_taut_rt,
        emitted_fns,
        extern_fns,
        nsw_ops,
        ovf_ops,
        tailcalls,
        switches,
    })
}
