//! Pure-MIR Type & Representation Analysis (`MirFnTypeTable`) for Cranelift JIT.
//!
//! Resolves every SSA value and local slot via fixed-point propagation over `taut-mir`
//! types, function/extern/dyn signatures, record/enum layouts, and `CORE_SYSCALLS`
//! with zero AST inspection (`H15:ast-sprawl = (0, 0)`).

use super::super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirInst, MirStackArrayMeta, MirType, MirVal};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum MirValKind {
    Scalar(MirType),
    Text,
    Bytes,
    List {
        elem_ty_name: Option<String>,
        elem_is_rc: bool,
    },
    Record {
        name: String,
        is_c_struct: bool,
    },
    Enum {
        name: String,
    },
    Tuple {
        elem_is_rc: Vec<bool>,
    },
    FixedArray(MirStackArrayMeta),
    Closure {
        ret_ty: Option<String>,
    },
    DynBox {
        iface: String,
    },
    Future {
        inner_ty: Option<String>,
    },
    Cell {
        elem_is_rc: bool,
    },
    OpaqueRc,
    AnyRc,
}

impl MirValKind {
    #[inline]
    pub(super) fn is_rc(&self) -> bool {
        !matches!(self, MirValKind::Scalar(_) | MirValKind::FixedArray(_))
    }

    #[inline]
    pub(super) fn is_text(&self) -> bool {
        matches!(self, MirValKind::Text)
    }

    #[inline]
    pub(super) fn is_f32(&self) -> bool {
        matches!(self, MirValKind::Scalar(MirType::Float32))
    }

    #[inline]
    pub(super) fn is_float(&self) -> bool {
        matches!(self, MirValKind::Scalar(MirType::Float))
    }
}

pub(super) fn stack_array_layout(
    meta: &MirStackArrayMeta,
    records: &BTreeMap<String, RecordLayout>,
    layout_engine: &LayoutEngine,
) -> (usize, usize, usize, bool) {
    let eb = meta.elem_bytes as usize;
    let is_composite = records
        .get(&meta.elem_ty_name)
        .is_some_and(|r| r.c_layout.is_some())
        || meta.elem_ty_name.starts_with('[');
    let (stride, align) = if is_composite {
        if let Some(lay) = records
            .get(&meta.elem_ty_name)
            .and_then(|r| r.c_layout.as_ref())
        {
            (lay.size.max(eb), lay.align.max(1))
        } else {
            let ty = parse_simple_type_expr(&meta.elem_ty_name);
            let (sz, al) = layout_engine.size_and_align(&ty);
            let sz = if sz > 0 { sz } else { eb.max(1) };
            let al = if al > 0 { al } else { eb.clamp(1, 8) };
            (sz.max(eb), al.max(1))
        }
    } else {
        (eb.max(1), eb.clamp(1, 8))
    };
    let total_bytes = meta.len.saturating_mul(stride);
    (stride, total_bytes, align, is_composite)
}

pub(super) fn split_top_level_type_args(inner: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(inner[start..i].trim().to_string());
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        out.push(tail.to_string());
    }
    out
}

pub(super) fn resolve_type_name_str(raw: &str, alias_bases: &BTreeMap<String, TypeExpr>) -> String {
    let mut cur = raw.trim().to_string();
    for _ in 0..16 {
        if let Some(target) = alias_bases.get(&cur) {
            let next = target.display_name();
            if next == cur {
                break;
            }
            cur = next;
        } else {
            break;
        }
    }
    cur
}

pub(super) fn parse_simple_type_expr(raw: &str) -> TypeExpr {
    let s = raw.trim();
    if let Some(inner) = s.strip_prefix('[').and_then(|x| x.strip_suffix(']'))
        && let Some((elem_s, len_s)) = inner.rsplit_once(';')
        && let Ok(n) = len_s.trim().parse::<usize>()
    {
        return TypeExpr::Array {
            elem: Box::new(parse_simple_type_expr(elem_s.trim())),
            len: n,
            span: Span::default(),
        };
    }
    if let Some((head, rest)) = s.split_once('[')
        && let Some(inner) = rest.strip_suffix(']')
    {
        let args = split_top_level_type_args(inner)
            .into_iter()
            .map(|a| parse_simple_type_expr(&a))
            .collect();
        return generic_ty(head.trim(), args);
    }
    named_ty(s)
}

pub(super) fn parse_fixed_array_str(
    s: &str,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
) -> Option<MirStackArrayMeta> {
    let (elem_s, len_s) = if let Some(inner) = s.strip_prefix('[').and_then(|x| x.strip_suffix(']')) {
        inner.rsplit_once(';')?
    } else if let Some(inner) = s.strip_prefix("Array[").and_then(|x| x.strip_suffix(']')) {
        inner.rsplit_once(',')?
    } else {
        return None;
    };
    let len: usize = len_s.trim().parse().ok()?;
    if len == 0 {
        return None;
    }
    let elem_ty_name = resolve_type_name_str(elem_s.trim(), alias_bases);
    let (elem_mir_ty, elem_bytes, elem_signed) = match elem_ty_name.as_str() {
        "Int8" => (MirType::Int8, 1, true),
        "UInt8" | "Byte" => (MirType::UInt8, 1, false),
        "Bool" => (MirType::Bool, 1, false),
        "Int16" => (MirType::Int16, 2, true),
        "UInt16" | "Float16" | "BFloat16" => (MirType::UInt16, 2, false),
        "Int32" | "CInt" => (MirType::Int32, 4, true),
        "UInt32" | "CUInt" => (MirType::UInt32, 4, false),
        "Float32" => (MirType::Float32, 4, false),
        "Int" | "Int64" | "ISize" => (MirType::Int, 8, true),
        "UInt64" | "USize" | "CSize" => (MirType::UInt64, 8, false),
        "Float" | "Float64" => (MirType::Float, 8, false),
        _ if elem_ty_name.starts_with("Ptr[")
            || elem_ty_name.starts_with("MutPtr[")
            || elem_ty_name == "CStr" =>
        {
            (MirType::Int, 8, false)
        }
        _ if records.get(&elem_ty_name).is_some_and(|r| r.c_layout.is_some())
            || elem_ty_name.starts_with('[') =>
        {
            let eb = records
                .get(&elem_ty_name)
                .and_then(|r| r.c_layout.as_ref())
                .map(|cl| cl.size.min(255) as u8)
                .unwrap_or(8);
            (MirType::Int, eb, false)
        }
        _ => return None,
    };
    Some(MirStackArrayMeta {
        elem_ty_name,
        elem_mir_ty,
        elem_bytes,
        elem_signed,
        len,
    })
}

pub(super) fn parse_fn_ret_type_str(s: &str) -> Option<String> {
    let start = s.find('(')?;
    let mut depth = 0i32;
    let mut end = None;
    for (off, ch) in s[start..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(start + off);
                    break;
                }
            }
            _ => {}
        }
    }
    let after = s[end? + 1..].trim();
    let after = after.strip_prefix("->").map(str::trim).unwrap_or(after);
    // Strip trailing effect clause ` / Effect` at top level (outside brackets/parens).
    let mut eff_cut = after.len();
    let mut bdepth = 0i32;
    for (i, ch) in after.char_indices() {
        match ch {
            '[' | '(' => bdepth += 1,
            ']' | ')' => bdepth -= 1,
            '/' if bdepth == 0 => {
                eff_cut = i;
                break;
            }
            _ => {}
        }
    }
    let ret = after[..eff_cut].trim();
    if ret.is_empty() {
        Some("Unit".to_string())
    } else {
        Some(ret.to_string())
    }
}

pub(super) fn classify_type_name_str(
    raw: &str,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> Option<MirValKind> {
    let resolved = resolve_type_name_str(raw, alias_bases);
    let s = resolved.as_str();
    if s.is_empty() || s == "Any" || s == "_" {
        return None;
    }
    if s == "()" || s == "Unit" {
        return Some(MirValKind::Scalar(MirType::Unit));
    }
    if s == "Bool" {
        return Some(MirValKind::Scalar(MirType::Bool));
    }
    if s == "Text" {
        return Some(MirValKind::Text);
    }
    if s == "Bytes" {
        return Some(MirValKind::Bytes);
    }
    match s {
        "Int" | "Int64" | "ISize" | "CStr" | "CVoid" | "CPtr" | "CCharPtr" | "RawPtr" => {
            return Some(MirValKind::Scalar(MirType::Int));
        }
        "UInt64" | "USize" | "CSize" => return Some(MirValKind::Scalar(MirType::UInt64)),
        "Int32" | "CInt" => return Some(MirValKind::Scalar(MirType::Int32)),
        "UInt32" | "CUInt" => return Some(MirValKind::Scalar(MirType::UInt32)),
        "Int16" => return Some(MirValKind::Scalar(MirType::Int16)),
        "UInt16" | "Float16" | "BFloat16" => return Some(MirValKind::Scalar(MirType::UInt16)),
        "Int8" => return Some(MirValKind::Scalar(MirType::Int8)),
        "UInt8" | "Byte" => return Some(MirValKind::Scalar(MirType::UInt8)),
        "Float" | "Float64" => return Some(MirValKind::Scalar(MirType::Float)),
        "Float32" => return Some(MirValKind::Scalar(MirType::Float32)),
        _ => {}
    }
    if matches!(
        s,
        "Float32x4"
            | "F32x4"
            | "Float64x4"
            | "F64x4"
            | "Int32x4"
            | "I32x4"
            | "Int64x4"
            | "I64x4"
            | "UInt8x16"
            | "U8x16"
            | "Float32x8"
            | "F32x8"
            | "Float16x8"
            | "F16x8"
    ) {
        return Some(MirValKind::OpaqueRc);
    }
    if s.starts_with("Ptr[") || s.starts_with("MutPtr[") || s.starts_with("FnPtr[") {
        return Some(MirValKind::Scalar(MirType::Int));
    }
    if let Some(meta) = parse_fixed_array_str(s, alias_bases, records) {
        return Some(MirValKind::FixedArray(meta));
    }
    if let Some(iface) = s.strip_prefix("dyn ") {
        return Some(MirValKind::DynBox {
            iface: iface.trim().to_string(),
        });
    }
    if s.starts_with("fn(") || s.starts_with("Fn(") {
        return Some(MirValKind::Closure {
            ret_ty: parse_fn_ret_type_str(s),
        });
    }
    if s.starts_with('(') && s.ends_with(')') {
        let inner = &s[1..s.len() - 1];
        if inner.trim().is_empty() {
            return Some(MirValKind::Scalar(MirType::Unit));
        }
        let elem_is_rc = split_top_level_type_args(inner)
            .into_iter()
            .map(|a| {
                classify_type_name_str(&a, alias_bases, records, record_names, enum_names)
                    .is_some_and(|k| k.is_rc())
            })
            .collect();
        return Some(MirValKind::Tuple { elem_is_rc });
    }
    let (head, arg_str) = match s.split_once('[') {
        Some((h, rest)) => (h.trim(), rest.strip_suffix(']').unwrap_or(rest)),
        None => (s, ""),
    };
    if head == "List" {
        let elem_ty_name = if arg_str.is_empty() {
            None
        } else {
            split_top_level_type_args(arg_str).into_iter().next()
        };
        let elem_is_rc = elem_ty_name.as_deref().is_some_and(|et| {
            classify_type_name_str(et, alias_bases, records, record_names, enum_names)
                .is_some_and(|k| k.is_rc())
        });
        return Some(MirValKind::List {
            elem_ty_name,
            elem_is_rc,
        });
    }
    if head == "Future" {
        let inner_ty = if arg_str.is_empty() {
            None
        } else {
            split_top_level_type_args(arg_str).into_iter().next()
        };
        return Some(MirValKind::Future { inner_ty });
    }
    if head == "Option" || head == "Result" {
        return Some(MirValKind::Enum {
            name: head.to_string(),
        });
    }
    if let Some(lay) = records.get(s).or_else(|| records.get(head)) {
        let name = if records.contains_key(s) {
            s.to_string()
        } else {
            head.to_string()
        };
        return Some(MirValKind::Record {
            name,
            is_c_struct: lay.c_layout.is_some(),
        });
    }
    if record_names.contains(s) || record_names.contains(head) {
        return Some(MirValKind::Record {
            name: if record_names.contains(s) { s } else { head }.to_string(),
            is_c_struct: false,
        });
    }
    if enum_names.contains(s) || enum_names.contains(head) {
        return Some(MirValKind::Enum {
            name: if enum_names.contains(s) { s } else { head }.to_string(),
        });
    }
    if head == "Cell" {
        let elem_is_rc = split_top_level_type_args(arg_str)
            .first()
            .and_then(|a| classify_type_name_str(a, alias_bases, records, record_names, enum_names))
            .is_some_and(|k| k.is_rc());
        return Some(MirValKind::Cell { elem_is_rc });
    }
    if matches!(
        head,
        "AtomicInt"
            | "Mutex"
            | "Channel"
            | "Weak"
            | "Buf"
            | "TextBuf"
            | "BytesSlice"
            | "ThreadHandle"
            | "TaskHandle"
            | "Reactor"
            | "CondVar"
    ) {
        return Some(MirValKind::OpaqueRc);
    }
    None
}

pub(super) struct MirFnTypeTable {
    pub(super) val_kinds: BTreeMap<MirVal, MirValKind>,
    pub(super) slot_kinds: BTreeMap<String, MirValKind>,
    pub(super) val_type_strs: BTreeMap<MirVal, String>,
    pub(super) slot_type_strs: BTreeMap<String, String>,
    pub(super) const_ints: BTreeMap<MirVal, i64>,
    pub(super) const_texts: BTreeMap<MirVal, String>,
    pub(super) const_bools: BTreeMap<MirVal, bool>,
    pub(super) const_floats: BTreeSet<MirVal>,
    pub(super) const_float_negs: BTreeMap<MirVal, MirVal>,
    pub(super) load_local_names: BTreeMap<MirVal, String>,
    pub(super) addr_taken_locals: BTreeMap<String, (u8, bool, bool)>,
    pub(super) block_pred_counts: BTreeMap<u32, usize>,
    pub(super) mixed_discard_bps: BTreeSet<MirVal>,
}

impl MirFnTypeTable {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn analyze(
        f: &FnDecl,
        mfn: &MirFunction,
        reachable: &[usize],
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, RecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        enum_variants: &BTreeMap<String, EnumVariantLayout>,
        fn_metas: &BTreeMap<String, FnMeta>,
        extern_fns: &BTreeMap<String, ExternFnDecl>,
        dyn_interfaces: &BTreeMap<String, DynInterfaceLayout>,
        vtable_ifaces: &BTreeMap<String, String>,
    ) -> Self {
        let mut tbl = Self {
            val_kinds: BTreeMap::new(),
            slot_kinds: BTreeMap::new(),
            val_type_strs: mfn.val_type_names.clone(),
            slot_type_strs: mfn.local_type_names.clone(),
            const_ints: BTreeMap::new(),
            const_texts: BTreeMap::new(),
            const_bools: BTreeMap::new(),
            const_floats: BTreeSet::new(),
            const_float_negs: BTreeMap::new(),
            load_local_names: BTreeMap::new(),
            addr_taken_locals: BTreeMap::new(),
            block_pred_counts: BTreeMap::new(),
            mixed_discard_bps: BTreeSet::new(),
        };

        // 1. Seed parameter & annotated local slot kinds.
        for p in &f.params {
            let dn = p.ty.display_name();
            tbl.slot_type_strs.entry(p.name.clone()).or_insert_with(|| dn.clone());
            if let Some(k) =
                classify_type_name_str(&dn, alias_bases, records, record_names, enum_names)
            {
                tbl.slot_kinds.insert(p.name.clone(), k);
            }
        }
        for (lname, ts) in &mfn.local_type_names {
            if let Some(k) =
                classify_type_name_str(ts, alias_bases, records, record_names, enum_names)
            {
                tbl.slot_kinds.entry(lname.clone()).or_insert(k);
            }
        }
        for (lname, meta) in &mfn.local_stack_arrays {
            tbl.slot_kinds
                .insert(lname.clone(), MirValKind::FixedArray(meta.clone()));
        }
        for (lname, &mty) in &mfn.local_types {
            if mty != MirType::Any && !tbl.slot_kinds.contains_key(lname) {
                let k = if mty == MirType::Text {
                    MirValKind::Text
                } else {
                    MirValKind::Scalar(mty)
                };
                tbl.slot_kinds.insert(lname.clone(), k);
            }
        }
        for (&v, ts) in &mfn.val_type_names {
            if let Some(k) =
                classify_type_name_str(ts, alias_bases, records, record_names, enum_names)
            {
                tbl.val_kinds.insert(v, k);
            }
        }
        for (&v, meta) in &mfn.val_stack_arrays {
            tbl.val_kinds.insert(v, MirValKind::FixedArray(meta.clone()));
        }
        for (&v, &mty) in &mfn.val_types {
            if mty != MirType::Any && !tbl.val_kinds.contains_key(&v) {
                let k = if mty == MirType::Text {
                    MirValKind::Text
                } else {
                    MirValKind::Scalar(mty)
                };
                tbl.val_kinds.insert(v, k);
            }
        }

        // 2. Collect constants, `LoadLocal` origins, `EnumTagEq` narrowing, and pred counts.
        let mut enum_tag_eq_defs: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for bp in &bb.params {
                if bp.ty != MirType::Any && !tbl.val_kinds.contains_key(&bp.val) {
                    let k = if bp.ty == MirType::Text {
                        MirValKind::Text
                    } else {
                        MirValKind::Scalar(bp.ty)
                    };
                    tbl.val_kinds.insert(bp.val, k);
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, val } => {
                        tbl.const_ints.insert(*dst, *val);
                        tbl.val_kinds.entry(*dst).or_insert(MirValKind::Scalar(MirType::Int));
                    }
                    MirInst::ConstFloat { dst, .. } => {
                        tbl.const_floats.insert(*dst);
                        tbl.val_kinds.entry(*dst).or_insert(MirValKind::Scalar(MirType::Float));
                    }
                    MirInst::UnaryOp { dst, op, operand, .. } if op == "Neg" => {
                        if let Some(&iv) = tbl.const_ints.get(operand) {
                            tbl.const_ints.insert(*dst, iv.wrapping_neg());
                        }
                        if tbl.const_floats.contains(operand)
                            || tbl.const_float_negs.contains_key(operand)
                        {
                            tbl.const_float_negs.insert(*dst, *operand);
                        }
                    }
                    MirInst::ConstBool { dst, val } => {
                        tbl.const_bools.insert(*dst, *val);
                        tbl.val_kinds.entry(*dst).or_insert(MirValKind::Scalar(MirType::Bool));
                    }
                    MirInst::ConstText { dst, val } => {
                        tbl.const_texts.insert(*dst, val.clone());
                        tbl.val_kinds.insert(*dst, MirValKind::Text);
                    }
                    MirInst::ConstCStr { dst, .. } => {
                        tbl.val_kinds.insert(*dst, MirValKind::Scalar(MirType::Int));
                    }
                    MirInst::ConstUnit { dst } => {
                        tbl.val_kinds.insert(*dst, MirValKind::Scalar(MirType::Unit));
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        tbl.load_local_names.insert(*dst, name.clone());
                    }
                    MirInst::EnumTagEq { dst, target, variant } => {
                        enum_tag_eq_defs.insert(*dst, (*target, variant.clone()));
                    }
                    _ => {}
                }
            }
            for (tgt, _) in taut_mir::verify::terminator_edges(&bb.term) {
                *tbl.block_pred_counts.entry(tgt.0).or_insert(0) += 1;
            }
        }

        // 3. Narrowed enum variant per block (`EnumTagEq` + `Branch { then_bb }`).
        let mut block_enum_variant: BTreeMap<(u32, MirVal), String> = BTreeMap::new();
        let mut block_local_enum_variant: BTreeMap<(u32, String), String> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            if let taut_mir::MirTerminator::Branch { cond, then_bb, .. } = &bb.term
                && let Some((target, variant)) = enum_tag_eq_defs.get(cond)
            {
                block_enum_variant.insert((then_bb.0, *target), variant.clone());
                if let Some(ln) = tbl.load_local_names.get(target) {
                    block_local_enum_variant.insert((then_bb.0, ln.clone()), variant.clone());
                }
            }
        }
        for _ in 0..8 {
            let mut prop = false;
            for &bi in reachable {
                let bb = &mfn.blocks[bi];
                let bid = bb.id.0;
                let cur_vals: Vec<(MirVal, String)> = block_enum_variant
                    .iter()
                    .filter(|&(&(b, _), _)| b == bid)
                    .map(|(&(_, v), s)| (v, s.clone()))
                    .collect();
                let cur_locs: Vec<(String, String)> = block_local_enum_variant
                    .iter()
                    .filter(|&((b, _), _)| *b == bid)
                    .map(|((_, n), s)| (n.clone(), s.clone()))
                    .collect();
                if cur_vals.is_empty() && cur_locs.is_empty() {
                    continue;
                }
                for (tgt, _) in taut_mir::verify::terminator_edges(&bb.term) {
                    if tbl.block_pred_counts.get(&tgt.0).copied().unwrap_or(0) == 1 {
                        for (v, s) in &cur_vals {
                            if !block_enum_variant.contains_key(&(tgt.0, *v)) {
                                block_enum_variant.insert((tgt.0, *v), s.clone());
                                prop = true;
                            }
                        }
                        for (n, s) in &cur_locs {
                            if !block_local_enum_variant.contains_key(&(tgt.0, n.clone())) {
                                block_local_enum_variant.insert((tgt.0, n.clone()), s.clone());
                                prop = true;
                            }
                        }
                    }
                }
            }
            if !prop {
                break;
            }
        }

        // 4. Fixpoint propagation across all instructions, locals, returns, and block params.
        let id_to_bb: BTreeMap<u32, usize> = mfn
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id.0, i))
            .collect();
        let fn_ret_dn = f.ret_ty.as_ref().map(|rt| rt.display_name());
        let fn_ret_kind = fn_ret_dn.as_deref().and_then(|dn| {
            classify_type_name_str(dn, alias_bases, records, record_names, enum_names)
        });
        let fn_ret_is_f32 = matches!(fn_ret_kind, Some(MirValKind::Scalar(MirType::Float32)));

        for _ in 0..12 {
            let mut changed = false;
            for &bi in reachable {
                let bb = &mfn.blocks[bi];
                for inst in &bb.insts {
                    changed |= tbl.propagate_inst(
                        bb.id.0,
                        inst,
                        &block_enum_variant,
                        &block_local_enum_variant,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                        enum_variants,
                        fn_metas,
                        extern_fns,
                        dyn_interfaces,
                        vtable_ifaces,
                    );
                }
                if let taut_mir::MirTerminator::Return(Some(rv)) = &bb.term {
                    if fn_ret_is_f32 {
                        changed |= tbl.coerce_const_float_to_f32(*rv);
                    }
                    if let Some(ref rk) = fn_ret_kind {
                        changed |= tbl.upgrade_val_kind(*rv, rk.clone());
                        if let Some(ln) = tbl.load_local_names.get(rv).cloned() {
                            changed |= tbl.upgrade_slot_kind(&ln, rk.clone());
                        }
                    }
                    if let Some(ref dn) = fn_ret_dn {
                        if !tbl.val_type_strs.contains_key(rv) {
                            tbl.val_type_strs.insert(*rv, dn.clone());
                            changed = true;
                        }
                        if let Some(ln) = tbl.load_local_names.get(rv).cloned()
                            && !tbl.slot_type_strs.contains_key(&ln)
                        {
                            tbl.slot_type_strs.insert(ln, dn.clone());
                            changed = true;
                        }
                    }
                }
                for (tgt, args) in taut_mir::verify::terminator_edges(&bb.term) {
                    if let Some(&tidx) = id_to_bb.get(&tgt.0) {
                        for (bp, arg) in mfn.blocks[tidx].params.iter().zip(args.iter()) {
                            if let Some(ak) = tbl.val_kinds.get(arg).cloned()
                                && tbl.upgrade_val_kind(bp.val, ak)
                            {
                                changed = true;
                            }
                            if matches!(
                                tbl.val_kinds.get(&bp.val),
                                Some(MirValKind::Scalar(MirType::Float32))
                            ) {
                                changed |= tbl.coerce_const_float_to_f32(*arg);
                            }
                            if let Some(at) = tbl.val_type_strs.get(arg).cloned()
                                && !tbl.val_type_strs.contains_key(&bp.val)
                            {
                                tbl.val_type_strs.insert(bp.val, at);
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

        // 5. Unused `BlockParam`s (discarded `if`/`match` merges) -> force to `Unit`.
        let mut used_vals: BTreeSet<MirVal> = BTreeSet::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                for u in taut_mir::verify::inst_uses(inst) {
                    used_vals.insert(u);
                }
            }
            match &bb.term {
                taut_mir::MirTerminator::Return(Some(rv)) => {
                    used_vals.insert(*rv);
                }
                taut_mir::MirTerminator::Branch { cond, .. } => {
                    used_vals.insert(*cond);
                }
                _ => {}
            }
            for (_, args) in taut_mir::verify::terminator_edges(&bb.term) {
                for a in args {
                    used_vals.insert(*a);
                }
            }
        }
        for &bi in reachable {
            for bp in &mfn.blocks[bi].params {
                if !used_vals.contains(&bp.val) {
                    tbl.mixed_discard_bps.insert(bp.val);
                    tbl.val_kinds.insert(bp.val, MirValKind::Scalar(MirType::Unit));
                }
            }
        }

        tbl
    }

    fn kind_rank(k: &MirValKind) -> u8 {
        match k {
            MirValKind::Scalar(MirType::Any) => 0,
            MirValKind::Scalar(MirType::Int | MirType::Float | MirType::Unit) => 1,
            MirValKind::Scalar(_) => 2,
            MirValKind::AnyRc => 3,
            MirValKind::List {
                elem_ty_name: None,
                elem_is_rc: false,
            }
            | MirValKind::Closure { ret_ty: None }
            | MirValKind::Future { inner_ty: None }
            | MirValKind::Cell { elem_is_rc: false } => 4,
            MirValKind::List {
                elem_ty_name: None,
                elem_is_rc: true,
            } => 5,
            MirValKind::FixedArray(_) => 7,
            _ => 6,
        }
    }

    pub(super) fn upgrade_val_kind(&mut self, v: MirVal, cand: MirValKind) -> bool {
        match self.val_kinds.get(&v) {
            None => {
                self.val_kinds.insert(v, cand);
                true
            }
            Some(cur) if cur == &cand => false,
            Some(cur) if Self::kind_rank(&cand) > Self::kind_rank(cur) => {
                self.val_kinds.insert(v, cand);
                true
            }
            _ => false,
        }
    }

    pub(super) fn upgrade_slot_kind(&mut self, name: &str, cand: MirValKind) -> bool {
        match self.slot_kinds.get(name) {
            None => {
                self.slot_kinds.insert(name.to_string(), cand);
                true
            }
            Some(cur) if cur == &cand => false,
            Some(cur) if Self::kind_rank(&cand) > Self::kind_rank(cur) => {
                self.slot_kinds.insert(name.to_string(), cand);
                true
            }
            _ => false,
        }
    }

    pub(super) fn coerce_const_float_to_f32(&mut self, v: MirVal) -> bool {
        let mut ch = false;
        if self.const_floats.contains(&v)
            && !matches!(
                self.val_kinds.get(&v),
                Some(MirValKind::Scalar(MirType::Float32))
            )
        {
            self.val_kinds.insert(v, MirValKind::Scalar(MirType::Float32));
            ch = true;
        }
        if let Some(&inner) = self.const_float_negs.get(&v) {
            if !matches!(
                self.val_kinds.get(&v),
                Some(MirValKind::Scalar(MirType::Float32))
            ) {
                self.val_kinds.insert(v, MirValKind::Scalar(MirType::Float32));
                ch = true;
            }
            ch |= self.coerce_const_float_to_f32(inner);
        }
        ch
    }

    #[inline]
    pub(super) fn is_val_rc(&self, v: MirVal) -> bool {
        self.val_kinds.get(&v).is_some_and(MirValKind::is_rc)
    }

    #[inline]
    pub(super) fn is_slot_rc(&self, name: &str) -> bool {
        self.slot_kinds.get(name).is_some_and(MirValKind::is_rc)
    }

    /// Returns `Some(true)` if `v` is `Float16`, `Some(false)` if `v` is `BFloat16`, or `None`.
    pub(super) fn val_f16_or_bf16(
        &self,
        v: MirVal,
        alias_bases: &BTreeMap<String, TypeExpr>,
    ) -> Option<bool> {
        let ts = self.val_type_strs.get(&v)?;
        match resolve_type_name_str(ts, alias_bases).as_str() {
            "Float16" => Some(true),
            "BFloat16" => Some(false),
            _ => None,
        }
    }
}
