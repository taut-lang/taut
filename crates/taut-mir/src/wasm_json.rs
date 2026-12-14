//! Single-Source `taut-mir` -> Pure-Taut `packages/taut-wasm` JSON (`mir_version = 1`) Exporter.
//!
//! Zero external JSON crate dependencies and zero AST expression matching: converts a prepared
//! `(Program, MirProgram)` directly into the flat typed JSON consumed by `packages/taut-wasm`
//! (`emit-mir --in <mir.json> --out <out.wasm>`).

use crate::{BasicBlock, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use taut_syntax::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Wty {
    I64,
    F32,
    F64,
    Void,
}

impl Wty {
    fn as_str(self) -> &'static str {
        match self {
            Wty::I64 => "i64",
            Wty::F32 => "f32",
            Wty::F64 => "f64",
            Wty::Void => "void",
        }
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn resolve_alias_base<'a>(
    ty: &'a TypeExpr,
    aliases: &'a BTreeMap<String, TypeExpr>,
) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, args, .. } if args.is_empty() => {
                if let Some(next) = aliases.get(name) {
                    cur = next;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    cur
}

fn ty_to_wty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> Wty {
    match resolve_alias_base(ty, aliases) {
        TypeExpr::Named { name, .. } => match name.as_str() {
            "Float32" | "Float16" | "BFloat16" => Wty::F32,
            "Float" | "Float64" => Wty::F64,
            "Unit" | "CVoid" => Wty::Void,
            _ => Wty::I64,
        },
        _ => Wty::I64,
    }
}

fn mir_ty_to_wty(t: MirType) -> Wty {
    match t {
        MirType::Float32 => Wty::F32,
        MirType::Float => Wty::F64,
        _ => Wty::I64,
    }
}

fn intern_string(
    s: &str,
    data_base: u32,
    offsets: &mut BTreeMap<String, u32>,
    data_bytes: &mut Vec<u8>,
) -> u32 {
    if let Some(&off) = offsets.get(s) {
        return off;
    }
    while (data_base as usize + data_bytes.len()) % 8 != 0 {
        data_bytes.push(0);
    }
    let off = data_base + data_bytes.len() as u32;
    let raw = s.as_bytes();
    data_bytes.extend_from_slice(&(raw.len() as u64).to_le_bytes());
    data_bytes.extend_from_slice(raw);
    offsets.insert(s.to_string(), off);
    off
}

struct FnSigMeta {
    params: Vec<Wty>,
    param_is_inout: Vec<bool>,
    param_val_wtys: Vec<Wty>,
    ret: Wty,
    ret_taut_ty: Option<TypeExpr>,
}

struct ModuleMeta {
    aliases: BTreeMap<String, TypeExpr>,
    records: BTreeMap<String, Vec<(String, TypeExpr)>>,
    enum_tags: BTreeMap<String, i64>,
    variant_enum: BTreeMap<String, String>,
    string_offsets: BTreeMap<String, u32>,
    sigs: BTreeMap<String, FnSigMeta>,
}

fn compute_reachable_blocks(mfn: &MirFunction) -> Vec<usize> {
    let mut id_to_idx: BTreeMap<u32, usize> = BTreeMap::new();
    for (i, bb) in mfn.blocks.iter().enumerate() {
        id_to_idx.insert(bb.id.0, i);
    }
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut order: Vec<usize> = Vec::new();
    let mut q: VecDeque<u32> = VecDeque::new();
    if let Some(first) = mfn.blocks.first() {
        visited.insert(first.id.0);
        q.push_back(first.id.0);
    }
    while let Some(bid) = q.pop_front() {
        if let Some(&idx) = id_to_idx.get(&bid) {
            order.push(idx);
            let bb = &mfn.blocks[idx];
            let succs: Vec<u32> = match &bb.term {
                MirTerminator::Jump { target, .. } => vec![target.0],
                MirTerminator::Branch { then_bb, else_bb, .. } => vec![then_bb.0, else_bb.0],
                MirTerminator::Return(_) | MirTerminator::Unreachable => Vec::new(),
            };
            for s in succs {
                if visited.insert(s) {
                    q.push_back(s);
                }
            }
        }
    }
    order
}

fn resolve_enum_tag(meta: &ModuleMeta, enum_name: &str, variant: &str) -> Result<i64, String> {
    let qk = format!("{}.{}", enum_name, variant);
    if let Some(&t) = meta.enum_tags.get(&qk) {
        return Ok(t);
    }
    if let Some(&t) = meta.enum_tags.get(variant) {
        return Ok(t);
    }
    Err(format!("unknown enum variant `{}.{}` in Wasm MIR export", enum_name, variant))
}

fn emit_u64_lo_hi_fields(out: &mut String, bits: u64) {
    let lo = bits & 0xFFFF_FFFF;
    let hi = bits >> 32;
    let _ = write!(out, "\"lo\":{},\"hi\":{}", lo, hi);
}

fn emit_fn_json(
    out: &mut String,
    f: &FnDecl,
    mfn: &MirFunction,
    meta: &ModuleMeta,
    do_export: bool,
) -> Result<(), String> {
    let sig = meta
        .sigs
        .get(&f.name)
        .ok_or_else(|| format!("missing signature for `{}`", f.name))?;
    let reachable = compute_reachable_blocks(mfn);
    if reachable.is_empty() {
        return Err(format!("function `{}` has no reachable MIR blocks", f.name));
    }

    // Type & aggregate metadata propagation over reachable blocks
    let mut inferred_val_ty: BTreeMap<MirVal, MirType> = BTreeMap::new();
    let mut local_scalar_tys: BTreeMap<String, MirType> = BTreeMap::new();
    let mut val_record_names: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut local_record_names: BTreeMap<String, String> = BTreeMap::new();
    let mut val_tuple_elem_tys: BTreeMap<MirVal, Vec<Wty>> = BTreeMap::new();
    let mut local_tuple_elem_tys: BTreeMap<String, Vec<Wty>> = BTreeMap::new();
    let mut val_enum_names: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut local_enum_names: BTreeMap<String, String> = BTreeMap::new();
    let mut val_is_list: BTreeSet<MirVal> = BTreeSet::new();
    let mut local_is_list: BTreeSet<String> = BTreeSet::new();
    let mut val_list_elem_ty: BTreeMap<MirVal, Wty> = BTreeMap::new();
    let mut local_list_elem_ty: BTreeMap<String, Wty> = BTreeMap::new();

    for p in &f.params {
        let base = resolve_alias_base(&p.ty, &meta.aliases);
        match base {
            TypeExpr::Named { name, args, .. } if args.is_empty() => {
                if name == "Float32" {
                    local_scalar_tys.insert(p.name.clone(), MirType::Float32);
                } else if matches!(name.as_str(), "Float" | "Float64") {
                    local_scalar_tys.insert(p.name.clone(), MirType::Float);
                } else if name == "Text" {
                    local_scalar_tys.insert(p.name.clone(), MirType::Text);
                } else if meta.records.contains_key(name) {
                    local_record_names.insert(p.name.clone(), name.clone());
                } else if meta.variant_enum.values().any(|en| en == name) {
                    local_enum_names.insert(p.name.clone(), name.clone());
                }
            }
            TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
                local_is_list.insert(p.name.clone());
                local_list_elem_ty.insert(p.name.clone(), ty_to_wty(&args[0], &meta.aliases));
            }
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Option" | "Result") => {
                local_enum_names.insert(p.name.clone(), name.clone());
            }
            TypeExpr::Tuple(ts, _) if !ts.is_empty() => {
                let wtys: Vec<Wty> = ts.iter().map(|t| ty_to_wty(t, &meta.aliases)).collect();
                local_tuple_elem_tys.insert(p.name.clone(), wtys);
            }
            _ => {}
        }
    }
    for (lname, &mty) in &mfn.local_types {
        if mty != MirType::Any && !local_scalar_tys.contains_key(lname) {
            local_scalar_tys.insert(lname.clone(), mty);
        }
    }
    for (&v, &mty) in &mfn.val_types {
        if mty != MirType::Any {
            inferred_val_ty.insert(v, mty);
        }
    }

    let eff_val_ty = |v: MirVal, fallback: MirType, inf: &BTreeMap<MirVal, MirType>| -> MirType {
        if let Some(&t) = inf.get(&v)
            && t != MirType::Any
        {
            return t;
        }
        if let Some(&t) = mfn.val_types.get(&v)
            && t != MirType::Any
        {
            return t;
        }
        fallback
    };

    let mut changed = true;
    let mut iters = 0usize;
    while changed && iters < 12 {
        changed = false;
        iters += 1;
        for &bi in &reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, .. } => {
                        if !inferred_val_ty.contains_key(dst) {
                            inferred_val_ty.insert(*dst, MirType::Int);
                            changed = true;
                        }
                    }
                    MirInst::ConstFloat { dst, .. } => {
                        if !inferred_val_ty.contains_key(dst) {
                            inferred_val_ty.insert(*dst, MirType::Float);
                            changed = true;
                        }
                    }
                    MirInst::ConstBool { dst, .. } => {
                        if inferred_val_ty.insert(*dst, MirType::Bool) != Some(MirType::Bool) {
                            changed = true;
                        }
                    }
                    MirInst::ConstText { dst, .. } => {
                        if inferred_val_ty.insert(*dst, MirType::Text) != Some(MirType::Text) {
                            changed = true;
                        }
                    }
                    MirInst::AllocRecord { dst, record, .. } => {
                        if val_record_names.insert(*dst, record.clone()).as_deref()
                            != Some(record.as_str())
                        {
                            changed = true;
                        }
                    }
                    MirInst::FieldStore { dst, target, .. } => {
                        if let Some(rn) = val_record_names.get(target).cloned()
                            && val_record_names.insert(*dst, rn.clone()).as_deref()
                                != Some(rn.as_str())
                        {
                            changed = true;
                        }
                    }
                    MirInst::FieldLoad { dst, target, field, .. } => {
                        if let Some(rn) = val_record_names.get(target)
                            && let Some(fs) = meta.records.get(rn)
                            && let Some((_, fty)) = fs.iter().find(|(n, _)| n == field)
                        {
                            let fmir = match resolve_alias_base(fty, &meta.aliases) {
                                TypeExpr::Named { name, .. } if name == "Float32" => MirType::Float32,
                                TypeExpr::Named { name, .. }
                                    if matches!(name.as_str(), "Float" | "Float64") =>
                                {
                                    MirType::Float
                                }
                                TypeExpr::Named { name, .. } if name == "Text" => MirType::Text,
                                _ => MirType::Int,
                            };
                            if inferred_val_ty.insert(*dst, fmir) != Some(fmir) {
                                changed = true;
                            }
                            if let TypeExpr::Named { name, args, .. } =
                                resolve_alias_base(fty, &meta.aliases)
                            {
                                if args.is_empty() && meta.records.contains_key(name) {
                                    if val_record_names.insert(*dst, name.clone()).as_deref()
                                        != Some(name.as_str())
                                    {
                                        changed = true;
                                    }
                                } else if name == "List" && args.len() == 1 {
                                    if val_is_list.insert(*dst) {
                                        changed = true;
                                    }
                                    let ety = ty_to_wty(&args[0], &meta.aliases);
                                    if val_list_elem_ty.insert(*dst, ety) != Some(ety) {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    MirInst::AllocTuple { dst, elems } => {
                        let wtys: Vec<Wty> = elems
                            .iter()
                            .map(|e| mir_ty_to_wty(eff_val_ty(*e, MirType::Any, &inferred_val_ty)))
                            .collect();
                        if val_tuple_elem_tys.get(dst) != Some(&wtys) {
                            val_tuple_elem_tys.insert(*dst, wtys);
                            changed = true;
                        }
                    }
                    MirInst::TupleLoad { dst, target, index, .. } => {
                        if let Some(wtys) = val_tuple_elem_tys.get(target)
                            && let Some(&wty) = wtys.get(*index)
                        {
                            let mty = match wty {
                                Wty::F32 => MirType::Float32,
                                Wty::F64 => MirType::Float,
                                _ => MirType::Int,
                            };
                            if inferred_val_ty.insert(*dst, mty) != Some(mty) {
                                changed = true;
                            }
                        }
                    }
                    MirInst::AllocEnum { dst, enum_name, .. } => {
                        if val_enum_names.insert(*dst, enum_name.clone()).as_deref()
                            != Some(enum_name.as_str())
                        {
                            changed = true;
                        }
                    }
                    MirInst::EnumTagEq { dst, .. } => {
                        if inferred_val_ty.insert(*dst, MirType::Bool) != Some(MirType::Bool) {
                            changed = true;
                        }
                    }
                    MirInst::EnumFieldLoad { dst, ty, .. } => {
                        if *ty != MirType::Any
                            && inferred_val_ty.insert(*dst, *ty) != Some(*ty)
                        {
                            changed = true;
                        }
                    }
                    MirInst::AllocList { dst, elems } => {
                        if val_is_list.insert(*dst) {
                            changed = true;
                        }
                        if !val_list_elem_ty.contains_key(dst) {
                            let ety = elems
                                .first()
                                .map(|el| mir_ty_to_wty(eff_val_ty(*el, MirType::Any, &inferred_val_ty)))
                                .unwrap_or(Wty::I64);
                            val_list_elem_ty.insert(*dst, ety);
                            changed = true;
                        }
                    }
                    MirInst::LoadIndex { dst, target, .. } => {
                        if let Some(&ety) = val_list_elem_ty.get(target) {
                            let mty = match ety {
                                Wty::F32 => MirType::Float32,
                                Wty::F64 => MirType::Float,
                                _ => MirType::Int,
                            };
                            if inferred_val_ty.insert(*dst, mty) != Some(mty) {
                                changed = true;
                            }
                        }
                    }
                    MirInst::UnaryOp { dst, op, operand, ty } => {
                        let ot = eff_val_ty(*operand, *ty, &inferred_val_ty);
                        let res = if op == "Neg" && ot == MirType::Float32 {
                            MirType::Float32
                        } else if op == "Neg" && ot == MirType::Float {
                            MirType::Float
                        } else if op == "Not" {
                            MirType::Bool
                        } else {
                            MirType::Int
                        };
                        if inferred_val_ty.insert(*dst, res) != Some(res) {
                            changed = true;
                        }
                    }
                    MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                        let lt = eff_val_ty(*lhs, *ty, &inferred_val_ty);
                        let rt = eff_val_ty(*rhs, *ty, &inferred_val_ty);
                        let is_cmp = matches!(
                            op.as_str(),
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe"
                        );
                        let res = if op == "Concat" && (val_is_list.contains(lhs) || val_is_list.contains(rhs)) {
                            if val_is_list.insert(*dst) {
                                changed = true;
                            }
                            if let Some(&ety) = val_list_elem_ty.get(lhs).or_else(|| val_list_elem_ty.get(rhs))
                                && val_list_elem_ty.insert(*dst, ety) != Some(ety)
                            {
                                changed = true;
                            }
                            MirType::Int
                        } else if op == "Concat" || lt == MirType::Text || rt == MirType::Text {
                            if is_cmp { MirType::Bool } else { MirType::Text }
                        } else if is_cmp {
                            MirType::Bool
                        } else if lt == MirType::Float32 || rt == MirType::Float32 || *ty == MirType::Float32 {
                            MirType::Float32
                        } else if lt == MirType::Float || rt == MirType::Float || *ty == MirType::Float {
                            MirType::Float
                        } else {
                            MirType::Int
                        };
                        if inferred_val_ty.insert(*dst, res) != Some(res) {
                            changed = true;
                        }
                    }
                    MirInst::Call { dst, callee, args, ty } => {
                        let mty = match callee.as_str() {
                            "__mir_to_f32" | "int_to_f32" | "u64_to_f32" | "float_to_f32" => {
                                MirType::Float32
                            }
                            "__mir_to_float" | "int_to_float" | "f32_to_f64" | "f32_to_float"
                            | "u64_to_float" | "u64_to_f64" => MirType::Float,
                            "__mir_to_int" | "float_to_int" | "f32_to_int" | "__mir_to_uint"
                            | "float_to_u64" | "float_to_uint" | "len" | "text_eq"
                            | "__mir_assert" | "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                                MirType::Int
                            }
                            "str_concat" | "buf_finish" => MirType::Text,
                            "push" => {
                                if val_is_list.insert(*dst) {
                                    changed = true;
                                }
                                if let Some(a0) = args.first()
                                    && let Some(&ety) = val_list_elem_ty.get(a0)
                                    && val_list_elem_ty.insert(*dst, ety) != Some(ety)
                                {
                                    changed = true;
                                }
                                MirType::Int
                            }
                            _ => {
                                if let Some(csig) = meta.sigs.get(callee) {
                                    if let Some(rt) = &csig.ret_taut_ty {
                                        if let TypeExpr::Named { name, args: targs, .. } =
                                            resolve_alias_base(rt, &meta.aliases)
                                        {
                                            if targs.is_empty() && meta.records.contains_key(name) {
                                                if val_record_names.insert(*dst, name.clone()).as_deref()
                                                    != Some(name.as_str())
                                                {
                                                    changed = true;
                                                }
                                            } else if name == "List" && targs.len() == 1 {
                                                if val_is_list.insert(*dst) {
                                                    changed = true;
                                                }
                                                let ety = ty_to_wty(&targs[0], &meta.aliases);
                                                if val_list_elem_ty.insert(*dst, ety) != Some(ety) {
                                                    changed = true;
                                                }
                                            } else if matches!(name.as_str(), "Option" | "Result")
                                                || meta.variant_enum.values().any(|en| en == name)
                                            {
                                                if val_enum_names.insert(*dst, name.clone()).as_deref()
                                                    != Some(name.as_str())
                                                {
                                                    changed = true;
                                                }
                                            } else if name == "Text" {
                                                if inferred_val_ty.insert(*dst, MirType::Text)
                                                    != Some(MirType::Text)
                                                {
                                                    changed = true;
                                                }
                                            }
                                        }
                                    }
                                    match csig.ret {
                                        Wty::F32 => MirType::Float32,
                                        Wty::F64 => MirType::Float,
                                        _ => {
                                            if inferred_val_ty.get(dst) == Some(&MirType::Text) {
                                                MirType::Text
                                            } else {
                                                MirType::Int
                                            }
                                        }
                                    }
                                } else if *ty != MirType::Any {
                                    *ty
                                } else {
                                    MirType::Int
                                }
                            }
                        };
                        if inferred_val_ty.insert(*dst, mty) != Some(mty) {
                            changed = true;
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(rn) = val_record_names.get(val).cloned()
                            && local_record_names.insert(name.clone(), rn.clone()).as_deref()
                                != Some(rn.as_str())
                        {
                            changed = true;
                        }
                        if let Some(wtys) = val_tuple_elem_tys.get(val).cloned()
                            && local_tuple_elem_tys.get(name) != Some(&wtys)
                        {
                            local_tuple_elem_tys.insert(name.clone(), wtys);
                            changed = true;
                        }
                        if let Some(en) = val_enum_names.get(val).cloned()
                            && local_enum_names.insert(name.clone(), en.clone()).as_deref()
                                != Some(en.as_str())
                        {
                            changed = true;
                        }
                        if val_is_list.contains(val) {
                            if local_is_list.insert(name.clone()) {
                                changed = true;
                            }
                            if let Some(&ety) = val_list_elem_ty.get(val)
                                && local_list_elem_ty.insert(name.clone(), ety) != Some(ety)
                            {
                                changed = true;
                            }
                        }
                        let vt = eff_val_ty(*val, MirType::Any, &inferred_val_ty);
                        if vt != MirType::Any
                            && !local_scalar_tys.get(name).copied().is_some_and(|cur| {
                                cur == MirType::Float32 && vt == MirType::Float
                            })
                            && local_scalar_tys.insert(name.clone(), vt) != Some(vt)
                        {
                            changed = true;
                        }
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        if let Some(rn) = local_record_names.get(name).cloned()
                            && val_record_names.insert(*dst, rn.clone()).as_deref()
                                != Some(rn.as_str())
                        {
                            changed = true;
                        }
                        if let Some(wtys) = local_tuple_elem_tys.get(name).cloned()
                            && val_tuple_elem_tys.get(dst) != Some(&wtys)
                        {
                            val_tuple_elem_tys.insert(*dst, wtys);
                            changed = true;
                        }
                        if let Some(en) = local_enum_names.get(name).cloned()
                            && val_enum_names.insert(*dst, en.clone()).as_deref()
                                != Some(en.as_str())
                        {
                            changed = true;
                        }
                        if local_is_list.contains(name) {
                            if val_is_list.insert(*dst) {
                                changed = true;
                            }
                            if let Some(&ety) = local_list_elem_ty.get(name)
                                && val_list_elem_ty.insert(*dst, ety) != Some(ety)
                            {
                                changed = true;
                            }
                        }
                        let st = local_scalar_tys.get(name).copied().unwrap_or(*ty);
                        if st != MirType::Any
                            && inferred_val_ty.insert(*dst, st) != Some(st)
                        {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            let edge_targets: Vec<(u32, &[MirVal])> = match &bb.term {
                MirTerminator::Jump { target, args } => vec![(target.0, args.as_slice())],
                MirTerminator::Branch { then_bb, then_args, else_bb, else_args, .. } => vec![
                    (then_bb.0, then_args.as_slice()),
                    (else_bb.0, else_args.as_slice()),
                ],
                MirTerminator::Return(_) | MirTerminator::Unreachable => Vec::new(),
            };
            for (tgt_id, args) in edge_targets {
                if let Some(tbb) = mfn.blocks.iter().find(|b| b.id.0 == tgt_id) {
                    for (bp, arg) in tbb.params.iter().zip(args.iter()) {
                        if let Some(rn) = val_record_names.get(arg).cloned()
                            && val_record_names.insert(bp.val, rn.clone()).as_deref()
                                != Some(rn.as_str())
                        {
                            changed = true;
                        }
                        if let Some(wtys) = val_tuple_elem_tys.get(arg).cloned()
                            && val_tuple_elem_tys.get(&bp.val) != Some(&wtys)
                        {
                            val_tuple_elem_tys.insert(bp.val, wtys);
                            changed = true;
                        }
                        if let Some(en) = val_enum_names.get(arg).cloned()
                            && val_enum_names.insert(bp.val, en.clone()).as_deref()
                                != Some(en.as_str())
                        {
                            changed = true;
                        }
                        if val_is_list.contains(arg) {
                            if val_is_list.insert(bp.val) {
                                changed = true;
                            }
                            if let Some(&ety) = val_list_elem_ty.get(arg)
                                && val_list_elem_ty.insert(bp.val, ety) != Some(ety)
                            {
                                changed = true;
                            }
                        }
                        let aty = eff_val_ty(*arg, bp.ty, &inferred_val_ty);
                        if aty != MirType::Any {
                            let merged = match inferred_val_ty.get(&bp.val).copied() {
                                Some(cur) if cur != MirType::Any => cur.unify(aty),
                                _ => aty,
                            };
                            if inferred_val_ty.insert(bp.val, merged) != Some(merged) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
    }

    // Collect all local slots & address-backed specs
    let mut all_slots: BTreeSet<String> = mfn.local_types.keys().cloned().collect();
    let mut addr_specs: BTreeMap<String, (u8, bool, bool)> = BTreeMap::new();
    for p in &f.params {
        all_slots.insert(p.name.clone());
    }
    for &bi in &reachable {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::LoadLocal { name, .. } | MirInst::StoreLocal { name, .. } => {
                    all_slots.insert(name.clone());
                }
                MirInst::AddrOfLocal { name, width_bytes, signed, is_float, .. } => {
                    all_slots.insert(name.clone());
                    addr_specs.entry(name.clone()).or_insert((*width_bytes, *signed, *is_float));
                }
                MirInst::StoreIndex { target, .. } => {
                    all_slots.insert(target.clone());
                }
                _ => {}
            }
        }
    }
    for wbs in mfn.call_inout_writebacks.values() {
        for (_, slot_name) in wbs {
            all_slots.insert(slot_name.clone());
        }
    }

    // Collect SSA vals & dense block map
    let mut val_defs: BTreeMap<u32, Wty> = BTreeMap::new();
    let mut max_val_id: u32 = 0;
    let mut id_to_dense: BTreeMap<u32, usize> = BTreeMap::new();
    for (dense, &bi) in reachable.iter().enumerate() {
        let bb = &mfn.blocks[bi];
        id_to_dense.insert(bb.id.0, dense);
        for bp in &bb.params {
            max_val_id = max_val_id.max(bp.val.0);
            let wty = mir_ty_to_wty(eff_val_ty(bp.val, bp.ty, &inferred_val_ty));
            val_defs.insert(bp.val.0, wty);
        }
        for inst in &bb.insts {
            if let Some((dst, def_ty)) = crate::verify::inst_def(inst) {
                max_val_id = max_val_id.max(dst.0);
                let wty = mir_ty_to_wty(eff_val_ty(dst, def_ty, &inferred_val_ty));
                val_defs.insert(dst.0, wty);
            }
        }
    }

    out.push('{');
    out.push_str("\"name\":");
    push_json_str(out, &f.name);
    let _ = write!(
        out,
        ",\"export\":{},\"ret\":\"{}\",\"max_val_id\":{},\"params\":[",
        if do_export { "true" } else { "false" },
        sig.ret.as_str(),
        max_val_id
    );
    for (idx, p) in f.params.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("{\"name\":");
        push_json_str(out, &p.name);
        let _ = write!(
            out,
            ",\"wty\":\"{}\",\"is_inout\":{},\"val_wty\":\"{}\"}}",
            sig.params[idx].as_str(),
            if sig.param_is_inout[idx] { "true" } else { "false" },
            sig.param_val_wtys[idx].as_str()
        );
    }
    out.push_str("],\"slots\":[");
    let mut first_slot = true;
    for sname in &all_slots {
        if f.params.iter().any(|p| p.is_inout && &p.name == sname) {
            continue;
        }
        if !first_slot {
            out.push(',');
        }
        first_slot = false;
        let sty = local_scalar_tys
            .get(sname)
            .copied()
            .or_else(|| mfn.local_types.get(sname).copied())
            .unwrap_or(MirType::Int);
        let swty = mir_ty_to_wty(sty);
        out.push_str("{\"name\":");
        push_json_str(out, sname);
        if let Some(&(wb, signed, is_float)) = addr_specs.get(sname) {
            let _ = write!(
                out,
                ",\"wty\":\"{}\",\"addr_backed\":true,\"wb\":{},\"signed\":{},\"is_float\":{}}}",
                swty.as_str(),
                wb,
                if signed { "true" } else { "false" },
                if is_float { "true" } else { "false" }
            );
        } else {
            let _ = write!(out, ",\"wty\":\"{}\",\"addr_backed\":false}}", swty.as_str());
        }
    }
    out.push_str("],\"vals\":[");
    for (idx, (&vid, &wty)) in val_defs.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let _ = write!(out, "{{\"id\":{},\"wty\":\"{}\"}}", vid, wty.as_str());
    }
    out.push_str("],\"blocks\":[");
    for (dense, &bi) in reachable.iter().enumerate() {
        if dense > 0 {
            out.push(',');
        }
        let bb: &BasicBlock = &mfn.blocks[bi];
        out.push_str("{\"params\":[");
        for (pi, bp) in bb.params.iter().enumerate() {
            if pi > 0 {
                out.push(',');
            }
            let _ = write!(out, "{}", bp.val.0);
        }
        out.push_str("],\"insts\":[");
        let mut first_inst = true;
        for inst in &bb.insts {
            if matches!(inst, MirInst::RcMove { .. } | MirInst::DropLocal { .. }) {
                continue;
            }
            if !first_inst {
                out.push(',');
            }
            first_inst = false;
            match inst {
                MirInst::ConstInt { dst, val } => {
                    let _ = write!(out, "{{\"op\":\"const_int\",\"dst\":{},", dst.0);
                    emit_u64_lo_hi_fields(out, *val as u64);
                    out.push('}');
                }
                MirInst::ConstFloat { dst, val } => {
                    if val_defs.get(&dst.0) == Some(&Wty::F32) {
                        let bits = (*val as f32).to_bits();
                        let _ = write!(
                            out,
                            "{{\"op\":\"const_f32_bits\",\"dst\":{},\"bits\":{}}}",
                            dst.0, bits
                        );
                    } else {
                        let _ = write!(out, "{{\"op\":\"const_f64_bits\",\"dst\":{},", dst.0);
                        emit_u64_lo_hi_fields(out, val.to_bits());
                        out.push('}');
                    }
                }
                MirInst::ConstBool { dst, val } => {
                    let _ = write!(
                        out,
                        "{{\"op\":\"const_int\",\"dst\":{},\"val\":{}}}",
                        dst.0,
                        if *val { 1 } else { 0 }
                    );
                }
                MirInst::ConstText { dst, val } => {
                    let off = *meta
                        .string_offsets
                        .get(val)
                        .ok_or_else(|| format!("missing interned string {:?}", val))?;
                    let _ = write!(out, "{{\"op\":\"const_int\",\"dst\":{},\"val\":{}}}", dst.0, off);
                }
                MirInst::ConstUnit { dst } => {
                    let _ = write!(out, "{{\"op\":\"const_int\",\"dst\":{},\"val\":0}}", dst.0);
                }
                MirInst::Trap { .. } => {
                    out.push_str("{\"op\":\"trap\"}");
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    let _ = write!(out, "{{\"op\":\"load_local\",\"dst\":{},\"slot\":", dst.0);
                    push_json_str(out, name);
                    out.push('}');
                }
                MirInst::StoreLocal { name, val } => {
                    out.push_str("{\"op\":\"store_local\",\"slot\":");
                    push_json_str(out, name);
                    let _ = write!(out, ",\"val\":{}}}", val.0);
                }
                MirInst::AddrOfLocal { dst, name, .. } => {
                    let _ = write!(out, "{{\"op\":\"addr_of_local\",\"dst\":{},\"slot\":", dst.0);
                    push_json_str(out, name);
                    out.push('}');
                }
                MirInst::MemLoad { dst, ptr, width_bytes, signed, is_float, is_bool, .. } => {
                    let _ = write!(
                        out,
                        "{{\"op\":\"mem_load\",\"dst\":{},\"ptr\":{},\"wb\":{},\"signed\":{},\"is_float\":{},\"is_bool\":{}}}",
                        dst.0,
                        ptr.0,
                        width_bytes,
                        if *signed { "true" } else { "false" },
                        if *is_float { "true" } else { "false" },
                        if *is_bool { "true" } else { "false" }
                    );
                }
                MirInst::MemStore { ptr, val, width_bytes, is_float, .. } => {
                    let _ = write!(
                        out,
                        "{{\"op\":\"mem_store\",\"ptr\":{},\"val\":{},\"wb\":{},\"is_float\":{}}}",
                        ptr.0,
                        val.0,
                        width_bytes,
                        if *is_float { "true" } else { "false" }
                    );
                }
                MirInst::CastInt { dst, operand, bits, signed } => {
                    let _ = write!(
                        out,
                        "{{\"op\":\"cast_int\",\"dst\":{},\"src\":{},\"bits\":{},\"signed\":{}}}",
                        dst.0,
                        operand.0,
                        bits,
                        if *signed { "true" } else { "false" }
                    );
                }
                MirInst::UnaryOp { dst, op, operand, ty } => {
                    let ot = eff_val_ty(*operand, *ty, &inferred_val_ty);
                    let kind = match ot {
                        MirType::Float32 => "f32",
                        MirType::Float => "f64",
                        _ => "i64",
                    };
                    let (bits, signed) = mfn
                        .val_int_widths
                        .get(dst)
                        .copied()
                        .or_else(|| ty.int_spec())
                        .unwrap_or((64, true));
                    let no_ov = mfn.proved_no_overflow_vals.contains(dst);
                    let _ = write!(
                        out,
                        "{{\"op\":\"unary\",\"dst\":{},\"uop\":\"{}\",\"src\":{},\"kind\":\"{}\",\"bits\":{},\"signed\":{},\"no_ov\":{}}}",
                        dst.0,
                        op,
                        operand.0,
                        kind,
                        bits,
                        if signed { "true" } else { "false" },
                        if no_ov { "true" } else { "false" }
                    );
                }
                MirInst::BinOp { dst, op, lhs, rhs, ty, proved_no_overflow, .. } => {
                    let lt = eff_val_ty(*lhs, *ty, &inferred_val_ty);
                    let rt = eff_val_ty(*rhs, *ty, &inferred_val_ty);
                    if op == "Concat" && (val_is_list.contains(lhs) || val_is_list.contains(rhs)) {
                        let _ = write!(
                            out,
                            "{{\"op\":\"list_concat\",\"dst\":{},\"a\":{},\"b\":{}}}",
                            dst.0, lhs.0, rhs.0
                        );
                    } else {
                        let kind = if mfn.text_cmp_vals.contains(dst)
                            || lt == MirType::Text
                            || rt == MirType::Text
                            || op == "Concat"
                        {
                            "text"
                        } else if lt == MirType::Float32
                            || rt == MirType::Float32
                            || *ty == MirType::Float32
                        {
                            "f32"
                        } else if lt == MirType::Float
                            || rt == MirType::Float
                            || *ty == MirType::Float
                        {
                            "f64"
                        } else {
                            "i64"
                        };
                        let (bits, signed) = mfn
                            .val_int_widths
                            .get(dst)
                            .copied()
                            .or_else(|| mfn.val_int_widths.get(lhs).copied())
                            .or_else(|| ty.int_spec())
                            .unwrap_or((64, true));
                        let _ = write!(
                            out,
                            "{{\"op\":\"bin\",\"dst\":{},\"bop\":\"{}\",\"lhs\":{},\"rhs\":{},\"kind\":\"{}\",\"bits\":{},\"signed\":{},\"no_ov\":{}}}",
                            dst.0,
                            op,
                            lhs.0,
                            rhs.0,
                            kind,
                            bits,
                            if signed { "true" } else { "false" },
                            if *proved_no_overflow { "true" } else { "false" }
                        );
                    }
                }
                MirInst::AllocRecord { dst, record, fields, .. } => {
                    let rfs = meta
                        .records
                        .get(record)
                        .ok_or_else(|| format!("missing record `{}` in Wasm MIR", record))?;
                    let bytes = rfs.len().max(1) * 8;
                    let _ = write!(
                        out,
                        "{{\"op\":\"alloc_obj\",\"dst\":{},\"bytes\":{},\"fields\":[",
                        dst.0, bytes
                    );
                    for (fi, (fname, fval)) in fields.iter().enumerate() {
                        if fi > 0 {
                            out.push(',');
                        }
                        let (fidx, (_, fty)) = rfs
                            .iter()
                            .enumerate()
                            .find(|(_, (n, _))| n == fname)
                            .ok_or_else(|| format!("missing field `{}` on `{}`", fname, record))?;
                        let wty = ty_to_wty(fty, &meta.aliases);
                        let _ = write!(
                            out,
                            "{{\"off\":{},\"val\":{},\"wty\":\"{}\"}}",
                            fidx * 8,
                            fval.0,
                            wty.as_str()
                        );
                    }
                    out.push_str("]}");
                }
                MirInst::FieldLoad { dst, target, field, .. } => {
                    let rn = val_record_names
                        .get(target)
                        .ok_or_else(|| format!("Wasm MIR FieldLoad missing record type for `{}`", field))?;
                    let rfs = meta.records.get(rn).unwrap();
                    let (fidx, (_, fty)) = rfs
                        .iter()
                        .enumerate()
                        .find(|(_, (n, _))| n == field)
                        .ok_or_else(|| format!("missing field `{}` on `{}`", field, rn))?;
                    let wty = ty_to_wty(fty, &meta.aliases);
                    let _ = write!(
                        out,
                        "{{\"op\":\"obj_load\",\"dst\":{},\"ptr\":{},\"off\":{},\"wty\":\"{}\"}}",
                        dst.0,
                        target.0,
                        fidx * 8,
                        wty.as_str()
                    );
                }
                MirInst::FieldStore { dst, target, field, val } => {
                    let rn = val_record_names
                        .get(target)
                        .ok_or_else(|| format!("Wasm MIR FieldStore missing record type for `{}`", field))?;
                    let rfs = meta.records.get(rn).unwrap();
                    let fidx = rfs
                        .iter()
                        .position(|(n, _)| n == field)
                        .ok_or_else(|| format!("missing field `{}` on `{}`", field, rn))?;
                    let _ = write!(
                        out,
                        "{{\"op\":\"obj_clone_set\",\"dst\":{},\"ptr\":{},\"set_idx\":{},\"val\":{},\"wtys\":[",
                        dst.0, target.0, fidx, val.0
                    );
                    for (i, (_, fty)) in rfs.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        let _ = write!(out, "\"{}\"", ty_to_wty(fty, &meta.aliases).as_str());
                    }
                    out.push_str("]}");
                }
                MirInst::AllocTuple { dst, elems } => {
                    let bytes = elems.len().max(1) * 8;
                    let _ = write!(
                        out,
                        "{{\"op\":\"alloc_obj\",\"dst\":{},\"bytes\":{},\"fields\":[",
                        dst.0, bytes
                    );
                    for (i, el) in elems.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        let wty = val_defs.get(&el.0).copied().unwrap_or(Wty::I64);
                        let _ = write!(
                            out,
                            "{{\"off\":{},\"val\":{},\"wty\":\"{}\"}}",
                            i * 8,
                            el.0,
                            wty.as_str()
                        );
                    }
                    out.push_str("]}");
                }
                MirInst::TupleLoad { dst, target, index, .. } => {
                    let wty = val_tuple_elem_tys
                        .get(target)
                        .and_then(|v| v.get(*index).copied())
                        .unwrap_or(Wty::I64);
                    let _ = write!(
                        out,
                        "{{\"op\":\"obj_load\",\"dst\":{},\"ptr\":{},\"off\":{},\"wty\":\"{}\"}}",
                        dst.0,
                        target.0,
                        index * 8,
                        wty.as_str()
                    );
                }
                MirInst::AllocEnum { dst, enum_name, variant, fields } => {
                    let tag = resolve_enum_tag(meta, enum_name, variant)?;
                    let _ = write!(
                        out,
                        "{{\"op\":\"alloc_enum\",\"dst\":{},\"tag\":{},\"fields\":[",
                        dst.0, tag
                    );
                    for (i, fv) in fields.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        let wty = val_defs.get(&fv.0).copied().unwrap_or(Wty::I64);
                        let _ = write!(out, "{{\"val\":{},\"wty\":\"{}\"}}", fv.0, wty.as_str());
                    }
                    out.push_str("]}");
                }
                MirInst::EnumTagEq { dst, target, variant } => {
                    let en = val_enum_names
                        .get(target)
                        .map(|s| s.as_str())
                        .unwrap_or("");
                    let tag = resolve_enum_tag(meta, en, variant)?;
                    let _ = write!(
                        out,
                        "{{\"op\":\"enum_tag_eq\",\"dst\":{},\"ptr\":{},\"tag\":{}}}",
                        dst.0, target.0, tag
                    );
                }
                MirInst::EnumFieldLoad { dst, target, index, .. } => {
                    let wty = val_defs.get(&dst.0).copied().unwrap_or(Wty::I64);
                    let _ = write!(
                        out,
                        "{{\"op\":\"enum_field\",\"dst\":{},\"ptr\":{},\"index\":{},\"wty\":\"{}\"}}",
                        dst.0,
                        target.0,
                        index,
                        wty.as_str()
                    );
                }
                MirInst::AllocList { dst, elems } => {
                    let _ = write!(out, "{{\"op\":\"alloc_list\",\"dst\":{},\"elems\":[", dst.0);
                    for (i, el) in elems.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        let _ = write!(out, "{}", el.0);
                    }
                    out.push_str("]}");
                }
                MirInst::LoadIndex { dst, target, index, proved_in_bounds } => {
                    let ety = val_list_elem_ty.get(target).copied().unwrap_or(Wty::I64);
                    let _ = write!(
                        out,
                        "{{\"op\":\"list_get\",\"dst\":{},\"ptr\":{},\"idx\":{},\"elem_wty\":\"{}\",\"in_bounds\":{}}}",
                        dst.0,
                        target.0,
                        index.0,
                        ety.as_str(),
                        if *proved_in_bounds { "true" } else { "false" }
                    );
                }
                MirInst::StoreIndex { target, index, val, proved_in_bounds } => {
                    out.push_str("{\"op\":\"list_set\",\"slot\":");
                    push_json_str(out, target);
                    let _ = write!(
                        out,
                        ",\"idx\":{},\"val\":{},\"in_bounds\":{}}}",
                        index.0,
                        val.0,
                        if *proved_in_bounds { "true" } else { "false" }
                    );
                }
                MirInst::Call { dst, callee, args, .. } => {
                    if callee == "__mir_assert" && args.len() == 1 {
                        let _ = write!(out, "{{\"op\":\"assert\",\"dst\":{},\"cond\":{}}}", dst.0, args[0].0);
                    } else if callee == "len" && args.len() == 1 {
                        let _ = write!(out, "{{\"op\":\"len\",\"dst\":{},\"src\":{}}}", dst.0, args[0].0);
                    } else if callee == "push" && args.len() == 2 {
                        let _ = write!(
                            out,
                            "{{\"op\":\"push\",\"dst\":{},\"list\":{},\"val\":{}}}",
                            dst.0, args[0].0, args[1].0
                        );
                    } else if callee == "buf_new" && args.is_empty() {
                        let empty_off = *meta.string_offsets.get("").unwrap_or(&64);
                        let _ = write!(
                            out,
                            "{{\"op\":\"buf_new\",\"dst\":{},\"empty_off\":{}}}",
                            dst.0, empty_off
                        );
                    } else if callee == "buf_push_str" && args.len() == 2 {
                        let _ = write!(
                            out,
                            "{{\"op\":\"buf_push_str\",\"dst\":{},\"buf\":{},\"src\":{}}}",
                            dst.0, args[0].0, args[1].0
                        );
                    } else if callee == "buf_finish" && args.len() == 1 {
                        let _ = write!(out, "{{\"op\":\"buf_finish\",\"dst\":{},\"buf\":{}}}", dst.0, args[0].0);
                    } else if callee == "str_concat" && args.len() == 2 {
                        let _ = write!(
                            out,
                            "{{\"op\":\"str_concat\",\"dst\":{},\"a\":{},\"b\":{}}}",
                            dst.0, args[0].0, args[1].0
                        );
                    } else if callee == "text_eq" && args.len() == 2 {
                        let _ = write!(
                            out,
                            "{{\"op\":\"str_eq\",\"dst\":{},\"a\":{},\"b\":{}}}",
                            dst.0, args[0].0, args[1].0
                        );
                    } else if matches!(callee.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                        && args.len() == 2
                    {
                        let bop = match callee.as_str() {
                            "wrapping_add" => "Add",
                            "wrapping_sub" => "Sub",
                            _ => "Mul",
                        };
                        let (bits, signed) = mfn.val_int_widths.get(dst).copied().unwrap_or((64, true));
                        let _ = write!(
                            out,
                            "{{\"op\":\"wrap_arith\",\"dst\":{},\"bop\":\"{}\",\"lhs\":{},\"rhs\":{},\"bits\":{},\"signed\":{}}}",
                            dst.0,
                            bop,
                            args[0].0,
                            args[1].0,
                            bits,
                            if signed { "true" } else { "false" }
                        );
                    } else if matches!(
                        callee.as_str(),
                        "__mir_to_int"
                            | "float_to_int"
                            | "f32_to_int"
                            | "__mir_to_uint"
                            | "float_to_u64"
                            | "float_to_uint"
                            | "__mir_to_float"
                            | "int_to_float"
                            | "f32_to_f64"
                            | "f32_to_float"
                            | "u64_to_float"
                            | "u64_to_f64"
                            | "__mir_to_f32"
                            | "int_to_f32"
                            | "float_to_f32"
                            | "u64_to_f32"
                    ) && args.len() == 1
                    {
                        let (to_ty, src_u, dst_u) = match callee.as_str() {
                            "__mir_to_int" | "float_to_int" | "f32_to_int" => ("i64", false, false),
                            "__mir_to_uint" | "float_to_u64" | "float_to_uint" => {
                                ("i64", false, true)
                            }
                            "__mir_to_f32" | "int_to_f32" | "float_to_f32" => ("f32", false, false),
                            "u64_to_f32" => ("f32", true, false),
                            "u64_to_float" | "u64_to_f64" => ("f64", true, false),
                            _ => ("f64", false, false),
                        };
                        let _ = write!(
                            out,
                            "{{\"op\":\"conv\",\"dst\":{},\"src\":{},\"to\":\"{}\",\"src_unsigned\":{},\"dst_unsigned\":{}}}",
                            dst.0,
                            args[0].0,
                            to_ty,
                            if src_u { "true" } else { "false" },
                            if dst_u { "true" } else { "false" }
                        );
                    } else {
                        let csig = meta.sigs.get(callee).ok_or_else(|| {
                            format!("unsupported callee `{}` in Wasm MIR export", callee)
                        })?;
                        let wbs = mfn.call_inout_writebacks.get(dst);
                        let _ = write!(out, "{{\"op\":\"call\",\"dst\":{},\"callee\":", dst.0);
                        push_json_str(out, callee);
                        out.push_str(",\"args\":[");
                        for (ai, a) in args.iter().enumerate() {
                            if ai > 0 {
                                out.push(',');
                            }
                            let is_io = csig.param_is_inout.get(ai).copied().unwrap_or(false);
                            if is_io {
                                let slot_name = wbs
                                    .and_then(|list| list.iter().find(|(i, _)| *i == ai))
                                    .map(|(_, s)| s.as_str())
                                    .unwrap_or("");
                                let val_wty = csig.param_val_wtys.get(ai).copied().unwrap_or(Wty::I64);
                                let _ = write!(
                                    out,
                                    "{{\"val\":{},\"is_inout\":true,\"slot\":",
                                    a.0
                                );
                                push_json_str(out, slot_name);
                                let _ = write!(out, ",\"wty\":\"{}\"}}", val_wty.as_str());
                            } else {
                                let pty = csig.params.get(ai).copied().unwrap_or(Wty::I64);
                                let _ = write!(
                                    out,
                                    "{{\"val\":{},\"is_inout\":false,\"wty\":\"{}\"}}",
                                    a.0,
                                    pty.as_str()
                                );
                            }
                        }
                        out.push_str("]}");
                    }
                }
                MirInst::MethodCall { dst, receiver, method, args, .. } => {
                    if method == "len" && args.is_empty() {
                        let _ = write!(out, "{{\"op\":\"len\",\"dst\":{},\"src\":{}}}", dst.0, receiver.0);
                    } else if method == "push" && args.len() == 1 {
                        let _ = write!(
                            out,
                            "{{\"op\":\"push\",\"dst\":{},\"list\":{},\"val\":{}}}",
                            dst.0, receiver.0, args[0].0
                        );
                    } else if matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                        && args.len() == 1
                    {
                        let bop = match method.as_str() {
                            "wrapping_add" => "Add",
                            "wrapping_sub" => "Sub",
                            _ => "Mul",
                        };
                        let (bits, signed) = mfn.val_int_widths.get(dst).copied().unwrap_or((64, true));
                        let _ = write!(
                            out,
                            "{{\"op\":\"wrap_arith\",\"dst\":{},\"bop\":\"{}\",\"lhs\":{},\"rhs\":{},\"bits\":{},\"signed\":{}}}",
                            dst.0,
                            bop,
                            receiver.0,
                            args[0].0,
                            bits,
                            if signed { "true" } else { "false" }
                        );
                    } else {
                        return Err(format!("unsupported MIR method call `.{}` in Wasm export", method));
                    }
                }
                other => {
                    return Err(format!("unsupported MIR instruction in Wasm export: {:?}", other));
                }
            }
        }
        out.push_str("],\"term\":");
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                let dt = *id_to_dense
                    .get(&target.0)
                    .ok_or_else(|| format!("missing jump target bb{}", target.0))?;
                let _ = write!(out, "{{\"op\":\"jump\",\"target\":{},\"args\":[", dt);
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, "{}", a.0);
                }
                out.push_str("]}");
            }
            MirTerminator::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                let dt = *id_to_dense
                    .get(&then_bb.0)
                    .ok_or_else(|| format!("missing then target bb{}", then_bb.0))?;
                let de = *id_to_dense
                    .get(&else_bb.0)
                    .ok_or_else(|| format!("missing else target bb{}", else_bb.0))?;
                let _ = write!(
                    out,
                    "{{\"op\":\"branch\",\"cond\":{},\"then_bb\":{},\"then_args\":[",
                    cond.0, dt
                );
                for (i, a) in then_args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, "{}", a.0);
                }
                let _ = write!(out, "],\"else_bb\":{},\"else_args\":[", de);
                for (i, a) in else_args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, "{}", a.0);
                }
                out.push_str("]}");
            }
            MirTerminator::Return(opt_v) => {
                if let Some(v) = opt_v {
                    let _ = write!(out, "{{\"op\":\"return\",\"val\":{}}}", v.0);
                } else {
                    out.push_str("{\"op\":\"return\"}");
                }
            }
            MirTerminator::Unreachable => {
                out.push_str("{\"op\":\"unreachable\"}");
            }
        }
        out.push('}');
    }
    out.push_str("]}");
    Ok(())
}

/// Serializes a prepared `(Program, MirProgram)` into `mir_version = 1` JSON consumed by
/// `packages/taut-wasm/main.taut` (`emit-mir`). Returns `(json, lowered_fn_names)`.
pub fn export_mir_program_to_wasm_json(
    program: &Program,
    mir_prog: &MirProgram,
) -> Result<(String, Vec<String>), String> {
    let mut aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut records: BTreeMap<String, Vec<(String, TypeExpr)>> = BTreeMap::new();
    let mut enum_tags: BTreeMap<String, i64> = BTreeMap::new();
    let mut variant_enum: BTreeMap<String, String> = BTreeMap::new();

    for (k, tag, en) in [
        ("None", 0i64, "Option"),
        ("Option.None", 0, "Option"),
        ("Some", 1, "Option"),
        ("Option.Some", 1, "Option"),
        ("Ok", 0, "Result"),
        ("Result.Ok", 0, "Result"),
        ("Err", 1, "Result"),
        ("Result.Err", 1, "Result"),
    ] {
        enum_tags.insert(k.into(), tag);
        variant_enum.insert(k.into(), en.into());
    }

    let mut variant_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.base.clone());
            }
            Item::Record(r) if r.type_params.is_empty() => {
                let fs: Vec<(String, TypeExpr)> = r
                    .fields
                    .iter()
                    .filter(|f| !f.is_ghost)
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect();
                records.insert(r.name.clone(), fs);
            }
            Item::Enum(e) if e.type_params.is_empty() => {
                for v in &e.variants {
                    *variant_name_counts.entry(v.name.clone()).or_default() += 1;
                }
            }
            _ => {}
        }
    }
    for item in &program.items {
        if let Item::Enum(e) = item
            && e.type_params.is_empty()
        {
            for (tag_idx, v) in e.variants.iter().enumerate() {
                let qual = format!("{}.{}", e.name, v.name);
                enum_tags.insert(qual.clone(), tag_idx as i64);
                variant_enum.insert(qual, e.name.clone());
                if variant_name_counts.get(&v.name).copied().unwrap_or(0) == 1
                    && !matches!(v.name.as_str(), "None" | "Some" | "Ok" | "Err")
                {
                    enum_tags.insert(v.name.clone(), tag_idx as i64);
                    variant_enum.insert(v.name.clone(), e.name.clone());
                }
            }
        }
    }

    let mir_by_name: BTreeMap<&str, &MirFunction> =
        mir_prog.functions.iter().map(|m| (m.name.as_str(), m)).collect();

    let mut fns: Vec<&FnDecl> = Vec::new();
    let mut seen_names: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::Fn(f) = item
            && !f.is_ghost
            && !f.is_evolution_lens_fn()
            && !f.is_async
            && !f.is_test
            && f.type_params.is_empty()
            && mir_by_name.contains_key(f.name.as_str())
            && seen_names.insert(f.name.clone())
        {
            fns.push(f);
        }
    }
    if fns.is_empty() {
        return Err("no compilable functions found for wasm32 target".into());
    }

    // Intern all MirInst::ConstText string literals into linear memory (base offset 64, 8B aligned)
    let mut string_offsets: BTreeMap<String, u32> = BTreeMap::new();
    let mut data_bytes: Vec<u8> = Vec::new();
    let data_base: u32 = 64;
    intern_string("", data_base, &mut string_offsets, &mut data_bytes);
    for f in &fns {
        if let Some(mfn) = mir_by_name.get(f.name.as_str()) {
            for bb in &mfn.blocks {
                for inst in &bb.insts {
                    if let MirInst::ConstText { val, .. } = inst {
                        intern_string(val, data_base, &mut string_offsets, &mut data_bytes);
                    }
                }
            }
        }
    }
    let data_end = data_base + data_bytes.len() as u32;
    let heap_start = ((data_end.max(1024)) + 7) & !7;

    let mut sigs: BTreeMap<String, FnSigMeta> = BTreeMap::new();
    for f in &fns {
        let params: Vec<Wty> = f
            .params
            .iter()
            .map(|p| if p.is_inout { Wty::I64 } else { ty_to_wty(&p.ty, &aliases) })
            .collect();
        let param_is_inout: Vec<bool> = f.params.iter().map(|p| p.is_inout).collect();
        let param_val_wtys: Vec<Wty> = f.params.iter().map(|p| ty_to_wty(&p.ty, &aliases)).collect();
        let ret = f
            .ret_ty
            .as_ref()
            .map(|t| ty_to_wty(t, &aliases))
            .unwrap_or(Wty::Void);
        sigs.insert(
            f.name.clone(),
            FnSigMeta {
                params,
                param_is_inout,
                param_val_wtys,
                ret,
                ret_taut_ty: f.ret_ty.clone(),
            },
        );
    }

    let meta = ModuleMeta {
        aliases,
        records,
        enum_tags,
        variant_enum,
        string_offsets,
        sigs,
    };

    let mut out = String::with_capacity(4096);
    let _ = write!(out, "{{\"mir_version\":1,\"heap_start\":{},\"strings\":[", heap_start);
    if !data_bytes.is_empty() {
        let _ = write!(out, "{{\"offset\":{},\"hex\":\"", data_base);
        for &b in &data_bytes {
            let _ = write!(out, "{:02x}", b);
        }
        out.push_str("\"}");
    }
    out.push_str("],\"functions\":[");
    let mut exported_names: BTreeSet<String> = BTreeSet::new();
    let mut lowered_names: Vec<String> = Vec::new();
    for (idx, f) in fns.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let mfn = mir_by_name[f.name.as_str()];
        let do_export = (f.is_pub || f.name == "main") && exported_names.insert(f.name.clone());
        emit_fn_json(&mut out, f, mfn, &meta, do_export)?;
        lowered_names.push(f.name.clone());
    }
    out.push_str("]}");
    Ok((out, lowered_names))
}
