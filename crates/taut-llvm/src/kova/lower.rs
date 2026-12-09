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
}

impl Default for KirEmitOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            checked_overflow: true,
            rename_main_for_c_entry: false,
            root_fns: None,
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
    pub emitted_fns: Vec<String>,
    pub extern_fns: Vec<String>,
    pub nsw_ops: usize,
    pub ovf_ops: usize,
    pub tailcalls: usize,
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

#[derive(Debug, Clone)]
struct FnSig {
    kir_name: String,
    params: Vec<KirScalar>,
    inout_indices: BTreeSet<usize>,
    ret: KirRet,
}

#[derive(Debug, Default)]
struct LayoutTables {
    /// Field name -> deterministic 8-byte slot index (across all observed records).
    field_index: BTreeMap<String, usize>,
    /// Variant name -> deterministic integer tag (0, 1, 2, ...).
    variant_tag: BTreeMap<String, i64>,
}

impl LayoutTables {
    fn collect(funcs: &[&MirFunction]) -> Self {
        let mut tables = Self::default();
        let mut rec_fields: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for f in funcs {
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocRecord { record, fields, .. } => {
                            let entry = rec_fields.entry(record.clone()).or_default();
                            for (fname, _) in fields {
                                if !entry.contains(fname) {
                                    entry.push(fname.clone());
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
        // Assign deterministic slot indices per field name (within each record, starting from 0).
        for fields in rec_fields.values() {
            for (idx, fname) in fields.iter().enumerate() {
                tables.field_index.entry(fname.clone()).or_insert(idx);
            }
        }
        tables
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
        for bb in &mf.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::Call { callee, .. } => {
                        if fn_map.contains_key(callee.as_str()) && visited.insert(callee.as_str()) {
                            queue.push_back(callee.as_str());
                        }
                    }
                    MirInst::MethodCall { method, .. } => {
                        if fn_map.contains_key(method.as_str()) && visited.insert(method.as_str()) {
                            queue.push_back(method.as_str());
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

/// Infer concrete `KirScalar` for every `MirVal` and local variable slot in `f`.
fn infer_func_types(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
) -> (BTreeMap<MirVal, KirScalar>, BTreeMap<String, KirScalar>) {
    let mut local_tys: BTreeMap<String, KirScalar> = BTreeMap::new();
    for ((pname, _), pty) in f.params.iter().zip(f.param_types.iter()) {
        local_tys.insert(pname.clone(), mir_ty_to_kir_scalar(*pty));
    }
    for (lname, lty) in &f.local_types {
        if *lty != MirType::Any {
            local_tys.entry(lname.clone()).or_insert(mir_ty_to_kir_scalar(*lty));
        }
    }

    let mut val_tys: BTreeMap<MirVal, KirScalar> = BTreeMap::new();
    for (v, ty) in &f.val_types {
        if *ty != MirType::Any {
            val_tys.insert(*v, mir_ty_to_kir_scalar(*ty));
        }
    }

    for _ in 0..4 {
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
                    MirInst::ConstText { dst, .. }
                    | MirInst::AllocRecord { dst, .. }
                    | MirInst::AllocTuple { dst, .. }
                    | MirInst::AllocEnum { dst, .. }
                    | MirInst::FieldStore { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                    }
                    MirInst::CastInt { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::FieldLoad { dst, target, ty, .. }
                    | MirInst::TupleLoad { dst, target, ty, .. }
                    | MirInst::EnumFieldLoad { dst, target, ty, .. } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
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
                        // Backward operand inference when `EnumFieldLoad`/`FieldLoad`/`TupleLoad` had `MirType::Any`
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
                    MirInst::StoreLocal { name, val } => {
                        if let Some(&vt) = val_tys.get(val) {
                            local_tys.entry(name.clone()).or_insert(vt);
                        } else if let Some(&lt) = local_tys.get(name) {
                            val_tys.entry(*val).or_insert(lt);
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
                    }
                    MirInst::Call { dst, callee, ty, .. } => {
                        if let Some(sig) = sigs.get(callee) {
                            let kt = match sig.ret {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if matches!(callee.as_str(), "__mir_to_float" | "int_to_float") {
                            val_tys.insert(*dst, KirScalar::F64);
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
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "__mir_to_int"
                                | "float_to_int"
                                | "len"
                        ) {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    _ => {}
                }
            }
            // Propagate argument types to target block parameters
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                        for (a, p) in args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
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
                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == *then_bb) {
                        for (a, p) in then_args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            }
                        }
                    }
                    if let Some(ebb) = f.blocks.iter().find(|b| b.id == *else_bb) {
                        for (a, p) in else_args.iter().zip(ebb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            }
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

    (val_tys, local_tys)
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

fn blk_label(id: BlockId) -> String {
    format!("bb{}", id.0)
}

pub fn emit_kir_from_mir(
    mir: &MirProgram,
    opts: &KirEmitOptions,
) -> Result<KirModuleOutput, String> {
    let funcs = select_reachable_functions(mir, opts.root_fns.as_deref());
    if funcs.is_empty() {
        return Err("Kova backend: no reachable MIR functions to emit".to_string());
    }

    let mut layouts = LayoutTables::collect(&funcs);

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
        sigs.insert(
            f.name.clone(),
            FnSig {
                kir_name,
                params,
                inout_indices,
                ret,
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

    for f in &funcs {
        let sig = sigs[&f.name].clone();
        let (val_tys, local_tys) = infer_func_types(f, &sigs);
        let reachable = reachable_block_ids(f);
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

        // Pre-allocate entry-block stack slots for POD aggregate allocations (prevents loop stack growth!)
        let mut agg_slots: BTreeMap<MirVal, String> = BTreeMap::new();
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            for inst in &bb.insts {
                let slot_bytes = match inst {
                    MirInst::AllocTuple { dst, elems } => Some((*dst, elems.len().max(1) * 8)),
                    MirInst::AllocRecord { dst, fields, .. } => {
                        let max_slot = fields
                            .iter()
                            .map(|(fname, _)| layouts.field_slot(fname) + 1)
                            .max()
                            .unwrap_or(1);
                        Some((*dst, max_slot * 8))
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

        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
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
                        let arg_s: Vec<String> = args.iter().map(|a| reg_name(*a)).collect();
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
                        let sym = if let Some(existing) = str_blob_cache.get(val) {
                            existing.clone()
                        } else {
                            let name = format!("str_{}", data_blobs.len());
                            let raw = val.as_bytes();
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
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            lty.kir_name(),
                            sreg,
                            lty.align()
                        );
                    }
                    MirInst::StoreLocal { name, val } => {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let _ = writeln!(
                            body_out,
                            "    store {}, {}, align {}",
                            sreg,
                            reg_name(*val),
                            lty.align()
                        );
                    }
                    MirInst::AllocTuple { dst, elems } => {
                        let sname = agg_slots[dst].clone();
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
                        let off = next_tmp("toff");
                        let ptr = next_tmp("tptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, index * 8);
                        let _ = writeln!(
                            body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            ptr,
                            reg_name(*target),
                            off
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                    }
                    MirInst::AllocRecord { dst, fields, .. } => {
                        let sname = agg_slots[dst].clone();
                        for (fname, fv) in fields {
                            let slot = layouts.field_slot(fname);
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
                        let slot = layouts.field_slot(field);
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let off = next_tmp("foff");
                        let ptr = next_tmp("fptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(
                            body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            ptr,
                            reg_name(*target),
                            off
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                    }
                    MirInst::FieldStore { dst, target, field, val } => {
                        let slot = layouts.field_slot(field);
                        let vty = val_tys.get(val).copied().unwrap_or(KirScalar::I64);
                        let off = next_tmp("foff");
                        let ptr = next_tmp("fptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(
                            body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            ptr,
                            reg_name(*target),
                            off
                        );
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
                            reg_name(*target)
                        );
                    }
                    MirInst::AllocEnum { dst, variant, fields, .. } => {
                        let sname = agg_slots[dst].clone();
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
                    MirInst::EnumTagEq { dst, target, variant } => {
                        let tag = layouts.tag_for(variant);
                        let loaded = next_tmp("ltag");
                        let want = next_tmp("wtag");
                        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", loaded, reg_name(*target));
                        let _ = writeln!(body_out, "    {} = const.i64 {}", want, tag);
                        let _ = writeln!(
                            body_out,
                            "    {} = icmp.eq.i1 {}, {}",
                            reg_name(*dst),
                            loaded,
                            want
                        );
                    }
                    MirInst::EnumFieldLoad { dst, target, index, .. } => {
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let off = next_tmp("eoff");
                        let ptr = next_tmp("eptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, (index + 1) * 8);
                        let _ = writeln!(
                            body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            ptr,
                            reg_name(*target),
                            off
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                    }
                    MirInst::UnaryOp { dst, op, operand, .. } => match op.as_str() {
                        "Neg" => {
                            let is_fp = val_tys.get(dst) == Some(&KirScalar::F64)
                                || val_tys.get(operand) == Some(&KirScalar::F64);
                            if is_fp {
                                let _ = writeln!(
                                    body_out,
                                    "    {} = fneg.f64 {}",
                                    reg_name(*dst),
                                    reg_name(*operand)
                                );
                            } else {
                                let use_nsw = !opts.checked_overflow
                                    || f.proved_no_overflow_vals.contains(dst);
                                if use_nsw {
                                    nsw_ops += 1;
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = neg.nsw.i64 {}",
                                        reg_name(*dst),
                                        reg_name(*operand)
                                    );
                                } else {
                                    ovf_ops += 1;
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = neg.ovf.i64 {}",
                                        reg_name(*dst),
                                        reg_name(*operand)
                                    );
                                }
                            }
                        }
                        "Not" => {
                            let one = next_tmp("one");
                            let _ = writeln!(body_out, "    {} = const.i1 1", one);
                            let _ = writeln!(
                                body_out,
                                "    {} = xor.i1 {}, {}",
                                reg_name(*dst),
                                reg_name(*operand),
                                one
                            );
                        }
                        "BitNot" => {
                            let m1 = next_tmp("m1");
                            let _ = writeln!(body_out, "    {} = const.i64 -1", m1);
                            let _ = writeln!(
                                body_out,
                                "    {} = xor.i64 {}, {}",
                                reg_name(*dst),
                                reg_name(*operand),
                                m1
                            );
                        }
                        other => {
                            return Err(format!(
                                "Kova backend: unsupported unary op `{}` in `{}`",
                                other, f.name
                            ));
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
                        let is_fp = val_tys.get(lhs) == Some(&KirScalar::F64)
                            || val_tys.get(rhs) == Some(&KirScalar::F64);
                        let use_nsw = !opts.checked_overflow || *proved_no_overflow;
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" if is_fp => {
                                let mnem = match op.as_str() {
                                    "Add" => "fadd",
                                    "Sub" => "fsub",
                                    _ => "fmul",
                                };
                                let _ = writeln!(
                                    body_out,
                                    "    {} = {}.f64 {}, {}",
                                    dreg, mnem, lreg, rreg
                                );
                            }
                            "Div" if is_fp => {
                                let _ = writeln!(body_out, "    {} = fdiv.f64 {}, {}", dreg, lreg, rreg);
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
                                let _ = writeln!(
                                    body_out,
                                    "    {} = fcmp.{}.i1 {}, {}",
                                    dreg, pred, lreg, rreg
                                );
                            }
                            "Add" | "Sub" | "Mul" => {
                                let mnem = match op.as_str() {
                                    "Add" => "add",
                                    "Sub" => "sub",
                                    _ => "mul",
                                };
                                let flag = if use_nsw {
                                    nsw_ops += 1;
                                    "nsw"
                                } else {
                                    ovf_ops += 1;
                                    "ovf"
                                };
                                let _ = writeln!(
                                    body_out,
                                    "    {} = {}.{}.i64 {}, {}",
                                    dreg, mnem, flag, lreg, rreg
                                );
                            }
                            "Div" => {
                                let _ = writeln!(body_out, "    {} = sdiv.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "UDiv" => {
                                let _ = writeln!(body_out, "    {} = udiv.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "Mod" => {
                                let _ = writeln!(body_out, "    {} = srem.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "UMod" => {
                                let _ = writeln!(body_out, "    {} = urem.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "BitAnd" => {
                                let ty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = and.{} {}, {}", dreg, ty.kir_name(), lreg, rreg);
                            }
                            "BitOr" => {
                                let ty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = or.{} {}, {}", dreg, ty.kir_name(), lreg, rreg);
                            }
                            "BitXor" => {
                                let ty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = xor.{} {}, {}", dreg, ty.kir_name(), lreg, rreg);
                            }
                            "Shl" => {
                                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "Shr" => {
                                let _ = writeln!(body_out, "    {} = ashr.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "UShr" => {
                                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "And" => {
                                let _ = writeln!(body_out, "    {} = and.i1 {}, {}", dreg, lreg, rreg);
                            }
                            "Or" => {
                                let _ = writeln!(body_out, "    {} = or.i1 {}, {}", dreg, lreg, rreg);
                            }
                            "Implies" => {
                                let one = next_tmp("one");
                                let nl = next_tmp("notl");
                                let _ = writeln!(body_out, "    {} = const.i1 1", one);
                                let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", nl, lreg, one);
                                let _ = writeln!(body_out, "    {} = or.i1 {}, {}", dreg, nl, rreg);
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
                                let _ = writeln!(
                                    body_out,
                                    "    {} = icmp.{}.i1 {}, {}",
                                    dreg, pred, lreg, rreg
                                );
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
                        let oreg = reg_name(*operand);
                        let dreg = reg_name(*dst);
                        if val_tys.get(operand) == Some(&KirScalar::F64) {
                            let _ = writeln!(body_out, "    {} = fptosi.i64 {}", dreg, oreg);
                        } else {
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
                                    return Err(format!(
                                        "Kova backend: unsupported CastInt bit width {} in `{}`",
                                        other, f.name
                                    ));
                                }
                            }
                        }
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        if callee == "__mir_assert" && args.len() == 1 {
                            let sid = split_counter;
                            split_counter += 1;
                            let trap_lbl = format!("assert_trap_{}_{}", bb.id.0, sid);
                            let cont_lbl = format!("assert_ok_{}_{}", bb.id.0, sid);
                            let _ = writeln!(
                                body_out,
                                "    br {}, {}(), {}()",
                                reg_name(args[0]),
                                cont_lbl,
                                trap_lbl
                            );
                            let _ = writeln!(body_out, "{}():", trap_lbl);
                            let _ = writeln!(body_out, "    trap 1");
                            let _ = writeln!(body_out, "{}():", cont_lbl);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(
                            callee.as_str(),
                            "__print_text" | "__print_text_part"
                        ) && args.len() == 1
                        {
                            let ext_name = if callee == "__print_text_part" {
                                "kova_rt_print_str"
                            } else {
                                "kova_rt_println_str"
                            };
                            extern_decls.insert(
                                ext_name.to_string(),
                                format!("extern fn @{}(ptr<as0>, i64) -> () cc(c)", ext_name),
                            );
                            let slen = next_tmp("slen");
                            let off8 = next_tmp("off8");
                            let sptr = next_tmp("sptr");
                            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", slen, reg_name(args[0]));
                            let _ = writeln!(body_out, "    {} = const.i64 8", off8);
                            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, reg_name(args[0]), off8);
                            let _ = writeln!(body_out, "    call.void @{}({}, {})", ext_name, sptr, slen);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if callee == "__print_float" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_rt_println_f64".to_string(),
                                "extern fn @kova_rt_println_f64(f64) -> () cc(c)".to_string(),
                            );
                            let _ = writeln!(
                                body_out,
                                "    call.void @kova_rt_println_f64({})",
                                reg_name(args[0])
                            );
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(
                            callee.as_str(),
                            "__print_int" | "print" | "println" | "__print_int_part"
                        ) && args.len() == 1
                        {
                            let arg_ty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if arg_ty == KirScalar::Ptr {
                                extern_decls.insert(
                                    "kova_rt_println_str".to_string(),
                                    "extern fn @kova_rt_println_str(ptr<as0>, i64) -> () cc(c)".to_string(),
                                );
                                let slen = next_tmp("slen");
                                let off8 = next_tmp("off8");
                                let sptr = next_tmp("sptr");
                                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", slen, reg_name(args[0]));
                                let _ = writeln!(body_out, "    {} = const.i64 8", off8);
                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, reg_name(args[0]), off8);
                                let _ = writeln!(body_out, "    call.void @kova_rt_println_str({}, {})", sptr, slen);
                            } else if arg_ty == KirScalar::F64 {
                                extern_decls.insert(
                                    "kova_rt_println_f64".to_string(),
                                    "extern fn @kova_rt_println_f64(f64) -> () cc(c)".to_string(),
                                );
                                let _ = writeln!(body_out, "    call.void @kova_rt_println_f64({})", reg_name(args[0]));
                            } else {
                                let (ext_name, ext_sig) = match (callee.as_str(), arg_ty) {
                                    ("__print_int_part", _) => (
                                        "kova_rt_print_i64",
                                        "extern fn @kova_rt_print_i64(i64) -> () cc(c)",
                                    ),
                                    (_, KirScalar::I1) => (
                                        "kova_rt_println_bool",
                                        "extern fn @kova_rt_println_bool(i1) -> () cc(c)",
                                    ),
                                    _ => (
                                        "kova_rt_println_i64",
                                        "extern fn @kova_rt_println_i64(i64) -> () cc(c)",
                                    ),
                                };
                                extern_decls.insert(ext_name.to_string(), ext_sig.to_string());
                                let _ = writeln!(body_out, "    call.void @{}({})", ext_name, reg_name(args[0]));
                            }
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(callee.as_str(), "__print_bool" | "__print_bool_part")
                            && args.len() == 1
                        {
                            let (ext_name, ext_sig) = if callee == "__print_bool_part" {
                                ("kova_rt_print_bool", "extern fn @kova_rt_print_bool(i1) -> () cc(c)")
                            } else {
                                ("kova_rt_println_bool", "extern fn @kova_rt_println_bool(i1) -> () cc(c)")
                            };
                            extern_decls.insert(ext_name.to_string(), ext_sig.to_string());
                            let _ = writeln!(body_out, "    call.void @{}({})", ext_name, reg_name(args[0]));
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(
                            callee.as_str(),
                            "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                        ) && args.len() == 2
                        {
                            let op = match callee.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let _ = writeln!(
                                body_out,
                                "    {} = {}.wrap.i64 {}, {}",
                                reg_name(*dst),
                                op,
                                reg_name(args[0]),
                                reg_name(args[1])
                            );
                        } else if matches!(callee.as_str(), "__mir_to_float" | "int_to_float")
                            && args.len() == 1
                        {
                            let arg_ty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if arg_ty == KirScalar::F64 {
                                let _ = writeln!(body_out, "    {} = freeze.f64 {}", reg_name(*dst), reg_name(args[0]));
                            } else {
                                let _ = writeln!(body_out, "    {} = sitofp.f64 {}", reg_name(*dst), reg_name(args[0]));
                            }
                        } else if matches!(callee.as_str(), "__mir_to_int" | "float_to_int")
                            && args.len() == 1
                        {
                            let arg_ty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            match arg_ty {
                                KirScalar::I1 => {
                                    let _ = writeln!(body_out, "    {} = zext.i64 {}", reg_name(*dst), reg_name(args[0]));
                                }
                                KirScalar::F64 => {
                                    let _ = writeln!(body_out, "    {} = fptosi.i64 {}", reg_name(*dst), reg_name(args[0]));
                                }
                                _ => {
                                    let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), reg_name(args[0]));
                                }
                            }
                        } else if callee == "len" && args.len() == 1 {
                            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", reg_name(*dst), reg_name(args[0]));
                        } else if let Some(csig) = sigs.get(callee) {
                            let wb_map: BTreeMap<usize, String> = f
                                .call_inout_writebacks
                                .get(dst)
                                .map(|pairs| pairs.iter().cloned().collect())
                                .unwrap_or_default();
                            let mut arg_s = Vec::with_capacity(args.len());
                            for (ai, a) in args.iter().enumerate() {
                                if csig.inout_indices.contains(&ai) {
                                    let Some(slot_name) = wb_map.get(&ai) else {
                                        return Err(format!(
                                            "Kova backend: missing inout slot binding for arg #{} calling `{}` in `{}`",
                                            ai, callee, f.name
                                        ));
                                    };
                                    let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                        format!("Kova backend: unknown inout slot `{}` in `{}`", slot_name, f.name)
                                    })?;
                                    arg_s.push(sreg.clone());
                                } else {
                                    arg_s.push(reg_name(*a));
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
                                }
                            }
                        } else {
                            return Err(format!(
                                "Kova backend: unsupported callee `{}` in `{}`",
                                callee, f.name
                            ));
                        }
                    }
                    MirInst::RcMove { .. } => {}
                    MirInst::Unsupported { reason, .. } => {
                        return Err(format!(
                            "Kova backend: MIR contains unsupported construct in `{}`: {}",
                            f.name, reason
                        ));
                    }
                    other => {
                        return Err(format!(
                            "Kova KIR backend does not yet support heap/dynamic MIR instruction `{:?}` in `{}`",
                            std::mem::discriminant(other),
                            f.name
                        ));
                    }
                }
            }

            if !emitted_tail {
                match &bb.term {
                    MirTerminator::Jump { target, args } => {
                        let a: Vec<String> = args.iter().map(|v| reg_name(*v)).collect();
                        let _ = writeln!(body_out, "    jmp {}({})", blk_label(*target), a.join(", "));
                    }
                    MirTerminator::Branch {
                        cond,
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                    } => {
                        let ta: Vec<String> = then_args.iter().map(|v| reg_name(*v)).collect();
                        let ea: Vec<String> = else_args.iter().map(|v| reg_name(*v)).collect();
                        let _ = writeln!(
                            body_out,
                            "    br {}, {}({}), {}({})",
                            reg_name(*cond),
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
                        KirRet::Scalar(_) => {
                            if let Some(rv) = opt_val {
                                let _ = writeln!(body_out, "    ret {}", reg_name(*rv));
                            } else {
                                // Unreachable fallthrough after exhaustive `match` in non-void fn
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
        emitted_fns,
        extern_fns,
        nsw_ops,
        ovf_ops,
        tailcalls,
    })
}
