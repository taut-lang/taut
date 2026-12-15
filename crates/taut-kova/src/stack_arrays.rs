//! Fixed-Size Stack Array `[T; N]` Lowering & Record-COW Metadata Helpers.
//! Split from `containers.rs` (`H15`) for clean modularity.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BlockId, MirFunction, MirInst, MirVal};

use super::analysis::emit_copy_words;
use super::drop_ir::{CHAN_DROP_KEY_PREFIX, LIST_DROP_KEY_PREFIX, RecordDropGraph};
use super::ssa_opt::{BlockChainPlan, ChainStep, visit_inst_uses, visit_term_uses};
use super::types::*;

/// Element layout for a non-escaping value-semantics fixed-size stack array `[T; N]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StackArraySpec {
    pub(crate) len: usize,
    pub(crate) elem_bytes: usize,
    pub(crate) shift: usize,
    pub(crate) kir_scalar: KirScalar,
    pub(crate) signed: bool,
}

impl StackArraySpec {
    pub(crate) fn from_elem_ty(elem_ty: &str, len: usize) -> Option<Self> {
        if len == 0 || len > 8192 {
            return None;
        }
        let short = elem_ty.rsplit('.').next().unwrap_or(elem_ty);
        let spec = match short {
            "Int8" => Self { len, elem_bytes: 1, shift: 0, kir_scalar: KirScalar::I64, signed: true },
            "UInt8" | "Byte" => Self { len, elem_bytes: 1, shift: 0, kir_scalar: KirScalar::I64, signed: false },
            "Bool" => Self { len, elem_bytes: 1, shift: 0, kir_scalar: KirScalar::I1, signed: false },
            "Int16" => Self { len, elem_bytes: 2, shift: 1, kir_scalar: KirScalar::I64, signed: true },
            "UInt16" => Self { len, elem_bytes: 2, shift: 1, kir_scalar: KirScalar::I64, signed: false },
            "Int32" => Self { len, elem_bytes: 4, shift: 2, kir_scalar: KirScalar::I64, signed: true },
            "UInt32" => Self { len, elem_bytes: 4, shift: 2, kir_scalar: KirScalar::I64, signed: false },
            "Int" | "Int64" | "ISize" | "UInt64" | "USize" => {
                Self { len, elem_bytes: 8, shift: 3, kir_scalar: KirScalar::I64, signed: true }
            }
            "Float" | "Float64" => {
                Self { len, elem_bytes: 8, shift: 3, kir_scalar: KirScalar::F64, signed: false }
            }
            _ => return None,
        };
        if spec.aligned_bytes() > 8192 {
            return None;
        }
        Some(spec)
    }

    pub(crate) fn aligned_bytes(self) -> usize {
        ((self.len * self.elem_bytes) + 7) & !7
    }

    pub(crate) fn narrow_kir_ty(self) -> Option<&'static str> {
        match self.elem_bytes {
            1 => Some("i8"),
            2 => Some("i16"),
            4 => Some("i32"),
            _ => None,
        }
    }
}

/// Per-function plan promoting eligible non-escaping `[T; N]` locals to zero-heap `stack_slot.noescape`.
#[derive(Debug, Default)]
pub(crate) struct StackArrayPlan {
    pub(crate) locals: BTreeMap<String, StackArraySpec>,
    pub(crate) val_to_local: BTreeMap<MirVal, String>,
    pub(crate) init_allocs: BTreeMap<MirVal, (String, StackArraySpec)>,
    pub(crate) init_fills: BTreeMap<MirVal, (String, StackArraySpec)>,
}

/// Sound fixed-point analysis finding local `[T; N]` variables that can live directly in a
/// contiguous `stack_slot` (with `.noescape` omitted when address-taken via `Ptr.of`/`MutPtr.of`)
/// with zero Perceus heap allocation and exact value semantics.
pub(crate) fn compute_stack_arrays(
    f: &MirFunction,
    chain_plan: &BlockChainPlan,
    _escaping_locals: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> StackArrayPlan {
    let mut fn_arrs: BTreeMap<String, (String, usize)> = meta
        .and_then(|m| m.local_fixed_arrays.get(&f.name))
        .cloned()
        .unwrap_or_default();
    for (lname, arr_meta) in &f.local_stack_arrays {
        fn_arrs
            .entry(lname.clone())
            .or_insert_with(|| (arr_meta.elem_ty_name.clone(), arr_meta.len));
    }
    if fn_arrs.is_empty() {
        return StackArrayPlan::default();
    }
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut diamond_locals: BTreeSet<&str> = BTreeSet::new();
    for ch in &chain_plan.chains {
        for step in &ch.steps {
            if let ChainStep::SelectDiamond { live_written, .. } = step {
                for ln in live_written {
                    diamond_locals.insert(ln.as_str());
                }
            }
        }
    }
    let mut eligible: BTreeMap<String, StackArraySpec> = BTreeMap::new();
    for (lname, (elem_ty, len)) in &fn_arrs {
        if param_names.contains(lname.as_str()) || diamond_locals.contains(lname.as_str()) {
            continue;
        }
        if let Some(spec) = StackArraySpec::from_elem_ty(elem_ty, *len) {
            eligible.insert(lname.clone(), spec);
        }
    }
    if eligible.is_empty() {
        return StackArrayPlan::default();
    }

    let mut const_ints: BTreeMap<MirVal, i64> = BTreeMap::new();
    let mut val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut alloc_lens: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut fill_lens: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            visit_inst_uses(inst, &mut |v| {
                *val_uses.entry(v).or_insert(0) += 1;
            });
            match inst {
                MirInst::ConstInt { dst, val } => {
                    const_ints.insert(*dst, *val);
                }
                MirInst::AllocList { dst, elems } => {
                    alloc_lens.insert(*dst, elems.len());
                }
                MirInst::Call { dst, callee, args, .. }
                    if matches!(callee.as_str(), "list_filled" | "List.filled")
                        && args.len() == 2 =>
                {
                    if let Some(&n) = const_ints.get(&args[0])
                        && n > 0
                    {
                        fill_lens.insert(*dst, n as usize);
                    }
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    load_local_of.insert(*dst, name.clone());
                }
                _ => {}
            }
        }
        visit_term_uses(&bb.term, &mut |v| {
            *val_uses.entry(v).or_insert(0) += 1;
        });
    }

    // Fixed-point disqualification: any escaping use or non-matching store removes the local.
    let mut changed = true;
    while changed && !eligible.is_empty() {
        changed = false;
        let mut disqualify: BTreeSet<String> = BTreeSet::new();
        let mut tracked_vals: BTreeMap<MirVal, String> = BTreeMap::new();
        for (v, ln) in &load_local_of {
            if eligible.contains_key(ln) {
                tracked_vals.insert(*v, ln.clone());
            }
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && let Some(&spec) = eligible.get(name)
                {
                    let is_alloc_ok = alloc_lens.get(val) == Some(&spec.len)
                        && val_uses.get(val).copied().unwrap_or(0) == 1;
                    let is_fill_ok = fill_lens.get(val) == Some(&spec.len)
                        && val_uses.get(val).copied().unwrap_or(0) == 1;
                    let is_copy_ok = load_local_of.get(val).is_some_and(|src| {
                        eligible.get(src).is_some_and(|ss| {
                            ss.len == spec.len
                                && ss.elem_bytes == spec.elem_bytes
                                && ss.kir_scalar == spec.kir_scalar
                                && ss.signed == spec.signed
                        })
                    });
                    if !is_alloc_ok && !is_fill_ok && !is_copy_ok {
                        disqualify.insert(name.clone());
                    }
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadIndex { target, index, .. } => {
                        if let Some(ln) = tracked_vals.get(index) {
                            disqualify.insert(ln.clone());
                        }
                        let _ = target;
                    }
                    MirInst::StoreIndex { index, val, .. } => {
                        if let Some(ln) = tracked_vals.get(index) {
                            disqualify.insert(ln.clone());
                        }
                        if let Some(ln) = tracked_vals.get(val) {
                            disqualify.insert(ln.clone());
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(src_ln) = tracked_vals.get(val) {
                            if !eligible.contains_key(name) {
                                disqualify.insert(src_ln.clone());
                            }
                        }
                    }
                    MirInst::Call { callee, args, .. }
                        if matches!(callee.as_str(), "len" | "is_empty" | "ptr_of" | "mut_ptr_of")
                            && args.len() == 1 => {}
                    MirInst::AddrOfLocal { .. } => {}
                    MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
                    _ => {
                        visit_inst_uses(inst, &mut |v| {
                            if let Some(ln) = tracked_vals.get(&v) {
                                disqualify.insert(ln.clone());
                            }
                        });
                    }
                }
            }
            visit_term_uses(&bb.term, &mut |v| {
                if let Some(ln) = tracked_vals.get(&v) {
                    disqualify.insert(ln.clone());
                }
            });
        }
        for dq in disqualify {
            if eligible.remove(&dq).is_some() {
                changed = true;
            }
        }
    }

    if eligible.is_empty() {
        return StackArrayPlan::default();
    }

    let mut plan = StackArrayPlan {
        locals: eligible,
        ..Default::default()
    };
    for (v, ln) in &load_local_of {
        if plan.locals.contains_key(ln) {
            plan.val_to_local.insert(*v, ln.clone());
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst
                && let Some(&spec) = plan.locals.get(name)
            {
                if alloc_lens.get(val) == Some(&spec.len) {
                    plan.init_allocs.insert(*val, (name.clone(), spec));
                } else if fill_lens.get(val) == Some(&spec.len) {
                    plan.init_fills.insert(*val, (name.clone(), spec));
                }
            }
        }
    }
    plan
}

fn emit_stack_array_elem_ptr(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    base_reg: &str,
    idx_reg: &str,
    spec: StackArraySpec,
) -> String {
    let ep = next_tmp("saep");
    if spec.shift == 0 {
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, idx_reg);
    } else {
        let cs = next_tmp("sacs");
        let sh = next_tmp("sash");
        let _ = writeln!(body_out, "    {} = const.i64 {}", cs, spec.shift);
        let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, idx_reg, cs);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, sh);
    }
    ep
}

fn emit_stack_array_store_prepared(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    ep: &str,
    val_reg: &str,
    spec: StackArraySpec,
) {
    if let Some(nty) = spec.narrow_kir_ty() {
        let tr = next_tmp("satr");
        let _ = writeln!(body_out, "    {} = trunc.{} {}", tr, nty, val_reg);
        let _ = writeln!(body_out, "    store {}, {}, align {}", ep, tr, spec.elem_bytes);
    } else {
        let _ = writeln!(body_out, "    store {}, {}, align 8", ep, val_reg);
    }
}

fn prepare_stack_array_store_val(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    val: MirVal,
    have_ty: KirScalar,
    spec: StackArraySpec,
) -> String {
    let target_ty = if spec.kir_scalar == KirScalar::F64 {
        KirScalar::F64
    } else {
        KirScalar::I64
    };
    coerce_reg(body_out, next_tmp, used_bcast, reg_name(val), have_ty, target_ty)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_init_fill(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    bb_id: u32,
    base_reg: &str,
    spec: StackArraySpec,
    fill_val: MirVal,
    fill_ty: KirScalar,
) {
    let vreg = prepare_stack_array_store_val(body_out, next_tmp, used_bcast, fill_val, fill_ty, spec);
    if spec.len <= 8 {
        for i in 0..spec.len {
            let off = next_tmp("sao");
            let ep = next_tmp("saep");
            let _ = writeln!(body_out, "    {} = const.i64 {}", off, i * spec.elem_bytes);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, off);
            emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
        }
        return;
    }
    let sid = *split_counter;
    *split_counter += 1;
    let hdr_lbl = format!("safill_hdr_{}_{}", bb_id, sid);
    let bdy_lbl = format!("safill_bdy_{}_{}", bb_id, sid);
    let done_lbl = format!("safill_done_{}_{}", bb_id, sid);
    let z = next_tmp("saz");
    let iv = next_tmp("sai");
    let cn = next_tmp("san");
    let cond = next_tmp("sac");
    let c1 = next_tmp("sa1");
    let ni = next_tmp("sani");
    let _ = writeln!(body_out, "    {} = const.i64 0", z);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, z);
    let _ = writeln!(body_out, "{}(i64 {}):", hdr_lbl, iv);
    let _ = writeln!(body_out, "    {} = const.i64 {}", cn, spec.len);
    let _ = writeln!(body_out, "    {} = icmp.slt.i1 {}, {}", cond, iv, cn);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", cond, bdy_lbl, done_lbl);
    let _ = writeln!(body_out, "{}():", bdy_lbl);
    let ep = emit_stack_array_elem_ptr(body_out, next_tmp, base_reg, &iv, spec);
    emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = add.nsw.i64 {}, {}", ni, iv, c1);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, ni);
    let _ = writeln!(body_out, "{}():", done_lbl);
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_init_alloc(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    bb_id: u32,
    base_reg: &str,
    spec: StackArraySpec,
    elems: &[MirVal],
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
) {
    if elems.len() > 8 && elems.iter().all(|e| *e == elems[0]) {
        let fty = emitted_tys.get(&elems[0]).copied().unwrap_or(spec.kir_scalar);
        emit_stack_array_init_fill(
            body_out,
            next_tmp,
            used_bcast,
            split_counter,
            bb_id,
            base_reg,
            spec,
            elems[0],
            fty,
        );
        return;
    }
    for (i, ev) in elems.iter().enumerate() {
        let ety = emitted_tys.get(ev).copied().unwrap_or(spec.kir_scalar);
        let vreg = prepare_stack_array_store_val(body_out, next_tmp, used_bcast, *ev, ety, spec);
        let off = next_tmp("sao");
        let ep = next_tmp("saep");
        let _ = writeln!(body_out, "    {} = const.i64 {}", off, i * spec.elem_bytes);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, off);
        emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
    }
}

pub(crate) fn emit_stack_array_copy(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    dst_base: &str,
    src_base: &str,
    spec: StackArraySpec,
) {
    let nwords = spec.aligned_bytes() / 8;
    if nwords <= 8 {
        emit_copy_words(body_out, next_tmp, src_base, dst_base, nwords);
        return;
    }
    let sid = *split_counter;
    *split_counter += 1;
    let hdr_lbl = format!("sacpy_hdr_{}_{}", bb_id, sid);
    let bdy_lbl = format!("sacpy_bdy_{}_{}", bb_id, sid);
    let done_lbl = format!("sacpy_done_{}_{}", bb_id, sid);
    let z = next_tmp("scz");
    let iv = next_tmp("sci");
    let cn = next_tmp("scn");
    let cond = next_tmp("scc");
    let c3 = next_tmp("sc3");
    let off = next_tmp("sco");
    let sp = next_tmp("scsp");
    let dp = next_tmp("scdp");
    let w = next_tmp("scw");
    let c1 = next_tmp("sc1");
    let ni = next_tmp("scni");
    let _ = writeln!(body_out, "    {} = const.i64 0", z);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, z);
    let _ = writeln!(body_out, "{}(i64 {}):", hdr_lbl, iv);
    let _ = writeln!(body_out, "    {} = const.i64 {}", cn, nwords);
    let _ = writeln!(body_out, "    {} = icmp.slt.i1 {}, {}", cond, iv, cn);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", cond, bdy_lbl, done_lbl);
    let _ = writeln!(body_out, "{}():", bdy_lbl);
    let _ = writeln!(body_out, "    {} = const.i64 3", c3);
    let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", off, iv, c3);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sp, src_base, off);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dp, dst_base, off);
    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", w, sp);
    let _ = writeln!(body_out, "    store {}, {}, align 8", dp, w);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = add.nsw.i64 {}, {}", ni, iv, c1);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, ni);
    let _ = writeln!(body_out, "{}():", done_lbl);
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_load(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    dst: MirVal,
    base_reg: &str,
    idx_reg: &str,
    spec: StackArraySpec,
    proved_in_bounds: bool,
) {
    if !proved_in_bounds {
        let sid = *split_counter;
        *split_counter += 1;
        let ok_lbl = format!("sag_ok_{}_{}", bb_id, sid);
        let oob_lbl = format!("sag_oob_{}_{}", bb_id, sid);
        let cn = next_tmp("san");
        let oob = next_tmp("saoob");
        let _ = writeln!(body_out, "    {} = const.i64 {}", cn, spec.len);
        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, idx_reg, cn);
        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
        let _ = writeln!(body_out, "{}():", oob_lbl);
        let _ = writeln!(body_out, "    trap 2");
        let _ = writeln!(body_out, "{}():", ok_lbl);
    }
    let ep = emit_stack_array_elem_ptr(body_out, next_tmp, base_reg, idx_reg, spec);
    if let Some(nty) = spec.narrow_kir_ty() {
        let raw = next_tmp("saraw");
        let _ = writeln!(body_out, "    {} = load.{} {}, align {}", raw, nty, ep, spec.elem_bytes);
        if spec.kir_scalar == KirScalar::I1 {
            let ext = next_tmp("sabz");
            let c0 = next_tmp("sab0");
            let _ = writeln!(body_out, "    {} = zext.i64 {}", ext, raw);
            let _ = writeln!(body_out, "    {} = const.i64 0", c0);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(dst), ext, c0);
        } else {
            let ext_op = if spec.signed { "sext" } else { "zext" };
            let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(dst), ext_op, raw);
        }
    } else {
        let _ = writeln!(
            body_out,
            "    {} = load.{} {}, align 8",
            reg_name(dst),
            spec.kir_scalar.kir_name(),
            ep
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_store(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    bb_id: u32,
    base_reg: &str,
    idx_reg: &str,
    val: MirVal,
    val_ty: KirScalar,
    spec: StackArraySpec,
    proved_in_bounds: bool,
) {
    if !proved_in_bounds {
        let sid = *split_counter;
        *split_counter += 1;
        let ok_lbl = format!("sas_ok_{}_{}", bb_id, sid);
        let oob_lbl = format!("sas_oob_{}_{}", bb_id, sid);
        let cn = next_tmp("san");
        let oob = next_tmp("saoob");
        let _ = writeln!(body_out, "    {} = const.i64 {}", cn, spec.len);
        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, idx_reg, cn);
        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
        let _ = writeln!(body_out, "{}():", oob_lbl);
        let _ = writeln!(body_out, "    trap 2");
        let _ = writeln!(body_out, "{}():", ok_lbl);
    }
    let vreg = prepare_stack_array_store_val(body_out, next_tmp, used_bcast, val, val_ty, spec);
    let ep = emit_stack_array_elem_ptr(body_out, next_tmp, base_reg, idx_reg, spec);
    emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
}

/// Emits a zero-heap, zero-startup `.rodata` load for `pub const TABLE [T; N] = ...`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_rodata_array_load(
    ctx: &mut super::calls::CallEmitCtx<'_>,
    dst: MirVal,
    table_name: &str,
    proved_in_bounds: bool,
    idx_val: MirVal,
) -> Result<(), String> {
    let spec = ctx
        .rodata_arrays
        .get(table_name)
        .ok_or_else(|| format!("Kova: missing .rodata array `{}`", table_name))?
        .clone();
    let sym = if let Some(existing) = ctx.rodata_arr_syms.get(table_name) {
        existing.clone()
    } else {
        let name = format!("__kova_rodata_arr_{}", spec.sanitized_symbol());
        ctx.data_blobs.push((name.clone(), spec.raw_bytes.clone()));
        ctx.rodata_arr_syms.insert(table_name.to_string(), name.clone());
        name
    };
    let idx_reg = coerce_reg(
        ctx.body_out,
        ctx.next_tmp,
        ctx.used_bcast,
        reg_name(idx_val),
        ctx.emitted_tys.get(&idx_val).copied().unwrap_or(KirScalar::I64),
        KirScalar::I64,
    );
    let base_reg = (ctx.next_tmp)("robase");
    let _ = writeln!(ctx.body_out, "    {} = sym_addr.ptr<as0> @{}", base_reg, sym);
    let shift = match spec.elem_bytes {
        1 => 0,
        2 => 1,
        4 => 2,
        _ => 3,
    };
    let kir_scalar = if spec.is_float {
        KirScalar::F64
    } else if spec.is_bool {
        KirScalar::I1
    } else {
        KirScalar::I64
    };
    if spec.is_float && spec.elem_bytes == 4 {
        if !proved_in_bounds {
            let sid = *ctx.split_counter;
            *ctx.split_counter += 1;
            let ok_lbl = format!("rog_ok_{}_{}", ctx.bb.id.0, sid);
            let oob_lbl = format!("rog_oob_{}_{}", ctx.bb.id.0, sid);
            let cn = (ctx.next_tmp)("ron");
            let oob = (ctx.next_tmp)("rooob");
            let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", cn, spec.len);
            let _ = writeln!(ctx.body_out, "    {} = icmp.uge.i1 {}, {}", oob, idx_reg, cn);
            let _ = writeln!(ctx.body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
            let _ = writeln!(ctx.body_out, "{}():", oob_lbl);
            let _ = writeln!(ctx.body_out, "    trap 2");
            let _ = writeln!(ctx.body_out, "{}():", ok_lbl);
        }
        let sh = (ctx.next_tmp)("rosh");
        let off = (ctx.next_tmp)("rooff");
        let ep = (ctx.next_tmp)("roep");
        let f32r = (ctx.next_tmp)("rof32");
        let _ = writeln!(ctx.body_out, "    {} = const.i64 2", sh);
        let _ = writeln!(ctx.body_out, "    {} = shl.i64 {}, {}", off, idx_reg, sh);
        let _ = writeln!(ctx.body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, off);
        let _ = writeln!(ctx.body_out, "    {} = load.f32 {}, align 4", f32r, ep);
        let _ = writeln!(ctx.body_out, "    {} = fpext.f64 {}", reg_name(dst), f32r);
        ctx.emitted_tys.insert(dst, KirScalar::F64);
        return Ok(());
    }
    let stack_spec = StackArraySpec {
        len: spec.len,
        elem_bytes: spec.elem_bytes as usize,
        shift,
        kir_scalar,
        signed: spec.signed,
    };
    emit_stack_array_load(
        ctx.body_out,
        ctx.next_tmp,
        ctx.split_counter,
        ctx.bb.id.0,
        dst,
        &base_reg,
        &idx_reg,
        stack_spec,
        proved_in_bounds,
    );
    ctx.emitted_tys.insert(dst, kir_scalar);
    Ok(())
}

/// Classify how a custom-drop `List[Elem]` (`rc_mask == 0`) retains its elements when sliced,
/// cloned, extended, or CoW-cloned — driven directly by `RecordDropGraph::list_elem_rec_key`
/// so allocation (`rc_mask`), retention, and destruction 100% agree for every element type.
fn custom_list_elem_retain_sym(
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    only_if_shared: bool,
) -> Option<&'static str> {
    let ek = record_drop_graph.list_elem_rec_key(tn_opt, flat_pod_enabled)?;
    let is_taut_obj_elem =
        ek.starts_with(LIST_DROP_KEY_PREFIX) || ek.starts_with(CHAN_DROP_KEY_PREFIX);
    Some(match (is_taut_obj_elem, only_if_shared) {
        (true, false) => "kova_taut_mark_list_cows_shared",
        (true, true) => "kova_taut_mark_list_cows_shared_if_shared",
        (false, false) => "kova_taut_mark_list_records_shared",
        (false, true) => "kova_taut_mark_list_records_shared_if_shared",
    })
}

/// Emit element retention for a custom-drop `List` (`@kova_taut_mark_list_records_shared` for
/// boxed records/enums/tuples or `@kova_taut_mark_list_cows_shared` for `Channel[Managed]` /
/// nested custom-drop `List`).
pub(crate) fn emit_mark_list_records_shared_if_needed(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
) {
    if let Some(sym) = custom_list_elem_retain_sym(tn_opt, flat_pod_enabled, record_drop_graph, false)
    {
        extern_decls.insert(
            sym.to_string(),
            format!("extern fn @{}(ptr<as0>) -> () cc(c)", sym),
        );
        let _ = writeln!(body_out, "    call.void @{}({})", sym, vreg);
    }
}

/// Emit shared-list guarded element retention right before a CoW-cloning mutation on a custom-drop
/// `List` whose `rc` may exceed 1.
pub(crate) fn emit_mark_list_records_shared_if_rc_shared(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
) {
    if let Some(sym) = custom_list_elem_retain_sym(tn_opt, flat_pod_enabled, record_drop_graph, true)
    {
        extern_decls.insert(
            sym.to_string(),
            format!("extern fn @{}(ptr<as0>) -> () cc(c)", sym),
        );
        let _ = writeln!(body_out, "    call.void @{}({})", sym, vreg);
    }
}

/// Guard `list_extend(dst, src)` element-sharing retention with `src != null && src->len > 0`,
/// matching runtime `taut_list_extend` (which returns `dst` unchanged when `src` is empty).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mark_list_extend_shared_if_needed(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    extern_decls: &mut BTreeMap<String, String>,
    bid: BlockId,
    dst_reg: &str,
    dst_ty: KirScalar,
    dst_tn: Option<&str>,
    src_reg: Option<(&str, KirScalar)>,
    src_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
) {
    let eff_src_tn = src_tn.or(dst_tn);
    let dst_needs =
        custom_list_elem_retain_sym(dst_tn, flat_pod_enabled, record_drop_graph, true).is_some();
    let src_needs = src_reg.is_some()
        && custom_list_elem_retain_sym(eff_src_tn, flat_pod_enabled, record_drop_graph, false)
            .is_some();
    if !dst_needs && !src_needs {
        return;
    }
    let Some((sreg_raw, sty)) = src_reg else {
        return;
    };
    let dreg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        dst_reg.to_string(),
        dst_ty,
        KirScalar::Ptr,
    );
    let sreg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        sreg_raw.to_string(),
        sty,
        KirScalar::Ptr,
    );
    let s_i64 = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        sreg.clone(),
        KirScalar::Ptr,
        KirScalar::I64,
    );
    let sid = *split_counter;
    *split_counter += 1;
    let chk_len_lbl = format!("lext_chk_{}_{}", bid.0, sid);
    let mark_lbl = format!("lext_mark_{}_{}", bid.0, sid);
    let done_lbl = format!("lext_done_{}_{}", bid.0, sid);
    let z0 = next_tmp("lexz");
    let snz = next_tmp("lexnz");
    let _ = writeln!(body_out, "    {} = const.i64 0", z0);
    let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", snz, s_i64, z0);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", snz, chk_len_lbl, done_lbl);
    let _ = writeln!(body_out, "{}():", chk_len_lbl);
    let c16 = next_tmp("lex16");
    let lp = next_tmp("lexlp");
    let slen = next_tmp("lexlen");
    let pos = next_tmp("lexpos");
    let _ = writeln!(body_out, "    {} = const.i64 16", c16);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, sreg, c16);
    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", slen, lp);
    let _ = writeln!(body_out, "    {} = icmp.sgt.i1 {}, {}", pos, slen, z0);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", pos, mark_lbl, done_lbl);
    let _ = writeln!(body_out, "{}():", mark_lbl);
    emit_mark_list_records_shared_if_rc_shared(
        body_out,
        extern_decls,
        &dreg,
        dst_tn,
        flat_pod_enabled,
        record_drop_graph,
    );
    emit_mark_list_records_shared_if_needed(
        body_out,
        extern_decls,
        &sreg,
        eff_src_tn,
        flat_pod_enabled,
        record_drop_graph,
    );
    let _ = writeln!(body_out, "    jmp {}()", done_lbl);
    let _ = writeln!(body_out, "{}():", done_lbl);
}

/// Before overwriting a slot holding a heap record with COW fields, release the overwritten
/// record's COW fields iff `old != NULL && old != new && old[-8] == 3` (and when `parent_rec`
/// is provided, also guarded by `parent_rec[-8] == 1`).
pub(crate) fn emit_drop_exclusive_rec_cows(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut dyn FnMut(&str) -> String,
    parent_rec: Option<&str>,
    slot_ptr: &str,
    new_val: &str,
    cow_mask: u64,
) {
    let oldr = next_tmp("oldr");
    let cm = next_tmp("cmask");
    if let Some(parent) = parent_rec {
        extern_decls.insert(
            "kova_taut_drop_parent_rec_cows".to_string(),
            "extern fn @kova_taut_drop_parent_rec_cows(ptr<as0>, ptr<as0>, ptr<as0>, i64) -> () cc(c)"
                .to_string(),
        );
        let _ = writeln!(
            body_out,
            "    {} = load.ptr<as0> {}, align 8\n    {} = const.i64 {}\n    call.void @kova_taut_drop_parent_rec_cows({}, {}, {}, {})",
            oldr, slot_ptr, cm, cow_mask as i64, parent, oldr, new_val, cm
        );
    } else {
        extern_decls.insert(
            "kova_taut_drop_exclusive_rec_cows".to_string(),
            "extern fn @kova_taut_drop_exclusive_rec_cows(ptr<as0>, ptr<as0>, i64) -> () cc(c)"
                .to_string(),
        );
        let _ = writeln!(
            body_out,
            "    {} = load.ptr<as0> {}, align 8\n    {} = const.i64 {}\n    call.void @kova_taut_drop_exclusive_rec_cows({}, {}, {})",
            oldr, slot_ptr, cm, cow_mask as i64, oldr, new_val, cm
        );
    }
}
