//! Fixed-Size Stack Array `[T; N]` Lowering & Record-COW Metadata Helpers.
//! Split from `containers.rs` (`H15`) for clean modularity.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{MirFunction, MirInst, MirVal};

use super::analysis::emit_copy_words;
use super::ssa_opt::{BlockChainPlan, ChainStep, visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::{emit_mark_record_shared, is_cow_rc_ty};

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
        if len == 0 || len > 256 {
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
        if spec.aligned_bytes() > 2048 {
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

/// Sound fixed-point analysis finding local `[T; N]` variables that never escape and can live
/// directly in `stack_slot.noescape` with zero Perceus heap allocation and exact value semantics.
pub(crate) fn compute_stack_arrays(
    f: &MirFunction,
    chain_plan: &BlockChainPlan,
    escaping_locals: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> StackArrayPlan {
    let Some(fn_arrs) = meta.and_then(|m| m.local_fixed_arrays.get(&f.name)) else {
        return StackArrayPlan::default();
    };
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
    for (lname, (elem_ty, len)) in fn_arrs {
        if param_names.contains(lname.as_str())
            || escaping_locals.contains(lname)
            || diamond_locals.contains(lname.as_str())
        {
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
                    MirInst::Call { callee, args, .. } if callee == "len" && args.len() == 1 => {}
                    MirInst::RcMove { .. } => {}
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

/// Returns `true` if heap record `rec_tn` directly OR transitively holds Perceus COW
/// `List`/`Bytes` fields (e.g. `HttpRequest -> AsyncByteStream -> Bytes`).
pub(crate) fn record_has_transitive_cow_from_meta(
    rec_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> bool {
    let Some(start) = rec_tn.map(str::trim).filter(|s| !s.is_empty()) else {
        return false;
    };
    let Some(m) = meta else {
        return false;
    };
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = vec![start.to_string()];
    while let Some(cur) = stack.pop() {
        let key = if m.record_fields.contains_key(&cur) {
            cur
        } else {
            let base = strip_type_generics(&cur);
            if m.record_fields.contains_key(&base) {
                base
            } else {
                continue;
            }
        };
        if !visited.insert(key.clone()) {
            continue;
        }
        if let Some(fields) = m.record_fields.get(&key) {
            for (_, fty) in fields {
                let fty_s = fty.trim();
                if is_cow_rc_ty(Some(fty_s), flat_pod_enabled, Some(m)) {
                    return true;
                }
                if m.record_fields.contains_key(fty_s)
                    || m.record_fields.contains_key(&strip_type_generics(fty_s))
                {
                    stack.push(fty_s.to_string());
                }
            }
        }
    }
    false
}

/// Returns a bitmask of slot indices (`slot < 64`) holding Perceus COW `List`/`Bytes` fields
/// for a known heap record `rec_tn` (returns `None` if not a record or has zero COW fields).
pub(crate) fn record_cow_mask_from_meta(
    rec_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> Option<u64> {
    let tn = rec_tn?.trim();
    let m = meta?;
    let fields = m.record_fields.get(tn).or_else(|| {
        let base = strip_type_generics(tn);
        m.record_fields.get(&base)
    })?;
    let mut mask = 0u64;
    for (slot, (_, fty)) in fields.iter().enumerate() {
        if slot < 64 && is_cow_rc_ty(Some(fty.as_str()), flat_pod_enabled, meta) {
            mask |= 1u64 << slot;
        }
    }
    (mask != 0).then_some(mask)
}

/// If `list_tn` is `List[Rec]` where `Rec` is a heap record with COW `List`/`Bytes` fields,
/// returns `Some(cow_slot_mask)` for `Rec`.
pub(crate) fn list_elem_cow_rec_mask_from_meta(
    list_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> Option<u64> {
    let tn = list_tn?;
    let elem = extract_generic_arg(tn, "List", 0)?;
    record_cow_mask_from_meta(Some(elem.as_str()), flat_pod_enabled, meta)
}

/// Emit `call.void @kova_taut_mark_list_records_shared(vreg)` when `tn_opt` is a `List[Rec]`
/// whose element record has COW `List`/`Bytes` fields, preventing stale `ptr[-8] == 3` markers.
pub(crate) fn emit_mark_list_records_shared_if_needed(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) {
    if list_elem_cow_rec_mask_from_meta(tn_opt, flat_pod_enabled, meta).is_some() {
        extern_decls.insert(
            "kova_taut_mark_list_records_shared".to_string(),
            "extern fn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_mark_list_records_shared({})", vreg);
    }
}

/// Mark a heap record pointer's 1-word pre-header (`ptr[-8]`) as exclusively owned by a single
/// container/record/enum slot (`1 -> 3`, `{2, 3} -> 2` absorbing) when it holds COW fields.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mark_record_slot_owned(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || !layouts.is_known_heap_record(tn_opt, unboxed_scalar_records) {
        return;
    }
    if !record_has_transitive_cow_from_meta(tn_opt, flat_pod_enabled, meta) {
        emit_mark_record_shared(body_out, next_tmp, vreg, tn_opt, layouts, unboxed_scalar_records, uses_taut_rt);
        return;
    }
    extern_decls.insert(
        "kova_taut_mark_rec_slot_owned".to_string(),
        "extern fn @kova_taut_mark_rec_slot_owned(ptr<as0>) -> () cc(c)".to_string(),
    );
    let _ = writeln!(body_out, "    call.void @kova_taut_mark_rec_slot_owned({})", vreg);
}

/// Same as `emit_mark_record_slot_owned` for `FieldStore`, preserving `ptr[-8] == 3` (`SLOT_OWNED`)
/// when an in-place nested mutation (`a.b.c = v`) writes the exact same child record pointer back
/// into the exact same slot of an uncloned unique parent (`orig_parent == new_parent && prev == new_val`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mark_record_slot_owned_field(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    orig_parent: &str,
    new_parent: &str,
    field_ptr: &str,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || !layouts.is_known_heap_record(tn_opt, unboxed_scalar_records) {
        return;
    }
    if !record_has_transitive_cow_from_meta(tn_opt, flat_pod_enabled, meta) {
        emit_mark_record_shared(body_out, next_tmp, vreg, tn_opt, layouts, unboxed_scalar_records, uses_taut_rt);
        return;
    }
    extern_decls.insert(
        "kova_taut_mark_rec_slot_owned_field".to_string(),
        "extern fn @kova_taut_mark_rec_slot_owned_field(ptr<as0>, ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c)".to_string(),
    );
    let prev = next_tmp("prevf");
    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", prev, field_ptr);
    let _ = writeln!(
        body_out,
        "    call.void @kova_taut_mark_rec_slot_owned_field({}, {}, {}, {})",
        orig_parent, new_parent, prev, vreg
    );
}

/// Promote an exclusive slot-owned heap record (`ptr[-8] == 3`) back to local-unique (`1`)
/// when moving it out of a dying single-use enum (`Ok(v)` / `Some(v)`), leaving shared (`2`) unchanged.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_promote_record_slot_to_local(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt
        || !layouts.is_known_heap_record(tn_opt, unboxed_scalar_records)
        || !record_has_transitive_cow_from_meta(tn_opt, flat_pod_enabled, meta)
    {
        return;
    }
    extern_decls.insert(
        "kova_taut_promote_rec_to_local".to_string(),
        "extern fn @kova_taut_promote_rec_to_local(ptr<as0>) -> () cc(c)".to_string(),
    );
    let _ = writeln!(body_out, "    call.void @kova_taut_promote_rec_to_local({})", vreg);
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
