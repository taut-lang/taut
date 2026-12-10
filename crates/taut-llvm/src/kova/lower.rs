//! Taut SSA MIR -> Kova KIR v0.1 Core Lowering Orchestrator.
//!
//! Companion modules:
//!   - `types.rs` : KIR scalar/layout tables, fail-closed `field_slot_checked`, type inference, switch planning
//!   - `calls.rs` : `MirInst::Call` / `MirInst::MethodCall` builtins, syscalls & `TautObj` closures
//!   - `kbc.rs`   : Compact `.kbc` v1 binary wire encoder matching Kova's `ir/binary.taut`
//!   - `ffi_bridge.rs` : Zero-subprocess in-process `libkova` dynamic FFI loader

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirInst, MirProgram, MirTerminator, MirVal};

use super::calls::{emit_call_or_method, CallEmitCtx};
pub use super::types::{KirEmitOptions, KirModuleOutput};
use super::types::*;

pub fn emit_kir_from_mir(
    mir: &MirProgram,
    opts: &KirEmitOptions,
) -> Result<KirModuleOutput, String> {
    let funcs = select_reachable_functions(mir, opts.root_fns.as_deref());
    if funcs.is_empty() {
        return Err("Kova backend: no reachable MIR functions to emit".to_string());
    }
    if let Some(meta) = &opts.meta {
        for f in &funcs {
            if meta.async_fns.contains(&f.name) {
                return Err(format!(
                    "Kova backend: reachable `async fn` `{}` requires stackless coroutine frame lowering (not yet modeled in MIR)",
                    f.name
                ));
            }
        }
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
        let kir_name = kir_fn_symbol_name(
            &f.name,
            opts.rename_main_for_c_entry,
            opts.meta.as_ref(),
        );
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
        let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstText { dst, val } => {
                        const_text_vals.insert(*dst, val.clone());
                    }
                    MirInst::FieldLoad { dst, target, field, .. } => {
                        val_field_origin.insert(*dst, (*target, field.clone()));
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        val_local_origin.insert(*dst, name.clone());
                    }
                    _ => {}
                }
            }
        }
        let mut escaping_locals: BTreeSet<String> = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::Call { callee, args, .. } = inst
                    && matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                    && args.len() == 1
                    && let Some(lname) = val_local_origin.get(&args[0])
                {
                    escaping_locals.insert(lname.clone());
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
                if escaping_locals.contains(lname) {
                    // Address taken via `ptr_of`/`mut_ptr_of`: MUST NOT be `.noescape`!
                    let _ = writeln!(body_out, "    {} = stack_slot.ptr<as0> 8, align 8", sreg);
                } else {
                    let _ = writeln!(body_out, "    {} = stack_slot.noescape.ptr<as0> 8, align 8", sreg);
                }
                slot_regs.insert(lname.clone(), (sreg, lty));
            }
        }
        let bcast_insert_pos = body_out.len();
        let mut used_bcast = false;
        let mut tmp_counter = 0usize;
        let mut next_tmp = |prefix: &str| -> String {
            let id = tmp_counter;
            tmp_counter += 1;
            format!("%{}_{}", prefix, id)
        };
        for (pi, (pname, _)) in f.params.iter().enumerate() {
            if !sig.inout_indices.contains(&pi) {
                let (sreg, lty) = &slot_regs[pname];
                let is_esc_f32 = escaping_locals.contains(pname)
                    && local_ty_names
                        .get(pname)
                        .and_then(|tn| scalar_ty_name_to_read_suffix(tn))
                        == Some("f32");
                if is_esc_f32 {
                    extern_decls.insert(
                        "kova_taut_ptr_write_f32".to_string(),
                        "extern fn @kova_taut_ptr_write_f32(i64, f64) -> () cc(c)".to_string(),
                    );
                    let addr_i64 = coerce_reg(
                        &mut body_out,
                        &mut next_tmp,
                        &mut used_bcast,
                        sreg.clone(),
                        KirScalar::Ptr,
                        KirScalar::I64,
                    );
                    let _ = writeln!(
                        body_out,
                        "    call.void @kova_taut_ptr_write_f32({}, %p{})",
                        addr_i64, pi
                    );
                } else {
                    let _ = writeln!(body_out, "    store {}, %p{}, align {}", sreg, pi, lty.align());
                }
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

        let mut ptr_of_spill_slots: BTreeMap<MirVal, String> = BTreeMap::new();
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) || all_absorbed.contains(&bb.id) {
                continue;
            }
            for inst in &bb.insts {
                if let MirInst::Call { dst, callee, args, .. } = inst
                    && matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                    && args.len() == 1
                    && !val_local_origin.contains_key(&args[0])
                    && !val_field_origin.contains_key(&args[0])
                {
                    let sname = format!("%ptrof_{}", dst.0);
                    let _ = writeln!(body_out, "    {} = stack_slot.ptr<as0> 8, align 8", sname);
                    ptr_of_spill_slots.insert(*dst, sname);
                }
            }
        }

        let _ = writeln!(body_out, "    jmp {}()", blk_label(first_bb.id));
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
                        let esc_suf = if escaping_locals.contains(name) {
                            local_ty_names
                                .get(name)
                                .and_then(|tn| scalar_ty_name_to_read_suffix(tn))
                        } else {
                            None
                        };
                        if esc_suf == Some("f32") {
                            extern_decls.insert(
                                "kova_taut_ptr_read_f32".to_string(),
                                "extern fn @kova_taut_ptr_read_f32(i64) -> (f64) cc(c)".to_string(),
                            );
                            let addr_i64 = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                sreg.clone(),
                                KirScalar::Ptr,
                                KirScalar::I64,
                            );
                            let _ = writeln!(
                                body_out,
                                "    {} = call.f64 @kova_taut_ptr_read_f32({})",
                                reg_name(*dst),
                                addr_i64
                            );
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(
                            esc_suf,
                            Some("u8" | "i8" | "u16" | "i16" | "u32" | "i32")
                        ) && *lty == KirScalar::I64
                            && dty == KirScalar::I64
                        {
                            let raw_v = next_tmp("escl");
                            let tr = next_tmp("esctr");
                            let (bits, ext_op) = match esc_suf.unwrap() {
                                "u8" => (8, "zext"),
                                "i8" => (8, "sext"),
                                "u16" => (16, "zext"),
                                "i16" => (16, "sext"),
                                "u32" => (32, "zext"),
                                _ => (32, "sext"),
                            };
                            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", raw_v, sreg);
                            let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, raw_v);
                            let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(*dst), ext_op, tr);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if *lty == dty {
                            let _ = writeln!(
                                body_out,
                                "    {} = load.{} {}, align {}",
                                reg_name(*dst),
                                lty.kir_name(),
                                sreg,
                                lty.align()
                            );
                            emitted_tys.insert(*dst, dty);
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
                            emitted_tys.insert(*dst, dty);
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let have = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                        let is_esc_f32 = escaping_locals.contains(name)
                            && local_ty_names
                                .get(name)
                                .and_then(|tn| scalar_ty_name_to_read_suffix(tn))
                                == Some("f32");
                        if is_esc_f32 {
                            extern_decls.insert(
                                "kova_taut_ptr_write_f32".to_string(),
                                "extern fn @kova_taut_ptr_write_f32(i64, f64) -> () cc(c)".to_string(),
                            );
                            let addr_i64 = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                sreg.clone(),
                                KirScalar::Ptr,
                                KirScalar::I64,
                            );
                            let fval = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(*val),
                                have,
                                KirScalar::F64,
                            );
                            let _ = writeln!(
                                body_out,
                                "    call.void @kova_taut_ptr_write_f32({}, {})",
                                addr_i64, fval
                            );
                        } else {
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
                                    && emitted_tys.get(lhs) == Some(&KirScalar::Ptr)
                                    && emitted_tys.get(rhs) == Some(&KirScalar::Ptr) =>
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
                    MirInst::Call { .. } | MirInst::MethodCall { .. } => {
                        let mut cctx = CallEmitCtx {
                            f,
                            bb,
                            sigs: &sigs,
                            layouts: &mut layouts,
                            opts,
                            uses_taut_rt,
                            val_tys: &val_tys,
                            val_ty_names: &val_ty_names,
                            local_ty_names: &local_ty_names,
                            emitted_tys: &mut emitted_tys,
                            const_text_vals: &const_text_vals,
                            val_field_origin: &val_field_origin,
                            val_local_origin: &val_local_origin,
                            slot_regs: &slot_regs,
                            inout_spill_slots: &inout_spill_slots,
                            ptr_of_spill_slots: &ptr_of_spill_slots,
                            extern_decls: &mut extern_decls,
                            body_out: &mut body_out,
                            next_tmp: &mut next_tmp,
                            split_counter: &mut split_counter,
                            used_bcast: &mut used_bcast,
                        };
                        emit_call_or_method(&mut cctx, inst)?;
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
