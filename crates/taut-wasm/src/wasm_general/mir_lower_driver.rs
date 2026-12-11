//! Wasm32 MIR Terminator Emission & Function Compilation Driver.
//! Split from `wasm_general/mir_lower.rs` (`H15`).

use super::*;

impl<'a> MirWasmLowerer<'a> {
    /// Simultaneous stack-based parallel copy of edge arguments into `target_bb.params`.
    fn emit_edge_arg_copy(
        &mut self,
        target_bb: &BasicBlock,
        args: &[MirVal],
    ) -> Result<(), String> {
        // Push all source values onto the Wasm operand stack first, then pop in reverse order.
        for (bp, arg) in target_bb.params.iter().zip(args.iter()) {
            let &(_, dst_ty) = self
                .val_locals
                .get(&bp.val)
                .ok_or_else(|| format!("missing Wasm local for block param %{}", bp.val.0))?;
            self.emit_get_val_as(*arg, dst_ty)?;
        }
        for bp in target_bb.params.iter().rev() {
            let &(dst_idx, _) = self.val_locals.get(&bp.val).unwrap();
            self.emit_lset(dst_idx);
        }
        Ok(())
    }

    fn emit_terminator(
        &mut self,
        term: &MirTerminator,
        dense_idx: usize,
        num_blocks: usize,
        id_to_dense: &BTreeMap<u32, u32>,
        id_to_bb: &BTreeMap<u32, &BasicBlock>,
    ) -> Result<(), String> {
        let dispatch_depth = (num_blocks - 1 - dense_idx) as u32;
        match term {
            MirTerminator::Jump { target, args } => {
                let tgt_bb = id_to_bb
                    .get(&target.0)
                    .ok_or_else(|| format!("missing jump target bb{}", target.0))?;
                let tgt_dense = *id_to_dense
                    .get(&target.0)
                    .ok_or_else(|| format!("unreachable jump target bb{}", target.0))?;
                self.emit_edge_arg_copy(tgt_bb, args)?;
                self.emit_i32_const(tgt_dense as i32);
                self.emit_lset(self.bb_local);
                self.code.push(0x0C); // br $dispatch
                push_uleb(&mut self.code, dispatch_depth);
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                self.emit_get_val_as(*cond, WasmTy::I64)?;
                self.emit_i64_const(0);
                self.code.push(0x52); // i64.ne -> i32
                self.code.extend_from_slice(&[0x04, 0x40]); // if (void)
                let t_bb = id_to_bb
                    .get(&then_bb.0)
                    .ok_or_else(|| format!("missing then target bb{}", then_bb.0))?;
                let t_dense = *id_to_dense.get(&then_bb.0).unwrap();
                self.emit_edge_arg_copy(t_bb, then_args)?;
                self.emit_i32_const(t_dense as i32);
                self.emit_lset(self.bb_local);
                self.code.push(0x0C); // br $dispatch (+1 for `if`)
                push_uleb(&mut self.code, dispatch_depth + 1);
                self.code.push(0x05); // else
                let e_bb = id_to_bb
                    .get(&else_bb.0)
                    .ok_or_else(|| format!("missing else target bb{}", else_bb.0))?;
                let e_dense = *id_to_dense.get(&else_bb.0).unwrap();
                self.emit_edge_arg_copy(e_bb, else_args)?;
                self.emit_i32_const(e_dense as i32);
                self.emit_lset(self.bb_local);
                self.code.push(0x0C); // br $dispatch (+1 for `if`)
                push_uleb(&mut self.code, dispatch_depth + 1);
                self.code.push(0x0B); // end if
            }
            MirTerminator::Return(opt_v) => {
                if let Some(rty) = self.sig.ret {
                    if let Some(v) = opt_v {
                        self.emit_get_val_as(*v, rty)?;
                    } else {
                        match rty {
                            WasmTy::I64 => self.emit_i64_const(0),
                            WasmTy::F64 => self.emit_f64_const(0.0),
                            WasmTy::F32 => self.code.extend_from_slice(&[0x43, 0, 0, 0, 0]),
                        }
                    }
                }
                self.code.push(0x0F); // return
            }
            MirTerminator::Unreachable => {
                self.code.push(0x00); // unreachable
            }
        }
        Ok(())
    }
}


/// Attempts single-source `taut-mir` -> Wasm32 MVP compilation for `f`.
/// Returns `Ok(Some(wasm_fn_body_bytes))` if `f` is within the verified MIR-Wasm subset,
/// or `Ok(None)` (fail-closed) to fall back to `emitter::compile_wasm_fn`.
pub(crate) fn try_compile_wasm_fn_from_mir(
    f: &FnDecl,
    mfn: &MirFunction,
    sigs: &BTreeMap<String, FnSigWasm>,
    meta: &WasmModuleMeta,
    rt: &WasmRtIds,
) -> Result<Option<Vec<u8>>, String> {
    let Some(sig) = sigs.get(&f.name) else {
        return Ok(None);
    };
    let mut lowerer = MirWasmLowerer {
        f,
        mfn,
        sig,
        sigs,
        meta,
        rt,
        inferred_val_ty: BTreeMap::new(),
        local_scalar_tys: BTreeMap::new(),
        val_record_names: BTreeMap::new(),
        local_record_names: BTreeMap::new(),
        val_tuple_elem_tys: BTreeMap::new(),
        local_tuple_elem_tys: BTreeMap::new(),
        val_enum_names: BTreeMap::new(),
        local_enum_names: BTreeMap::new(),
        val_is_list: BTreeSet::new(),
        local_is_list: BTreeSet::new(),
        val_list_elem_ty: BTreeMap::new(),
        local_list_elem_ty: BTreeMap::new(),
        extra_locals: Vec::new(),
        next_local: sig.params.len() as u32,
        bb_local: 0,
        val_locals: BTreeMap::new(),
        slot_locals: BTreeMap::new(),
        inout_param_slots: BTreeMap::new(),
        addr_backed_locals: BTreeMap::new(),
        code: Vec::new(),
    };

    let reachable = lowerer.compute_reachable_blocks();
    if !lowerer.check_eligibility(&reachable) {
        return Ok(None);
    }

    // Allocate `$bb: i32` if multi-block CFG.
    if reachable.len() > 1 {
        lowerer.bb_local = lowerer.alloc_local_raw(I32_BYTE);
    }

    // Allocate Wasm locals for all MIR local slots (except `inout` params, which use their ptr param).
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
    for (idx, p) in f.params.iter().enumerate() {
        if p.is_inout {
            let vty = ty_to_wasm(&p.ty, &meta.aliases);
            lowerer
                .inout_param_slots
                .insert(p.name.clone(), (idx as u32, vty));
        }
    }
    for name in &all_slots {
        if lowerer.inout_param_slots.contains_key(name) {
            continue;
        }
        if let Some(&(wb, signed, is_float)) = addr_specs.get(name) {
            let ptr_idx = lowerer.alloc_temp(WasmTy::I64);
            lowerer
                .addr_backed_locals
                .insert(name.clone(), (ptr_idx, wb, signed, is_float));
            continue;
        }
        let wty = if lowerer.local_scalar_tys.get(name).copied().is_some_and(MirType::is_float_like)
            || mfn.local_types.get(name).copied().is_some_and(MirType::is_float_like)
        {
            WasmTy::F64
        } else {
            WasmTy::I64
        };
        let lidx = lowerer.alloc_temp(wty);
        lowerer.slot_locals.insert(name.clone(), (lidx, wty));
    }

    // Allocate Wasm locals for every SSA value defined in reachable blocks (block params + inst defs).
    for &bi in &reachable {
        let bb = &mfn.blocks[bi];
        for bp in &bb.params {
            let wty = lowerer.val_wasm_ty(bp.val);
            let lidx = lowerer.alloc_temp(wty);
            lowerer.val_locals.insert(bp.val, (lidx, wty));
        }
        for inst in &bb.insts {
            if let Some((dst, _)) = taut_mir::verify::inst_def(inst) {
                let wty = lowerer.val_wasm_ty(dst);
                let lidx = lowerer.alloc_temp(wty);
                lowerer.val_locals.insert(dst, (lidx, wty));
            }
        }
    }

    // Entry prologue: allocate & zero-init linear-memory slots for address-taken locals.
    let addr_inits: Vec<u32> = lowerer
        .addr_backed_locals
        .values()
        .map(|&(ptr_idx, _, _, _)| ptr_idx)
        .collect();
    for ptr_idx in addr_inits {
        lowerer.emit_alloc_bytes(8);
        lowerer.emit_lset(ptr_idx);
        lowerer.emit_i64_const(0);
        lowerer.emit_store_slot_to_ptr_local(ptr_idx, 0, WasmTy::I64);
    }

    // Entry prologue: copy non-inout parameters into their local slots (or address-backed slots).
    for (idx, p) in f.params.iter().enumerate() {
        if p.is_inout {
            continue;
        }
        if let Some(&(ptr_idx, wb, _, is_float)) = lowerer.addr_backed_locals.get(&p.name) {
            let pty = sig.params[idx];
            let target_ty = if is_float { WasmTy::F64 } else { WasmTy::I64 };
            lowerer.emit_lget(ptr_idx);
            lowerer.code.push(0xA7); // i32.wrap_i64
            lowerer.emit_lget(idx as u32);
            if pty != target_ty {
                if let Some(conv) = conversion(pty, target_ty) {
                    lowerer.code.push(conv);
                }
            }
            lowerer.emit_raw_mem_store_op(wb, is_float)?;
        } else if let Some(&(slot_idx, slot_ty)) = lowerer.slot_locals.get(&p.name) {
            let pty = sig.params[idx];
            lowerer.emit_lget(idx as u32);
            if pty != slot_ty {
                if let Some(conv) = conversion(pty, slot_ty) {
                    lowerer.code.push(conv);
                }
            }
            lowerer.emit_lset(slot_idx);
        }
    }

    let id_to_bb: BTreeMap<u32, &BasicBlock> = mfn.blocks.iter().map(|b| (b.id.0, b)).collect();
    let mut id_to_dense: BTreeMap<u32, u32> = BTreeMap::new();
    for (dense, &bi) in reachable.iter().enumerate() {
        id_to_dense.insert(mfn.blocks[bi].id.0, dense as u32);
    }

    let n = reachable.len();
    if n == 1 {
        let bb = &mfn.blocks[reachable[0]];
        for inst in &bb.insts {
            lowerer.emit_inst(inst)?;
        }
        lowerer.emit_terminator(&bb.term, 0, 1, &id_to_dense, &id_to_bb)?;
    } else {
        // `$bb = 0; loop $dispatch { block^N { local.get $bb; br_table 0..N-1 0 } <cases> } unreachable`
        lowerer.emit_i32_const(0);
        lowerer.emit_lset(lowerer.bb_local);
        lowerer.code.extend_from_slice(&[0x03, 0x40]); // loop (void)
        for _ in 0..n {
            lowerer.code.extend_from_slice(&[0x02, 0x40]); // block (void)
        }
        lowerer.emit_lget(lowerer.bb_local);
        lowerer.code.push(0x0E); // br_table
        push_uleb(&mut lowerer.code, n as u32);
        for k in 0..n {
            push_uleb(&mut lowerer.code, k as u32);
        }
        push_uleb(&mut lowerer.code, 0); // default label -> 0
        for (dense, &bi) in reachable.iter().enumerate() {
            lowerer.code.push(0x0B); // end block for case `dense`
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                lowerer.emit_inst(inst)?;
            }
            lowerer.emit_terminator(&bb.term, dense, n, &id_to_dense, &id_to_bb)?;
        }
        lowerer.code.push(0x0B); // end loop $dispatch
        lowerer.code.push(0x00); // unreachable (satisfies Wasm function result type)
    }

    // Encode compressed local declaration groups `(count, valtype_byte)`.
    let mut local_groups: Vec<(u32, u8)> = Vec::new();
    for &b in &lowerer.extra_locals {
        if let Some(last) = local_groups.last_mut()
            && last.1 == b
        {
            last.0 += 1;
        } else {
            local_groups.push((1, b));
        }
    }
    let _ = (I64_BYTE, F64_BYTE);
    let mut body = Vec::new();
    push_uleb(&mut body, local_groups.len() as u32);
    for (cnt, ty_b) in local_groups {
        push_uleb(&mut body, cnt);
        body.push(ty_b);
    }
    body.extend_from_slice(&lowerer.code);
    body.push(0x0B); // end function
    Ok(Some(body))
}
