//! Function driver, CFG traversal, slot allocation, ownership acquisition, and
//! terminator lowering for Single-Source `taut-mir` -> Cranelift JIT Codegen.

use super::super::*;
use super::rc::{ConsumeSite, DropLocalAction, MirRcPlan, SlotOwnership, ValOwnership};
use super::types::{MirFnTypeTable, MirValKind, stack_array_layout};
use super::{MirJitEmitter, MirJitEnv};
use cranelift_codegen::ir::BlockArg;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirInst, MirStackArrayMeta, MirTerminator, MirType, MirVal};

/// Computes reachable block indices in Reverse Postorder (RPO) so every dominator
/// block is emitted before all blocks it dominates.
fn compute_reachable_rpo(mfn: &MirFunction) -> Vec<usize> {
    if mfn.blocks.is_empty() {
        return Vec::new();
    }
    let id_to_idx: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let mut visited = vec![false; mfn.blocks.len()];
    let mut postorder = Vec::with_capacity(mfn.blocks.len());
    let mut stack: Vec<(usize, bool)> = vec![(0, false)];
    while let Some((bi, done)) = stack.pop() {
        if done {
            postorder.push(bi);
            continue;
        }
        if visited[bi] {
            continue;
        }
        visited[bi] = true;
        stack.push((bi, true));
        let edges = taut_mir::verify::terminator_edges(&mfn.blocks[bi].term);
        for (tgt, _) in edges.into_iter().rev() {
            if let Some(&ni) = id_to_idx.get(&tgt.0)
                && !visited[ni]
            {
                stack.push((ni, false));
            }
        }
    }
    postorder.reverse();
    postorder
}

pub(super) fn compile_fn_impl(
    f: &FnDecl,
    mfn: &MirFunction,
    func: &mut cranelift_codegen::ir::Function,
    fb_ctx: &mut FunctionBuilderContext,
    env: &mut MirJitEnv<'_>,
) -> Result<(), String> {
    let reachable = compute_reachable_rpo(mfn);
    if reachable.is_empty() {
        let mut builder = FunctionBuilder::new(func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        let z = builder.ins().iconst(types::I64, 0);
        builder.ins().return_(&[z]);
        builder.seal_all_blocks();
        builder.finalize();
        return Ok(());
    }

    let types_tbl = MirFnTypeTable::analyze(
        f,
        mfn,
        &reachable,
        env.alias_bases,
        env.records,
        env.record_names,
        env.enum_names,
        env.enum_variants,
        env.fn_metas,
        env.extern_fns,
        env.dyn_interfaces,
        env.vtable_ifaces,
    );
    let rc_plan = MirRcPlan::analyze(
        f,
        mfn,
        &reachable,
        &types_tbl,
        env.alias_bases,
        env.records,
        env.record_names,
        env.enum_names,
        env.enum_tags,
        env.unit_enum_data_ids,
        env.layout_engine,
        env.fn_metas,
        env.extern_fns,
    );

    let mut const_texts: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut async_slot_get_vals: BTreeSet<MirVal> = BTreeSet::new();
    for &bi in &reachable {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::ConstText { dst, val } => {
                    const_texts.insert(*dst, val.clone());
                }
                MirInst::Call { dst, callee, .. } if callee == "__taut_async_slot_get" => {
                    async_slot_get_vals.insert(*dst);
                }
                _ => {}
            }
        }
    }

    let mut builder = FunctionBuilder::new(func, fb_ctx);
    let mut clif_blocks: BTreeMap<u32, ClifBlock> = BTreeMap::new();
    for (pos, &bi) in reachable.iter().enumerate() {
        let bb = &mfn.blocks[bi];
        let cbb = builder.create_block();
        if pos == 0 {
            builder.append_block_params_for_function_params(cbb);
        } else {
            for _ in &bb.params {
                builder.append_block_param(cbb, types::I64);
            }
        }
        clif_blocks.insert(bb.id.0, cbb);
    }

    let entry_clif = clif_blocks[&mfn.blocks[reachable[0]].id.0];
    builder.switch_to_block(entry_clif);

    let fn_returns_rc = f
        .ret_ty
        .as_ref()
        .is_some_and(|t| is_rc_type_expr(t, env.alias_bases, env.record_names, env.enum_names))
        || f.attrs.iter().any(|a| a.name == "__taut_async_ctor");
    let is_async_poll = f.attrs.iter().any(|a| a.name == "__taut_async_poll");
    let trace_active = !f.name.starts_with("__") && !is_async_poll;
    let no_cow_active = mfn.is_no_cow || f.attrs.iter().any(|a| a.name == "mem.no_cow");

    let mut emitter = MirJitEmitter {
        f,
        mfn,
        env,
        builder,
        types: types_tbl,
        rc: rc_plan,
        reachable,
        clif_blocks,
        local_vars: BTreeMap::new(),
        addr_slots: BTreeMap::new(),
        exit_slot_frame: None,
        exit_slot_offsets: BTreeMap::new(),
        shared_epilogue_blk: None,
        shared_abort_blk: None,
        stack_array_slots: BTreeMap::new(),
        spilled_vars: BTreeMap::new(),
        val_map: BTreeMap::new(),
        live_unspilled_temps: Vec::new(),
        const_texts,
        async_slot_get_vals,
        trace_active,
        no_cow_active,
        fn_returns_rc,
    };

    emitter.init_entry_slots(entry_clif);

    if emitter.no_cow_active {
        let fn_cstr = emitter.env.intern_cstr_ptr(&f.name);
        let pv = emitter.builder.ins().iconst(types::I64, fn_cstr);
        emitter.call_1_void(emitter.env.rt.no_cow_enter, pv);
    }
    if emitter.trace_active {
        let fn_cstr = emitter.env.intern_cstr_ptr(&f.name);
        let file_s = emitter.env.source_file_for_span(f.span);
        let file_cstr = emitter.env.intern_cstr_ptr(&file_s);
        let fn_v = emitter.builder.ins().iconst(types::I64, fn_cstr);
        let file_v = emitter.builder.ins().iconst(types::I64, file_cstr);
        let line_v = emitter
            .builder
            .ins()
            .iconst(types::I64, f.span.line.max(1) as i64);
        emitter.call_3_void(emitter.env.rt.trace_push, fn_v, file_v, line_v);
    }

    let id_to_bb: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();

    let reach_copy = emitter.reachable.clone();
    for (pos, bi) in reach_copy.into_iter().enumerate() {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        let cbb = emitter.clif_blocks[&bid];
        emitter.live_unspilled_temps.clear();
        if pos > 0 {
            emitter.builder.switch_to_block(cbb);
            let bparams: Vec<Value> = emitter.builder.block_params(cbb).to_vec();
            for (bp, val) in bb.params.iter().zip(bparams.into_iter()) {
                emitter.val_map.insert(bp.val, val);
                if let Some(sp_name) = emitter.rc.spilled_owned_slots.get(&bp.val).cloned() {
                    emitter.emit_store_rc_into_slot(&sp_name, val);
                } else if !emitter.types.mixed_discard_bps.contains(&bp.val)
                    && emitter.rc.val_ownership.get(&bp.val) == Some(&ValOwnership::FreshOwned)
                {
                    emitter.live_unspilled_temps.push((bp.val, val));
                }
            }
        }

        // Release cross-block spilled `__mir_own_*` slots at their first-dead CFG frontier.
        if let Some(front_slots) = emitter.rc.spilled_frontier_drops.get(&bid).cloned() {
            for sname in front_slots {
                emitter.emit_drop_slot_now(&sname);
            }
        }

        let mut block_terminated = false;
        for (ii, inst) in bb.insts.iter().enumerate() {
            if emitter.emit_inst(bid, ii, inst)? {
                block_terminated = true;
                break;
            }
            if let Some((dst, _)) = taut_mir::verify::inst_def(inst)
                && let Some(&v) = emitter.val_map.get(&dst)
            {
                if emitter.rc.retain_on_def.contains(&dst) {
                    emitter.call_1_void(emitter.env.rt.rc_inc, v);
                }
                if !emitter.rc.zero_only_transfer_vals.contains(&dst) {
                    if let Some(sp_name) = emitter.rc.spilled_owned_slots.get(&dst).cloned() {
                        emitter.emit_store_rc_into_slot(&sp_name, v);
                    } else if emitter.rc.val_ownership.get(&dst) == Some(&ValOwnership::FreshOwned) {
                        emitter.live_unspilled_temps.push((dst, v));
                    }
                }
            }
            if let Some(delayed) = emitter.rc.delayed_slot_drops.get(&(bid, ii)).cloned() {
                for sname in delayed {
                    emitter.emit_drop_slot_now(&sname);
                }
            }
            if let Some(drops) = emitter.rc.drops_after_inst.get(&(bid, ii)).cloned() {
                for dv in drops {
                    emitter.live_unspilled_temps.retain(|(mv, _)| *mv != dv);
                    if let Some(&v) = emitter.val_map.get(&dv) {
                        emitter.call_1_void(emitter.env.rt.rc_dec, v);
                    }
                }
            }
        }
        if block_terminated {
            continue;
        }

        if let Some(drops) = emitter.rc.drops_before_term.get(&bid).cloned() {
            for dv in drops {
                emitter.live_unspilled_temps.retain(|(mv, _)| *mv != dv);
                if let Some(&v) = emitter.val_map.get(&dv) {
                    emitter.call_1_void(emitter.env.rt.rc_dec, v);
                }
            }
        }

        emitter.emit_terminator(bid, &bb.term, &id_to_bb)?;
    }

    emitter.emit_shared_epilogues();
    emitter.builder.seal_all_blocks();
    emitter.builder.finalize();
    Ok(())
}

impl<'a, 'b, 'e> MirJitEmitter<'a, 'b, 'e> {
    fn init_entry_slots(&mut self, entry_clif: ClifBlock) {
        let mut param_idx: BTreeMap<String, usize> = BTreeMap::new();
        for (i, p) in self.f.params.iter().enumerate() {
            param_idx.insert(p.name.clone(), i);
        }
        let zero = self.builder.ins().iconst(types::I64, 0);
        let slot_entries: Vec<(String, SlotOwnership)> = self
            .rc
            .slot_ownership
            .iter()
            .map(|(k, &v)| (k.clone(), v))
            .collect();

        // Allocate a single contiguous stack frame for all `exit_drop_slots` (excluding stack
        // arrays, inout params, and narrow addr-taken slots) so shared return/abort epilogues
        // release them via a compact loop without SSA phi blowup.
        let mut frame_slots: Vec<String> = Vec::new();
        for sname in &self.rc.exit_drop_slots {
            let own = self
                .rc
                .slot_ownership
                .get(sname)
                .copied()
                .unwrap_or(SlotOwnership::OwnedRc { init_from_param: false });
            if matches!(own, SlotOwnership::StackArray | SlotOwnership::InoutParam { .. }) {
                continue;
            }
            let is_buf_or_cstruct = matches!(
                self.types.slot_kinds.get(sname),
                Some(
                    MirValKind::Record {
                        is_c_struct: true,
                        ..
                    } | MirValKind::Bytes
                        | MirValKind::Text
                        | MirValKind::FixedArray(_)
                )
            );
            let is_addr_taken_scalar =
                self.types.addr_taken_locals.contains_key(sname) && !is_buf_or_cstruct;
            if !is_addr_taken_scalar {
                frame_slots.push(sname.clone());
            }
        }
        if !frame_slots.is_empty() {
            let byte_size = (frame_slots.len() * 8) as u32;
            let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                byte_size,
                3,
            ));
            for (idx, sname) in frame_slots.iter().enumerate() {
                let off = (idx * 8) as i32;
                self.exit_slot_offsets.insert(sname.clone(), off);
            }
            self.exit_slot_frame = Some((ss, frame_slots.len()));
        }

        for (sname, own) in slot_entries {
            if own == SlotOwnership::StackArray
                && let Some(MirValKind::FixedArray(meta)) = self.types.slot_kinds.get(&sname).cloned()
            {
                let (ss, obj_val, stride, data_off, is_comp) = self.emit_stack_array_slot(&meta);
                if let Some(&pidx) = param_idx.get(&sname) {
                    let pv = self.builder.block_params(entry_clif)[pidx];
                    let (_, total_bytes, _, _) =
                        stack_array_layout(&meta, self.env.records, self.env.layout_engine);
                    let src_dp = self.call_1(self.env.rt.cstruct_data_ptr, pv);
                    let dst_dp = self.builder.ins().stack_addr(types::I64, ss, data_off);
                    self.emit_memcpy_bytes(dst_dp, src_dp, total_bytes);
                }
                self.stack_array_slots
                    .insert(sname.clone(), (ss, meta, stride, data_off, is_comp));
                let var = self.builder.declare_var(types::I64);
                self.builder.def_var(var, obj_val);
                self.local_vars.insert(sname, var);
                continue;
            }

            let init_v = if let Some(&pidx) = param_idx.get(&sname) {
                let pv = self.builder.block_params(entry_clif)[pidx];
                if matches!(own, SlotOwnership::OwnedRc { init_from_param: true }) {
                    self.call_1(self.env.rt.rc_inc, pv)
                } else {
                    pv
                }
            } else {
                zero
            };

            let is_buf_or_cstruct = matches!(
                self.types.slot_kinds.get(&sname),
                Some(
                    MirValKind::Record {
                        is_c_struct: true,
                        ..
                    } | MirValKind::Bytes
                        | MirValKind::Text
                        | MirValKind::FixedArray(_)
                )
            );
            if let Some((width_bytes, signed, is_float)) =
                self.types.addr_taken_locals.get(&sname).copied()
                && !matches!(own, SlotOwnership::InoutParam { .. })
                && !is_buf_or_cstruct
            {
                let sz = (width_bytes as u32).max(1);
                let align_shift = sz.next_power_of_two().trailing_zeros().min(3) as u8;
                let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    sz.max(8),
                    align_shift.max(3),
                ));
                self.builder.ins().stack_store(init_v, ss, 0);
                self.addr_slots
                    .insert(sname.clone(), (ss, width_bytes, signed, is_float));
            }

            if let Some((ss, _)) = self.exit_slot_frame
                && let Some(&off) = self.exit_slot_offsets.get(&sname)
            {
                self.builder.ins().stack_store(init_v, ss, off);
                continue;
            }

            let var = self.builder.declare_var(types::I64);
            self.builder.def_var(var, init_v);
            self.local_vars.insert(sname, var);
        }

        let sp_names: Vec<String> = self.rc.spilled_owned_slots.values().cloned().collect();
        for sp_name in sp_names {
            if let Some((ss, _)) = self.exit_slot_frame
                && let Some(&off) = self.exit_slot_offsets.get(&sp_name)
            {
                self.builder.ins().stack_store(zero, ss, off);
                continue;
            }
            if !self.spilled_vars.contains_key(&sp_name) {
                let var = self.builder.declare_var(types::I64);
                self.builder.def_var(var, zero);
                self.spilled_vars.insert(sp_name, var);
            }
        }
    }

    pub(super) fn emit_stack_array_slot(
        &mut self,
        meta: &MirStackArrayMeta,
    ) -> (StackSlot, Value, usize, i32, bool) {
        let (stride, total_bytes, elem_align, is_comp) =
            stack_array_layout(meta, self.env.records, self.env.layout_engine);
        let payload_words = (total_bytes + 7).div_ceil(8).max(1);
        let align = elem_align.max(8);
        let (tag_val, hdr_words, pad_meta) = if align > 8 {
            let data_off = (40 + align - 1) & !(align - 1);
            let pad_bytes = data_off - 40;
            (
                26i64,
                data_off / 8,
                Some((pad_bytes as u64) | ((align as u64) << 32)),
            )
        } else {
            (12i64, 5usize, None)
        };
        let data_off = (hdr_words * 8) as i32;
        let alloc_bytes = ((hdr_words * 8) + total_bytes.max(8)) as u32;
        let align_shift = align.next_power_of_two().trailing_zeros().min(6) as u8;
        let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            alloc_bytes,
            align_shift,
        ));
        let v_rc = self.builder.ins().iconst(types::I64, -2);
        let v_tag = self.builder.ins().iconst(types::I64, tag_val);
        let v_len = self.builder.ins().iconst(types::I64, total_bytes as i64);
        let v_cap = self
            .builder
            .ins()
            .iconst(types::I64, ((hdr_words - 5) + payload_words) as i64);
        let v_mask = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().stack_store(v_rc, ss, 0);
        self.builder.ins().stack_store(v_tag, ss, 8);
        self.builder.ins().stack_store(v_len, ss, 16);
        self.builder.ins().stack_store(v_cap, ss, 24);
        self.builder.ins().stack_store(v_mask, ss, 32);
        if let Some(pmeta) = pad_meta {
            let v_pm = self.builder.ins().iconst(types::I64, pmeta as i64);
            self.builder.ins().stack_store(v_pm, ss, 40);
        }
        let obj = self.builder.ins().stack_addr(types::I64, ss, 0);
        (ss, obj, stride, data_off, is_comp)
    }

    pub(super) fn emit_memcpy_bytes(&mut self, dst_ptr: Value, src_ptr: Value, nbytes: usize) {
        if nbytes == 0 {
            return;
        }
        let flags = MemFlags::new();
        let mut off = 0usize;
        if nbytes <= 128 {
            while off + 8 <= nbytes {
                let w = self.builder.ins().load(types::I64, flags, src_ptr, off as i32);
                self.builder.ins().store(flags, w, dst_ptr, off as i32);
                off += 8;
            }
            while off < nbytes {
                let b = self.builder.ins().load(types::I8, flags, src_ptr, off as i32);
                self.builder.ins().store(flags, b, dst_ptr, off as i32);
                off += 1;
            }
            return;
        }
        let loop_blk = self.builder.create_block();
        let done_blk = self.builder.create_block();
        let ivar = self.builder.declare_var(types::I64);
        let z0 = self.builder.ins().iconst(types::I64, 0);
        self.builder.def_var(ivar, z0);
        self.builder.ins().jump(loop_blk, &[]);
        self.builder.switch_to_block(loop_blk);
        let idx = self.builder.use_var(ivar);
        let sp = self.builder.ins().iadd(src_ptr, idx);
        let dp = self.builder.ins().iadd(dst_ptr, idx);
        let w = self.builder.ins().load(types::I8, flags, sp, 0);
        self.builder.ins().store(flags, w, dp, 0);
        let nxt = self.builder.ins().iadd_imm(idx, 1);
        self.builder.def_var(ivar, nxt);
        let lim = self.builder.ins().iconst(types::I64, nbytes as i64);
        let more = self.builder.ins().icmp(IntCC::UnsignedLessThan, nxt, lim);
        self.builder.ins().brif(more, loop_blk, &[], done_blk, &[]);
        self.builder.switch_to_block(done_blk);
    }

    pub(super) fn emit_materialize_if_stack_cstruct(
        &mut self,
        obj: Value,
        total_bytes: usize,
        align: usize,
    ) -> Value {
        let rc = self.builder.ins().load(types::I64, MemFlags::new(), obj, 0);
        let neg2 = self.builder.ins().iconst(types::I64, -2);
        let is_stack = self.builder.ins().icmp(IntCC::Equal, rc, neg2);
        let mat_blk = self.builder.create_block();
        let done_blk = self.builder.create_block();
        self.builder.append_block_param(done_blk, types::I64);
        self.builder
            .ins()
            .brif(is_stack, mat_blk, &[], done_blk, &[obj.into()]);
        self.builder.switch_to_block(mat_blk);
        let heap_obj = self.call_cstruct_alloc(total_bytes, align);
        let src_dp = self.call_1(self.env.rt.cstruct_data_ptr, obj);
        let dst_dp = self.call_1(self.env.rt.cstruct_data_ptr, heap_obj);
        self.emit_memcpy_bytes(dst_dp, src_dp, total_bytes);
        self.builder.ins().jump(done_blk, &[heap_obj.into()]);
        self.builder.switch_to_block(done_blk);
        self.builder.block_params(done_blk)[0]
    }

    pub(super) fn emit_ensure_unique_cstruct_or_stack(&mut self, obj: Value) -> Value {
        let rc = self.builder.ins().load(types::I64, MemFlags::new(), obj, 0);
        let one = self.builder.ins().iconst(types::I64, 1);
        let is_shared = self
            .builder
            .ins()
            .icmp(IntCC::SignedGreaterThan, rc, one);
        let cow_blk = self.builder.create_block();
        let done_blk = self.builder.create_block();
        self.builder.append_block_param(done_blk, types::I64);
        self.builder
            .ins()
            .brif(is_shared, cow_blk, &[], done_blk, &[obj.into()]);
        self.builder.switch_to_block(cow_blk);
        let uniq = self.call_1(self.env.rt.rc_ensure_unique, obj);
        self.builder.ins().jump(done_blk, &[uniq.into()]);
        self.builder.switch_to_block(done_blk);
        self.builder.block_params(done_blk)[0]
    }

    /// Acquires an owned (+1) handle for `v` at `site`:
    /// - Moves directly if `move_sites` contains `(site, v)` or `slot_move_outs` moves its local slot.
    /// - Returns as-is for `Immortal` / `NonRc` (materializing stack-pinned `FixedArray` if escaping).
    /// - Otherwise emits `taut_rc_inc`.
    pub(super) fn emit_acquire_owned(
        &mut self,
        v: MirVal,
        site: ConsumeSite,
    ) -> Result<Value, String> {
        let raw = self.get_val(v)?;
        if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&v).cloned() {
            let (_, total_bytes, align, _) =
                stack_array_layout(&meta, self.env.records, self.env.layout_engine);
            return Ok(self.emit_materialize_if_stack_cstruct(raw, total_bytes, align));
        }
        let own = self
            .rc
            .val_ownership
            .get(&v)
            .copied()
            .unwrap_or(ValOwnership::NonRc);
        if matches!(own, ValOwnership::NonRc | ValOwnership::Immortal) {
            return Ok(raw);
        }
        if self.rc.move_sites.contains(&(site, v)) {
            self.live_unspilled_temps.retain(|(mv, _)| *mv != v);
            return Ok(raw);
        }
        if let Some(sname) = self.rc.slot_move_outs.get(&(site, v)).cloned() {
            let zero = self.builder.ins().iconst(types::I64, 0);
            self.emit_store_slot_raw(&sname, zero);
            return Ok(raw);
        }
        Ok(self.call_1(self.env.rt.rc_inc, raw))
    }

    pub(super) fn emit_load_slot_current(&mut self, sname: &str) -> Result<Value, String> {
        if let Some(&(ss, width_bytes, signed, is_float)) = self.addr_slots.get(sname) {
            let addr = self.builder.ins().stack_addr(types::I64, ss, 0);
            return Ok(self.emit_narrow_mem_load(addr, width_bytes, signed, is_float, false, false));
        }
        let own = self
            .rc
            .slot_ownership
            .get(sname)
            .copied()
            .unwrap_or(SlotOwnership::Scalar);
        if matches!(own, SlotOwnership::InoutParam { .. }) {
            let var = *self
                .local_vars
                .get(sname)
                .ok_or_else(|| format!("missing inout slot `{}` in `{}`", sname, self.f.name))?;
            let ptr = self.builder.use_var(var);
            return Ok(self.builder.ins().load(types::I64, MemFlags::new(), ptr, 0));
        }
        if let Some((ss, _)) = self.exit_slot_frame
            && let Some(&off) = self.exit_slot_offsets.get(sname)
        {
            return Ok(self.builder.ins().stack_load(types::I64, ss, off));
        }
        if let Some(&var) = self
            .local_vars
            .get(sname)
            .or_else(|| self.spilled_vars.get(sname))
        {
            return Ok(self.builder.use_var(var));
        }
        Ok(self.builder.ins().iconst(types::I64, 0))
    }

    pub(super) fn emit_store_slot_raw(&mut self, sname: &str, val: Value) {
        if let Some(&(ss, width_bytes, _, is_float)) = self.addr_slots.get(sname) {
            let addr = self.builder.ins().stack_addr(types::I64, ss, 0);
            self.emit_narrow_mem_store(addr, val, width_bytes, is_float, false);
            return;
        }
        let own = self
            .rc
            .slot_ownership
            .get(sname)
            .copied()
            .unwrap_or(SlotOwnership::Scalar);
        if matches!(own, SlotOwnership::InoutParam { .. }) {
            if let Some(&var) = self.local_vars.get(sname) {
                let ptr = self.builder.use_var(var);
                self.builder.ins().store(MemFlags::new(), val, ptr, 0);
            }
            return;
        }
        if let Some((ss, _)) = self.exit_slot_frame
            && let Some(&off) = self.exit_slot_offsets.get(sname)
        {
            self.builder.ins().stack_store(val, ss, off);
            return;
        }
        if let Some(&var) = self
            .local_vars
            .get(sname)
            .or_else(|| self.spilled_vars.get(sname))
        {
            self.builder.def_var(var, val);
        }
    }

    pub(super) fn emit_store_rc_into_slot(&mut self, sname: &str, new_val: Value) {
        let old = self.emit_load_slot_current(sname).unwrap_or_else(|_| {
            self.builder.ins().iconst(types::I64, 0)
        });
        self.emit_store_slot_raw(sname, new_val);
        self.call_1_void(self.env.rt.rc_dec, old);
    }

    pub(super) fn emit_drop_slot_now(&mut self, sname: &str) {
        let old = self.emit_load_slot_current(sname).unwrap_or_else(|_| {
            self.builder.ins().iconst(types::I64, 0)
        });
        let zero = self.builder.ins().iconst(types::I64, 0);
        self.emit_store_slot_raw(sname, zero);
        self.call_1_void(self.env.rt.rc_dec, old);
    }

    fn emit_inst(&mut self, bid: u32, ii: usize, inst: &MirInst) -> Result<bool, String> {
        match inst {
            MirInst::ConstInt { dst, val } => {
                let v = self.builder.ins().iconst(types::I64, *val);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstFloat { dst, val } => {
                let bits = if matches!(
                    self.types.val_kinds.get(dst),
                    Some(MirValKind::Scalar(MirType::Float32))
                ) {
                    (*val as f32).to_bits() as u64 as i64
                } else {
                    val.to_bits() as i64
                };
                let v = self.builder.ins().iconst(types::I64, bits);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstBool { dst, val } => {
                let v = self.builder.ins().iconst(types::I64, if *val { 1 } else { 0 });
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstUnit { dst } => {
                let v = self.builder.ins().iconst(types::I64, 0);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstText { dst, val } => {
                let ptr = self.env.intern_immortal_text_obj(val);
                let v = self.builder.ins().iconst(types::I64, ptr);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstCStr { dst, bytes } => {
                let boxed: Box<[u8]> = bytes.clone().into_boxed_slice();
                let ptr = boxed.as_ptr() as usize as i64;
                self.env.interned_strings.push(boxed);
                let v = self.builder.ins().iconst(types::I64, ptr);
                self.val_map.insert(*dst, v);
            }
            MirInst::LoadLocal { dst, name, .. } => {
                let v = self.emit_load_local(name)?;
                self.val_map.insert(*dst, v);
            }
            MirInst::StoreLocal { name, val } => {
                self.emit_store_local(bid, ii, name, *val)?;
            }
            MirInst::DropLocal { name } => {
                if self
                    .rc
                    .slot_ownership
                    .get(name)
                    .is_some_and(|o| o.drops_on_scope_exit())
                {
                    match self.rc.drop_local_actions.get(&(bid, ii)).copied() {
                        Some(DropLocalAction::ZeroOnlyTransfer(tv)) => {
                            let z = self.builder.ins().iconst(types::I64, 0);
                            self.emit_store_slot_raw(name, z);
                            if let Some(&v) = self.val_map.get(&tv) {
                                if let Some(sp_name) =
                                    self.rc.spilled_owned_slots.get(&tv).cloned()
                                {
                                    self.emit_store_rc_into_slot(&sp_name, v);
                                } else if self.rc.val_ownership.get(&tv)
                                    == Some(&ValOwnership::FreshOwned)
                                {
                                    self.live_unspilled_temps.push((tv, v));
                                }
                            }
                        }
                        Some(DropLocalAction::Skip) => {}
                        None => self.emit_drop_slot_now(name),
                    }
                }
            }
            MirInst::RcMove { .. } => {}
            MirInst::AddrOfLocal { dst, name, .. } => {
                let v = self.emit_addr_of_local(name)?;
                self.val_map.insert(*dst, v);
            }
            MirInst::MemLoad {
                dst,
                ptr,
                width_bytes,
                signed,
                is_float,
                is_bool,
                volatile,
            } => {
                let pv = self.get_val(*ptr)?;
                let v = self.emit_narrow_mem_load(
                    pv,
                    *width_bytes,
                    *signed,
                    *is_float,
                    *is_bool,
                    *volatile,
                );
                self.val_map.insert(*dst, v);
            }
            MirInst::MemStore {
                ptr,
                val,
                width_bytes,
                is_float,
                volatile,
            } => {
                let pv = self.get_val(*ptr)?;
                let vv = self.get_val(*val)?;
                self.emit_narrow_mem_store(pv, vv, *width_bytes, *is_float, *volatile);
            }
            MirInst::CastInt {
                dst,
                operand,
                bits,
                signed,
            } => {
                let ov = self.get_val(*operand)?;
                let res = self.emit_cast_int(ov, *bits, *signed);
                self.val_map.insert(*dst, res);
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                let res = self.emit_unary_op(*dst, op, *operand, *ty)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::BinOp {
                dst,
                op,
                lhs,
                rhs,
                ty,
                proved_no_overflow,
                proved_nonzero_div,
            } => {
                let res = self.emit_bin_op(
                    *dst,
                    op,
                    *lhs,
                    *rhs,
                    *ty,
                    *proved_no_overflow,
                    *proved_nonzero_div,
                )?;
                self.val_map.insert(*dst, res);
            }
            MirInst::AllocRecord {
                dst,
                record,
                fields,
                ..
            } => {
                let res = self.emit_alloc_record(bid, ii, record, fields)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::FieldLoad {
                dst,
                target,
                field,
                ..
            } => {
                let res = self.emit_field_load(*dst, *target, field)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::FieldStore {
                dst,
                target,
                field,
                val,
            } => {
                let res = self.emit_field_store(bid, ii, *target, field, *val)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::AllocEnum {
                dst,
                enum_name,
                variant,
                fields,
            } => {
                let res = self.emit_alloc_enum(bid, ii, enum_name, variant, fields)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::EnumTagEq {
                dst,
                target,
                variant,
            } => {
                let res = self.emit_enum_tag_eq(*target, variant)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::EnumFieldLoad {
                dst,
                target,
                index,
                ..
            } => {
                let tv = self.get_val(*target)?;
                let iv = self.builder.ins().iconst(types::I64, *index as i64);
                let res = self.call_2(self.env.rt.rc_get_field, tv, iv);
                self.val_map.insert(*dst, res);
            }
            MirInst::AllocTuple { dst, elems } => {
                let res = self.emit_alloc_tuple(bid, ii, elems)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::TupleLoad {
                dst,
                target,
                index,
                ..
            } => {
                let tv = self.get_val(*target)?;
                let iv = self.builder.ins().iconst(types::I64, *index as i64);
                let res = self.call_2(self.env.rt.rc_get_field, tv, iv);
                self.val_map.insert(*dst, res);
            }
            MirInst::AllocList { dst, elems } => {
                let res = self.emit_alloc_list(bid, ii, *dst, elems)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::LoadIndex {
                dst,
                target,
                index,
                proved_in_bounds,
                ..
            } => {
                let res = self.emit_load_index(*dst, *target, *index, *proved_in_bounds)?;
                self.val_map.insert(*dst, res);
            }
            MirInst::StoreIndex {
                target,
                index,
                val,
                proved_in_bounds,
            } => {
                self.emit_store_index(bid, ii, target, *index, *val, *proved_in_bounds)?;
            }
            MirInst::Call {
                dst, callee, args, ..
            } => {
                let (res, term) = self.emit_call(bid, ii, *dst, callee, args)?;
                self.val_map.insert(*dst, res);
                if term {
                    return Ok(true);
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
                let res = self.emit_method_call(
                    bid,
                    ii,
                    *dst,
                    *receiver,
                    method,
                    args,
                    inout_slot.as_deref(),
                    inout_field.as_ref().map(|(s, f)| (s.as_str(), f.as_str())),
                )?;
                self.val_map.insert(*dst, res);
            }
            MirInst::Trap { reason } => {
                if reason.contains("overflow") {
                    self.emit_trap_unwind(
                        self.env.rt.overflow_trap,
                        self.f.span.line.max(1) as i64,
                    );
                    return Ok(true);
                }
                let msg = self.env.intern_immortal_text_obj(reason);
                let mv = self.builder.ins().iconst(types::I64, msg);
                let file_s = self.env.source_file_for_span(self.f.span);
                let fptr = self.env.intern_cstr_ptr(&file_s);
                let fv = self.builder.ins().iconst(types::I64, fptr);
                let lv = self
                    .builder
                    .ins()
                    .iconst(types::I64, self.f.span.line.max(1) as i64);
                let _ = self.call_3(self.env.rt.rt_panic, mv, fv, lv);
                self.emit_drop_live_unspilled_temps();
                let ab = self.ensure_shared_abort_blk();
                self.builder.ins().jump(ab, &[]);
                return Ok(true);
            }
            MirInst::Unsupported { reason, .. } => {
                return Err(format!(
                    "unsupported MIR instruction in JIT function `{}`: {}",
                    self.f.name, reason
                ));
            }
        }
        Ok(false)
    }

    fn emit_edge_args(
        &mut self,
        bid: u32,
        edge_idx: u8,
        target_bid: u32,
        args: &[MirVal],
        id_to_bb: &BTreeMap<u32, usize>,
    ) -> Result<Vec<BlockArg>, String> {
        let tgt_params = id_to_bb
            .get(&target_bid)
            .map(|&idx| self.mfn.blocks[idx].params.as_slice())
            .unwrap_or(&[]);
        let mut out = Vec::with_capacity(args.len());
        for (pi, &a) in args.iter().enumerate() {
            let bp = tgt_params.get(pi);
            if bp.is_some_and(|p| self.types.mixed_discard_bps.contains(&p.val)) {
                let z = self.builder.ins().iconst(types::I64, 0);
                out.push(z.into());
            } else if bp.is_some_and(|p| self.types.is_val_rc(p.val)) {
                let owned = self.emit_acquire_owned(a, ConsumeSite::TermEdge(bid, edge_idx, pi))?;
                out.push(owned.into());
            } else {
                out.push(self.get_val(a)?.into());
            }
        }
        Ok(out)
    }

    fn edge_needs_acquire(
        &self,
        target_bid: u32,
        args: &[MirVal],
        id_to_bb: &BTreeMap<u32, usize>,
    ) -> bool {
        let tgt_params = id_to_bb
            .get(&target_bid)
            .map(|&idx| self.mfn.blocks[idx].params.as_slice())
            .unwrap_or(&[]);
        for (pi, _) in args.iter().enumerate() {
            if let Some(bp) = tgt_params.get(pi)
                && !self.types.mixed_discard_bps.contains(&bp.val)
                && self.types.is_val_rc(bp.val)
            {
                return true;
            }
        }
        false
    }

    fn emit_terminator(
        &mut self,
        bid: u32,
        term: &MirTerminator,
        id_to_bb: &BTreeMap<u32, usize>,
    ) -> Result<(), String> {
        let after_drops = self.rc.drops_after_term_acquire.get(&bid).cloned();
        match term {
            MirTerminator::Jump { target, args } => {
                let cargs = self.emit_edge_args(bid, 0, target.0, args, id_to_bb)?;
                if let Some(slots) = after_drops {
                    for sname in slots {
                        self.emit_drop_slot_now(&sname);
                    }
                }
                let tgt_cbb = self.clif_blocks[&target.0];
                self.builder.ins().jump(tgt_cbb, &cargs);
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let cv = self.get_val(*cond)?;
                let z = self.builder.ins().iconst(types::I64, 0);
                let c1 = self.builder.ins().icmp(IntCC::NotEqual, cv, z);
                let t_cbb = self.clif_blocks[&then_bb.0];
                let e_cbb = self.clif_blocks[&else_bb.0];
                let has_after = after_drops.as_ref().is_some_and(|v| !v.is_empty());
                let t_need = has_after || self.edge_needs_acquire(then_bb.0, then_args, id_to_bb);
                let e_need = has_after || self.edge_needs_acquire(else_bb.0, else_args, id_to_bb);
                if !t_need && !e_need {
                    let targs = self.emit_edge_args(bid, 0, then_bb.0, then_args, id_to_bb)?;
                    let eargs = self.emit_edge_args(bid, 1, else_bb.0, else_args, id_to_bb)?;
                    self.builder.ins().brif(c1, t_cbb, &targs, e_cbb, &eargs);
                } else {
                    let t_tramp = self.builder.create_block();
                    let e_tramp = self.builder.create_block();
                    self.builder.ins().brif(c1, t_tramp, &[], e_tramp, &[]);

                    self.builder.switch_to_block(t_tramp);
                    let targs = self.emit_edge_args(bid, 0, then_bb.0, then_args, id_to_bb)?;
                    if let Some(ref slots) = after_drops {
                        for sname in slots {
                            self.emit_drop_slot_now(sname);
                        }
                    }
                    self.builder.ins().jump(t_cbb, &targs);

                    self.builder.switch_to_block(e_tramp);
                    let eargs = self.emit_edge_args(bid, 1, else_bb.0, else_args, id_to_bb)?;
                    if let Some(ref slots) = after_drops {
                        for sname in slots {
                            self.emit_drop_slot_now(sname);
                        }
                    }
                    self.builder.ins().jump(e_cbb, &eargs);
                }
            }
            MirTerminator::Return(opt_v) => {
                let rv = if let Some(v) = opt_v {
                    if self.fn_returns_rc {
                        self.emit_acquire_owned(*v, ConsumeSite::TermReturn(bid))?
                    } else {
                        self.get_val(*v)?
                    }
                } else {
                    self.builder.ins().iconst(types::I64, 0)
                };
                let ep = self.ensure_shared_epilogue_blk();
                self.builder.ins().jump(ep, &[BlockArg::Value(rv)]);
            }
            MirTerminator::Unreachable => {
                self.builder.ins().trap(TrapCode::unwrap_user(1));
            }
        }
        Ok(())
    }
}
