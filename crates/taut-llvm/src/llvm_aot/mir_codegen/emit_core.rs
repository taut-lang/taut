//! Core Function, CFG, Alloca, Scalar/Memory/Drop Instruction & Terminator Emission
//! for Single-Source `taut-mir` -> LLVM 22 IR Codegen.

use super::opt_abi::{llvm_opt_unboxed_symbol, llvm_sret_symbol};
use super::opt_passes::MirOptPlan;
use super::rc::{ConsumeSite, DropLocalAction, MirRcPlan, SlotOwnership, ValOwnership};
use super::types::{MirFnTypeTable, MirValKind};
use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{BasicBlock, MirFunction, MirInst, MirTerminator, MirType, MirVal};

fn compute_reachable_blocks_and_preds(mfn: &MirFunction) -> (Vec<usize>, BTreeMap<u32, usize>) {
    let id_to_idx: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    let mut queue = VecDeque::new();
    if !mfn.blocks.is_empty() {
        visited.insert(0usize);
        queue.push_back(0usize);
    }
    while let Some(bi) = queue.pop_front() {
        order.push(bi);
        match &mfn.blocks[bi].term {
            MirTerminator::Jump { target, .. } => {
                if let Some(&ti) = id_to_idx.get(&target.0)
                    && visited.insert(ti)
                {
                    queue.push_back(ti);
                }
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                for tgt in [then_bb.0, else_bb.0] {
                    if let Some(&ti) = id_to_idx.get(&tgt)
                        && visited.insert(ti)
                    {
                        queue.push_back(ti);
                    }
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    let mut preds: BTreeMap<u32, usize> = BTreeMap::new();
    for &bi in &order {
        match &mfn.blocks[bi].term {
            MirTerminator::Jump { target, .. } => {
                *preds.entry(target.0).or_insert(0) += 1;
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                *preds.entry(then_bb.0).or_insert(0) += 1;
                *preds.entry(else_bb.0).or_insert(0) += 1;
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    (order, preds)
}

fn collect_fn_attr_suffix(f: &FnDecl) -> String {
    let mut fn_attrs = String::new();
    for attr in &f.attrs {
        if attr.name == "inline" {
            let mode = attr.args.first().and_then(|a| {
                a.value
                    .as_ident()
                    .or_else(|| taut_syntax::ast_helpers::expr_as_str_lit(&a.value))
            });
            match mode {
                Some("always") | None => fn_attrs.push_str(" alwaysinline"),
                Some("never") => fn_attrs.push_str(" noinline"),
                _ => {}
            }
        } else if attr.name == "cold" {
            fn_attrs.push_str(" cold");
        } else if attr.name == "codegen.naked" {
            fn_attrs.push_str(" naked");
        }
    }
    fn_attrs
}

pub(super) fn emit_fn_impl(
    f: &FnDecl,
    mfn: &MirFunction,
    is_user_pub_method: bool,
    sret_lay: Option<LlvmRecordLayout>,
    opt_unboxed_ret: bool,
    env: &mut MirCodegenEnv<'_>,
) -> Result<String, String> {
    let (reachable, block_pred_counts) = compute_reachable_blocks_and_preds(mfn);
    let types = MirFnTypeTable::analyze(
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
    let opt = MirOptPlan::analyze(
        f,
        mfn,
        &reachable,
        &types,
        env.records,
        env.sret_pod_fns,
        env.opt_unboxed_fns,
        env.opt_unboxed_methods,
        sret_lay.as_ref(),
        opt_unboxed_ret,
    );
    let rc = MirRcPlan::analyze(
        f,
        mfn,
        &reachable,
        &types,
        &opt,
        env.alias_bases,
        env.records,
        env.record_names,
        env.enum_names,
        env.fn_metas,
        env.pure_scalar_fns,
        env.extern_fns,
        env.stack_promotable_vars,
        sret_lay.is_some(),
    );

    let is_naked = taut_syntax::has_codegen_naked_attr(&f.attrs);
    let is_async_poll = f.attrs.iter().any(|a| a.name == "__taut_async_poll");
    let is_async_ctor = f.attrs.iter().any(|a| a.name == "__taut_async_ctor");
    let cur_fn_musttail = f
        .attrs
        .iter()
        .any(|a| matches!(a.name.as_str(), "codegen.musttail" | "musttail"));
    let cur_fn_preemptible =
        f.attrs.iter().any(|a| a.name == "sync.preemptible") || f.name.starts_with("__closure_");
    let fn_returns_rc = env
        .fn_metas
        .get(&f.name)
        .is_some_and(|m| m.returns_rc);
    let proofs = opt_proofs::ProofOptPlan::analyze(
        f,
        mfn,
        &reachable,
        &types,
        &opt,
        &rc,
        env,
        is_user_pub_method,
        is_naked,
        is_async_poll,
        is_async_ctor,
        cur_fn_preemptible,
        fn_returns_rc,
        sret_lay.as_ref(),
        opt_unboxed_ret,
    );

    let mut emitter = MirFnEmitter {
        f,
        mfn,
        env,
        types,
        opt,
        rc,
        proofs,
        fn_md_defs: Vec::new(),
        range_md_cache: BTreeMap::new(),
        vec_loop_md_id: None,
        reachable,
        block_pred_counts,
        skipped_switch_blocks: BTreeSet::new(),
        local_slots: BTreeMap::new(),
        stack_array_slots: BTreeMap::new(),
        stack_cstruct_slots: BTreeMap::new(),
        stack_pod_sret_slots: BTreeMap::new(),
        unboxed_opt_regs: BTreeMap::new(),
        fused_pod_load_ptrs: BTreeMap::new(),
        loop_pod_cache_slots: BTreeMap::new(),
        spilled_slots: BTreeMap::new(),
        val_regs: BTreeMap::new(),
        simd_vec_regs: BTreeMap::new(),
        const_texts: BTreeMap::new(),
        const_text_globals: BTreeMap::new(),
        async_slot_get_vals: BTreeSet::new(),
        entry_allocas: String::new(),
        code: String::with_capacity(mfn.blocks.len() * 256),
        tmp: 0,
        lbl: 0,
        slot_id: 0,
        cur_lbl: "entry".to_string(),
        active_arena_mark: None,
        no_cow_active: false,
        trace_active: false,
        cur_fn_musttail,
        cur_fn_preemptible,
        fn_returns_rc,
        is_async_poll,
        sret_out: sret_lay.as_ref().map(|l| ("%__sret_out".to_string(), l.clone())),
        opt_unboxed_ret,
        use_shared_ret_epilogue: false,
        ret_phi_edges: Vec::new(),
    };

    // 1. Pre-scan constants & `RcMove` aliases so SSA value names resolve in O(1) across blocks.
    let reachable_copy = emitter.reachable.clone();
    for &bi in &reachable_copy {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    emitter.val_regs.insert(*dst, val.to_string());
                }
                MirInst::ConstBool { dst, val } => {
                    emitter
                        .val_regs
                        .insert(*dst, if *val { "1" } else { "0" }.to_string());
                }
                MirInst::ConstUnit { dst } => {
                    emitter.val_regs.insert(*dst, "0".to_string());
                }
                MirInst::ConstFloat { dst, val } => {
                    let bits_str = if matches!(
                        emitter.types.val_kinds.get(dst),
                        Some(MirValKind::Scalar(MirType::Float32))
                    ) {
                        ((*val as f32).to_bits() as u32 as i64).to_string()
                    } else {
                        (val.to_bits() as i64).to_string()
                    };
                    emitter.val_regs.insert(*dst, bits_str);
                }
                MirInst::ConstText { dst, val } => {
                    emitter.const_texts.insert(*dst, val.clone());
                    let g = emitter.env.intern_string_global(val);
                    emitter.const_text_globals.insert(*dst, g);
                }
                MirInst::ConstCStr { dst, bytes } => {
                    let g = emitter.env.intern_cstr_global(bytes);
                    emitter.const_text_globals.insert(*dst, g);
                }
                MirInst::Call { dst, callee, .. } if callee == "__taut_async_slot_get" => {
                    emitter.async_slot_get_vals.insert(*dst);
                }
                _ => {}
            }
        }
    }

    // 2. Build parameter list and allocate entry-block local slots (`%v_<name>_<id>`).
    let mut param_list: Vec<String> = Vec::with_capacity(f.params.len() + 1);
    if sret_lay.is_some() {
        param_list.push("ptr noalias %__sret_out".to_string());
    }
    for (i, p) in f.params.iter().enumerate() {
        let arg_reg = format!("%arg_{}", i);
        param_list.push(format!("i64 {}", arg_reg));
        if !is_naked {
            emitter.slot_id += 1;
            let slot = format!("%v_{}_{}", sanitize(&p.name), emitter.slot_id);
            emitter
                .entry_allocas
                .push_str(&format!("  {} = alloca i64\n  store i64 0, ptr {}\n", slot, slot));
            emitter.local_slots.insert(p.name.clone(), slot.clone());
            // If an RC non-inout param is mutated inside the body, retain (+1) on entry so its
            // slot uniformly holds an owned reference!
            if matches!(
                emitter.rc.slot_ownership.get(&p.name),
                Some(SlotOwnership::OwnedRc {
                    init_from_param: true
                })
            ) {
                let inc = emitter.fresh_tmp();
                emitter.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_inc(i64 {})\n  store i64 {}, ptr {}\n",
                    inc, arg_reg, inc, slot
                ));
            } else {
                emitter
                    .code
                    .push_str(&format!("  store i64 {}, ptr {}\n", arg_reg, slot));
            }
        }
    }
    if !is_naked {
        let entry_assumes = emitter.proofs.entry_requires_assumes.clone();
        for (idx, lo, hi) in entry_assumes {
            let arg_reg = format!("%arg_{}", idx);
            emitter.emit_range_assume(&arg_reg, lo, hi);
        }
    }

    // Collect every non-param local name touched by the function (deterministic sorted order).
    let mut all_local_names: BTreeSet<String> = BTreeSet::new();
    for lname in mfn.local_types.keys() {
        all_local_names.insert(lname.clone());
    }
    for &bi in &reachable_copy {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. }
                | MirInst::DropLocal { name }
                | MirInst::StoreIndex { target: name, .. } => {
                    all_local_names.insert(name.clone());
                }
                MirInst::MethodCall {
                    inout_slot: Some(s),
                    ..
                } => {
                    all_local_names.insert(s.clone());
                }
                MirInst::MethodCall {
                    inout_field: Some((s, _)),
                    ..
                } => {
                    all_local_names.insert(s.clone());
                }
                _ => {}
            }
        }
    }
    for wbs in mfn.call_inout_writebacks.values() {
        for (_, s) in wbs {
            all_local_names.insert(s.clone());
        }
    }
    if !is_naked {
        for lname in all_local_names {
            if emitter.local_slots.contains_key(&lname) {
                continue;
            }
            if let Some(rname) = emitter.opt.stack_cstruct_locals.get(&lname).cloned()
                && let Some(cl) = emitter.env.records.get(&rname).and_then(|r| r.c_layout.as_ref())
            {
                let sz = cl.size.max(1);
                let align = cl.align.max(1);
                emitter.slot_id += 1;
                let slot = format!("%cstk_{}_{}", sanitize(&lname), emitter.slot_id);
                emitter.entry_allocas.push_str(&format!(
                    "  {} = alloca [{} x i8], align {}\n",
                    slot, sz, align
                ));
                emitter
                    .stack_cstruct_slots
                    .insert(lname, (slot, rname, sz, align));
                continue;
            }
            if let Some((_, lay)) = emitter.opt.stack_pod_sret_locals.get(&lname).cloned() {
                let nf = lay.fields.len().max(1);
                emitter.slot_id += 1;
                let slot = format!("%sret_{}_{}", sanitize(&lname), emitter.slot_id);
                emitter.entry_allocas.push_str(&format!(
                    "  {} = alloca [{} x i64], align 8\n",
                    slot, nf
                ));
                emitter.stack_pod_sret_slots.insert(lname, (slot, nf));
                continue;
            }
            emitter.slot_id += 1;
            let slot = format!("%v_{}_{}", sanitize(&lname), emitter.slot_id);
            emitter
                .entry_allocas
                .push_str(&format!("  {} = alloca i64\n  store i64 0, ptr {}\n", slot, slot));
            emitter.local_slots.insert(lname, slot);
        }
        // Allocate loop-level `(len, cap)` register cache slots for flat-POD `push` loops.
        let flat_loops_meta: Vec<(String, FlatPodLayout)> = emitter
            .opt
            .flat_pod_loops
            .iter()
            .map(|lp| (lp.list_local.clone(), lp.layout.clone()))
            .collect();
        for (lname, layout) in flat_loops_meta {
            emitter.slot_id += 1;
            let len_slot = format!("%fpod_len_{}", emitter.slot_id);
            let cap_slot = format!("%fpod_cap_{}", emitter.slot_id);
            emitter.entry_allocas.push_str(&format!(
                "  {} = alloca i64, align 8\n  {} = alloca i64, align 8\n",
                len_slot, cap_slot
            ));
            emitter
                .loop_pod_cache_slots
                .insert(lname, (len_slot, cap_slot, layout));
        }
        // Allocate synthetic entry-block owned slots for cross-block `FreshOwned` SSA values.
        let spilled_pairs: Vec<(MirVal, String)> = emitter
            .rc
            .spilled_owned_slots
            .iter()
            .map(|(v, s)| (*v, s.clone()))
            .collect();
        for (v, sname) in spilled_pairs {
            emitter.slot_id += 1;
            let slot = format!("%v_{}_{}", sanitize(&sname), emitter.slot_id);
            emitter
                .entry_allocas
                .push_str(&format!("  {} = alloca i64\n  store i64 0, ptr {}\n", slot, slot));
            emitter.local_slots.insert(sname, slot.clone());
            emitter.spilled_slots.insert(v, slot);
        }
    }

    // 3. Emit entry runtime hooks (arena, no_cow, trace, `__taut_init_drops`).
    if !is_naked && sret_lay.is_none() && !opt_unboxed_ret {
        if f.attrs.iter().any(|a| a.name == "mem.arena") {
            let am = emitter.fresh_tmp();
            emitter
                .code
                .push_str(&format!("  {} = call i64 @taut_arena_enter()\n", am));
            emitter.active_arena_mark = Some(am);
        }
        emitter.no_cow_active =
            !emitter.env.no_runtime && f.attrs.iter().any(|a| a.name == "mem.no_cow");
        if emitter.no_cow_active {
            let fn_p = emitter.emit_cstr_ptr_i64(&f.name);
            emitter
                .code
                .push_str(&format!("  call void @taut_no_cow_enter(i64 {})\n", fn_p));
        }
        let skip_trace = is_async_poll
            || is_async_ctor
            || emitter.proofs.elide_trace
            || f.name.starts_with("__")
            || f.attrs.iter().any(|a| {
                matches!(
                    a.name.as_str(),
                    "mem.no_heap" | "mem.fip" | "inline" | "codegen.musttail" | "musttail"
                )
            });
        emitter.trace_active = emitter.env.enable_trace && !skip_trace;
        if emitter.trace_active {
            let fn_p = emitter.emit_cstr_ptr_i64(&f.name);
            let file_s = emitter.env.source_file_for_span(f.span);
            let file_p = emitter.emit_cstr_ptr_i64(&file_s);
            emitter.code.push_str(&format!(
                "  call void @taut_trace_push(i64 {}, i64 {}, i64 {})\n",
                fn_p, file_p, f.span.line
            ));
        }
        if (f.name == "main" || f.is_test) && emitter.env.has_drops {
            emitter.code.push_str("  call void @__taut_init_drops()\n");
        }
    }
    let reachable_return_count = reachable_copy
        .iter()
        .filter(|&&bi| matches!(mfn.blocks[bi].term, MirTerminator::Return(_)))
        .count();
    emitter.use_shared_ret_epilogue = !is_naked
        && sret_lay.is_none()
        && !opt_unboxed_ret
        && reachable_return_count > 1
        && (!emitter.rc.exit_drop_slots.is_empty()
            || emitter.active_arena_mark.is_some()
            || emitter.no_cow_active
            || emitter.trace_active);

    // 4. Emit every reachable basic block with deferred phi-node patching.
    //    If entry block (bb0) has incoming back-edges (e.g. loop header at bb0), emit an explicit
    //    pre-entry bridge `br label %bb_0` so LLVM `entry:` never has predecessors!
    let bb0_has_preds = !reachable_copy.is_empty()
        && emitter
            .block_pred_counts
            .get(&mfn.blocks[0].id.0)
            .copied()
            .unwrap_or(0)
            > 0;
    if bb0_has_preds {
        let entry_tgt = format!("bb_{}", mfn.blocks[0].id.0);
        emitter
            .code
            .push_str(&format!("  br label %{}\n", entry_tgt));
    }

    let mut phi_edges: BTreeMap<(u32, usize), Vec<(String, String)>> = BTreeMap::new();
    let mut block_sections: Vec<(u32, String, String)> = Vec::with_capacity(reachable_copy.len());
    let mut entry_prefix = std::mem::take(&mut emitter.code);

    for &bi in &reachable_copy {
        let bb = &mfn.blocks[bi];
        if emitter.skipped_switch_blocks.contains(&bb.id.0) {
            continue;
        }
        let lbl = if bi == 0 && !bb0_has_preds {
            "entry".to_string()
        } else {
            format!("bb_{}", bb.id.0)
        };
        emitter.cur_lbl = lbl.clone();
        emitter.code.clear();

        // Spill any cross-block `FreshOwned` block parameters into their synthetic owned slots
        // right after the phi nodes at block entry!
        for bp in &bb.params {
            if emitter.spilled_slots.contains_key(&bp.val) {
                emitter.maybe_spill_fresh_owned(bp.val);
            }
        }
        // Release any cross-block spilled `__mir_own_*` slots whose liveness ended before `bb`!
        if let Some(front_drops) = emitter.rc.spilled_frontier_drops.get(&bb.id.0).cloned() {
            for sname in front_drops {
                if let Some(sptr) = emitter.local_slots.get(&sname).cloned() {
                    emitter.emit_drop_owned_slot_ptr(&sptr);
                }
            }
        }

        emitter.emit_block(bb, &mut phi_edges, bb0_has_preds)?;
        let body = std::mem::take(&mut emitter.code);
        block_sections.push((bb.id.0, lbl, body));
    }

    // 5. Assemble final function body, inserting resolved `phi i64` instructions at top of each block.
    let mut full_body = String::with_capacity(entry_prefix.len() + 1024);
    if !is_naked {
        full_body.push_str(&emitter.entry_allocas);
    }
    full_body.push_str(&entry_prefix);
    entry_prefix.clear();

    let id_to_bb: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();

    for (bid, lbl, body) in block_sections {
        if lbl != "entry" {
            full_body.push_str(&format!("{}:\n", lbl));
        }
        if let Some(&bi) = id_to_bb.get(&bid) {
            for (pi, bp) in mfn.blocks[bi].params.iter().enumerate() {
                if let Some(incoming) = phi_edges.get(&(bid, pi))
                    && !incoming.is_empty()
                {
                    let pairs: Vec<String> = incoming
                        .iter()
                        .map(|(pred_lbl, reg)| format!("[ {}, %{} ]", reg, pred_lbl))
                        .collect();
                    full_body.push_str(&format!(
                        "  %mv_{} = phi i64 {}\n",
                        bp.val.0,
                        pairs.join(", ")
                    ));
                } else {
                    full_body.push_str(&format!("  %mv_{} = add i64 0, 0\n", bp.val.0));
                }
            }
        }
        full_body.push_str(&body);
    }
    if emitter.use_shared_ret_epilogue && !emitter.ret_phi_edges.is_empty() {
        emitter.code.clear();
        emitter.cur_lbl = "__mir_ret_epilogue".to_string();
        let pairs: Vec<String> = emitter
            .ret_phi_edges
            .iter()
            .map(|(pred_lbl, reg)| format!("[ {}, %{} ]", reg, pred_lbl))
            .collect();
        emitter.code.push_str(&format!(
            "  %__mir_ret_val = phi i64 {}\n",
            pairs.join(", ")
        ));
        emitter.emit_exit_cleanup();
        if let Some((lo, hi)) = emitter.proofs.ret_ensures_range {
            emitter.emit_range_assume("%__mir_ret_val", lo, hi);
        }
        let dbg = if emitter.env.debug_sp_id.is_some() {
            emitter.env.dbg_suffix_for_line(f.body.span.line as u32)
        } else {
            String::new()
        };
        emitter
            .code
            .push_str(&format!("  ret i64 %__mir_ret_val{}\n", dbg));
        full_body.push_str("__mir_ret_epilogue:\n");
        full_body.push_str(&emitter.code);
    }

    // 6. Propagate DWARF v5 `!dbg` metadata to every `call` inside `!DISubprogram` functions.
    let sp_dbg = if sret_lay.is_none() && !opt_unboxed_ret {
        emitter.env.debug_sp_id.map(|id| format!(" !dbg !{}", id))
    } else {
        None
    };
    if sp_dbg.is_some() {
        let default_loc = emitter.env.dbg_suffix_for_line(f.span.line as u32);
        let mut cur_dbg = default_loc;
        let mut fixed = String::with_capacity(full_body.len() + 256);
        for line in full_body.lines() {
            if let Some(pos) = line.rfind(", !dbg !") {
                cur_dbg = line[pos..].to_string();
                fixed.push_str(line);
            } else if line.contains("call ") && !cur_dbg.is_empty() {
                fixed.push_str(line);
                fixed.push_str(&cur_dbg);
            } else {
                fixed.push_str(line);
            }
            fixed.push('\n');
        }
        full_body = fixed;
    }

    // 7. Assemble `define` header.
    let (ret_ty_ir, fn_sym, linkage) = if sret_lay.is_some() {
        let link = if emitter.env.cross_unit_linkage {
            "hidden "
        } else {
            "internal "
        };
        ("void", llvm_sret_symbol(&f.name), link)
    } else if opt_unboxed_ret {
        let link = if emitter.env.cross_unit_linkage {
            "hidden "
        } else {
            "internal "
        };
        ("{ i1, i64 }", llvm_opt_unboxed_symbol(&f.name), link)
    } else {
        let link = if (f.name == "main" && !emitter.env.lib_export_mode)
            || f.is_test
            || is_user_pub_method
            || taut_syntax::has_codegen_used_attr(&f.attrs)
        {
            ""
        } else if emitter.env.cross_unit_linkage {
            "hidden "
        } else {
            "internal "
        };
        ("i64", format!("taut_fn_{}", sanitize(&f.name)), link)
    };
    let mut fn_attrs = collect_fn_attr_suffix(f);
    let pure_attrs = opt_proofs::finalize_pure_llvm_attrs(
        &emitter.proofs,
        &fn_sym,
        &full_body,
        emitter.env.checked_overflow,
        emitter.env.no_runtime,
    );
    fn_attrs.push_str(pure_attrs);
    let cpu_attr = if emitter.env.target_cpu_attr {
        " #0"
    } else {
        ""
    };
    let sec_attr = if sret_lay.is_none() && !opt_unboxed_ret {
        taut_syntax::codegen_link_section_attr(&f.attrs)
            .map(|s| {
                let norm = normalize_llvm_link_section(s, emitter.env.target_is_macho, false);
                format!(" section \"{}\"", norm)
            })
            .unwrap_or_default()
    } else {
        String::new()
    };
    let mir_banner = if sret_lay.is_none() && !opt_unboxed_ret {
        "; lowered from single-source taut-mir\n"
    } else {
        ""
    };
    let md_tail = emitter.fn_md_defs.concat();
    Ok(format!(
        "{}define {}{} @{}({}){}{}{}{} {{\nentry:\n{}}}\n{}",
        mir_banner,
        linkage,
        ret_ty_ir,
        fn_sym,
        param_list.join(", "),
        fn_attrs,
        cpu_attr,
        sec_attr,
        sp_dbg.unwrap_or_default(),
        full_body,
        md_tail
    ))
}

impl<'a, 'b, 'e> MirFnEmitter<'a, 'b, 'e> {
    fn target_bb_label(&self, bb_id: u32, bb0_has_preds: bool) -> String {
        if bb_id == 0 && !bb0_has_preds {
            "entry".to_string()
        } else {
            format!("bb_{}", bb_id)
        }
    }

    /// Returns `true` if jumping to `bb_id` passing a value at block-param `arg_idx`
    /// trivially returns that value (possibly through chained `if`/`match` merge blocks)
    /// with zero side effects or RC drops.
    fn is_trivial_return_forward(&self, mut bb_id: u32, mut arg_idx: usize) -> bool {
        for _ in 0..8 {
            let Some(bb) = self.mfn.blocks.iter().find(|b| b.id.0 == bb_id) else {
                return false;
            };
            let Some(bp) = bb.params.get(arg_idx) else {
                return false;
            };
            let mut cur_val = bp.val;
            let mut ii = 0;
            while ii < bb.insts.len() {
                match &bb.insts[ii] {
                    MirInst::RcMove { .. } => {
                        ii += 1;
                    }
                    MirInst::DropLocal { name } => {
                        if self
                            .rc
                            .slot_ownership
                            .get(name)
                            .copied()
                            .is_some_and(SlotOwnership::drops_on_scope_exit)
                            && !matches!(
                                self.rc.drop_local_actions.get(&(bb_id, ii)),
                                Some(DropLocalAction::Skip)
                            )
                        {
                            return false;
                        }
                        ii += 1;
                    }
                    MirInst::StoreLocal { name, val }
                        if *val == cur_val
                            && !self
                                .rc
                                .slot_ownership
                                .get(name)
                                .copied()
                                .is_some_and(SlotOwnership::is_owned_rc_cell) =>
                    {
                        if let Some(MirInst::LoadLocal {
                            dst,
                            name: load_name,
                            ..
                        }) = bb.insts.get(ii + 1)
                            && load_name == name
                        {
                            cur_val = *dst;
                            ii += 2;
                        } else {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            match &bb.term {
                MirTerminator::Return(Some(rv)) if *rv == cur_val => return true,
                MirTerminator::Jump { target, args } => {
                    let Some(pos) = args.iter().position(|&a| a == cur_val) else {
                        return false;
                    };
                    bb_id = target.0;
                    arg_idx = pos;
                }
                _ => return false,
            }
        }
        false
    }

    fn emit_block(
        &mut self,
        bb: &BasicBlock,
        phi_edges: &mut BTreeMap<(u32, usize), Vec<(String, String)>>,
        bb0_has_preds: bool,
    ) -> Result<(), String> {
        let bid = bb.id.0;
        let is_naked = taut_syntax::has_codegen_naked_attr(&self.f.attrs);

        // Pre-detect `@codegen.musttail` tail-call pattern: last non-drop/move inst is a direct
        // `MirInst::Call { dst, .. }` whose `dst` is returned directly or forwarded through a
        // trivial return-forwarding merge chain (`if` / `match` tail arms).
        let tail_ret_val: Option<MirVal> = match &bb.term {
            MirTerminator::Return(Some(ret_v)) => Some(*ret_v),
            MirTerminator::Jump { target, args } if args.len() == 1 => {
                if self.is_trivial_return_forward(target.0, 0) {
                    Some(args[0])
                } else {
                    None
                }
            }
            _ => None,
        };
        let musttail_call_idx: Option<usize> = if self.cur_fn_musttail
            && self.sret_out.is_none()
            && !self.opt_unboxed_ret
            && self.active_arena_mark.is_none()
            && !self.no_cow_active
            && !self.trace_active
            && let Some(ret_v) = tail_ret_val
        {
            bb.insts
                .iter()
                .rposition(|inst| !matches!(inst, MirInst::RcMove { .. } | MirInst::DropLocal { .. }))
                .filter(|&idx| {
                    let tail_drops_safe = bb.insts[idx + 1..].iter().enumerate().all(|(off, ti)| {
                        match ti {
                            MirInst::DropLocal { name } => {
                                !self
                                    .rc
                                    .slot_ownership
                                    .get(name)
                                    .copied()
                                    .is_some_and(SlotOwnership::drops_on_scope_exit)
                                    || matches!(
                                        self.rc.drop_local_actions.get(&(bid, idx + 1 + off)),
                                        Some(DropLocalAction::Skip)
                                    )
                            }
                            _ => true,
                        }
                    });
                    if let MirInst::Call { dst, callee, args, .. } = &bb.insts[idx] {
                        *dst == ret_v && tail_drops_safe && self.can_emit_musttail_call(callee, args)
                    } else {
                        false
                    }
                })
        } else {
            None
        };

        for (ii, inst) in bb.insts.iter().enumerate() {
            if Some(ii) == musttail_call_idx {
                if let MirInst::Call { callee, args, .. } = inst {
                    // Run any remaining `DropLocal` statements before `musttail call`!
                    for tail_inst in &bb.insts[ii + 1..] {
                        if let MirInst::DropLocal { name } = tail_inst {
                            self.emit_drop_local_by_name(name);
                        }
                    }
                    self.emit_musttail_call_and_ret(callee, args)?;
                    return Ok(());
                }
            }
            match inst {
                MirInst::ConstInt { .. }
                | MirInst::ConstFloat { .. }
                | MirInst::ConstBool { .. }
                | MirInst::ConstUnit { .. }
                | MirInst::RcMove { .. } => {}
                MirInst::ConstText { dst, .. } | MirInst::ConstCStr { dst, .. } => {
                    let gname = self
                        .const_text_globals
                        .get(dst)
                        .cloned()
                        .ok_or_else(|| format!("missing interned string global for %{}", dst.0))?;
                    self.code.push_str(&format!(
                        "  %mv_{} = ptrtoint ptr @{} to i64\n",
                        dst.0, gname
                    ));
                }
                MirInst::Trap { reason } => {
                    let line = self.f.span.line;
                    let trap_sym = if reason.contains("overflow") {
                        "@taut_rt_overflow_trap"
                    } else {
                        "@taut_rt_assert_fail"
                    };
                    self.code.push_str(&format!(
                        "  call void {}(i64 {})\n  unreachable\n",
                        trap_sym, line
                    ));
                    return Ok(());
                }
                MirInst::DropLocal { name } => {
                    match self.rc.drop_local_actions.get(&(bid, ii)).copied() {
                        Some(DropLocalAction::ZeroOnlyTransfer) => {
                            self.emit_zero_slot_cell(name);
                        }
                        Some(DropLocalAction::Skip) => {}
                        None => {
                            self.emit_drop_local_by_name(name);
                        }
                    }
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    self.emit_load_local(*dst, name)?;
                }
                MirInst::StoreLocal { name, val } => {
                    self.emit_store_local(bid, ii, name, *val)?;
                }
                MirInst::AddrOfLocal { dst, name, .. } => {
                    self.emit_addr_of_local(*dst, name)?;
                }
                MirInst::MemLoad {
                    dst,
                    ptr,
                    width_bytes,
                    signed,
                    is_bool,
                    volatile,
                    ..
                } => {
                    self.emit_mem_load_inst(*dst, *ptr, *width_bytes, *signed, *is_bool, *volatile);
                }
                MirInst::MemStore {
                    ptr,
                    val,
                    width_bytes,
                    volatile,
                    ..
                } => {
                    self.emit_mem_store_inst(*ptr, *val, *width_bytes, *volatile);
                }
                MirInst::UnaryOp {
                    dst,
                    op,
                    operand,
                    ty,
                } => {
                    self.emit_unary_op(*dst, op, *operand, *ty)?;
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
                    self.emit_bin_op(
                        *dst,
                        op,
                        *lhs,
                        *rhs,
                        *ty,
                        *proved_no_overflow,
                        *proved_nonzero_div,
                    )?;
                }
                MirInst::CastInt {
                    dst,
                    operand,
                    bits,
                    signed,
                } => {
                    let op_r = self.val_reg(*operand);
                    if *bits == 64 {
                        self.code
                            .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, op_r));
                    } else {
                        let tr = self.fresh_tmp();
                        let ext = if *signed { "sext" } else { "zext" };
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i{}\n  %mv_{} = {} i{} {} to i64\n",
                            tr, op_r, bits, dst.0, ext, bits, tr
                        ));
                    }
                }
                MirInst::AllocRecord {
                    dst,
                    record,
                    fields,
                    reuse_from,
                    ..
                } => {
                    self.emit_alloc_record(bid, ii, *dst, record, fields, reuse_from.as_deref())?;
                }
                MirInst::FieldLoad {
                    dst,
                    target,
                    field,
                    ..
                } => {
                    self.emit_field_load(*dst, *target, field)?;
                }
                MirInst::FieldStore {
                    dst,
                    target,
                    field,
                    val,
                } => {
                    self.emit_field_store(bid, ii, *dst, *target, field, *val)?;
                }
                MirInst::AllocTuple { dst, elems } => {
                    self.emit_alloc_tuple(bid, ii, *dst, elems)?;
                }
                MirInst::TupleLoad {
                    dst, target, index, ..
                } => {
                    let tr = self.val_reg(*target);
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                        dst.0, tr, index
                    ));
                }
                MirInst::AllocEnum {
                    dst,
                    enum_name,
                    variant,
                    fields,
                } => {
                    self.emit_alloc_enum(bid, ii, *dst, enum_name, variant, fields)?;
                }
                MirInst::EnumTagEq {
                    dst,
                    target,
                    variant,
                } => {
                    self.emit_enum_tag_eq(*dst, *target, variant)?;
                }
                MirInst::EnumFieldLoad {
                    dst, target, index, ..
                } => {
                    if *index == 0
                        && let Some((_, pay_reg)) = self.unboxed_opt_regs.get(target).cloned()
                    {
                        self.code.push_str(&format!(
                            "  %mv_{} = add i64 {}, 0\n",
                            dst.0, pay_reg
                        ));
                    } else {
                        let tr = self.val_reg(*target);
                        self.code.push_str(&format!(
                            "  %mv_{} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                            dst.0, tr, index
                        ));
                    }
                }
                MirInst::AllocList { dst, elems } => {
                    self.emit_alloc_list(bid, ii, *dst, elems)?;
                }
                MirInst::LoadIndex {
                    dst,
                    target,
                    index,
                    proved_in_bounds,
                } => {
                    self.emit_load_index(*dst, *target, *index, *proved_in_bounds)?;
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
                    self.emit_call(bid, ii, *dst, callee, args)?;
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
                    self.emit_method_call(
                        bid,
                        ii,
                        *dst,
                        *receiver,
                        method,
                        args,
                        inout_slot.as_deref(),
                        inout_field.as_ref(),
                    )?;
                }
                MirInst::Unsupported { reason, .. } => {
                    return Err(format!("unsupported MIR instruction in `{}`: {}", self.f.name, reason));
                }
            }
            // Retain promoted borrows (`retain_on_def`) and spill cross-block `FreshOwned` results!
            if let Some(dst) = mir_inst_dst(inst) {
                if self.rc.retain_on_def.contains(&dst) {
                    let dr = self.val_reg(dst);
                    let inc = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = call i64 @__tn_rc_inc(i64 {})\n", inc, dr));
                }
                if self.spilled_slots.contains_key(&dst) {
                    self.maybe_spill_fresh_owned(dst);
                }
            }
            // Drop single-block `FreshOwned` temporaries whose lifetime ended at `ii`.
            self.emit_drops_after_inst(bid, ii);
            // Drop any `DropLocal` slots deferred until immediately after `ii`.
            if let Some(dslots) = self.rc.delayed_slot_drops.get(&(bid, ii)).cloned() {
                for sname in dslots {
                    self.emit_drop_local_by_name(&sname);
                }
            }
        }

        // Emit any zero-use `FreshOwned` drops scheduled right before the terminator.
        if let Some(drops) = self.rc.drops_before_term.get(&bid).cloned() {
            for dv in drops {
                let dr = self.val_reg(dv);
                self.code
                    .push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", dr));
            }
        }

        // Emit terminator.
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                // Cooperative M:N preemption check on loop backedges in `@sync.preemptible` / `__closure_*` fns.
                if self.cur_fn_preemptible
                    && !self.is_async_poll
                    && !self.env.no_runtime
                    && target.0 <= bid
                {
                    self.emit_sync_preempt_check();
                }
                let acquired = self.emit_edge_args(bid, 0, target.0, args);
                if let Some(dslots) = self.rc.drops_after_term_acquire.get(&bid).cloned() {
                    for sname in dslots {
                        self.emit_drop_local_by_name(&sname);
                    }
                }
                self.emit_flat_pod_loop_edge_ops(bid, target.0);
                for (pi, reg) in acquired.into_iter().enumerate() {
                    phi_edges
                        .entry((target.0, pi))
                        .or_default()
                        .push((self.cur_lbl.clone(), reg));
                }
                let tgt_lbl = self.target_bb_label(target.0, bb0_has_preds);
                if self.proofs.vectorizable_loop_backedges.contains(&(bid, target.0)) {
                    let loop_md = self.intern_vec_loop_md();
                    self.code
                        .push_str(&format!("  br label %{}, !llvm.loop !{}\n", tgt_lbl, loop_md));
                } else {
                    self.code.push_str(&format!("  br label %{}\n", tgt_lbl));
                }
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let has_deferred_term_drops = self
                    .rc
                    .drops_after_term_acquire
                    .get(&bid)
                    .is_some_and(|v| !v.is_empty());
                let then_loop_edge = self.has_flat_pod_loop_edge_ops(bid, then_bb.0);
                let else_loop_edge = self.has_flat_pod_loop_edge_ops(bid, else_bb.0);
                if !has_deferred_term_drops
                    && !then_loop_edge
                    && !else_loop_edge
                    && self.opt.flat_pod_loops.iter().all(|lp| !lp.body_bbs.contains(&bid))
                    && then_args.is_empty()
                    && else_args.is_empty()
                    && let Some((scrut_val, cases, default_bb, absorbed)) =
                        self.try_collect_switch_chain(bb, *cond, then_bb.0, else_bb.0)
                {
                    for ab in absorbed {
                        self.skipped_switch_blocks.insert(ab);
                    }
                    let sr = self.val_reg(scrut_val);
                    let def_lbl = self.target_bb_label(default_bb, bb0_has_preds);
                    self.code
                        .push_str(&format!("  switch i64 {}, label %{} [\n", sr, def_lbl));
                    for (k, tgt) in cases {
                        let t_lbl = self.target_bb_label(tgt, bb0_has_preds);
                        self.code.push_str(&format!("    i64 {}, label %{}\n", k, t_lbl));
                    }
                    self.code.push_str("  ]\n");
                } else {
                    let cr = self.val_reg(*cond);
                    let c1 = self.fresh_tmp();
                    let need_then_edge = has_deferred_term_drops
                        || then_loop_edge
                        || self.edge_needs_rc_work(then_bb.0, then_args)
                        || (self.cur_fn_preemptible
                            && !self.is_async_poll
                            && !self.env.no_runtime
                            && then_bb.0 <= bid);
                    let need_else_edge = has_deferred_term_drops
                        || else_loop_edge
                        || self.edge_needs_rc_work(else_bb.0, else_args)
                        || (self.cur_fn_preemptible
                            && !self.is_async_poll
                            && !self.env.no_runtime
                            && else_bb.0 <= bid);
                    let t_real = self.target_bb_label(then_bb.0, bb0_has_preds);
                    let e_real = self.target_bb_label(else_bb.0, bb0_has_preds);
                    let t_jump = if need_then_edge {
                        self.fresh_lbl("br_t")
                    } else {
                        t_real.clone()
                    };
                    let e_jump = if need_else_edge {
                        self.fresh_lbl("br_e")
                    } else {
                        e_real.clone()
                    };
                    if !need_then_edge {
                        for (pi, a) in then_args.iter().enumerate() {
                            phi_edges
                                .entry((then_bb.0, pi))
                                .or_default()
                                .push((self.cur_lbl.clone(), self.val_reg(*a)));
                        }
                    }
                    if !need_else_edge {
                        for (pi, a) in else_args.iter().enumerate() {
                            phi_edges
                                .entry((else_bb.0, pi))
                                .or_default()
                                .push((self.cur_lbl.clone(), self.val_reg(*a)));
                        }
                    }
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n",
                        c1, cr, c1, t_jump, e_jump
                    ));
                    if need_then_edge {
                        self.code.push_str(&format!("{}:\n", t_jump));
                        self.cur_lbl = t_jump;
                        if self.cur_fn_preemptible
                            && !self.is_async_poll
                            && !self.env.no_runtime
                            && then_bb.0 <= bid
                        {
                            self.emit_sync_preempt_check();
                        }
                        let acquired = self.emit_edge_args(bid, 0, then_bb.0, then_args);
                        if let Some(dslots) = self.rc.drops_after_term_acquire.get(&bid).cloned() {
                            for sname in dslots {
                                self.emit_drop_local_by_name(&sname);
                            }
                        }
                        self.emit_flat_pod_loop_edge_ops(bid, then_bb.0);
                        for (pi, reg) in acquired.into_iter().enumerate() {
                            phi_edges
                                .entry((then_bb.0, pi))
                                .or_default()
                                .push((self.cur_lbl.clone(), reg));
                        }
                        self.code.push_str(&format!("  br label %{}\n", t_real));
                    }
                    if need_else_edge {
                        self.code.push_str(&format!("{}:\n", e_jump));
                        self.cur_lbl = e_jump;
                        if self.cur_fn_preemptible
                            && !self.is_async_poll
                            && !self.env.no_runtime
                            && else_bb.0 <= bid
                        {
                            self.emit_sync_preempt_check();
                        }
                        let acquired = self.emit_edge_args(bid, 1, else_bb.0, else_args);
                        if let Some(dslots) = self.rc.drops_after_term_acquire.get(&bid).cloned() {
                            for sname in dslots {
                                self.emit_drop_local_by_name(&sname);
                            }
                        }
                        self.emit_flat_pod_loop_edge_ops(bid, else_bb.0);
                        for (pi, reg) in acquired.into_iter().enumerate() {
                            phi_edges
                                .entry((else_bb.0, pi))
                                .or_default()
                                .push((self.cur_lbl.clone(), reg));
                        }
                        self.code.push_str(&format!("  br label %{}\n", e_real));
                    }
                }
            }
            MirTerminator::Return(opt_v) => {
                self.emit_flush_flat_pod_loops_on_return(bid);
                if is_naked {
                    self.code.push_str("  unreachable\n");
                } else if let Some((sret_ptr, sret_lay)) = self.sret_out.clone() {
                    if let Some(v) = *opt_v
                        && let Some((_, fields)) = self.opt.fused_pod_allocs.get(&v).cloned()
                    {
                        // Zero-alloc fused `sret` return: write fields directly into `%__sret_out`!
                        for (fi, fl) in sret_lay.fields.iter().enumerate() {
                            let fv = fields
                                .iter()
                                .find(|(fnm, _)| fnm == &fl.name)
                                .map(|(_, fval)| self.val_reg(*fval))
                                .unwrap_or_else(|| "0".to_string());
                            let dp = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                                dp, sret_ptr, fi, fv, dp
                            ));
                        }
                    } else {
                        let rv = opt_v
                            .map(|v| self.val_reg(v))
                            .unwrap_or_else(|| "0".to_string());
                        // Copy fields out of returned record handle into `%__sret_out`!
                        for fi in 0..sret_lay.fields.len() {
                            let fv = self.fresh_tmp();
                            let dp = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                fv, rv, fi
                            ));
                            let fval = if ((sret_lay.rc_mask >> fi) & 1) != 0 {
                                let inc = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 @__tn_rc_inc(i64 {})\n",
                                    inc, fv
                                ));
                                inc
                            } else {
                                fv
                            };
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                                dp, sret_ptr, fi, fval, dp
                            ));
                        }
                        if let Some(v) = *opt_v
                            && self.rc.val_ownership.get(&v) == Some(&ValOwnership::FreshOwned)
                            && self.rc.move_sites.contains(&(ConsumeSite::TermReturn(bid), v))
                        {
                            self.code
                                .push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", rv));
                        }
                    }
                    self.emit_exit_cleanup();
                    self.code.push_str("  ret void\n");
                } else if self.opt_unboxed_ret {
                    let s1 = if let Some(v) = *opt_v
                        && let Some((is_some, pay_v)) = self.opt.direct_opt_ret_allocs.get(&v).copied()
                    {
                        // Zero-alloc fused `Option[Scalar]` return!
                        let pv = pay_v
                            .map(|x| self.val_reg(x))
                            .unwrap_or_else(|| "0".to_string());
                        let s0 = self.fresh_tmp();
                        let s1 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = insertvalue {{ i1, i64 }} undef, i1 {}, 0\n  {} = insertvalue {{ i1, i64 }} {}, i64 {}, 1\n",
                            s0, if is_some { "true" } else { "false" }, s1, s0, pv
                        ));
                        s1
                    } else {
                        let rv = opt_v
                            .map(|v| self.val_reg(v))
                            .unwrap_or_else(|| "0".to_string());
                        let tag = self.fresh_tmp();
                        let is_some = self.fresh_tmp();
                        let some_l = self.fresh_lbl("optu_some");
                        let done_l = self.fresh_lbl("optu_done");
                        let pay_s = self.fresh_tmp();
                        let pay = self.fresh_tmp();
                        let s0 = self.fresh_tmp();
                        let s1 = self.fresh_tmp();
                        let cur_b = self.cur_lbl.clone();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_rc_tag(i64 {})\n  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n  br label %{}\n{}:\n  {} = phi i64 [ 0, %{} ], [ {}, %{} ]\n  {} = insertvalue {{ i1, i64 }} undef, i1 {}, 0\n  {} = insertvalue {{ i1, i64 }} {}, i64 {}, 1\n",
                            tag, rv, is_some, tag, TAG_SOME, is_some, some_l, done_l,
                            some_l, pay_s, rv, done_l,
                            done_l, pay, cur_b, pay_s, some_l,
                            s0, is_some, s1, s0, pay
                        ));
                        self.cur_lbl = done_l;
                        if let Some(v) = *opt_v
                            && self.rc.val_ownership.get(&v) == Some(&ValOwnership::FreshOwned)
                            && self.rc.move_sites.contains(&(ConsumeSite::TermReturn(bid), v))
                        {
                            self.code
                                .push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", rv));
                        }
                        s1
                    };
                    self.emit_exit_cleanup();
                    self.code.push_str(&format!("  ret {{ i1, i64 }} {}\n", s1));
                } else if self.use_shared_ret_epilogue {
                    let rv = match *opt_v {
                        Some(v) => {
                            if self.fn_returns_rc {
                                self.emit_acquire_owned(v, ConsumeSite::TermReturn(bid))
                            } else {
                                self.val_reg(v)
                            }
                        }
                        None => "0".to_string(),
                    };
                    self.ret_phi_edges.push((self.cur_lbl.clone(), rv));
                    self.code.push_str("  br label %__mir_ret_epilogue\n");
                } else {
                    let rv = match *opt_v {
                        Some(v) => {
                            if self.fn_returns_rc {
                                self.emit_acquire_owned(v, ConsumeSite::TermReturn(bid))
                            } else {
                                self.val_reg(v)
                            }
                        }
                        None => "0".to_string(),
                    };
                    self.emit_exit_cleanup();
                    if let Some((lo, hi)) = self.proofs.ret_ensures_range {
                        self.emit_range_assume(&rv, lo, hi);
                    }
                    let dbg = if self.env.debug_sp_id.is_some() {
                        let line = opt_v
                            .map(|v| self.val_line(v) as u32)
                            .unwrap_or(self.f.body.span.line as u32);
                        self.env.dbg_suffix_for_line(line)
                    } else {
                        String::new()
                    };
                    self.code.push_str(&format!("  ret i64 {}{}\n", rv, dbg));
                }
            }
            MirTerminator::Unreachable => {
                self.code.push_str("  unreachable\n");
            }
        }
        Ok(())
    }

    fn edge_needs_rc_work(&self, target_bid: u32, args: &[MirVal]) -> bool {
        let Some(tbb) = self.mfn.blocks.iter().find(|b| b.id.0 == target_bid) else {
            return false;
        };
        tbb.params.iter().zip(args.iter()).any(|(bp, _)| self.types.is_val_rc(bp.val))
    }

    fn emit_edge_args(
        &mut self,
        from_bid: u32,
        edge_idx: u8,
        target_bid: u32,
        args: &[MirVal],
    ) -> Vec<String> {
        let bp_info: Vec<(bool, bool)> = self
            .mfn
            .blocks
            .iter()
            .find(|b| b.id.0 == target_bid)
            .map(|tbb| {
                tbb.params
                    .iter()
                    .map(|bp| {
                        (
                            self.types.is_val_rc(bp.val),
                            self.types.mixed_discard_bps.contains(&bp.val),
                        )
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut out = Vec::with_capacity(args.len());
        for (pi, &a) in args.iter().enumerate() {
            let (is_rc, is_discard) = bp_info.get(pi).copied().unwrap_or((false, false));
            if is_discard {
                out.push("0".to_string());
            } else if is_rc {
                let owned = self.emit_acquire_owned(a, ConsumeSite::TermEdge(from_bid, edge_idx, pi));
                out.push(owned);
            } else {
                out.push(self.val_reg(a));
            }
        }
        out
    }

    fn emit_sync_preempt_check(&mut self) {
        let pf = self.fresh_tmp();
        let nz = self.fresh_tmp();
        let slow = self.fresh_lbl("preempt_slow");
        let cont = self.fresh_lbl("preempt_cont");
        self.code.push_str(&format!(
            "  {} = load atomic i32, ptr @taut_preempt_flag monotonic, align 4\n  {} = icmp ne i32 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_sched_preempt_point()\n  br label %{}\n{}:\n",
            pf, nz, pf, nz, slow, cont, slow, cont, cont
        ));
        self.cur_lbl = cont;
    }

}

fn mir_inst_dst(inst: &MirInst) -> Option<MirVal> {
    match inst {
        MirInst::ConstInt { dst, .. }
        | MirInst::ConstFloat { dst, .. }
        | MirInst::ConstBool { dst, .. }
        | MirInst::ConstText { dst, .. }
        | MirInst::ConstCStr { dst, .. }
        | MirInst::ConstUnit { dst }
        | MirInst::LoadLocal { dst, .. }
        | MirInst::UnaryOp { dst, .. }
        | MirInst::BinOp { dst, .. }
        | MirInst::LoadIndex { dst, .. }
        | MirInst::CastInt { dst, .. }
        | MirInst::AllocRecord { dst, .. }
        | MirInst::AllocEnum { dst, .. }
        | MirInst::EnumTagEq { dst, .. }
        | MirInst::EnumFieldLoad { dst, .. }
        | MirInst::AllocTuple { dst, .. }
        | MirInst::TupleLoad { dst, .. }
        | MirInst::AllocList { dst, .. }
        | MirInst::FieldLoad { dst, .. }
        | MirInst::FieldStore { dst, .. }
        | MirInst::Call { dst, .. }
        | MirInst::MethodCall { dst, .. }
        | MirInst::AddrOfLocal { dst, .. }
        | MirInst::MemLoad { dst, .. }
        | MirInst::Unsupported { dst, .. } => Some(*dst),
        MirInst::StoreLocal { .. }
        | MirInst::StoreIndex { .. }
        | MirInst::RcMove { .. }
        | MirInst::DropLocal { .. }
        | MirInst::MemStore { .. }
        | MirInst::Trap { .. } => None,
    }
}
