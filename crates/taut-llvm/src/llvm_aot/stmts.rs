use super::*;

impl<'a> LlvmFnGen<'a> {
    pub(super) fn emit_async_fn(&mut self, f: &FnDecl) -> Result<String, String> {
        let fn_ret_tys: BTreeMap<String, Option<TypeExpr>> = self
            .fn_metas
            .iter()
            .map(|(k, m)| (k.clone(), m.ret_ty.clone()))
            .collect();
        let cfg = crate::async_cfg::build_async_cfg(
            f,
            self.alias_bases,
            self.record_names,
            self.enum_names,
            self.enum_tags,
            &fn_ret_tys,
        );
        let fn_returns_rc = f
            .ret_ty
            .as_ref()
            .is_some_and(|t| self.type_is_rc(t));
        self.fn_returns_rc = fn_returns_rc;
        self.fn_ret_ty = f.ret_ty.clone();
        self.var_types = cfg.var_types.clone();
        self.owned_rc_vars = cfg.rc_vars.clone();
        self.borrowed_rc_vars.clear();
        let sname = sanitize(&f.name);

        let mut ctor_params = Vec::new();
        let mut ctor_body = String::new();
        if !cfg.rc_mask_words.is_empty() {
            let gname = self.intern_rcmask_global(&cfg.rc_mask_words);
            ctor_body.push_str(&format!(
                "  %pp = ptrtoint ptr @taut_fn_{}__poll to i64\n  %bm = ptrtoint ptr @{} to i64\n  %fr = call i64 @taut_async_frame_alloc_overflow(i64 {}, i64 %pp, i64 %bm)\n",
                sname, gname, cfg.total_slots
            ));
        } else {
            ctor_body.push_str(&format!(
                "  %pp = ptrtoint ptr @taut_fn_{}__poll to i64\n  %fr = call i64 @taut_async_frame_alloc(i64 {}, i64 %pp)\n",
                sname, cfg.total_slots
            ));
            if cfg.rc_mask != 0 {
                ctor_body.push_str(&format!(
                    "  call void @__tn_rc_set_rc_mask(i64 %fr, i64 {})\n",
                    cfg.rc_mask as i64
                ));
            }
        }
        for (i, p) in f.params.iter().enumerate() {
            ctor_params.push(format!("i64 %arg_{}", i));
            if cfg.rc_vars.contains(&p.name) {
                ctor_body.push_str(&format!(
                    "  %inc_{} = call i64 @__tn_rc_inc(i64 %arg_{})\n",
                    i, i
                ));
            }
            ctor_body.push_str(&format!(
                "  call void @__tn_slot_set_prim(i64 %fr, i64 {}, i64 %arg_{})\n",
                cfg.frame_slots[&p.name], i
            ));
        }
        ctor_body.push_str("  ret i64 %fr\n");
        let linkage = if self.cross_unit_linkage { "hidden " } else { "internal " };
        let attr_suffix = if self.target_cpu_attr { " #0" } else { "" };
        let ctor_ir = format!(
            "define {}i64 @taut_fn_{}({}){} {{\nentry:\n{}}}\n\n",
            linkage,
            sname,
            ctor_params.join(", "),
            attr_suffix,
            ctor_body
        );

        for (vname, &slot) in &cfg.frame_slots {
            let vp = self.ensure_var_slot(vname);
            let lv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_slot_get(i64 %frame, i64 {})\n  store i64 {}, ptr {}\n",
                lv, slot, lv, vp
            ));
        }
        let cur_st = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = call i64 @__tn_slot_get(i64 %frame, i64 0)\n", cur_st));

        let mut poll_states: BTreeMap<usize, (i64, String)> = BTreeMap::new();
        let mut next_poll_state = 1i64;
        for (bi, blk) in cfg.blocks.iter().enumerate() {
            if matches!(blk.term, crate::async_cfg::AsyncCfgTerm::Await { .. }) {
                poll_states.insert(bi, (next_poll_state, format!("st_poll_{}", bi)));
                next_poll_state += 1;
            }
        }
        let done_lbl = "st_done".to_string();

        // Save entry frame-slot loads + state load; emit switch AFTER lowering all CFG blocks
        // so stackless loop back-edge preemption states can register direct resume targets.
        let entry_setup_code = std::mem::take(&mut self.code);
        self.async_preempt_ctx = Some(AsyncPreemptCtx {
            frame_slots: cfg.frame_slots.clone(),
            next_state_id: next_poll_state,
            extra_switch_cases: Vec::new(),
        });

        for (bi, blk) in cfg.blocks.iter().enumerate() {
            self.code.push_str(&format!("st_bb_{}:\n", bi));
            self.terminated = false;
            let sync_blk = Block {
                stmts: blk.stmts.clone(),
                tail: None,
                span: f.span,
            };
            let _ = self.lower_block(&sync_blk, BlockMode::Discarded, None)?;
            if self.terminated {
                continue;
            }
            match &blk.term {
                crate::async_cfg::AsyncCfgTerm::Goto(target) => {
                    self.code.push_str(&format!("  br label %st_bb_{}\n", target));
                }
                crate::async_cfg::AsyncCfgTerm::PreemptBackEdge(target) => {
                    let tgt = format!("st_bb_{}", target);
                    self.emit_async_stackless_preempt_backedge(&tgt);
                }
                crate::async_cfg::AsyncCfgTerm::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    let mut ctemps = Vec::new();
                    let cv = self.lower_expr_borrowed(cond, &mut ctemps)?;
                    if !self.terminated {
                        self.flush_temps(&ctemps);
                        let cmp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %st_bb_{}, label %st_bb_{}\n",
                            cmp, cv, cmp, then_bb, else_bb
                        ));
                    }
                }
                crate::async_cfg::AsyncCfgTerm::Await {
                    child_expr,
                    bind_var,
                    next_bb,
                } => {
                    let (pstate, plbl) = &poll_states[&bi];
                    for (vname, &slot) in &cfg.frame_slots {
                        let vp = self.var_ptrs[vname].clone();
                        let lv = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = load i64, ptr {}\n  call void @__tn_slot_set_prim(i64 %frame, i64 {}, i64 {})\n",
                            lv, vp, slot, lv
                        ));
                    }
                    let cframe = self.lower_expr_owned(child_expr, None)?;
                    if self.terminated {
                        continue;
                    }
                    self.code.push_str(&format!(
                        "  call void @__tn_slot_set_prim(i64 %frame, i64 3, i64 {})\n  call void @__tn_slot_set_prim(i64 %frame, i64 0, i64 {})\n  br label %{}\n",
                        cframe, pstate, plbl
                    ));

                    self.code.push_str(&format!("{}:\n", plbl));
                    self.terminated = false;
                    let cf = self.fresh_tmp();
                    let rdy = self.fresh_tmp();
                    let cmp = self.fresh_tmp();
                    let pend_l = self.fresh_lbl("pend");
                    let res_l = self.fresh_lbl("res");
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_slot_get(i64 %frame, i64 3)\n  {} = call i64 @taut_async_poll_frame(i64 {})\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n",
                        cf, rdy, cf, cmp, rdy, cmp, res_l, pend_l
                    ));
                    self.code.push_str(&format!("{}:\n  ret i64 0\n", pend_l));
                    self.code.push_str(&format!("{}:\n", res_l));
                    let cres = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 2)\n  call void @__tn_rc_dec(i64 {})\n  call void @__tn_slot_set_prim(i64 %frame, i64 3, i64 0)\n",
                        cres, cf, cf
                    ));
                    if let Some(bname) = bind_var {
                        let slot = cfg.frame_slots[bname];
                        let vp = self.var_ptrs[bname].clone();
                        if cfg.rc_vars.contains(bname) {
                            let old_v = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = load i64, ptr {}\n  call void @__tn_slot_set_prim(i64 %frame, i64 {}, i64 {})\n  store i64 {}, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                                old_v, vp, slot, cres, cres, vp, old_v
                            ));
                        } else {
                            self.code.push_str(&format!(
                                "  call void @__tn_slot_set_prim(i64 %frame, i64 {}, i64 {})\n  store i64 {}, ptr {}\n",
                                slot, cres, cres, vp
                            ));
                        }
                    }
                    self.code.push_str(&format!("  br label %st_bb_{}\n", next_bb));
                }
                crate::async_cfg::AsyncCfgTerm::Return(val_opt) => {
                    let fval = match val_opt {
                        Some(e) => {
                            if fn_returns_rc {
                                self.lower_expr_owned(e, f.ret_ty.as_ref())?
                            } else {
                                let mut temps = Vec::new();
                                let v = self.lower_expr_borrowed(e, &mut temps)?;
                                if !self.terminated {
                                    self.flush_temps(&temps);
                                }
                                v
                            }
                        }
                        None => "0".to_string(),
                    };
                    if self.terminated {
                        continue;
                    }
                    for (vname, &slot) in &cfg.frame_slots {
                        let vp = self.var_ptrs[vname].clone();
                        let lv = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = load i64, ptr {}\n  call void @__tn_slot_set_prim(i64 %frame, i64 {}, i64 {})\n",
                            lv, vp, slot, lv
                        ));
                    }
                    self.code.push_str(&format!(
                        "  call void @__tn_slot_set_prim(i64 %frame, i64 2, i64 {})\n  call void @__tn_slot_set_prim(i64 %frame, i64 0, i64 -1)\n  ret i64 1\n",
                        fval
                    ));
                }
            }
        }

        let actx = self.async_preempt_ctx.take().expect("async_preempt_ctx active");
        let blocks_code = std::mem::take(&mut self.code);
        let mut switch_ir = format!("  switch i64 {}, label %{} [\n", cur_st, done_lbl);
        switch_ir.push_str("    i64 0, label %st_bb_0\n");
        for (pstate, plbl) in poll_states.values() {
            switch_ir.push_str(&format!("    i64 {}, label %{}\n", pstate, plbl));
        }
        for (rstate, rlbl) in &actx.extra_switch_cases {
            switch_ir.push_str(&format!("    i64 {}, label %{}\n", rstate, rlbl));
        }
        switch_ir.push_str("  ]\n");
        switch_ir.push_str(&format!("{}:\n  ret i64 1\n", done_lbl));

        let poll_ir = format!(
            "define {}i64 @taut_fn_{}__poll(i64 %frame){} {{\nentry:\n{}{}{}{}}}\n",
            linkage, sname, attr_suffix, self.entry_allocas, entry_setup_code, switch_ir, blocks_code
        );
        Ok(format!("{}{}", ctor_ir, poll_ir))
    }

    fn emit_async_stackless_preempt_backedge(&mut self, target_lbl: &str) {
        let Some(actx) = self.async_preempt_ctx.as_mut() else {
            self.code.push_str(&format!("  br label %{}\n", target_lbl));
            return;
        };
        let resume_st = actx.next_state_id;
        actx.next_state_id += 1;
        actx.extra_switch_cases.push((resume_st, target_lbl.to_string()));
        let frame_slots = actx.frame_slots.clone();

        let pf = self.fresh_tmp();
        let need = self.fresh_tmp();
        let chk_l = self.fresh_lbl("apchk");
        let yield_l = self.fresh_lbl("apyield");
        let sp = self.fresh_tmp();
        let do_y = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = load atomic i32, ptr @taut_preempt_flag monotonic, align 4\n  {} = icmp ne i32 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @taut_async_should_preempt()\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
            pf, need, pf, need, chk_l, target_lbl,
            chk_l, sp, do_y, sp, do_y, yield_l, target_lbl,
            yield_l
        ));
        for (vname, slot) in &frame_slots {
            if let Some(vp) = self.var_ptrs.get(vname).cloned() {
                let lv = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  call void @__tn_slot_set_prim(i64 %frame, i64 {}, i64 {})\n",
                    lv, vp, slot, lv
                ));
            }
        }
        self.code.push_str(&format!(
            "  call void @__tn_slot_set_prim(i64 %frame, i64 3, i64 0)\n  call void @__tn_slot_set_prim(i64 %frame, i64 0, i64 {})\n  ret i64 0\n",
            resume_st
        ));
    }

    pub(super) fn load_ident_val(&mut self, s: &str) -> Result<String, String> {
        if let Some(slot) = self.var_ptrs.get(s).cloned() {
            if self.inout_vars.contains(s) {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                let v = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                    ai, slot, ap, ai, v, ap
                ));
                Ok(v)
            } else {
                let v = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = load i64, ptr {}\n", v, slot));
                Ok(v)
            }
        } else if let Some((gsym, _, _, _)) = self.static_globals.get(s) {
            let v = self.fresh_tmp();
            self.code
                .push_str(&format!("  {} = load i64, ptr @{}, align 8\n", v, gsym));
            Ok(v)
        } else {
            Err(format!("undefined variable `{}` in LLVM codegen", s))
        }
    }

    pub(super) fn lower_block(
        &mut self,
        blk: &Block,
        mode: BlockMode,
        expected_tail_ty: Option<&TypeExpr>,
    ) -> Result<String, String> {
        let saved = self.save_lexical();
        let scope_idx = self.rc_scopes.len();
        self.rc_scopes.push(Vec::new());
        self.stack_rc_scopes.push(Vec::new());

        let mut last = "0".to_string();
        for (stmt_idx, stmt) in blk.stmts.iter().enumerate() {
            if self.terminated {
                break;
            }
            if scope_idx == 0 {
                if let Some(hoist_vars) = self.pending_inout_unique_hoists.remove(&stmt_idx) {
                    for pname in hoist_vars {
                        if self.inout_vars.contains(&pname) {
                            if let Some(slot) = self.var_ptrs.get(&pname).cloned() {
                                let ai = self.fresh_tmp();
                                let ap = self.fresh_tmp();
                                let cur = self.fresh_tmp();
                                let u = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !14\n  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  store i64 {}, ptr {}, align 8, !tbaa !14\n  call void @__tn_assume_unique(i64 {})\n",
                                    ai, slot, ap, ai, cur, ap, u, cur, u, ap, u
                                ));
                                self.always_unique_vars.insert(pname);
                            }
                        }
                    }
                }
            }
            match stmt {
                Stmt::Let {
                    name, ty, value, is_mut, span, ..
                } => {
                    // Unboxed discarded `Option[Scalar]` call: `let _ = m.remove(k)` / `let _ = xs.pop()` -> ZERO heap alloc!
                    if name == "_" {
                        if let ExprKind::Call { callee, args } = &value.kind {
                            if let ExprKind::Ident(fname) = &callee.kind {
                                if self.opt_unboxed_fns.contains(fname) {
                                    let _ = self.emit_direct_call_common(
                                        fname,
                                        args,
                                        DirectCallMode::OptUnboxed,
                                    )?;
                                    continue;
                                }
                            }
                        }
                    }
                    let effective_ty = ty.clone().unwrap_or_else(|| self.infer_expr_type(value));
                    // Value-Layout Stack Promotion: non-escaping immutable small POD record bound
                    // from a `RecordLit`, an `__sret` call, or a flat `List[PodRecord]` index ->
                    // entry-block stack `TautObj` (`rc = -2`) with ZERO heap allocation & ZERO RC!
                    if !*is_mut && name != "_" && !self.fn_calls_freeze {
                        if let Some(layout) = self.pod_record_elem_info(&effective_ty) {
                            let rhs_supports_stack = matches!(&value.kind, ExprKind::RecordLit { .. })
                                || matches!(
                                    &value.kind,
                                    ExprKind::Call { callee, .. }
                                    if matches!(&callee.kind, ExprKind::Ident(fname) if self.sret_pod_fns.get(fname).is_some_and(|l| l.tag == layout.tag && l.fields.len() == layout.fields.len()))
                                )
                                || matches!(
                                    &value.kind,
                                    ExprKind::Index { target, .. }
                                    if self.flat_pod_record_list_info(&self.infer_expr_type(target)).is_some_and(|l| l.tag == layout.tag && l.fields.len() == layout.fields.len())
                                );
                            if rhs_supports_stack
                                && (self.cur_stack_promotable.contains(name)
                                    || local_pod_is_stack_safe(
                                        name,
                                        &blk.stmts[stmt_idx + 1..],
                                        blk.tail.as_deref(),
                                        self.non_escaping_pod_params,
                                        &self.var_types,
                                        self.records,
                                        self.alias_bases,
                                    ))
                            {
                                let (obj, fields_ptr, stk_arr, nwords) =
                                    self.emit_alloc_stack_pod_record(&layout);
                                self.emit_eval_pod_into_fields_ptr(value, &fields_ptr, &layout)?;
                                if self.terminated {
                                    break;
                                }
                                let slot = self.fresh_var_slot(name);
                                let dbg = self.dbg_suffix(*span);
                                self.code.push_str(&format!(
                                    "  store i64 {}, ptr {}{}\n",
                                    obj, slot, dbg
                                ));
                                self.var_types.insert(name.clone(), effective_ty);
                                self.owned_rc_vars.remove(name);
                                self.borrowed_rc_vars.insert(name.clone());
                                self.stack_promoted_locals.insert(name.clone());
                                self.stack_record_allocas
                                    .insert(name.clone(), (stk_arr, nwords));
                                continue;
                            }
                        }
                    }
                    // Mutable Unique Record Stack Promotion (`rc = 1` on stack, RC fields dec'd at scope exit):
                    // Provably non-escaping local records (`Deque`, `MinHeap`, `Rng`, `Map`, etc.) bound from a
                    // `RecordLit` or `__sret` ctor live in an entry-block stack `alloca`, enabling LLVM SROA to
                    // promote their header fields (`buf`, `head`, `count`, `state`, ...) directly into CPU registers!
                    if name != "_" && self.fresh_heap_unique_vars.contains(name) {
                        let base_ty = resolve_alias_ty(&effective_ty, self.alias_bases);
                        if let TypeExpr::Named { name: rname, .. } = base_ty {
                            if let Some(layout) = self.records.get(&rname).cloned() {
                                if layout.c_layout.is_none()
                                    && !layout.has_drop
                                    && !layout.fields.is_empty()
                                    && layout.fields.len() <= 8
                                    && layout.rc_mask != (RC_MASK_ALL as i64)
                                {
                                    let rhs_supports_sret = matches!(&value.kind, ExprKind::RecordLit { .. })
                                        || matches!(
                                            &value.kind,
                                            ExprKind::Call { callee, .. }
                                            if matches!(&callee.kind, ExprKind::Ident(fname) if self.sret_pod_fns.get(fname).is_some_and(|l| l.tag == layout.tag && l.fields.len() == layout.fields.len()))
                                        );
                                    if rhs_supports_sret {
                                        let (obj, fields_ptr) =
                                            self.emit_alloc_stack_unique_record(&layout);
                                        self.emit_eval_pod_into_fields_ptr(
                                            value,
                                            &fields_ptr,
                                            &layout,
                                        )?;
                                        if self.terminated {
                                            break;
                                        }
                                        let slot = self.fresh_var_slot(name);
                                        let dbg = self.dbg_suffix(*span);
                                        self.code.push_str(&format!(
                                            "  store i64 {}, ptr {}{}\n",
                                            obj, slot, dbg
                                        ));
                                        self.var_types.insert(name.clone(), effective_ty);
                                        self.owned_rc_vars.remove(name);
                                        self.borrowed_rc_vars.insert(name.clone());
                                        if layout.rc_mask != 0 {
                                            if let Some(sc) = self.stack_rc_scopes.last_mut() {
                                                sc.push((slot, layout));
                                            }
                                        }
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    // True Zero-Heap Stack `[T; N]` for scalar/POD fixed-size arrays (`alloca { [5 x i64], [N x elem_ty] }`):
                    // ZERO Perceus heap `malloc`, ZERO RC traffic, full value semantics (memcpy on value copy),
                    // safe automatic materialization on function return/escape!
                    if name != "_"
                        && let Some((elem_ty, alen, stride, false)) = self.array_layout(&effective_ty)
                        && alen > 0
                        && alen * stride <= 65536
                    {
                        let (stka, data_ptr, obj, elem_ir, hdr_words) =
                            self.emit_stack_array_alloca(&elem_ty, alen, stride);
                        self.emit_init_fixed_array_into_ptr(&data_ptr, value, &elem_ty, alen, stride)?;
                        if self.terminated {
                            break;
                        }
                        let slot = self.fresh_var_slot(name);
                        let dbg = self.dbg_suffix(*span);
                        self.code.push_str(&format!(
                            "  store i64 {}, ptr {}{}\n",
                            obj, slot, dbg
                        ));
                        self.var_types.insert(name.clone(), effective_ty);
                        self.owned_rc_vars.remove(name);
                        self.borrowed_rc_vars.insert(name.clone());
                        self.stack_promoted_locals.insert(name.clone());
                        let arr_count = if self.llvm_stack_array_elem_ty(&elem_ty).is_some() {
                            alen
                        } else {
                            (alen * stride).max(1)
                        };
                        self.stack_array_allocas
                            .insert(name.clone(), (stka, elem_ir, arr_count, stride, hdr_words));
                        continue;
                    }
                    // Stack-promote non-escaping C-layout (`@ffi.repr(C)` / `@ffi.packed` / `@mem.align` / `@mem.packed`) locals
                    // whose only uses are direct field reads/writes, inline array element accesses, or direct `ptr_of`/`mut_ptr_of`
                    // call arguments -> 0 heap allocations, 0 Perceus traffic, 100% LLVM stack alloca!
                    if name != "_" && matches!(&value.kind, ExprKind::RecordLit { .. }) {
                        let base_ty = resolve_alias_ty(&effective_ty, self.alias_bases);
                        if let TypeExpr::Named { name: rname, .. } = base_ty
                            && let Some(layout) = self.records.get(&rname).cloned()
                            && let Some(c_lay) = &layout.c_layout
                            && c_lay.size <= 4096
                            && layout.rc_mask == 0
                            && !layout.has_drop
                            && Self::stmts_allow_stack_cstruct(
                                &blk.stmts[stmt_idx + 1..],
                                blk.tail.as_deref(),
                                name,
                            )
                            && let ExprKind::RecordLit { fields, .. } = &value.kind
                        {
                            let payload_words = (c_lay.size + 7).div_ceil(8).max(1);
                            let alloca_align = c_lay.align.max(8);
                            let (tag_val, data_word_idx, pad_meta) = if alloca_align > 8 {
                                let data_off = (40 + alloca_align - 1) & !(alloca_align - 1);
                                let pad_bytes = data_off - 40;
                                (26i64, data_off / 8, Some((pad_bytes as u64) | ((alloca_align as u64) << 32)))
                            } else {
                                (12i64, 5usize, None)
                            };
                            let nwords = data_word_idx + payload_words;
                            self.slot_id += 1;
                            let stk_arr = format!("%stkc_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!(
                                "  {} = alloca [{} x i64], align {}\n",
                                stk_arr, nwords, alloca_align
                            ));
                            let p_rc = self.fresh_tmp();
                            let p_tag = self.fresh_tmp();
                            let p_len = self.fresh_tmp();
                            let p_cap = self.fresh_tmp();
                            let p_mask = self.fresh_tmp();
                            let data_ptr = self.fresh_tmp();
                            let obj = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 -2, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 1\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 2\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 3\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 4\n  store i64 0, ptr {}, align 8\n",
                                p_rc, nwords, stk_arr, p_rc,
                                p_tag, nwords, stk_arr, tag_val, p_tag,
                                p_len, nwords, stk_arr, c_lay.size, p_len,
                                p_cap, nwords, stk_arr, nwords - 5, p_cap,
                                p_mask, nwords, stk_arr, p_mask,
                            ));
                            if let Some(meta) = pad_meta {
                                let p_meta = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 5\n  store i64 {}, ptr {}, align 8\n",
                                    p_meta, nwords, stk_arr, meta as i64, p_meta
                                ));
                            }
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = ptrtoint ptr {} to i64\n",
                                data_ptr, nwords, stk_arr, data_word_idx,
                                obj, stk_arr
                            ));
                            for wi in 0..payload_words {
                                let pw = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 0, ptr {}, align 8\n",
                                    pw, nwords, stk_arr, data_word_idx + wi, pw
                                ));
                            }
                            for (fname, fexpr) in fields {
                                if let Some(cfl) = c_lay.fields.iter().find(|f| f.name == *fname) {
                                    if let Some((elem_ty, alen, stride, false)) = self.array_layout(&cfl.ty) {
                                        let fp = if cfl.byte_offset == 0 {
                                            data_ptr.clone()
                                        } else {
                                            let gp = self.fresh_tmp();
                                            self.code.push_str(&format!(
                                                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                                gp, data_ptr, cfl.byte_offset
                                            ));
                                            gp
                                        };
                                        self.emit_init_fixed_array_into_ptr(&fp, fexpr, &elem_ty, alen, stride)?;
                                        if self.terminated {
                                            break;
                                        }
                                        continue;
                                    }
                                    let mut temps = Vec::new();
                                    let v = self.lower_expr_borrowed(fexpr, &mut temps)?;
                                    if self.terminated {
                                        break;
                                    }
                                    self.emit_mem_store_ptr(&data_ptr, cfl.byte_offset as i64, &v, &cfl.ty, false)?;
                                    self.flush_temps(&temps);
                                }
                            }
                            if self.terminated {
                                break;
                            }
                            let slot = self.fresh_var_slot(name);
                            let dbg = self.dbg_suffix(*span);
                            self.code.push_str(&format!(
                                "  store i64 {}, ptr {}{}\n",
                                obj, slot, dbg
                            ));
                            self.var_types.insert(name.clone(), effective_ty);
                            self.owned_rc_vars.remove(name);
                            self.borrowed_rc_vars.insert(name.clone());
                            self.stack_promoted_locals.insert(name.clone());
                            self.stack_cstruct_allocas
                                .insert(name.clone(), (stk_arr, nwords, data_word_idx));
                            continue;
                        }
                    }
                    // Tier-2 Stack Promotion fallback for larger scalar-only RecordLits (> 8 fields)
                    if self.cur_stack_promotable.contains(name)
                        && Self::stmts_allow_stack_cstruct(
                            &blk.stmts[stmt_idx + 1..],
                            blk.tail.as_deref(),
                            name,
                        )
                    {
                        if let ExprKind::RecordLit {
                            name: rname,
                            fields,
                            ..
                        } = &value.kind
                        {
                            if let Some(layout) = self.records.get(rname).cloned() {
                                if layout.rc_mask == 0 && layout.c_layout.is_none() && !layout.has_drop {
                                    let nwords = 5 + layout.fields.len().max(1);
                                    self.slot_id += 1;
                                    let stk_arr = format!("%stkrec_{}", self.slot_id);
                                    self.entry_allocas.push_str(&format!(
                                        "  {} = alloca [{} x i64], align 8\n",
                                        stk_arr, nwords
                                    ));
                                    let obj = self.fresh_tmp();
                                    let p_rc = self.fresh_tmp();
                                    let p_tag = self.fresh_tmp();
                                    let p_len = self.fresh_tmp();
                                    let p_cap = self.fresh_tmp();
                                    let p_mask = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 -2, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 1\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 2\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 3\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 4\n  store i64 0, ptr {}, align 8\n",
                                        p_rc, nwords, stk_arr, p_rc,
                                        p_tag, nwords, stk_arr, layout.tag, p_tag,
                                        p_len, nwords, stk_arr, layout.fields.len(), p_len,
                                        p_cap, nwords, stk_arr, layout.fields.len().max(1), p_cap,
                                        p_mask, nwords, stk_arr, p_mask
                                    ));
                                    for (fname, fexpr) in fields {
                                        if let Some((idx, _)) = layout
                                            .fields
                                            .iter()
                                            .enumerate()
                                            .find(|(_, f)| f.name == *fname)
                                        {
                                            let mut temps = Vec::new();
                                            let fv = self.lower_expr_borrowed(fexpr, &mut temps)?;
                                            if self.terminated {
                                                break;
                                            }
                                            self.flush_temps(&temps);
                                            let fp = self.fresh_tmp();
                                            self.code.push_str(&format!(
                                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                                                fp, nwords, stk_arr, 5 + idx, fv, fp
                                            ));
                                        }
                                    }
                                    if self.terminated {
                                        break;
                                    }
                                    self.code.push_str(&format!(
                                        "  {} = ptrtoint ptr {} to i64\n",
                                        obj, stk_arr
                                    ));
                                    let slot = self.fresh_var_slot(name);
                                    let dbg = self.dbg_suffix(*span);
                                    self.code.push_str(&format!(
                                        "  store i64 {}, ptr {}{}\n",
                                        obj, slot, dbg
                                    ));
                                    self.var_types.insert(name.clone(), effective_ty);
                                    self.owned_rc_vars.remove(name);
                                    self.borrowed_rc_vars.insert(name.clone());
                                    self.stack_promoted_locals.insert(name.clone());
                                    if !*is_mut {
                                        self.stack_record_allocas
                                            .insert(name.clone(), (stk_arr, nwords));
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    let produces_rc = self.type_is_rc(&effective_ty) || self.expr_produces_rc(value);
                    let borrow_view_ok = produces_rc
                        && !*is_mut
                        && name != "_"
                        && !name.starts_with("__io_arg_")
                        && !self.inout_vars.contains(name)
                        && self.can_borrow_let_container_view(
                            name,
                            value,
                            &blk.stmts[stmt_idx + 1..],
                            blk.tail.as_deref(),
                        );
                    let mut v = if produces_rc && !borrow_view_ok {
                        if *is_mut
                            && (name.starts_with("__io_val_") || name.starts_with("__rmw_val_"))
                            && let Some(moved) =
                                self.try_lower_inout_move_out_place(name, value, &blk.stmts, stmt_idx)?
                        {
                            moved
                        } else {
                            self.lower_expr_owned(value, ty.as_ref().or(Some(&effective_ty)))?
                        }
                    } else {
                        let mut temps = Vec::new();
                        let val = self.lower_expr_borrowed_expected(value, ty.as_ref().or(Some(&effective_ty)), &mut temps)?;
                        if !self.terminated {
                            self.flush_temps(&temps);
                        }
                        val
                    };
                    if self.terminated {
                        break;
                    }
                    if let Some(sk) = scalar_kind_of_ty(&effective_ty, self.alias_bases) {
                        if sk.is_int() {
                            v = self.normalize_scalar(&v, sk);
                        }
                    }
                    let slot = self.fresh_var_slot(name);
                    let dbg = self.dbg_suffix(*span);
                    self.code
                        .push_str(&format!("  store i64 {}, ptr {}{}\n", v, slot, dbg));

                    let is_known_flat_pod = name != "_"
                        && self.fresh_heap_unique_vars.contains(name)
                        && self.flat_pod_record_list_info(&effective_ty).is_some()
                        && match &value.kind {
                            ExprKind::List(_) => true,
                            ExprKind::Call { callee, args } => {
                                matches!(&callee.kind, ExprKind::Ident(f) if f == "list_filled")
                                    && args.len() == 2
                            }
                            _ => false,
                        };
                    self.var_types.insert(name.clone(), effective_ty);
                    self.owned_rc_vars.remove(name);
                    self.borrowed_rc_vars.remove(name);
                    self.known_flat_pod_list_vars.remove(name);
                    if is_known_flat_pod {
                        self.known_flat_pod_list_vars.insert(name.clone());
                    }
                    if borrow_view_ok {
                        self.borrowed_rc_vars.insert(name.clone());
                    } else if produces_rc {
                        self.owned_rc_vars.insert(name.clone());
                        self.rc_scopes[scope_idx].push((name.clone(), slot));
                    }
                }
                Stmt::Assign {
                    id: stmt_id,
                    target,
                    op,
                    value,
                    span: assign_span,
                } => {
                    self.lower_assign_stmt(stmt_id, target, op, value, assign_span)?;
                }
                Stmt::Mutate { target, body, .. } => {
                    let v = target.as_str();
                    if self.var_ptrs.contains_key(v)
                        && !self.always_unique_vars.contains(v)
                        && !self.cur_stack_promotable.contains(v)
                        && !self.stack_promoted_locals.contains(v)
                        && self.var_types.get(v).is_some_and(|t| self.type_is_rc(t))
                        && block_keeps_unique(body, v)
                    {
                        let cur = self.load_ident_val(v)?;
                        let u = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                            u, cur
                        ));
                        let vslot = self.var_ptrs[v].clone();
                        if self.inout_vars.contains(v) {
                            let ai = self.fresh_tmp();
                            let ap = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                ai, vslot, ap, ai, u, ap
                            ));
                        } else {
                            self.code
                                .push_str(&format!("  store i64 {}, ptr {}\n", u, vslot));
                        }
                        let prev_uniq = self.always_unique_vars.clone();
                        self.always_unique_vars.insert(v.to_string());
                        let _ = self.lower_block(body, BlockMode::Discarded, None)?;
                        self.always_unique_vars = prev_uniq;
                    } else {
                        let _ = self.lower_block(body, BlockMode::Discarded, None)?;
                    }
                }
                Stmt::Phase { body, .. } => {
                    let _ = self.lower_block(body, BlockMode::Discarded, None)?;
                }
                Stmt::Return { value, .. } => {
                    if let Some(e) = value {
                        if self.try_emit_musttail_call_ret(e)? {
                            break;
                        }
                    }
                    if let Some((sret_ptr, sret_lay)) = self.sret_out.clone() {
                        if let Some(e) = value {
                            self.emit_eval_pod_into_fields_ptr(e, &sret_ptr, &sret_lay)?;
                            if self.terminated {
                                break;
                            }
                        }
                        self.emit_cleanup_temp_scopes_from(0);
                        self.emit_cleanup_scopes_from(0, None);
                        if let Some(am) = &self.active_arena_mark {
                            self.code
                                .push_str(&format!("  call void @taut_arena_exit(i64 {})\n", am));
                        }
                        if self.no_cow_active {
                            self.code.push_str("  call void @taut_no_cow_exit()\n");
                        }
                        self.code.push_str("  ret void\n");
                        self.terminated = true;
                        break;
                    }
                    if self.opt_unboxed_ret {
                        let (is_some, payload) = match value {
                            Some(e) => {
                                let pair = self.emit_eval_opt_scalar(e)?;
                                if self.terminated {
                                    break;
                                }
                                pair
                            }
                            None => ("false".into(), "0".into()),
                        };
                        self.emit_cleanup_temp_scopes_from(0);
                        self.emit_cleanup_scopes_from(0, None);
                        if let Some(am) = &self.active_arena_mark {
                            self.code
                                .push_str(&format!("  call void @taut_arena_exit(i64 {})\n", am));
                        }
                        if self.no_cow_active {
                            self.code.push_str("  call void @taut_no_cow_exit()\n");
                        }
                        let r0 = self.fresh_tmp();
                        let r1 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = insertvalue {{ i1, i64 }} undef, i1 {}, 0\n  {} = insertvalue {{ i1, i64 }} {}, i64 {}, 1\n  ret {{ i1, i64 }} {}\n",
                            r0, is_some, r1, r0, payload, r1
                        ));
                        self.terminated = true;
                        break;
                    }
                    let mut move_skip_slot: Option<String> = None;
                    let ret_ty_opt = self.fn_ret_ty.clone();
                    let v = match value {
                        Some(e) => {
                            if self.fn_returns_rc {
                                if let ExprKind::Ident(rname) = &e.kind {
                                    if !self.inout_vars.contains(rname) {
                                        if let Some(slot) = self.var_ptrs.get(rname).cloned() {
                                            if self.find_owned_slot_in_scopes(&slot, 0) {
                                                move_skip_slot = Some(slot.clone());
                                                let lv = self.fresh_tmp();
                                                self.code.push_str(&format!(
                                                    "  {} = load i64, ptr {}\n",
                                                    lv, slot
                                                ));
                                                lv
                                            } else {
                                                self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                            }
                                        } else {
                                            self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                        }
                                    } else {
                                        self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                    }
                                } else {
                                    self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                }
                            } else {
                                let mut temps = Vec::new();
                                let val = self.lower_expr_borrowed_expected(e, ret_ty_opt.as_ref(), &mut temps)?;
                                if !self.terminated {
                                    self.flush_temps(&temps);
                                }
                                val
                            }
                        }
                        None => "0".into(),
                    };
                    if self.terminated {
                        break;
                    }
                    self.emit_cleanup_temp_scopes_from(0);
                    self.emit_cleanup_scopes_from(0, move_skip_slot.as_deref());
                    if let Some(am) = &self.active_arena_mark {
                        self.code
                            .push_str(&format!("  call void @taut_arena_exit(i64 {})\n", am));
                    }
                    if self.no_cow_active {
                        self.code.push_str("  call void @taut_no_cow_exit()\n");
                    }
                    if self.trace_active {
                        self.code.push_str("  call void @taut_trace_pop()\n");
                    }
                    self.code.push_str(&format!("  ret i64 {}\n", v));
                    self.terminated = true;
                    last = v;
                    break;
                }
                Stmt::Break { label, value, .. } => {
                    let target = if let Some(lbl) = label {
                        self.loop_stack
                            .iter()
                            .rev()
                            .find(|l| l.label.as_deref() == Some(lbl.as_str()))
                    } else {
                        self.loop_stack.last()
                    };
                    let (exit_lbl, rc_depth, temp_depth, res_slot, res_is_rc, res_expected) = target
                        .map(|l| {
                            (
                                l.exit_lbl.clone(),
                                l.rc_scope_depth,
                                l.temp_scope_depth,
                                l.res_slot.clone(),
                                l.res_is_rc,
                                l.res_expected.clone(),
                            )
                        })
                        .ok_or_else(|| "`break` used outside of loop".to_string())?;
                    if let Some(vexpr) = value {
                        if let Some(ref rslot) = res_slot {
                            let val = if res_is_rc {
                                self.lower_expr_owned(vexpr, res_expected.as_ref())?
                            } else {
                                let mut btemps = Vec::new();
                                let v = self.lower_expr_borrowed_expected(
                                    vexpr,
                                    res_expected.as_ref(),
                                    &mut btemps,
                                )?;
                                if !self.terminated {
                                    self.flush_temps(&btemps);
                                }
                                v
                            };
                            if self.terminated {
                                break;
                            }
                            self.code.push_str(&format!(
                                "  store i64 {}, ptr {}\n",
                                val, rslot
                            ));
                        } else {
                            let _ = self.lower_expr_discarded(vexpr)?;
                            if self.terminated {
                                break;
                            }
                        }
                    }
                    self.emit_cleanup_temp_scopes_from(temp_depth);
                    self.emit_cleanup_scopes_from(rc_depth, None);
                    self.code.push_str(&format!("  br label %{}\n", exit_lbl));
                    self.terminated = true;
                    break;
                }
                Stmt::Continue { label, .. } => {
                    let target = if let Some(lbl) = label {
                        self.loop_stack
                            .iter()
                            .rev()
                            .find(|l| l.label.as_deref() == Some(lbl.as_str()))
                    } else {
                        self.loop_stack.last()
                    };
                    let (hdr_lbl, rc_depth, temp_depth) = target
                        .map(|l| (l.hdr_lbl.clone(), l.rc_scope_depth, l.temp_scope_depth))
                        .ok_or_else(|| "`continue` used outside of loop".to_string())?;
                    self.emit_cleanup_temp_scopes_from(temp_depth);
                    self.emit_cleanup_scopes_from(rc_depth, None);
                    self.code.push_str(&format!("  br label %{}\n", hdr_lbl));
                    self.terminated = true;
                    break;
                }
                Stmt::Assert { cond, proof, span } => {
                    if proof.is_some() {
                        continue;
                    }
                    let mut temps = Vec::new();
                    let c = self.lower_expr_borrowed(cond, &mut temps)?;
                    if self.terminated {
                        break;
                    }
                    self.flush_temps(&temps);
                    let ok = self.fresh_tmp();
                    let fl = self.fresh_lbl("afail");
                    let cl = self.fresh_lbl("acont");
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_assert_fail(i64 {})\n  br label %{}\n{}:\n",
                        ok, c, ok, cl, fl, fl, span.line, cl, cl
                    ));
                }
                Stmt::While { label, cond, body, .. } => {
                    let can_async_preempt = if let Some(ref actx) = self.async_preempt_ctx {
                        self.rc_scopes.iter().all(|s| s.is_empty())
                            && self.stack_rc_scopes.iter().all(|s| s.is_empty())
                            && self.temp_rc_scopes.iter().all(|s| s.is_empty())
                            && self.var_ptrs.keys().all(|k| actx.frame_slots.contains_key(k))
                    } else {
                        false
                    };
                    // Guarded loop-invariant `rc_ensure_unique` hoisting:
                    // When `cond` is side-effect-free and `body` mutates `xs[i] = ...` or
                    // `rec.field[i] = ...` without ever aliasing or reassigning those containers,
                    // hoist a SINGLE `@__tn_rc_ensure_unique` into a guarded preheader (entered
                    // only if `cond` holds on iteration 0 -> zero COW on 0-iteration loops!) and
                    // mark them unique inside the loop body.
                    let mut hoist_vars: Vec<String> = Vec::new();
                    let mut hoist_fields: Vec<(String, String, usize)> = Vec::new();
                    if !can_async_preempt && expr_is_pure_loop_cond(cond) {
                        let mut cand_vars = BTreeSet::new();
                        let mut cand_fields = BTreeSet::new();
                        collect_loop_index_mutated_targets(body, &mut cand_vars, &mut cand_fields);
                        for v in cand_vars {
                            if !self.always_unique_vars.contains(&v)
                                && !self.stack_array_allocas.contains_key(&v)
                                && !self.stack_promoted_locals.contains(&v)
                                && self.var_ptrs.contains_key(&v)
                                && self.var_types.get(&v).is_some_and(|t| self.list_elem_ty(t).is_some())
                                && expr_keeps_unique(cond, &v)
                                && block_keeps_unique(body, &v)
                            {
                                hoist_vars.push(v);
                            }
                        }
                        for (owner, field) in cand_fields {
                            if self.always_unique_fields.contains(&(owner.clone(), field.clone()))
                                || !self.var_ptrs.contains_key(&owner)
                            {
                                continue;
                            }
                            let owner_expr = Expr {
                                kind: ExprKind::Ident(owner.clone()),
                                span: cond.span,
                             id: Default::default() };
                            let Ok((fidx, Some(fl))) = self.resolve_field_layout(&owner_expr, &field) else {
                                continue;
                            };
                            if self.list_elem_ty(&fl.ty).is_none() {
                                continue;
                            }
                            if expr_keeps_unique(cond, &owner)
                                && block_keeps_unique(body, &owner)
                                && field_keeps_unique_in_expr(cond, &owner, &field)
                                && field_keeps_unique_in_block(body, &owner, &field)
                            {
                                hoist_fields.push((owner, field, fidx));
                            }
                        }
                    }

                    let hdr = self.fresh_lbl("whdr");
                    let lp = self.fresh_lbl("wbody");
                    let ex = self.fresh_lbl("wexit");
                    let prev_unique_vars = self.always_unique_vars.clone();
                    let prev_unique_fields = self.always_unique_fields.clone();
                    let prev_flat_pod_cache = self.flat_pod_push_cache.clone();

                    // Loop-level `(len, cap_elems)` register cache for fresh unique Flat POD lists
                    // whose only use inside `while` is `xs = push(xs, PodLit { ... })` (no reads in
                    // `cond`, no reads/escapes/returns/breaks in `body`). Promotes `obj->len` and
                    // `obj->cap` out of heap memory into SSA registers across all iterations!
                    let mut cached_flat_pods: Vec<(String, String, String)> = Vec::new();
                    if !can_async_preempt {
                    for v in self.known_flat_pod_list_vars.clone() {
                        if !self.always_unique_vars.contains(&v)
                            || self.inout_vars.contains(&v)
                            || !self.var_ptrs.contains_key(&v)
                            || self.flat_pod_push_cache.contains_key(&v)
                        {
                            continue;
                        }
                        let Some(pod_lay) = self
                            .var_types
                            .get(&v)
                            .and_then(|t| self.flat_pod_record_list_info(t))
                        else {
                            continue;
                        };
                        let fpod = self.flat_pod_layout_for(&pod_lay);
                        let nfields = pod_lay.fields.len();
                        if nfields == 0
                            || count_ident_occurrences_expr(cond, &v) != 0
                            || !block_only_pushes_pod_record_lit(body, &v)
                        {
                            continue;
                        }
                        self.slot_id += 1;
                        let len_slot = format!("%fpod_len_{}", self.slot_id);
                        let cap_slot = format!("%fpod_cap_{}", self.slot_id);
                        self.entry_allocas.push_str(&format!(
                            "  {} = alloca i64, align 8\n  {} = alloca i64, align 8\n",
                            len_slot, cap_slot
                        ));
                        let init_xs = self.load_ident_val(&v)?;
                        let init_obj = self.fresh_tmp();
                        let init_lp = self.fresh_tmp();
                        let init_len = self.fresh_tmp();
                        let init_cp = self.fresh_tmp();
                        let init_cap_w = self.fresh_tmp();
                        let init_cap_b = self.fresh_tmp();
                        let init_cap_e = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds i8, ptr {}, i64 24\n  {} = load i64, ptr {}, align 8, !tbaa !12\n  {} = shl i64 {}, 3\n  {} = udiv i64 {}, {}\n  store i64 {}, ptr {}, align 8\n",
                            init_obj, init_xs,
                            init_lp, init_obj, init_len, init_lp, init_len, len_slot,
                            init_cp, init_obj, init_cap_w, init_cp,
                            init_cap_b, init_cap_w,
                            init_cap_e, init_cap_b, fpod.elem_bytes, init_cap_e, cap_slot
                        ));
                        self.flat_pod_push_cache
                            .insert(v.clone(), (len_slot.clone(), cap_slot.clone()));
                        cached_flat_pods.push((v, len_slot, cap_slot));
                    }
                    }

                    if !hoist_vars.is_empty() || !hoist_fields.is_empty() {
                        let prehdr = self.fresh_lbl("wpre");
                        let mut e_temps = Vec::new();
                        let ec = self.lower_expr_borrowed(cond, &mut e_temps)?;
                        if self.terminated {
                            self.flat_pod_push_cache = prev_flat_pod_cache;
                            break;
                        }
                        self.flush_temps(&e_temps);
                        let ecmp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                            ecmp, ec, ecmp, prehdr, ex, prehdr
                        ));
                        let mut hoisted_owners = BTreeSet::new();
                        for v in &hoist_vars {
                            let cur = self.load_ident_val(v)?;
                            let u = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                u, cur
                            ));
                            let vslot = self.var_ptrs[v].clone();
                            if self.inout_vars.contains(v) {
                                let ai = self.fresh_tmp();
                                let ap = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                    ai, vslot, ap, ai, u, ap
                                ));
                            } else {
                                self.code.push_str(&format!("  store i64 {}, ptr {}\n", u, vslot));
                            }
                            self.always_unique_vars.insert(v.clone());
                        }
                        for (owner, field, fidx) in &hoist_fields {
                            let uniq_owner = if self.always_unique_vars.contains(owner)
                                || self.cur_stack_promotable.contains(owner)
                                || hoisted_owners.contains(owner)
                            {
                                self.load_ident_val(owner)?
                            } else {
                                let cur = self.load_ident_val(owner)?;
                                let u = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                    u, cur
                                ));
                                let vslot = self.var_ptrs[owner].clone();
                                if self.inout_vars.contains(owner) {
                                    let ai = self.fresh_tmp();
                                    let ap = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                        ai, vslot, ap, ai, u, ap
                                    ));
                                } else {
                                    self.code.push_str(&format!("  store i64 {}, ptr {}\n", u, vslot));
                                }
                                hoisted_owners.insert(owner.clone());
                                self.always_unique_vars.insert(owner.clone());
                                u
                            };
                            let cur_l = self.fresh_tmp();
                            let uniq_l = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                cur_l, uniq_owner, fidx, uniq_l, cur_l, uniq_owner, fidx, uniq_l
                            ));
                            self.always_unique_fields.insert((owner.clone(), field.clone()));
                        }
                        self.code.push_str(&format!("  br label %{}\n{}:\n", lp, hdr));
                        let mut ctemps = Vec::new();
                        let c = self.lower_expr_borrowed(cond, &mut ctemps)?;
                        if self.terminated {
                            self.always_unique_vars = prev_unique_vars;
                            self.always_unique_fields = prev_unique_fields;
                            self.flat_pod_push_cache = prev_flat_pod_cache;
                            break;
                        }
                        self.flush_temps(&ctemps);
                        let cmp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                            cmp, c, cmp, lp, ex, lp
                        ));
                    } else {
                        self.code.push_str(&format!("  br label %{}\n{}:\n", hdr, hdr));
                        let mut ctemps = Vec::new();
                        let c = self.lower_expr_borrowed(cond, &mut ctemps)?;
                        if self.terminated {
                            self.flat_pod_push_cache = prev_flat_pod_cache;
                            break;
                        }
                        self.flush_temps(&ctemps);
                        let cmp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                            cmp, c, cmp, lp, ex, lp
                        ));
                    }

                    let async_latch = if can_async_preempt {
                        Some(self.fresh_lbl("wlatch"))
                    } else {
                        None
                    };
                    self.loop_stack.push(LlvmLoopCtx {
                        label: label.clone(),
                        hdr_lbl: async_latch.clone().unwrap_or_else(|| hdr.clone()),
                        exit_lbl: ex.clone(),
                        rc_scope_depth: self.rc_scopes.len(),
                        temp_scope_depth: self.temp_rc_scopes.len(),
                        res_slot: None,
                        res_is_rc: false,
                        res_expected: None,
                    });
                    let _ = self.lower_block(body, BlockMode::Discarded, None)?;
                    self.loop_stack.pop();
                    self.always_unique_vars = prev_unique_vars;
                    self.always_unique_fields = prev_unique_fields;
                    self.flat_pod_push_cache = prev_flat_pod_cache;
                    if let Some(latch) = async_latch {
                        if !self.terminated {
                            self.code.push_str(&format!("  br label %{}\n", latch));
                        }
                        self.code.push_str(&format!("{}:\n", latch));
                        self.emit_async_stackless_preempt_backedge(&hdr);
                    } else if !self.terminated {
                        if self.cur_fn_preemptible {
                            let pf = self.fresh_tmp();
                            let need = self.fresh_tmp();
                            let pslow = self.fresh_lbl("preempt_slow");
                            self.code.push_str(&format!(
                                "  {} = load atomic i32, ptr @taut_preempt_flag monotonic, align 4\n  {} = icmp ne i32 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_sched_preempt_point()\n  br label %{}\n",
                                pf, need, pf, need, pslow, hdr, pslow, hdr
                            ));
                        } else {
                            self.code.push_str(&format!("  br label %{}\n", hdr));
                        }
                    }
                    self.terminated = false;
                    self.code.push_str(&format!("{}:\n", ex));
                    for (v, len_slot, _cap_slot) in &cached_flat_pods {
                        let ex_xs = self.load_ident_val(v)?;
                        let ex_obj = self.fresh_tmp();
                        let ex_lp = self.fresh_tmp();
                        let ex_len = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8\n  store i64 {}, ptr {}, align 8, !tbaa !8\n",
                            ex_obj, ex_xs, ex_lp, ex_obj, ex_len, len_slot, ex_len, ex_lp
                        ));
                    }
                }
                Stmt::Expr { expr, .. } => {
                    let _ = self.lower_expr_discarded(expr)?;
                }
                Stmt::LetTuple { .. } | Stmt::For { .. } | Stmt::Defer { .. } | Stmt::Ghost { .. } => {}
            }
        }

        let mut move_skip_slot: Option<String> = None;
        if !self.terminated {
            if let Some(tail) = &blk.tail {
                match mode {
                    BlockMode::Owned => {
                        if let ExprKind::Ident(tname) = &tail.kind {
                            if !self.inout_vars.contains(tname) {
                                if let Some(slot) = self.var_ptrs.get(tname).cloned() {
                                    if self.find_owned_slot_in_scopes(&slot, scope_idx) {
                                        move_skip_slot = Some(slot.clone());
                                        let lv = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = load i64, ptr {}\n",
                                            lv, slot
                                        ));
                                        last = lv;
                                    } else {
                                        last = self.lower_expr_owned(tail, expected_tail_ty)?;
                                    }
                                } else {
                                    last = self.lower_expr_owned(tail, expected_tail_ty)?;
                                }
                            } else {
                                last = self.lower_expr_owned(tail, expected_tail_ty)?;
                            }
                        } else {
                            last = self.lower_expr_owned(tail, expected_tail_ty)?;
                        }
                    }
                    BlockMode::Discarded => {
                        let _ = self.lower_expr_discarded(tail)?;
                    }
                    BlockMode::Scalar => {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed_expected(tail, expected_tail_ty, &mut temps)?;
                        if !self.terminated {
                            self.flush_temps(&temps);
                        }
                        last = v;
                    }
                }
            }
            if !self.terminated {
                self.emit_cleanup_scopes_from(scope_idx, move_skip_slot.as_deref());
            }
        }

        self.rc_scopes.pop();
        self.stack_rc_scopes.pop();
        self.restore_lexical(saved);
        Ok(last)
    }

    /// Soundly checks whether `let <name> = <value>` can borrow its RC handle directly from
    /// an existing live container/record (`owner[idx]` or `owner.field`) without `rc_inc`/`rc_dec`.
    #[inline(never)]
    fn can_borrow_let_container_view(
        &self,
        name: &str,
        value: &Expr,
        rem_stmts: &[Stmt],
        tail: Option<&Expr>,
    ) -> bool {
        fn ident_root(e: &Expr) -> Option<&str> {
            match &e.kind {
                ExprKind::Ident(s) => Some(s.as_str()),
                ExprKind::Index { target, .. }
                | ExprKind::Field { target, .. }
                | ExprKind::TupleIndex { target, .. } => ident_root(target),
                _ => None,
            }
        }
        fn expr_may_mutate(e: &Expr, var: &str) -> bool {
            match &e.kind {
                ExprKind::Ident(_)
                | ExprKind::Int(_)
                | ExprKind::Float(_)
                | ExprKind::Str(_)
                | ExprKind::Bool(_) => false,
                ExprKind::Unary { expr, .. } | ExprKind::Try(expr) | ExprKind::Await(expr) => {
                    expr_may_mutate(expr, var)
                }
                ExprKind::Binary { left, right, .. } => {
                    expr_may_mutate(left, var) || expr_may_mutate(right, var)
                }
                ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
                    expr_may_mutate(target, var)
                }
                ExprKind::Index { target, index } => {
                    expr_may_mutate(target, var) || expr_may_mutate(index, var)
                }
                ExprKind::Call { callee, args } => {
                    let is_readonly_builtin = matches!(
                        &callee.kind,
                        ExprKind::Ident(f) if f == "len" || f == "is_empty" || f == "byte_at"
                    );
                    if !is_readonly_builtin
                        && args.iter().any(|a| ident_root(&a.value) == Some(var))
                    {
                        return true;
                    }
                    expr_may_mutate(callee, var)
                        || args.iter().any(|a| expr_may_mutate(&a.value, var))
                }
                ExprKind::List(xs) | ExprKind::Tuple(xs) => {
                    xs.iter().any(|x| expr_may_mutate(x, var))
                }
                ExprKind::RecordLit { fields, .. } => {
                    fields.iter().any(|(_, v)| expr_may_mutate(v, var))
                }
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_may_mutate(cond, var)
                        || block_may_mutate(then_block, var)
                        || else_branch.as_deref().is_some_and(|eb| expr_may_mutate(eb, var))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) => block_may_mutate(b, var),
                ExprKind::Match { scrutinee, arms } => {
                    expr_may_mutate(scrutinee, var)
                        || arms.iter().any(|a| {
                            a.guard.as_ref().is_some_and(|g| expr_may_mutate(g, var))
                                || expr_may_mutate(&a.body, var)
                        })
                }
                ExprKind::Cast { expr, .. } => expr_may_mutate(expr, var),
                // Closures, pointers, or any other complex expression: reject conservatively if `var` is mentioned.
                _ => expr_mentions_ident(var, e),
            }
        }
        fn block_may_mutate(b: &Block, var: &str) -> bool {
            b.stmts.iter().any(|s| stmt_may_mutate(s, var))
                || b.tail.as_deref().is_some_and(|t| expr_may_mutate(t, var))
        }
        fn stmt_may_mutate(s: &Stmt, var: &str) -> bool {
            match s {
                Stmt::Let { name, value, .. } => name == var || expr_may_mutate(value, var),
                Stmt::Assign { target, value, .. } => {
                    ident_root(target) == Some(var)
                        || expr_may_mutate(target, var)
                        || expr_may_mutate(value, var)
                }
                Stmt::Mutate { target, body, .. } => {
                    target == var || block_may_mutate(body, var)
                }
                Stmt::Expr { expr, .. } => expr_may_mutate(expr, var),
                Stmt::Return { value, .. } => {
                    value.as_ref().is_some_and(|v| expr_may_mutate(v, var))
                }
                Stmt::While { cond, body, .. } => {
                    expr_may_mutate(cond, var) || block_may_mutate(body, var)
                }
                Stmt::For { iter, body, .. } => {
                    expr_may_mutate(iter, var) || block_may_mutate(body, var)
                }
                Stmt::Phase { body, .. } => block_may_mutate(body, var),
                Stmt::Break { value, .. } => {
                    value.as_deref().is_some_and(|v| expr_may_mutate(v, var))
                }
                Stmt::Assert { cond, .. } => expr_may_mutate(cond, var),
                Stmt::Continue { .. } | Stmt::Ghost { .. } => false,
                Stmt::LetTuple { value, .. } => expr_may_mutate(value, var),
                Stmt::Defer { body, .. } => block_may_mutate(body, var),
            }
        }
        fn stmt_mentions(s: &Stmt, var: &str) -> bool {
            match s {
                Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                    expr_mentions_ident(var, value)
                }
                Stmt::Assign { target, value, .. } => {
                    expr_mentions_ident(var, target) || expr_mentions_ident(var, value)
                }
                Stmt::Mutate { target, body, .. } => {
                    target == var || block_mentions_ident(var, body)
                }
                Stmt::Expr { expr, .. } => expr_mentions_ident(var, expr),
                Stmt::Defer { body, .. } => block_mentions_ident(var, body),
                Stmt::Return { value, .. } => {
                    value.as_ref().is_some_and(|v| expr_mentions_ident(var, v))
                }
                Stmt::Break { value, .. } => {
                    value.as_deref().is_some_and(|v| expr_mentions_ident(var, v))
                }
                Stmt::Assert { cond, .. } => expr_mentions_ident(var, cond),
                Stmt::While { cond, body, .. } => {
                    expr_mentions_ident(var, cond) || block_mentions_ident(var, body)
                }
                Stmt::For { iter, body, .. } => {
                    expr_mentions_ident(var, iter) || block_mentions_ident(var, body)
                }
                Stmt::Phase { body, .. } => block_mentions_ident(var, body),
                Stmt::Continue { .. } | Stmt::Ghost { .. } => false,
            }
        }

        let owner: &str = match &value.kind {
            ExprKind::Index { target, index } => {
                let ExprKind::Ident(o) = &target.kind else {
                    return false;
                };
                if o == name || !self.var_ptrs.contains_key(o) || expr_may_mutate(index, o) {
                    return false;
                }
                let owner_ty = self.infer_expr_type(target);
                let resolved = resolve_alias_ty(&owner_ty, self.alias_bases);
                if !matches!(resolved, TypeExpr::Named { ref name, .. } if name == "List") {
                    return false;
                }
                if self.array_layout(&owner_ty).is_some()
                    || self.flat_simd_list_info(&owner_ty).is_some()
                    || self.flat_scalar2_list_info(&owner_ty).is_some()
                    || self.flat_scalar4_list_info(&owner_ty).is_some()
                    || self.flat_pod_record_list_info(&owner_ty).is_some()
                {
                    return false;
                }
                o.as_str()
            }
            ExprKind::Field { target, field } => {
                let ExprKind::Ident(o) = &target.kind else {
                    return false;
                };
                if o == name
                    || !self.var_ptrs.contains_key(o)
                    || self.stack_cstruct_allocas.contains_key(o)
                {
                    return false;
                }
                let owner_ty = self.infer_expr_type(target);
                let resolved = resolve_alias_ty(&owner_ty, self.alias_bases);
                let TypeExpr::Named { name: rname, .. } = resolved else {
                    return false;
                };
                let Some(layout) = self.records.get(&rname) else {
                    return false;
                };
                if layout.c_layout.is_some() {
                    return false;
                }
                let Some(fl) = layout.fields.iter().find(|f| f.name == *field) else {
                    return false;
                };
                if !self.type_is_rc(&fl.ty) {
                    return false;
                }
                o.as_str()
            }
            _ => return false,
        };

        // Determine the live range of `name` inside the remainder of this block (stopping on shadowing `let name`).
        let mut last_use: Option<usize> = None;
        let mut shadowed = false;
        for (i, st) in rem_stmts.iter().enumerate() {
            if stmt_mentions(st, name) {
                last_use = Some(i);
            }
            if let Stmt::Let { name: ln, .. } = st {
                if ln == name {
                    shadowed = true;
                    break;
                }
            }
        }
        let used_in_tail = !shadowed && tail.is_some_and(|t| expr_mentions_ident(name, t));
        if used_in_tail {
            if rem_stmts.iter().any(|s| stmt_may_mutate(s, owner)) {
                return false;
            }
            if tail.is_some_and(|t| expr_may_mutate(t, owner)) {
                return false;
            }
        } else if let Some(end_idx) = last_use {
            if rem_stmts[..=end_idx].iter().any(|s| stmt_may_mutate(s, owner)) {
                return false;
            }
        }
        true
    }

    /// Zero-copy move-out for `taut-lower`'s 4-step nested `inout` / RMW temporary loads
    /// (`var __io_val_k = <place>`, `var __rmw_val_k = <place>`). Uses `@taut_rc_is_unique_abi`
    /// + `@taut_rc_take_slot` so unique nested paths transfer ownership with `rc == 1`
    /// (0 CoW clones) while shared ancestors transparently fall back to `rc_inc` (MVS CoW).
    fn try_lower_inout_move_out_place(
        &mut self,
        name: &str,
        value: &Expr,
        blk_stmts: &[Stmt],
        stmt_idx: usize,
    ) -> Result<Option<String>, String> {
        enum Step<'e> {
            Field(usize),
            Index(&'e Expr, NodeId),
        }
        let mut rev_steps: Vec<Step<'_>> = Vec::new();
        let mut cur = value;
        loop {
            match &cur.kind {
                ExprKind::Field { target, field } => {
                    let pty = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                    let TypeExpr::Named { name: rname, .. } = pty else {
                        return Ok(None);
                    };
                    if self.records.get(&rname).is_none_or(|rl| rl.c_layout.is_some()) {
                        return Ok(None);
                    }
                    let Ok((fidx, _)) = self.resolve_field_layout(target, field) else {
                        return Ok(None);
                    };
                    rev_steps.push(Step::Field(fidx));
                    cur = target;
                }
                ExprKind::Index { target, index } => {
                    let pty = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                    if self.array_layout(&pty).is_some()
                        || self.flat_scalar2_list_info(&pty).is_some()
                        || self.flat_scalar4_list_info(&pty).is_some()
                        || self.flat_pod_record_list_info(&pty).is_some()
                    {
                        return Ok(None);
                    }
                    let is_rc_list = matches!(&pty, TypeExpr::Named { name: n, .. } if n == "List")
                        && self.list_elem_ty(&pty).is_some_and(|et| self.type_is_rc(&et));
                    if !is_rc_list {
                        return Ok(None);
                    }
                    rev_steps.push(Step::Index(index, cur.id));
                    cur = target;
                }
                ExprKind::Ident(root_name) => {
                    if rev_steps.is_empty()
                        || !self.var_ptrs.contains_key(root_name)
                        || self.stack_promoted_locals.contains(root_name)
                        || !self.var_types.get(root_name).is_some_and(|t| self.type_is_rc(t))
                        || !taut_lower::inout_move_out_place_is_safe(
                            name,
                            value,
                            root_name,
                            blk_stmts,
                            stmt_idx,
                        )
                    {
                        return Ok(None);
                    }
                    rev_steps.reverse();
                    let mut cur_obj = self.load_ident_val(root_name)?;
                    let mut anc_uniq = "1".to_string();
                    let last_i = rev_steps.len() - 1;
                    for step in &rev_steps[..last_i] {
                        let u = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_rc_is_unique_abi(i64 {})\n",
                            u, cur_obj
                        ));
                        if anc_uniq == "1" {
                            anc_uniq = u;
                        } else {
                            let next_u = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = and i64 {}, {}\n",
                                next_u, anc_uniq, u
                            ));
                            anc_uniq = next_u;
                        }
                        cur_obj = match step {
                            Step::Field(fidx) => {
                                let nv = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                    nv, cur_obj, fidx
                                ));
                                nv
                            }
                            Step::Index(idx_expr, idx_id) => {
                                let mut itemps = Vec::new();
                                let iv = self.lower_expr_borrowed(idx_expr, &mut itemps)?;
                                if self.terminated {
                                    return Ok(Some("0".into()));
                                }
                                let getter = if self.is_index_proved_safe(*idx_id) {
                                    "@__tn_list_get_unchecked"
                                } else {
                                    "@__tn_list_get"
                                };
                                let nv = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 {}(i64 {}, i64 {})\n",
                                    nv, getter, cur_obj, iv
                                ));
                                self.flush_temps(&itemps);
                                nv
                            }
                        };
                    }
                    let res = match &rev_steps[last_i] {
                        Step::Field(fidx) => {
                            let taken = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @taut_rc_take_slot(i64 {}, i64 {}, i64 {})\n",
                                taken, cur_obj, fidx, anc_uniq
                            ));
                            taken
                        }
                        Step::Index(idx_expr, _) => {
                            let mut itemps = Vec::new();
                            let iv = self.lower_expr_borrowed(idx_expr, &mut itemps)?;
                            if self.terminated {
                                return Ok(Some("0".into()));
                            }
                            let taken = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @taut_rc_take_slot(i64 {}, i64 {}, i64 {})\n",
                                taken, cur_obj, iv, anc_uniq
                            ));
                            self.flush_temps(&itemps);
                            taken
                        }
                    };
                    return Ok(Some(res));
                }
                _ => return Ok(None),
            }
        }
    }
}
