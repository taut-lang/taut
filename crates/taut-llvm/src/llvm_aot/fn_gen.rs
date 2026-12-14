use super::*;

impl<'a> LlvmFnGen<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        alias_bases: &'a BTreeMap<String, TypeExpr>,
        records: &'a BTreeMap<String, LlvmRecordLayout>,
        record_names: &'a BTreeSet<String>,
        enum_names: &'a BTreeSet<String>,
        field_to_idx: &'a BTreeMap<String, usize>,
        enum_tags: &'a BTreeMap<String, i64>,
        enum_variants: &'a BTreeMap<String, LlvmEnumVariantLayout>,
        fn_metas: &'a BTreeMap<String, LlvmFnMeta>,
        syscall_map: &'a BTreeMap<String, &'static str>,
        layout_engine: &'a LayoutEngine,
        extern_fns: &'a BTreeMap<String, ExternFnDecl>,
        dyn_interfaces: &'a BTreeMap<String, DynInterfaceLayout>,
        vtable_ifaces: &'a BTreeMap<String, String>,
        proved_safe_indices: &'a ProofSet,
        proved_no_overflow: &'a ProofSet,
        non_escaping_vars: &'a BTreeMap<String, BTreeSet<String>>,
        stack_promotable_vars: &'a BTreeMap<String, BTreeSet<String>>,
        last_use_move_nodes: &'a BTreeMap<String, BTreeSet<NodeId>>,
        non_escaping_pod_params: &'a BTreeSet<(String, usize)>,
        sret_pod_fns: &'a BTreeMap<String, LlvmRecordLayout>,
        opt_unboxed_fns: &'a BTreeSet<String>,
        opt_unboxed_methods: &'a BTreeMap<String, OptUnboxedMethodKind>,
        checked_overflow: bool,
        string_globals: &'a mut Vec<(String, String)>,
        string_intern: &'a mut BTreeMap<String, String>,
        unit_enum_tags: &'a mut BTreeSet<i64>,
        rcmask_globals: &'a mut Vec<(String, Vec<u64>)>,
        const_obj_globals: &'a mut Vec<(String, i64, i64, i64, Vec<u8>)>,
        debug_sp_id: Option<u32>,
        dbg_locs: &'a mut Vec<(u32, u32, u32, u32)>,
        next_md_id: &'a mut u32,
    ) -> Self {
        Self {
            alias_bases,
            records,
            record_names,
            enum_names,
            field_to_idx,
            enum_tags,
            enum_variants,
            fn_metas,
            syscall_map,
            layout_engine,
            extern_fns,
            static_globals: &EMPTY_STATIC_GLOBALS,
            const_str_lits: &EMPTY_CONST_STRS,
            text_cmp_nodes: &EMPTY_TEXT_CMP_NODES,
            rodata_arrays: &EMPTY_RODATA_ARRAYS,
            dyn_interfaces,
            vtable_ifaces,
            proved_safe_indices,
            proved_no_overflow,
            proved_nonzero_divs: &EMPTY_PROOF_SET,
            non_escaping_vars,
            stack_promotable_vars,
            last_use_move_nodes,
            non_escaping_pod_params,
            sret_pod_fns,
            opt_unboxed_fns,
            opt_unboxed_methods,
            checked_overflow,
            string_globals,
            string_intern,
            unit_enum_tags,
            rcmask_globals,
            const_obj_globals,
            debug_sp_id,
            dbg_locs,
            next_md_id,
            tmp: 0,
            lbl: 0,
            slot_id: 0,
            entry_allocas: String::new(),
            code: String::new(),
            var_ptrs: BTreeMap::new(),
            var_types: BTreeMap::new(),
            inout_vars: BTreeSet::new(),
            owned_rc_vars: BTreeSet::new(),
            borrowed_rc_vars: BTreeSet::new(),
            always_unique_vars: BTreeSet::new(),
            fresh_heap_unique_vars: BTreeSet::new(),
            known_flat_pod_list_vars: BTreeSet::new(),
            flat_pod_push_cache: BTreeMap::new(),
            always_unique_fields: BTreeSet::new(),
            pending_inout_unique_hoists: BTreeMap::new(),
            stack_promoted_locals: BTreeSet::new(),
            stack_record_allocas: BTreeMap::new(),
            stack_cstruct_allocas: BTreeMap::new(),
            stack_array_allocas: BTreeMap::new(),
            interproc_uniqueness: &EMPTY_INTERPROC_UNIQUENESS,
            cur_stack_promotable: BTreeSet::new(),
            fn_calls_freeze: false,
            cur_last_use_move_nodes: BTreeSet::new(),
            active_arena_mark: None,
            no_cow_active: false,
            no_runtime: false,
            rc_scopes: Vec::new(),
            stack_rc_scopes: Vec::new(),
            temp_rc_scopes: Vec::new(),
            loop_stack: Vec::new(),
            fn_returns_rc: false,
            fn_ret_ty: None,
            sret_out: None,
            opt_unboxed_ret: false,
            self_var: None,
            cur_fn_preemptible: false,
            async_preempt_ctx: None,
            cur_fn_name: String::new(),
            cur_fn_musttail: false,
            cur_fn_param_count: 0,
            source_files: &[],
            drop_tags: &EMPTY_DROP_TAGS,
            has_drops: false,
            c_abi_arch: CAbiArch::from_triple(None),
            cross_unit_linkage: false,
            lib_export_mode: false,
            string_prefix: ".str.".to_string(),
            enable_trace: false,
            trace_active: false,
            target_cpu_attr: false,
            target_is_macho: false,
            terminated: false,
        }
    }

    pub(super) fn emit_rodata_array_load_ir(
        &mut self,
        spec: &taut_syntax::ast_helpers::RodataArraySpec,
        idx_ir: &str,
    ) -> String {
        let gsym = format!("@__taut_rodata_arr_{}", spec.sanitized_symbol());
        let (ety, align) = match spec.elem_bytes {
            1 => ("i8", 1),
            2 => ("i16", 2),
            4 => ("i32", 4),
            _ => ("i64", 8),
        };
        let ep = self.fresh_tmp();
        let raw = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x {}], ptr {}, i64 0, i64 {}\n  {} = load {}, ptr {}, align {}\n",
            ep, spec.len, ety, gsym, idx_ir, raw, ety, ep, align
        ));
        if spec.is_float && spec.elem_bytes == 4 {
            let f32v = self.fresh_tmp();
            let f64v = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  {} = bitcast double {} to i64\n",
                f32v, raw, f64v, f32v, out, f64v
            ));
            return out;
        }
        if spec.elem_bytes < 8 {
            let out = self.fresh_tmp();
            let ext = if spec.signed { "sext" } else { "zext" };
            self.code.push_str(&format!(
                "  {} = {} {} {} to i64\n",
                out, ext, ety, raw
            ));
            out
        } else {
            raw
        }
    }

    pub(super) fn try_emit_musttail_call_ret(&mut self, expr: &Expr) -> Result<bool, String> {
        if !self.cur_fn_musttail
            || self.sret_out.is_some()
            || self.opt_unboxed_ret
            || self.active_arena_mark.is_some()
            || self.no_cow_active
            || self.trace_active
        {
            return Ok(false);
        }
        let ExprKind::Call { callee, args } = &expr.kind else {
            return Ok(false);
        };
        let ExprKind::Ident(fname) = &callee.kind else {
            return Ok(false);
        };
        if args.len() != self.cur_fn_param_count
            || self.extern_fns.contains_key(fname)
            || self.syscall_map.contains_key(fname)
            || self.sret_pod_fns.contains_key(fname)
            || self.opt_unboxed_fns.contains(fname)
            || self.var_ptrs.contains_key(fname)
        {
            return Ok(false);
        }
        let Some(meta) = self.fn_metas.get(fname).cloned() else {
            return Ok(false);
        };
        if meta.params_inout.len() != args.len() || meta.returns_rc != self.fn_returns_rc {
            return Ok(false);
        }
        // Every `inout` argument must be a direct pass-through of a caller `inout` parameter
        // (never an `alloca` pointer from the current stack frame, which LLVM `musttail` forbids).
        for (idx, a) in args.iter().enumerate() {
            if meta.params_inout[idx] {
                match &a.value.kind {
                    ExprKind::Ident(vname) if self.inout_vars.contains(vname) => {}
                    _ => return Ok(false),
                }
            }
        }
        // Perceus soundness gate: if caller has any pending owned RC locals/temps to drop,
        // only emit `musttail` when all value arguments are non-RC scalars (otherwise a
        // borrowed RC arg could be freed by pre-call cleanup before the callee reads it).
        let has_pending_rc_cleanup = self.rc_scopes.iter().any(|s| !s.is_empty())
            || self.temp_rc_scopes.iter().any(|s| !s.is_empty())
            || self.stack_rc_scopes.iter().any(|s| !s.is_empty());
        if has_pending_rc_cleanup {
            for (idx, a) in args.iter().enumerate() {
                if !meta.params_inout[idx] {
                    let aty = self.infer_expr_type(&a.value);
                    if self.type_is_rc(&aty) {
                        return Ok(false);
                    }
                }
            }
        }

        let mut arg_regs: Vec<String> = Vec::with_capacity(args.len());
        let mut arg_temps: Vec<String> = Vec::new();
        for (idx, a) in args.iter().enumerate() {
            if meta.params_inout[idx] {
                if let ExprKind::Ident(vname) = &a.value.kind {
                    let slot = self.var_ptrs[vname].clone();
                    let ptr_i64 = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = load i64, ptr {}\n", ptr_i64, slot));
                    arg_regs.push(ptr_i64);
                }
            } else {
                let v = self.lower_expr_borrowed(&a.value, &mut arg_temps)?;
                if self.terminated {
                    return Ok(true);
                }
                arg_regs.push(v);
            }
        }
        self.flush_temps(&arg_temps);
        self.emit_cleanup_temp_scopes_from(0);
        self.emit_cleanup_scopes_from(0, None);
        let arg_list = arg_regs
            .iter()
            .map(|r| format!("i64 {}", r))
            .collect::<Vec<_>>()
            .join(", ");
        let res = self.fresh_tmp();
        let dbg = self.dbg_suffix(expr.span);
        self.code.push_str(&format!(
            "  {} = musttail call i64 @taut_fn_{}({}){}\n  ret i64 {}{}\n",
            res,
            sanitize(fname),
            arg_list,
            dbg,
            res,
            dbg
        ));
        self.terminated = true;
        Ok(true)
    }

    #[inline]
    pub(super) fn is_index_proved_safe(&self, id: NodeId) -> bool {
        self.proved_safe_indices
            .contains_for(id, Some(&self.cur_fn_name))
    }

    #[inline]
    pub(super) fn is_op_proved_no_overflow(&self, id: NodeId) -> bool {
        self.proved_no_overflow
            .contains_for(id, Some(&self.cur_fn_name))
    }

    #[inline]
    pub(super) fn is_op_proved_nonzero_div(&self, id: NodeId) -> bool {
        self.proved_nonzero_divs
            .contains_for(id, Some(&self.cur_fn_name))
    }

    pub(super) fn emit_cstr_ptr_i64(&mut self, s: &str) -> String {
        let g = self.intern_string_global(s);
        let p = self.fresh_tmp();
        let i = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds i8, ptr @{}, i64 40\n  {} = ptrtoint ptr {} to i64\n",
            p, g, i, p
        ));
        i
    }

    pub(super) fn source_file_for_span(&self, span: Span) -> String {
        self.source_files
            .get(span.file_id as usize)
            .cloned()
            .unwrap_or_else(|| "<input>".to_string())
    }

    pub(super) fn save_lexical(&self) -> LlvmSavedLexical {
        LlvmSavedLexical {
            var_ptrs: self.var_ptrs.clone(),
            var_types: self.var_types.clone(),
            owned_rc_vars: self.owned_rc_vars.clone(),
            borrowed_rc_vars: self.borrowed_rc_vars.clone(),
            known_flat_pod_list_vars: self.known_flat_pod_list_vars.clone(),
            stack_record_allocas: self.stack_record_allocas.clone(),
            stack_cstruct_allocas: self.stack_cstruct_allocas.clone(),
            stack_array_allocas: self.stack_array_allocas.clone(),
        }
    }

    pub(super) fn restore_lexical(&mut self, saved: LlvmSavedLexical) {
        self.var_ptrs = saved.var_ptrs;
        self.var_types = saved.var_types;
        self.owned_rc_vars = saved.owned_rc_vars;
        self.borrowed_rc_vars = saved.borrowed_rc_vars;
        self.known_flat_pod_list_vars = saved.known_flat_pod_list_vars;
        self.stack_record_allocas = saved.stack_record_allocas;
        self.stack_cstruct_allocas = saved.stack_cstruct_allocas;
        self.stack_array_allocas = saved.stack_array_allocas;
    }

    pub(super) fn fresh_tmp(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }

    pub(super) fn fresh_lbl(&mut self, prefix: &str) -> String {
        self.lbl += 1;
        format!("{}_{}", prefix, self.lbl)
    }

    pub(super) fn fresh_var_slot(&mut self, name: &str) -> String {
        self.slot_id += 1;
        let slot = format!("%v_{}_{}", sanitize(name), self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca i64\n  store i64 0, ptr {}\n", slot, slot));
        self.var_ptrs.insert(name.to_string(), slot.clone());
        self.stack_record_allocas.remove(name);
        self.stack_cstruct_allocas.remove(name);
        self.stack_array_allocas.remove(name);
        slot
    }

    pub(super) fn ensure_var_slot(&mut self, name: &str) -> String {
        if let Some(p) = self.var_ptrs.get(name) {
            return p.clone();
        }
        self.fresh_var_slot(name)
    }

    pub(super) fn intern_string_global(&mut self, s: &str) -> String {
        if let Some(g) = self.string_intern.get(s) {
            return g.clone();
        }
        let gname = format!("{}{}", self.string_prefix, self.string_globals.len());
        self.string_globals.push((gname.clone(), s.to_string()));
        self.string_intern.insert(s.to_string(), gname.clone());
        gname
    }

    pub(super) fn intern_rcmask_global(&mut self, words: &[u64]) -> String {
        for (existing_name, existing_words) in self.rcmask_globals.iter() {
            if existing_words.as_slice() == words {
                return existing_name.clone();
            }
        }
        let name = format!(".rcmask.{}.{}", self.string_prefix, self.rcmask_globals.len());
        self.rcmask_globals.push((name.clone(), words.to_vec()));
        name
    }

    pub(super) fn intern_const_obj_global(&mut self, tag: i64, len: i64, cap: i64, bytes: Vec<u8>) -> String {
        for (existing_name, etag, elen, ecap, ebytes) in self.const_obj_globals.iter() {
            if *etag == tag && *elen == len && *ecap == cap && *ebytes == bytes {
                return existing_name.clone();
            }
        }
        let name = format!(".cobj.{}.{}", self.string_prefix, self.const_obj_globals.len());
        self.const_obj_globals.push((name.clone(), tag, len, cap, bytes));
        name
    }

    /// Interns a zero-header raw `.rodata` byte array (`c"..."` / `b"..."`, D-55).
    /// Uses sentinel `tag == -99` in `const_obj_globals` so `ir_module.rs` emits `[N x i8]`.
    pub(super) fn intern_cstr_global(&mut self, bytes: &[u8]) -> String {
        self.intern_const_obj_global(-99, bytes.len() as i64, 0, bytes.to_vec())
    }

    pub(super) fn try_eval_const_scalar_word(&self, e: &Expr, expected_elem_ty: Option<&TypeExpr>) -> Option<i64> {
        let exp_name = expected_elem_ty.and_then(|t| match resolve_alias_ty(t, self.alias_bases) {
            TypeExpr::Named { name, .. } => Some(name),
            _ => None,
        });
        if matches!(exp_name.as_deref(), Some("Float16" | "BFloat16")) {
            return None;
        }
        match &e.kind {
            ExprKind::Int(n) => match exp_name.as_deref() {
                Some("Float32") => Some((*n as f32).to_bits() as u32 as i64),
                Some("Float" | "Float64") => Some((*n as f64).to_bits() as i64),
                _ => Some(*n),
            },
            ExprKind::Float(x) => match exp_name.as_deref() {
                Some("Float32") => Some((*x as f32).to_bits() as u32 as i64),
                _ => Some(x.to_bits() as i64),
            },
            ExprKind::Bool(b) => Some(if *b { 1 } else { 0 }),
            ExprKind::Unary { op: UnOp::Neg, expr: operand } => match &operand.kind {
                ExprKind::Int(n) => {
                    let v = n.wrapping_neg();
                    match exp_name.as_deref() {
                        Some("Float32") => Some((v as f32).to_bits() as u32 as i64),
                        Some("Float" | "Float64") => Some((v as f64).to_bits() as i64),
                        _ => Some(v),
                    }
                }
                ExprKind::Float(x) => {
                    let v = -*x;
                    match exp_name.as_deref() {
                        Some("Float32") => Some((v as f32).to_bits() as u32 as i64),
                        _ => Some(v.to_bits() as i64),
                    }
                }
                _ => None,
            },
            ExprKind::Cast { expr: inner, ty } => {
                let target_name = match resolve_alias_ty(ty, self.alias_bases) {
                    TypeExpr::Named { name, .. } => name,
                    _ => return None,
                };
                match target_name.as_str() {
                    "Float16" | "BFloat16" => None,
                    "Float32" => match &inner.kind {
                        ExprKind::Float(x) => Some((*x as f32).to_bits() as u32 as i64),
                        ExprKind::Int(n) => Some((*n as f32).to_bits() as u32 as i64),
                        ExprKind::Unary { op: UnOp::Neg, expr: operand } => match &operand.kind {
                            ExprKind::Float(x) => Some(((-*x) as f32).to_bits() as u32 as i64),
                            ExprKind::Int(n) => Some((n.wrapping_neg() as f32).to_bits() as u32 as i64),
                            _ => None,
                        },
                        _ => None,
                    },
                    "Float" | "Float64" => match &inner.kind {
                        ExprKind::Float(x) => Some(x.to_bits() as i64),
                        ExprKind::Int(n) => Some((*n as f64).to_bits() as i64),
                        ExprKind::Unary { op: UnOp::Neg, expr: operand } => match &operand.kind {
                            ExprKind::Float(x) => Some((-*x).to_bits() as i64),
                            ExprKind::Int(n) => Some((n.wrapping_neg() as f64).to_bits() as i64),
                            _ => None,
                        },
                        _ => None,
                    },
                    "Int" | "Int64" | "UInt64" | "USize" => self.try_eval_const_scalar_word(inner, None),
                    "Int32" => self.try_eval_const_scalar_word(inner, None).map(|v| v as i32 as i64),
                    "UInt32" => self.try_eval_const_scalar_word(inner, None).map(|v| v as u32 as i64),
                    "Int16" => self.try_eval_const_scalar_word(inner, None).map(|v| v as i16 as i64),
                    "UInt16" => self.try_eval_const_scalar_word(inner, None).map(|v| v as u16 as i64),
                    "Int8" => self.try_eval_const_scalar_word(inner, None).map(|v| v as i8 as i64),
                    "UInt8" => self.try_eval_const_scalar_word(inner, None).map(|v| v as u8 as i64),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn try_pack_const_scalar_bytes(
        &self,
        elems: &[Expr],
        expected_elem_ty: Option<&TypeExpr>,
        stride: usize,
    ) -> Option<Vec<u8>> {
        let total_bytes = elems.len() * stride;
        let padded_bytes = total_bytes.div_ceil(8).max(1) * 8;
        let mut out = Vec::with_capacity(padded_bytes);
        for e in elems {
            let w = self.try_eval_const_scalar_word(e, expected_elem_ty)?;
            match stride {
                1 => out.push(w as u8),
                2 => out.extend_from_slice(&(w as u16).to_le_bytes()),
                4 => out.extend_from_slice(&(w as u32).to_le_bytes()),
                8 => out.extend_from_slice(&w.to_le_bytes()),
                _ => return None,
            }
        }
        out.resize(padded_bytes, 0);
        Some(out)
    }

    pub(super) fn emit_unit_enum_const(&mut self, tag: i64) -> String {
        if self.drop_tags.contains(&tag) {
            let o = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @taut_rc_alloc(i64 {}, i64 0)\n",
                o, tag
            ));
            return o;
        }
        self.unit_enum_tags.insert(tag);
        let o = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = ptrtoint ptr @.unit_enum.{} to i64\n",
            o, tag
        ));
        o
    }

    pub(super) fn flush_temps(&mut self, temps: &[String]) {
        for v in temps.iter().rev() {
            self.code
                .push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", v));
        }
    }

    pub(super) fn emit_cleanup_scopes_from(&mut self, from_depth: usize, skip_slot: Option<&str>) {
        let scopes: Vec<Vec<(String, String)>> = self.rc_scopes[from_depth..].to_vec();
        for scope in scopes.iter().rev() {
            for (_, slot) in scope.iter().rev() {
                if skip_slot == Some(slot.as_str()) {
                    continue;
                }
                let h = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                    h, slot, h
                ));
            }
        }
        if from_depth < self.stack_rc_scopes.len() {
            let sscopes: Vec<Vec<(String, LlvmRecordLayout)>> =
                self.stack_rc_scopes[from_depth..].to_vec();
            for scope in sscopes.iter().rev() {
                for (slot, layout) in scope.iter().rev() {
                    if skip_slot == Some(slot.as_str()) {
                        continue;
                    }
                    let h = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = load i64, ptr {}\n", h, slot));
                    for fi in 0..layout.fields.len() {
                        if ((layout.rc_mask >> fi) & 1) != 0 {
                            let fv = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n  call void @__tn_rc_dec(i64 {})\n",
                                fv, h, fi, fv
                            ));
                        }
                    }
                }
            }
        }
    }

    pub(super) fn emit_cleanup_temp_scopes_from(&mut self, from_depth: usize) {
        let scopes: Vec<Vec<String>> = self.temp_rc_scopes[from_depth..].to_vec();
        for scope in scopes.iter().rev() {
            for val in scope.iter().rev() {
                self.code
                    .push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", val));
            }
        }
    }

    pub(super) fn find_owned_slot_in_scopes(&self, slot: &str, from_depth: usize) -> bool {
        self.rc_scopes[from_depth..]
            .iter()
            .any(|sc| sc.iter().any(|(_, s)| s == slot))
    }

    pub(super) fn type_is_rc(&self, ty: &TypeExpr) -> bool {
        is_rc_type_expr(ty, self.alias_bases, self.record_names, self.enum_names)
    }

    pub(super) fn dbg_suffix(&mut self, span: Span) -> String {
        if let Some(sp_id) = self.debug_sp_id {
            let line = span.line.max(1) as u32;
            let col = span.col.max(1) as u32;
            let loc_id = *self.next_md_id;
            *self.next_md_id += 1;
            self.dbg_locs.push((loc_id, line, col, sp_id));
            format!(", !dbg !{}", loc_id)
        } else {
            String::new()
        }
    }

    pub(super) fn list_elem_ty(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        let resolved = resolve_alias_ty(ty, self.alias_bases);
        match resolved {
            TypeExpr::Array { elem, .. } => Some(*elem),
            TypeExpr::Named { name, args, .. } if name == "List" && !args.is_empty() => {
                Some(args[0].clone())
            }
            _ => None,
        }
    }

    pub(super) fn array_layout(&self, ty: &TypeExpr) -> Option<(TypeExpr, usize, usize, bool)> {
        if let TypeExpr::Array { elem, len, .. } = resolve_alias_ty(ty, self.alias_bases) {
            let is_rc = self.type_is_rc(&elem) && !self.is_c_value_type(&elem);
            let stride = if is_rc {
                8
            } else {
                self.layout_engine.size_and_align(&elem).0.max(1)
            };
            return Some((*elem, len, stride, is_rc));
        }
        None
    }

    pub(super) fn is_c_value_type(&self, ty: &TypeExpr) -> bool {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, .. } => self
                .records
                .get(&name)
                .is_some_and(|r| r.c_layout.is_some()),
            TypeExpr::Array { elem, .. } => !self.type_is_rc(&elem) || self.is_c_value_type(&elem),
            _ => false,
        }
    }

    /// LLVM scalar element type for a stack-allocated `[T; N]` (`alloca { [5 x i64], [N x elem_ty] }`).
    /// Returns `None` when `elem_ty` is a composite C-value struct/nested array (backed by `[total_bytes x i8]`).
    pub(super) fn llvm_stack_array_elem_ty(&self, elem_ty: &TypeExpr) -> Option<&'static str> {
        let resolved = resolve_alias_ty(elem_ty, self.alias_bases);
        if self.is_c_value_type(&resolved) {
            return None;
        }
        match scalar_kind_of_ty(&resolved, self.alias_bases) {
            Some(ScalarKind::I8 | ScalarKind::U8) => Some("i8"),
            Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => {
                Some("i16")
            }
            Some(ScalarKind::I32 | ScalarKind::U32 | ScalarKind::F32) => Some("i32"),
            None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => {
                Some("i8")
            }
            _ => Some("i64"),
        }
    }

    pub(super) fn emit_cstruct_alloc(&mut self, size: usize, align: usize) -> String {
        let obj = self.fresh_tmp();
        if align > 8 {
            self.code.push_str(&format!(
                "  {} = call i64 @taut_cstruct_alloc_aligned(i64 {}, i64 {})\n",
                obj, size, align
            ));
        } else {
            self.code.push_str(&format!(
                "  {} = call i64 @taut_cstruct_alloc(i64 {})\n",
                obj, size
            ));
        }
        obj
    }

    /// Allocates a zero-heap stack fixed-size array `{ [hdr_words x i64], [N x elem_ty] }` (or
    /// `{ [hdr_words x i64], [total_bytes x i8] }` for composite POD elements) with Perceus stack header
    /// (`rc = -2, tag = 12|26, len = total_bytes`), returning `(alloca_reg, data_ptr, obj_i64, payload_ty_ir, hdr_words)`.
    pub(super) fn emit_stack_array_alloca(
        &mut self,
        elem_ty: &TypeExpr,
        alen: usize,
        stride: usize,
    ) -> (String, String, String, &'static str, usize) {
        let total_bytes = alen * stride;
        let payload_words = (total_bytes + 7).div_ceil(8).max(1);
        let elem_ir = self.llvm_stack_array_elem_ty(elem_ty).unwrap_or("i8");
        let arr_count = if self.llvm_stack_array_elem_ty(elem_ty).is_some() {
            alen
        } else {
            total_bytes.max(1)
        };
        let (_, elem_align) = self.layout_engine.size_and_align(elem_ty);
        let align = elem_align.max(8);
        let (tag_val, hdr_words, pad_meta) = if align > 8 {
            let data_off = (40 + align - 1) & !(align - 1);
            let pad_bytes = data_off - 40;
            (26i64, data_off / 8, Some((pad_bytes as u64) | ((align as u64) << 32)))
        } else {
            (12i64, 5usize, None)
        };
        let agg_ty = format!("{{ [{} x i64], [{} x {}] }}", hdr_words, arr_count, elem_ir);
        self.slot_id += 1;
        let stka = format!("%stka_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca {}, align {}\n", stka, agg_ty, align));
        let p_rc = self.fresh_tmp();
        let p_tag = self.fresh_tmp();
        let p_len = self.fresh_tmp();
        let p_cap = self.fresh_tmp();
        let p_mask = self.fresh_tmp();
        let data_ptr = self.fresh_tmp();
        let obj = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 0\n  store i64 -2, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 1\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 2\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 3\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 4\n  store i64 0, ptr {}, align 8\n",
            p_rc, agg_ty, stka, p_rc,
            p_tag, agg_ty, stka, tag_val, p_tag,
            p_len, agg_ty, stka, total_bytes, p_len,
            p_cap, agg_ty, stka, (hdr_words - 5) + payload_words, p_cap,
            p_mask, agg_ty, stka, p_mask,
        ));
        if let Some(meta) = pad_meta {
            let p_meta = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 5\n  store i64 {}, ptr {}, align 8\n",
                p_meta, agg_ty, stka, meta as i64, p_meta
            ));
        }
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 0\n  {} = ptrtoint ptr {} to i64\n",
            data_ptr, agg_ty, stka,
            obj, stka
        ));
        (stka, data_ptr, obj, elem_ir, hdr_words)
    }

    /// Emits a zero-cost bounds check for `[T; N]` ONLY when L0Fast did not statically prove
    /// `0 <= idx < N` (`!self.is_index_proved_safe(node_id)`).
    pub(super) fn emit_fixed_array_bounds_check(&mut self, idx_val: &str, alen: usize, node_id: NodeId) {
        if self.is_index_proved_safe(node_id) {
            return;
        }
        let g = self.intern_string_global("index out of bounds");
        let oob_cmp = self.fresh_tmp();
        let ok_lbl = self.fresh_lbl("ab_ok");
        let oob_lbl = self.fresh_lbl("ab_oob");
        let msg_i = self.fresh_tmp();
        let _trap = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = ptrtoint ptr @{} to i64\n  {} = call i64 @taut_rt_panic(i64 {}, i64 0, i64 0)\n  unreachable\n{}:\n",
            oob_cmp, idx_val, alen, oob_cmp, ok_lbl, oob_lbl, oob_lbl, msg_i, g, _trap, msg_i, ok_lbl
        ));
    }

    /// Ensures an `inout` or heap `[T; N]` / C-struct handle is writable in-place WITHOUT heap
    /// allocation when stack-backed (`rc == -2`) or uniquely owned (`rc == 1`); falls back to
    /// `@__tn_rc_ensure_unique` only if `rc > 1`.
    pub(super) fn emit_ensure_unique_cstruct_or_stack(&mut self, obj_val: &str) -> String {
        let p = self.fresh_tmp();
        let rc = self.fresh_tmp();
        let is_shared = self.fresh_tmp();
        let cow_lbl = self.fresh_lbl("cs_cow");
        let done_lbl = self.fresh_lbl("cs_uniq");
        let cur_lbl = self.fresh_lbl("cs_chk");
        let cloned = self.fresh_tmp();
        let res = self.fresh_tmp();
        self.code.push_str(&format!(
            "  br label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8\n  {} = icmp sgt i64 {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  br label %{}\n{}:\n  {} = phi i64 [ {}, %{} ], [ {}, %{} ]\n",
            cur_lbl, cur_lbl, p, obj_val, rc, p, is_shared, rc, is_shared, cow_lbl, done_lbl,
            cow_lbl, cloned, obj_val, done_lbl,
            done_lbl, res, obj_val, cur_lbl, cloned, cow_lbl
        ));
        res
    }

    /// Materializes a stack-backed (`rc < 0`) C-value `[T; N]` / C-struct into a fresh heap
    /// `taut_cstruct_alloc` (or `taut_cstruct_alloc_aligned`) when escaping a function return or heap container; otherwise increments RC.
    pub(super) fn emit_materialize_if_stack_cstruct(&mut self, obj_val: &str, total_bytes: usize, align: usize) -> String {
        let p = self.fresh_tmp();
        let rc = self.fresh_tmp();
        let is_stk = self.fresh_tmp();
        let chk_lbl = self.fresh_lbl("mat_chk");
        let stk_lbl = self.fresh_lbl("mat_stk");
        let heap_lbl = self.fresh_lbl("mat_hp");
        let done_lbl = self.fresh_lbl("mat_ok");
        let dst_i = self.fresh_tmp();
        let dst_p = self.fresh_tmp();
        let src_i = self.fresh_tmp();
        let src_p = self.fresh_tmp();
        let inc = self.fresh_tmp();
        let res = self.fresh_tmp();
        let mc = self.c_abi_arch.memcpy_intrinsic();
        let sz_ty = self.c_abi_arch.size_t_ty();
        self.code.push_str(&format!(
            "  br label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8\n  {} = icmp slt i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
            chk_lbl, chk_lbl, p, obj_val, rc, p, is_stk, rc, is_stk, stk_lbl, heap_lbl, stk_lbl
        ));
        let fresh = self.emit_cstruct_alloc(total_bytes, align);
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n  br label %{}\n{}:\n  {} = call i64 @__tn_rc_inc(i64 {})\n  br label %{}\n{}:\n  {} = phi i64 [ {}, %{} ], [ {}, %{} ]\n",
            dst_i, fresh, dst_p, dst_i, src_i, obj_val, src_p, src_i,
            mc, dst_p, src_p, sz_ty, total_bytes, done_lbl,
            heap_lbl, inc, obj_val, done_lbl,
            done_lbl, res, fresh, stk_lbl, inc, heap_lbl
        ));
        res
    }

    /// Initializes a fixed-size POD `[T; N]` directly into `dst_ptr` (a stack `alloca` or inline
    /// C-struct field byte pointer) with ZERO heap `taut_cstruct_alloc` calls.
    pub(super) fn emit_init_fixed_array_into_ptr(
        &mut self,
        dst_ptr: &str,
        value: &Expr,
        elem_ty: &TypeExpr,
        alen: usize,
        stride: usize,
    ) -> Result<(), String> {
        let total_bytes = alen * stride;
        if let Some((rep_val, _)) = taut_syntax::ast_helpers::expr_as_array_repeat(value) {
            let mut temps = Vec::new();
            let val = self.lower_expr_borrowed_expected(rep_val, Some(elem_ty), &mut temps)?;
            if self.terminated {
                return Ok(());
            }
            if alen <= 16 {
                for idx in 0..alen {
                    self.emit_mem_store_ptr(dst_ptr, (idx * stride) as i64, &val, elem_ty, false)?;
                }
            } else {
                self.slot_id += 1;
                let islot = format!("%stkarrep_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca i64\n", islot));
                let hdr = self.fresh_lbl("stkarr_hdr");
                let bdy = self.fresh_lbl("stkarr_bdy");
                let end = self.fresh_lbl("stkarr_end");
                self.code.push_str(&format!(
                    "  store i64 0, ptr {}\n  br label %{}\n{}:\n",
                    islot, hdr, hdr
                ));
                let cur = self.fresh_tmp();
                let cmp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = icmp slt i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    cur, islot, cmp, cur, alen, cmp, bdy, end, bdy
                ));
                let boff = self.fresh_tmp();
                let eptr = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                    boff, cur, stride, eptr, dst_ptr, boff
                ));
                self.emit_mem_store_ptr(&eptr, 0, &val, elem_ty, false)?;
                let nxt = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = add i64 {}, 1\n  store i64 {}, ptr {}\n  br label %{}\n{}:\n",
                    nxt, cur, nxt, islot, hdr, end
                ));
            }
            self.flush_temps(&temps);
            return Ok(());
        }
        if let Some(elems) = taut_syntax::ast_helpers::expr_as_list_elems(value) {
            let tscope = self.temp_rc_scopes.len();
            self.temp_rc_scopes.push(Vec::new());
            for (idx, el) in elems.iter().enumerate() {
                let mut etemps = Vec::new();
                let v = self.lower_expr_borrowed_expected(el, Some(elem_ty), &mut etemps)?;
                if self.terminated {
                    self.temp_rc_scopes.pop();
                    return Ok(());
                }
                self.temp_rc_scopes[tscope].extend(etemps);
                self.emit_mem_store_ptr(dst_ptr, (idx * stride) as i64, &v, elem_ty, false)?;
            }
            let temps = self.temp_rc_scopes.pop().unwrap();
            self.flush_temps(&temps);
            return Ok(());
        }
        // Value-semantics copy from another `[T; N]` expression (`let b = a`, `let b = rec.arr`, etc.)
        let mut temps = Vec::new();
        let src_obj = self.lower_expr_borrowed(value, &mut temps)?;
        if self.terminated {
            return Ok(());
        }
        let src_i = self.fresh_tmp();
        let src_p = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
            src_i, src_obj, src_p, src_i
        ));
        self.emit_memcpy_bytes(dst_ptr, &src_p, total_bytes);
        self.flush_temps(&temps);
        Ok(())
    }

    pub(super) fn emit_memcpy_bytes(&mut self, dst_ptr: &str, src_ptr: &str, total_bytes: usize) {
        if total_bytes == 0 {
            return;
        }
        // DEF-77: Under freestanding / `--no-runtime`, large `@llvm.memcpy` calls can still lower
        // to an external `call @memcpy` libcall even when `"no-builtins"` is set; emit an inline
        // byte copy loop instead (which `"no-builtins"` keeps free of `LoopIdiomRecognize`).
        if self.no_runtime && total_bytes > 16 {
            self.slot_id += 1;
            let islot = format!("%ncpy_i_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca i64\n", islot));
            let hdr = self.fresh_lbl("ncpy_hdr");
            let bdy = self.fresh_lbl("ncpy_bdy");
            let end = self.fresh_lbl("ncpy_end");
            self.code.push_str(&format!(
                "  store i64 0, ptr {}\n  br label %{}\n{}:\n",
                islot, hdr, hdr
            ));
            let cur = self.fresh_tmp();
            let cmp = self.fresh_tmp();
            let sp = self.fresh_tmp();
            let dp = self.fresh_tmp();
            let bv = self.fresh_tmp();
            let nxt = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}\n  {} = icmp slt i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  {} = load i8, ptr {}, align 1\n  store i8 {}, ptr {}, align 1\n  {} = add i64 {}, 1\n  store i64 {}, ptr {}\n  br label %{}\n{}:\n",
                cur, islot, cmp, cur, total_bytes, cmp, bdy, end, bdy,
                sp, src_ptr, cur, dp, dst_ptr, cur, bv, sp, bv, dp,
                nxt, cur, nxt, islot, hdr, end
            ));
            return;
        }
        let mc = self.c_abi_arch.memcpy_intrinsic();
        let sz_ty = self.c_abi_arch.size_t_ty();
        self.code.push_str(&format!(
            "  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
            mc, dst_ptr, src_ptr, sz_ty, total_bytes
        ));
    }

    pub(super) fn ptr_pointee_ty(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        if let TypeExpr::Named { name, args, .. } = resolve_alias_ty(ty, self.alias_bases) {
            if (name == "Ptr" || name == "MutPtr") && !args.is_empty() {
                return Some(args[0].clone());
            }
            if name == "CStr" {
                return Some(named_ty("UInt8"));
            }
        }
        None
    }

    pub(super) fn scalar_kind_of_expr(&self, expr: &Expr) -> Option<ScalarKind> {
        let ty = self.infer_expr_type(expr);
        if let Some(sk) = scalar_kind_of_ty(&ty, self.alias_bases) {
            return Some(sk);
        }
        match &expr.kind {
            ExprKind::Float(_) => Some(ScalarKind::F64),
            ExprKind::Cast { ty, .. } => scalar_kind_of_ty(ty, self.alias_bases),
            ExprKind::TryCast { .. } => None,
            ExprKind::Unary { op: UnOp::Neg | UnOp::BitNot, expr: inner } => {
                self.scalar_kind_of_expr(inner)
            }
            ExprKind::Binary { op, left, right }
                if matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Shl
                        | BinOp::Shr
                ) =>
            {
                let lk = self.scalar_kind_of_expr(left);
                let rk = self.scalar_kind_of_expr(right);
                match (lk, rk) {
                    (Some(ScalarKind::I64), Some(k)) if k != ScalarKind::I64 && matches!(left.kind, ExprKind::Int(_)) => Some(k),
                    (Some(ScalarKind::F32), _) | (_, Some(ScalarKind::F32)) => Some(ScalarKind::F32),
                    (Some(ScalarKind::F16), _) | (_, Some(ScalarKind::F16)) => Some(ScalarKind::F16),
                    (Some(ScalarKind::BF16), _) | (_, Some(ScalarKind::BF16)) => Some(ScalarKind::BF16),
                    (Some(k), _) => Some(k),
                    (None, k) => k,
                }
            }
            _ => None,
        }
    }

    pub(super) fn normalize_scalar(&mut self, val: &str, kind: ScalarKind) -> String {
        match kind {
            ScalarKind::I8 | ScalarKind::U8 | ScalarKind::I16 | ScalarKind::U16 | ScalarKind::I32 | ScalarKind::U32 => {
                let ity = match kind {
                    ScalarKind::I8 | ScalarKind::U8 => "i8",
                    ScalarKind::I16 | ScalarKind::U16 => "i16",
                    _ => "i32",
                };
                let ext = if kind.is_unsigned() { "zext" } else { "sext" };
                let tr = self.fresh_tmp();
                let ex = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to {}\n  {} = {} {} {} to i64\n",
                    tr, val, ity, ex, ext, ity, tr
                ));
                ex
            }
            ScalarKind::I64 | ScalarKind::U64 | ScalarKind::F16 | ScalarKind::BF16 | ScalarKind::F32 | ScalarKind::F64 => val.to_string(),
        }
    }

    pub(super) fn emit_mem_load_ptr(
        &mut self,
        base_ptr: &str,
        byte_off: i64,
        ty: &TypeExpr,
        volatile: bool,
    ) -> Result<String, String> {
        let resolved = resolve_alias_ty(ty, self.alias_bases);
        let ptr = if byte_off == 0 {
            base_ptr.to_string()
        } else {
            let gp = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                gp, base_ptr, byte_off
            ));
            gp
        };
        if self.is_c_value_type(&resolved) {
            let (sz, al) = self.layout_engine.size_and_align(&resolved);
            let obj = self.emit_cstruct_alloc(sz, al);
            let dst_i = self.fresh_tmp();
            let dst_p = self.fresh_tmp();
            let mc = self.c_abi_arch.memcpy_intrinsic();
            let sz_ty = self.c_abi_arch.size_t_ty();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                dst_i, obj, dst_p, dst_i, mc, dst_p, ptr, sz_ty, sz
            ));
            return Ok(obj);
        }
        let vol = if volatile { "volatile " } else { "" };
        let sk = scalar_kind_of_ty(&resolved, self.alias_bases);
        let (ity, ext) = match sk {
            Some(ScalarKind::I8) => ("i8", Some("sext")),
            Some(ScalarKind::U8) => ("i8", Some("zext")),
            Some(ScalarKind::I16) => ("i16", Some("sext")),
            Some(ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => ("i16", Some("zext")),
            Some(ScalarKind::I32) => ("i32", Some("sext")),
            Some(ScalarKind::U32 | ScalarKind::F32) => ("i32", Some("zext")),
            None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => {
                ("i8", Some("zext"))
            }
            _ => ("i64", None),
        };
        let ld = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = load {}{}, ptr {}, align 1\n",
            ld, vol, ity, ptr
        ));
        if let Some(ex_op) = ext {
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = {} {} {} to i64\n",
                out, ex_op, ity, ld
            ));
            Ok(out)
        } else {
            Ok(ld)
        }
    }

    pub(super) fn emit_mem_load(
        &mut self,
        base_ptr_i64: &str,
        byte_off: i64,
        ty: &TypeExpr,
        volatile: bool,
    ) -> Result<String, String> {
        let bp = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, base_ptr_i64));
        self.emit_mem_load_ptr(&bp, byte_off, ty, volatile)
    }

    pub(super) fn emit_mem_store_ptr(
        &mut self,
        base_ptr: &str,
        byte_off: i64,
        val_i64: &str,
        ty: &TypeExpr,
        volatile: bool,
    ) -> Result<(), String> {
        let resolved = resolve_alias_ty(ty, self.alias_bases);
        let ptr = if byte_off == 0 {
            base_ptr.to_string()
        } else {
            let gp = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                gp, base_ptr, byte_off
            ));
            gp
        };
        if self.is_c_value_type(&resolved) {
            let (sz, _) = self.layout_engine.size_and_align(&resolved);
            let src_i = self.fresh_tmp();
            let src_p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                src_i, val_i64, src_p, src_i
            ));
            self.emit_memcpy_bytes(&ptr, &src_p, sz);
            return Ok(());
        }
        let vol = if volatile { "volatile " } else { "" };
        let sk = scalar_kind_of_ty(&resolved, self.alias_bases);
        let ity = match sk {
            Some(ScalarKind::I8 | ScalarKind::U8) => "i8",
            Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => "i16",
            Some(ScalarKind::I32 | ScalarKind::U32 | ScalarKind::F32) => "i32",
            None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => "i8",
            _ => "i64",
        };
        if ity == "i64" {
            self.code.push_str(&format!(
                "  store {}i64 {}, ptr {}, align 1\n",
                vol, val_i64, ptr
            ));
        } else {
            let tr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to {}\n  store {}{} {}, ptr {}, align 1\n",
                tr, val_i64, ity, vol, ity, tr, ptr
            ));
        }
        Ok(())
    }

    pub(super) fn emit_mem_store(
        &mut self,
        base_ptr_i64: &str,
        byte_off: i64,
        val_i64: &str,
        ty: &TypeExpr,
        volatile: bool,
    ) -> Result<(), String> {
        let bp = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, base_ptr_i64));
        self.emit_mem_store_ptr(&bp, byte_off, val_i64, ty, volatile)
    }

    pub(super) fn emit_f16_to_float(&mut self, val_i64: &str) -> String {
        let t = self.fresh_tmp();
        let h = self.fresh_tmp();
        let f = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = trunc i64 {} to i16\n  {} = bitcast i16 {} to half\n  {} = fpext half {} to float\n",
            t, val_i64, h, t, f, h
        ));
        f
    }

    pub(super) fn emit_float_to_f16(&mut self, val_f32: &str) -> String {
        let h = self.fresh_tmp();
        let b = self.fresh_tmp();
        let z = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = fptrunc float {} to half\n  {} = bitcast half {} to i16\n  {} = zext i16 {} to i64\n",
            h, val_f32, b, h, z, b
        ));
        z
    }

    pub(super) fn emit_bf16_to_float(&mut self, val_i64: &str) -> String {
        let t = self.fresh_tmp();
        let z = self.fresh_tmp();
        let s = self.fresh_tmp();
        let f = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = trunc i64 {} to i16\n  {} = zext i16 {} to i32\n  {} = shl i32 {}, 16\n  {} = bitcast i32 {} to float\n",
            t, val_i64, z, t, s, z, f, s
        ));
        f
    }

    pub(super) fn emit_float_to_bf16(&mut self, val_f32: &str) -> String {
        let b = self.fresh_tmp();
        let hi = self.fresh_tmp();
        let lsb = self.fresh_tmp();
        let bias = self.fresh_tmp();
        let rnd = self.fresh_tmp();
        let sh = self.fresh_tmp();
        let m = self.fresh_tmp();
        let z = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = bitcast float {} to i32\n  {} = lshr i32 {}, 16\n  {} = and i32 {}, 1\n  {} = add i32 {}, 32767\n  {} = add i32 {}, {}\n  {} = lshr i32 {}, 16\n  {} = and i32 {}, 65535\n  {} = zext i32 {} to i64\n",
            b, val_f32, hi, b, lsb, hi, bias, lsb, rnd, b, bias, sh, rnd, m, sh, z, m
        ));
        z
    }

    pub(super) fn emit_cast(&mut self, val: &str, src_ty: &TypeExpr, dst_ty: &TypeExpr) -> String {
        let src_base = resolve_alias_ty(src_ty, self.alias_bases);
        let dst_base = resolve_alias_ty(dst_ty, self.alias_bases);
        let src_sk = scalar_kind_of_ty(&src_base, self.alias_bases);
        let dst_sk = scalar_kind_of_ty(&dst_base, self.alias_bases);

        if matches!(&dst_base, TypeExpr::Named { name, .. } if name == "Bool") {
            let c = self.fresh_tmp();
            let z = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  {} = zext i1 {} to i64\n",
                c, val, z, c
            ));
            return z;
        }
        match (src_sk, dst_sk) {
            (Some(ScalarKind::F16), Some(ScalarKind::F16))
            | (Some(ScalarKind::BF16), Some(ScalarKind::BF16)) => val.to_string(),
            (Some(ScalarKind::F16), Some(ScalarKind::F32)) => {
                let f = self.emit_f16_to_float(val);
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    b, f, z, b
                ));
                z
            }
            (Some(ScalarKind::BF16), Some(ScalarKind::F32)) => {
                let f = self.emit_bf16_to_float(val);
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    b, f, z, b
                ));
                z
            }
            (Some(ScalarKind::F16), Some(ScalarKind::F64)) => {
                let f = self.emit_f16_to_float(val);
                let d = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = fpext float {} to double\n  {} = bitcast double {} to i64\n",
                    d, f, b, d
                ));
                b
            }
            (Some(ScalarKind::BF16), Some(ScalarKind::F64)) => {
                let f = self.emit_bf16_to_float(val);
                let d = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = fpext float {} to double\n  {} = bitcast double {} to i64\n",
                    d, f, b, d
                ));
                b
            }
            (Some(ScalarKind::F64), Some(ScalarKind::F16)) => {
                let d = self.fresh_tmp();
                let f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  {} = fptrunc double {} to float\n",
                    d, val, f, d
                ));
                self.emit_float_to_f16(&f)
            }
            (Some(ScalarKind::F64), Some(ScalarKind::BF16)) => {
                let d = self.fresh_tmp();
                let f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  {} = fptrunc double {} to float\n",
                    d, val, f, d
                ));
                self.emit_float_to_bf16(&f)
            }
            (Some(ScalarKind::F32), Some(ScalarKind::F16)) => {
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                    t, val, f, t
                ));
                self.emit_float_to_f16(&f)
            }
            (Some(ScalarKind::F32), Some(ScalarKind::BF16)) => {
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                    t, val, f, t
                ));
                self.emit_float_to_bf16(&f)
            }
            (Some(ScalarKind::F16), Some(ScalarKind::BF16)) => {
                let f = self.emit_f16_to_float(val);
                self.emit_float_to_bf16(&f)
            }
            (Some(ScalarKind::BF16), Some(ScalarKind::F16)) => {
                let f = self.emit_bf16_to_float(val);
                self.emit_float_to_f16(&f)
            }
            (Some(ScalarKind::F16), Some(dk)) if dk.is_int() => {
                let f = self.emit_f16_to_float(val);
                let i = self.fresh_tmp();
                let op = if dk.is_unsigned() { "fptoui" } else { "fptosi" };
                self.code.push_str(&format!("  {} = {} float {} to i64\n", i, op, f));
                self.normalize_scalar(&i, dk)
            }
            (Some(ScalarKind::BF16), Some(dk)) if dk.is_int() => {
                let f = self.emit_bf16_to_float(val);
                let i = self.fresh_tmp();
                let op = if dk.is_unsigned() { "fptoui" } else { "fptosi" };
                self.code.push_str(&format!("  {} = {} float {} to i64\n", i, op, f));
                self.normalize_scalar(&i, dk)
            }
            (sk, Some(ScalarKind::F16)) if sk != Some(ScalarKind::F16) => {
                let f = self.fresh_tmp();
                let op = if sk.is_some_and(|k| k.is_unsigned()) { "uitofp" } else { "sitofp" };
                self.code.push_str(&format!("  {} = {} i64 {} to float\n", f, op, val));
                self.emit_float_to_f16(&f)
            }
            (sk, Some(ScalarKind::BF16)) if sk != Some(ScalarKind::BF16) => {
                let f = self.fresh_tmp();
                let op = if sk.is_some_and(|k| k.is_unsigned()) { "uitofp" } else { "sitofp" };
                self.code.push_str(&format!("  {} = {} i64 {} to float\n", f, op, val));
                self.emit_float_to_bf16(&f)
            }
            (Some(ScalarKind::F64), Some(ScalarKind::F32)) => {
                let d = self.fresh_tmp();
                let f = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  {} = fptrunc double {} to float\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    d, val, f, d, b, f, z, b
                ));
                z
            }
            (Some(ScalarKind::F32), Some(ScalarKind::F64)) => {
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                let d = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  {} = bitcast double {} to i64\n",
                    t, val, f, t, d, f, b, d
                ));
                b
            }
            (Some(ScalarKind::F64), Some(dk)) if dk.is_int() => {
                let d = self.fresh_tmp();
                let i = self.fresh_tmp();
                let op = if dk.is_unsigned() { "fptoui" } else { "fptosi" };
                self.code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  {} = {} double {} to i64\n",
                    d, val, i, op, d
                ));
                self.normalize_scalar(&i, dk)
            }
            (Some(ScalarKind::F32), Some(dk)) if dk.is_int() => {
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                let i = self.fresh_tmp();
                let op = if dk.is_unsigned() { "fptoui" } else { "fptosi" };
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = {} float {} to i64\n",
                    t, val, f, t, i, op, f
                ));
                self.normalize_scalar(&i, dk)
            }
            (sk, Some(ScalarKind::F64)) if sk != Some(ScalarKind::F64) => {
                let d = self.fresh_tmp();
                let b = self.fresh_tmp();
                let op = if sk.is_some_and(|k| k.is_unsigned()) { "uitofp" } else { "sitofp" };
                self.code.push_str(&format!(
                    "  {} = {} i64 {} to double\n  {} = bitcast double {} to i64\n",
                    d, op, val, b, d
                ));
                b
            }
            (sk, Some(ScalarKind::F32)) if sk != Some(ScalarKind::F32) => {
                let f = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                let op = if sk.is_some_and(|k| k.is_unsigned()) { "uitofp" } else { "sitofp" };
                self.code.push_str(&format!(
                    "  {} = {} i64 {} to float\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    f, op, val, b, f, z, b
                ));
                z
            }
            (_, Some(dk)) => self.normalize_scalar(val, dk),
            _ => val.to_string(),
        }
    }

    pub(super) fn emit_extern_c_call(
        &mut self,
        ef: &ExternFnDecl,
        args: &[CallArg],
    ) -> Result<String, String> {
        let tscope = self.temp_rc_scopes.len();
        self.temp_rc_scopes.push(Vec::new());
        let mut c_args = Vec::with_capacity(args.len() + 2);

        let ret_struct = ef
            .ret_ty
            .as_ref()
            .and_then(|rt| c_struct_layout_of_ty(rt, self.alias_bases, self.records))
            .map(|lay| {
                let mode = classify_c_struct_abi(self.c_abi_arch, &lay, self.alias_bases, self.records);
                (lay, mode)
            });

        let mut sret_slot: Option<(String, usize)> = None;
        if let Some((lay, CAbiStructMode::Indirect { size, align, .. })) = &ret_struct {
            self.slot_id += 1;
            let sret_p = format!("%csret_{}", self.slot_id);
            self.entry_allocas.push_str(&format!(
                "  {} = alloca [{} x i8], align {}\n",
                sret_p, size, align
            ));
            c_args.push(format!("ptr sret([{} x i8]) align {} {}", size, align, sret_p));
            sret_slot = Some((sret_p, lay.size));
        }

        for (i, a) in args.iter().enumerate() {
            let mut atemps = Vec::new();
            let raw = self.lower_expr_borrowed(&a.value, &mut atemps)?;
            if self.terminated {
                self.temp_rc_scopes.pop();
                return Ok("0".into());
            }
            self.temp_rc_scopes[tscope].extend(atemps);
            if let Some(p) = ef.params.get(i) {
                if let Some(lay) = c_struct_layout_of_ty(&p.ty, self.alias_bases, self.records) {
                    let mode = classify_c_struct_abi(self.c_abi_arch, &lay, self.alias_bases, self.records);
                    let dpi = self.fresh_tmp();
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                        dpi, raw, dp, dpi
                    ));
                    let mc = self.c_abi_arch.memcpy_intrinsic();
                    let sz_ty = self.c_abi_arch.size_t_ty();
                    match mode {
                        CAbiStructMode::Direct { llvm_ty, slot_bytes } => {
                            let alloc_sz = slot_bytes.max(lay.size).max(8);
                            self.slot_id += 1;
                            let tmp = format!("%carg_s_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!(
                                "  {} = alloca [{} x i8], align {}\n",
                                tmp,
                                alloc_sz,
                                lay.align.max(8)
                            ));
                            let val = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  store [{} x i8] zeroinitializer, ptr {}\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n  {} = load {}, ptr {}\n",
                                alloc_sz, tmp, mc, tmp, dp, sz_ty, lay.size, val, llvm_ty, tmp
                            ));
                            c_args.push(format!("{} {}", llvm_ty, val));
                        }
                        CAbiStructMode::Pair { eb0, eb1 } => {
                            self.slot_id += 1;
                            let tmp = format!("%carg_p_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!(
                                "  {} = alloca [16 x i8], align {}\n",
                                tmp,
                                lay.align.max(8)
                            ));
                            let v0 = self.fresh_tmp();
                            let p1 = self.fresh_tmp();
                            let v1 = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  store [16 x i8] zeroinitializer, ptr {}\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n  {} = load {}, ptr {}\n  {} = getelementptr i8, ptr {}, i64 8\n  {} = load {}, ptr {}\n",
                                tmp, mc, tmp, dp, sz_ty, lay.size, v0, eb0, tmp, p1, tmp, v1, eb1, p1
                            ));
                            c_args.push(format!("{} {}", eb0, v0));
                            c_args.push(format!("{} {}", eb1, v1));
                        }
                        CAbiStructMode::Indirect { size, align, use_byval } => {
                            self.slot_id += 1;
                            let tmp = format!("%carg_b_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!(
                                "  {} = alloca [{} x i8], align {}\n",
                                tmp, size, align
                            ));
                            self.code.push_str(&format!(
                                "  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                                mc, tmp, dp, sz_ty, lay.size
                            ));
                            if use_byval {
                                c_args.push(format!("ptr byval([{} x i8]) align {} {}", size, align, tmp));
                            } else {
                                c_args.push(format!("ptr {}", tmp));
                            }
                        }
                    }
                    continue;
                }
            }
            let cty = if let Some(p) = ef.params.get(i) {
                llvm_c_abi_type_for_arch(&p.ty, self.alias_bases, self.c_abi_arch)
            } else {
                // Variadic extra argument: promote C default promotions
                let aty = self.infer_expr_type(&a.value);
                match llvm_c_abi_type_for_arch(&aty, self.alias_bases, self.c_abi_arch) {
                    "float" => "double",
                    "i8" | "i16" | "i1" => "i32",
                    other => other,
                }
            };
            let cv = match cty {
                "i8" | "i16" | "i32" => {
                    let t = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = trunc i64 {} to {}\n", t, raw, cty));
                    t
                }
                "i1" => {
                    let t = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = icmp ne i64 {}, 0\n", t, raw));
                    t
                }
                "float" => {
                    let t = self.fresh_tmp();
                    let f = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                        t, raw, f, t
                    ));
                    f
                }
                "double" => {
                    let d = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = bitcast i64 {} to double\n", d, raw));
                    d
                }
                "ptr" => {
                    let p = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = inttoptr i64 {} to ptr\n", p, raw));
                    p
                }
                _ => raw,
            };
            c_args.push(format!("{} {}", cty, cv));
        }
        let temps = self.temp_rc_scopes.pop().unwrap();
        let (ret_llvm, decl_ptypes) = llvm_c_decl_sig(
            &ef.params,
            ef.ret_ty.as_ref(),
            ef.is_variadic,
            self.c_abi_arch,
            self.alias_bases,
            self.records,
        );
        let sig_str = if ef.is_variadic {
            format!("{} ({})", ret_llvm, decl_ptypes.join(", "))
        } else {
            ret_llvm.clone()
        };

        let c_sym = ef.link_symbol();
        let mc = self.c_abi_arch.memcpy_intrinsic();
        let sz_ty = self.c_abi_arch.size_t_ty();
        let out = if let Some((lay, mode)) = ret_struct {
            let dst_dpi = self.fresh_tmp();
            let dst_dp = self.fresh_tmp();
            match mode {
                CAbiStructMode::Direct { llvm_ty, slot_bytes } => {
                    let rv = self.fresh_tmp();
                    self.slot_id += 1;
                    let tmp = format!("%cret_s_{}", self.slot_id);
                    let alloc_sz = slot_bytes.max(lay.size).max(8);
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i8], align {}\n",
                        tmp,
                        alloc_sz,
                        lay.align.max(8)
                    ));
                    self.code.push_str(&format!(
                        "  {} = call {} @{}({})\n  store {} {}, ptr {}\n",
                        rv, sig_str, c_sym, c_args.join(", "),
                        llvm_ty, rv, tmp
                    ));
                    let res_obj = self.emit_cstruct_alloc(lay.size, lay.align);
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        dst_dpi, res_obj,
                        dst_dp, dst_dpi,
                        mc, dst_dp, tmp, sz_ty, lay.size
                    ));
                    res_obj
                }
                CAbiStructMode::Pair { eb0, eb1 } => {
                    let rv = self.fresh_tmp();
                    let r0 = self.fresh_tmp();
                    let r1 = self.fresh_tmp();
                    let p1 = self.fresh_tmp();
                    self.slot_id += 1;
                    let tmp = format!("%cret_p_{}", self.slot_id);
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [16 x i8], align {}\n",
                        tmp,
                        lay.align.max(8)
                    ));
                    self.code.push_str(&format!(
                        "  {} = call {} @{}({})\n  {} = extractvalue {{ {}, {} }} {}, 0\n  {} = extractvalue {{ {}, {} }} {}, 1\n  store {} {}, ptr {}\n  {} = getelementptr i8, ptr {}, i64 8\n  store {} {}, ptr {}\n",
                        rv, sig_str, c_sym, c_args.join(", "),
                        r0, eb0, eb1, rv,
                        r1, eb0, eb1, rv,
                        eb0, r0, tmp,
                        p1, tmp,
                        eb1, r1, p1
                    ));
                    let res_obj = self.emit_cstruct_alloc(lay.size, lay.align);
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        dst_dpi, res_obj,
                        dst_dp, dst_dpi,
                        mc, dst_dp, tmp, sz_ty, lay.size
                    ));
                    res_obj
                }
                CAbiStructMode::Indirect { .. } => {
                    let (sret_p, copy_sz) = sret_slot.unwrap();
                    self.code.push_str(&format!(
                        "  call {} @{}({})\n",
                        sig_str, c_sym, c_args.join(", ")
                    ));
                    let res_obj = self.emit_cstruct_alloc(copy_sz, lay.align);
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        dst_dpi, res_obj,
                        dst_dp, dst_dpi,
                        mc, dst_dp, sret_p, sz_ty, copy_sz
                    ));
                    res_obj
                }
            }
        } else if ret_llvm == "void" {
            self.code.push_str(&format!(
                "  call {} @{}({})\n",
                sig_str,
                c_sym,
                c_args.join(", ")
            ));
            "0".to_string()
        } else {
            let rv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call {} @{}({})\n",
                rv,
                sig_str,
                c_sym,
                c_args.join(", ")
            ));
            let unsigned = ef
                .ret_ty
                .as_ref()
                .is_some_and(|t| is_unsigned_c_int_ty(t, self.alias_bases));
            match ret_llvm.as_str() {
                "i8" | "i16" | "i32" => {
                    let ext = if unsigned { "zext" } else { "sext" };
                    let o = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = {} {} {} to i64\n", o, ext, ret_llvm, rv));
                    o
                }
                "i1" => {
                    let o = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = zext i1 {} to i64\n", o, rv));
                    o
                }
                "float" => {
                    let b = self.fresh_tmp();
                    let o = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                        b, rv, o, b
                    ));
                    o
                }
                "double" => {
                    let o = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = bitcast double {} to i64\n", o, rv));
                    o
                }
                "ptr" => {
                    let o = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = ptrtoint ptr {} to i64\n", o, rv));
                    o
                }
                _ => rv,
            }
        };
        self.flush_temps(&temps);
        Ok(out)
    }

}
