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
            dyn_interfaces,
            vtable_ifaces,
            proved_safe_indices,
            proved_no_overflow,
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
            interproc_uniqueness: &EMPTY_INTERPROC_UNIQUENESS,
            cur_stack_promotable: BTreeSet::new(),
            cur_last_use_move_nodes: BTreeSet::new(),
            active_arena_mark: None,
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
            terminated: false,
        }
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
            let (sz, _) = self.layout_engine.size_and_align(&resolved);
            let obj = self.fresh_tmp();
            let dst_i = self.fresh_tmp();
            let dst_p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @taut_cstruct_alloc(i64 {})\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n",
                obj, sz, dst_i, obj, dst_p, dst_i, dst_p, ptr, sz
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
                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n",
                src_i, val_i64, src_p, src_i, ptr, src_p, sz
            ));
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
                                "  store [{} x i8] zeroinitializer, ptr {}\n  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n  {} = load {}, ptr {}\n",
                                alloc_sz, tmp, tmp, dp, lay.size, val, llvm_ty, tmp
                            ));
                            c_args.push(format!("{} {}", llvm_ty, val));
                        }
                        CAbiStructMode::Pair { eb0, eb1 } => {
                            self.slot_id += 1;
                            let tmp = format!("%carg_p_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!(
                                "  {} = alloca [16 x i8], align 8\n",
                                tmp
                            ));
                            let v0 = self.fresh_tmp();
                            let p1 = self.fresh_tmp();
                            let v1 = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  store [16 x i8] zeroinitializer, ptr {}\n  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n  {} = load {}, ptr {}\n  {} = getelementptr i8, ptr {}, i64 8\n  {} = load {}, ptr {}\n",
                                tmp, tmp, dp, lay.size, v0, eb0, tmp, p1, tmp, v1, eb1, p1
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
                                "  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n",
                                tmp, dp, lay.size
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
                llvm_c_abi_type(&p.ty, self.alias_bases)
            } else {
                // Variadic extra argument: promote C default promotions
                let aty = self.infer_expr_type(&a.value);
                match llvm_c_abi_type(&aty, self.alias_bases) {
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

        let out = if let Some((lay, mode)) = ret_struct {
            let res_obj = self.fresh_tmp();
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
                        "  {} = call {} @{}({})\n  store {} {}, ptr {}\n  {} = call i64 @taut_cstruct_alloc(i64 {})\n  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n",
                        rv, sig_str, ef.name, c_args.join(", "),
                        llvm_ty, rv, tmp,
                        res_obj, lay.size,
                        dst_dpi, res_obj,
                        dst_dp, dst_dpi,
                        dst_dp, tmp, lay.size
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
                        "  {} = alloca [16 x i8], align 8\n",
                        tmp
                    ));
                    self.code.push_str(&format!(
                        "  {} = call {} @{}({})\n  {} = extractvalue {{ {}, {} }} {}, 0\n  {} = extractvalue {{ {}, {} }} {}, 1\n  store {} {}, ptr {}\n  {} = getelementptr i8, ptr {}, i64 8\n  store {} {}, ptr {}\n  {} = call i64 @taut_cstruct_alloc(i64 {})\n  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n",
                        rv, sig_str, ef.name, c_args.join(", "),
                        r0, eb0, eb1, rv,
                        r1, eb0, eb1, rv,
                        eb0, r0, tmp,
                        p1, tmp,
                        eb1, r1, p1,
                        res_obj, lay.size,
                        dst_dpi, res_obj,
                        dst_dp, dst_dpi,
                        dst_dp, tmp, lay.size
                    ));
                    res_obj
                }
                CAbiStructMode::Indirect { .. } => {
                    let (sret_p, copy_sz) = sret_slot.unwrap();
                    self.code.push_str(&format!(
                        "  call {} @{}({})\n  {} = call i64 @taut_cstruct_alloc(i64 {})\n  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n",
                        sig_str, ef.name, c_args.join(", "),
                        res_obj, copy_sz,
                        dst_dpi, res_obj,
                        dst_dp, dst_dpi,
                        dst_dp, sret_p, copy_sz
                    ));
                    res_obj
                }
            }
        } else if ret_llvm == "void" {
            self.code.push_str(&format!(
                "  call {} @{}({})\n",
                sig_str,
                ef.name,
                c_args.join(", ")
            ));
            "0".to_string()
        } else {
            let rv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call {} @{}({})\n",
                rv,
                sig_str,
                ef.name,
                c_args.join(", ")
            ));
            let sk = ef
                .ret_ty
                .as_ref()
                .and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
            match ret_llvm.as_str() {
                "i8" | "i16" | "i32" => {
                    let ext = if sk.is_some_and(|k| k.is_unsigned()) { "zext" } else { "sext" };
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

    /// Returns `(llvm_vec_ty, elem_byte_size, flat_tag)` if `ty` is `List[SimdVec]`
    /// eligible for contiguous unboxed value-type specialization (zero pointer chasing, zero child RC).
    pub(super) fn flat_simd_list_info(&self, ty: &TypeExpr) -> Option<(&'static str, usize, i64)> {
        let elem = self.list_elem_ty(ty)?;
        self.simd_elem_info(&elem)
    }

    /// Returns `Some(is_signed)` if `ty` is a compact 2-byte scalar list
    /// (`List[Float16]`, `List[BFloat16]`, `List[Int16]`, `List[UInt16]`, stored flat with tag 20, 2 bytes/elem).
    pub(super) fn flat_scalar2_list_info(&self, ty: &TypeExpr) -> Option<bool> {
        let elem = self.list_elem_ty(ty)?;
        self.scalar2_elem_info(&elem)
    }

    pub(super) fn scalar2_elem_info(&self, ty: &TypeExpr) -> Option<bool> {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int16" => Some(true),
                "UInt16" | "Float16" | "BFloat16" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn emit_flat_scalar2_load(
        &mut self,
        list_val: &str,
        idx_val: &str,
        is_signed: bool,
        is_safe: bool,
    ) -> String {
        let ext = if is_signed { "sext" } else { "zext" };
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v16 = self.fresh_tmp();
            let res = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  {} = load i16, ptr {}, align 2, !tbaa !16\n  {} = {} i16 {} to i64\n",
                base, list_val, data, base, ep, data, idx_val, v16, ep, res, ext, v16
            ));
            res
        } else {
            self.slot_id += 1;
            let rslot = format!("%fs2_{}", self.slot_id);
            self.entry_allocas.push_str(&format!("  {} = alloca i64, align 8\n", rslot));
            let chk_l = self.fresh_lbl("fs2_chk");
            let ok_l = self.fresh_lbl("fs2_ok");
            let oob_l = self.fresh_lbl("fs2_oob");
            let end_l = self.fresh_lbl("fs2_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v16 = self.fresh_tmp();
            let v64 = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  {} = load i16, ptr {}, align 2, !tbaa !16\n  {} = {} i16 {} to i64\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, ep, data, idx_val, v16, ep, v64, ext, v16, v64, rslot, end_l,
                oob_l, rslot, end_l,
                end_l, out, rslot
            ));
            out
        }
    }

    pub(super) fn emit_flat_scalar2_store(
        &mut self,
        list_val: &str,
        idx_val: &str,
        val_i64: &str,
        is_safe: bool,
    ) {
        let v16 = self.fresh_tmp();
        self.code.push_str(&format!("  {} = trunc i64 {} to i16\n", v16, val_i64));
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let ep = self.fresh_tmp();
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  store i16 {}, ptr {}, align 2, !tbaa !16\n",
                base, list_val, data, base, ep, data, idx_val, v16, ep
            ));
        } else {
            let ok_l = self.fresh_lbl("fs2s_ok");
            let end_l = self.fresh_lbl("fs2s_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  store i16 {}, ptr {}, align 2, !tbaa !16\n  br label %{}\n{}:\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, ep, data, idx_val, v16, ep, end_l, end_l
            ));
        }
    }

    /// Returns `Some(is_signed)` if `ty` is a compact 4-byte scalar list
    /// (`List[Int32]`, `List[UInt32]`, or `List[Float32]`, stored flat with tag 19, 4 bytes/elem).
    pub(super) fn flat_scalar4_list_info(&self, ty: &TypeExpr) -> Option<bool> {
        let elem = self.list_elem_ty(ty)?;
        self.scalar4_elem_info(&elem)
    }

    pub(super) fn scalar4_elem_info(&self, ty: &TypeExpr) -> Option<bool> {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int32" => Some(true),
                "UInt32" | "Float32" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn emit_flat_scalar4_load(
        &mut self,
        list_val: &str,
        idx_val: &str,
        is_signed: bool,
        is_safe: bool,
    ) -> String {
        let ext = if is_signed { "sext" } else { "zext" };
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v32 = self.fresh_tmp();
            let res = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  {} = load i32, ptr {}, align 4, !tbaa !16\n  {} = {} i32 {} to i64\n",
                base, list_val, data, base, ep, data, idx_val, v32, ep, res, ext, v32
            ));
            res
        } else {
            self.slot_id += 1;
            let rslot = format!("%fs4_{}", self.slot_id);
            self.entry_allocas.push_str(&format!("  {} = alloca i64, align 8\n", rslot));
            let chk_l = self.fresh_lbl("fs4_chk");
            let ok_l = self.fresh_lbl("fs4_ok");
            let oob_l = self.fresh_lbl("fs4_oob");
            let end_l = self.fresh_lbl("fs4_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v32 = self.fresh_tmp();
            let v64 = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  {} = load i32, ptr {}, align 4, !tbaa !16\n  {} = {} i32 {} to i64\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, ep, data, idx_val, v32, ep, v64, ext, v32, v64, rslot, end_l,
                oob_l, rslot, end_l,
                end_l, out, rslot
            ));
            out
        }
    }

    pub(super) fn emit_flat_scalar4_store(
        &mut self,
        list_val: &str,
        idx_val: &str,
        val_i64: &str,
        is_safe: bool,
    ) {
        let v32 = self.fresh_tmp();
        self.code.push_str(&format!("  {} = trunc i64 {} to i32\n", v32, val_i64));
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let ep = self.fresh_tmp();
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  store i32 {}, ptr {}, align 4, !tbaa !16\n",
                base, list_val, data, base, ep, data, idx_val, v32, ep
            ));
        } else {
            let ok_l = self.fresh_lbl("fs4s_ok");
            let end_l = self.fresh_lbl("fs4s_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  store i32 {}, ptr {}, align 4, !tbaa !16\n  br label %{}\n{}:\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, ep, data, idx_val, v32, ep, end_l, end_l
            ));
        }
    }

    pub(super) fn pod_record_elem_info(&self, ty: &TypeExpr) -> Option<LlvmRecordLayout> {
        pod_record_layout_of_ty(ty, self.alias_bases, self.records)
    }

    /// Returns `Some(layout)` if `ty` is `List[PodRecord]` where `PodRecord` has 1..=8 pure scalar
    /// (non-RC, non-`repr(C)`) fields, stored contiguously inline with `TAG_FLAT_POD_LIST = 21`.
    pub(super) fn flat_pod_record_list_info(&self, ty: &TypeExpr) -> Option<LlvmRecordLayout> {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
                self.pod_record_elem_info(&args[0])
            }
            _ => None,
        }
    }

    /// Computes compact naturally-aligned byte layout for `List[PodRecord]` (`TAG_FLAT_POD_LIST = 21`).
    /// Narrow scalar fields (`Int8`/`UInt8`/`Bool` = 1B, `Int16`/`UInt16`/`Float16`/`BFloat16` = 2B,
    /// `Int32`/`UInt32`/`Float32` = 4B) pack at their native width (e.g., 4x `Int32` -> 16B/elem,
    /// 2x higher L1/L2 cache density than `[4 x i64]`).
    pub(super) fn flat_pod_layout_for(&self, rec: &LlvmRecordLayout) -> FlatPodLayout {
        let mut fields = Vec::with_capacity(rec.fields.len());
        let mut off = 0usize;
        let mut max_align = 1usize;
        let mut sum_widths = 0usize;
        let mut all_wide64 = true;
        for f in &rec.fields {
            let (width, is_signed, llvm_ty) = match resolve_alias_ty(&f.ty, self.alias_bases) {
                TypeExpr::Named { name, .. } => match name.as_str() {
                    "Int8" => (1usize, true, "i8"),
                    "UInt8" | "Bool" => (1usize, false, "i8"),
                    "Int16" => (2usize, true, "i16"),
                    "UInt16" | "Float16" | "BFloat16" => (2usize, false, "i16"),
                    "Int32" => (4usize, true, "i32"),
                    "UInt32" | "Float32" => (4usize, false, "i32"),
                    _ => (8usize, false, "i64"),
                },
                _ => (8usize, false, "i64"),
            };
            if width < 8 {
                all_wide64 = false;
            }
            max_align = max_align.max(width);
            off = (off + width - 1) & !(width - 1);
            fields.push(FlatPodFieldLayout {
                offset: off,
                width,
                is_signed,
                llvm_ty,
            });
            off += width;
            sum_widths += width;
        }
        let elem_bytes = ((off + max_align - 1) & !(max_align - 1)).max(1);
        FlatPodLayout {
            fields,
            elem_bytes,
            has_padding: elem_bytes > sum_widths,
            all_wide64,
        }
    }

    pub(super) fn emit_store_packed_field(
        &mut self,
        elem_base_ptr: &str,
        fl: &FlatPodFieldLayout,
        val_i64: &str,
        tbaa: &str,
    ) {
        let dp = if fl.offset == 0 {
            elem_base_ptr.to_string()
        } else {
            let p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                p, elem_base_ptr, fl.offset
            ));
            p
        };
        if fl.width < 8 {
            let narrow = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to {}\n  store {} {}, ptr {}, align {}, !tbaa {}\n",
                narrow, val_i64, fl.llvm_ty, fl.llvm_ty, narrow, dp, fl.width, tbaa
            ));
        } else {
            self.code.push_str(&format!(
                "  store i64 {}, ptr {}, align 8, !tbaa {}\n",
                val_i64, dp, tbaa
            ));
        }
    }

    pub(super) fn emit_load_packed_field(
        &mut self,
        elem_base_ptr: &str,
        fl: &FlatPodFieldLayout,
        tbaa: &str,
    ) -> String {
        let sp = if fl.offset == 0 {
            elem_base_ptr.to_string()
        } else {
            let p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                p, elem_base_ptr, fl.offset
            ));
            p
        };
        if fl.width < 8 {
            let raw = self.fresh_tmp();
            let ext_v = self.fresh_tmp();
            let ext_op = if fl.is_signed { "sext" } else { "zext" };
            self.code.push_str(&format!(
                "  {} = load {}, ptr {}, align {}, !tbaa {}\n  {} = {} {} {} to i64\n",
                raw, fl.llvm_ty, sp, fl.width, tbaa, ext_v, ext_op, fl.llvm_ty, raw
            ));
            ext_v
        } else {
            let fv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa {}\n",
                fv, sp, tbaa
            ));
            fv
        }
    }

    /// Packs `[nfields x i64]` (unpacked `TautObj.fields`) into `[elem_bytes x i8]` compact POD element storage.
    pub(super) fn emit_pack_fields_to_packed(
        &mut self,
        fields_ptr: &str,
        packed_ptr: &str,
        fpod: &FlatPodLayout,
        dst_tbaa: &str,
    ) {
        if fpod.has_padding {
            self.code.push_str(&format!(
                "  store [{} x i8] zeroinitializer, ptr {}, align 8\n",
                fpod.elem_bytes, packed_ptr
            ));
        }
        for (fi, fl) in fpod.fields.iter().enumerate() {
            let sp = self.fresh_tmp();
            let fv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  {} = load i64, ptr {}, align 8, !tbaa !10\n",
                sp, fields_ptr, fi, fv, sp
            ));
            self.emit_store_packed_field(packed_ptr, fl, &fv, dst_tbaa);
        }
    }

    /// Evaluates a POD record expression directly into a packed `[elem_bytes x i8]` stack buffer
    /// and returns a `ptr` to the packed bytes ready for `@__tn_flat_pod_list_push` / `@taut_flat_pod_list_filled`.
    pub(super) fn emit_eval_pod_into_packed_alloca(
        &mut self,
        expr: &Expr,
        pod_lay: &LlvmRecordLayout,
        fpod: &FlatPodLayout,
        prefix: &str,
    ) -> Result<String, String> {
        let nfields = pod_lay.fields.len();
        self.slot_id += 1;
        let fields_slot = format!("%{}_{}", prefix, self.slot_id);
        self.entry_allocas.push_str(&format!(
            "  {} = alloca [{} x i64], align 8\n",
            fields_slot, nfields
        ));
        let fptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n",
            fptr, nfields, fields_slot
        ));
        self.emit_eval_pod_into_fields_ptr(expr, &fptr, pod_lay)?;
        if self.terminated || fpod.all_wide64 {
            return Ok(fptr);
        }
        self.slot_id += 1;
        let packed_slot = format!("%{}p_{}", prefix, self.slot_id);
        self.entry_allocas.push_str(&format!(
            "  {} = alloca [{} x i8], align 8\n",
            packed_slot, fpod.elem_bytes
        ));
        let pptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
            pptr, fpod.elem_bytes, packed_slot
        ));
        self.emit_pack_fields_to_packed(&fptr, &pptr, fpod, "!10");
        Ok(pptr)
    }

    /// Allocates an entry-block stack `TautObj` (`rc = -2`, immortal sentinel) for a non-escaping
    /// small POD record, returning `(obj_i64_ptrtoint, fields_ptr)`.
    pub(super) fn emit_alloc_stack_unique_record(
        &mut self,
        layout: &LlvmRecordLayout,
    ) -> (String, String) {
        let nfields = layout.fields.len();
        let nwords = 5 + nfields.max(1);
        self.slot_id += 1;
        let stk_arr = format!("%stkuniq_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca [{} x i64], align 8\n", stk_arr, nwords));
        let p_rc = self.fresh_tmp();
        let p_tag = self.fresh_tmp();
        let p_len = self.fresh_tmp();
        let p_cap = self.fresh_tmp();
        let p_mask = self.fresh_tmp();
        let fields_ptr = self.fresh_tmp();
        let obj = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 1, ptr {}, align 8, !tbaa !6\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 1\n  store i64 {}, ptr {}, align 8, !tbaa !7\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 2\n  store i64 {}, ptr {}, align 8, !tbaa !8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 3\n  store i64 {}, ptr {}, align 8, !tbaa !12\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 4\n  store i64 {}, ptr {}, align 8, !tbaa !9\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 5\n  {} = ptrtoint ptr {} to i64\n",
            p_rc, nwords, stk_arr, p_rc,
            p_tag, nwords, stk_arr, layout.tag, p_tag,
            p_len, nwords, stk_arr, nfields, p_len,
            p_cap, nwords, stk_arr, nfields.max(1), p_cap,
            p_mask, nwords, stk_arr, layout.rc_mask, p_mask,
            fields_ptr, nwords, stk_arr,
            obj, stk_arr
        ));
        (obj, fields_ptr)
    }

    pub(super) fn emit_alloc_stack_pod_record(&mut self, layout: &LlvmRecordLayout) -> (String, String, String, usize) {
        let nfields = layout.fields.len();
        let nwords = 5 + nfields.max(1);
        self.slot_id += 1;
        let stk_arr = format!("%stkrec_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca [{} x i64], align 8\n", stk_arr, nwords));
        let p_rc = self.fresh_tmp();
        let p_tag = self.fresh_tmp();
        let p_len = self.fresh_tmp();
        let p_cap = self.fresh_tmp();
        let p_mask = self.fresh_tmp();
        let fields_ptr = self.fresh_tmp();
        let obj = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 -2, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 1\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 2\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 3\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 4\n  store i64 0, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 5\n  {} = ptrtoint ptr {} to i64\n",
            p_rc, nwords, stk_arr, p_rc,
            p_tag, nwords, stk_arr, layout.tag, p_tag,
            p_len, nwords, stk_arr, nfields, p_len,
            p_cap, nwords, stk_arr, nfields.max(1), p_cap,
            p_mask, nwords, stk_arr, p_mask,
            fields_ptr, nwords, stk_arr,
            obj, stk_arr
        ));
        (obj, fields_ptr, stk_arr, nwords)
    }

    pub(super) fn emit_flat_pod_load_to_fields_ptr(
        &mut self,
        list_val: &str,
        idx_val: &str,
        fields_ptr: &str,
        fpod: &FlatPodLayout,
        is_safe: bool,
    ) {
        let nfields = fpod.fields.len();
        let elem_bytes = fpod.elem_bytes;
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let off_b = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            for (fi, fl) in fpod.fields.iter().enumerate() {
                let fv = self.emit_load_packed_field(&elem_ptr, fl, "!16");
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                    dp, fields_ptr, fi, fv, dp
                ));
            }
        } else {
            let chk_l = self.fresh_lbl("fpod_chk");
            let ok_l = self.fresh_lbl("fpod_ok");
            let oob_l = self.fresh_lbl("fpod_oob");
            let end_l = self.fresh_lbl("fpod_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let off_b = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            for (fi, fl) in fpod.fields.iter().enumerate() {
                let fv = self.emit_load_packed_field(&elem_ptr, fl, "!16");
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                    dp, fields_ptr, fi, fv, dp
                ));
            }
            self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, oob_l));
            for fi in 0..nfields {
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 0, ptr {}, align 8, !tbaa !10\n",
                    dp, fields_ptr, fi, dp
                ));
            }
            self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
        }
    }

    pub(super) fn emit_flat_pod_load_heap(
        &mut self,
        list_val: &str,
        idx_val: &str,
        layout: &LlvmRecordLayout,
        is_safe: bool,
    ) -> String {
        let nfields = layout.fields.len();
        let fpod = self.flat_pod_layout_for(layout);
        let obj = self.fresh_tmp();
        let obj_ptr = self.fresh_tmp();
        let fields_ptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
            obj, layout.tag, nfields, obj_ptr, obj, fields_ptr, obj_ptr
        ));
        self.emit_flat_pod_load_to_fields_ptr(list_val, idx_val, &fields_ptr, &fpod, is_safe);
        obj
    }

    pub(super) fn emit_flat_pod_field_load(
        &mut self,
        list_val: &str,
        idx_val: &str,
        fpod: &FlatPodLayout,
        fidx: usize,
        is_safe: bool,
    ) -> String {
        let elem_bytes = fpod.elem_bytes;
        let fl = &fpod.fields[fidx];
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let elem_off = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, data, base, elem_off, idx_val, elem_bytes, elem_ptr, data, elem_off
            ));
            self.emit_load_packed_field(&elem_ptr, fl, "!16")
        } else {
            self.slot_id += 1;
            let rslot = format!("%fpf_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca i64, align 8\n", rslot));
            let chk_l = self.fresh_lbl("fpf_chk");
            let ok_l = self.fresh_lbl("fpf_ok");
            let oob_l = self.fresh_lbl("fpf_oob");
            let end_l = self.fresh_lbl("fpf_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let elem_off = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, elem_off, idx_val, elem_bytes, elem_ptr, data, elem_off
            ));
            let fv = self.emit_load_packed_field(&elem_ptr, fl, "!16");
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
                fv, rslot, end_l,
                oob_l, rslot, end_l,
                end_l, out, rslot
            ));
            out
        }
    }

    pub(super) fn emit_flat_pod_store_from_fields_ptr(
        &mut self,
        list_val: &str,
        idx_val: &str,
        fields_ptr: &str,
        fpod: &FlatPodLayout,
        is_safe: bool,
    ) {
        let elem_bytes = fpod.elem_bytes;
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let off_b = self.fresh_tmp();
        let elem_ptr = self.fresh_tmp();
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            self.emit_pack_fields_to_packed(fields_ptr, &elem_ptr, fpod, "!16");
        } else {
            let ok_l = self.fresh_lbl("fpods_ok");
            let end_l = self.fresh_lbl("fpods_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            self.emit_pack_fields_to_packed(fields_ptr, &elem_ptr, fpod, "!16");
            self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
        }
    }

    /// Evaluates a POD record expression directly into `fields_ptr` (`[nfields x i64]`) with ZERO
    /// heap allocation whenever the expression is a `RecordLit`, an `__sret` call, or a flat
    /// `List[PodRecord]` index.
    pub(super) fn emit_eval_pod_into_fields_ptr(
        &mut self,
        expr: &Expr,
        fields_ptr: &str,
        layout: &LlvmRecordLayout,
    ) -> Result<(), String> {
        let nfields = layout.fields.len();
        match &expr.kind {
            ExprKind::RecordLit { fields, .. } => {
                // Zero-initialize any omitted fields defensively, then write provided fields
                let mut written = vec![false; nfields];
                for (fname, fexpr) in fields {
                    if let Some((idx, fl)) = layout
                        .fields
                        .iter()
                        .enumerate()
                        .find(|(_, f)| f.name == *fname)
                    {
                        let field_is_rc = ((layout.rc_mask >> idx) & 1) != 0;
                        let fv = if field_is_rc {
                            let v = self.lower_expr_owned(fexpr, Some(&fl.ty))?;
                            if self.terminated {
                                return Ok(());
                            }
                            v
                        } else {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed_expected(fexpr, Some(&fl.ty), &mut temps)?;
                            if self.terminated {
                                return Ok(());
                            }
                            self.flush_temps(&temps);
                            v
                        };
                        let dp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                            dp, fields_ptr, idx, fv, dp
                        ));
                        written[idx] = true;
                    }
                }
                for (idx, w) in written.into_iter().enumerate() {
                    if !w {
                        let dp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 0, ptr {}, align 8, !tbaa !10\n",
                            dp, fields_ptr, idx, dp
                        ));
                    }
                }
                Ok(())
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(fname) if self.sret_pod_fns.get(fname).is_some_and(|l| l.tag == layout.tag && l.fields.len() == nfields)) =>
            {
                let ExprKind::Ident(fname) = &callee.kind else {
                    unreachable!()
                };
                let _ = self.emit_direct_call_common(fname, args, DirectCallMode::Sret(fields_ptr))?;
                Ok(())
            }
            ExprKind::Index { target, index }
                if self
                    .flat_pod_record_list_info(&self.infer_expr_type(target))
                    .is_some_and(|l| l.tag == layout.tag && l.fields.len() == nfields) =>
            {
                let mut ttemps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                if self.terminated {
                    return Ok(());
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let i = self.lower_expr_borrowed(index, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok(());
                }
                let is_safe = self.is_index_proved_safe(expr.id);
                let fpod = self.flat_pod_layout_for(layout);
                self.emit_flat_pod_load_to_fields_ptr(&t, &i, fields_ptr, &fpod, is_safe);
                self.flush_temps(&itemps);
                self.flush_temps(&ttemps);
                Ok(())
            }
            _ => {
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(expr, &mut temps)?;
                if self.terminated {
                    return Ok(());
                }
                let ok_l = self.fresh_lbl("cpod_ok");
                let nil_l = self.fresh_lbl("cpod_nil");
                let end_l = self.fresh_lbl("cpod_end");
                let nz = self.fresh_tmp();
                let obj_p = self.fresh_tmp();
                let src_f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
                    nz, v, nz, ok_l, nil_l, ok_l, obj_p, v, src_f, obj_p
                ));
                for fi in 0..nfields {
                    let sp = self.fresh_tmp();
                    let fv = self.fresh_tmp();
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  {} = load i64, ptr {}, align 8, !tbaa !10\n  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                        sp, src_f, fi, fv, sp, dp, fields_ptr, fi, fv, dp
                    ));
                }
                self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, nil_l));
                for fi in 0..nfields {
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 0, ptr {}, align 8, !tbaa !10\n",
                        dp, fields_ptr, fi, dp
                    ));
                }
                self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
                self.flush_temps(&temps);
                Ok(())
            }
        }
    }

    /// Evaluates an `Option[Scalar]` expression into unboxed `(is_some: i1, payload: i64)` with
    /// ZERO heap allocation for `None`, `Some(x)`, and `__opt_unboxed` calls.
    pub(super) fn emit_eval_opt_scalar(&mut self, expr: &Expr) -> Result<(String, String), String> {
        match &expr.kind {
            ExprKind::Ident(s) if s == "None" => Ok(("false".into(), "0".into())),
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(s) if s == "Some") && args.len() == 1 =>
            {
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                if !self.terminated {
                    self.flush_temps(&temps);
                }
                Ok(("true".into(), v))
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(fname) if self.opt_unboxed_fns.contains(fname)) =>
            {
                let ExprKind::Ident(fname) = &callee.kind else {
                    unreachable!()
                };
                let opt = self.emit_direct_call_common(fname, args, DirectCallMode::OptUnboxed)?;
                if self.terminated {
                    return Ok(("false".into(), "0".into()));
                }
                let is_some = self.fresh_tmp();
                let payload = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = extractvalue {{ i1, i64 }} {}, 0\n  {} = extractvalue {{ i1, i64 }} {}, 1\n",
                    is_some, opt, payload, opt
                ));
                Ok((is_some, payload))
            }
            _ => {
                let mut temps = Vec::new();
                let obj = self.lower_expr_borrowed(expr, &mut temps)?;
                if self.terminated {
                    return Ok(("false".into(), "0".into()));
                }
                self.slot_id += 1;
                let tslot = format!("%uopt_t_{}", self.slot_id);
                let vslot = format!("%uopt_v_{}", self.slot_id);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca i1\n  {} = alloca i64\n",
                    tslot, vslot
                ));
                let chk_l = self.fresh_lbl("uopt_chk");
                let some_l = self.fresh_lbl("uopt_some");
                let none_l = self.fresh_lbl("uopt_none");
                let end_l = self.fresh_lbl("uopt_end");
                let nz = self.fresh_tmp();
                let tag = self.fresh_tmp();
                let is_s = self.fresh_tmp();
                let pv = self.fresh_tmp();
                let out_t = self.fresh_tmp();
                let out_v = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @taut_rc_get_tag(i64 {})\n  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n  store i1 true, ptr {}\n  store i64 {}, ptr {}\n  br label %{}\n{}:\n  store i1 false, ptr {}\n  store i64 0, ptr {}\n  br label %{}\n{}:\n  {} = load i1, ptr {}\n  {} = load i64, ptr {}\n",
                    nz, obj, nz, chk_l, none_l,
                    chk_l, tag, obj, is_s, tag, TAG_SOME, is_s, some_l, none_l,
                    some_l, pv, obj, tslot, pv, vslot, end_l,
                    none_l, tslot, vslot, end_l,
                    end_l, out_t, tslot, out_v, vslot
                ));
                self.flush_temps(&temps);
                Ok((out_t, out_v))
            }
        }
    }

    pub(super) fn stmts_allow_stack_cstruct(
        stmts: &[Stmt],
        tail: Option<&Expr>,
        name: &str,
    ) -> bool {
        fn expr_ok(e: &Expr, name: &str, allow_ptr_borrow: bool) -> bool {
            match &e.kind {
                ExprKind::Ident(v) => v != name,
                ExprKind::Field { target, .. } => {
                    if target.as_ident() == Some(name) {
                        true
                    } else {
                        expr_ok(target, name, false)
                    }
                }
                ExprKind::Binary { left, right, .. } => {
                    expr_ok(left, name, false) && expr_ok(right, name, false)
                }
                ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => {
                    expr_ok(expr, name, allow_ptr_borrow)
                }
                ExprKind::Call { callee, args } => {
                    let is_method_on_name = matches!(
                        &callee.kind,
                        ExprKind::Field { target, .. } if target.as_ident() == Some(name)
                    );
                    let is_ptr_of_name = matches!(callee.as_ident(), Some("ptr_of" | "mut_ptr_of"))
                        && args.len() == 1
                        && args[0].value.as_ident() == Some(name);
                    if is_ptr_of_name {
                        return allow_ptr_borrow;
                    }
                    // Allow borrowing `ptr_of(name)` / `mut_ptr_of(name)` strictly as a call arg
                    // (never returned or stored into a container/variable).
                    !is_method_on_name
                        && expr_ok(callee, name, false)
                        && args.iter().all(|a| expr_ok(&a.value, name, true))
                }
                ExprKind::Index { target, index } => {
                    expr_ok(target, name, false) && expr_ok(index, name, false)
                }
                ExprKind::List(xs) => xs.iter().all(|x| expr_ok(x, name, false)),
                ExprKind::RecordLit { fields, .. } => {
                    fields.iter().all(|(_, f)| expr_ok(f, name, false))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                    LlvmFnGen::stmts_allow_stack_cstruct(&b.stmts, b.tail.as_deref(), name)
                }
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_ok(cond, name, false)
                        && LlvmFnGen::stmts_allow_stack_cstruct(&then_block.stmts, then_block.tail.as_deref(), name)
                        && else_branch.as_deref().is_none_or(|eb| expr_ok(eb, name, false))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_ok(scrutinee, name, false)
                        && arms.iter().all(|a| expr_ok(&a.body, name, false))
                }
                _ => true,
            }
        }
        for s in stmts {
            match s {
                Stmt::Let { value, .. } => {
                    if !expr_ok(value, name, false) {
                        return false;
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    let target_ok = match &target.kind {
                        ExprKind::Field { target: obj, .. } if obj.as_ident() == Some(name) => true,
                        _ => expr_ok(target, name, false),
                    };
                    if !target_ok || !expr_ok(value, name, false) {
                        return false;
                    }
                }
                Stmt::Expr { expr, .. } => {
                    if !expr_ok(expr, name, false) {
                        return false;
                    }
                }
                Stmt::Return { value: Some(v), .. } => {
                    if !expr_ok(v, name, false) {
                        return false;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if !expr_ok(cond, name, false)
                        || !Self::stmts_allow_stack_cstruct(&body.stmts, body.tail.as_deref(), name)
                    {
                        return false;
                    }
                }
                Stmt::For { iter, body, .. } => {
                    if !expr_ok(iter, name, false)
                        || !Self::stmts_allow_stack_cstruct(&body.stmts, body.tail.as_deref(), name)
                    {
                        return false;
                    }
                }
                Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    if !Self::stmts_allow_stack_cstruct(&body.stmts, body.tail.as_deref(), name) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        tail.is_none_or(|t| expr_ok(t, name, false))
    }

    pub(super) fn block_rebinds_whole_var(blk: &Block, name: &str) -> bool {
        fn expr_rebinds(e: &Expr, name: &str) -> bool {
            match &e.kind {
                ExprKind::Block(b) | ExprKind::Unsafe(b) => LlvmFnGen::block_rebinds_whole_var(b, name),
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_rebinds(cond, name)
                        || LlvmFnGen::block_rebinds_whole_var(then_block, name)
                        || else_branch.as_deref().is_some_and(|eb| expr_rebinds(eb, name))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_rebinds(scrutinee, name)
                        || arms.iter().any(|a| expr_rebinds(&a.body, name))
                }
                _ => false,
            }
        }
        for s in &blk.stmts {
            match s {
                Stmt::Assign { target, .. } => {
                    if matches!(&target.kind, ExprKind::Ident(v) if v == name) {
                        return true;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if expr_rebinds(cond, name) || Self::block_rebinds_whole_var(body, name) {
                        return true;
                    }
                }
                Stmt::For { body, .. } | Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    if Self::block_rebinds_whole_var(body, name) {
                        return true;
                    }
                }
                Stmt::Expr { expr, .. } | Stmt::Let { value: expr, .. } => {
                    if expr_rebinds(expr, name) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        blk.tail.as_deref().is_some_and(|t| expr_rebinds(t, name))
    }

    /// Finds the first top-level statement index in `blk` that mutates `name` via index write or
    /// forwarding `name` as an `inout` argument (skipping leading pure `let`s and early-return guards),
    /// returning `Some(idx)` only when the function body actually mutates `name` (`>= 1` loop or write).
    pub(super) fn first_inout_list_mutation_stmt(
        blk: &Block,
        name: &str,
        fn_metas: &BTreeMap<String, LlvmFnMeta>,
    ) -> Option<usize> {
        fn expr_mutates(e: &Expr, name: &str, fn_metas: &BTreeMap<String, LlvmFnMeta>) -> bool {
            match &e.kind {
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Ident(g) = &callee.kind {
                        if let Some(meta) = fn_metas.get(g) {
                            for (i, a) in args.iter().enumerate() {
                                if meta.params_inout.get(i).copied().unwrap_or(false)
                                    && matches!(&a.value.kind, ExprKind::Ident(v) if v == name)
                                {
                                    return true;
                                }
                            }
                        }
                    }
                    expr_mutates(callee, name, fn_metas)
                        || args.iter().any(|a| expr_mutates(&a.value, name, fn_metas))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                    b.stmts.iter().any(|s| stmt_mutates(s, name, fn_metas))
                        || b.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                }
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_mutates(cond, name, fn_metas)
                        || then_block.stmts.iter().any(|s| stmt_mutates(s, name, fn_metas))
                        || then_block.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                        || else_branch.as_deref().is_some_and(|eb| expr_mutates(eb, name, fn_metas))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_mutates(scrutinee, name, fn_metas)
                        || arms.iter().any(|a| expr_mutates(&a.body, name, fn_metas))
                }
                _ => false,
            }
        }
        fn stmt_mutates(s: &Stmt, name: &str, fn_metas: &BTreeMap<String, LlvmFnMeta>) -> bool {
            match s {
                Stmt::Assign { target, value, .. } => {
                    if let ExprKind::Index { target: lt, .. } = &target.kind {
                        if matches!(&lt.kind, ExprKind::Ident(v) if v == name) {
                            return true;
                        }
                    }
                    expr_mutates(value, name, fn_metas)
                }
                Stmt::While { cond, body, .. } => {
                    expr_mutates(cond, name, fn_metas)
                        || body.stmts.iter().any(|st| stmt_mutates(st, name, fn_metas))
                        || body.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                }
                Stmt::For { body, .. } | Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    body.stmts.iter().any(|st| stmt_mutates(st, name, fn_metas))
                        || body.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                }
                Stmt::Expr { expr, .. } | Stmt::Let { value: expr, .. } => {
                    expr_mutates(expr, name, fn_metas)
                }
                Stmt::Return { value: Some(e), .. } => expr_mutates(e, name, fn_metas),
                _ => false,
            }
        }
        for (idx, s) in blk.stmts.iter().enumerate() {
            if stmt_mutates(s, name, fn_metas) {
                return Some(idx);
            }
        }
        None
    }

    pub(super) fn emit_assume_unique_for_var(&mut self, vname: &str, cur_val: &str) {
        if !self.fresh_heap_unique_vars.contains(vname)
            || self.stack_promoted_locals.contains(vname)
        {
            return;
        }
        let Some(vty) = self.var_types.get(vname).cloned() else {
            return;
        };
        if !self.type_is_rc(&vty) {
            return;
        }
        self.code
            .push_str(&format!("  call void @__tn_assume_unique(i64 {})\n", cur_val));
        let base = resolve_alias_ty(&vty, self.alias_bases);
        if let TypeExpr::Named { name: rname, .. } = base {
            if let Some(layout) = self.records.get(&rname).cloned() {
                if layout.c_layout.is_none() {
                    for (fidx, fl) in layout.fields.iter().enumerate() {
                        if self.type_is_rc(&fl.ty)
                            && self
                                .always_unique_fields
                                .contains(&(vname.to_string(), fl.name.clone()))
                        {
                            let fv = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n  call void @__tn_assume_unique(i64 {})\n",
                                fv, cur_val, fidx, fv
                            ));
                        }
                    }
                }
            }
        }
    }

    pub(super) fn emit_direct_call_common(
        &mut self,
        fname: &str,
        args: &[CallArg],
        mode: DirectCallMode<'_>,
    ) -> Result<String, String> {
        let meta = self.fn_metas.get(fname).cloned();
        let mut avals = Vec::new();
        let mut writebacks: Vec<(String, String)> = Vec::new();
        let mut field_writebacks: Vec<(String, usize, String)> = Vec::new();
        if let DirectCallMode::Sret(out_ptr) = mode {
            avals.push(format!("ptr {}", out_ptr));
        }
        let tscope = self.temp_rc_scopes.len();
        self.temp_rc_scopes.push(Vec::new());
        for (idx, a) in args.iter().enumerate() {
            let is_inout = meta
                .as_ref()
                .and_then(|m| m.params_inout.get(idx).copied())
                .unwrap_or(false);
            let pty = meta.as_ref().and_then(|m| m.param_tys.get(idx));
            if is_inout {
                match &a.value.kind {
                    ExprKind::Ident(vn) => {
                        let cur = self.load_ident_val(vn)?;
                        self.emit_assume_unique_for_var(vn, &cur);
                        self.slot_id += 1;
                        let tmp_slot = format!("%io_{}_{}", self.slot_id, idx);
                        self.entry_allocas
                            .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                        let addr_i = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                            cur, tmp_slot, addr_i, tmp_slot
                        ));
                        avals.push(format!("i64 {}", addr_i));
                        writebacks.push((vn.clone(), tmp_slot));
                    }
                    ExprKind::Field { target: obj, field }
                        if matches!(&obj.kind, ExprKind::Ident(_)) =>
                    {
                        let ExprKind::Ident(vn) = &obj.kind else {
                            unreachable!()
                        };
                        let (fidx, _) = self.resolve_field_layout(obj, field)?;
                        let cur_obj = self.load_ident_val(vn)?;
                        let uniq_obj = if self.always_unique_vars.contains(vn)
                            || self.cur_stack_promotable.contains(vn)
                        {
                            cur_obj
                        } else {
                            let u = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                u, cur_obj
                            ));
                            let vslot = self.var_ptrs[vn].clone();
                            if self.inout_vars.contains(vn) {
                                let ai = self.fresh_tmp();
                                let ap = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                    ai, vslot, ap, ai, u, ap
                                ));
                            } else {
                                self.code.push_str(&format!(
                                    "  store i64 {}, ptr {}\n",
                                    u, vslot
                                ));
                            }
                            u
                        };
                        let cur_fv = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                            cur_fv, uniq_obj, fidx
                        ));
                        self.slot_id += 1;
                        let tmp_slot = format!("%iof_{}_{}", self.slot_id, idx);
                        self.entry_allocas
                            .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                        let addr_i = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                            cur_fv, tmp_slot, addr_i, tmp_slot
                        ));
                        avals.push(format!("i64 {}", addr_i));
                        field_writebacks.push((uniq_obj, fidx, tmp_slot));
                    }
                    _ => {
                        self.temp_rc_scopes.pop();
                        return Err("inout arg must be variable or record field".into());
                    }
                }
            } else if matches!(&a.value.kind, ExprKind::List(es) if es.is_empty()) && pty.is_some()
            {
                let lv = self.lower_expr_owned(&a.value, pty)?;
                if self.terminated {
                    self.temp_rc_scopes.pop();
                    return Ok("0".into());
                }
                self.temp_rc_scopes[tscope].push(lv.clone());
                avals.push(format!("i64 {}", lv));
            } else {
                let mut atemps = Vec::new();
                let av = self.lower_expr_borrowed_expected(&a.value, pty, &mut atemps)?;
                if self.terminated {
                    self.temp_rc_scopes.pop();
                    return Ok("0".into());
                }
                self.temp_rc_scopes[tscope].extend(atemps);
                avals.push(format!("i64 {}", av));
            }
        }
        let temps = self.temp_rc_scopes.pop().unwrap();
        let ret_tmp = match mode {
            DirectCallMode::Sret(_) => {
                self.code.push_str(&format!(
                    "  call void @{}({})\n",
                    llvm_sret_symbol(fname),
                    avals.join(", ")
                ));
                "0".into()
            }
            DirectCallMode::OptUnboxed => {
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call {{ i1, i64 }} @{}({})\n",
                    res,
                    llvm_opt_unboxed_symbol(fname),
                    avals.join(", ")
                ));
                res
            }
        };
        self.flush_temps(&temps);
        for (vn, tmp_slot) in writebacks {
            let updated = self.fresh_tmp();
            let vslot = self.var_ptrs[&vn].clone();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                updated, tmp_slot
            ));
            if self.inout_vars.contains(&vn) {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                    ai, vslot, ap, ai, updated, ap
                ));
            } else {
                self.code
                    .push_str(&format!("  store i64 {}, ptr {}\n", updated, vslot));
            }
        }
        for (uniq_obj, fidx, tmp_slot) in field_writebacks {
            let updated = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa !14\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                updated, tmp_slot, uniq_obj, fidx, updated
            ));
        }
        Ok(ret_tmp)
    }

}
