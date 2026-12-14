use super::*;

impl<'a, 'b> FnLower<'a, 'b> {
    pub(in crate::jit) fn intern_overflow_rc_mask(&mut self, words: &[u64]) -> i64 {
        for existing in self.overflow_rc_masks.iter() {
            if existing.as_ref() == words {
                return existing.as_ptr() as usize as i64;
            }
        }
        let boxed: Box<[u64]> = words.to_vec().into_boxed_slice();
        let ptr = boxed.as_ptr() as usize as i64;
        self.overflow_rc_masks.push(boxed);
        ptr
    }

    pub(in crate::jit) fn save_lexical(&self) -> SavedLexical {
        SavedLexical {
            vars: self.vars.clone(),
            var_types: self.var_types.clone(),
            owned_rc_vars: self.owned_rc_vars.clone(),
            borrowed_rc_vars: self.borrowed_rc_vars.clone(),
            stack_array_slots: self.stack_array_slots.clone(),
        }
    }

    pub(in crate::jit) fn restore_lexical(&mut self, saved: SavedLexical) {
        self.vars = saved.vars;
        self.var_types = saved.var_types;
        self.owned_rc_vars = saved.owned_rc_vars;
        self.borrowed_rc_vars = saved.borrowed_rc_vars;
        self.stack_array_slots = saved.stack_array_slots;
    }

    pub(in crate::jit) fn declare_fresh_var(&mut self, name: &str, ty: Type) -> Variable {
        let v = self.builder.declare_var(ty);
        self.vars.insert(name.to_string(), v);
        self.stack_array_slots.remove(name);
        v
    }

    pub(in crate::jit) fn call_rt_0(&mut self, id: FuncId) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[]);
        self.builder.inst_results(call)[0]
    }

    pub(in crate::jit) fn call_rt_0_void(&mut self, id: FuncId) {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[]);
    }

    pub(in crate::jit) fn call_rt_5(&mut self, id: FuncId, a: Value, b: Value, c: Value, d: Value, e: Value) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[a, b, c, d, e]);
        self.builder.inst_results(call)[0]
    }

    pub(in crate::jit) fn static_binding_addr(&mut self, binding: &JitStaticBinding) -> Value {
        match binding {
            JitStaticBinding::Global { ptr, .. } => self.builder.ins().iconst(types::I64, *ptr),
            JitStaticBinding::ThreadLocal { slot_and_gen, init_bits, .. } => {
                let sg = self.builder.ins().iconst(types::I64, *slot_and_gen);
                let iv = self.builder.ins().iconst(types::I64, *init_bits);
                self.call_rt_2_vals(self.rt.jit_tls_slot_addr, sg, iv)
            }
        }
    }

    pub(in crate::jit) fn call_rt_3(&mut self, id: FuncId, a: Value, b: Value, c: Value) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[a, b, c]);
        self.builder.inst_results(call)[0]
    }

    pub(in crate::jit) fn call_rt_3_vals_void(&mut self, id: FuncId, a: Value, b: Value, c: Value) {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[a, b, c]);
    }

    pub(in crate::jit) fn intern_cstr_ptr(&mut self, s: &str) -> Value {
        let mut bytes = s.as_bytes().to_vec();
        bytes.push(0);
        let boxed = bytes.into_boxed_slice();
        let ptr = boxed.as_ptr() as usize as i64;
        self.interned_strings.push(boxed);
        self.builder.ins().iconst(types::I64, ptr)
    }

    pub(in crate::jit) fn source_file_for_span(&self, span: Span) -> &str {
        self.source_files
            .get(span.file_id as usize)
            .map(|s| s.as_str())
            .unwrap_or("<input>")
    }

    pub(in crate::jit) fn emit_no_cow_enter(&mut self, fn_name: &str) {
        let fn_ptr = self.intern_cstr_ptr(fn_name);
        self.call_rt_1_void(self.rt.no_cow_enter, fn_ptr);
    }

    pub(in crate::jit) fn emit_trace_push(&mut self, fn_name: &str, span: Span) {
        let fn_ptr = self.intern_cstr_ptr(fn_name);
        let file = self.source_file_for_span(span).to_string();
        let file_ptr = self.intern_cstr_ptr(&file);
        let line_v = self.builder.ins().iconst(types::I64, span.line as i64);
        self.call_rt_3_vals_void(self.rt.trace_push, fn_ptr, file_ptr, line_v);
    }

    pub(in crate::jit) fn call_rt_1(&mut self, id: FuncId, a: Value) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[a]);
        self.builder.inst_results(call)[0]
    }

    pub(in crate::jit) fn call_rt_1_void(&mut self, id: FuncId, a: Value) {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[a]);
    }

    pub(in crate::jit) fn call_rt_2(&mut self, id: FuncId, a: i64, b: i64) -> Value {
        let va = self.builder.ins().iconst(types::I64, a);
        let vb = self.builder.ins().iconst(types::I64, b);
        self.call_rt_2_vals(id, va, vb)
    }

    pub(in crate::jit) fn call_rt_2_vals(&mut self, id: FuncId, va: Value, vb: Value) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[va, vb]);
        self.builder.inst_results(call)[0]
    }

    pub(in crate::jit) fn call_rt_2_void(&mut self, id: FuncId, va: Value, vb: Value) {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[va, vb]);
    }

    pub(in crate::jit) fn call_rt_3_void(&mut self, id: FuncId, obj: Value, idx: i64, val: Value) {
        let vidx = self.builder.ins().iconst(types::I64, idx);
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[obj, vidx, val]);
    }

    pub(in crate::jit) fn flush_temps(&mut self, temps: &[Value]) {
        for &v in temps.iter().rev() {
            self.call_rt_1_void(self.rt.rc_dec, v);
        }
    }

    pub(in crate::jit) fn emit_cleanup_scopes_from(&mut self, from_depth: usize, skip_var: Option<Variable>) {
        let scopes: Vec<Vec<(String, Variable)>> = self.rc_scopes[from_depth..].to_vec();
        for scope in scopes.iter().rev() {
            for (_, var) in scope.iter().rev() {
                if skip_var == Some(*var) {
                    continue;
                }
                let handle = self.builder.use_var(*var);
                self.call_rt_1_void(self.rt.rc_dec, handle);
            }
        }
    }

    pub(in crate::jit) fn emit_cleanup_temp_scopes_from(&mut self, from_depth: usize) {
        let scopes: Vec<Vec<Value>> = self.temp_rc_scopes[from_depth..].to_vec();
        for scope in scopes.iter().rev() {
            for &val in scope.iter().rev() {
                self.call_rt_1_void(self.rt.rc_dec, val);
            }
        }
    }

    /// Immediately unwinds out of the current JIT frame (cleaning up all live RC temps and locals
    /// so `live_objects == 0`) whenever a host runtime error (e.g. `tg_host_unsupported`) has been
    /// recorded on this thread or any worker thread sharing this invocation's `JitExecState`.
    pub(in crate::jit) fn emit_check_host_error_abort(&mut self, ret: Value, ret_is_rc: bool) {
        if !self.check_host_errors {
            return;
        }
        let has_err = self.call_rt_0(self.rt.has_host_error);
        let zero = self.builder.ins().iconst(types::I64, 0);
        let is_err = self.builder.ins().icmp(IntCC::NotEqual, has_err, zero);
        let abort_blk = self.builder.create_block();
        let ok_blk = self.builder.create_block();
        self.builder.ins().brif(is_err, abort_blk, &[], ok_blk, &[]);
        self.builder.switch_to_block(abort_blk);
        self.builder.seal_block(abort_blk);
        if ret_is_rc {
            self.call_rt_1_void(self.rt.rc_dec, ret);
        }
        self.emit_cleanup_temp_scopes_from(0);
        self.emit_cleanup_scopes_from(0, None);
        if self.no_cow_active {
            self.call_rt_0_void(self.rt.no_cow_exit);
        }
        if self.trace_active {
            self.call_rt_0_void(self.rt.trace_pop);
        }
        let ret_zero = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().return_(&[ret_zero]);
        self.builder.switch_to_block(ok_blk);
        self.builder.seal_block(ok_blk);
    }

    pub(in crate::jit) fn find_owned_var_in_scopes(&self, var: Variable, from_depth: usize) -> bool {
        self.rc_scopes[from_depth..]
            .iter()
            .any(|sc| sc.iter().any(|(_, v)| *v == var))
    }

    pub(in crate::jit) fn type_is_rc(&self, ty: &TypeExpr) -> bool {
        is_rc_type_expr(ty, self.alias_bases, self.record_names, self.enum_names)
    }

    pub(in crate::jit) fn list_elem_ty(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        let resolved = resolve_alias_ty(ty, self.alias_bases);
        match resolved {
            TypeExpr::Array { elem, .. } => Some(*elem),
            TypeExpr::Named { name, args, .. } if name == "List" && !args.is_empty() => {
                Some(args[0].clone())
            }
            _ => None,
        }
    }

    /// If `ty` is a fixed-size array `[T; N]`, returns `(elem_ty, len, elem_byte_stride, elem_is_rc)`.
    pub(in crate::jit) fn array_layout(&self, ty: &TypeExpr) -> Option<(TypeExpr, usize, usize, bool)> {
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

    /// True if `ty` is a C-layout struct, union, or non-RC fixed array stored inline as raw bytes.
    pub(in crate::jit) fn is_c_value_type(&self, ty: &TypeExpr) -> bool {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, .. } => self
                .records
                .get(&name)
                .is_some_and(|r| r.c_layout.is_some()),
            TypeExpr::Array { elem, .. } => !self.type_is_rc(&elem) || self.is_c_value_type(&elem),
            _ => false,
        }
    }

    pub(in crate::jit) fn call_cstruct_alloc(&mut self, size: usize, align: usize) -> Value {
        let sz_v = self.builder.ins().iconst(types::I64, size as i64);
        if align > 8 {
            let al_v = self.builder.ins().iconst(types::I64, align as i64);
            self.call_rt_2_vals(self.rt.cstruct_alloc_aligned, sz_v, al_v)
        } else {
            self.call_rt_1(self.rt.cstruct_alloc, sz_v)
        }
    }

    /// Allocates a zero-heap Cranelift `StackSlot` holding a Perceus stack header
    /// (`rc = -2, tag = 12|26, len = total_bytes`) + contiguous `[T; N]` payload, returning
    /// `(slot, obj_ptr, data_ptr, data_off)`.
    pub(in crate::jit) fn emit_jit_stack_array_slot(
        &mut self,
        alen: usize,
        stride: usize,
        elem_align: usize,
    ) -> (StackSlot, Value, Value, i32) {
        let total_bytes = (alen * stride).max(1);
        let payload_words = total_bytes.div_ceil(8).max(1);
        let align = elem_align.max(8);
        let align_shift = align.trailing_zeros() as u8;
        let (tag_val, data_off, pad_meta) = if align > 8 {
            let d = (40 + align - 1) & !(align - 1);
            let pad = d - 40;
            (26i64, d, Some((pad as u64) | ((align as u64) << 32)))
        } else {
            (12i64, 40usize, None)
        };
        let slot_bytes = (data_off + payload_words * 8) as u32;
        let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            slot_bytes,
            align_shift,
        ));
        let obj = self.builder.ins().stack_addr(types::I64, ss, 0);
        let c_rc = self.builder.ins().iconst(types::I64, -2);
        let c_tag = self.builder.ins().iconst(types::I64, tag_val);
        let c_len = self.builder.ins().iconst(types::I64, (alen * stride) as i64);
        let c_cap = self.builder.ins().iconst(types::I64, ((data_off - 40) / 8 + payload_words) as i64);
        let c_mask = self.builder.ins().iconst(types::I64, 0);
        let mf = MemFlags::new();
        self.builder.ins().store(mf, c_rc, obj, 0);
        self.builder.ins().store(mf, c_tag, obj, 8);
        self.builder.ins().store(mf, c_len, obj, 16);
        self.builder.ins().store(mf, c_cap, obj, 24);
        self.builder.ins().store(mf, c_mask, obj, 32);
        if let Some(meta) = pad_meta {
            let c_meta = self.builder.ins().iconst(types::I64, meta as i64);
            self.builder.ins().store(mf, c_meta, obj, 40);
        }
        let data_ptr = self.builder.ins().stack_addr(types::I64, ss, data_off as i32);
        (ss, obj, data_ptr, data_off as i32)
    }

    /// Initializes a fixed-size POD `[T; N]` directly into `data_ptr` (stack slot or inline C-struct
    /// field) with ZERO heap `taut_cstruct_alloc` calls.
    pub(in crate::jit) fn emit_jit_init_fixed_array_into_ptr(
        &mut self,
        data_ptr: Value,
        value: &Expr,
        elem_ty: &TypeExpr,
        alen: usize,
        stride: usize,
    ) -> Result<(), String> {
        let total_bytes = (alen * stride) as i64;
        if let Some((rep_val, _)) = taut_syntax::ast_helpers::expr_as_array_repeat(value) {
            let mut temps = Vec::new();
            let val = self.lower_expr_borrowed_expected(rep_val, Some(elem_ty), &mut temps)?;
            if self.terminated {
                return Ok(());
            }
            if alen <= 16 {
                for idx in 0..alen {
                    self.emit_mem_store(data_ptr, (idx * stride) as i32, val, elem_ty, false)?;
                }
            } else {
                let ivar = self.builder.declare_var(types::I64);
                let z0 = self.builder.ins().iconst(types::I64, 0);
                self.builder.def_var(ivar, z0);
                let hdr = self.builder.create_block();
                let body = self.builder.create_block();
                let done = self.builder.create_block();
                self.builder.ins().jump(hdr, &[]);
                self.builder.switch_to_block(hdr);
                let cur = self.builder.use_var(ivar);
                let lim = self.builder.ins().iconst(types::I64, alen as i64);
                let cond = self.builder.ins().icmp(IntCC::SignedLessThan, cur, lim);
                self.builder.ins().brif(cond, body, &[], done, &[]);
                self.builder.switch_to_block(body);
                self.builder.seal_block(body);
                let sv = self.builder.ins().iconst(types::I64, stride as i64);
                let boff = self.builder.ins().imul(cur, sv);
                let eptr = self.builder.ins().iadd(data_ptr, boff);
                self.emit_mem_store(eptr, 0, val, elem_ty, false)?;
                let one = self.builder.ins().iconst(types::I64, 1);
                let nxt = self.builder.ins().iadd(cur, one);
                self.builder.def_var(ivar, nxt);
                self.builder.ins().jump(hdr, &[]);
                self.builder.seal_block(hdr);
                self.builder.switch_to_block(done);
                self.builder.seal_block(done);
            }
            self.flush_temps(&temps);
            return Ok(());
        }
        if let Some(elems) = taut_syntax::ast_helpers::expr_as_list_elems(value) {
            let mut temps = Vec::new();
            for (idx, el) in elems.iter().enumerate() {
                let v = self.lower_expr_borrowed_expected(el, Some(elem_ty), &mut temps)?;
                if self.terminated {
                    return Ok(());
                }
                self.emit_mem_store(data_ptr, (idx * stride) as i32, v, elem_ty, false)?;
            }
            self.flush_temps(&temps);
            return Ok(());
        }
        let mut temps = Vec::new();
        let src_obj = self.lower_expr_borrowed(value, &mut temps)?;
        if self.terminated {
            return Ok(());
        }
        let src_ptr = self.call_rt_1(self.rt.cstruct_data_ptr, src_obj);
        let sz_v = self.builder.ins().iconst(types::I64, total_bytes);
        let fref = self
            .module
            .declare_func_in_func(self.rt.raw_memcpy, self.builder.func);
        self.builder.ins().call(fref, &[data_ptr, src_ptr, sz_v]);
        self.flush_temps(&temps);
        Ok(())
    }

    pub(in crate::jit) fn emit_jit_ensure_unique_cstruct_or_stack(&mut self, obj: Value) -> Value {
        let rc = self.builder.ins().load(types::I64, MemFlags::new(), obj, 0);
        let one = self.builder.ins().iconst(types::I64, 1);
        let is_shared = self.builder.ins().icmp(IntCC::SignedGreaterThan, rc, one);
        let cow_blk = self.builder.create_block();
        let done_blk = self.builder.create_block();
        self.builder.append_block_param(done_blk, types::I64);
        self.builder
            .ins()
            .brif(is_shared, cow_blk, &[], done_blk, &[BlockArg::Value(obj)]);
        self.builder.switch_to_block(cow_blk);
        self.builder.seal_block(cow_blk);
        let cloned = self.call_rt_1(self.rt.rc_ensure_unique, obj);
        self.builder
            .ins()
            .jump(done_blk, &[BlockArg::Value(cloned)]);
        self.builder.switch_to_block(done_blk);
        self.builder.seal_block(done_blk);
        self.builder.block_params(done_blk)[0]
    }

    pub(in crate::jit) fn emit_jit_materialize_if_stack_cstruct(
        &mut self,
        obj: Value,
        total_bytes: usize,
        align: usize,
    ) -> Value {
        let rc = self.builder.ins().load(types::I64, MemFlags::new(), obj, 0);
        let zero = self.builder.ins().iconst(types::I64, 0);
        let is_stk = self.builder.ins().icmp(IntCC::SignedLessThan, rc, zero);
        let stk_blk = self.builder.create_block();
        let heap_blk = self.builder.create_block();
        let done_blk = self.builder.create_block();
        self.builder.append_block_param(done_blk, types::I64);
        self.builder.ins().brif(is_stk, stk_blk, &[], heap_blk, &[]);
        self.builder.switch_to_block(stk_blk);
        self.builder.seal_block(stk_blk);
        let sz_v = self.builder.ins().iconst(types::I64, total_bytes as i64);
        let fresh = self.call_cstruct_alloc(total_bytes, align);
        let dst_p = self.call_rt_1(self.rt.cstruct_data_ptr, fresh);
        let src_p = self.call_rt_1(self.rt.cstruct_data_ptr, obj);
        let fref = self
            .module
            .declare_func_in_func(self.rt.raw_memcpy, self.builder.func);
        self.builder.ins().call(fref, &[dst_p, src_p, sz_v]);
        self.builder
            .ins()
            .jump(done_blk, &[BlockArg::Value(fresh)]);
        self.builder.switch_to_block(heap_blk);
        self.builder.seal_block(heap_blk);
        let inc = self.call_rt_1(self.rt.rc_inc, obj);
        self.builder.ins().jump(done_blk, &[BlockArg::Value(inc)]);
        self.builder.switch_to_block(done_blk);
        self.builder.seal_block(done_blk);
        self.builder.block_params(done_blk)[0]
    }

    pub(in crate::jit) fn emit_jit_cstruct_field_array_elem_store(
        &mut self,
        vname: &str,
        fld_off: usize,
        elem_ty: &TypeExpr,
        stride: usize,
        idx_v: Value,
        op: AssignOp,
        value: &Expr,
        stmt_id: NodeId,
        assign_line: usize,
    ) -> Result<(), String> {
        let mut temps = Vec::new();
        let rhs = self.lower_expr_borrowed(value, &mut temps)?;
        if self.terminated {
            return Ok(());
        }
        let cur_obj = self.load_ident_val(vname)?;
        let uniq_obj = self.emit_jit_ensure_unique_cstruct_or_stack(cur_obj);
        let var = self.vars[vname];
        if self.inout_vars.contains(vname) {
            let slot_ptr = self.builder.use_var(var);
            self.builder.ins().store(MemFlags::new(), uniq_obj, slot_ptr, 0);
        } else {
            self.builder.def_var(var, uniq_obj);
        }
        let dp = self.call_rt_1(self.rt.cstruct_data_ptr, uniq_obj);
        let base = if fld_off == 0 {
            dp
        } else {
            let fv = self.builder.ins().iconst(types::I64, fld_off as i64);
            self.builder.ins().iadd(dp, fv)
        };
        let sv = self.builder.ins().iconst(types::I64, stride as i64);
        let boff = self.builder.ins().imul(idx_v, sv);
        let eptr = self.builder.ins().iadd(base, boff);
        let sk = scalar_kind_of_ty(elem_ty, self.alias_bases);
        let is_flt = is_float_type_expr(elem_ty, self.alias_bases) || self.is_float_expr(value);
        let new_val = if op == AssignOp::Set {
            rhs
        } else {
            let cur_e = self.emit_mem_load(eptr, 0, elem_ty, false)?;
            self.emit_compound_op(cur_e, rhs, op, is_flt, sk, stmt_id, assign_line)
        };
        self.emit_mem_store(eptr, 0, new_val, elem_ty, false)?;
        self.flush_temps(&temps);
        Ok(())
    }

    pub(in crate::jit) fn ptr_pointee_ty(&self, ty: &TypeExpr) -> Option<TypeExpr> {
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

    pub(in crate::jit) fn scalar_kind_of_expr(&self, expr: &Expr) -> Option<ScalarKind> {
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
                    (Some(k), _) => Some(k),
                    (None, k) => k,
                }
            }
            _ => None,
        }
    }

    pub(in crate::jit) fn normalize_scalar(&mut self, val: Value, kind: ScalarKind) -> Value {
        match kind {
            ScalarKind::I8 => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().sextend(types::I64, t)
            }
            ScalarKind::U8 => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().uextend(types::I64, t)
            }
            ScalarKind::I16 => {
                let t = self.builder.ins().ireduce(types::I16, val);
                self.builder.ins().sextend(types::I64, t)
            }
            ScalarKind::U16 => {
                let t = self.builder.ins().ireduce(types::I16, val);
                self.builder.ins().uextend(types::I64, t)
            }
            ScalarKind::I32 => {
                let t = self.builder.ins().ireduce(types::I32, val);
                self.builder.ins().sextend(types::I64, t)
            }
            ScalarKind::U32 => {
                let t = self.builder.ins().ireduce(types::I32, val);
                self.builder.ins().uextend(types::I64, t)
            }
            ScalarKind::I64 | ScalarKind::U64 | ScalarKind::F16 | ScalarKind::BF16 | ScalarKind::F32 | ScalarKind::F64 => val,
        }
    }

    pub(in crate::jit) fn emit_mem_load(
        &mut self,
        base_ptr: Value,
        byte_off: i32,
        ty: &TypeExpr,
        volatile: bool,
    ) -> Result<Value, String> {
        let resolved = resolve_alias_ty(ty, self.alias_bases);
        if self.is_c_value_type(&resolved) {
            let (sz, al) = self.layout_engine.size_and_align(&resolved);
            let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
            let obj = self.call_cstruct_alloc(sz, al);
            let dst = self.call_rt_1(self.rt.cstruct_data_ptr, obj);
            let src = if byte_off == 0 {
                base_ptr
            } else {
                let ov = self.builder.ins().iconst(types::I64, byte_off as i64);
                self.builder.ins().iadd(base_ptr, ov)
            };
            let fref = self.module.declare_func_in_func(self.rt.raw_memcpy, self.builder.func);
            self.builder.ins().call(fref, &[dst, src, sz_v]);
            return Ok(obj);
        }
        let sk = scalar_kind_of_ty(&resolved, self.alias_bases);
        if volatile {
            let ptr = if byte_off == 0 {
                base_ptr
            } else {
                let ov = self.builder.ins().iconst(types::I64, byte_off as i64);
                self.builder.ins().iadd(base_ptr, ov)
            };
            let ws: i64 = match sk {
                Some(ScalarKind::I8) => -1,
                Some(ScalarKind::U8) => 1,
                Some(ScalarKind::I16) => -2,
                Some(ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => 2,
                Some(ScalarKind::I32) => -4,
                Some(ScalarKind::U32 | ScalarKind::F32) => 4,
                None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => 1,
                _ => 8,
            };
            let wv = self.builder.ins().iconst(types::I64, ws);
            return Ok(self.call_rt_2_vals(self.rt.volatile_read, ptr, wv));
        }
        let flags = MemFlags::new();
        let val = match sk {
            Some(ScalarKind::I8) => {
                let v = self.builder.ins().load(types::I8, flags, base_ptr, byte_off);
                self.builder.ins().sextend(types::I64, v)
            }
            Some(ScalarKind::U8) => {
                let v = self.builder.ins().load(types::I8, flags, base_ptr, byte_off);
                self.builder.ins().uextend(types::I64, v)
            }
            Some(ScalarKind::I16) => {
                let v = self.builder.ins().load(types::I16, flags, base_ptr, byte_off);
                self.builder.ins().sextend(types::I64, v)
            }
            Some(ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => {
                let v = self.builder.ins().load(types::I16, flags, base_ptr, byte_off);
                self.builder.ins().uextend(types::I64, v)
            }
            Some(ScalarKind::I32) => {
                let v = self.builder.ins().load(types::I32, flags, base_ptr, byte_off);
                self.builder.ins().sextend(types::I64, v)
            }
            Some(ScalarKind::U32 | ScalarKind::F32) => {
                let v = self.builder.ins().load(types::I32, flags, base_ptr, byte_off);
                self.builder.ins().uextend(types::I64, v)
            }
            None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => {
                let v = self.builder.ins().load(types::I8, flags, base_ptr, byte_off);
                self.builder.ins().uextend(types::I64, v)
            }
            _ => self.builder.ins().load(types::I64, flags, base_ptr, byte_off),
        };
        Ok(val)
    }

    pub(in crate::jit) fn emit_mem_store(
        &mut self,
        base_ptr: Value,
        byte_off: i32,
        val: Value,
        ty: &TypeExpr,
        volatile: bool,
    ) -> Result<(), String> {
        let resolved = resolve_alias_ty(ty, self.alias_bases);
        if self.is_c_value_type(&resolved) {
            let (sz, _) = self.layout_engine.size_and_align(&resolved);
            let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
            let src = self.call_rt_1(self.rt.cstruct_data_ptr, val);
            let dst = if byte_off == 0 {
                base_ptr
            } else {
                let ov = self.builder.ins().iconst(types::I64, byte_off as i64);
                self.builder.ins().iadd(base_ptr, ov)
            };
            let fref = self.module.declare_func_in_func(self.rt.raw_memcpy, self.builder.func);
            self.builder.ins().call(fref, &[dst, src, sz_v]);
            return Ok(());
        }
        let sk = scalar_kind_of_ty(&resolved, self.alias_bases);
        if volatile {
            let ptr = if byte_off == 0 {
                base_ptr
            } else {
                let ov = self.builder.ins().iconst(types::I64, byte_off as i64);
                self.builder.ins().iadd(base_ptr, ov)
            };
            let w: i64 = match sk {
                Some(ScalarKind::I8 | ScalarKind::U8) => 1,
                Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => 2,
                Some(ScalarKind::I32 | ScalarKind::U32 | ScalarKind::F32) => 4,
                None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => 1,
                _ => 8,
            };
            let wv = self.builder.ins().iconst(types::I64, w);
            let fref = self.module.declare_func_in_func(self.rt.volatile_write, self.builder.func);
            self.builder.ins().call(fref, &[ptr, val, wv]);
            return Ok(());
        }
        let flags = MemFlags::new();
        match sk {
            Some(ScalarKind::I8 | ScalarKind::U8) => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().store(flags, t, base_ptr, byte_off);
            }
            Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => {
                let t = self.builder.ins().ireduce(types::I16, val);
                self.builder.ins().store(flags, t, base_ptr, byte_off);
            }
            Some(ScalarKind::I32 | ScalarKind::U32 | ScalarKind::F32) => {
                let t = self.builder.ins().ireduce(types::I32, val);
                self.builder.ins().store(flags, t, base_ptr, byte_off);
            }
            None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().store(flags, t, base_ptr, byte_off);
            }
            _ => {
                self.builder.ins().store(flags, val, base_ptr, byte_off);
            }
        }
        Ok(())
    }

    pub(in crate::jit) fn emit_cast(&mut self, val: Value, src_ty: &TypeExpr, dst_ty: &TypeExpr) -> Value {
        let src_base = resolve_alias_ty(src_ty, self.alias_bases);
        let dst_base = resolve_alias_ty(dst_ty, self.alias_bases);
        let src_sk = scalar_kind_of_ty(&src_base, self.alias_bases);
        let dst_sk = scalar_kind_of_ty(&dst_base, self.alias_bases);

        if matches!(&dst_base, TypeExpr::Named { name, .. } if name == "Bool") {
            let zero = self.builder.ins().iconst(types::I64, 0);
            let ne = self.builder.ins().icmp(IntCC::NotEqual, val, zero);
            return self.builder.ins().uextend(types::I64, ne);
        }

        match (src_sk, dst_sk) {
            (Some(ScalarKind::F16), Some(ScalarKind::F16))
            | (Some(ScalarKind::BF16), Some(ScalarKind::BF16)) => val,
            (Some(ScalarKind::F16), Some(ScalarKind::F64)) => {
                self.call_rt_1(self.rt.f16_to_f64, val)
            }
            (Some(ScalarKind::BF16), Some(ScalarKind::F64)) => {
                self.call_rt_1(self.rt.bf16_to_f64, val)
            }
            (Some(ScalarKind::F64), Some(ScalarKind::F16)) => {
                self.call_rt_1(self.rt.f64_to_f16, val)
            }
            (Some(ScalarKind::F64), Some(ScalarKind::BF16)) => {
                self.call_rt_1(self.rt.f64_to_bf16, val)
            }
            (Some(ScalarKind::F16), Some(ScalarKind::F32)) => {
                let d64 = self.call_rt_1(self.rt.f16_to_f64, val);
                let f64v = self.builder.ins().bitcast(types::F64, MemFlags::new(), d64);
                let f32v = self.builder.ins().fdemote(types::F32, f64v);
                let i32v = self.builder.ins().bitcast(types::I32, MemFlags::new(), f32v);
                self.builder.ins().uextend(types::I64, i32v)
            }
            (Some(ScalarKind::BF16), Some(ScalarKind::F32)) => {
                let d64 = self.call_rt_1(self.rt.bf16_to_f64, val);
                let f64v = self.builder.ins().bitcast(types::F64, MemFlags::new(), d64);
                let f32v = self.builder.ins().fdemote(types::F32, f64v);
                let i32v = self.builder.ins().bitcast(types::I32, MemFlags::new(), f32v);
                self.builder.ins().uextend(types::I64, i32v)
            }
            (Some(ScalarKind::F32), Some(ScalarKind::F16)) => {
                let i32v = self.builder.ins().ireduce(types::I32, val);
                let f32v = self.builder.ins().bitcast(types::F32, MemFlags::new(), i32v);
                let f64v = self.builder.ins().fpromote(types::F64, f32v);
                let d64 = self.builder.ins().bitcast(types::I64, MemFlags::new(), f64v);
                self.call_rt_1(self.rt.f64_to_f16, d64)
            }
            (Some(ScalarKind::F32), Some(ScalarKind::BF16)) => {
                let i32v = self.builder.ins().ireduce(types::I32, val);
                let f32v = self.builder.ins().bitcast(types::F32, MemFlags::new(), i32v);
                let f64v = self.builder.ins().fpromote(types::F64, f32v);
                let d64 = self.builder.ins().bitcast(types::I64, MemFlags::new(), f64v);
                self.call_rt_1(self.rt.f64_to_bf16, d64)
            }
            (Some(ScalarKind::F16), Some(ScalarKind::BF16)) => {
                let d64 = self.call_rt_1(self.rt.f16_to_f64, val);
                self.call_rt_1(self.rt.f64_to_bf16, d64)
            }
            (Some(ScalarKind::BF16), Some(ScalarKind::F16)) => {
                let d64 = self.call_rt_1(self.rt.bf16_to_f64, val);
                self.call_rt_1(self.rt.f64_to_f16, d64)
            }
            (Some(ScalarKind::F16), Some(dk)) if dk.is_int() => {
                let d64 = self.call_rt_1(self.rt.f16_to_f64, val);
                let f64v = self.builder.ins().bitcast(types::F64, MemFlags::new(), d64);
                let iv = if dk.is_unsigned() {
                    self.builder.ins().fcvt_to_uint_sat(types::I64, f64v)
                } else {
                    self.builder.ins().fcvt_to_sint_sat(types::I64, f64v)
                };
                self.normalize_scalar(iv, dk)
            }
            (Some(ScalarKind::BF16), Some(dk)) if dk.is_int() => {
                let d64 = self.call_rt_1(self.rt.bf16_to_f64, val);
                let f64v = self.builder.ins().bitcast(types::F64, MemFlags::new(), d64);
                let iv = if dk.is_unsigned() {
                    self.builder.ins().fcvt_to_uint_sat(types::I64, f64v)
                } else {
                    self.builder.ins().fcvt_to_sint_sat(types::I64, f64v)
                };
                self.normalize_scalar(iv, dk)
            }
            (sk, Some(ScalarKind::F16)) if sk != Some(ScalarKind::F16) => {
                let f64v = if sk.is_some_and(|k| k.is_unsigned()) {
                    self.builder.ins().fcvt_from_uint(types::F64, val)
                } else {
                    self.builder.ins().fcvt_from_sint(types::F64, val)
                };
                let d64 = self.builder.ins().bitcast(types::I64, MemFlags::new(), f64v);
                self.call_rt_1(self.rt.f64_to_f16, d64)
            }
            (sk, Some(ScalarKind::BF16)) if sk != Some(ScalarKind::BF16) => {
                let f64v = if sk.is_some_and(|k| k.is_unsigned()) {
                    self.builder.ins().fcvt_from_uint(types::F64, val)
                } else {
                    self.builder.ins().fcvt_from_sint(types::F64, val)
                };
                let d64 = self.builder.ins().bitcast(types::I64, MemFlags::new(), f64v);
                self.call_rt_1(self.rt.f64_to_bf16, d64)
            }
            (Some(ScalarKind::F64), Some(ScalarKind::F32)) => {
                let f64v = self.builder.ins().bitcast(types::F64, MemFlags::new(), val);
                let f32v = self.builder.ins().fdemote(types::F32, f64v);
                let i32v = self.builder.ins().bitcast(types::I32, MemFlags::new(), f32v);
                self.builder.ins().uextend(types::I64, i32v)
            }
            (Some(ScalarKind::F32), Some(ScalarKind::F64)) => {
                let i32v = self.builder.ins().ireduce(types::I32, val);
                let f32v = self.builder.ins().bitcast(types::F32, MemFlags::new(), i32v);
                let f64v = self.builder.ins().fpromote(types::F64, f32v);
                self.builder.ins().bitcast(types::I64, MemFlags::new(), f64v)
            }
            (Some(ScalarKind::F64), Some(dk)) if dk.is_int() => {
                let f64v = self.builder.ins().bitcast(types::F64, MemFlags::new(), val);
                let iv = if dk.is_unsigned() {
                    self.builder.ins().fcvt_to_uint_sat(types::I64, f64v)
                } else {
                    self.builder.ins().fcvt_to_sint_sat(types::I64, f64v)
                };
                self.normalize_scalar(iv, dk)
            }
            (Some(ScalarKind::F32), Some(dk)) if dk.is_int() => {
                let i32v = self.builder.ins().ireduce(types::I32, val);
                let f32v = self.builder.ins().bitcast(types::F32, MemFlags::new(), i32v);
                let iv = if dk.is_unsigned() {
                    self.builder.ins().fcvt_to_uint_sat(types::I64, f32v)
                } else {
                    self.builder.ins().fcvt_to_sint_sat(types::I64, f32v)
                };
                self.normalize_scalar(iv, dk)
            }
            (sk, Some(ScalarKind::F64)) if sk != Some(ScalarKind::F64) => {
                let f64v = if sk.is_some_and(|k| k.is_unsigned()) {
                    self.builder.ins().fcvt_from_uint(types::F64, val)
                } else {
                    self.builder.ins().fcvt_from_sint(types::F64, val)
                };
                self.builder.ins().bitcast(types::I64, MemFlags::new(), f64v)
            }
            (sk, Some(ScalarKind::F32)) if sk != Some(ScalarKind::F32) => {
                let f32v = if sk.is_some_and(|k| k.is_unsigned()) {
                    self.builder.ins().fcvt_from_uint(types::F32, val)
                } else {
                    self.builder.ins().fcvt_from_sint(types::F32, val)
                };
                let i32v = self.builder.ins().bitcast(types::I32, MemFlags::new(), f32v);
                self.builder.ins().uextend(types::I64, i32v)
            }
            (_, Some(dk)) => self.normalize_scalar(val, dk),
            _ => val,
        }
    }

    pub(in crate::jit) fn emit_extern_c_call(
        &mut self,
        ef: &ExternFnDecl,
        fid: FuncId,
        args: &[CallArg],
    ) -> Result<Value, String> {
        let tscope = self.temp_rc_scopes.len();
        self.temp_rc_scopes.push(Vec::new());

        let ret_cstruct = ef
            .ret_ty
            .as_ref()
            .and_then(|rt| jit_c_struct_layout_of_ty(rt, self.alias_bases, self.layout_engine));
        let ret_abi = ret_cstruct
            .as_ref()
            .map(|lay| jit_classify_c_struct_abi(lay, self.alias_bases, self.layout_engine));

        let mut c_args = Vec::with_capacity(args.len() + 2);
        let mut sret_obj: Option<Value> = None;
        if let (Some(rlay), Some(JitCStructAbi::Indirect { .. })) = (&ret_cstruct, &ret_abi) {
            let out_obj = self.call_cstruct_alloc(rlay.size.max(1), rlay.align);
            let out_ptr = self.call_rt_1(self.rt.cstruct_data_ptr, out_obj);
            c_args.push(out_ptr);
            sret_obj = Some(out_obj);
        }

        for (i, a) in args.iter().enumerate() {
            let mut atemps = Vec::new();
            let raw = self.lower_expr_borrowed(&a.value, &mut atemps)?;
            if self.terminated {
                self.temp_rc_scopes.pop();
                return Ok(raw);
            }
            self.temp_rc_scopes[tscope].extend(atemps);
            let pty = ef.params.get(i).map(|p| &p.ty);
            if let Some(pt) = pty {
                if let Some(play) = jit_c_struct_layout_of_ty(pt, self.alias_bases, self.layout_engine) {
                    let src_ptr = self.call_rt_1(self.rt.cstruct_data_ptr, raw);
                    let sz = play.size.max(1);
                    let padded = ((sz + 7) & !7).max(16) as u32;
                    let align_shift = play.align.max(8).trailing_zeros() as u8;
                    let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                        StackSlotKind::ExplicitSlot,
                        padded,
                        align_shift,
                    ));
                    let slot_addr = self.builder.ins().stack_addr(types::I64, slot, 0);
                    let zero64 = self.builder.ins().iconst(types::I64, 0);
                    let mut zoff = 0i32;
                    while (zoff as u32) < padded {
                        self.builder.ins().stack_store(zero64, slot, zoff);
                        zoff += 8;
                    }
                    let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
                    let _ = self.call_rt_3(self.rt.raw_memcpy, slot_addr, src_ptr, sz_v);
                    match jit_classify_c_struct_abi(&play, self.alias_bases, self.layout_engine) {
                        JitCStructAbi::Direct(ref ptys) => {
                            let mut off = 0i32;
                            for &cty in ptys {
                                let v = self.builder.ins().stack_load(cty, slot, off);
                                c_args.push(v);
                                off += cty.bytes() as i32;
                            }
                        }
                        JitCStructAbi::Indirect { .. } => {
                            c_args.push(slot_addr);
                        }
                    }
                    continue;
                }
                let pb = resolve_alias_ty(pt, self.alias_bases);
                let cval = match scalar_kind_of_ty(&pb, self.alias_bases) {
                    Some(ScalarKind::I8 | ScalarKind::U8) => self.builder.ins().ireduce(types::I8, raw),
                    Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => self.builder.ins().ireduce(types::I16, raw),
                    Some(ScalarKind::I32 | ScalarKind::U32) => self.builder.ins().ireduce(types::I32, raw),
                    Some(ScalarKind::F32) => {
                        let i32v = self.builder.ins().ireduce(types::I32, raw);
                        self.builder.ins().bitcast(types::F32, MemFlags::new(), i32v)
                    }
                    Some(ScalarKind::F64) => self.builder.ins().bitcast(types::F64, MemFlags::new(), raw),
                    _ if matches!(&pb, TypeExpr::Named { name, .. } if name == "Bool") => {
                        self.builder.ins().ireduce(types::I8, raw)
                    }
                    _ => raw,
                };
                c_args.push(cval);
            } else {
                c_args.push(raw);
            }
        }
        let temps = self.temp_rc_scopes.pop().unwrap();
        let callee = self.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(callee, &c_args);
        let results = self.builder.inst_results(call).to_vec();
        self.flush_temps(&temps);

        if let Some(out_obj) = sret_obj {
            return Ok(out_obj);
        }
        if let (Some(rlay), Some(JitCStructAbi::Direct(rtys))) = (&ret_cstruct, &ret_abi) {
            let sz = rlay.size.max(1);
            let padded = ((sz + 7) & !7).max(16) as u32;
            let align_shift = rlay.align.max(8).trailing_zeros() as u8;
            let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                padded,
                align_shift,
            ));
            let mut off = 0i32;
            for (idx, &cty) in rtys.iter().enumerate() {
                if let Some(&rv) = results.get(idx) {
                    self.builder.ins().stack_store(rv, slot, off);
                }
                off += cty.bytes() as i32;
            }
            let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
            let out_obj = self.call_cstruct_alloc(sz, rlay.align);
            let dst_ptr = self.call_rt_1(self.rt.cstruct_data_ptr, out_obj);
            let slot_addr = self.builder.ins().stack_addr(types::I64, slot, 0);
            let _ = self.call_rt_3(self.rt.raw_memcpy, dst_ptr, slot_addr, sz_v);
            return Ok(out_obj);
        }

        if let (Some(&rval), Some(rt)) = (results.first(), &ef.ret_ty) {
            let rb = resolve_alias_ty(rt, self.alias_bases);
            let out = match scalar_kind_of_ty(&rb, self.alias_bases) {
                Some(ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32) => {
                    self.builder.ins().sextend(types::I64, rval)
                }
                Some(ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32 | ScalarKind::F16 | ScalarKind::BF16) => {
                    self.builder.ins().uextend(types::I64, rval)
                }
                Some(ScalarKind::F32) => {
                    let i32v = self.builder.ins().bitcast(types::I32, MemFlags::new(), rval);
                    self.builder.ins().uextend(types::I64, i32v)
                }
                Some(ScalarKind::F64) => self.builder.ins().bitcast(types::I64, MemFlags::new(), rval),
                _ if matches!(&rb, TypeExpr::Named { name, .. } if name == "Bool") => {
                    self.builder.ins().uextend(types::I64, rval)
                }
                _ => rval,
            };
            Ok(out)
        } else {
            Ok(self.builder.ins().iconst(types::I64, 0))
        }
    }

    pub(in crate::jit) fn try_lower_rodata_index(
        &mut self,
        target: &Expr,
        index: &Expr,
        temps_out: Option<&mut Vec<Value>>,
    ) -> Result<Option<Value>, String> {
        let Some(vname) = target.as_ident() else {
            return Ok(None);
        };
        if self.vars.contains_key(vname) {
            return Ok(None);
        }
        let Some((ptr, spec)) = self.rodata_array_ptrs.get(vname).cloned() else {
            return Ok(None);
        };
        let mut itemps = Vec::new();
        let i = self.lower_expr_borrowed(index, &mut itemps)?;
        if self.terminated {
            return Ok(Some(i));
        }
        let base = self.builder.ins().iconst(types::I64, ptr);
        let sv = self.builder.ins().iconst(types::I64, spec.elem_bytes as i64);
        let boff = self.builder.ins().imul(i, sv);
        let eptr = self.builder.ins().iadd(base, boff);
        let elem_ty = named_ty(&spec.elem_ty_name);
        let res = self.emit_mem_load(eptr, 0, &elem_ty, false)?;
        if let Some(t) = temps_out {
            t.extend(itemps);
        } else {
            self.flush_temps(&itemps);
        }
        Ok(Some(res))
    }

    pub(in crate::jit) fn infer_expr_type(&self, expr: &Expr) -> TypeExpr {
        self.infer_expr_type_with(expr, &BTreeMap::new())
    }

    pub(in crate::jit) fn infer_expr_type_with(&self, expr: &Expr, extra_vars: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        match &expr.kind {
            ExprKind::Int(_) => named_ty("Int"),
            ExprKind::Float(_) => named_ty("Float"),
            ExprKind::Bool(_) => named_ty("Bool"),
            ExprKind::Str(_) => named_ty("Text"),
            ExprKind::CStr(_) => generic_ty("Ptr", vec![named_ty("UInt8")]),
            ExprKind::Ident(s) => {
                if s == "None" {
                    return generic_ty("Option", vec![named_ty("Any")]);
                }
                if let Some(ty) = extra_vars.get(s) {
                    return ty.clone();
                }
                if let Some(ty) = self.var_types.get(s) {
                    return ty.clone();
                }
                if let Some(binding) = self.static_bindings.get(s) {
                    return match binding {
                        JitStaticBinding::Global { ty, .. }
                        | JitStaticBinding::ThreadLocal { ty, .. } => ty.clone(),
                    };
                }
                if let Some((_, spec)) = self.rodata_array_ptrs.get(s) {
                    return TypeExpr::Array {
                        elem: Box::new(named_ty(&spec.elem_ty_name)),
                        len: spec.len,
                        span: expr.span,
                    };
                }
                if let Some(vl) = self.enum_variants.get(s) {
                    return named_ty(&vl.enum_name);
                }
                named_ty("Any")
            }
            ExprKind::RecordLit { name, .. } => named_ty(name),
            ExprKind::List(elems) => {
                if let Some(first) = elems.first() {
                    generic_ty("List", vec![self.infer_expr_type_with(first, extra_vars)])
                } else {
                    generic_ty("List", vec![named_ty("Any")])
                }
            }
            ExprKind::Tuple(elems) => TypeExpr::Tuple(
                elems.iter().map(|e| self.infer_expr_type_with(e, extra_vars)).collect(),
                expr.span,
            ),
            ExprKind::TupleIndex { target, index } => {
                let tt = resolve_alias_ty(&self.infer_expr_type_with(target, extra_vars), self.alias_bases);
                if let TypeExpr::Tuple(es, _) = tt {
                    if let Some(et) = es.get(*index) {
                        return et.clone();
                    }
                }
                named_ty("Any")
            }
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::TryCast { ty, .. } => generic_ty("Result", vec![ty.clone(), named_ty("Text")]),
            ExprKind::ArrayRepeat { value, len } => TypeExpr::Array {
                elem: Box::new(self.infer_expr_type_with(value, extra_vars)),
                len: *len,
                span: expr.span,
            },
            ExprKind::Unsafe(b) => self.infer_block_type_with(b, extra_vars),
            ExprKind::Binary { op: BinOp::Concat, .. } => named_ty("Text"),
            ExprKind::Binary {
                op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or,
                ..
            } => named_ty("Bool"),
            ExprKind::Binary { op, left, right } => {
                let lt = self.infer_expr_type_with(left, extra_vars);
                let rt = self.infer_expr_type_with(right, extra_vars);
                if matches!(left.kind, ExprKind::Int(_) | ExprKind::Float(_))
                    && scalar_kind_of_ty(&rt, self.alias_bases).is_some()
                {
                    rt
                } else if scalar_kind_of_ty(&lt, self.alias_bases).is_some() {
                    lt
                } else if scalar_kind_of_ty(&rt, self.alias_bases).is_some() {
                    rt
                } else if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod)
                    && (is_float_type_expr(&lt, self.alias_bases)
                        || is_float_type_expr(&rt, self.alias_bases))
                {
                    named_ty("Float")
                } else {
                    named_ty("Int")
                }
            }
            ExprKind::Unary { op: UnOp::Not, .. } => named_ty("Bool"),
            ExprKind::Unary { op: op @ (UnOp::Neg | UnOp::BitNot), expr: inner } => {
                let it = self.infer_expr_type_with(inner, extra_vars);
                if scalar_kind_of_ty(&it, self.alias_bases).is_some() {
                    it
                } else if matches!(op, UnOp::Neg) && is_float_type_expr(&it, self.alias_bases) {
                    named_ty("Float")
                } else {
                    named_ty("Int")
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if let Some(vl) = self.enum_variants.get(&format!("{}.{}", ename, field)) {
                        return named_ty(&vl.enum_name);
                    }
                }
                let obj_ty = resolve_alias_ty(&self.infer_expr_type_with(target, extra_vars), self.alias_bases);
                if let TypeExpr::Named { name: rname, .. } = obj_ty {
                    if let Some(layout) = self.records.get(&rname) {
                        if let Some(fl) = layout.fields.iter().find(|f| f.name == *field) {
                            return fl.ty.clone();
                        }
                    }
                }
                named_ty("Any")
            }
            ExprKind::Index { target, .. } => {
                let tt = self.infer_expr_type_with(target, extra_vars);
                self.list_elem_ty(&tt).unwrap_or_else(|| named_ty("Any"))
            }
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Field { target, field } if field == "parse" => {
                    if let ExprKind::Ident(rname) = &target.kind {
                        return generic_ty("Result", vec![named_ty(rname), named_ty("Int")]);
                    }
                    named_ty("Any")
                }
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some(vl) = self.enum_variants.get(&format!("{}.{}", ename, field)) {
                            return named_ty(&vl.enum_name);
                        }
                    }
                    let recv_ty = resolve_alias_ty(
                        &self.infer_expr_type_with(target, extra_vars),
                        self.alias_bases,
                    );
                    if let TypeExpr::Dyn { interface, .. } = recv_ty {
                        if let Some(layout) = self.dyn_interfaces.get(&interface) {
                            if let Some(dm) = layout.methods.iter().find(|m| m.name == *field) {
                                return dm.ret_ty.clone().unwrap_or_else(|| named_ty("Any"));
                            }
                        }
                    }
                    named_ty("Any")
                }
                ExprKind::Ident(f) => {
                    if f == "__make_closure" {
                        if let Some(a0) = args.first() {
                            if let ExprKind::Str(csym) = &a0.value.kind {
                                if let Some(meta) = self.fn_metas.get(csym) {
                                    return TypeExpr::Fn {
                                        params: meta.param_tys.iter().skip(1).cloned().collect(),
                                        ret: meta.ret_ty.clone().map(Box::new),
                                        effects: Vec::new(),
                                        span: expr.span,
                                    };
                                }
                            }
                        }
                    }
                    if f == "__call_closure" {
                        if let Some(a0) = args.first() {
                            let cty = resolve_alias_ty(
                                &self.infer_expr_type_with(&a0.value, extra_vars),
                                self.alias_bases,
                            );
                            if let TypeExpr::Fn { ret, .. } = cty {
                                return ret.map(|r| *r).unwrap_or_else(|| named_ty("Any"));
                            }
                        }
                    }
                    if f == "__box_dyn" {
                        if let Some(a1) = args.get(1) {
                            if let ExprKind::Str(vsym) = &a1.value.kind {
                                if let Some(iface) = self.vtable_ifaces.get(vsym) {
                                    return TypeExpr::Dyn {
                                        interface: iface.clone(),
                                        args: vec![],
                                        span: expr.span,
                                    };
                                }
                            }
                        }
                    }
                    if f == "Ok" && args.len() == 1 && !self.fn_metas.contains_key(f) {
                        return generic_ty("Result", vec![self.infer_expr_type_with(&args[0].value, extra_vars), named_ty("Any")]);
                    }
                    if f == "Err" && args.len() == 1 && !self.fn_metas.contains_key(f) {
                        return generic_ty("Result", vec![named_ty("Any"), self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "Some" && args.len() == 1 && !self.fn_metas.contains_key(f) {
                        return generic_ty("Option", vec![self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "push" && args.len() == 2 {
                        let lt = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if self.list_elem_ty(&lt).is_some_and(|e| e.display_name() != "Any") {
                            return lt;
                        }
                        return generic_ty("List", vec![self.infer_expr_type_with(&args[1].value, extra_vars)]);
                    }
                    if f == "list_filled" && args.len() == 2 {
                        return generic_ty("List", vec![self.infer_expr_type_with(&args[1].value, extra_vars)]);
                    }
                    if (f == "list_pop_shrink" || f == "list_clear") && args.len() == 1 {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if f == "list_slice" && args.len() == 3 {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if f == "list_extend" && args.len() == 2 {
                        let lt = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if self.list_elem_ty(&lt).is_some_and(|e| e.display_name() != "Any") {
                            return lt;
                        }
                        return self.infer_expr_type_with(&args[1].value, extra_vars);
                    }
                    if f == "block_on" && args.len() == 1 {
                        let inner_ty = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if let TypeExpr::Named { name, args: fa, .. } =
                            resolve_alias_ty(&inner_ty, self.alias_bases)
                        {
                            if name == "Future" && !fa.is_empty() {
                                return fa[0].clone();
                            }
                        }
                        return inner_ty;
                    }
                    if f == "async_task" && args.len() == 1 {
                        return generic_ty("Future", vec![self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "future_poll" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if f == "future_wait_hint" && args.len() == 1 {
                        return named_ty("Int");
                    }
                    if f == "future_result" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: fa, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if name == "Future" && !fa.is_empty() {
                                return fa[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if (f == "mutex_get" || f == "__cell_get") && args.len() == 1 {
                        if let TypeExpr::Named { name, args: ma, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if (name == "Mutex" || name == "Cell") && !ma.is_empty() {
                                return ma[0].clone();
                            }
                        }
                    }
                    if (f == "chan_recv" || f == "chan_try_recv") && args.len() == 1 {
                        if let TypeExpr::Named { name, args: ca, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if name == "Channel" && !ca.is_empty() {
                                return generic_ty("Option", vec![ca[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if f == "weak_new" && args.len() == 1 {
                        return generic_ty("Weak", vec![self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "weak_upgrade" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: wa, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if name == "Weak" && !wa.is_empty() {
                                return generic_ty("Option", vec![wa[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if f == "weak_is_alive" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if f == "rc_freeze_immortal" && args.len() == 1 {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if f == "rc_is_immortal" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if f == "c_fn_ptr" && args.len() == 1 {
                        return generic_ty("Ptr", vec![named_ty("CVoid")]);
                    }
                    if f == "c_call_ptr" {
                        return named_ty("Int");
                    }
                    if f == "c_call_ptr_pair" {
                        return TypeExpr::Tuple(
                            vec![named_ty("Int"), named_ty("Int")],
                            Span::default(),
                        );
                    }
                    if f == "static_addr" && args.len() == 1 {
                        if let ExprKind::Ident(sn) = &args[0].value.kind
                            && let Some(b) = self.static_bindings.get(sn)
                        {
                            let ty = match b {
                                JitStaticBinding::Global { ty, .. }
                                | JitStaticBinding::ThreadLocal { ty, .. } => ty.clone(),
                            };
                            return generic_ty("MutPtr", vec![ty]);
                        }
                        return generic_ty("MutPtr", vec![named_ty("Int")]);
                    }
                    if f == "atomic_cas_raw" {
                        return named_ty("Bool");
                    }
                    if matches!(
                        f.as_str(),
                        "atomic_load_raw"
                            | "atomic_store_raw"
                            | "atomic_xchg_raw"
                            | "atomic_fetch_add_raw"
                            | "atomic_fetch_sub_raw"
                            | "atomic_cas_val_raw"
                            | "atomic_fence"
                    ) {
                        return named_ty("Int");
                    }
                    if matches!(f.as_str(), "raw_asm" | "asm_memory_barrier") {
                        return named_ty("Unit");
                    }
                    if (f == "ptr_read" || f == "volatile_read") && args.len() == 1 {
                        let pty = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if let Some(elem) = self.ptr_pointee_ty(&pty) {
                            return elem;
                        }
                    }
                    if (f == "__ptr_add" || f == "ptr_add") && !args.is_empty() {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if (f == "ptr_of" || f == "mut_ptr_of") && args.len() == 1 {
                        let raw_inner = self.infer_expr_type_with(&args[0].value, extra_vars);
                        let inner = match resolve_alias_ty(&raw_inner, self.alias_bases) {
                            TypeExpr::Array { elem, .. } => *elem,
                            _ => raw_inner,
                        };
                        let pname = if f == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                        return generic_ty(pname, vec![inner]);
                    }
                    if matches!(
                        f.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add" | "saturating_sub"
                    ) && !args.is_empty()
                    {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if let Some(meta) = self.fn_metas.get(f) {
                        if let Some(rt) = &meta.ret_ty {
                            return rt.clone();
                        }
                    }
                    if let Some(vl) = self.enum_variants.get(f) {
                        return named_ty(&vl.enum_name);
                    }
                    named_ty("Any")
                }
                _ => named_ty("Any"),
            },
            ExprKind::If { then_block, else_branch, .. } => {
                let then_ty = self.infer_block_type_with(then_block, extra_vars);
                if then_ty.display_name() != "Any" {
                    return then_ty;
                }
                if let Some(eb) = else_branch {
                    return self.infer_expr_type_with(eb, extra_vars);
                }
                named_ty("Any")
            }
            ExprKind::Match { scrutinee, arms } => {
                let st = self.infer_expr_type_with(scrutinee, extra_vars);
                for arm in arms {
                    let mut arm_vars = extra_vars.clone();
                    for p in &arm.patterns {
                        self.bind_pattern_types_for_infer(&st, p, &mut arm_vars);
                    }
                    let t = self.infer_expr_type_with(&arm.body, &arm_vars);
                    if t.display_name() != "Any" {
                        return t;
                    }
                }
                named_ty("Any")
            }
            ExprKind::Block(blk) => self.infer_block_type_with(blk, extra_vars),
            _ => named_ty("Any"),
        }
    }

    pub(in crate::jit) fn bind_pattern_types_for_infer(&self, sty: &TypeExpr, pat: &Pattern, out: &mut BTreeMap<String, TypeExpr>) {
        let base = resolve_alias_ty(sty, self.alias_bases);
        match pat {
            Pattern::Ident(s, _) if s != "_" => {
                out.insert(s.clone(), sty.clone());
            }
            Pattern::Tuple(ps, _) => {
                let elems = match &base {
                    TypeExpr::Tuple(es, _) => es.clone(),
                    _ => Vec::new(),
                };
                for (i, sp) in ps.iter().enumerate() {
                    let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_types_for_infer(&ety, sp, out);
                }
            }
            Pattern::Variant { name, binding: Some(b), .. } if b != "_" => {
                let ptys = self.resolve_variant_payload_tys(&base, name);
                out.insert(b.clone(), ptys.into_iter().next().unwrap_or_else(|| named_ty("Any")));
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let ptys = self.resolve_variant_payload_tys(&base, name);
                for (i, sp) in patterns.iter().enumerate() {
                    let pty = ptys.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_types_for_infer(&pty, sp, out);
                }
            }
            Pattern::Record { name, fields, .. } => {
                let rname = match &base {
                    TypeExpr::Named { name: sn, .. } if self.records.contains_key(sn) => sn.as_str(),
                    _ => name.rsplit('.').next().unwrap_or(name.as_str()),
                };
                if let Some(rec) = self.records.get(rname) {
                    for (fname, fpat) in fields {
                        let fty = rec
                            .fields
                            .iter()
                            .find(|f| &f.name == fname)
                            .map(|f| f.ty.clone())
                            .unwrap_or_else(|| named_ty("Any"));
                        self.bind_pattern_types_for_infer(&fty, fpat, out);
                    }
                }
            }
            Pattern::Bind { name, pat, .. } => {
                if name != "_" {
                    out.insert(name.clone(), sty.clone());
                }
                self.bind_pattern_types_for_infer(sty, pat, out);
            }
            _ => {}
        }
    }

    pub(in crate::jit) fn infer_block_type_with(&self, blk: &Block, extra_vars: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        let mut local = extra_vars.clone();
        for s in &blk.stmts {
            if let Stmt::Let { name, ty, value, .. } = s {
                let lt = ty.clone().unwrap_or_else(|| self.infer_expr_type_with(value, &local));
                local.insert(name.clone(), lt);
            }
        }
        blk.tail
            .as_deref()
            .map(|t| self.infer_expr_type_with(t, &local))
            .unwrap_or_else(|| named_ty("Any"))
    }

    pub(in crate::jit) fn resolve_field_layout(&self, obj_expr: &Expr, field: &str) -> Result<(usize, Option<FieldLayout>), String> {
        let obj_ty = resolve_alias_ty(&self.infer_expr_type(obj_expr), self.alias_bases);
        if let TypeExpr::Named { name: rname, .. } = obj_ty {
            if let Some(layout) = self.records.get(&rname) {
                if let Some((pos, fl)) = layout
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, f)| f.name == field)
                {
                    return Ok((pos, Some(fl.clone())));
                }
            }
        }
        let idx = self
            .field_to_idx
            .get(field)
            .copied()
            .ok_or_else(|| format!("unknown record field `{}` in codegen", field))?;
        Ok((idx, None))
    }

    pub(in crate::jit) fn is_rc_ident(&self, s: &str) -> bool {
        self.owned_rc_vars.contains(s)
            || self.borrowed_rc_vars.contains(s)
            || self.var_types.get(s).is_some_and(|t| self.type_is_rc(t))
    }

    pub(in crate::jit) fn expr_produces_rc(&self, expr: &Expr) -> bool {
        if self.type_is_rc(&self.infer_expr_type(expr)) {
            return true;
        }
        match &expr.kind {
            ExprKind::RecordLit { .. }
            | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Tuple(_)
            | ExprKind::Str(_) => true,
            ExprKind::Binary { op: BinOp::Concat, .. } => true,
            ExprKind::Ident(s) => {
                s == "None"
                    || self.is_rc_ident(s)
                    || (self.enum_tags.contains_key(s) && !self.vars.contains_key(s))
            }
            ExprKind::TupleIndex { target, index } => {
                let tt = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                if let TypeExpr::Tuple(es, _) = tt {
                    es.get(*index).is_some_and(|et| self.type_is_rc(et))
                } else {
                    false
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if self.enum_tags.contains_key(&format!("{}.{}", ename, field)) {
                        return true;
                    }
                }
                if let TypeExpr::Named { name: rname, .. } =
                    resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases)
                {
                    if let Some(cfl) = self
                        .records
                        .get(&rname)
                        .and_then(|rl| rl.c_layout.as_ref())
                        .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                    {
                        return self.is_c_value_type(&cfl.ty);
                    }
                }
                if let Ok((_, Some(fl))) = self.resolve_field_layout(target, field) {
                    return fl.is_rc;
                }
                false
            }
            ExprKind::Index { target, .. } => {
                let tt = self.infer_expr_type(target);
                self.list_elem_ty(&tt).is_some_and(|et| self.type_is_rc(&et))
            }
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Ident(f) => {
                    if f == "block_on" {
                        return args.first().is_some_and(|a| {
                            let inner_ty = self.infer_expr_type(&a.value);
                            if let TypeExpr::Named { name, args: fa, .. } =
                                resolve_alias_ty(&inner_ty, self.alias_bases)
                            {
                                if name == "Future" && !fa.is_empty() {
                                    return self.type_is_rc(&fa[0]);
                                }
                            }
                            self.type_is_rc(&inner_ty)
                        });
                    }
                    if f == "future_result" {
                        if let Some(a0) = args.first() {
                            if let TypeExpr::Named { name, args: fa, .. } =
                                resolve_alias_ty(&self.infer_expr_type(&a0.value), self.alias_bases)
                            {
                                if name == "Future" && !fa.is_empty() {
                                    return self.type_is_rc(&fa[0]);
                                }
                            }
                        }
                        return false;
                    }
                    if f == "mutex_get" || f == "__cell_get" {
                        if let Some(a0) = args.first() {
                            if let TypeExpr::Named { name, args: ma, .. } =
                                resolve_alias_ty(&self.infer_expr_type(&a0.value), self.alias_bases)
                            {
                                if (name == "Mutex" || name == "Cell") && !ma.is_empty() {
                                    return self.type_is_rc(&ma[0]);
                                }
                            }
                        }
                        return false;
                    }
                    if f == "rc_freeze_immortal" {
                        return args.first().is_some_and(|a| self.expr_produces_rc(&a.value));
                    }
                    if f == "rc_is_immortal" {
                        return false;
                    }
                    if f == "ptr_read" || f == "volatile_read" {
                        if let Some(a0) = args.first() {
                            let pty = self.infer_expr_type(&a0.value);
                            if let Some(pt) = self.ptr_pointee_ty(&pty) {
                                return self.is_c_value_type(&pt);
                            }
                        }
                        return false;
                    }
                    matches!(
                        f.as_str(),
                        "Ok" | "Err" | "Some" | "push" | "list_filled" | "list_pop_shrink" | "list_clear" | "list_extend" | "list_slice" | "yield_val" | "async_task" | "__box_dyn" | "__make_closure" | "c_call_ptr_pair"
                    )
                        || (self.enum_tags.contains_key(f) && !self.func_ids.contains_key(f))
                        || self.fn_metas.get(f).is_some_and(|m| m.returns_rc)
                }
                ExprKind::Field { target, field } => {
                    if field == "parse"
                        || matches!(&target.kind, ExprKind::Ident(e) if self.enum_tags.contains_key(&format!("{}.{}", e, field)))
                    {
                        return true;
                    }
                    let recv_ty = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                    if let TypeExpr::Dyn { interface, .. } = recv_ty {
                        if let Some(layout) = self.dyn_interfaces.get(&interface) {
                            if let Some(dm) = layout.methods.iter().find(|m| m.name == *field) {
                                return dm.returns_rc;
                            }
                        }
                    }
                    false
                }
                _ => false,
            },
            ExprKind::If { then_block, else_branch, .. } => {
                else_branch.is_some()
                    && (then_block.tail.as_deref().is_some_and(|t| self.expr_produces_rc(t))
                        || else_branch.as_deref().is_some_and(|e| self.expr_produces_rc(e)))
            }
            ExprKind::Match { arms, .. } => arms.iter().any(|a| self.expr_produces_rc(&a.body)),
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                blk.tail.as_deref().is_some_and(|t| self.expr_produces_rc(t))
            }
            _ => false,
        }
    }

    pub(in crate::jit) fn is_text_expr(&self, expr: &Expr) -> bool {
        let ty = self.infer_expr_type(expr);
        if is_text_type_expr(&ty, self.alias_bases) {
            return true;
        }
        match &expr.kind {
            ExprKind::Str(_) | ExprKind::Binary { op: BinOp::Concat, .. } => true,
            ExprKind::If { then_block, else_branch, .. } => {
                then_block.tail.as_deref().is_some_and(|t| self.is_text_expr(t))
                    || else_branch.as_deref().is_some_and(|e| self.is_text_expr(e))
            }
            ExprKind::Match { arms, .. } => arms.iter().any(|a| self.is_text_expr(&a.body)),
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                blk.tail.as_deref().is_some_and(|t| self.is_text_expr(t))
            }
            _ => false,
        }
    }

    pub(in crate::jit) fn is_float_expr(&self, expr: &Expr) -> bool {
        let ty = self.infer_expr_type(expr);
        if is_float_type_expr(&ty, self.alias_bases) {
            return true;
        }
        match &expr.kind {
            ExprKind::Float(_) => true,
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => self.is_float_expr(inner),
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod) =>
            {
                self.is_float_expr(left) || self.is_float_expr(right)
            }
            ExprKind::If { then_block, else_branch, .. } => {
                then_block.tail.as_deref().is_some_and(|t| self.is_float_expr(t))
                    || else_branch.as_deref().is_some_and(|e| self.is_float_expr(e))
            }
            ExprKind::Match { arms, .. } => arms.iter().any(|a| self.is_float_expr(&a.body)),
            ExprKind::Block(blk) => blk.tail.as_deref().is_some_and(|t| self.is_float_expr(t)),
            _ => false,
        }
    }

    pub(in crate::jit) fn resolve_variant_payload_tys(&self, scrutinee_base: &TypeExpr, variant_name: &str) -> Vec<TypeExpr> {
        if variant_name == "Some" {
            if let TypeExpr::Named { name, args, .. } = scrutinee_base {
                if name == "Option" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if variant_name == "Ok" {
            if let TypeExpr::Named { name, args, .. } = scrutinee_base {
                if name == "Result" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if variant_name == "Err" {
            if let TypeExpr::Named { name, args, .. } = scrutinee_base {
                if name == "Result" && args.len() >= 2 {
                    return vec![args[1].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if let Some(vl) = self.enum_variants.get(variant_name) {
            return vl.payload_tys.clone();
        }
        Vec::new()
    }

    pub(in crate::jit) fn emit_compound_op(
        &mut self,
        cur: Value,
        rhs: Value,
        op: AssignOp,
        is_float: bool,
        sk: Option<ScalarKind>,
        stmt_id: NodeId,
        line: usize,
    ) -> Value {
        let proved_no_ov = self.is_op_proved_no_overflow(stmt_id);
        let proved_nonzero_div = self.is_op_proved_nonzero_div(stmt_id);
        if matches!(sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
            let (to_f64, from_f64) = if sk == Some(ScalarKind::F16) {
                (self.rt.f16_to_f64, self.rt.f64_to_f16)
            } else {
                (self.rt.bf16_to_f64, self.rt.f64_to_bf16)
            };
            let c64 = self.call_rt_1(to_f64, cur);
            let r64 = self.call_rt_1(to_f64, rhs);
            let cf = self.builder.ins().bitcast(types::F64, MemFlags::new(), c64);
            let rf = self.builder.ins().bitcast(types::F64, MemFlags::new(), r64);
            let res = match op {
                AssignOp::AddSet => self.builder.ins().fadd(cf, rf),
                AssignOp::SubSet => self.builder.ins().fsub(cf, rf),
                AssignOp::MulSet => self.builder.ins().fmul(cf, rf),
                AssignOp::DivSet => self.builder.ins().fdiv(cf, rf),
                _ => rf,
            };
            let o64 = self.builder.ins().bitcast(types::I64, MemFlags::new(), res);
            return self.call_rt_1(from_f64, o64);
        }
        if sk == Some(ScalarKind::F32) {
            let c32 = self.builder.ins().ireduce(types::I32, cur);
            let r32 = self.builder.ins().ireduce(types::I32, rhs);
            let cf = self.builder.ins().bitcast(types::F32, MemFlags::new(), c32);
            let rf = self.builder.ins().bitcast(types::F32, MemFlags::new(), r32);
            let res = match op {
                AssignOp::AddSet => self.builder.ins().fadd(cf, rf),
                AssignOp::SubSet => self.builder.ins().fsub(cf, rf),
                AssignOp::MulSet => self.builder.ins().fmul(cf, rf),
                AssignOp::DivSet => self.builder.ins().fdiv(cf, rf),
                _ => rf,
            };
            let o32 = self.builder.ins().bitcast(types::I32, MemFlags::new(), res);
            return self.builder.ins().uextend(types::I64, o32);
        }
        if is_float {
            let cf = self.builder.ins().bitcast(types::F64, MemFlags::new(), cur);
            let rf = self.builder.ins().bitcast(types::F64, MemFlags::new(), rhs);
            let res = match op {
                AssignOp::AddSet => self.builder.ins().fadd(cf, rf),
                AssignOp::SubSet => self.builder.ins().fsub(cf, rf),
                AssignOp::MulSet => self.builder.ins().fmul(cf, rf),
                AssignOp::DivSet => self.builder.ins().fdiv(cf, rf),
                _ => rf,
            };
            return self.builder.ins().bitcast(types::I64, MemFlags::new(), res);
        }
        let out = match op {
            AssignOp::Set => rhs,
            AssignOp::AddSet => self.emit_checked_int_arith(cur, rhs, BinOp::Add, sk, proved_no_ov, line),
            AssignOp::SubSet => self.emit_checked_int_arith(cur, rhs, BinOp::Sub, sk, proved_no_ov, line),
            AssignOp::MulSet => self.emit_checked_int_arith(cur, rhs, BinOp::Mul, sk, proved_no_ov, line),
            AssignOp::DivSet => self.emit_checked_int_div_rem(cur, rhs, false, sk, proved_no_ov, proved_nonzero_div, line),
            AssignOp::BitAndSet => self.builder.ins().band(cur, rhs),
            AssignOp::BitOrSet => self.builder.ins().bor(cur, rhs),
            AssignOp::BitXorSet => self.builder.ins().bxor(cur, rhs),
            AssignOp::ShlSet => self.emit_checked_int_shift(cur, rhs, BinOp::Shl, sk, proved_no_ov, line),
            AssignOp::ShrSet => self.emit_checked_int_shift(cur, rhs, BinOp::Shr, sk, proved_no_ov, line),
        };
        if let Some(k) = sk {
            self.normalize_scalar(out, k)
        } else {
            out
        }
    }

    pub(in crate::jit) fn is_op_proved_no_overflow(&self, id: NodeId) -> bool {
        self.proved_no_overflow
            .is_some_and(|ps| ps.contains_for(id, self.cur_fn_name.as_deref()))
    }

    pub(in crate::jit) fn is_op_proved_nonzero_div(&self, id: NodeId) -> bool {
        self.proved_nonzero_divs
            .is_some_and(|ps| ps.contains_for(id, self.cur_fn_name.as_deref()))
    }

    pub(in crate::jit) fn emit_overflow_trap_branch(&mut self, bad_cond: Value, ok_val: Value, line: usize) -> Value {
        let trap_b = self.builder.create_block();
        let merge_b = self.builder.create_block();
        self.builder.append_block_param(merge_b, types::I64);
        self.builder.ins().brif(bad_cond, trap_b, &[], merge_b, &[ok_val.into()]);

        self.builder.switch_to_block(trap_b);
        self.builder.seal_block(trap_b);
        let lv = self.builder.ins().iconst(types::I64, line as i64);
        self.call_rt_1_void(self.rt.overflow_trap, lv);
        let z = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().jump(merge_b, &[z.into()]);

        self.builder.switch_to_block(merge_b);
        self.builder.seal_block(merge_b);
        self.builder.block_params(merge_b)[0]
    }

    pub(in crate::jit) fn emit_checked_int_arith(
        &mut self,
        l: Value,
        r: Value,
        op: BinOp,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        line: usize,
    ) -> Value {
        if self.checked_overflow && !proved_no_ov {
            match sk {
                None | Some(ScalarKind::I64) => match op {
                    BinOp::Add => return self.emit_checked_i64_add(l, r, line),
                    BinOp::Sub => return self.emit_checked_i64_sub(l, r, line),
                    _ => return self.emit_checked_i64_mul(l, r, line),
                },
                Some(ScalarKind::U64) => match op {
                    BinOp::Add => {
                        let sum = self.builder.ins().iadd(l, r);
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, sum, l);
                        return self.emit_overflow_trap_branch(ov, sum, line);
                    }
                    BinOp::Sub => {
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, l, r);
                        let diff = self.builder.ins().isub(l, r);
                        return self.emit_overflow_trap_branch(ov, diff, line);
                    }
                    _ => {
                        let lo = self.builder.ins().imul(l, r);
                        let hi = self.builder.ins().umulhi(l, r);
                        let z = self.builder.ins().iconst(types::I64, 0);
                        let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, z);
                        return self.emit_overflow_trap_branch(ov, lo, line);
                    }
                },
                Some(k @ (ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32)) => {
                    let res = match op {
                        BinOp::Add => self.builder.ins().iadd(l, r),
                        BinOp::Sub => self.builder.ins().isub(l, r),
                        _ => self.builder.ins().imul(l, r),
                    };
                    let lo_c = self.builder.ins().iconst(types::I64, k.min_i128().unwrap() as i64);
                    let hi_c = self.builder.ins().iconst(types::I64, k.max_i128().unwrap() as i64);
                    let under = self.builder.ins().icmp(IntCC::SignedLessThan, res, lo_c);
                    let over = self.builder.ins().icmp(IntCC::SignedGreaterThan, res, hi_c);
                    let ov = self.builder.ins().bor(under, over);
                    return self.emit_overflow_trap_branch(ov, res, line);
                }
                Some(k @ (ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32)) => {
                    if op == BinOp::Sub {
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, l, r);
                        let diff = self.builder.ins().isub(l, r);
                        return self.emit_overflow_trap_branch(ov, diff, line);
                    } else {
                        let res = if op == BinOp::Add {
                            self.builder.ins().iadd(l, r)
                        } else {
                            self.builder.ins().imul(l, r)
                        };
                        let hi_c = self.builder.ins().iconst(types::I64, k.max_i128().unwrap() as i64);
                        let ov = self.builder.ins().icmp(IntCC::UnsignedGreaterThan, res, hi_c);
                        return self.emit_overflow_trap_branch(ov, res, line);
                    }
                }
                _ => {}
            }
        }
        match op {
            BinOp::Add => self.builder.ins().iadd(l, r),
            BinOp::Sub => self.builder.ins().isub(l, r),
            _ => self.builder.ins().imul(l, r),
        }
    }

    pub(in crate::jit) fn emit_checked_int_neg(
        &mut self,
        v: Value,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        line: usize,
    ) -> Value {
        if self.checked_overflow && !proved_no_ov {
            match sk {
                None | Some(ScalarKind::I64) => return self.emit_checked_i64_neg(v, line),
                Some(k @ (ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32)) => {
                    let lo_c = self.builder.ins().iconst(types::I64, k.min_i128().unwrap() as i64);
                    let ov = self.builder.ins().icmp(IntCC::Equal, v, lo_c);
                    let neg = self.builder.ins().ineg(v);
                    return self.emit_overflow_trap_branch(ov, neg, line);
                }
                Some(k) if k.is_unsigned() => {
                    let z = self.builder.ins().iconst(types::I64, 0);
                    let ov = self.builder.ins().icmp(IntCC::NotEqual, v, z);
                    let neg = self.builder.ins().ineg(v);
                    return self.emit_overflow_trap_branch(ov, neg, line);
                }
                _ => {}
            }
        }
        self.builder.ins().ineg(v)
    }

    pub(in crate::jit) fn emit_checked_int_div_rem(
        &mut self,
        l: Value,
        r: Value,
        is_rem: bool,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        proved_nonzero_div: bool,
        line: usize,
    ) -> Value {
        let is_unsigned = sk.is_some_and(|k| k.is_unsigned());
        let need_div0 = self.checked_overflow && !proved_nonzero_div;
        let need_min_m1 = self.checked_overflow && !proved_no_ov && !is_unsigned;
        if need_div0 || need_min_m1 {
            let ty_min = sk.and_then(|k| k.min_i128()).unwrap_or(i64::MIN as i128) as i64;
            return self.emit_checked_div_or_rem(l, r, ty_min, is_unsigned, is_rem, need_div0, need_min_m1, line);
        }
        match (is_unsigned, is_rem) {
            (true, true) => self.builder.ins().urem(l, r),
            (true, false) => self.builder.ins().udiv(l, r),
            (false, true) => self.builder.ins().srem(l, r),
            (false, false) => self.builder.ins().sdiv(l, r),
        }
    }

    pub(in crate::jit) fn emit_checked_int_shift(
        &mut self,
        l: Value,
        r: Value,
        op: BinOp,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        line: usize,
    ) -> Value {
        let is_unsigned = sk.is_some_and(|k| k.is_unsigned());
        let bits = sk.map(|k| k.bit_width()).unwrap_or(64) as i64;
        if self.checked_overflow && !proved_no_ov {
            return self.emit_checked_width_shift(l, r, op, is_unsigned, bits, line);
        }
        match op {
            BinOp::Shl => self.builder.ins().ishl(l, r),
            _ if is_unsigned => self.builder.ins().ushr(l, r),
            _ => self.builder.ins().sshr(l, r),
        }
    }

    pub(in crate::jit) fn emit_checked_i64_add(&mut self, l: Value, r: Value, line: usize) -> Value {
        let sum = self.builder.ins().iadd(l, r);
        let xa = self.builder.ins().bxor(sum, l);
        let xb = self.builder.ins().bxor(sum, r);
        let both = self.builder.ins().band(xa, xb);
        let zero = self.builder.ins().iconst(types::I64, 0);
        let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, zero);
        self.emit_overflow_trap_branch(ov, sum, line)
    }

    pub(in crate::jit) fn emit_checked_i64_sub(&mut self, l: Value, r: Value, line: usize) -> Value {
        let diff = self.builder.ins().isub(l, r);
        let x1 = self.builder.ins().bxor(l, r);
        let x2 = self.builder.ins().bxor(l, diff);
        let both = self.builder.ins().band(x1, x2);
        let zero = self.builder.ins().iconst(types::I64, 0);
        let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, zero);
        self.emit_overflow_trap_branch(ov, diff, line)
    }

    pub(in crate::jit) fn emit_checked_i64_mul(&mut self, l: Value, r: Value, line: usize) -> Value {
        let lo = self.builder.ins().imul(l, r);
        let hi = self.builder.ins().smulhi(l, r);
        let sign_ext = self.builder.ins().sshr_imm(lo, 63);
        let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, sign_ext);
        self.emit_overflow_trap_branch(ov, lo, line)
    }

    pub(in crate::jit) fn emit_checked_i64_neg(&mut self, v: Value, line: usize) -> Value {
        let min_c = self.builder.ins().iconst(types::I64, i64::MIN);
        let ov = self.builder.ins().icmp(IntCC::Equal, v, min_c);
        let neg = self.builder.ins().ineg(v);
        self.emit_overflow_trap_branch(ov, neg, line)
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::jit) fn emit_checked_div_or_rem(
        &mut self,
        l: Value,
        r: Value,
        ty_min: i64,
        is_unsigned: bool,
        is_rem: bool,
        need_div0: bool,
        need_min_m1: bool,
        line: usize,
    ) -> Value {
        let div0 = if need_div0 {
            let z = self.builder.ins().iconst(types::I64, 0);
            Some(self.builder.ins().icmp(IntCC::Equal, r, z))
        } else {
            None
        };
        let min_m1 = if need_min_m1 {
            let min_c = self.builder.ins().iconst(types::I64, ty_min);
            let m1_c = self.builder.ins().iconst(types::I64, -1);
            let is_min = self.builder.ins().icmp(IntCC::Equal, l, min_c);
            let is_m1 = self.builder.ins().icmp(IntCC::Equal, r, m1_c);
            Some(self.builder.ins().band(is_min, is_m1))
        } else {
            None
        };
        let bad = match (div0, min_m1) {
            (Some(a), Some(b)) => self.builder.ins().bor(a, b),
            (Some(a), None) | (None, Some(a)) => a,
            (None, None) => unreachable!(),
        };
        let trap_b = self.builder.create_block();
        let ok_b = self.builder.create_block();
        let merge_b = self.builder.create_block();
        self.builder.append_block_param(merge_b, types::I64);
        self.builder.ins().brif(bad, trap_b, &[], ok_b, &[]);

        self.builder.switch_to_block(trap_b);
        self.builder.seal_block(trap_b);
        let lv = self.builder.ins().iconst(types::I64, line as i64);
        self.call_rt_1_void(self.rt.overflow_trap, lv);
        let z = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().jump(merge_b, &[z.into()]);

        self.builder.switch_to_block(ok_b);
        self.builder.seal_block(ok_b);
        let q = match (is_unsigned, is_rem) {
            (true, true) => self.builder.ins().urem(l, r),
            (true, false) => self.builder.ins().udiv(l, r),
            (false, true) => self.builder.ins().srem(l, r),
            (false, false) => self.builder.ins().sdiv(l, r),
        };
        self.builder.ins().jump(merge_b, &[q.into()]);

        self.builder.switch_to_block(merge_b);
        self.builder.seal_block(merge_b);
        self.builder.block_params(merge_b)[0]
    }

    pub(in crate::jit) fn emit_checked_width_shift(
        &mut self,
        l: Value,
        r: Value,
        op: BinOp,
        is_unsigned: bool,
        bits: i64,
        line: usize,
    ) -> Value {
        let w = self.builder.ins().iconst(types::I64, bits);
        let bad = self.builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, r, w);
        let trap_b = self.builder.create_block();
        let ok_b = self.builder.create_block();
        let merge_b = self.builder.create_block();
        self.builder.append_block_param(merge_b, types::I64);
        self.builder.ins().brif(bad, trap_b, &[], ok_b, &[]);

        self.builder.switch_to_block(trap_b);
        self.builder.seal_block(trap_b);
        let lv = self.builder.ins().iconst(types::I64, line as i64);
        self.call_rt_1_void(self.rt.overflow_trap, lv);
        let z = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().jump(merge_b, &[z.into()]);

        self.builder.switch_to_block(ok_b);
        self.builder.seal_block(ok_b);
        let res = match op {
            BinOp::Shl => self.builder.ins().ishl(l, r),
            _ if is_unsigned => self.builder.ins().ushr(l, r),
            _ => self.builder.ins().sshr(l, r),
        };
        self.builder.ins().jump(merge_b, &[res.into()]);

        self.builder.switch_to_block(merge_b);
        self.builder.seal_block(merge_b);
        self.builder.block_params(merge_b)[0]
    }

    pub(in crate::jit) fn infer_match_binding_type(&self, scrutinee_ty: &TypeExpr, variant_name: &str) -> TypeExpr {
        let base = resolve_alias_ty(scrutinee_ty, self.alias_bases);
        if variant_name == "Some" {
            if let TypeExpr::Named { name, args, .. } = &base {
                if name == "Option" && !args.is_empty() {
                    return args[0].clone();
                }
            }
        }
        if variant_name == "Ok" {
            if let TypeExpr::Named { name, args, .. } = &base {
                if name == "Result" && !args.is_empty() {
                    return args[0].clone();
                }
            }
        }
        if variant_name == "Err" {
            if let TypeExpr::Named { name, args, .. } = &base {
                if name == "Result" && args.len() >= 2 {
                    return args[1].clone();
                }
            }
        }
        if let Some(vl) = self.enum_variants.get(variant_name) {
            if let Some(pty) = vl.payload_tys.first() {
                return pty.clone();
            }
        }
        named_ty("Any")
    }

}

