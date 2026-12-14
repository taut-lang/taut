//! Cranelift IR instruction & trap emission for single-source `taut-mir` JIT lowering.

use super::mir_lower::{MirJitPlan, is_mir_text_ty};
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirInst, MirType, MirVal};

/// Interns an immortal static `TautObj` with `rc = -1, tag = TAG_TEXT (5)` inside
/// `overflow_rc_masks` (owned by `JitModuleArena`), giving zero-allocation `ConstText`
/// literals that match LLVM AOT semantics and are safe under `taut_rc_inc`/`taut_rc_dec`.
fn intern_immortal_text_obj(overflow_rc_masks: &mut Vec<Box<[u64]>>, s: &str) -> i64 {
    let bytes = s.as_bytes();
    let blen = bytes.len();
    let cap_words = ((blen + 8) / 8).max(1);
    let mut raw = vec![0u8; cap_words * 8];
    raw[..blen].copy_from_slice(bytes);
    let mut words = Vec::with_capacity(5 + cap_words);
    words.push((-1i64) as u64); // rc = -1 (immortal)
    words.push(TAG_TEXT as u64); // tag = 5
    words.push(blen as u64); // byte len
    words.push(cap_words as u64); // cap in 8-byte words
    words.push(0u64); // rc_mask = 0
    for chunk in raw.chunks_exact(8) {
        words.push(u64::from_le_bytes(chunk.try_into().unwrap()));
    }
    let boxed = words.into_boxed_slice();
    let ptr = boxed.as_ptr() as usize as i64;
    overflow_rc_masks.push(boxed);
    ptr
}

pub(super) struct MirJitEmitter<'a, 'b> {
    pub(super) plan: &'a MirJitPlan<'a>,
    pub(super) module: &'a mut JITModule,
    pub(super) builder: &'a mut FunctionBuilder<'b>,
    pub(super) rt: RtFuncs,
    pub(super) interned_strings: &'a mut Vec<Box<[u8]>>,
    pub(super) overflow_rc_masks: &'a mut Vec<Box<[u64]>>,
    pub(super) source_files: &'a [String],
    pub(super) trace_active: bool,
    pub(super) no_cow_active: bool,
    pub(super) check_host_errors: bool,
    pub(super) checked_overflow: bool,
    pub(super) local_vars: BTreeMap<String, Variable>,
    pub(super) addr_taken_slots: BTreeMap<String, cranelift_codegen::ir::StackSlot>,
    pub(super) inout_locals: BTreeSet<String>,
    pub(super) val_map: BTreeMap<MirVal, Value>,
    pub(super) live_temp_heap_texts: Vec<MirVal>,
}

impl<'a, 'b> MirJitEmitter<'a, 'b> {
    fn call_0(&mut self, id: FuncId) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[]);
        self.builder.inst_results(call)[0]
    }

    pub(super) fn call_0_void(&mut self, id: FuncId) {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[]);
    }

    pub(super) fn call_1(&mut self, id: FuncId, a: Value) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[a]);
        self.builder.inst_results(call)[0]
    }

    fn call_1_void(&mut self, id: FuncId, a: Value) {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[a]);
    }

    fn call_2(&mut self, id: FuncId, a: Value, b: Value) -> Value {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(callee, &[a, b]);
        self.builder.inst_results(call)[0]
    }

    fn call_3_void(&mut self, id: FuncId, a: Value, b: Value, c: Value) {
        let callee = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(callee, &[a, b, c]);
    }

    fn intern_cstr_ptr(&mut self, s: &str) -> Value {
        let mut bytes = s.as_bytes().to_vec();
        bytes.push(0);
        let boxed = bytes.into_boxed_slice();
        let ptr = boxed.as_ptr() as usize as i64;
        self.interned_strings.push(boxed);
        self.builder.ins().iconst(types::I64, ptr)
    }

    pub(super) fn emit_no_cow_enter(&mut self) {
        let fn_ptr = self.intern_cstr_ptr(&self.plan.f.name);
        self.call_1_void(self.rt.no_cow_enter, fn_ptr);
    }

    pub(super) fn emit_trace_push(&mut self) {
        let fn_ptr = self.intern_cstr_ptr(&self.plan.f.name);
        let file = self
            .source_files
            .get(self.plan.f.span.file_id as usize)
            .map(|s| s.as_str())
            .unwrap_or("<input>")
            .to_string();
        let file_ptr = self.intern_cstr_ptr(&file);
        let line_v = self
            .builder
            .ins()
            .iconst(types::I64, self.plan.f.span.line as i64);
        self.call_3_void(self.rt.trace_push, fn_ptr, file_ptr, line_v);
    }

    pub(super) fn emit_cleanup_owned_rc(&mut self, include_live_temps: bool) {
        if include_live_temps {
            let temps: Vec<MirVal> = self.live_temp_heap_texts.clone();
            for tv in temps.iter().rev() {
                if let Some(&v) = self.val_map.get(tv) {
                    self.call_1_void(self.rt.rc_dec, v);
                }
            }
        }
        let lists: Vec<String> = self.plan.owned_list_locals.iter().cloned().collect();
        for name in lists.iter().rev() {
            if let Some(&var) = self.local_vars.get(name) {
                let h = self.builder.use_var(var);
                self.call_1_void(self.rt.rc_dec, h);
            }
        }
        let texts: Vec<String> = self.plan.owned_text_locals.iter().cloned().collect();
        for name in texts.iter().rev() {
            if let Some(&var) = self.local_vars.get(name) {
                let h = self.builder.use_var(var);
                self.call_1_void(self.rt.rc_dec, h);
            }
        }
    }

    fn emit_trap_unwind(&mut self, trap_fn: FuncId, line: usize) {
        let lv = self.builder.ins().iconst(types::I64, line as i64);
        self.call_1_void(trap_fn, lv);
        self.emit_cleanup_owned_rc(true);
        if self.no_cow_active {
            self.call_0_void(self.rt.no_cow_exit);
        }
        if self.trace_active {
            self.call_0_void(self.rt.trace_pop);
        }
        let zero = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().return_(&[zero]);
    }

    fn emit_overflow_guard(&mut self, bad_cond: Value, line: usize) {
        let trap_b = self.builder.create_block();
        let ok_b = self.builder.create_block();
        self.builder.ins().brif(bad_cond, trap_b, &[], ok_b, &[]);
        self.builder.switch_to_block(trap_b);
        self.emit_trap_unwind(self.rt.overflow_trap, line);
        self.builder.switch_to_block(ok_b);
    }

    pub(super) fn get_val(&self, v: MirVal) -> Result<Value, String> {
        self.val_map
            .get(&v)
            .copied()
            .ok_or_else(|| format!("MIR JIT missing SSA value %{}", v.0))
    }

    fn emit_typed_mem_load(
        &mut self,
        ptr: Value,
        width_bytes: u8,
        signed: bool,
        is_bool: bool,
        volatile: bool,
    ) -> Value {
        let raw = if volatile {
            let ws: i64 = match (width_bytes, signed) {
                (1, true) => -1,
                (1, false) => 1,
                (2, true) => -2,
                (2, false) => 2,
                (4, true) => -4,
                (4, false) => 4,
                _ => 8,
            };
            let wv = self.builder.ins().iconst(types::I64, ws);
            self.call_2(self.rt.volatile_read, ptr, wv)
        } else {
            let flags = MemFlags::new();
            match (width_bytes, signed) {
                (1, true) => self.builder.ins().sload8(types::I64, flags, ptr, 0),
                (1, false) => self.builder.ins().uload8(types::I64, flags, ptr, 0),
                (2, true) => self.builder.ins().sload16(types::I64, flags, ptr, 0),
                (2, false) => self.builder.ins().uload16(types::I64, flags, ptr, 0),
                (4, true) => self.builder.ins().sload32(flags, ptr, 0),
                (4, false) => self.builder.ins().uload32(flags, ptr, 0),
                _ => self.builder.ins().load(types::I64, flags, ptr, 0),
            }
        };
        if is_bool {
            let z = self.builder.ins().iconst(types::I64, 0);
            let nz = self.builder.ins().icmp(IntCC::NotEqual, raw, z);
            self.builder.ins().uextend(types::I64, nz)
        } else {
            raw
        }
    }

    fn emit_int_normalize(&mut self, val: Value, bits: u8, signed: bool) -> Value {
        match (bits, signed) {
            (8, true) => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().sextend(types::I64, t)
            }
            (8, false) => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().uextend(types::I64, t)
            }
            (16, true) => {
                let t = self.builder.ins().ireduce(types::I16, val);
                self.builder.ins().sextend(types::I64, t)
            }
            (16, false) => {
                let t = self.builder.ins().ireduce(types::I16, val);
                self.builder.ins().uextend(types::I64, t)
            }
            (32, true) => {
                let t = self.builder.ins().ireduce(types::I32, val);
                self.builder.ins().sextend(types::I64, t)
            }
            (32, false) => {
                let t = self.builder.ins().ireduce(types::I32, val);
                self.builder.ins().uextend(types::I64, t)
            }
            _ => val,
        }
    }

    fn emit_checked_arith(
        &mut self,
        op: &str,
        l: Value,
        r: Value,
        width: Option<(u8, bool)>,
        proved: bool,
        line: usize,
    ) -> Value {
        if self.checked_overflow && !proved {
            match width {
                Some((64, false)) => match op {
                    "Add" => {
                        let sum = self.builder.ins().iadd(l, r);
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, sum, l);
                        self.emit_overflow_guard(ov, line);
                        return sum;
                    }
                    "Sub" => {
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, l, r);
                        self.emit_overflow_guard(ov, line);
                        return self.builder.ins().isub(l, r);
                    }
                    _ => {
                        let lo = self.builder.ins().imul(l, r);
                        let hi = self.builder.ins().umulhi(l, r);
                        let z = self.builder.ins().iconst(types::I64, 0);
                        let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, z);
                        self.emit_overflow_guard(ov, line);
                        return lo;
                    }
                },
                Some((bits @ (8 | 16 | 32), true)) => {
                    let res = match op {
                        "Add" => self.builder.ins().iadd(l, r),
                        "Sub" => self.builder.ins().isub(l, r),
                        _ => self.builder.ins().imul(l, r),
                    };
                    let lo_c = self.builder.ins().iconst(types::I64, -(1i64 << (bits - 1)));
                    let hi_c = self
                        .builder
                        .ins()
                        .iconst(types::I64, (1i64 << (bits - 1)) - 1);
                    let under = self.builder.ins().icmp(IntCC::SignedLessThan, res, lo_c);
                    let over = self.builder.ins().icmp(IntCC::SignedGreaterThan, res, hi_c);
                    let ov = self.builder.ins().bor(under, over);
                    self.emit_overflow_guard(ov, line);
                    return res;
                }
                Some((bits @ (8 | 16 | 32), false)) => {
                    if op == "Sub" {
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, l, r);
                        self.emit_overflow_guard(ov, line);
                        return self.builder.ins().isub(l, r);
                    }
                    let res = if op == "Add" {
                        self.builder.ins().iadd(l, r)
                    } else {
                        self.builder.ins().imul(l, r)
                    };
                    let hi_c = self
                        .builder
                        .ins()
                        .iconst(types::I64, ((1u64 << bits) - 1) as i64);
                    let ov = self.builder.ins().icmp(IntCC::UnsignedGreaterThan, res, hi_c);
                    self.emit_overflow_guard(ov, line);
                    return res;
                }
                _ => match op {
                    "Add" => {
                        let sum = self.builder.ins().iadd(l, r);
                        let xa = self.builder.ins().bxor(sum, l);
                        let xb = self.builder.ins().bxor(sum, r);
                        let both = self.builder.ins().band(xa, xb);
                        let zero = self.builder.ins().iconst(types::I64, 0);
                        let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, zero);
                        self.emit_overflow_guard(ov, line);
                        return sum;
                    }
                    "Sub" => {
                        let diff = self.builder.ins().isub(l, r);
                        let x1 = self.builder.ins().bxor(l, r);
                        let x2 = self.builder.ins().bxor(l, diff);
                        let both = self.builder.ins().band(x1, x2);
                        let zero = self.builder.ins().iconst(types::I64, 0);
                        let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, zero);
                        self.emit_overflow_guard(ov, line);
                        return diff;
                    }
                    _ => {
                        let lo = self.builder.ins().imul(l, r);
                        let hi = self.builder.ins().smulhi(l, r);
                        let sign_ext = self.builder.ins().sshr_imm(lo, 63);
                        let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, sign_ext);
                        self.emit_overflow_guard(ov, line);
                        return lo;
                    }
                },
            }
        }
        match op {
            "Add" => self.builder.ins().iadd(l, r),
            "Sub" => self.builder.ins().isub(l, r),
            _ => self.builder.ins().imul(l, r),
        }
    }

    pub(super) fn emit_inst(&mut self, bb_id: u32, inst_idx: usize, inst: &MirInst) -> Result<bool, String> {
        let mut is_temp_def = false;
        match inst {
            MirInst::ConstInt { dst, val } => {
                let v = self.builder.ins().iconst(types::I64, *val);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstFloat { dst, val } => {
                let v = self.builder.ins().iconst(types::I64, val.to_bits() as i64);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstBool { dst, val } => {
                let v = self
                    .builder
                    .ins()
                    .iconst(types::I64, if *val { 1 } else { 0 });
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstUnit { dst } => {
                let v = self.builder.ins().iconst(types::I64, 0);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstText { dst, val } => {
                let ptr = intern_immortal_text_obj(self.overflow_rc_masks, val);
                let v = self.builder.ins().iconst(types::I64, ptr);
                self.val_map.insert(*dst, v);
            }
            MirInst::ConstCStr { dst, bytes } => {
                let boxed: Box<[u8]> = bytes.clone().into_boxed_slice();
                let ptr = boxed.as_ptr() as usize as i64;
                self.interned_strings.push(boxed);
                let v = self.builder.ins().iconst(types::I64, ptr);
                self.val_map.insert(*dst, v);
            }
            MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
            MirInst::Trap { .. } => {
                self.emit_trap_unwind(self.rt.assert_fail, self.plan.f.span.line);
                return Ok(true);
            }
            MirInst::LoadLocal { dst, name, .. } => {
                let var = *self
                    .local_vars
                    .get(name)
                    .ok_or_else(|| format!("MIR JIT missing local `{}`", name))?;
                let v = if self.inout_locals.contains(name) {
                    let ptr = self.builder.use_var(var);
                    if let Some(&(w @ (1 | 2 | 4), signed, false)) =
                        self.plan.addr_taken_locals.get(name)
                    {
                        self.emit_typed_mem_load(
                            ptr,
                            w,
                            signed,
                            self.plan.eff_val_ty(*dst, MirType::Any) == MirType::Bool,
                            false,
                        )
                    } else {
                        self.builder.ins().load(types::I64, MemFlags::new(), ptr, 0)
                    }
                } else if let Some(&ss) = self.addr_taken_slots.get(name) {
                    if let Some(&(w @ (1 | 2 | 4), signed, false)) =
                        self.plan.addr_taken_locals.get(name)
                    {
                        let ptr = self.builder.ins().stack_addr(types::I64, ss, 0);
                        self.emit_typed_mem_load(
                            ptr,
                            w,
                            signed,
                            self.plan.eff_val_ty(*dst, MirType::Any) == MirType::Bool,
                            false,
                        )
                    } else {
                        self.builder.ins().stack_load(types::I64, ss, 0)
                    }
                } else {
                    self.builder.use_var(var)
                };
                self.val_map.insert(*dst, v);
            }
            MirInst::StoreLocal { name, val } => {
                let var = *self
                    .local_vars
                    .get(name)
                    .ok_or_else(|| format!("MIR JIT missing local `{}`", name))?;
                let v = self.get_val(*val)?;
                if self.inout_locals.contains(name) {
                    let ptr = self.builder.use_var(var);
                    self.builder.ins().store(MemFlags::new(), v, ptr, 0);
                } else if let Some(&ss) = self.addr_taken_slots.get(name) {
                    self.builder.ins().stack_store(v, ss, 0);
                } else {
                    self.builder.def_var(var, v);
                }
            }
            MirInst::AddrOfLocal { dst, name, .. } => {
                let addr = if self.inout_locals.contains(name) {
                    let var = *self
                        .local_vars
                        .get(name)
                        .ok_or_else(|| format!("MIR JIT missing inout local `{}`", name))?;
                    self.builder.use_var(var)
                } else if let Some(&ss) = self.addr_taken_slots.get(name) {
                    self.builder.ins().stack_addr(types::I64, ss, 0)
                } else {
                    return Err(format!("MIR JIT AddrOfLocal `{}` missing stack slot", name));
                };
                self.val_map.insert(*dst, addr);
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
                let p = self.get_val(*ptr)?;
                let v = self.emit_typed_mem_load(p, *width_bytes, *signed, *is_bool, *volatile);
                self.val_map.insert(*dst, v);
            }
            MirInst::MemStore {
                ptr,
                val,
                width_bytes,
                volatile,
                ..
            } => {
                let p = self.get_val(*ptr)?;
                let v = self.get_val(*val)?;
                if *volatile {
                    let wv = self.builder.ins().iconst(types::I64, *width_bytes as i64);
                    self.call_3_void(self.rt.volatile_write, p, v, wv);
                } else {
                    let flags = MemFlags::new();
                    match *width_bytes {
                        1 => {
                            self.builder.ins().istore8(flags, v, p, 0);
                        }
                        2 => {
                            self.builder.ins().istore16(flags, v, p, 0);
                        }
                        4 => {
                            self.builder.ins().istore32(flags, v, p, 0);
                        }
                        _ => {
                            self.builder.ins().store(flags, v, p, 0);
                        }
                    }
                }
            }
            MirInst::UnaryOp {
                dst,
                op,
                operand,
                ty,
            } => {
                let ov = self.get_val(*operand)?;
                let op_ty = self.plan.eff_val_ty(*operand, *ty);
                let res = match (op.as_str(), op_ty) {
                    ("Neg", MirType::Float) => {
                        let fv = self
                            .builder
                            .ins()
                            .bitcast(types::F64, MemFlags::new(), ov);
                        let nf = self.builder.ins().fneg(fv);
                        self.builder.ins().bitcast(types::I64, MemFlags::new(), nf)
                    }
                    ("Neg", _) => {
                        let proved = self.plan.mfn.proved_no_overflow_vals.contains(dst);
                        let width = self.plan.mfn.val_int_widths.get(dst).copied();
                        if self.checked_overflow && !proved {
                            let line = self.plan.val_line(*dst);
                            match width {
                                Some((bits @ (8 | 16 | 32), true)) => {
                                    let min_c = self
                                        .builder
                                        .ins()
                                        .iconst(types::I64, -(1i64 << (bits - 1)));
                                    let bad = self.builder.ins().icmp(IntCC::Equal, ov, min_c);
                                    self.emit_overflow_guard(bad, line);
                                }
                                Some((_, false)) => {
                                    let z = self.builder.ins().iconst(types::I64, 0);
                                    let bad = self.builder.ins().icmp(IntCC::NotEqual, ov, z);
                                    self.emit_overflow_guard(bad, line);
                                }
                                _ => {
                                    let min_c = self.builder.ins().iconst(types::I64, i64::MIN);
                                    let bad = self.builder.ins().icmp(IntCC::Equal, ov, min_c);
                                    self.emit_overflow_guard(bad, line);
                                }
                            }
                        }
                        self.builder.ins().ineg(ov)
                    }
                    ("Not", _) => {
                        let z = self.builder.ins().iconst(types::I64, 0);
                        let c = self.builder.ins().icmp(IntCC::Equal, ov, z);
                        self.builder.ins().uextend(types::I64, c)
                    }
                    ("BitNot", _) => self.builder.ins().bnot(ov),
                    (other, _) => return Err(format!("unsupported MIR JIT unary `{}`", other)),
                };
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
                let lv = self.get_val(*lhs)?;
                let rv = self.get_val(*rhs)?;
                let lt = self.plan.eff_val_ty(*lhs, *ty);
                let rt = self.plan.eff_val_ty(*rhs, *ty);
                let res = if self.plan.mfn.text_cmp_vals.contains(dst)
                    || lt == MirType::Text
                    || rt == MirType::Text
                {
                    match op.as_str() {
                        "Eq" => self.call_2(self.rt.text_eq, lv, rv),
                        "Ne" => {
                            let eq_v = self.call_2(self.rt.text_eq, lv, rv);
                            let z = self.builder.ins().iconst(types::I64, 0);
                            let c = self.builder.ins().icmp(IntCC::Equal, eq_v, z);
                            self.builder.ins().uextend(types::I64, c)
                        }
                        "Lt" | "Le" | "Gt" | "Ge" => {
                            let cmp_v = self.call_2(self.rt.text_cmp, lv, rv);
                            let z = self.builder.ins().iconst(types::I64, 0);
                            let cc = match op.as_str() {
                                "Lt" => IntCC::SignedLessThan,
                                "Le" => IntCC::SignedLessThanOrEqual,
                                "Gt" => IntCC::SignedGreaterThan,
                                _ => IntCC::SignedGreaterThanOrEqual,
                            };
                            let c = self.builder.ins().icmp(cc, cmp_v, z);
                            self.builder.ins().uextend(types::I64, c)
                        }
                        "Concat" => {
                            is_temp_def = true;
                            self.call_2(self.rt.str_concat, lv, rv)
                        }
                        other => return Err(format!("unsupported MIR JIT text op `{}`", other)),
                    }
                } else if lt == MirType::Float {
                    let lf = self.builder.ins().bitcast(types::F64, MemFlags::new(), lv);
                    let rf = self.builder.ins().bitcast(types::F64, MemFlags::new(), rv);
                    match op.as_str() {
                        "Add" => {
                            let f = self.builder.ins().fadd(lf, rf);
                            self.builder.ins().bitcast(types::I64, MemFlags::new(), f)
                        }
                        "Sub" => {
                            let f = self.builder.ins().fsub(lf, rf);
                            self.builder.ins().bitcast(types::I64, MemFlags::new(), f)
                        }
                        "Mul" => {
                            let f = self.builder.ins().fmul(lf, rf);
                            self.builder.ins().bitcast(types::I64, MemFlags::new(), f)
                        }
                        "Div" => {
                            let f = self.builder.ins().fdiv(lf, rf);
                            self.builder.ins().bitcast(types::I64, MemFlags::new(), f)
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                            let cc = match op.as_str() {
                                "Eq" => FloatCC::Equal,
                                "Ne" => FloatCC::NotEqual,
                                "Lt" => FloatCC::LessThan,
                                "Le" => FloatCC::LessThanOrEqual,
                                "Gt" => FloatCC::GreaterThan,
                                _ => FloatCC::GreaterThanOrEqual,
                            };
                            let c = self.builder.ins().fcmp(cc, lf, rf);
                            self.builder.ins().uextend(types::I64, c)
                        }
                        other => return Err(format!("unsupported MIR JIT float op `{}`", other)),
                    }
                } else {
                    let line = self.plan.val_line(*dst);
                    let width = self.plan.mfn.val_int_widths.get(dst).copied();
                    match op.as_str() {
                        "Add" | "Sub" | "Mul" => self.emit_checked_arith(
                            op,
                            lv,
                            rv,
                            width,
                            *proved_no_overflow,
                            line,
                        ),
                        "Div" | "Mod" => {
                            let is_unsigned = width.is_some_and(|(_, signed)| !signed);
                            let need_div0 = self.checked_overflow && !*proved_nonzero_div;
                            let need_min_m1 =
                                self.checked_overflow && !*proved_no_overflow && !is_unsigned;
                            if need_div0 || need_min_m1 {
                                let div0 = if need_div0 {
                                    let z = self.builder.ins().iconst(types::I64, 0);
                                    Some(self.builder.ins().icmp(IntCC::Equal, rv, z))
                                } else {
                                    None
                                };
                                let min_m1 = if need_min_m1 {
                                    let min_v = match width {
                                        Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
                                        _ => i64::MIN,
                                    };
                                    let min_c = self.builder.ins().iconst(types::I64, min_v);
                                    let m1_c = self.builder.ins().iconst(types::I64, -1);
                                    let is_min = self.builder.ins().icmp(IntCC::Equal, lv, min_c);
                                    let is_m1 = self.builder.ins().icmp(IntCC::Equal, rv, m1_c);
                                    Some(self.builder.ins().band(is_min, is_m1))
                                } else {
                                    None
                                };
                                let bad = match (div0, min_m1) {
                                    (Some(a), Some(b)) => self.builder.ins().bor(a, b),
                                    (Some(a), None) | (None, Some(a)) => a,
                                    (None, None) => unreachable!(),
                                };
                                self.emit_overflow_guard(bad, line);
                            }
                            if op == "Mod" {
                                self.builder.ins().srem(lv, rv)
                            } else {
                                self.builder.ins().sdiv(lv, rv)
                            }
                        }
                        "UDiv" | "UMod" => {
                            if self.checked_overflow && !*proved_nonzero_div {
                                let z = self.builder.ins().iconst(types::I64, 0);
                                let is_z = self.builder.ins().icmp(IntCC::Equal, rv, z);
                                self.emit_overflow_guard(is_z, line);
                            }
                            if op == "UMod" {
                                self.builder.ins().urem(lv, rv)
                            } else {
                                self.builder.ins().udiv(lv, rv)
                            }
                        }
                        "Shl" | "Shr" | "UShr" => {
                            let shift_bits = width.map(|(b, _)| b as i64).unwrap_or(64);
                            if self.checked_overflow && !*proved_no_overflow {
                                let w = self.builder.ins().iconst(types::I64, shift_bits);
                                let bad = self
                                    .builder
                                    .ins()
                                    .icmp(IntCC::UnsignedGreaterThanOrEqual, rv, w);
                                self.emit_overflow_guard(bad, line);
                            }
                            match op.as_str() {
                                "Shl" => self.builder.ins().ishl(lv, rv),
                                "UShr" => self.builder.ins().ushr(lv, rv),
                                _ => self.builder.ins().sshr(lv, rv),
                            }
                        }
                        "BitAnd" => self.builder.ins().band(lv, rv),
                        "BitOr" => self.builder.ins().bor(lv, rv),
                        "BitXor" => self.builder.ins().bxor(lv, rv),
                        "And" | "Or" | "Implies" => {
                            let z = self.builder.ins().iconst(types::I64, 0);
                            let lb = if op == "Implies" {
                                self.builder.ins().icmp(IntCC::Equal, lv, z)
                            } else {
                                self.builder.ins().icmp(IntCC::NotEqual, lv, z)
                            };
                            let rb = self.builder.ins().icmp(IntCC::NotEqual, rv, z);
                            let comb = if op == "And" {
                                self.builder.ins().band(lb, rb)
                            } else {
                                self.builder.ins().bor(lb, rb)
                            };
                            self.builder.ins().uextend(types::I64, comb)
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                            let cc = match op.as_str() {
                                "Eq" => IntCC::Equal,
                                "Ne" => IntCC::NotEqual,
                                "Lt" => IntCC::SignedLessThan,
                                "Le" => IntCC::SignedLessThanOrEqual,
                                "Gt" => IntCC::SignedGreaterThan,
                                "Ge" => IntCC::SignedGreaterThanOrEqual,
                                "ULt" => IntCC::UnsignedLessThan,
                                "ULe" => IntCC::UnsignedLessThanOrEqual,
                                "UGt" => IntCC::UnsignedGreaterThan,
                                _ => IntCC::UnsignedGreaterThanOrEqual,
                            };
                            let c = self.builder.ins().icmp(cc, lv, rv);
                            self.builder.ins().uextend(types::I64, c)
                        }
                        other => return Err(format!("unsupported MIR JIT binop `{}`", other)),
                    }
                };
                self.val_map.insert(*dst, res);
            }
            MirInst::CastInt {
                dst,
                operand,
                bits,
                signed,
            } => {
                let ov = self.get_val(*operand)?;
                let v = self.emit_int_normalize(ov, *bits, *signed);
                self.val_map.insert(*dst, v);
            }
            MirInst::AllocRecord {
                dst,
                record,
                fields,
                ..
            } => {
                let lay = self
                    .plan
                    .records
                    .get(record)
                    .ok_or_else(|| format!("MIR JIT missing record `{}`", record))?;
                let bytes = (lay.fields.len() * 8) as u32;
                let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    bytes,
                    3,
                ));
                for (fname, fval) in fields {
                    let fidx = lay
                        .fields
                        .iter()
                        .position(|fl| fl.name == *fname)
                        .ok_or_else(|| format!("missing field `{}` on `{}`", fname, record))?;
                    let fv = self.get_val(*fval)?;
                    self.builder.ins().stack_store(fv, slot, (fidx * 8) as i32);
                }
                let addr = self.builder.ins().stack_addr(types::I64, slot, 0);
                self.val_map.insert(*dst, addr);
            }
            MirInst::FieldLoad {
                dst, target, field, ..
            } => {
                let rn = self
                    .plan
                    .val_record_names
                    .get(target)
                    .ok_or_else(|| "MIR JIT FieldLoad missing record type".to_string())?;
                let lay = self.plan.records.get(rn).unwrap();
                let fidx = lay
                    .fields
                    .iter()
                    .position(|fl| fl.name == *field)
                    .unwrap();
                let base = self.get_val(*target)?;
                let v = self.builder.ins().load(
                    types::I64,
                    MemFlags::new(),
                    base,
                    (fidx * 8) as i32,
                );
                self.val_map.insert(*dst, v);
            }
            MirInst::FieldStore {
                dst,
                target,
                field,
                val,
            } => {
                let rn = self
                    .plan
                    .val_record_names
                    .get(target)
                    .ok_or_else(|| "MIR JIT FieldStore missing record type".to_string())?;
                let lay = self.plan.records.get(rn).unwrap();
                let n = lay.fields.len();
                let fidx = lay
                    .fields
                    .iter()
                    .position(|fl| fl.name == *field)
                    .unwrap();
                let old_base = self.get_val(*target)?;
                let new_v = self.get_val(*val)?;
                let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    (n * 8) as u32,
                    3,
                ));
                for i in 0..n {
                    let off = (i * 8) as i32;
                    let w = if i == fidx {
                        new_v
                    } else {
                        self.builder
                            .ins()
                            .load(types::I64, MemFlags::new(), old_base, off)
                    };
                    self.builder.ins().stack_store(w, slot, off);
                }
                let addr = self.builder.ins().stack_addr(types::I64, slot, 0);
                self.val_map.insert(*dst, addr);
            }
            MirInst::AllocTuple { dst, elems } => {
                let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    (elems.len() * 8) as u32,
                    3,
                ));
                for (i, el) in elems.iter().enumerate() {
                    let v = self.get_val(*el)?;
                    self.builder.ins().stack_store(v, slot, (i * 8) as i32);
                }
                let addr = self.builder.ins().stack_addr(types::I64, slot, 0);
                self.val_map.insert(*dst, addr);
            }
            MirInst::TupleLoad {
                dst, target, index, ..
            } => {
                let base = self.get_val(*target)?;
                let v = self.builder.ins().load(
                    types::I64,
                    MemFlags::new(),
                    base,
                    (*index * 8) as i32,
                );
                self.val_map.insert(*dst, v);
            }
            MirInst::AllocEnum {
                dst,
                enum_name,
                variant,
                fields,
            } => {
                let slots = 1 + self
                    .plan
                    .enum_max_arities
                    .get(enum_name)
                    .copied()
                    .unwrap_or(fields.len());
                let tag_id = self.plan.resolve_enum_tag_id(enum_name, variant);
                let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    (slots * 8) as u32,
                    3,
                ));
                let tv = self.builder.ins().iconst(types::I64, tag_id);
                self.builder.ins().stack_store(tv, slot, 0);
                for (i, fv) in fields.iter().enumerate() {
                    let v = self.get_val(*fv)?;
                    self.builder.ins().stack_store(v, slot, ((i + 1) * 8) as i32);
                }
                let addr = self.builder.ins().stack_addr(types::I64, slot, 0);
                self.val_map.insert(*dst, addr);
            }
            MirInst::EnumTagEq {
                dst,
                target,
                variant,
            } => {
                let en = self
                    .plan
                    .val_enum_names
                    .get(target)
                    .ok_or_else(|| "MIR JIT EnumTagEq missing enum type".to_string())?;
                let expected = self.plan.resolve_enum_tag_id(en, variant);
                let base = self.get_val(*target)?;
                let tv = self.builder.ins().load(types::I64, MemFlags::new(), base, 0);
                let ev = self.builder.ins().iconst(types::I64, expected);
                let c = self.builder.ins().icmp(IntCC::Equal, tv, ev);
                let r = self.builder.ins().uextend(types::I64, c);
                self.val_map.insert(*dst, r);
            }
            MirInst::EnumFieldLoad {
                dst, target, index, ..
            } => {
                let base = self.get_val(*target)?;
                let v = self.builder.ins().load(
                    types::I64,
                    MemFlags::new(),
                    base,
                    ((*index + 1) * 8) as i32,
                );
                self.val_map.insert(*dst, v);
            }
            MirInst::AllocList { dst, elems } => {
                let tag_v = self.builder.ins().iconst(types::I64, TAG_LIST);
                let len_v = self.builder.ins().iconst(types::I64, elems.len() as i64);
                let h = self.call_2(self.rt.rc_alloc, tag_v, len_v);
                for (i, el) in elems.iter().enumerate() {
                    let iv = self.builder.ins().iconst(types::I64, i as i64);
                    let ev = self.get_val(*el)?;
                    self.call_3_void(self.rt.rc_set_field_raw, h, iv, ev);
                }
                self.val_map.insert(*dst, h);
            }
            MirInst::LoadIndex {
                dst,
                target,
                index,
                proved_in_bounds,
            } => {
                let h = self.get_val(*target)?;
                let iv = self.get_val(*index)?;
                let v = if *proved_in_bounds {
                    let sh = self.builder.ins().ishl_imm(iv, 3);
                    let ptr = self.builder.ins().iadd(h, sh);
                    self.builder.ins().load(types::I64, MemFlags::new(), ptr, 40)
                } else {
                    self.call_2(self.rt.rc_get_field, h, iv)
                };
                self.val_map.insert(*dst, v);
            }
            MirInst::StoreIndex {
                target, index, val, ..
            } => {
                let var = *self
                    .local_vars
                    .get(target)
                    .ok_or_else(|| format!("MIR JIT missing list local `{}`", target))?;
                let h = self.builder.use_var(var);
                let iv = self.get_val(*index)?;
                let vv = self.get_val(*val)?;
                self.call_3_void(self.rt.rc_set_field_raw, h, iv, vv);
            }
            MirInst::Call {
                dst, callee, args, ..
            } => {
                is_temp_def = self.emit_call_inst(dst, callee, args)?;
            }
            other => {
                return Err(format!("unsupported MIR inst in Cranelift JIT: {:?}", other));
            }
        }

        if is_temp_def {
            let def_v = match inst {
                MirInst::BinOp { dst, .. } | MirInst::Call { dst, .. } => Some(*dst),
                _ => None,
            };
            if let Some(dv) = def_v {
                let will_be_dropped = self
                    .plan
                    .temp_heap_text_drops_after_inst
                    .iter()
                    .any(|((b, _), vs)| *b == bb_id && vs.contains(&dv));
                if will_be_dropped {
                    self.live_temp_heap_texts.push(dv);
                }
            }
        }
        if let Some(drops) = self
            .plan
            .temp_heap_text_drops_after_inst
            .get(&(bb_id, inst_idx))
        {
            for dv in drops {
                if let Some(&v) = self.val_map.get(dv) {
                    self.call_1_void(self.rt.rc_dec, v);
                }
                self.live_temp_heap_texts.retain(|x| x != dv);
            }
        }
        Ok(false)
    }

    fn emit_call_inst(
        &mut self,
        dst: &MirVal,
        callee: &str,
        args: &[MirVal],
    ) -> Result<bool, String> {
        if callee == "__mir_assert" && args.len() == 1 {
            let cv = self.get_val(args[0])?;
            let z = self.builder.ins().iconst(types::I64, 0);
            let ok = self.builder.ins().icmp(IntCC::NotEqual, cv, z);
            let fail_b = self.builder.create_block();
            let cont_b = self.builder.create_block();
            self.builder.ins().brif(ok, cont_b, &[], fail_b, &[]);
            self.builder.switch_to_block(fail_b);
            self.emit_trap_unwind(self.rt.assert_fail, self.plan.val_line(*dst));
            self.builder.switch_to_block(cont_b);
            let zero = self.builder.ins().iconst(types::I64, 0);
            self.val_map.insert(*dst, zero);
            return Ok(false);
        }
        if matches!(
            callee,
            "__print_int"
                | "__print_float"
                | "__print_bool"
                | "__print_text"
                | "__print_int_part"
                | "__print_float_part"
                | "__print_bool_part"
                | "__print_text_part"
        ) && args.len() == 1
        {
            let fid = *self
                .plan
                .func_ids
                .get(callee)
                .ok_or_else(|| format!("missing print builtin `{}`", callee))?;
            let av = self.get_val(args[0])?;
            let r = self.call_1(fid, av);
            self.val_map.insert(*dst, r);
            return Ok(false);
        }
        if callee == "len" && args.len() == 1 {
            let av = self.get_val(args[0])?;
            let r = self.call_1(self.rt.rc_get_len, av);
            self.val_map.insert(*dst, r);
            return Ok(false);
        }
        if callee == "buf_new" && args.is_empty() {
            let fid = self.plan.func_ids["buf_new"];
            let r = self.call_0(fid);
            self.val_map.insert(*dst, r);
            return Ok(false);
        }
        if callee == "buf_push_str" && args.len() == 2 {
            let fid = self.plan.func_ids["buf_push_str"];
            let a = self.get_val(args[0])?;
            let b = self.get_val(args[1])?;
            let r = self.call_2(fid, a, b);
            self.val_map.insert(*dst, r);
            return Ok(false);
        }
        if callee == "buf_finish" && args.len() == 1 {
            let fid = self.plan.func_ids["buf_finish"];
            let a = self.get_val(args[0])?;
            let r = self.call_1(fid, a);
            self.val_map.insert(*dst, r);
            return Ok(true);
        }
        if callee == "str_concat" && args.len() == 2 {
            let a = self.get_val(args[0])?;
            let b = self.get_val(args[1])?;
            let r = self.call_2(self.rt.str_concat, a, b);
            self.val_map.insert(*dst, r);
            return Ok(true);
        }
        if callee == "text_eq" && args.len() == 2 {
            let a = self.get_val(args[0])?;
            let b = self.get_val(args[1])?;
            let r = self.call_2(self.rt.text_eq, a, b);
            self.val_map.insert(*dst, r);
            return Ok(false);
        }
        if callee == "push" && args.len() == 2 {
            let h = self.get_val(args[0])?;
            let el = self.get_val(args[1])?;
            let r = self.call_2(self.rt.list_push, h, el);
            self.val_map.insert(*dst, r);
            return Ok(false);
        }
        if let Some((tname, proved)) = taut_mir::parse_rodata_load_callee(callee)
            && args.len() == 1
            && let Some((ptr, spec)) = self.plan.rodata_array_ptrs.get(tname)
        {
            let idx = self.get_val(args[0])?;
            if !proved {
                let len_v = self.builder.ins().iconst(types::I64, spec.len as i64);
                let oob = self.builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, idx, len_v);
                let fail_bb = self.builder.create_block();
                let ok_bb = self.builder.create_block();
                self.builder.ins().brif(oob, fail_bb, &[], ok_bb, &[]);
                self.builder.switch_to_block(fail_bb);
                self.builder.seal_block(fail_bb);
                self.emit_trap_unwind(self.rt.assert_fail, self.plan.f.span.line);
                self.builder.switch_to_block(ok_bb);
                self.builder.seal_block(ok_bb);
            }
            let base = self.builder.ins().iconst(types::I64, *ptr);
            let sv = self.builder.ins().iconst(types::I64, spec.elem_bytes as i64);
            let off = self.builder.ins().imul(idx, sv);
            let ep = self.builder.ins().iadd(base, off);
            let out = self.emit_typed_mem_load(
                ep,
                spec.elem_bytes,
                spec.signed,
                spec.is_bool,
                spec.is_float,
            );
            self.val_map.insert(*dst, out);
            return Ok(false);
        }
        if matches!(callee, "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
            let l = self.get_val(args[0])?;
            let r = self.get_val(args[1])?;
            let raw = match callee {
                "wrapping_add" => self.builder.ins().iadd(l, r),
                "wrapping_sub" => self.builder.ins().isub(l, r),
                _ => self.builder.ins().imul(l, r),
            };
            let out = if let Some((bits @ (8 | 16 | 32), signed)) =
                self.plan.mfn.val_int_widths.get(dst).copied()
            {
                self.emit_int_normalize(raw, bits, signed)
            } else {
                raw
            };
            self.val_map.insert(*dst, out);
            return Ok(false);
        }
        if matches!(callee, "__mir_to_int" | "float_to_int") && args.len() == 1 {
            let av = self.get_val(args[0])?;
            let out = if callee == "float_to_int"
                || self.plan.eff_val_ty(args[0], MirType::Any) == MirType::Float
            {
                let fv = self
                    .builder
                    .ins()
                    .bitcast(types::F64, MemFlags::new(), av);
                self.builder.ins().fcvt_to_sint_sat(types::I64, fv)
            } else {
                av
            };
            self.val_map.insert(*dst, out);
            return Ok(false);
        }
        if matches!(callee, "__mir_to_float" | "int_to_float") && args.len() == 1 {
            let av = self.get_val(args[0])?;
            let out = if callee != "int_to_float"
                && self.plan.eff_val_ty(args[0], MirType::Any) == MirType::Float
            {
                av
            } else {
                let fv = self.builder.ins().fcvt_from_sint(types::F64, av);
                self.builder.ins().bitcast(types::I64, MemFlags::new(), fv)
            };
            self.val_map.insert(*dst, out);
            return Ok(false);
        }

        let fid = *self
            .plan
            .func_ids
            .get(callee)
            .ok_or_else(|| format!("MIR JIT missing callee `{}`", callee))?;
        let meta = self.plan.fn_metas.get(callee);
        let params_inout = meta.map(|m| m.params_inout.as_slice()).unwrap_or(&[]);
        let ret_is_text_call = meta
            .and_then(|m| m.ret_ty.as_ref())
            .is_some_and(|rt| is_mir_text_ty(rt, self.plan.alias_bases));
        let wbs = self.plan.mfn.call_inout_writebacks.get(dst);

        let mut call_args: Vec<Value> = Vec::with_capacity(args.len());
        let mut writebacks: Vec<(String, cranelift_codegen::ir::StackSlot)> = Vec::new();
        for (idx, a) in args.iter().enumerate() {
            let av = self.get_val(*a)?;
            let is_io = params_inout.get(idx).copied().unwrap_or(false);
            if is_io {
                let (_, slot_name) = wbs
                    .and_then(|list| list.iter().find(|(i, _)| *i == idx))
                    .ok_or_else(|| {
                        format!("MIR JIT missing inout writeback for `{}` arg {}", callee, idx)
                    })?;
                let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    8,
                    3,
                ));
                self.builder.ins().stack_store(av, ss, 0);
                let addr = self.builder.ins().stack_addr(types::I64, ss, 0);
                call_args.push(addr);
                writebacks.push((slot_name.clone(), ss));
            } else {
                call_args.push(av);
            }
        }
        let fref = self.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(fref, &call_args);
        let ret = self.builder.inst_results(call)[0];
        for (slot_name, ss) in writebacks {
            let updated = self.builder.ins().stack_load(types::I64, ss, 0);
            let var = *self
                .local_vars
                .get(&slot_name)
                .ok_or_else(|| format!("MIR JIT missing writeback local `{}`", slot_name))?;
            if self.inout_locals.contains(&slot_name) {
                let ptr = self.builder.use_var(var);
                self.builder.ins().store(MemFlags::new(), updated, ptr, 0);
            } else if let Some(&ass) = self.addr_taken_slots.get(&slot_name) {
                self.builder.ins().stack_store(updated, ass, 0);
            } else {
                self.builder.def_var(var, updated);
            }
        }
        if self.check_host_errors {
            let has_err = self.call_0(self.rt.has_host_error);
            let z = self.builder.ins().iconst(types::I64, 0);
            let is_err = self.builder.ins().icmp(IntCC::NotEqual, has_err, z);
            let abort_b = self.builder.create_block();
            let ok_b = self.builder.create_block();
            self.builder.ins().brif(is_err, abort_b, &[], ok_b, &[]);
            self.builder.switch_to_block(abort_b);
            if ret_is_text_call {
                self.call_1_void(self.rt.rc_dec, ret);
            }
            self.emit_cleanup_owned_rc(true);
            if self.no_cow_active {
                self.call_0_void(self.rt.no_cow_exit);
            }
            if self.trace_active {
                self.call_0_void(self.rt.trace_pop);
            }
            let ret_z = self.builder.ins().iconst(types::I64, 0);
            self.builder.ins().return_(&[ret_z]);
            self.builder.switch_to_block(ok_b);
        }
        self.val_map.insert(*dst, ret);
        Ok(ret_is_text_call)
    }
}
