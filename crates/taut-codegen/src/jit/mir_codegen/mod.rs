//! Single-Source `taut-mir` -> Cranelift JIT Codegen (`mir_codegen/`).
//!
//! Compiles 100% of Taut functions (sync, stackless async state machines, closures,
//! `dyn Trait`, C-structs, fixed stack arrays, raw atomics, static/TLS globals, SIMD,
//! derived record parsers, and `extern "C"` FFI) directly from `taut-mir::MirFunction`
//! with zero legacy AST fallback (`H15:ast-sprawl = (0, 0)`).

use super::*;
use cranelift_codegen::ir::types as clif_types;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirVal};

mod emit_aggr;
mod emit_cabi;
mod emit_calls;
mod emit_core;
mod emit_insts;
mod rc;
mod rc_passes;
mod types;
mod types_prop;

use rc::MirRcPlan;
use types::MirFnTypeTable;

/// Module-wide read-only metadata + mutable Cranelift module/arena pools passed to `MirJitEmitter`.
pub(super) struct MirJitEnv<'a> {
    pub(super) module: &'a mut JITModule,
    pub(super) rt: RtFuncs,
    pub(super) func_ids: &'a BTreeMap<String, FuncId>,
    pub(super) fn_metas: &'a BTreeMap<String, FnMeta>,
    pub(super) alias_bases: &'a BTreeMap<String, TypeExpr>,
    pub(super) records: &'a BTreeMap<String, RecordLayout>,
    pub(super) record_names: &'a BTreeSet<String>,
    pub(super) enum_names: &'a BTreeSet<String>,
    pub(super) field_to_idx: &'a BTreeMap<String, usize>,
    pub(super) enum_tags: &'a BTreeMap<String, i64>,
    pub(super) enum_variants: &'a BTreeMap<String, EnumVariantLayout>,
    pub(super) dyn_interfaces: &'a BTreeMap<String, DynInterfaceLayout>,
    pub(super) vtable_data_ids: &'a BTreeMap<String, DataId>,
    pub(super) unit_enum_data_ids: &'a BTreeMap<i64, DataId>,
    pub(super) vtable_ifaces: &'a BTreeMap<String, String>,
    pub(super) layout_engine: &'a LayoutEngine,
    pub(super) extern_fns: &'a BTreeMap<String, ExternFnDecl>,
    pub(super) extern_func_ids: &'a BTreeMap<String, FuncId>,
    pub(super) c_callback_ids: &'a BTreeMap<String, FuncId>,
    pub(super) static_bindings: &'a BTreeMap<String, JitStaticBinding>,
    pub(super) rodata_array_ptrs:
        &'a BTreeMap<String, (i64, taut_syntax::ast_helpers::RodataArraySpec)>,
    pub(super) interned_strings: &'a mut Vec<Box<[u8]>>,
    pub(super) overflow_rc_masks: &'a mut Vec<Box<[u64]>>,
    pub(super) source_files: &'a [String],
    pub(super) check_host_errors: bool,
    pub(super) checked_overflow: bool,
}

impl<'a> MirJitEnv<'a> {
    pub(super) fn intern_cstr_ptr(&mut self, s: &str) -> i64 {
        let mut bytes = s.as_bytes().to_vec();
        bytes.push(0);
        let boxed = bytes.into_boxed_slice();
        let ptr = boxed.as_ptr() as usize as i64;
        self.interned_strings.push(boxed);
        ptr
    }

    pub(super) fn intern_overflow_rc_mask(&mut self, words: &[u64]) -> i64 {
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

    /// Interns an immortal static `TautObj` (`rc = -1, tag = TAG_TEXT (5)`) owned by
    /// `JitModuleArena`, giving zero-allocation `ConstText` literals matching LLVM AOT.
    pub(super) fn intern_immortal_text_obj(&mut self, s: &str) -> i64 {
        let bytes = s.as_bytes();
        let blen = bytes.len();
        let cap_words = (blen + 8) / 8;
        let cap_words = cap_words.max(1);
        let mut raw = vec![0u8; cap_words * 8];
        raw[..blen].copy_from_slice(bytes);
        let mut words = Vec::with_capacity(5 + cap_words);
        words.push((-1i64) as u64); // rc = -1 (immortal)
        words.push(TAG_TEXT as u64);
        words.push(blen as u64);
        words.push(cap_words as u64);
        words.push(0u64); // rc_mask = 0
        for chunk in raw.chunks_exact(8) {
            words.push(u64::from_le_bytes(chunk.try_into().unwrap()));
        }
        let boxed = words.into_boxed_slice();
        let ptr = boxed.as_ptr() as usize as i64;
        self.overflow_rc_masks.push(boxed);
        ptr
    }

    pub(super) fn source_file_for_span(&self, span: Span) -> String {
        self.source_files
            .get(span.file_id as usize)
            .cloned()
            .unwrap_or_else(|| "<input>".to_string())
    }
}

/// Per-function single-source `taut-mir` -> Cranelift IR emitter.
struct MirJitEmitter<'a, 'b, 'e> {
    f: &'a FnDecl,
    mfn: &'a MirFunction,
    env: &'e mut MirJitEnv<'b>,
    builder: FunctionBuilder<'a>,
    types: MirFnTypeTable,
    rc: MirRcPlan,
    reachable: Vec<usize>,
    clif_blocks: BTreeMap<u32, ClifBlock>,
    local_vars: BTreeMap<String, Variable>,
    addr_slots: BTreeMap<String, (StackSlot, u8, bool, bool)>,
    /// Contiguous stack frame backing `rc.exit_drop_slots` (`(StackSlot, slot_count)`) so
    /// shared return/abort epilogues drop all exit slots in O(1) code size with zero SSA phi blowup.
    exit_slot_frame: Option<(StackSlot, usize)>,
    exit_slot_offsets: BTreeMap<String, i32>,
    shared_epilogue_blk: Option<ClifBlock>,
    shared_abort_blk: Option<ClifBlock>,
    /// Stack-backed fixed-size `[T; N]` local slots: `name -> (StackSlot, meta, stride, data_off, is_composite)`.
    stack_array_slots:
        BTreeMap<String, (StackSlot, taut_mir::MirStackArrayMeta, usize, i32, bool)>,
    spilled_vars: BTreeMap<String, Variable>,
    val_map: BTreeMap<MirVal, Value>,
    /// Currently live unspilled same-block `FreshOwned` SSA values (tracked in definition order).
    /// Released in reverse order ONLY on abnormal abort/trap unwinds (`emit_cleanup_abort_slots`)
    /// so temporaries live across a failing call (e.g. a temporary closure passed to `thread_start`)
    /// never leak when `emit_check_host_error_abort` skips `drops_after_inst`.
    live_unspilled_temps: Vec<(MirVal, Value)>,
    const_texts: BTreeMap<MirVal, String>,
    async_slot_get_vals: BTreeSet<MirVal>,
    trace_active: bool,
    no_cow_active: bool,
    fn_returns_rc: bool,
}

impl<'a, 'b, 'e> MirJitEmitter<'a, 'b, 'e> {
    pub(super) fn val_line(&self, v: MirVal) -> i64 {
        self.mfn
            .val_lines
            .get(&v)
            .copied()
            .filter(|&l| l > 0)
            .or_else(|| {
                self.mfn
                    .val_spans
                    .get(&v)
                    .map(|s| s.line as u32)
                    .filter(|&l| l > 0)
            })
            .unwrap_or(self.f.span.line.max(1) as u32) as i64
    }

    pub(super) fn get_val(&self, v: MirVal) -> Result<Value, String> {
        self.val_map
            .get(&v)
            .copied()
            .ok_or_else(|| format!("MIR value v{} missing in JIT function `{}`", v.0, self.f.name))
    }

    pub(super) fn call_0(&mut self, fid: FuncId) -> Value {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(callee, &[]);
        self.builder.inst_results(call)[0]
    }

    pub(super) fn call_0_void(&mut self, fid: FuncId) {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        self.builder.ins().call(callee, &[]);
    }

    pub(super) fn call_1(&mut self, fid: FuncId, a: Value) -> Value {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(callee, &[a]);
        self.builder.inst_results(call)[0]
    }

    pub(super) fn call_1_void(&mut self, fid: FuncId, a: Value) {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        self.builder.ins().call(callee, &[a]);
    }

    pub(super) fn call_2(&mut self, fid: FuncId, a: Value, b: Value) -> Value {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(callee, &[a, b]);
        self.builder.inst_results(call)[0]
    }

    pub(super) fn call_2_void(&mut self, fid: FuncId, a: Value, b: Value) {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        self.builder.ins().call(callee, &[a, b]);
    }

    pub(super) fn call_3(&mut self, fid: FuncId, a: Value, b: Value, c: Value) -> Value {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(callee, &[a, b, c]);
        self.builder.inst_results(call)[0]
    }

    pub(super) fn call_3_void(&mut self, fid: FuncId, a: Value, b: Value, c: Value) {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        self.builder.ins().call(callee, &[a, b, c]);
    }

    pub(super) fn call_5(
        &mut self,
        fid: FuncId,
        a: Value,
        b: Value,
        c: Value,
        d: Value,
        e: Value,
    ) -> Value {
        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(callee, &[a, b, c, d, e]);
        self.builder.inst_results(call)[0]
    }

    pub(super) fn call_cstruct_alloc(&mut self, size: usize, align: usize) -> Value {
        let sz = self.builder.ins().iconst(clif_types::I64, size.max(1) as i64);
        if align > 8 {
            let al = self.builder.ins().iconst(clif_types::I64, align as i64);
            self.call_2(self.env.rt.cstruct_alloc_aligned, sz, al)
        } else {
            self.call_1(self.env.rt.cstruct_alloc, sz)
        }
    }

    pub(super) fn static_binding_addr(&mut self, binding: &JitStaticBinding) -> Value {
        match binding {
            JitStaticBinding::Global { ptr, .. } => self.builder.ins().iconst(clif_types::I64, *ptr),
            JitStaticBinding::ThreadLocal {
                slot_and_gen,
                init_bits,
                ..
            } => {
                let sg = self.builder.ins().iconst(clif_types::I64, *slot_and_gen);
                let iv = self.builder.ins().iconst(clif_types::I64, *init_bits);
                self.call_2(self.env.rt.jit_tls_slot_addr, sg, iv)
            }
        }
    }

    pub(super) fn resolve_enum_tag(&self, enum_name: &str, variant: &str) -> i64 {
        let qk = format!("{}.{}", enum_name, variant);
        if let Some(&t) = self.env.enum_tags.get(&qk) {
            return t;
        }
        if let Some(&t) = self.env.enum_tags.get(variant) {
            return t;
        }
        match variant {
            "Err" => TAG_ERR,
            "Ok" => TAG_OK,
            "None" => TAG_NONE,
            "Some" => TAG_SOME,
            other => {
                let mut h: u64 = 1469598103934665603;
                for b in other.as_bytes() {
                    h ^= *b as u64;
                    h = h.wrapping_mul(1099511628211);
                }
                (h & 0x7FFF_FFFF) as i64
            }
        }
    }

    pub(super) fn resolve_field_idx(&self, target: MirVal, field: &str) -> Result<usize, String> {
        if let Some(types::MirValKind::Record { name, .. }) = self.types.val_kinds.get(&target)
            && let Some(lay) = self.env.records.get(name)
            && let Some(idx) = lay.fields.iter().position(|fl| fl.name == field)
        {
            return Ok(idx);
        }
        self.env
            .field_to_idx
            .get(field)
            .copied()
            .ok_or_else(|| format!("unknown field `{}` in JIT function `{}`", field, self.f.name))
    }

    pub(super) fn ensure_shared_epilogue_blk(&mut self) -> ClifBlock {
        if let Some(ep) = self.shared_epilogue_blk {
            return ep;
        }
        let ep = self.builder.create_block();
        self.builder.append_block_param(ep, clif_types::I64);
        self.shared_epilogue_blk = Some(ep);
        ep
    }

    pub(super) fn ensure_shared_abort_blk(&mut self) -> ClifBlock {
        if let Some(ab) = self.shared_abort_blk {
            return ab;
        }
        let _ = self.ensure_shared_epilogue_blk();
        let ab = self.builder.create_block();
        self.shared_abort_blk = Some(ab);
        ab
    }

    /// Emits the single shared normal-return / abnormal-abort cleanup epilogue per function,
    /// eliminating quadratic `O(exit_slots * sites)` code-size blowup on large functions (`DEF-194`).
    pub(super) fn emit_shared_epilogues(&mut self) {
        if let Some(ab) = self.shared_abort_blk {
            let ep = self.ensure_shared_epilogue_blk();
            self.builder.switch_to_block(ab);
            let zero = self.builder.ins().iconst(clif_types::I64, 0);
            self.builder.ins().jump(ep, &[cranelift_codegen::ir::BlockArg::Value(zero)]);
        }
        let Some(ep) = self.shared_epilogue_blk else {
            return;
        };
        self.builder.switch_to_block(ep);
        let rv = self.builder.block_params(ep)[0];
        let zero = self.builder.ins().iconst(clif_types::I64, 0);
        if let Some((ss, count)) = self.exit_slot_frame {
            if count <= 8 {
                for i in 0..count {
                    let off = (i * 8) as i32;
                    let cur = self.builder.ins().stack_load(clif_types::I64, ss, off);
                    self.builder.ins().stack_store(zero, ss, off);
                    self.call_1_void(self.env.rt.rc_dec, cur);
                }
            } else {
                let base = self.builder.ins().stack_addr(clif_types::I64, ss, 0);
                let end_off = self.builder.ins().iconst(clif_types::I64, (count * 8) as i64);
                let loop_hdr = self.builder.create_block();
                self.builder.append_block_param(loop_hdr, clif_types::I64);
                let loop_body = self.builder.create_block();
                let loop_dec = self.builder.create_block();
                let loop_step = self.builder.create_block();
                let loop_done = self.builder.create_block();
                self.builder
                    .ins()
                    .jump(loop_hdr, &[cranelift_codegen::ir::BlockArg::Value(zero)]);

                self.builder.switch_to_block(loop_hdr);
                let off = self.builder.block_params(loop_hdr)[0];
                let done = self
                    .builder
                    .ins()
                    .icmp(IntCC::UnsignedGreaterThanOrEqual, off, end_off);
                self.builder.ins().brif(done, loop_done, &[], loop_body, &[]);

                self.builder.switch_to_block(loop_body);
                let ptr = self.builder.ins().iadd(base, off);
                let cur = self.builder.ins().load(clif_types::I64, MemFlags::new(), ptr, 0);
                let nz = self.builder.ins().icmp(IntCC::NotEqual, cur, zero);
                self.builder.ins().brif(nz, loop_dec, &[], loop_step, &[]);

                self.builder.switch_to_block(loop_dec);
                self.builder.ins().store(MemFlags::new(), zero, ptr, 0);
                self.call_1_void(self.env.rt.rc_dec, cur);
                self.builder.ins().jump(loop_step, &[]);

                self.builder.switch_to_block(loop_step);
                let next = self.builder.ins().iadd_imm(off, 8);
                self.builder
                    .ins()
                    .jump(loop_hdr, &[cranelift_codegen::ir::BlockArg::Value(next)]);

                self.builder.switch_to_block(loop_done);
            }
        }
        // Defensive fallback for any exit slot not backed by `exit_slot_frame`.
        let extra_slots: Vec<String> = self
            .rc
            .exit_drop_slots
            .iter()
            .filter(|s| !self.exit_slot_offsets.contains_key(*s))
            .cloned()
            .collect();
        for sname in extra_slots {
            if let Some(&var) = self.local_vars.get(&sname).or_else(|| self.spilled_vars.get(&sname)) {
                let cur = self.builder.use_var(var);
                self.builder.def_var(var, zero);
                self.call_1_void(self.env.rt.rc_dec, cur);
            }
        }
        if self.no_cow_active {
            self.call_0_void(self.env.rt.no_cow_exit);
        }
        if self.trace_active {
            self.call_0_void(self.env.rt.trace_pop);
        }
        self.builder.ins().return_(&[rv]);
    }

    pub(super) fn emit_drop_live_unspilled_temps(&mut self) {
        let temps = self.live_unspilled_temps.clone();
        for (_, tv) in temps.into_iter().rev() {
            self.call_1_void(self.env.rt.rc_dec, tv);
        }
    }

    pub(super) fn emit_trap_unwind(&mut self, trap_fid: FuncId, line: i64) {
        let lv = self.builder.ins().iconst(clif_types::I64, line);
        self.call_1_void(trap_fid, lv);
        self.emit_drop_live_unspilled_temps();
        let ab = self.ensure_shared_abort_blk();
        self.builder.ins().jump(ab, &[]);
    }

    pub(super) fn emit_check_host_error_abort(&mut self, ret: Value, ret_is_rc: bool) {
        if !self.env.check_host_errors {
            return;
        }
        let has_err = self.call_0(self.env.rt.has_host_error);
        let zero = self.builder.ins().iconst(clif_types::I64, 0);
        let is_err = self.builder.ins().icmp(IntCC::NotEqual, has_err, zero);
        let ok_blk = self.builder.create_block();
        if !ret_is_rc && self.live_unspilled_temps.is_empty() {
            let ab = self.ensure_shared_abort_blk();
            self.builder.ins().brif(is_err, ab, &[], ok_blk, &[]);
            self.builder.switch_to_block(ok_blk);
            return;
        }
        let abort_blk = self.builder.create_block();
        self.builder.ins().brif(is_err, abort_blk, &[], ok_blk, &[]);
        self.builder.switch_to_block(abort_blk);
        if ret_is_rc {
            self.call_1_void(self.env.rt.rc_dec, ret);
        }
        self.emit_drop_live_unspilled_temps();
        let ab = self.ensure_shared_abort_blk();
        self.builder.ins().jump(ab, &[]);
        self.builder.switch_to_block(ok_blk);
    }
}

/// Entry point: compile any `MirFunction` directly to Cranelift IR (`0` AST fallback).
pub(super) fn compile_fn_from_mir(
    f: &FnDecl,
    mfn: &MirFunction,
    func: &mut cranelift_codegen::ir::Function,
    fb_ctx: &mut FunctionBuilderContext,
    env: &mut MirJitEnv<'_>,
) -> Result<(), String> {
    emit_core::compile_fn_impl(f, mfn, func, fb_ctx, env)
}
