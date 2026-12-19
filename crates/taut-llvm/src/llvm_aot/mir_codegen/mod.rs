//! Single-Source `taut-mir` -> LLVM 22 IR Codegen Backend (`mir_codegen/`).
//!
//! Zero AST (`ExprKind` / `Stmt`) dependencies: compiles 100% of verified `MirFunction`s
//! (sync, lowered stackless async ctor/poll, synthesized `Record__parse`, `@ffi.export`,
//! `@codegen.musttail`, SIMD, flat POD/scalar lists, C-ABI structs/unions, fixed stack arrays,
//! closures, `dyn` interfaces, RAII `ops.Drop`, and DWARF v5 debug info) directly from
//! `taut_mir::MirFunction` + `LayoutTable`.
//!
//! Submodule organization (each <= 1,500 LOC):
//! - `types.rs`                                     : thin LLVM adapter over shared `taut_mir::type_analysis::MirFnTypeTable`
//! - `rc.rs`                                        : thin LLVM adapter over shared `taut_mir::rc_analysis::MirRcPlan`
//! - `emit_core.rs` / `emit_insts.rs`               : prologue/epilogue, allocas, CFG/phi/switch, unary/binary/cast/mem/drop insts
//! - `emit_aggr.rs` / `emit_flat.rs`                : records (heap/C-struct/union), enums, tuples, lists & flat-list/stack-array indexing
//! - `emit_calls.rs` / `emit_cabi.rs`               : direct/inout/musttail/extern-C/syscall/builtin/closure/dyn/async/static/rodata calls
//! - `emit_simd.rs`                                 : native LLVM vector IR (`<4 x float>`, `<8 x float>`, `<4 x double>`, `<16 x i8>`, FMA, reductions)
//! - `opt_abi.rs` / `opt_passes.rs`                 : MIR-only reachability pruning, `__sret`/`__opt_unboxed` ABIs, stack C-structs & zero-CoW RMW

use super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirVal};

pub(super) mod emit_aggr;
pub(super) mod emit_cabi;
pub(super) mod emit_calls;
pub(super) mod emit_core;
pub(super) mod emit_flat;
pub(super) mod emit_insts;
pub(super) mod emit_simd;
pub(crate) mod opt_abi;
pub(super) mod opt_passes;
pub(super) mod opt_proofs;
pub(super) mod rc;
pub(super) mod types;

use opt_passes::MirOptPlan;
use rc::{ConsumeSite, MirRcPlan, SlotOwnership, ValOwnership};
use types::{MirFnTypeTable, MirValKind};

/// Summary statistics for single-source MIR -> LLVM AOT lowering (retained for diagnostics & tests).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MirLlvmLoweringStats {
    pub lowered_from_mir: Vec<String>,
    pub fallback_to_ast: Vec<String>,
}

/// Module-wide read-only metadata + per-compilation-unit mutable interners passed to `MirFnEmitter`.
pub(super) struct MirCodegenEnv<'a> {
    pub(super) alias_bases: &'a BTreeMap<String, TypeExpr>,
    pub(super) records: &'a BTreeMap<String, LlvmRecordLayout>,
    pub(super) record_names: &'a BTreeSet<String>,
    pub(super) enum_names: &'a BTreeSet<String>,
    pub(super) field_to_idx: &'a BTreeMap<String, usize>,
    pub(super) enum_tags: &'a BTreeMap<String, i64>,
    pub(super) enum_variants: &'a BTreeMap<String, LlvmEnumVariantLayout>,
    pub(super) fn_metas: &'a BTreeMap<String, LlvmFnMeta>,
    pub(super) pure_scalar_fns: &'a BTreeSet<String>,
    pub(super) syscall_map: &'a BTreeMap<String, &'static str>,
    pub(super) layout_engine: &'a LayoutEngine,
    pub(super) extern_fns: &'a BTreeMap<String, ExternFnDecl>,
    pub(super) static_globals: &'a BTreeMap<String, (String, TypeExpr, StaticStorage, i64)>,
    pub(super) rodata_arrays: &'a BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
    pub(super) dyn_interfaces: &'a BTreeMap<String, DynInterfaceLayout>,
    pub(super) vtable_ifaces: &'a BTreeMap<String, String>,
    pub(super) sret_pod_fns: &'a BTreeMap<String, LlvmRecordLayout>,
    pub(super) opt_unboxed_fns: &'a BTreeSet<String>,
    pub(super) opt_unboxed_methods: &'a BTreeMap<String, opt_abi::OptUnboxedMethodKind>,
    pub(super) drop_tags: &'a BTreeSet<i64>,
    pub(super) drop_enum_types: &'a BTreeSet<String>,
    pub(super) stack_promotable_vars: Option<&'a BTreeSet<String>>,
    pub(super) has_drops: bool,
    pub(super) source_files: &'a [String],
    pub(super) c_abi_arch: CAbiArch,
    pub(super) cross_unit_linkage: bool,
    pub(super) lib_export_mode: bool,
    pub(super) string_prefix: String,
    pub(super) enable_trace: bool,
    pub(super) no_runtime: bool,
    pub(super) target_cpu_attr: bool,
    pub(super) target_is_macho: bool,
    pub(super) checked_overflow: bool,
    // Per-unit mutable global pools
    pub(super) string_globals: &'a mut Vec<(String, String)>,
    pub(super) string_intern: &'a mut BTreeMap<String, String>,
    pub(super) unit_enum_tags: &'a mut BTreeSet<i64>,
    pub(super) rcmask_globals: &'a mut Vec<(String, Vec<u64>)>,
    pub(super) const_obj_globals: &'a mut Vec<(String, i64, i64, i64, Vec<u8>)>,
    pub(super) debug_sp_id: Option<u32>,
    pub(super) dbg_locs: &'a mut Vec<(u32, u32, u32, u32)>,
    pub(super) next_md_id: &'a mut u32,
}

impl<'a> MirCodegenEnv<'a> {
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

    pub(super) fn intern_const_obj_global(
        &mut self,
        tag: i64,
        len: i64,
        cap: i64,
        bytes: Vec<u8>,
    ) -> String {
        for (existing_name, etag, elen, ecap, ebytes) in self.const_obj_globals.iter() {
            if *etag == tag && *elen == len && *ecap == cap && *ebytes == bytes {
                return existing_name.clone();
            }
        }
        let name = format!(".cobj.{}.{}", self.string_prefix, self.const_obj_globals.len());
        self.const_obj_globals
            .push((name.clone(), tag, len, cap, bytes));
        name
    }

    /// Interns a zero-header raw `.rodata` byte array (`c"..."` / `b"..."`, D-55).
    /// Sentinel `tag == -99` instructs `ir_module.rs` to emit `[N x i8]`.
    pub(super) fn intern_cstr_global(&mut self, bytes: &[u8]) -> String {
        self.intern_const_obj_global(-99, bytes.len() as i64, 0, bytes.to_vec())
    }

    pub(super) fn dbg_suffix_for_line(&mut self, line: u32) -> String {
        if let Some(sp_id) = self.debug_sp_id {
            let eff_line = line.max(1);
            let loc_id = *self.next_md_id;
            *self.next_md_id += 1;
            self.dbg_locs.push((loc_id, eff_line, 1, sp_id));
            format!(", !dbg !{}", loc_id)
        } else {
            String::new()
        }
    }

    pub(super) fn source_file_for_span(&self, span: Span) -> String {
        self.source_files
            .get(span.file_id as usize)
            .cloned()
            .unwrap_or_else(|| "<input>".to_string())
    }
}

/// Per-function single-source MIR -> LLVM 22 IR emitter.
struct MirFnEmitter<'a, 'b, 'e> {
    f: &'a FnDecl,
    mfn: &'a MirFunction,
    env: &'e mut MirCodegenEnv<'b>,
    types: MirFnTypeTable,
    opt: MirOptPlan,
    rc: MirRcPlan,
    proofs: opt_proofs::ProofOptPlan,
    /// Per-function LLVM metadata definitions (`!N = !{...}`) emitted right after `}`.
    fn_md_defs: Vec<String>,
    /// Deduplication cache for `!range` metadata tuples within this function.
    range_md_cache: BTreeMap<String, u32>,
    /// Cached `!llvm.loop` root metadata ID for `vectorize.enable` loops in this function.
    vec_loop_md_id: Option<u32>,
    reachable: Vec<usize>,
    block_pred_counts: BTreeMap<u32, usize>,
    skipped_switch_blocks: BTreeSet<u32>,
    local_slots: BTreeMap<String, String>,
    /// Stack-backed fixed-size `[T; N]` local slots: `name -> (alloca_ptr, elem_ir, alen, stride, hdr_words)`.
    stack_array_slots: BTreeMap<String, (String, &'static str, usize, usize, usize)>,
    /// Stack-promoted `@ffi.repr(C)` / `@ffi.packed` locals: `name -> (alloca_ptr, record_name, size, align)`.
    stack_cstruct_slots: BTreeMap<String, (String, String, usize, usize)>,
    /// Stack-promoted non-escaping POD `sret` locals: `name -> (alloca_ptr, nfields)`.
    stack_pod_sret_slots: BTreeMap<String, (String, usize)>,
    /// Unboxed `Option[Scalar]` call registers: `call_dst -> (tag_i1_reg, pay_i64_reg)`.
    unboxed_opt_regs: BTreeMap<MirVal, (String, String)>,
    /// Fused flat-POD `LoadIndex` element byte pointers: `load_idx_dst -> elem_ptr`.
    fused_pod_load_ptrs: BTreeMap<MirVal, String>,
    /// Loop-level `(len, cap)` register cache slots: `list_local -> (len_slot, cap_slot, layout)`.
    loop_pod_cache_slots: BTreeMap<String, (String, String, FlatPodLayout)>,
    /// Synthetic entry-block owned RC slots for cross-block `FreshOwned` SSA values.
    spilled_slots: BTreeMap<MirVal, String>,
    /// Mapping from `MirVal` to its LLVM register or constant literal (`"42"`, `"%mv_3"`, etc.).
    val_regs: BTreeMap<MirVal, String>,
    /// Direct LLVM vector SSA registers (`<4 x float>`, etc.) for unboxed SIMD def-use chains.
    simd_vec_regs: BTreeMap<MirVal, (String, &'static str)>,
    /// Cached `(const_text_val)` for `ConstText` MIR values (needed by `__make_closure`, `__box_dyn`, `raw_asm`, `__mir_c_fn_ptr`).
    const_texts: BTreeMap<MirVal, String>,
    /// Pre-interned string global names for `ConstText` / `ConstCStr` MIR values.
    const_text_globals: BTreeMap<MirVal, String>,
    /// SSA values produced by `__taut_async_slot_get` (initial reload of `%frame`-owned slots in `poll_fn`).
    async_slot_get_vals: BTreeSet<MirVal>,
    entry_allocas: String,
    code: String,
    tmp: usize,
    lbl: usize,
    slot_id: usize,
    cur_lbl: String,
    active_arena_mark: Option<String>,
    no_cow_active: bool,
    trace_active: bool,
    cur_fn_musttail: bool,
    cur_fn_preemptible: bool,
    fn_returns_rc: bool,
    is_async_poll: bool,
    sret_out: Option<(String, LlvmRecordLayout)>,
    opt_unboxed_ret: bool,
    /// When a function has `> 1` `Return` sites and non-empty exit cleanup, emit a single shared
    /// `%__mir_ret_epilogue:` block instead of inlining `O(returns * slots)` drops at every `ret`
    /// (prevents quadratic IR bloat & `-O0` FastISel stack-frame overflow on `?`-heavy parsers!).
    use_shared_ret_epilogue: bool,
    ret_phi_edges: Vec<(String, String)>,
}

impl<'a, 'b, 'e> MirFnEmitter<'a, 'b, 'e> {
    pub(super) fn fresh_tmp(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }

    pub(super) fn fresh_lbl(&mut self, prefix: &str) -> String {
        self.lbl += 1;
        format!("{}_{}", prefix, self.lbl)
    }

    /// Interns a per-function LLVM metadata node (`!N = <md_expr>`) and returns its ID.
    pub(super) fn intern_range_md_expr(&mut self, md_expr: String) -> u32 {
        if let Some(&id) = self.range_md_cache.get(&md_expr) {
            return id;
        }
        let id = *self.env.next_md_id;
        *self.env.next_md_id += 1;
        self.fn_md_defs.push(format!("!{} = {}\n", id, md_expr));
        self.range_md_cache.insert(md_expr, id);
        id
    }

    /// Interns a single closed signed `[lo, hi]` LLVM `!range` metadata node (skipping full/empty).
    pub(super) fn intern_range_md(&mut self, lo: i64, hi: i64) -> Option<u32> {
        let md_expr = opt_proofs::format_single_range_md(lo, hi)?;
        Some(self.intern_range_md_expr(md_expr))
    }

    /// Interns the canonical `!llvm.loop` vectorization hint metadata node for this function.
    pub(super) fn intern_vec_loop_md(&mut self) -> u32 {
        if let Some(id) = self.vec_loop_md_id {
            return id;
        }
        let loop_id = *self.env.next_md_id;
        let vec_id = loop_id + 1;
        *self.env.next_md_id += 2;
        self.fn_md_defs
            .push(format!("!{} = distinct !{{!{}, !{}}}\n", loop_id, loop_id, vec_id));
        self.fn_md_defs.push(format!(
            "!{} = !{{!\"llvm.loop.vectorize.enable\", i1 true}}\n",
            vec_id
        ));
        self.vec_loop_md_id = Some(loop_id);
        loop_id
    }

    /// Emits `call void @llvm.assume(i1 ...)` encoding the verified closed signed range `[lo, hi]`.
    pub(super) fn emit_range_assume(&mut self, val_reg: &str, lo: i64, hi: i64) {
        if lo > hi || (lo == i64::MIN && hi == i64::MAX) {
            return;
        }
        let has_lo = lo > i64::MIN;
        let has_hi = hi < i64::MAX;
        match (has_lo, has_hi) {
            (true, true) if lo == hi => {
                let c = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp eq i64 {}, {}\n  call void @llvm.assume(i1 {})\n",
                    c, val_reg, lo, c
                ));
            }
            (true, true) => {
                let c_lo = self.fresh_tmp();
                let c_hi = self.fresh_tmp();
                let both = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp sge i64 {}, {}\n  {} = icmp sle i64 {}, {}\n  {} = and i1 {}, {}\n  call void @llvm.assume(i1 {})\n",
                    c_lo, val_reg, lo, c_hi, val_reg, hi, both, c_lo, c_hi, both
                ));
            }
            (true, false) => {
                let c = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp sge i64 {}, {}\n  call void @llvm.assume(i1 {})\n",
                    c, val_reg, lo, c
                ));
            }
            (false, true) => {
                let c = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp sle i64 {}, {}\n  call void @llvm.assume(i1 {})\n",
                    c, val_reg, hi, c
                ));
            }
            (false, false) => {}
        }
    }

    #[inline]
    pub(super) fn val_reg(&self, v: MirVal) -> String {
        self.val_regs
            .get(&v)
            .cloned()
            .unwrap_or_else(|| format!("%mv_{}", v.0))
    }

    #[inline]
    fn val_line(&self, v: MirVal) -> usize {
        self.mfn
            .val_lines
            .get(&v)
            .copied()
            .map(|l| l as usize)
            .filter(|&l| l > 0)
            .unwrap_or(self.f.span.line)
    }

    /// Emits a zero-alloc raw C-string pointer (`ptrtoint(gep @str, 40)`).
    pub(super) fn emit_cstr_ptr_i64(&mut self, s: &str) -> String {
        let g = self.env.intern_string_global(s);
        let p = self.fresh_tmp();
        let i = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds i8, ptr @{}, i64 40\n  {} = ptrtoint ptr {} to i64\n",
            p, g, i, p
        ));
        i
    }

    /// Emits a unit enum singleton (`@.unit_enum.<tag>`, or heap alloc if `tag` has `ops.Drop`).
    pub(super) fn emit_unit_enum_const(&mut self, tag: i64) -> String {
        if self.env.drop_tags.contains(&tag) {
            let o = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @taut_rc_alloc(i64 {}, i64 0)\n",
                o, tag
            ));
            return o;
        }
        self.env.unit_enum_tags.insert(tag);
        let o = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = ptrtoint ptr @.unit_enum.{} to i64\n",
            o, tag
        ));
        o
    }

    /// Allocates a heap C-struct / fixed-array backing buffer (`taut_cstruct_alloc[_aligned]`).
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

    /// Copies `total_bytes` from `src_ptr` to `dst_ptr`, respecting `DEF-77` (`no_runtime` inline
    /// byte loop for >16B so LLVM never emits an external `@memcpy` libcall on bare-metal).
    pub(super) fn emit_memcpy_bytes(&mut self, dst_ptr: &str, src_ptr: &str, total_bytes: usize) {
        if total_bytes == 0 {
            return;
        }
        if self.env.no_runtime && total_bytes > 16 {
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
            self.cur_lbl = end;
            return;
        }
        let mc = self.env.c_abi_arch.memcpy_intrinsic();
        let sz_ty = self.env.c_abi_arch.size_t_ty();
        self.code.push_str(&format!(
            "  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
            mc, dst_ptr, src_ptr, sz_ty, total_bytes
        ));
    }

    /// Acquires an OWNED (+1) handle for `v` at `site` under the Perceus `MirRcPlan`:
    /// - `NonRc` / `Immortal`: returns `val_reg(v)` directly (0 RC traffic).
    /// - `FreshOwned` at a planned `move_sites` entry: moves `val_reg(v)` directly (0 `rc_inc`).
    /// - `Borrowed` at a planned `slot_move_outs` entry: zeroes the source slot so `v` enters with `rc == 1` (0 COW, 0 `rc_inc`).
    /// - Otherwise (borrowed or non-final use of `FreshOwned` / spilled slot): emits `@__tn_rc_inc`.
    ///
    /// If `v` is a stack-backed fixed-size `[T; N]` (`rc == -2`), materializes into a fresh heap
    /// `taut_cstruct_alloc` when escaping into a heap container / return!
    fn emit_acquire_owned(&mut self, v: MirVal, site: ConsumeSite) -> String {
        if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&v).cloned() {
            let raw = self.val_reg(v);
            let (_, total_bytes, align, _) =
                types::stack_array_layout(&meta, self.env.records, self.env.layout_engine);
            return self.emit_materialize_if_stack_cstruct(&raw, total_bytes, align);
        }
        let own = self
            .rc
            .val_ownership
            .get(&v)
            .copied()
            .unwrap_or(ValOwnership::NonRc);
        let reg = self.val_reg(v);
        match own {
            ValOwnership::NonRc | ValOwnership::Immortal => reg,
            ValOwnership::FreshOwned => {
                if self.rc.move_sites.contains(&(site, v)) {
                    reg
                } else {
                    let inc = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = call i64 @__tn_rc_inc(i64 {})\n", inc, reg));
                    inc
                }
            }
            ValOwnership::Borrowed => {
                if let Some(slot_name) = self.rc.slot_move_outs.get(&(site, v)).cloned() {
                    // Zero the owning slot right at consumption so the handle transfers with rc == 1!
                    self.emit_zero_slot_cell(&slot_name);
                    reg
                } else {
                    let inc = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = call i64 @__tn_rc_inc(i64 {})\n", inc, reg));
                    inc
                }
            }
        }
    }

    /// Zeroes an owned local slot (or `inout` caller cell) without decrementing its prior value
    /// (used after a proven move-out transfer).
    pub(super) fn emit_zero_slot_cell(&mut self, slot_name: &str) {
        let Some(slot_ptr) = self.local_slots.get(slot_name).cloned() else {
            return;
        };
        match self.rc.slot_ownership.get(slot_name).copied() {
            Some(SlotOwnership::InoutParam { .. }) => {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 0, ptr {}, align 8, !tbaa !14\n",
                    ai, slot_ptr, ap, ai, ap
                ));
            }
            _ => {
                self.code
                    .push_str(&format!("  store i64 0, ptr {}\n", slot_ptr));
            }
        }
    }

    /// Releases an owned RC slot cleanly via `load -> store 0 -> @__tn_rc_dec` (satisfies `rc_verify.rs`
    /// `slot_is_zero` invariant so subsequent exit-cleanup paths never trigger false double-dec).
    pub(super) fn emit_drop_owned_slot_ptr(&mut self, slot_ptr: &str) {
        let old = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = load i64, ptr {}\n  store i64 0, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
            old, slot_ptr, slot_ptr, old
        ));
    }

    /// Releases a named owned RC local slot (no-op for `Scalar` / `BorrowedParamRc` / `InoutParam` / `AsyncFrameVar`).
    pub(super) fn emit_drop_local_by_name(&mut self, name: &str) {
        if !self
            .rc
            .slot_ownership
            .get(name)
            .is_some_and(|o| o.drops_on_scope_exit())
        {
            return;
        }
        if let Some(slot_ptr) = self.local_slots.get(name).cloned() {
            self.emit_drop_owned_slot_ptr(&slot_ptr);
        }
    }

    /// Stores an OWNED (+1) RC value into an owned local slot (or `inout` caller cell) and frees
    /// the overwritten prior value (`load old -> store new -> @__tn_rc_dec(old)`).
    /// Ordering `store new` BEFORE `rc_dec(old)` guarantees self-reassignment (`x = x`) and
    /// `rc_verify.rs` slot-refresh invariants are always sound!
    pub(super) fn emit_store_rc_into_slot(&mut self, name: &str, new_owned_reg: &str) {
        let Some(slot_ptr) = self.local_slots.get(name).cloned() else {
            return;
        };
        match self.rc.slot_ownership.get(name).copied() {
            Some(SlotOwnership::InoutParam { is_rc: true }) => {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                let old = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !14\n  store i64 {}, ptr {}, align 8, !tbaa !14\n  call void @__tn_rc_dec(i64 {})\n",
                    ai, slot_ptr, ap, ai, old, ap, new_owned_reg, ap, old
                ));
            }
            Some(SlotOwnership::InoutParam { is_rc: false }) => {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                    ai, slot_ptr, ap, ai, new_owned_reg, ap
                ));
            }
            Some(SlotOwnership::OwnedRc { .. }) => {
                let old = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  store i64 {}, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                    old, slot_ptr, new_owned_reg, slot_ptr, old
                ));
            }
            _ => {
                self.code.push_str(&format!(
                    "  store i64 {}, ptr {}\n",
                    new_owned_reg, slot_ptr
                ));
            }
        }
    }

    /// Materializes a stack-backed (`rc < 0`) `[T; N]` / C-struct into a fresh heap `taut_cstruct_alloc`
    /// when escaping a function return or heap container; otherwise increments RC.
    pub(super) fn emit_materialize_if_stack_cstruct(
        &mut self,
        obj_val: &str,
        total_bytes: usize,
        align: usize,
    ) -> String {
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
        self.code.push_str(&format!(
            "  br label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8\n  {} = icmp slt i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
            chk_lbl, chk_lbl, p, obj_val, rc, p, is_stk, rc, is_stk, stk_lbl, heap_lbl, stk_lbl
        ));
        self.cur_lbl = stk_lbl.clone();
        let fresh = self.emit_cstruct_alloc(total_bytes, align);
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
            dst_i, fresh, dst_p, dst_i, src_i, obj_val, src_p, src_i
        ));
        self.emit_memcpy_bytes(&dst_p, &src_p, total_bytes);
        let stk_end_lbl = self.cur_lbl.clone();
        self.code.push_str(&format!(
            "  br label %{}\n{}:\n  {} = call i64 @__tn_rc_inc(i64 {})\n  br label %{}\n{}:\n  {} = phi i64 [ {}, %{} ], [ {}, %{} ]\n",
            done_lbl,
            heap_lbl, inc, obj_val, done_lbl,
            done_lbl, res, fresh, stk_end_lbl, inc, heap_lbl
        ));
        self.cur_lbl = done_lbl;
        res
    }

    /// Emits function-exit cleanup for all remaining owned slots, arena/no_cow/trace frames.
    pub(super) fn emit_exit_cleanup(&mut self) {
        let slots = self.rc.exit_drop_slots.clone();
        for sname in &slots {
            if let Some(sptr) = self.local_slots.get(sname).cloned() {
                self.emit_drop_owned_slot_ptr(&sptr);
            }
        }
        if let Some(mark) = self.active_arena_mark.clone() {
            self.code
                .push_str(&format!("  call void @taut_arena_exit(i64 {})\n", mark));
        }
        if self.no_cow_active {
            self.code.push_str("  call void @taut_no_cow_exit()\n");
        }
        if self.trace_active {
            self.code.push_str("  call void @taut_trace_pop()\n");
        }
    }

    /// Spills a newly defined `FreshOwned` SSA value into its synthetic owned slot if it crosses
    /// basic-block boundaries (releasing any prior loop-iteration value first!).
    pub(super) fn maybe_spill_fresh_owned(&mut self, dst: MirVal) {
        if let Some(sptr) = self.spilled_slots.get(&dst).cloned() {
            let r = self.val_reg(dst);
            let old = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}\n  store i64 {}, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                old, sptr, r, sptr, old
            ));
        }
    }

    /// Emits `FreshOwned` single-block temp drops scheduled immediately after `inst_idx`.
    pub(super) fn emit_drops_after_inst(&mut self, bb_id: u32, inst_idx: usize) {
        if let Some(drops) = self.rc.drops_after_inst.get(&(bb_id, inst_idx)).cloned() {
            for dv in drops {
                let dr = self.val_reg(dv);
                self.code
                    .push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", dr));
            }
        }
    }
}

/// Primary single-source entrypoint: emits a complete LLVM 22 IR function definition from `mfn`.
pub(super) fn emit_fn_from_mir(
    f: &FnDecl,
    mfn: &MirFunction,
    is_user_pub_method: bool,
    env: &mut MirCodegenEnv<'_>,
) -> Result<String, String> {
    emit_core::emit_fn_impl(f, mfn, is_user_pub_method, None, false, env)
}

/// Emits a zero-alloc `__sret` specialized entry for a small POD/fresh-unique record-returning fn.
pub(super) fn emit_sret_pod_fn_from_mir(
    f: &FnDecl,
    mfn: &MirFunction,
    sret_lay: &LlvmRecordLayout,
    env: &mut MirCodegenEnv<'_>,
) -> Result<String, String> {
    emit_core::emit_fn_impl(f, mfn, false, Some(sret_lay.clone()), false, env)
}

/// Emits a zero-alloc `{ i1, i64 }` `__opt_unboxed` specialized entry for an `Option[Scalar]`-returning fn.
pub(super) fn emit_opt_unboxed_fn_from_mir(
    f: &FnDecl,
    mfn: &MirFunction,
    env: &mut MirCodegenEnv<'_>,
) -> Result<String, String> {
    emit_core::emit_fn_impl(f, mfn, false, None, true, env)
}

#[cfg(test)]
mod tests {
    use super::super::*;

    /// DEF-113 regression test: merging a fresh `Some(cap=1 payload)` branch with a borrowed
    /// `Option` branch (or `None`) across `if` / `match` phi edges MUST transfer uniformly owned
    /// handles into SSA block parameters — zero Perceus double-free, zero leaks (`live=0`), and
    /// zero static `rc_verify` diagnostics.
    #[test]
    fn def113_option_some_cap1_phi_merge_zero_double_free_and_zero_leaks() {
        let src = r#"
record RouteMatch {
    handler_id Int
    params List[Text]
}

fn find_match(flag Bool, cached Option[RouteMatch], tag Text) Option[RouteMatch] {
    if flag {
        let mut_p = [tag ++ "_param"]
        Some(RouteMatch { handler_id = 42, params = mut_p })
    } else {
        cached
    }
}

fn pick_via_match(mode Int, fallback Option[RouteMatch]) Option[RouteMatch] {
    let picked = match mode {
        0 => Some(RouteMatch { handler_id = 10, params = ["a" ++ "_0"] })
        1 => fallback
        _ => None
    }
    picked
}

pub fn main() Int {
    let cached = Some(RouteMatch { handler_id = 7, params = ["seed" ++ "_1"] })
    var sum = 0
    var i = 0
    while i < 8 {
        let m1 = find_match(i % 2 == 0, cached, "k" ++ i.to_text())
        match m1 {
            Some(rm) => { sum += rm.handler_id + rm.params.len() }
            None => {}
        }
        let m2 = pick_via_match(i % 3, cached)
        match m2 {
            Some(rm) => { sum += rm.handler_id }
            None => {}
        }
        i += 1
    }
    sum
}
"#;
        let prog = taut_syntax::parse(src).expect("parse DEF-113 repro");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions::default();
        opts.opt_level = "O2".to_string();
        let (ir, stats) = emit_llvm_ir_with_mir_stats(&prog, &opts)
            .expect("emit single-source MIR LLVM IR for DEF-113");
        assert!(
            stats.fallback_to_ast.is_empty(),
            "100% MIR-only LLVM backend must have zero AST fallbacks, got {:?}",
            stats.fallback_to_ast
        );
        crate::rc_verify::verify_emitted_llvm_rc_balance(&ir)
            .expect("DEF-113 IR must pass static rc_verify balance check");
        crate::tbaa_verify::verify_emitted_llvm_tbaa_soundness(&ir)
            .expect("DEF-113 IR must pass static tbaa_verify soundness check");

        let tmp = std::env::temp_dir().join(format!(
            "taut_def113_reg_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let _ = std::fs::create_dir_all(&tmp);
        let bin = tmp.join("def113_bin");
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
            .expect("compile & run DEF-113 binary with zero leaks");
        let _ = std::fs::remove_dir_all(&tmp);
        assert!(
            out.status.success(),
            "DEF-113 binary failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        // 4*(42+1) + 4*(7+1) + 3*10 + 3*7 = 172 + 32 + 30 + 21 = 255
        assert!(
            stdout.contains("main() => 255"),
            "unexpected DEF-113 result: {}",
            stdout
        );
        assert!(
            stdout.contains("live_objects=0"),
            "DEF-113 leaked objects: {}",
            stdout
        );
    }

    #[test]
    fn mir_llvm_single_source_lowers_for_mutate_inout_and_scalar_enums() {
        let src = r#"
pub record Pair {
    a Int
    b Int
}

pub fn add_inout(inout acc Int, delta Int) Int {
    acc = acc + delta
    acc
}

pub fn add_twice_nested_inout(inout acc Int, delta Int) Int {
    discard add_inout(acc, delta)
    add_inout(acc, delta)
}

pub fn sum_for_range(n Int) Int {
    var total = 0
    for i in 1..=n {
        total = total + i
    }
    total
}

pub fn mutate_pair_sum(x Int, y Int) Int {
    var p = Pair { a = x, b = y }
    p.a = p.a + 3
    p.b = p.b * 2
    p.a + p.b
}

pub fn scalar_option_result_sum(flag Bool, v Int) Int {
    let opt Option[Int] = if flag { Some(v) } else { None }
    let res Result[Int, Int] = if v > 0 { Ok(v + 1) } else { Err(-1) }
    let a = match opt {
        Some(x) => x
        None => 0
    }
    let b = match res {
        Ok(y) => y
        Err(e) => e
    }
    a + b
}

pub fn float_list_dot_scale(scale Float) Int {
    var xs List[Float] = [1.5, 2.5, 4.0]
    xs[1] = xs[1] * scale
    let total = xs[0] + xs[1] + xs[2]
    if total > 10.4 && total < 10.6 { 11 } else { 0 }
}

pub fn main() Int {
    var acc = 10
    let r1 = add_twice_nested_inout(acc, 5)
    let r2 = sum_for_range(5)
    let r3 = mutate_pair_sum(4, 6)
    let r4 = scalar_option_result_sum(true, 7)
    let r5 = float_list_dot_scale(2.0)
    acc + r1 + r2 + r3 + r4 + r5
}
"#;
        let prog = taut_syntax::parse(src).expect("parse mir_codegen expanded program");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let (ir, stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
        for fn_name in [
            "add_inout",
            "add_twice_nested_inout",
            "sum_for_range",
            "mutate_pair_sum",
            "scalar_option_result_sum",
            "float_list_dot_scale",
            "main",
        ] {
            assert!(
                stats.lowered_from_mir.iter().any(|s| s == fn_name),
                "expected `{}` in lowered_from_mir, stats={:?}",
                fn_name,
                stats
            );
            let marker = "; lowered from single-source taut-mir\ndefine";
            let fn_sig = format!("@taut_fn_{}(", fn_name);
            let pos = ir.find(&fn_sig).unwrap_or_else(|| {
                panic!("missing LLVM fn `{}` in IR", fn_name);
            });
            let prefix = &ir[pos.saturating_sub(96)..pos];
            assert!(
                prefix.contains(marker),
                "expected `{}` to lower via single-source taut-mir, got prefix:\n{}",
                fn_name,
                prefix
            );
        }

        if has_clang() {
            let bin = std::env::temp_dir().join(format!(
                "taut_mir_lower_expanded_{}",
                std::process::id()
            ));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
                .expect("AOT compile & run expanded MIR-lowered program");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success() && stdout.contains("main() => 100"),
                "unexpected AOT output: status={:?}\nstdout={}\nstderr={}",
                out.status,
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn mir_llvm_single_source_covers_narrow_ints_text_push_defer_and_zero_leaks() {
        let src = r#"
pub enum Dir {
    North
    South
    East
    West
}

pub fn dir_score(d Int) Int {
    let dir = if d == 0 { Dir.North } else if d == 1 { Dir.South } else if d == 2 { Dir.East } else { Dir.West }
    match dir {
        Dir.North => 10
        Dir.South => 20
        Dir.East => 30
        Dir.West => 40
    }
}

pub fn narrow_arith(a Int32, b UInt16) Int {
    let s Int32 = a + (5.as(Int32))
    let u UInt16 = b + (3.as(UInt16))
    (s.as!(Int)) + (u.as!(Int))
}

pub fn list_push_loop(n Int) Int {
    var xs List[Int] = [1, 2]
    var i = 0
    while i < n {
        xs.push(i + 10)
        i = i + 1
    }
    var sum = 0
    var j = 0
    while j < len(xs) {
        sum = sum + xs[j]
        j = j + 1
    }
    sum
}

pub fn greet_tag(a Text, b Text) Text {
    let joined = a ++ "-" ++ b
    joined
}

pub fn defer_counter(inout acc Int) Int {
    defer {
        acc = acc + 7
    }
    acc = acc + 3
    acc
}

pub fn main() Int {
    let d = dir_score(2)
    let n = narrow_arith(10.as(Int32), 4.as(UInt16))
    let l = list_push_loop(3)
    let g = greet_tag("hi", "taut")
    let g_ok = if g == "hi-taut" && len(g) == 7 { 100 } else { 0 }
    var c = 0
    let before_defer = defer_counter(c)
    // d=30, n=22, l=1+2+10+11+12=36, g_ok=100, before_defer=3, c=10 => 201
    d + n + l + g_ok + before_defer + c
}
"#;
        let prog = taut_syntax::parse(src).expect("parse mir_codegen wave2 program");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let (_ir, stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
        for fn_name in [
            "dir_score",
            "narrow_arith",
            "list_push_loop",
            "greet_tag",
            "defer_counter",
            "main",
        ] {
            assert!(
                stats.lowered_from_mir.iter().any(|s| s == fn_name),
                "expected `{}` to compile via single-source taut-mir -> LLVM, stats={:?}",
                fn_name,
                stats
            );
        }

        if has_clang() {
            let bin = std::env::temp_dir().join(format!(
                "taut_mir_lower_wave2_{}",
                std::process::id()
            ));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
                .expect("AOT compile & run wave2 MIR-lowered program");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 201")
                    && stdout.contains("live_objects=0"),
                "unexpected wave2 AOT output: status={:?}\nstdout={}\nstderr={}",
                out.status,
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn mir_llvm_float16_and_bfloat16_arith_cmp_neg_and_casts_zero_leaks() {
        let src = r#"
pub fn f16_ops() Int {
    let xs List[Float16] = [1.5.as!(Float16), 6.5.as!(Float16), 2.0.as!(Float16)]
    let s Float16 = xs[0] + xs[1]
    let neg Float16 = -xs[2]
    let prod Float16 = (s + neg) * (3.0.as!(Float16))
    let cmp_ok = if xs[0] < xs[1] && s == (8.0.as!(Float16)) { 1 } else { 0 }
    let as_f32 Float32 = s.as!(Float32)
    let as_f64 Float = prod.as(Float)
    (as_f32.as!(Int)) + (as_f64.as!(Int)) + (s.as!(Int)) + cmp_ok
}

pub fn bf16_ops() Int {
    let ys List[BFloat16] = [2.0.as!(BFloat16), 10.0.as!(BFloat16)]
    let sum BFloat16 = ys[0] + ys[1]
    let neg BFloat16 = -ys[0]
    let f32v Float32 = (sum + neg).as!(Float32)
    (f32v.as!(Int)) + (sum.as!(Int))
}

pub fn main() Int {
    // f16_ops: 8 + 18 + 8 + 1 = 35; bf16_ops: 10 + 12 = 22 => 57
    f16_ops() + bf16_ops()
}
"#;
        let prog = taut_syntax::parse(src).expect("parse f16/bf16 test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        if has_clang() {
            let bin = std::env::temp_dir().join(format!(
                "taut_mir_f16_bf16_{}",
                std::process::id()
            ));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
                .expect("AOT compile & run f16/bf16 test");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 57")
                    && stdout.contains("live_objects=0"),
                "unexpected f16/bf16 AOT output: status={:?}\nstdout={}\nstderr={}",
                out.status,
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn mir_llvm_loop_body_raii_drop_timing_before_exit_zero_leaks() {
        let src = r#"
@static_global
var DROPS Int = 0

pub record Token {
    id Int
}

trait Drop {
    fn drop(inout self)
}

impl Drop for Token {
    pub fn drop(inout self) {
        unsafe { DROPS = DROPS + 1 }
    }
}

fn wrap_ok(n Int) Result[Int, Int] {
    Ok(n + 1)
}

pub fn main() Int {
    var i = 0
    while i < 25 {
        let a = Token { id = i }
        let b = Token { id = a.id + 100 }
        let v = match wrap_ok(b.id) {
            Ok(x) => x
            Err(_) => { return 999 }
        }
        assert v == i + 101
        i += 1
    }
    // Both `a` and `b` MUST have dropped on every iteration BEFORE loop exit (`25 * 2 == 50`),
    // never deferred to function return due to loop-backedge reachability!
    let final_drops = unsafe { DROPS }
    assert final_drops == 50
    final_drops
}
"#;
        let prog = taut_syntax::parse(src).expect("parse loop RAII drop timing test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        if has_clang() {
            let bin = std::env::temp_dir().join(format!(
                "taut_mir_loop_raii_drop_{}",
                std::process::id()
            ));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
                .expect("AOT compile & run loop RAII drop test");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 50")
                    && stdout.contains("live_objects=0"),
                "unexpected loop RAII drop output: status={:?}\nstdout={}\nstderr={}",
                out.status,
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn mir_llvm_record_field_inout_method_zero_cow_clones_and_zero_leaks() {
        let src = r#"
pub record Bucket {
    items List[Int]
}

impl Bucket {
    pub fn push_item(inout self, v Int) {
        self.items = push(self.items, v)
    }

    pub fn pop_item(inout self) Int {
        let n = len(self.items)
        if n == 0 {
            return 0
        }
        let last = self.items[n - 1]
        self.items = list_pop_shrink(self.items)
        last
    }
}

pub record Holder {
    bucket Bucket
}

impl Holder {
    pub fn pop_via_field_inout(inout self) Int {
        self.bucket.pop_item()
    }
}

pub fn main() Int {
    var h = Holder { bucket = Bucket { items = [] } }
    var i = 0
    while i < 50 {
        h.bucket.push_item(i + 1)
        i += 1
    }
    var sum = 0
    while i > 0 {
        sum += h.pop_via_field_inout()
        i -= 1
    }
    // sum(1..=50) = 1275, MUST have 0 cow_clones and 0 live_objects!
    sum
}
"#;
        let prog = taut_syntax::parse(src).expect("parse record field inout zero-cow test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        if has_clang() {
            let bin = std::env::temp_dir().join(format!(
                "taut_mir_field_inout_zero_cow_{}",
                std::process::id()
            ));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
                .expect("AOT compile & run record field inout zero-cow test");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 1275")
                    && stdout.contains("cow_clones=0")
                    && stdout.contains("live_objects=0"),
                "expected 0 cow_clones and 0 live_objects: status={:?}\nstdout={}\nstderr={}",
                out.status,
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn def134_borrowed_projection_of_fresh_owned_and_slot_mutation_retain_zero_leaks() {
        let src = r#"
pub record Summary {
    pred_cnt List[Int32]
    tags List[Text]
}

pub enum BoxedList {
    Empty
    Full(List[Int32])
}

fn make_summary(n Int) Summary {
    var xs List[Int32] = []
    var i = 0
    while i < n {
        xs = push(xs, (i * 3 + 1).as!(Int32))
        i += 1
    }
    var ts List[Text] = []
    ts = push(ts, "alpha-" ++ int_to_text(n))
    ts = push(ts, "beta-" ++ int_to_text(n + 1))
    Summary { pred_cnt = xs, tags = ts }
}

// DEF-134 exact pattern (`kova/ir_utils.taut:443`): return a borrowed field projected directly
// from a `FreshOwned` call result (no intermediate local binding).
fn direct_field_from_temp(n Int) List[Int32] {
    make_summary(n).pred_cnt
}

// Nested borrowed projection (`FieldLoad` -> `LoadIndex`) directly from a `FreshOwned` temp.
fn nested_elem_from_temp(n Int) Text {
    make_summary(n).tags[1]
}

// Cross-block branch returning a borrowed projection from a `FreshOwned` temp on each arm.
fn branch_field_from_temp(flag Bool, n Int) List[Int32] {
    if flag {
        make_summary(n).pred_cnt
    } else {
        make_summary(n + 2).pred_cnt
    }
}

// Cross-block spilled `FreshOwned` enum scrutinee (`__mir_own_*`) with borrowed `EnumFieldLoad`
// projected in one block and read across a nested branch in a successor block.
fn make_boxed(n Int) BoxedList {
    if n <= 0 {
        BoxedList.Empty
    } else {
        BoxedList.Full(make_summary(n).pred_cnt)
    }
}

fn spilled_enum_borrowed_child(n Int, extra Bool) Int {
    match make_boxed(n) {
        BoxedList.Empty => 0
        BoxedList.Full(xs) => {
            var acc = 0
            if extra {
                acc = (xs[0].as!(Int)) + len(xs)
            } else {
                acc = (xs[len(xs) - 1].as!(Int))
            }
            acc
        }
    }
}

// Borrowed projection from a local slot kept live across a mutation of that slot (`retain_on_def`),
// including both straight-line slot mutation + `push` and loop-carried borrow across an inner-loop
// slot overwrite!
fn mutate_summary(inout s Summary) Int32 {
    s = make_summary(2)
    99.as(Int32)
}

fn borrow_across_slot_mutation() Int {
    var b = make_summary(3)
    let mv = mutate_summary(b)
    b.pred_cnt = push(b.pred_cnt, mv)
    let first_tag = b.tags[0]
    var i = 0
    var acc = 0
    while i < 3 {
        acc += len(first_tag)
        b = make_summary(i + 1)
        i += 1
    }
    acc + len(b.pred_cnt)
}

pub fn main() Int {
    var total = 0
    var k = 0
    while k < 16 {
        let a = direct_field_from_temp(4)
        let b = branch_field_from_temp(k % 2 == 0, 3)
        let t = nested_elem_from_temp(4)
        let s = spilled_enum_borrowed_child(4, k % 2 == 0)
        total += (a[3].as!(Int)) + len(b) + len(t) + s
        k += 1
    }
    let m = borrow_across_slot_mutation()
    // Each iter: a[3]=10, len(b)=3 (even) or 5 (odd) -> avg 4, len("beta-5")=6,
    // s = (1+4)=5 (even) or 10 (odd) -> even: 10+3+6+5=24, odd: 10+5+6+10=31 => 8*(24+31) = 440
    // m: b.tags[0]="alpha-2" (len 7), 3*7=21 + len(make_summary(3).pred_cnt)=3 => 24
    // total + m = 464
    total + m
}
"#;
        let prog = taut_syntax::parse(src).expect("parse def134 regression program");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let (ir, _stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
        crate::rc_verify::verify_emitted_llvm_rc_balance(&ir)
            .expect("DEF-134 regression IR must pass static rc_verify");
        if has_clang() {
            let bin = std::env::temp_dir().join(format!(
                "taut_def134_regression_{}",
                std::process::id()
            ));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
                .expect("AOT compile & run DEF-134 regression");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 464")
                    && stdout.contains("live_objects=0"),
                "unexpected DEF-134 AOT output: status={:?}\nstdout={}\nstderr={}",
                out.status,
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn pass_c_rejects_preexisting_borrowed_root_alias_same_block_and_cross_block_trap_guard() {
        // Regression test for Codex P1 finding on Pass C (`find_rmw_move_out_loads`):
        // Two `LoadLocal(r)` instructions before `FieldLoad(t, "xs")` produce distinct borrowed
        // SSA aliases `a` and `t` without incrementing `r`'s RC. If an intervening instruction
        // (either same-block or in a trap-guard successor block before `Call push`) executes
        // `FieldLoad(a, "xs")` and stores it into `saved`, promoting `FieldLoad(t, "xs")` to
        // `@taut_rc_take_slot` would zero `r.xs` before `FieldLoad(a, "xs")` reads it — exposing
        // a NULL hole and silently corrupting `saved`!
        let run_case = |label: &str, use_wrapping: bool, inject_alias_read: bool| {
            let cast_expr = if use_wrapping {
                "wrapping { v.as(Int32) }"
            } else {
                "v.as!(Int32)"
            };
            let src = format!(
                r#"
pub record Buf32 {{
    xs List[Int32]
}}

pub fn push_and_save(inout r Buf32, v Int) Int {{
    var saved List[Int32] = []
    r.xs = push(r.xs, {cast_expr})
    let s_sum = if len(saved) >= 2 {{ (saved[0].as!(Int)) + (saved[1].as!(Int)) }} else {{ 0 }}
    (len(saved) * 1000) + (len(r.xs) * 100) + s_sum + (r.xs[len(r.xs) - 1].as!(Int))
}}

pub fn main() Int {{
    var b = Buf32 {{ xs = [] }}
    b.xs = push(b.xs, 10.as(Int32))
    b.xs = push(b.xs, 20.as(Int32))
    let res = push_and_save(b, 42)
    res * 10 + len(b.xs)
}}
"#
            );
            let prog = taut_syntax::parse(&src).expect("parse pass-c alias regression");
            let rep = taut_verify::check_program(&prog);
            assert!(rep.ok, "{label}: verify failed: {:?}", rep.diagnostics);

            let label_owned = label.to_string();
            let _guard = if inject_alias_read {
                Some(super::super::ir_module::install_test_mir_mutator(
                    move |mir: &mut taut_mir::MirProgram| {
                        let mfn = mir
                            .functions
                            .iter_mut()
                            .find(|f| f.name == "push_and_save")
                            .expect("find push_and_save MIR fn");
                        let mut next_id = mfn
                            .val_types
                            .keys()
                            .map(|v| v.0)
                            .max()
                            .unwrap_or(0)
                            + 10;
                        let (push_bi, push_ii, leaf_val) = mfn
                            .blocks
                            .iter()
                            .enumerate()
                            .find_map(|(bi, bb)| {
                                bb.insts.iter().enumerate().find_map(|(ii, inst)| match inst {
                                    taut_mir::MirInst::Call { callee, args, .. }
                                        if (callee == "push" || callee == "list_push")
                                            && !args.is_empty() =>
                                    {
                                        Some((bi, ii, args[0]))
                                    }
                                    _ => None,
                                })
                            })
                            .expect("find consuming push call in push_and_save");
                        let (mut load_bi, mut load_ii, r_ty, xs_ty, target_val) = mfn
                            .blocks
                            .iter()
                            .enumerate()
                            .find_map(|(bi, bb)| {
                                bb.insts.iter().enumerate().find_map(|(ii, inst)| match inst {
                                    taut_mir::MirInst::FieldLoad {
                                        dst,
                                        target,
                                        field,
                                        ty,
                                    } if *dst == leaf_val && field == "xs" => {
                                        let r_ty = mfn
                                            .val_types
                                            .get(target)
                                            .cloned()
                                            .unwrap_or(taut_mir::MirType::Any);
                                        Some((bi, ii, r_ty, ty.clone(), *target))
                                    }
                                    _ => None,
                                })
                            })
                            .expect("find FieldLoad(t, xs) in push_and_save");
                        let (push_bi, mut push_ii) = (push_bi, push_ii);
                        if !use_wrapping && load_bi == push_bi {
                            // Perf Pass #1 evaluates `v.as!(Int32)` BEFORE loading `r.xs`, so
                            // `FieldLoad(t, xs)` and `Call push` now naturally stay in the same
                            // post-check block. To keep stress-testing Pass C's cross-block
                            // trap-guard alias rejection, hoist `LoadLocal(r)` + `FieldLoad(t, xs)`
                            // back into the pre-branch block (`bb0`).
                            let push_bb_id = mfn.blocks[push_bi].id;
                            let pred_bi = mfn
                                .blocks
                                .iter()
                                .enumerate()
                                .find_map(|(bi, bb)| match &bb.term {
                                    taut_mir::MirTerminator::Branch { then_bb, else_bb, .. }
                                        if *then_bb == push_bb_id || *else_bb == push_bb_id =>
                                    {
                                        Some(bi)
                                    }
                                    _ => None,
                                })
                                .expect("find pre-cast Branch predecessor for cross-block Pass C test");
                            let target_load_ii = mfn.blocks[load_bi]
                                .insts
                                .iter()
                                .position(|inst| {
                                    matches!(
                                        inst,
                                        taut_mir::MirInst::LoadLocal { dst, .. } if *dst == target_val
                                    )
                                })
                                .expect("find LoadLocal(r) before FieldLoad(t, xs)");
                            let fl_inst = mfn.blocks[load_bi].insts.remove(load_ii);
                            let ll_inst = mfn.blocks[load_bi].insts.remove(target_load_ii);
                            push_ii -= 2;
                            mfn.blocks[pred_bi].insts.push(ll_inst);
                            load_ii = mfn.blocks[pred_bi].insts.len();
                            mfn.blocks[pred_bi].insts.push(fl_inst);
                            load_bi = pred_bi;
                        }
                        if !use_wrapping {
                            assert_ne!(
                                load_bi, push_bi,
                                "{label_owned}: expected checked cast to split FieldLoad and Call push across blocks"
                            );
                        } else {
                            assert_eq!(
                                load_bi, push_bi,
                                "{label_owned}: expected wrapping cast to keep FieldLoad and Call push in same block"
                            );
                        }

                        // Inject `alias_v = LoadLocal("r")` BEFORE `FieldLoad(t, "xs")` in `load_bi`.
                        let alias_v = taut_mir::MirVal(next_id);
                        next_id += 1;
                        let snap_v = taut_mir::MirVal(next_id);
                        mfn.val_types.insert(alias_v, r_ty.clone());
                        mfn.val_types.insert(snap_v, xs_ty.clone());

                        let alias_load = taut_mir::MirInst::LoadLocal {
                            dst: alias_v,
                            name: "r".to_string(),
                            ty: r_ty,
                            is_last_use_move: false,
                            node_id: taut_syntax::NodeId::DUMMY,
                        };
                        let snap_load = taut_mir::MirInst::FieldLoad {
                            dst: snap_v,
                            target: alias_v,
                            field: "xs".to_string(),
                            ty: xs_ty,
                        };
                        let snap_store = taut_mir::MirInst::StoreLocal {
                            name: "saved".to_string(),
                            val: snap_v,
                        };

                        if load_bi == push_bi {
                            mfn.blocks[push_bi].insts.insert(push_ii, snap_store);
                            mfn.blocks[push_bi].insts.insert(push_ii, snap_load);
                            mfn.blocks[load_bi].insts.insert(load_ii, alias_load);
                        } else {
                            mfn.blocks[load_bi].insts.insert(load_ii, alias_load);
                            mfn.blocks[push_bi].insts.insert(push_ii, snap_store);
                            mfn.blocks[push_bi].insts.insert(push_ii, snap_load);
                        }
                        taut_mir::verify::verify_mir_fn(mfn)
                            .expect("adversarial alias MIR must remain valid MIR");
                    },
                ))
            } else {
                None
            };

            let mut opts = BuildOptions {
                opt_level: "O2".into(),
                ..Default::default()
            };
            opts.apply_verified_mir(&rep.mir);
            let (ir, _stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
            crate::rc_verify::verify_emitted_llvm_rc_balance(&ir)
                .unwrap_or_else(|e| panic!("{label}: static rc_verify failed: {e}"));

            let fn_ir = ir
                .split("push_and_save(")
                .skip(1)
                .find(|s| s.contains("{\n"))
                .and_then(|s| s.split("\n}\n").next())
                .expect("extract push_and_save LLVM IR");
            if inject_alias_read {
                assert!(
                    !fn_ir.contains("@taut_rc_take_slot"),
                    "{label}: Pass C MUST NOT emit @taut_rc_take_slot when pre-existing borrowed root alias reads r.xs!\n{fn_ir}"
                );
            } else {
                assert!(
                    fn_ir.contains("@taut_rc_take_slot") && fn_ir.contains("@taut_rt_overflow_trap"),
                    "{label}: positive control expected both @taut_rc_take_slot and @taut_rt_overflow_trap!\n{fn_ir}"
                );
            }

            if has_clang() {
                let bin = std::env::temp_dir().join(format!(
                    "taut_pass_c_alias_{}_{}",
                    label,
                    std::process::id()
                ));
                let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
                    .expect("AOT compile & run pass-c alias regression");
                let stdout = String::from_utf8_lossy(&out.stdout);
                let expected = if inject_alias_read {
                    // saved=[10,20] (len=2, sum=30), r.xs=[10,20,42] (len=3, last=42)
                    // res = 2000 + 300 + 30 + 42 = 2372 -> main = 23723
                    "main() => 23723"
                } else {
                    // saved=[] (len=0, sum=0), r.xs=[10,20,42] (len=3, last=42)
                    // res = 300 + 42 = 342 -> main = 3423
                    "main() => 3423"
                };
                assert!(
                    out.status.success()
                        && stdout.contains(expected)
                        && stdout.contains("live_objects=0")
                        && (inject_alias_read || stdout.contains("cow_clones=0")),
                    "{label}: unexpected AOT output (expected {expected}): status={:?}\nstdout={}\nstderr={}",
                    out.status,
                    stdout,
                    String::from_utf8_lossy(&out.stderr)
                );
            }
        };

        // 1. Adversarial cross-block checked-cast trap-guard + pre-existing borrowed alias `a`.
        run_case("cross_block_alias", false, true);
        // 2. Adversarial same-block wrapping-cast + pre-existing borrowed alias `a`.
        run_case("same_block_alias", true, true);
        // 3. Positive control: checked narrowing cast with NO alias read still gets zero-COW!
        run_case("positive_zero_cow", false, false);
    }

    #[test]
    fn perf_pass2_llvm_unit_enum_derive_eq_direct_icmp_and_custom_eq() {
        let src = r#"
import std.ffi

@ffi.repr(UInt8)
@derive(Eq)
enum ExprTag {
    Sort = 0
    BVar = 1
    FVar = 2
    Const = 3
    App = 4
    Lam = 5
}

@derive(Eq)
enum PlainTag {
    One
    Two
    Three
    Four
}

@ffi.repr(UInt8)
enum CustomEqTag {
    C0 = 0
    C1 = 1
    C2 = 2
}

impl PartialEq for CustomEqTag {
    pub pure fn eq(self, other CustomEqTag) Bool {
        let a = match self { CustomEqTag.C0 => 0 CustomEqTag.C1 => 0 CustomEqTag.C2 => 1 }
        let b = match other { CustomEqTag.C0 => 0 CustomEqTag.C1 => 0 CustomEqTag.C2 => 1 }
        a == b
    }
}
impl Eq for CustomEqTag {}

@derive(Eq)
record TagPair {
    a ExprTag
    b PlainTag
}

pure fn cmp_repr(a ExprTag, b ExprTag) Bool { a == b }
pure fn cmp_repr_ne(a ExprTag, b ExprTag) Bool { a != b }
pure fn cmp_repr_explicit(a ExprTag, b ExprTag) Bool { a.eq(b) }
pure fn cmp_plain(a PlainTag, b PlainTag) Bool { a == b }
pure fn cmp_plain_ne(a PlainTag, b PlainTag) Bool { a != b }
pure fn cmp_custom(a CustomEqTag, b CustomEqTag) Bool { a == b }
pure fn tag_of_expr(a ExprTag) UInt8 { a.tag() }
pure fn cmp_pair(x TagPair, y TagPair) Bool { x == y }

pub fn main() Int {
    var ok = 0
    if cmp_repr(App, App) && !cmp_repr(App, Lam) && cmp_repr_ne(Sort, Const) && cmp_repr_explicit(FVar, FVar) {
        ok += 1
    }
    if cmp_plain(Two, Two) && !cmp_plain(One, Four) && cmp_plain_ne(Three, One) {
        ok += 10
    }
    if cmp_custom(C0, C1) && !cmp_custom(C0, C2) {
        ok += 100
    }
    if (tag_of_expr(Lam).as!(Int)) == 5
        && cmp_pair(TagPair { a = App, b = Two }, TagPair { a = App, b = Two })
        && !cmp_pair(TagPair { a = App, b = Two }, TagPair { a = App, b = Three })
    {
        ok += 1000
    }
    ok
}
"#;
        let mut prog = taut_syntax::parse(src).expect("parse perf_pass2 llvm");
        taut_syntax::virtual_std::resolve_virtual_std_imports(&mut prog).expect("resolve std");
        taut_syntax::expand_program(&mut prog).expect("expand perf_pass2");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions {
            opt_level: "O0".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let (ir, _) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
        crate::rc_verify::verify_emitted_llvm_rc_balance(&ir).expect("rc_verify perf_pass2");

        let extract = |sym: &str| -> String {
            ir.split(&format!("@{sym}("))
                .skip(1)
                .find(|s| s.contains("{\n"))
                .and_then(|s| s.split("\n}\n").next())
                .unwrap_or_else(|| panic!("missing LLVM fn @{sym}"))
                .to_string()
        };

        // Because all `==`, `!=`, `.eq()`, and derived Record `Eq` call sites lowered directly to
        // inline scalar tag comparisons, `@taut_fn___i__ExprTag__PartialEq__eq` has zero callers and is
        // dead-function pruned by LLVM AOT!
        assert!(
            !ir.contains("@taut_fn___i__ExprTag__PartialEq__eq"),
            "expected dead-pruned @taut_fn___i__ExprTag__PartialEq__eq after collapsing all call sites"
        );
        for sym in ["taut_fn_cmp_repr", "taut_fn_cmp_repr_explicit"] {
            let body = extract(sym);
            assert!(
                body.contains("icmp eq")
                    && !body.contains("switch ")
                    && !body.contains("__i__ExprTag__PartialEq__eq"),
                "expected direct scalar `icmp eq` with zero calls/switches in @{sym}:\n{body}"
            );
        }
        let f_ne = extract("taut_fn_cmp_repr_ne");
        assert!(
            f_ne.contains("icmp ne") && !f_ne.contains("switch ") && !f_ne.contains("__i__ExprTag__PartialEq__eq"),
            "expected direct scalar `icmp ne` in @taut_fn_cmp_repr_ne:\n{f_ne}"
        );
        let f_plain = extract("taut_fn_cmp_plain");
        assert!(
            f_plain.contains("icmp eq")
                && !f_plain.contains("switch ")
                && !f_plain.contains("__i__PlainTag__PartialEq__eq"),
            "expected direct tag-word `icmp eq` in @taut_fn_cmp_plain:\n{f_plain}"
        );
        let f_pair = extract("taut_fn___i__TagPair__PartialEq__eq");
        assert!(
            !f_pair.contains("__i__ExprTag__PartialEq__eq") && !f_pair.contains("__i__PlainTag__PartialEq__eq"),
            "expected derived Record Eq to inline unit-enum field equality directly:\n{f_pair}"
        );
        let f_tag = extract("taut_fn___m__ExprTag__tag");
        assert!(
            !f_tag.contains("switch "),
            "expected synthesized `@ffi.repr` `.tag()` to collapse identity switch:\n{f_tag}"
        );
        let f_custom = extract("taut_fn_cmp_custom");
        assert!(
            f_custom.contains("__i__CustomEqTag__PartialEq__eq"),
            "custom non-canonical `impl Eq` MUST NOT be bypassed:\n{f_custom}"
        );

        if has_clang() {
            let bin = std::env::temp_dir().join(format!("taut_perf2_llvm_{}", std::process::id()));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts).expect("run perf2 llvm");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 1111")
                    && stdout.contains("live_objects=0"),
                "unexpected perf2 LLVM AOT output: status={:?}\nstdout={stdout}\nstderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn perf_pass3_llvm_no_cow_elides_pure_ro_leaf_and_traps_on_mutating_cow() {
        let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .canonicalize()
            .expect("resolve repo root");
        let types_src = std::fs::read_to_string(repo_root.join("std/core/types.taut"))
            .expect("read std/core/types.taut");
        let bytes_src = std::fs::read_to_string(repo_root.join("std/collections/bytes.taut"))
            .expect("read std/collections/bytes.taut")
            .replace("types.", "");

        let src = r#"
import std.mem

@mem.no_cow
pure fn ro_leaf_scalar(xs List[Int], i Int) Int
    requires i >= 0 && i < xs.len()
{
    xs[i] + xs.len()
}

@mem.no_cow
pure fn mut_list_in_place(inout xs List[Int]) Int
    requires xs.len() > 0
{
    xs[0] = 99
    xs[0]
}

pub fn main() Int {
    var b = Bytes.new(0)
    b.push(10u8)
    b.push(20u8)
    let n = b.len()
    let v = b.get(1).as!(Int)
    let r = ro_leaf_scalar([1, 2, 3], 1)
    var unique List[Int] = []
    unique.push(5)
    unique.push(6)
    unique.push(7)
    let m = mut_list_in_place(unique)
    n + v + r + m
}
"#;
        let mut prog = taut_syntax::parse_with_file_id(src, 0).expect("parse perf3 llvm");
        prog.source_files = vec![
            "perf3.taut".into(),
            "std/core/types.taut".into(),
            "std/collections/bytes.taut".into(),
        ];
        prog.items.extend(
            taut_syntax::parse_with_file_id(&types_src, 1)
                .expect("parse types")
                .items,
        );
        prog.items.extend(
            taut_syntax::parse_with_file_id(&bytes_src, 2)
                .expect("parse bytes")
                .items,
        );
        taut_syntax::virtual_std::resolve_virtual_std_imports(&mut prog).expect("resolve std");
        taut_syntax::expand_program(&mut prog).expect("expand perf3");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let (ir, _) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
        crate::rc_verify::verify_emitted_llvm_rc_balance(&ir).expect("rc_verify perf3");

        let extract = |sym: &str| -> String {
            ir.split(&format!("@{sym}("))
                .skip(1)
                .find(|s| s.contains("{\n"))
                .and_then(|s| s.split("\n}\n").next())
                .unwrap_or_else(|| panic!("missing LLVM fn @{sym}"))
                .to_string()
        };

        for sym in [
            "taut_fn___m__Bytes__len",
            "taut_fn___m__Bytes__get",
            "taut_fn_ro_leaf_scalar",
        ] {
            let body = extract(sym);
            assert!(
                !body.contains("@taut_no_cow_enter") && !body.contains("@taut_no_cow_exit"),
                "expected pure RO leaf @{sym} to elide @taut_no_cow_enter/exit in LLVM IR:\n{body}"
            );
        }
        let f_mut = extract("taut_fn_mut_list_in_place");
        assert!(
            f_mut.contains("@taut_no_cow_enter") && f_mut.contains("@taut_no_cow_exit"),
            "mutating @mem.no_cow function MUST retain @taut_no_cow_enter/exit in LLVM IR:\n{f_mut}"
        );

        if has_clang() {
            let bin = std::env::temp_dir().join(format!("taut_perf3_llvm_{}", std::process::id()));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts).expect("run perf3 llvm");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 126")
                    && stdout.contains("live_objects=0")
                    && stdout.contains("cow_clones=0"),
                "unexpected perf3 LLVM AOT output: status={:?}\nstdout={stdout}\nstderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );

            // Negative control: shared List mutated inside @mem.no_cow MUST trap fail-closed!
            let trap_src = r#"
import std.mem

@mem.no_cow
fn trigger_cow(inout xs List[Int]) Int
    requires xs.len() > 0
{
    xs[0] = 99
    xs[0]
}

pub fn main() Int {
    let shared = [1, 2, 3]
    var aliased = shared
    let r = trigger_cow(aliased)
    r + shared[0]
}
"#;
            let mut tprog = taut_syntax::parse(trap_src).expect("parse perf3 trap");
            taut_syntax::virtual_std::resolve_virtual_std_imports(&mut tprog).expect("resolve std");
            taut_syntax::expand_program(&mut tprog).expect("expand perf3 trap");
            let trep = taut_verify::check_program(&tprog);
            assert!(trep.ok, "verify perf3 trap failed: {:?}", trep.diagnostics);
            let mut topts = BuildOptions {
                opt_level: "O2".into(),
                ..Default::default()
            };
            topts.apply_verified_mir(&trep.mir);
            let tbin =
                std::env::temp_dir().join(format!("taut_perf3_llvm_trap_{}", std::process::id()));
            let (_tart, tout) =
                compile_and_run_for_test(&tprog, &tbin, &topts).expect("run perf3 llvm trap");
            let terr = String::from_utf8_lossy(&tout.stderr);
            assert!(
                !tout.status.success()
                    && terr.contains("[taut:no_cow]")
                    && terr.contains("trigger_cow"),
                "expected LLVM AOT mutating @mem.no_cow to trap with [taut:no_cow] trigger_cow, got status={:?}\nstderr={terr}",
                tout.status
            );
        }
    }
}
