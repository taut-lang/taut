//! Single-Source `taut-mir` -> Standalone WebAssembly 1.0 MVP Lowerer (`mir_lower.rs`).
//!
//! Compiles verified `taut_mir::MirFunction` SSA/CFG basic blocks directly into WebAssembly 1.0
//! MVP bytecode using an exact `br_table` CFG state-machine dispatcher and stack-based parallel
//! block-argument copies. Shares 100% ABI compatibility with `emitter.rs` (linear-memory layouts,
//! `WasmRtIds` helpers, `inout` pointer params, interned `Text` literals, and `D-08` checked
//! integer overflow traps honoring `proved_no_overflow` & `val_int_widths`).
//!
//! Strictly fail-closed: functions outside the MIR-Wasm subset return `Ok(None)` and fall back
//! cleanly to `emitter::compile_wasm_fn`.

use super::runtime::WasmRtIds;
use super::{
    conversion, push_sleb32, push_sleb64, push_uleb, resolve_alias_base, ty_to_wasm, FnSigWasm,
    WasmModuleMeta, WasmTy,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{BasicBlock, MirFunction, MirInst, MirTerminator, MirType, MirVal};
use taut_syntax::*;

/// Summary statistics for progressive `taut-mir` -> Wasm32 lowering.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WasmMirLoweringStats {
    pub lowered_from_mir: Vec<String>,
    pub fallback_to_ast: Vec<String>,
}

const I32_BYTE: u8 = 0x7F;
const I64_BYTE: u8 = 0x7E;
const F64_BYTE: u8 = 0x7C;

fn is_mir_wasm_ty_ok(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_alias_base(ty, aliases) {
        TypeExpr::Named { name, .. }
            if matches!(name.as_str(), "Float32" | "Float16" | "BFloat16") =>
        {
            false
        }
        _ => true,
    }
}

fn width_to_scalar_kind(spec: Option<(u8, bool)>) -> Option<ScalarKind> {
    match spec {
        Some((8, true)) => Some(ScalarKind::I8),
        Some((8, false)) => Some(ScalarKind::U8),
        Some((16, true)) => Some(ScalarKind::I16),
        Some((16, false)) => Some(ScalarKind::U16),
        Some((32, true)) => Some(ScalarKind::I32),
        Some((32, false)) => Some(ScalarKind::U32),
        Some((64, false)) => Some(ScalarKind::U64),
        Some((64, true)) | None => Some(ScalarKind::I64),
        _ => None,
    }
}

struct MirWasmLowerer<'a> {
    f: &'a FnDecl,
    mfn: &'a MirFunction,
    sig: &'a FnSigWasm,
    sigs: &'a BTreeMap<String, FnSigWasm>,
    meta: &'a WasmModuleMeta,
    rt: &'a WasmRtIds,
    // Type & aggregate metadata inferred over reachable blocks
    inferred_val_ty: BTreeMap<MirVal, MirType>,
    local_scalar_tys: BTreeMap<String, MirType>,
    val_record_names: BTreeMap<MirVal, String>,
    local_record_names: BTreeMap<String, String>,
    val_tuple_elem_tys: BTreeMap<MirVal, Vec<WasmTy>>,
    local_tuple_elem_tys: BTreeMap<String, Vec<WasmTy>>,
    val_enum_names: BTreeMap<MirVal, String>,
    local_enum_names: BTreeMap<String, String>,
    val_is_list: BTreeSet<MirVal>,
    local_is_list: BTreeSet<String>,
    val_list_elem_ty: BTreeMap<MirVal, WasmTy>,
    local_list_elem_ty: BTreeMap<String, WasmTy>,
    // Wasm local allocation
    extra_locals: Vec<u8>,
    next_local: u32,
    bb_local: u32,
    val_locals: BTreeMap<MirVal, (u32, WasmTy)>,
    slot_locals: BTreeMap<String, (u32, WasmTy)>,
    inout_param_slots: BTreeMap<String, (u32, WasmTy)>,
    /// D-37/D-41: Address-taken non-`inout` locals backed by an 8-byte linear-memory slot:
    /// `name -> (ptr_i64_local, width_bytes, signed, is_float)`.
    addr_backed_locals: BTreeMap<String, (u32, u8, bool, bool)>,
    code: Vec<u8>,
}

impl<'a> MirWasmLowerer<'a> {
    fn eff_val_ty(&self, v: MirVal, fallback: MirType) -> MirType {
        if let Some(&t) = self.inferred_val_ty.get(&v) {
            if t != MirType::Any {
                return t.base_kind();
            }
        }
        if let Some(&t) = self.mfn.val_types.get(&v) {
            if t != MirType::Any {
                return t.base_kind();
            }
        }
        fallback.base_kind()
    }

    fn val_wasm_ty(&self, v: MirVal) -> WasmTy {
        if self.eff_val_ty(v, MirType::Any) == MirType::Float {
            WasmTy::F64
        } else {
            WasmTy::I64
        }
    }

    fn alloc_local_raw(&mut self, byte_ty: u8) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        self.extra_locals.push(byte_ty);
        idx
    }

    fn alloc_temp(&mut self, ty: WasmTy) -> u32 {
        self.alloc_local_raw(ty.byte())
    }

    fn emit_i32_const(&mut self, v: i32) {
        self.code.push(0x41);
        push_sleb32(&mut self.code, v);
    }

    fn emit_i64_const(&mut self, v: i64) {
        self.code.push(0x42);
        push_sleb64(&mut self.code, v);
    }

    fn emit_f64_const(&mut self, v: f64) {
        self.code.push(0x44);
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_lget(&mut self, idx: u32) {
        self.code.push(0x20);
        push_uleb(&mut self.code, idx);
    }

    fn emit_lset(&mut self, idx: u32) {
        self.code.push(0x21);
        push_uleb(&mut self.code, idx);
    }

    fn emit_call(&mut self, idx: u32) {
        self.code.push(0x10);
        push_uleb(&mut self.code, idx);
    }

    fn emit_trap_if_top_i32(&mut self) {
        self.code.extend_from_slice(&[0x04, 0x40, 0x00, 0x0B]);
    }

    fn emit_alloc_bytes(&mut self, bytes: i32) {
        self.emit_i32_const(bytes);
        self.emit_call(self.rt.alloc);
    }

    fn emit_load_slot_from_ptr_local(&mut self, ptr_local: u32, byte_off: u32, ty: WasmTy) {
        self.emit_lget(ptr_local);
        self.code.push(0xA7); // i32.wrap_i64
        self.code.push(match ty {
            WasmTy::I64 => 0x29, // i64.load
            WasmTy::F64 => 0x2B, // f64.load
            WasmTy::F32 => 0x2A, // f32.load
        });
        self.code.push(0x00); // align=0
        push_uleb(&mut self.code, byte_off);
    }

    fn emit_store_slot_to_ptr_local(&mut self, ptr_local: u32, byte_off: u32, ty: WasmTy) {
        let vtmp = self.alloc_temp(ty);
        self.emit_lset(vtmp);
        self.emit_lget(ptr_local);
        self.code.push(0xA7); // i32.wrap_i64
        self.emit_lget(vtmp);
        self.code.push(match ty {
            WasmTy::I64 => 0x37, // i64.store
            WasmTy::F64 => 0x39, // f64.store
            WasmTy::F32 => 0x38, // f32.store
        });
        self.code.push(0x00);
        push_uleb(&mut self.code, byte_off);
    }

    /// Emit width-typed Wasm linear-memory load with `i32` byte address already on stack.
    /// Leaves an `i64` (integers/pointers) or `f64` (floats) on the operand stack.
    fn emit_raw_mem_load_from_i32_addr(
        &mut self,
        width_bytes: u8,
        signed: bool,
        is_float: bool,
    ) -> Result<WasmTy, String> {
        if is_float {
            match width_bytes {
                4 => {
                    self.code.extend_from_slice(&[0x2A, 0x00, 0x00, 0xBB]); // f32.load + f64.promote_f32
                    Ok(WasmTy::F64)
                }
                8 => {
                    self.code.extend_from_slice(&[0x2B, 0x00, 0x00]); // f64.load
                    Ok(WasmTy::F64)
                }
                w => Err(format!("unsupported Wasm float MemLoad width {}", w)),
            }
        } else {
            let op = match (width_bytes, signed) {
                (1, true) => 0x30,  // i64.load8_s
                (1, false) => 0x31, // i64.load8_u
                (2, true) => 0x32,  // i64.load16_s
                (2, false) => 0x33, // i64.load16_u
                (4, true) => 0x34,  // i64.load32_s
                (4, false) => 0x35, // i64.load32_u
                (8, _) => 0x29,     // i64.load
                (w, _) => return Err(format!("unsupported Wasm int MemLoad width {}", w)),
            };
            self.code.extend_from_slice(&[op, 0x00, 0x00]);
            Ok(WasmTy::I64)
        }
    }

    /// Emit width-typed Wasm linear-memory store with `i32` address and `i64`/`f64` value already on stack.
    fn emit_raw_mem_store_op(&mut self, width_bytes: u8, is_float: bool) -> Result<(), String> {
        if is_float {
            match width_bytes {
                4 => {
                    self.code.extend_from_slice(&[0xB6, 0x38, 0x00, 0x00]); // f32.demote_f64 + f32.store
                    Ok(())
                }
                8 => {
                    self.code.extend_from_slice(&[0x39, 0x00, 0x00]); // f64.store
                    Ok(())
                }
                w => Err(format!("unsupported Wasm float MemStore width {}", w)),
            }
        } else {
            let op = match width_bytes {
                1 => 0x3C, // i64.store8
                2 => 0x3D, // i64.store16
                4 => 0x3E, // i64.store32
                8 => 0x37, // i64.store
                w => return Err(format!("unsupported Wasm int MemStore width {}", w)),
            };
            self.code.extend_from_slice(&[op, 0x00, 0x00]);
            Ok(())
        }
    }

    fn emit_pack_to_i64_bits(&mut self, ty: WasmTy) {
        match ty {
            WasmTy::I64 => {}
            WasmTy::F64 => self.code.push(0xBD), // i64.reinterpret_f64
            WasmTy::F32 => {
                self.code.push(0xBC);
                self.code.push(0xAD);
            }
        }
    }

    fn emit_unpack_from_i64_bits(&mut self, ty: WasmTy) {
        match ty {
            WasmTy::I64 => {}
            WasmTy::F64 => self.code.push(0xBF), // f64.reinterpret_i64
            WasmTy::F32 => {
                self.code.push(0xA7);
                self.code.push(0xBE);
            }
        }
    }

    fn emit_normalize_int_bits(&mut self, bits: u8, signed: bool) {
        match (bits, signed) {
            (8, true) => {
                self.emit_i64_const(56);
                self.code.push(0x86); // shl
                self.emit_i64_const(56);
                self.code.push(0x87); // shr_s
            }
            (8, false) => {
                self.emit_i64_const(0xFF);
                self.code.push(0x83); // and
            }
            (16, true) => {
                self.emit_i64_const(48);
                self.code.push(0x86);
                self.emit_i64_const(48);
                self.code.push(0x87);
            }
            (16, false) => {
                self.emit_i64_const(0xFFFF);
                self.code.push(0x83);
            }
            (32, true) => {
                self.emit_i64_const(32);
                self.code.push(0x86);
                self.emit_i64_const(32);
                self.code.push(0x87);
            }
            (32, false) => {
                self.emit_i64_const(0xFFFF_FFFF);
                self.code.push(0x83);
            }
            _ => {}
        }
    }

    fn emit_get_val(&mut self, v: MirVal) -> Result<WasmTy, String> {
        let &(idx, ty) = self
            .val_locals
            .get(&v)
            .ok_or_else(|| format!("MIR Wasm missing local for %{}", v.0))?;
        self.emit_lget(idx);
        Ok(ty)
    }

    fn emit_get_val_as(&mut self, v: MirVal, want: WasmTy) -> Result<(), String> {
        let got = self.emit_get_val(v)?;
        if got != want {
            if let Some(conv) = conversion(got, want) {
                self.code.push(conv);
            } else {
                return Err(format!("incompatible Wasm conversion {:?} -> {:?}", got, want));
            }
        }
        Ok(())
    }

    fn emit_set_val(&mut self, v: MirVal, got: WasmTy) -> Result<(), String> {
        let &(idx, want) = self
            .val_locals
            .get(&v)
            .ok_or_else(|| format!("MIR Wasm missing dst local for %{}", v.0))?;
        if got != want {
            if let Some(conv) = conversion(got, want) {
                self.code.push(conv);
            } else {
                return Err(format!("incompatible Wasm store {:?} -> {:?}", got, want));
            }
        }
        self.emit_lset(idx);
        Ok(())
    }

    fn resolve_enum_tag(&self, enum_name: &str, variant: &str) -> Result<i64, String> {
        let qk = format!("{}.{}", enum_name, variant);
        if let Some(&t) = self.meta.enum_tags.get(&qk) {
            return Ok(t);
        }
        if let Some(&t) = self.meta.enum_tags.get(variant) {
            return Ok(t);
        }
        Err(format!("unknown enum variant `{}.{}` in Wasm MIR", enum_name, variant))
    }

    fn compute_reachable_blocks(&self) -> Vec<usize> {
        let mut id_to_idx: BTreeMap<u32, usize> = BTreeMap::new();
        for (i, bb) in self.mfn.blocks.iter().enumerate() {
            id_to_idx.insert(bb.id.0, i);
        }
        let mut visited: BTreeSet<u32> = BTreeSet::new();
        let mut order: Vec<usize> = Vec::new();
        let mut q: VecDeque<u32> = VecDeque::new();
        if let Some(first) = self.mfn.blocks.first() {
            visited.insert(first.id.0);
            q.push_back(first.id.0);
        }
        while let Some(bid) = q.pop_front() {
            if let Some(&idx) = id_to_idx.get(&bid) {
                order.push(idx);
                let bb = &self.mfn.blocks[idx];
                let succs: Vec<u32> = match &bb.term {
                    MirTerminator::Jump { target, .. } => vec![target.0],
                    MirTerminator::Branch { then_bb, else_bb, .. } => vec![then_bb.0, else_bb.0],
                    MirTerminator::Return(_) | MirTerminator::Unreachable => Vec::new(),
                };
                for s in succs {
                    if visited.insert(s) {
                        q.push_back(s);
                    }
                }
            }
        }
        order
    }

    fn seed_param_metadata(&mut self) -> bool {
        for p in &self.f.params {
            if !is_mir_wasm_ty_ok(&p.ty, &self.meta.aliases) {
                return false;
            }
            let base = resolve_alias_base(&p.ty, &self.meta.aliases);
            match base {
                TypeExpr::Named { name, args, .. } if args.is_empty() => {
                    if matches!(name.as_str(), "Float" | "Float64") {
                        self.local_scalar_tys.insert(p.name.clone(), MirType::Float);
                    } else if name == "Text" {
                        self.local_scalar_tys.insert(p.name.clone(), MirType::Text);
                    } else if self.meta.records.contains_key(name) {
                        self.local_record_names.insert(p.name.clone(), name.clone());
                    } else if self.meta.variant_enum.values().any(|en| en == name) {
                        self.local_enum_names.insert(p.name.clone(), name.clone());
                    }
                }
                TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
                    if !is_mir_wasm_ty_ok(&args[0], &self.meta.aliases) {
                        return false;
                    }
                    self.local_is_list.insert(p.name.clone());
                    let ety = ty_to_wasm(&args[0], &self.meta.aliases);
                    self.local_list_elem_ty.insert(p.name.clone(), ety);
                }
                TypeExpr::Named { name, .. } if matches!(name.as_str(), "Option" | "Result") => {
                    self.local_enum_names.insert(p.name.clone(), name.clone());
                }
                TypeExpr::Tuple(ts, _) if !ts.is_empty() => {
                    if ts.iter().any(|t| !is_mir_wasm_ty_ok(t, &self.meta.aliases)) {
                        return false;
                    }
                    let wtys: Vec<WasmTy> = ts
                        .iter()
                        .map(|t| ty_to_wasm(t, &self.meta.aliases))
                        .collect();
                    self.local_tuple_elem_tys.insert(p.name.clone(), wtys);
                }
                _ => {}
            }
        }
        true
    }

    fn check_eligibility(&mut self, reachable: &[usize]) -> bool {
        if reachable.is_empty() {
            return false;
        }
        if !self.seed_param_metadata() {
            return false;
        }
        if self.sig.ret == Some(WasmTy::F32) || self.sig.params.contains(&WasmTy::F32) {
            return false;
        }
        // Reject functions with F32-typed record fields or casts so `taut-mir` f64 stays exact.
        for fields in self.meta.records.values() {
            for (_, fty) in fields {
                if !is_mir_wasm_ty_ok(fty, &self.meta.aliases) {
                    // Only reject if this record is actually used in the function (checked per-inst below).
                    let _ = fty;
                }
            }
        }

        // Fixed-point propagation of types and aggregate metadata across reachable CFG blocks.
        let mut changed = true;
        let mut iters = 0usize;
        while changed && iters < 10 {
            changed = false;
            iters += 1;
            for &bi in reachable {
                let bb = &self.mfn.blocks[bi];
                for inst in &bb.insts {
                    match inst {
                        MirInst::ConstInt { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int) {
                                changed = true;
                            }
                        }
                        MirInst::ConstFloat { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Float) != Some(MirType::Float) {
                                changed = true;
                            }
                        }
                        MirInst::ConstBool { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Bool) != Some(MirType::Bool) {
                                changed = true;
                            }
                        }
                        MirInst::ConstText { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Text) != Some(MirType::Text) {
                                changed = true;
                            }
                        }
                        MirInst::ConstUnit { dst } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Unit) != Some(MirType::Unit) {
                                changed = true;
                            }
                        }
                        MirInst::AllocRecord { dst, record, .. } => {
                            if self.val_record_names.insert(*dst, record.clone()).as_deref()
                                != Some(record.as_str())
                            {
                                changed = true;
                            }
                        }
                        MirInst::FieldStore { dst, target, .. } => {
                            if let Some(rn) = self.val_record_names.get(target).cloned()
                                && self.val_record_names.insert(*dst, rn.clone()).as_deref()
                                    != Some(rn.as_str())
                            {
                                changed = true;
                            }
                        }
                        MirInst::FieldLoad { dst, target, field, .. } => {
                            if let Some(rn) = self.val_record_names.get(target)
                                && let Some(fs) = self.meta.records.get(rn)
                                && let Some((_, fty)) = fs.iter().find(|(n, _)| n == field)
                            {
                                let fmir = match resolve_alias_base(fty, &self.meta.aliases) {
                                    TypeExpr::Named { name, .. }
                                        if matches!(name.as_str(), "Float" | "Float64") =>
                                    {
                                        MirType::Float
                                    }
                                    TypeExpr::Named { name, .. } if name == "Text" => MirType::Text,
                                    _ => MirType::Int,
                                };
                                if self.inferred_val_ty.insert(*dst, fmir) != Some(fmir) {
                                    changed = true;
                                }
                                if let TypeExpr::Named { name, args, .. } =
                                    resolve_alias_base(fty, &self.meta.aliases)
                                {
                                    if args.is_empty() && self.meta.records.contains_key(name) {
                                        if self.val_record_names.insert(*dst, name.clone()).as_deref()
                                            != Some(name.as_str())
                                        {
                                            changed = true;
                                        }
                                    } else if name == "List" && args.len() == 1 {
                                        if self.val_is_list.insert(*dst) {
                                            changed = true;
                                        }
                                        let ety = ty_to_wasm(&args[0], &self.meta.aliases);
                                        if self.val_list_elem_ty.insert(*dst, ety) != Some(ety) {
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                        MirInst::AllocTuple { dst, elems } => {
                            let wtys: Vec<WasmTy> =
                                elems.iter().map(|e| self.val_wasm_ty(*e)).collect();
                            if self.val_tuple_elem_tys.get(dst) != Some(&wtys) {
                                self.val_tuple_elem_tys.insert(*dst, wtys);
                                changed = true;
                            }
                        }
                        MirInst::TupleLoad { dst, target, index, .. } => {
                            if let Some(wtys) = self.val_tuple_elem_tys.get(target)
                                && let Some(&wty) = wtys.get(*index)
                            {
                                let mty = if wty == WasmTy::F64 {
                                    MirType::Float
                                } else {
                                    MirType::Int
                                };
                                if self.inferred_val_ty.insert(*dst, mty) != Some(mty) {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::AllocEnum { dst, enum_name, .. } => {
                            if self.val_enum_names.insert(*dst, enum_name.clone()).as_deref()
                                != Some(enum_name.as_str())
                            {
                                changed = true;
                            }
                        }
                        MirInst::EnumTagEq { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Bool) != Some(MirType::Bool) {
                                changed = true;
                            }
                        }
                        MirInst::EnumFieldLoad { dst, ty, .. } => {
                            let fty = if *ty != MirType::Any { ty.base_kind() } else { MirType::Int };
                            if self.inferred_val_ty.insert(*dst, fty) != Some(fty) {
                                changed = true;
                            }
                        }
                        MirInst::AllocList { dst, elems } => {
                            if self.val_is_list.insert(*dst) {
                                changed = true;
                            }
                            let ety = elems
                                .first()
                                .map(|el| self.val_wasm_ty(*el))
                                .unwrap_or(WasmTy::I64);
                            if !self.val_list_elem_ty.contains_key(dst) {
                                self.val_list_elem_ty.insert(*dst, ety);
                                changed = true;
                            }
                        }
                        MirInst::LoadIndex { dst, target, .. } => {
                            if self.val_is_list.contains(target) {
                                let ety = self
                                    .val_list_elem_ty
                                    .get(target)
                                    .copied()
                                    .unwrap_or(WasmTy::I64);
                                let mty = if ety == WasmTy::F64 {
                                    MirType::Float
                                } else {
                                    MirType::Int
                                };
                                if self.inferred_val_ty.insert(*dst, mty) != Some(mty) {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                            let lt = self.eff_val_ty(*lhs, *ty);
                            let rt = self.eff_val_ty(*rhs, *ty);
                            let res = match op.as_str() {
                                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge"
                                | "ULt" | "ULe" | "UGt" | "UGe"
                                | "And" | "Or" | "Implies" => MirType::Bool,
                                "Concat" if lt == MirType::Text || rt == MirType::Text => MirType::Text,
                                _ => lt.unify(rt),
                            };
                            if res != MirType::Any
                                && self.inferred_val_ty.insert(*dst, res) != Some(res)
                            {
                                changed = true;
                            }
                        }
                        MirInst::UnaryOp { dst, op, operand, ty } => {
                            let ot = self.eff_val_ty(*operand, *ty);
                            let res = if op == "Not" { MirType::Bool } else { ot };
                            if res != MirType::Any
                                && self.inferred_val_ty.insert(*dst, res) != Some(res)
                            {
                                changed = true;
                            }
                        }
                        MirInst::CastInt { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int) {
                                changed = true;
                            }
                        }
                        MirInst::AddrOfLocal { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int) {
                                changed = true;
                            }
                        }
                        MirInst::MemLoad { dst, is_float, .. } => {
                            let mt = if *is_float { MirType::Float } else { MirType::Int };
                            if self.inferred_val_ty.insert(*dst, mt) != Some(mt) {
                                changed = true;
                            }
                        }
                        MirInst::Call { dst, callee, args, ty } => {
                            if callee == "push" && args.len() == 2 {
                                if self.val_is_list.insert(*dst) {
                                    changed = true;
                                }
                                let ety = self.val_wasm_ty(args[1]);
                                if self.val_list_elem_ty.insert(*dst, ety) != Some(ety) {
                                    changed = true;
                                }
                            } else if callee == "str_concat" || callee == "buf_finish" {
                                if self.inferred_val_ty.insert(*dst, MirType::Text)
                                    != Some(MirType::Text)
                                {
                                    changed = true;
                                }
                            } else if matches!(
                                callee.as_str(),
                                "len" | "text_eq" | "__mir_to_int" | "float_to_int" | "buf_new" | "buf_push_str"
                            ) {
                                if self.inferred_val_ty.insert(*dst, MirType::Int)
                                    != Some(MirType::Int)
                                {
                                    changed = true;
                                }
                            } else if matches!(callee.as_str(), "__mir_to_float" | "int_to_float") {
                                if self.inferred_val_ty.insert(*dst, MirType::Float)
                                    != Some(MirType::Float)
                                {
                                    changed = true;
                                }
                            } else if let Some(csig) = self.sigs.get(callee) {
                                if let Some(rt) = &csig.ret_taut_ty {
                                    match resolve_alias_base(rt, &self.meta.aliases) {
                                        TypeExpr::Named { name, args: targs, .. } if targs.is_empty() => {
                                            if matches!(name.as_str(), "Float" | "Float64") {
                                                if self.inferred_val_ty.insert(*dst, MirType::Float)
                                                    != Some(MirType::Float)
                                                {
                                                    changed = true;
                                                }
                                            } else if name == "Text" {
                                                if self.inferred_val_ty.insert(*dst, MirType::Text)
                                                    != Some(MirType::Text)
                                                {
                                                    changed = true;
                                                }
                                            } else if self.meta.records.contains_key(name) {
                                                if self.val_record_names.insert(*dst, name.clone()).as_deref()
                                                    != Some(name.as_str())
                                                {
                                                    changed = true;
                                                }
                                            } else if self.meta.variant_enum.values().any(|en| en == name) {
                                                if self.val_enum_names.insert(*dst, name.clone()).as_deref()
                                                    != Some(name.as_str())
                                                {
                                                    changed = true;
                                                }
                                            }
                                        }
                                        TypeExpr::Named { name, args: targs, .. }
                                            if name == "List" && targs.len() == 1 =>
                                        {
                                            if self.val_is_list.insert(*dst) {
                                                changed = true;
                                            }
                                            let ety = ty_to_wasm(&targs[0], &self.meta.aliases);
                                            if self.val_list_elem_ty.insert(*dst, ety) != Some(ety) {
                                                changed = true;
                                            }
                                        }
                                        TypeExpr::Named { name, .. }
                                            if matches!(name.as_str(), "Option" | "Result") =>
                                        {
                                            if self.val_enum_names.insert(*dst, name.clone()).as_deref()
                                                != Some(name.as_str())
                                            {
                                                changed = true;
                                            }
                                        }
                                        TypeExpr::Tuple(ts, _) if !ts.is_empty() => {
                                            let wtys: Vec<WasmTy> = ts
                                                .iter()
                                                .map(|t| ty_to_wasm(t, &self.meta.aliases))
                                                .collect();
                                            if self.val_tuple_elem_tys.get(dst) != Some(&wtys) {
                                                self.val_tuple_elem_tys.insert(*dst, wtys);
                                                changed = true;
                                            }
                                        }
                                        _ => {}
                                    }
                                } else if *ty != MirType::Any
                                    && self.inferred_val_ty.insert(*dst, *ty) != Some(*ty)
                                {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            if let Some(rn) = self.val_record_names.get(val).cloned()
                                && self.local_record_names.insert(name.clone(), rn.clone()).as_deref()
                                    != Some(rn.as_str())
                            {
                                changed = true;
                            }
                            if let Some(wtys) = self.val_tuple_elem_tys.get(val).cloned()
                                && self.local_tuple_elem_tys.get(name) != Some(&wtys)
                            {
                                self.local_tuple_elem_tys.insert(name.clone(), wtys);
                                changed = true;
                            }
                            if let Some(en) = self.val_enum_names.get(val).cloned()
                                && self.local_enum_names.insert(name.clone(), en.clone()).as_deref()
                                    != Some(en.as_str())
                            {
                                changed = true;
                            }
                            if self.val_is_list.contains(val) {
                                if self.local_is_list.insert(name.clone()) {
                                    changed = true;
                                }
                                if let Some(&ety) = self.val_list_elem_ty.get(val)
                                    && self.local_list_elem_ty.insert(name.clone(), ety) != Some(ety)
                                {
                                    changed = true;
                                }
                            }
                            let vt = self.eff_val_ty(*val, MirType::Any);
                            if vt != MirType::Any
                                && self.local_scalar_tys.insert(name.clone(), vt) != Some(vt)
                            {
                                changed = true;
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            if let Some(rn) = self.local_record_names.get(name).cloned()
                                && self.val_record_names.insert(*dst, rn.clone()).as_deref()
                                    != Some(rn.as_str())
                            {
                                changed = true;
                            }
                            if let Some(wtys) = self.local_tuple_elem_tys.get(name).cloned()
                                && self.val_tuple_elem_tys.get(dst) != Some(&wtys)
                            {
                                self.val_tuple_elem_tys.insert(*dst, wtys);
                                changed = true;
                            }
                            if let Some(en) = self.local_enum_names.get(name).cloned()
                                && self.val_enum_names.insert(*dst, en.clone()).as_deref()
                                    != Some(en.as_str())
                            {
                                changed = true;
                            }
                            if self.local_is_list.contains(name) {
                                if self.val_is_list.insert(*dst) {
                                    changed = true;
                                }
                                if let Some(&ety) = self.local_list_elem_ty.get(name)
                                    && self.val_list_elem_ty.insert(*dst, ety) != Some(ety)
                                {
                                    changed = true;
                                }
                            }
                            if let Some(&st) = self.local_scalar_tys.get(name)
                                && self.inferred_val_ty.insert(*dst, st) != Some(st)
                            {
                                changed = true;
                            }
                        }
                        _ => {}
                    }
                }
                let edge_targets: Vec<(u32, &[MirVal])> = match &bb.term {
                    MirTerminator::Jump { target, args } => vec![(target.0, args.as_slice())],
                    MirTerminator::Branch { then_bb, then_args, else_bb, else_args, .. } => vec![
                        (then_bb.0, then_args.as_slice()),
                        (else_bb.0, else_args.as_slice()),
                    ],
                    MirTerminator::Return(_) | MirTerminator::Unreachable => Vec::new(),
                };
                for (tgt_id, args) in edge_targets {
                    if let Some(tbb) = self.mfn.blocks.iter().find(|b| b.id.0 == tgt_id) {
                        for (bp, arg) in tbb.params.iter().zip(args.iter()) {
                            if let Some(rn) = self.val_record_names.get(arg).cloned()
                                && self.val_record_names.insert(bp.val, rn.clone()).as_deref()
                                    != Some(rn.as_str())
                            {
                                changed = true;
                            }
                            if let Some(wtys) = self.val_tuple_elem_tys.get(arg).cloned()
                                && self.val_tuple_elem_tys.get(&bp.val) != Some(&wtys)
                            {
                                self.val_tuple_elem_tys.insert(bp.val, wtys);
                                changed = true;
                            }
                            if let Some(en) = self.val_enum_names.get(arg).cloned()
                                && self.val_enum_names.insert(bp.val, en.clone()).as_deref()
                                    != Some(en.as_str())
                            {
                                changed = true;
                            }
                            if self.val_is_list.contains(arg) {
                                if self.val_is_list.insert(bp.val) {
                                    changed = true;
                                }
                                if let Some(&ety) = self.val_list_elem_ty.get(arg)
                                    && self.val_list_elem_ty.insert(bp.val, ety) != Some(ety)
                                {
                                    changed = true;
                                }
                            }
                            let aty = self.eff_val_ty(*arg, bp.ty);
                            if aty != MirType::Any
                                && self.inferred_val_ty.insert(bp.val, aty) != Some(aty)
                            {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }

        // Strict fail-closed validation of every reachable instruction.
        for &bi in reachable {
            let bb = &self.mfn.blocks[bi];
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { .. }
                    | MirInst::ConstFloat { .. }
                    | MirInst::ConstBool { .. }
                    | MirInst::ConstUnit { .. }
                    | MirInst::RcMove { .. }
                    | MirInst::Trap { .. }
                    | MirInst::LoadLocal { .. }
                    | MirInst::StoreLocal { .. } => {}
                    MirInst::AddrOfLocal { width_bytes, is_float, .. }
                    | MirInst::MemLoad { width_bytes, is_float, .. }
                    | MirInst::MemStore { width_bytes, is_float, .. } => {
                        let ok = if *is_float {
                            matches!(*width_bytes, 4 | 8)
                        } else {
                            matches!(*width_bytes, 1 | 2 | 4 | 8)
                        };
                        if !ok {
                            return false;
                        }
                    }
                    MirInst::ConstText { val, .. } => {
                        if !self.meta.string_offsets.contains_key(val) {
                            return false;
                        }
                    }
                    MirInst::CastInt { bits, .. } => {
                        if !matches!(*bits, 8 | 16 | 32 | 64) {
                            return false;
                        }
                    }
                    MirInst::UnaryOp { op, operand, ty, .. } => {
                        let ot = self.eff_val_ty(*operand, *ty);
                        if !matches!(
                            (op.as_str(), ot),
                            ("Neg", MirType::Int | MirType::Float)
                                | ("Not", MirType::Bool | MirType::Int)
                                | ("BitNot", MirType::Int)
                        ) {
                            return false;
                        }
                    }
                    MirInst::BinOp { op, lhs, rhs, ty, .. } => {
                        let lt = self.eff_val_ty(*lhs, *ty);
                        let rt = self.eff_val_ty(*rhs, *ty);
                        if lt == MirType::Text || rt == MirType::Text {
                            if lt != MirType::Text
                                || rt != MirType::Text
                                || !matches!(op.as_str(), "Eq" | "Ne" | "Concat")
                            {
                                return false;
                            }
                        } else if lt == MirType::Float || rt == MirType::Float {
                            if lt != MirType::Float
                                || rt != MirType::Float
                                || !matches!(
                                    op.as_str(),
                                    "Add" | "Sub" | "Mul" | "Div" | "Eq" | "Ne" | "Lt" | "Le"
                                        | "Gt" | "Ge"
                                )
                            {
                                return false;
                            }
                        } else if !matches!(
                            op.as_str(),
                            "Add" | "Sub" | "Mul" | "Div" | "Mod" | "UDiv" | "UMod" | "Shl"
                                | "Shr" | "UShr" | "BitAnd" | "BitOr" | "BitXor" | "And" | "Or"
                                | "Implies" | "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt"
                                | "ULe" | "UGt" | "UGe"
                        ) {
                            return false;
                        }
                    }
                    MirInst::AllocRecord { record, fields, .. } => {
                        let Some(rfs) = self.meta.records.get(record) else {
                            return false;
                        };
                        if fields.len() != rfs.len()
                            || rfs.iter().any(|(_, fty)| !is_mir_wasm_ty_ok(fty, &self.meta.aliases))
                        {
                            return false;
                        }
                    }
                    MirInst::FieldLoad { target, field, .. } => {
                        let Some(rn) = self.val_record_names.get(target) else {
                            return false;
                        };
                        let Some(rfs) = self.meta.records.get(rn) else {
                            return false;
                        };
                        let Some((_, fty)) = rfs.iter().find(|(n, _)| n == field) else {
                            return false;
                        };
                        if !is_mir_wasm_ty_ok(fty, &self.meta.aliases) {
                            return false;
                        }
                    }
                    MirInst::FieldStore { target, field, .. } => {
                        let Some(rn) = self.val_record_names.get(target) else {
                            return false;
                        };
                        let Some(rfs) = self.meta.records.get(rn) else {
                            return false;
                        };
                        if !rfs.iter().any(|(n, _)| n == field)
                            || rfs.iter().any(|(_, fty)| !is_mir_wasm_ty_ok(fty, &self.meta.aliases))
                        {
                            return false;
                        }
                    }
                    MirInst::AllocTuple { elems, .. } => {
                        if elems.is_empty() {
                            return false;
                        }
                    }
                    MirInst::TupleLoad { target, index, .. } => {
                        let Some(wtys) = self.val_tuple_elem_tys.get(target) else {
                            return false;
                        };
                        if *index >= wtys.len() {
                            return false;
                        }
                    }
                    MirInst::AllocEnum { enum_name, variant, .. } => {
                        if self.resolve_enum_tag(enum_name, variant).is_err() {
                            return false;
                        }
                    }
                    MirInst::EnumTagEq { target, variant, .. } => {
                        let Some(en) = self.val_enum_names.get(target) else {
                            return false;
                        };
                        if self.resolve_enum_tag(en, variant).is_err() {
                            return false;
                        }
                    }
                    MirInst::EnumFieldLoad { target, .. } => {
                        if !self.val_enum_names.contains_key(target) {
                            return false;
                        }
                    }
                    MirInst::AllocList { .. } => {}
                    MirInst::LoadIndex { target, .. } => {
                        if !self.val_is_list.contains(target) {
                            return false;
                        }
                    }
                    MirInst::StoreIndex { target, .. } => {
                        if !self.local_is_list.contains(target) {
                            return false;
                        }
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        if callee == "__mir_assert" && args.len() == 1 {
                            continue;
                        }
                        if callee == "len" && args.len() == 1 {
                            if !self.val_is_list.contains(&args[0])
                                && self.eff_val_ty(args[0], MirType::Any) != MirType::Text
                            {
                                return false;
                            }
                            continue;
                        }
                        if callee == "push" && args.len() == 2 {
                            if !self.val_is_list.contains(&args[0]) {
                                return false;
                            }
                            continue;
                        }
                        if callee == "buf_new" && args.is_empty() {
                            if !self.meta.string_offsets.contains_key("") {
                                return false;
                            }
                            continue;
                        }
                        if callee == "buf_push_str" && args.len() == 2 {
                            continue;
                        }
                        if callee == "buf_finish" && args.len() == 1 {
                            continue;
                        }
                        if matches!(callee.as_str(), "str_concat" | "text_eq") && args.len() == 2 {
                            continue;
                        }
                        if matches!(
                            callee.as_str(),
                            "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                        ) && args.len() == 2
                        {
                            continue;
                        }
                        if matches!(
                            callee.as_str(),
                            "__mir_to_int" | "float_to_int" | "__mir_to_float" | "int_to_float"
                        ) && args.len() == 1
                        {
                            continue;
                        }
                        let Some(csig) = self.sigs.get(callee) else {
                            return false;
                        };
                        if csig.params.len() != args.len()
                            || csig.ret == Some(WasmTy::F32)
                            || csig.params.contains(&WasmTy::F32)
                        {
                            return false;
                        }
                        if csig.param_is_inout.iter().any(|&io| io) {
                            let Some(wbs) = self.mfn.call_inout_writebacks.get(dst) else {
                                return false;
                            };
                            for (pidx, &is_io) in csig.param_is_inout.iter().enumerate() {
                                if is_io && !wbs.iter().any(|(i, _)| *i == pidx) {
                                    return false;
                                }
                            }
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    fn emit_checked_i64_arith(&mut self, op: &str, spec: Option<(u8, bool)>, proved_no_ov: bool) {
        let sk = width_to_scalar_kind(spec);
        if proved_no_ov {
            self.code.push(match op {
                "Add" => 0x7C,
                "Sub" => 0x7D,
                _ => 0x7E,
            });
            if let Some((bits, signed)) = spec {
                if bits < 64 {
                    self.emit_normalize_int_bits(bits, signed);
                }
            }
            return;
        }
        let r_tmp = self.alloc_temp(WasmTy::I64);
        let l_tmp = self.alloc_temp(WasmTy::I64);
        let res_tmp = self.alloc_temp(WasmTy::I64);
        self.emit_lset(r_tmp);
        self.emit_lset(l_tmp);
        match (sk, op) {
            (None | Some(ScalarKind::I64), "Add") => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x7C);
                self.emit_lset(res_tmp);
                self.emit_lget(res_tmp);
                self.emit_lget(l_tmp);
                self.code.push(0x85);
                self.emit_lget(res_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x85);
                self.code.push(0x83);
                self.emit_i64_const(0);
                self.code.push(0x53);
                self.emit_trap_if_top_i32();
                self.emit_lget(res_tmp);
            }
            (None | Some(ScalarKind::I64), "Sub") => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x7D);
                self.emit_lset(res_tmp);
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x85);
                self.emit_lget(l_tmp);
                self.emit_lget(res_tmp);
                self.code.push(0x85);
                self.code.push(0x83);
                self.emit_i64_const(0);
                self.code.push(0x53);
                self.emit_trap_if_top_i32();
                self.emit_lget(res_tmp);
            }
            (None | Some(ScalarKind::I64), "Mul") => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x7E);
                self.emit_lset(res_tmp);
                self.emit_lget(l_tmp);
                self.emit_i64_const(0);
                self.code.push(0x52);
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_lget(l_tmp);
                self.emit_i64_const(-1);
                self.code.push(0x51);
                self.emit_lget(r_tmp);
                self.emit_i64_const(i64::MIN);
                self.code.push(0x51);
                self.code.push(0x71);
                self.emit_trap_if_top_i32();
                self.emit_lget(res_tmp);
                self.emit_lget(l_tmp);
                self.code.push(0x7F);
                self.emit_lget(r_tmp);
                self.code.push(0x52);
                self.emit_trap_if_top_i32();
                self.code.push(0x0B);
                self.emit_lget(res_tmp);
            }
            (Some(ScalarKind::U64), "Add") => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x7C);
                self.emit_lset(res_tmp);
                self.emit_lget(res_tmp);
                self.emit_lget(l_tmp);
                self.code.push(0x54);
                self.emit_trap_if_top_i32();
                self.emit_lget(res_tmp);
            }
            (Some(ScalarKind::U64), "Sub") => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x54);
                self.emit_trap_if_top_i32();
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x7D);
            }
            (Some(ScalarKind::U64), "Mul") => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x7E);
                self.emit_lset(res_tmp);
                self.emit_lget(l_tmp);
                self.emit_i64_const(0);
                self.code.push(0x52);
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_lget(res_tmp);
                self.emit_lget(l_tmp);
                self.code.push(0x80);
                self.emit_lget(r_tmp);
                self.code.push(0x52);
                self.emit_trap_if_top_i32();
                self.code.push(0x0B);
                self.emit_lget(res_tmp);
            }
            (Some(k @ (ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32)), _) => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(match op {
                    "Add" => 0x7C,
                    "Sub" => 0x7D,
                    _ => 0x7E,
                });
                self.emit_lset(res_tmp);
                let lo = k.min_i128().unwrap() as i64;
                let hi = k.max_i128().unwrap() as i64;
                self.emit_lget(res_tmp);
                self.emit_i64_const(lo);
                self.code.push(0x53);
                self.emit_lget(res_tmp);
                self.emit_i64_const(hi);
                self.code.push(0x55);
                self.code.push(0x72);
                self.emit_trap_if_top_i32();
                self.emit_lget(res_tmp);
            }
            (Some(k @ (ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32)), "Sub") => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x54);
                self.emit_trap_if_top_i32();
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(0x7D);
                self.emit_normalize_int_bits(k.bit_width() as u8, false);
            }
            (Some(k @ (ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32)), _) => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(if op == "Add" { 0x7C } else { 0x7E });
                self.emit_lset(res_tmp);
                let hi = k.max_i128().unwrap() as i64;
                self.emit_lget(res_tmp);
                self.emit_i64_const(hi);
                self.code.push(0x56);
                self.emit_trap_if_top_i32();
                self.emit_lget(res_tmp);
                self.emit_normalize_int_bits(k.bit_width() as u8, false);
            }
            _ => {
                self.emit_lget(l_tmp);
                self.emit_lget(r_tmp);
                self.code.push(match op {
                    "Add" => 0x7C,
                    "Sub" => 0x7D,
                    _ => 0x7E,
                });
            }
        }
    }

    fn emit_inst(&mut self, inst: &MirInst) -> Result<(), String> {
        match inst {
            MirInst::ConstInt { dst, val } => {
                self.emit_i64_const(*val);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::ConstFloat { dst, val } => {
                self.emit_f64_const(*val);
                self.emit_set_val(*dst, WasmTy::F64)?;
            }
            MirInst::ConstBool { dst, val } => {
                self.emit_i64_const(if *val { 1 } else { 0 });
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::ConstText { dst, val } => {
                let off = *self
                    .meta
                    .string_offsets
                    .get(val)
                    .ok_or_else(|| format!("missing string offset for {:?}", val))?;
                self.emit_i64_const(off as i64);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::ConstUnit { dst } => {
                self.emit_i64_const(0);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::RcMove { .. } => {}
            MirInst::Trap { .. } => {
                self.code.push(0x00); // unreachable
            }
            MirInst::LoadLocal { dst, name, .. } => {
                if let Some(&(ptr_idx, wb, signed, is_float)) = self.addr_backed_locals.get(name) {
                    self.emit_lget(ptr_idx);
                    self.code.push(0xA7); // i32.wrap_i64
                    let vty = self.emit_raw_mem_load_from_i32_addr(wb, signed, is_float)?;
                    self.emit_set_val(*dst, vty)?;
                } else if let Some(&(ptr_idx, vty)) = self.inout_param_slots.get(name) {
                    self.emit_load_slot_from_ptr_local(ptr_idx, 0, vty);
                    self.emit_set_val(*dst, vty)?;
                } else {
                    let &(slot_idx, vty) = self
                        .slot_locals
                        .get(name)
                        .ok_or_else(|| format!("MIR Wasm missing slot `{}`", name))?;
                    self.emit_lget(slot_idx);
                    self.emit_set_val(*dst, vty)?;
                }
            }
            MirInst::StoreLocal { name, val } => {
                if let Some(&(ptr_idx, wb, _, is_float)) = self.addr_backed_locals.get(name) {
                    let vty = if is_float { WasmTy::F64 } else { WasmTy::I64 };
                    self.emit_lget(ptr_idx);
                    self.code.push(0xA7); // i32.wrap_i64
                    self.emit_get_val_as(*val, vty)?;
                    self.emit_raw_mem_store_op(wb, is_float)?;
                } else if let Some(&(ptr_idx, vty)) = self.inout_param_slots.get(name) {
                    self.emit_get_val_as(*val, vty)?;
                    self.emit_store_slot_to_ptr_local(ptr_idx, 0, vty);
                } else {
                    let &(slot_idx, vty) = self
                        .slot_locals
                        .get(name)
                        .ok_or_else(|| format!("MIR Wasm missing slot `{}`", name))?;
                    self.emit_get_val_as(*val, vty)?;
                    self.emit_lset(slot_idx);
                }
            }
            MirInst::AddrOfLocal { dst, name, .. } => {
                if let Some(&(ptr_idx, _, _, _)) = self.addr_backed_locals.get(name) {
                    self.emit_lget(ptr_idx);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                } else if let Some(&(ptr_idx, _)) = self.inout_param_slots.get(name) {
                    self.emit_lget(ptr_idx);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                } else {
                    return Err(format!("MIR Wasm missing address-backed slot `{}`", name));
                }
            }
            MirInst::MemLoad { dst, ptr, width_bytes, signed, is_float, is_bool, .. } => {
                self.emit_get_val_as(*ptr, WasmTy::I64)?;
                self.code.push(0xA7); // i32.wrap_i64
                let vty = self.emit_raw_mem_load_from_i32_addr(*width_bytes, *signed, *is_float)?;
                if *is_bool {
                    self.emit_i64_const(0);
                    self.code.push(0x52); // i64.ne -> i32 (0/1)
                    self.code.push(0xAD); // i64.extend_i32_u
                }
                self.emit_set_val(*dst, vty)?;
            }
            MirInst::MemStore { ptr, val, width_bytes, is_float, .. } => {
                let vty = if *is_float { WasmTy::F64 } else { WasmTy::I64 };
                self.emit_get_val_as(*ptr, WasmTy::I64)?;
                self.code.push(0xA7); // i32.wrap_i64
                self.emit_get_val_as(*val, vty)?;
                self.emit_raw_mem_store_op(*width_bytes, *is_float)?;
            }
            MirInst::CastInt { dst, operand, bits, signed } => {
                self.emit_get_val_as(*operand, WasmTy::I64)?;
                if *bits < 64 {
                    self.emit_normalize_int_bits(*bits, *signed);
                }
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                let ot = self.eff_val_ty(*operand, *ty);
                match (op.as_str(), ot) {
                    ("Neg", MirType::Float) => {
                        self.emit_get_val_as(*operand, WasmTy::F64)?;
                        self.code.push(0x9A); // f64.neg
                        self.emit_set_val(*dst, WasmTy::F64)?;
                    }
                    ("Neg", _) => {
                        let proved = self.mfn.proved_no_overflow_vals.contains(dst);
                        let spec = self.mfn.val_int_widths.get(dst).copied();
                        self.emit_i64_const(0);
                        self.emit_get_val_as(*operand, WasmTy::I64)?;
                        self.emit_checked_i64_arith("Sub", spec, proved);
                        self.emit_set_val(*dst, WasmTy::I64)?;
                    }
                    ("Not", _) => {
                        self.emit_get_val_as(*operand, WasmTy::I64)?;
                        self.code.push(0x50); // i64.eqz
                        self.code.push(0xAD); // i64.extend_i32_u
                        self.emit_set_val(*dst, WasmTy::I64)?;
                    }
                    ("BitNot", _) => {
                        self.emit_get_val_as(*operand, WasmTy::I64)?;
                        self.emit_i64_const(-1);
                        self.code.push(0x85); // i64.xor
                        self.emit_set_val(*dst, WasmTy::I64)?;
                    }
                    (other, _) => return Err(format!("unsupported MIR Wasm unary `{}`", other)),
                }
            }
            MirInst::BinOp { dst, op, lhs, rhs, ty, proved_no_overflow } => {
                let lt = self.eff_val_ty(*lhs, *ty);
                let rt = self.eff_val_ty(*rhs, *ty);
                if lt == MirType::Text || rt == MirType::Text {
                    self.emit_get_val_as(*lhs, WasmTy::I64)?;
                    self.emit_get_val_as(*rhs, WasmTy::I64)?;
                    match op.as_str() {
                        "Eq" => {
                            self.emit_call(self.rt.str_eq);
                            self.emit_set_val(*dst, WasmTy::I64)?;
                        }
                        "Ne" => {
                            self.emit_call(self.rt.str_eq);
                            self.code.push(0x50); // i64.eqz
                            self.code.push(0xAD); // i64.extend_i32_u
                            self.emit_set_val(*dst, WasmTy::I64)?;
                        }
                        "Concat" => {
                            self.emit_call(self.rt.str_concat);
                            self.emit_set_val(*dst, WasmTy::I64)?;
                        }
                        other => return Err(format!("unsupported MIR Wasm text op `{}`", other)),
                    }
                } else if lt == MirType::Float {
                    self.emit_get_val_as(*lhs, WasmTy::F64)?;
                    self.emit_get_val_as(*rhs, WasmTy::F64)?;
                    match op.as_str() {
                        "Add" => {
                            self.code.push(0xA0);
                            self.emit_set_val(*dst, WasmTy::F64)?;
                        }
                        "Sub" => {
                            self.code.push(0xA1);
                            self.emit_set_val(*dst, WasmTy::F64)?;
                        }
                        "Mul" => {
                            self.code.push(0xA2);
                            self.emit_set_val(*dst, WasmTy::F64)?;
                        }
                        "Div" => {
                            self.code.push(0xA3);
                            self.emit_set_val(*dst, WasmTy::F64)?;
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                            self.code.push(match op.as_str() {
                                "Eq" => 0x61,
                                "Ne" => 0x62,
                                "Lt" => 0x63,
                                "Gt" => 0x64,
                                "Le" => 0x65,
                                _ => 0x66,
                            });
                            self.code.push(0xAD); // i64.extend_i32_u
                            self.emit_set_val(*dst, WasmTy::I64)?;
                        }
                        other => return Err(format!("unsupported MIR Wasm float op `{}`", other)),
                    }
                } else {
                    let spec = self.mfn.val_int_widths.get(dst).copied();
                    self.emit_get_val_as(*lhs, WasmTy::I64)?;
                    self.emit_get_val_as(*rhs, WasmTy::I64)?;
                    match op.as_str() {
                        "Add" | "Sub" | "Mul" => {
                            self.emit_checked_i64_arith(op, spec, *proved_no_overflow);
                        }
                        "Div" | "Mod" => {
                            let is_rem = op == "Mod";
                            if !*proved_no_overflow {
                                let r_tmp = self.alloc_temp(WasmTy::I64);
                                let l_tmp = self.alloc_temp(WasmTy::I64);
                                self.emit_lset(r_tmp);
                                self.emit_lset(l_tmp);
                                let min_v = match spec {
                                    Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
                                    _ => i64::MIN,
                                };
                                self.emit_lget(l_tmp);
                                self.emit_i64_const(min_v);
                                self.code.push(0x51);
                                self.emit_lget(r_tmp);
                                self.emit_i64_const(-1);
                                self.code.push(0x51);
                                self.code.push(0x71); // i32.and
                                self.emit_trap_if_top_i32();
                                self.emit_lget(l_tmp);
                                self.emit_lget(r_tmp);
                            }
                            self.code.push(if is_rem { 0x81 } else { 0x7F }); // i64.rem_s / div_s
                        }
                        "UDiv" => self.code.push(0x80),
                        "UMod" => self.code.push(0x82),
                        "Shl" | "Shr" | "UShr" => {
                            let bits = spec.map(|(b, _)| b as i64).unwrap_or(64);
                            if !*proved_no_overflow {
                                let r_tmp = self.alloc_temp(WasmTy::I64);
                                self.emit_lset(r_tmp);
                                self.emit_lget(r_tmp);
                                self.emit_i64_const(bits);
                                self.code.push(0x5A); // i64.ge_u
                                self.emit_trap_if_top_i32();
                                self.emit_lget(r_tmp);
                            }
                            self.code.push(match op.as_str() {
                                "Shl" => 0x86,
                                "UShr" => 0x88,
                                _ => 0x87,
                            });
                        }
                        "BitAnd" => self.code.push(0x83),
                        "BitOr" => self.code.push(0x84),
                        "BitXor" => self.code.push(0x85),
                        "And" | "Or" | "Implies" => {
                            let r_tmp = self.alloc_temp(WasmTy::I64);
                            let l_tmp = self.alloc_temp(WasmTy::I64);
                            self.emit_lset(r_tmp);
                            self.emit_lset(l_tmp);
                            self.emit_lget(l_tmp);
                            self.emit_i64_const(0);
                            self.code.push(if op == "Implies" { 0x51 } else { 0x52 });
                            self.emit_lget(r_tmp);
                            self.emit_i64_const(0);
                            self.code.push(0x52);
                            self.code.push(if op == "And" { 0x71 } else { 0x72 });
                            self.code.push(0xAD);
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                            self.code.push(match op.as_str() {
                                "Eq" => 0x51,
                                "Ne" => 0x52,
                                "Lt" => 0x53,
                                "ULt" => 0x54,
                                "Gt" => 0x55,
                                "UGt" => 0x56,
                                "Le" => 0x57,
                                "ULe" => 0x58,
                                "Ge" => 0x59,
                                _ => 0x5A,
                            });
                            self.code.push(0xAD); // i64.extend_i32_u
                        }
                        other => return Err(format!("unsupported MIR Wasm binop `{}`", other)),
                    }
                    self.emit_set_val(*dst, WasmTy::I64)?;
                }
            }
            MirInst::AllocRecord { dst, record, fields, .. } => {
                let rfs = self
                    .meta
                    .records
                    .get(record)
                    .ok_or_else(|| format!("missing record `{}` in Wasm MIR", record))?;
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((rfs.len().max(1) * 8) as i32);
                self.emit_lset(ptr);
                for (fname, fval) in fields {
                    let (fidx, (_, fty)) = rfs
                        .iter()
                        .enumerate()
                        .find(|(_, (n, _))| n == fname)
                        .ok_or_else(|| format!("missing field `{}` on `{}`", fname, record))?;
                    let wty = ty_to_wasm(fty, &self.meta.aliases);
                    self.emit_get_val_as(*fval, wty)?;
                    self.emit_store_slot_to_ptr_local(ptr, (fidx * 8) as u32, wty);
                }
                self.emit_lget(ptr);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::FieldLoad { dst, target, field, .. } => {
                let rn = self
                    .val_record_names
                    .get(target)
                    .ok_or_else(|| "Wasm MIR FieldLoad missing record type".to_string())?;
                let rfs = self.meta.records.get(rn).unwrap();
                let (fidx, (_, fty)) = rfs
                    .iter()
                    .enumerate()
                    .find(|(_, (n, _))| n == field)
                    .unwrap();
                let wty = ty_to_wasm(fty, &self.meta.aliases);
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*target, WasmTy::I64)?;
                self.emit_lset(ptr);
                self.emit_load_slot_from_ptr_local(ptr, (fidx * 8) as u32, wty);
                self.emit_set_val(*dst, wty)?;
            }
            MirInst::FieldStore { dst, target, field, val } => {
                let rn = self
                    .val_record_names
                    .get(target)
                    .ok_or_else(|| "Wasm MIR FieldStore missing record type".to_string())?;
                let rfs = self.meta.records.get(rn).unwrap();
                let n = rfs.len();
                let fidx = rfs.iter().position(|(n, _)| n == field).unwrap();
                let old_p = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*target, WasmTy::I64)?;
                self.emit_lset(old_p);
                let new_p = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((n.max(1) * 8) as i32);
                self.emit_lset(new_p);
                for (i, (_, fty)) in rfs.iter().enumerate() {
                    let wty = ty_to_wasm(fty, &self.meta.aliases);
                    if i == fidx {
                        self.emit_get_val_as(*val, wty)?;
                    } else {
                        self.emit_load_slot_from_ptr_local(old_p, (i * 8) as u32, wty);
                    }
                    self.emit_store_slot_to_ptr_local(new_p, (i * 8) as u32, wty);
                }
                self.emit_lget(new_p);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::AllocTuple { dst, elems } => {
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((elems.len() * 8) as i32);
                self.emit_lset(ptr);
                for (i, el) in elems.iter().enumerate() {
                    let wty = self.val_wasm_ty(*el);
                    self.emit_get_val_as(*el, wty)?;
                    self.emit_store_slot_to_ptr_local(ptr, (i * 8) as u32, wty);
                }
                self.emit_lget(ptr);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::TupleLoad { dst, target, index, .. } => {
                let wty = self
                    .val_tuple_elem_tys
                    .get(target)
                    .and_then(|v| v.get(*index).copied())
                    .unwrap_or(WasmTy::I64);
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*target, WasmTy::I64)?;
                self.emit_lset(ptr);
                self.emit_load_slot_from_ptr_local(ptr, (*index * 8) as u32, wty);
                self.emit_set_val(*dst, wty)?;
            }
            MirInst::AllocEnum { dst, enum_name, variant, fields } => {
                let tag = self.resolve_enum_tag(enum_name, variant)?;
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(((1 + fields.len()) * 8) as i32);
                self.emit_lset(ptr);
                self.emit_i64_const(tag);
                self.emit_store_slot_to_ptr_local(ptr, 0, WasmTy::I64);
                for (i, fv) in fields.iter().enumerate() {
                    let wty = self.val_wasm_ty(*fv);
                    self.emit_get_val_as(*fv, wty)?;
                    self.emit_store_slot_to_ptr_local(ptr, ((1 + i) * 8) as u32, wty);
                }
                self.emit_lget(ptr);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::EnumTagEq { dst, target, variant } => {
                let en = self
                    .val_enum_names
                    .get(target)
                    .cloned()
                    .ok_or_else(|| "Wasm MIR EnumTagEq missing enum type".to_string())?;
                let tag = self.resolve_enum_tag(&en, variant)?;
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*target, WasmTy::I64)?;
                self.emit_lset(ptr);
                self.emit_load_slot_from_ptr_local(ptr, 0, WasmTy::I64);
                self.emit_i64_const(tag);
                self.code.push(0x51); // i64.eq
                self.code.push(0xAD); // i64.extend_i32_u
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::EnumFieldLoad { dst, target, index, .. } => {
                let wty = self.val_wasm_ty(*dst);
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*target, WasmTy::I64)?;
                self.emit_lset(ptr);
                self.emit_load_slot_from_ptr_local(ptr, ((1 + *index) * 8) as u32, wty);
                self.emit_set_val(*dst, wty)?;
            }
            MirInst::AllocList { dst, elems } => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_lset(hdr);
                let cap = elems.len().max(4);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((cap * 8) as i32);
                self.emit_lset(data);
                self.emit_i64_const(elems.len() as i64);
                self.emit_store_slot_to_ptr_local(hdr, 0, WasmTy::I64);
                self.emit_i64_const(cap as i64);
                self.emit_store_slot_to_ptr_local(hdr, 8, WasmTy::I64);
                self.emit_lget(data);
                self.emit_store_slot_to_ptr_local(hdr, 16, WasmTy::I64);
                for (i, el) in elems.iter().enumerate() {
                    let ety = self.emit_get_val(*el)?;
                    self.emit_pack_to_i64_bits(ety);
                    self.emit_store_slot_to_ptr_local(data, (i * 8) as u32, WasmTy::I64);
                }
                self.emit_lget(hdr);
                self.emit_set_val(*dst, WasmTy::I64)?;
            }
            MirInst::LoadIndex { dst, target, index, proved_in_bounds } => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*target, WasmTy::I64)?;
                self.emit_lset(hdr);
                let idx_v = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*index, WasmTy::I64)?;
                self.emit_lset(idx_v);
                if !*proved_in_bounds {
                    self.emit_lget(idx_v);
                    self.emit_load_slot_from_ptr_local(hdr, 0, WasmTy::I64);
                    self.code.push(0x5A); // i64.ge_u (covers negative & >= len!)
                    self.emit_trap_if_top_i32();
                }
                self.emit_load_slot_from_ptr_local(hdr, 16, WasmTy::I64);
                self.emit_lget(idx_v);
                self.emit_i64_const(3);
                self.code.push(0x86); // shl 3
                self.code.push(0x7C); // add
                self.code.push(0xA7); // i32.wrap_i64
                self.code.extend_from_slice(&[0x29, 0x00, 0x00]); // i64.load
                let ety = self
                    .val_list_elem_ty
                    .get(target)
                    .copied()
                    .unwrap_or(WasmTy::I64);
                self.emit_unpack_from_i64_bits(ety);
                self.emit_set_val(*dst, ety)?;
            }
            MirInst::StoreIndex { target, index, val, proved_in_bounds } => {
                let hdr = self.alloc_temp(WasmTy::I64);
                if let Some(&(ptr_idx, _)) = self.inout_param_slots.get(target) {
                    self.emit_load_slot_from_ptr_local(ptr_idx, 0, WasmTy::I64);
                } else {
                    let &(slot_idx, _) = self
                        .slot_locals
                        .get(target)
                        .ok_or_else(|| format!("MIR Wasm StoreIndex missing slot `{}`", target))?;
                    self.emit_lget(slot_idx);
                }
                self.emit_lset(hdr);
                let idx_v = self.alloc_temp(WasmTy::I64);
                self.emit_get_val_as(*index, WasmTy::I64)?;
                self.emit_lset(idx_v);
                if !*proved_in_bounds {
                    self.emit_lget(idx_v);
                    self.emit_load_slot_from_ptr_local(hdr, 0, WasmTy::I64);
                    self.code.push(0x5A); // i64.ge_u
                    self.emit_trap_if_top_i32();
                }
                let vbits = self.alloc_temp(WasmTy::I64);
                let vt = self.emit_get_val(*val)?;
                self.emit_pack_to_i64_bits(vt);
                self.emit_lset(vbits);
                self.emit_load_slot_from_ptr_local(hdr, 16, WasmTy::I64);
                self.emit_lget(idx_v);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.code.push(0xA7); // i32.wrap_i64
                self.emit_lget(vbits);
                self.code.extend_from_slice(&[0x37, 0x00, 0x00]); // i64.store
            }
            MirInst::Call { dst, callee, args, .. } => {
                if callee == "__mir_assert" && args.len() == 1 {
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    self.code.push(0x50); // i64.eqz -> 1 if false
                    self.emit_trap_if_top_i32();
                    self.emit_i64_const(0);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if callee == "len" && args.len() == 1 {
                    // Both List (`[len, cap, data]`) and Text (`[len, bytes...]`) store length at offset 0!
                    let ptr = self.alloc_temp(WasmTy::I64);
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    self.emit_lset(ptr);
                    self.emit_load_slot_from_ptr_local(ptr, 0, WasmTy::I64);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if callee == "push" && args.len() == 2 {
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    let ety = self.emit_get_val(args[1])?;
                    self.emit_pack_to_i64_bits(ety);
                    self.emit_call(self.rt.list_push);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if callee == "buf_new" && args.is_empty() {
                    let empty_off = *self
                        .meta
                        .string_offsets
                        .get("")
                        .ok_or_else(|| "missing interned empty string for Wasm MIR buf_new".to_string())?;
                    let cell = self.alloc_temp(WasmTy::I64);
                    self.emit_alloc_bytes(8);
                    self.emit_lset(cell);
                    self.emit_i64_const(empty_off as i64);
                    self.emit_store_slot_to_ptr_local(cell, 0, WasmTy::I64);
                    self.emit_lget(cell);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if callee == "buf_push_str" && args.len() == 2 {
                    let cell = self.alloc_temp(WasmTy::I64);
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    self.emit_lset(cell);
                    self.emit_load_slot_from_ptr_local(cell, 0, WasmTy::I64);
                    self.emit_get_val_as(args[1], WasmTy::I64)?;
                    self.emit_call(self.rt.str_concat);
                    self.emit_store_slot_to_ptr_local(cell, 0, WasmTy::I64);
                    self.emit_i64_const(0);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if callee == "buf_finish" && args.len() == 1 {
                    let cell = self.alloc_temp(WasmTy::I64);
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    self.emit_lset(cell);
                    self.emit_load_slot_from_ptr_local(cell, 0, WasmTy::I64);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if callee == "str_concat" && args.len() == 2 {
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    self.emit_get_val_as(args[1], WasmTy::I64)?;
                    self.emit_call(self.rt.str_concat);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if callee == "text_eq" && args.len() == 2 {
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    self.emit_get_val_as(args[1], WasmTy::I64)?;
                    self.emit_call(self.rt.str_eq);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if matches!(
                    callee.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                ) && args.len() == 2
                {
                    self.emit_get_val_as(args[0], WasmTy::I64)?;
                    self.emit_get_val_as(args[1], WasmTy::I64)?;
                    self.code.push(match callee.as_str() {
                        "wrapping_add" => 0x7C,
                        "wrapping_sub" => 0x7D,
                        _ => 0x7E,
                    });
                    if let Some((bits, signed)) = self.mfn.val_int_widths.get(dst).copied()
                        && bits < 64
                    {
                        self.emit_normalize_int_bits(bits, signed);
                    }
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if matches!(callee.as_str(), "__mir_to_int" | "float_to_int") && args.len() == 1 {
                    let got = self.emit_get_val(args[0])?;
                    if got == WasmTy::F64 {
                        self.code.push(0xB0); // i64.trunc_f64_s
                    }
                    self.emit_set_val(*dst, WasmTy::I64)?;
                    return Ok(());
                }
                if matches!(callee.as_str(), "__mir_to_float" | "int_to_float") && args.len() == 1 {
                    let got = self.emit_get_val(args[0])?;
                    if got == WasmTy::I64 {
                        self.code.push(0xB9); // f64.convert_i64_s
                    }
                    self.emit_set_val(*dst, WasmTy::F64)?;
                    return Ok(());
                }

                let csig = self
                    .sigs
                    .get(callee)
                    .ok_or_else(|| format!("unknown callee `{}` in Wasm MIR", callee))?;
                let wbs = self.mfn.call_inout_writebacks.get(dst);
                let mut writebacks: Vec<(String, u32, WasmTy)> = Vec::new();
                for (idx, a) in args.iter().enumerate() {
                    let is_io = csig.param_is_inout.get(idx).copied().unwrap_or(false);
                    if is_io {
                        let (_, slot_name) = wbs
                            .and_then(|list| list.iter().find(|(i, _)| *i == idx))
                            .ok_or_else(|| {
                                format!("missing Wasm MIR inout writeback for `{}` arg {}", callee, idx)
                            })?;
                        let val_ty = csig
                            .param_taut_tys
                            .get(idx)
                            .map(|t| ty_to_wasm(t, &self.meta.aliases))
                            .unwrap_or(WasmTy::I64);
                        let cell = self.alloc_temp(WasmTy::I64);
                        self.emit_alloc_bytes(8);
                        self.emit_lset(cell);
                        self.emit_get_val_as(*a, val_ty)?;
                        self.emit_store_slot_to_ptr_local(cell, 0, val_ty);
                        self.emit_lget(cell);
                        writebacks.push((slot_name.clone(), cell, val_ty));
                    } else {
                        let pty = csig.params[idx];
                        self.emit_get_val_as(*a, pty)?;
                    }
                }
                self.emit_call(csig.idx);
                if let Some(rty) = csig.ret {
                    self.emit_set_val(*dst, rty)?;
                } else {
                    self.emit_i64_const(0);
                    self.emit_set_val(*dst, WasmTy::I64)?;
                }
                for (slot_name, cell, val_ty) in writebacks {
                    self.emit_load_slot_from_ptr_local(cell, 0, val_ty);
                    if let Some(&(ptr_idx, wb, _, is_float)) = self.addr_backed_locals.get(&slot_name) {
                        let target_ty = if is_float { WasmTy::F64 } else { WasmTy::I64 };
                        if val_ty != target_ty {
                            if let Some(conv) = conversion(val_ty, target_ty) {
                                self.code.push(conv);
                            }
                        }
                        let vtmp = self.alloc_temp(target_ty);
                        self.emit_lset(vtmp);
                        self.emit_lget(ptr_idx);
                        self.code.push(0xA7); // i32.wrap_i64
                        self.emit_lget(vtmp);
                        self.emit_raw_mem_store_op(wb, is_float)?;
                    } else if let Some(&(ptr_idx, _)) = self.inout_param_slots.get(&slot_name) {
                        self.emit_store_slot_to_ptr_local(ptr_idx, 0, val_ty);
                    } else if let Some(&(slot_idx, sty)) = self.slot_locals.get(&slot_name) {
                        if val_ty != sty {
                            if let Some(conv) = conversion(val_ty, sty) {
                                self.code.push(conv);
                            }
                        }
                        self.emit_lset(slot_idx);
                    }
                }
            }
            other => return Err(format!("unsupported MIR inst in Wasm32 lowering: {:?}", other)),
        }
        Ok(())
    }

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
pub(super) fn try_compile_wasm_fn_from_mir(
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
