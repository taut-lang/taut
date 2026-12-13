//! Progressive Single-Source `taut-mir` -> LLVM AOT Codegen (`mir_lower.rs`).
//!
//! Lowers verified `taut_mir::MirFunction` SSA/CFG directly into LLVM 22 IR, reusing
//! MIR-level proof annotations (`proved_no_overflow`, `proved_in_bounds`, `stack_promoted`,
//! `is_last_use_move`, `proved_no_overflow_vals`), exact integer widths (`val_int_widths`),
//! and per-value source line numbers (`val_lines`) without re-lowering from the AST.
//!
//! Strictly fail-closed: any function containing types, attributes, or `MirInst` variants
//! outside the verified MIR-to-LLVM subset returns `None` and transparently falls back to
//! `LlvmFnGen::emit_sync_fn`.

use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{BasicBlock, MirFunction, MirInst, MirTerminator, MirType, MirVal};

/// Summary statistics for progressive MIR -> LLVM AOT lowering (used by diagnostics & tests).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MirLlvmLoweringStats {
    pub lowered_from_mir: Vec<String>,
    pub fallback_to_ast: Vec<String>,
}

fn is_mir_llvm_ptr_elem_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() && name == "CVoid" => true,
        _ => is_mir_llvm_scalar_ty(ty, alias_bases),
    }
}

fn is_mir_llvm_scalar_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Tuple(elems, _) if elems.is_empty() => true,
        TypeExpr::Named { name, args, .. } if (name == "Ptr" || name == "MutPtr") && args.len() == 1 => {
            is_mir_llvm_ptr_elem_ty(&args[0], alias_bases)
        }
        TypeExpr::Named { name, args, .. } if args.is_empty() => matches!(
            name.as_str(),
            "Int"
                | "Int64"
                | "ISize"
                | "Int32"
                | "Int16"
                | "Int8"
                | "UInt64"
                | "USize"
                | "UInt32"
                | "UInt16"
                | "UInt8"
                | "Byte"
                | "Bool"
                | "Float"
                | "Float64"
                | "Unit"
                | "CStr"
        ),
        _ => false,
    }
}

fn is_mir_text_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_alias_ty(ty, alias_bases),
        TypeExpr::Named { ref name, ref args, .. } if args.is_empty() && name == "Text"
    )
}

fn is_mir_llvm_sig_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    is_mir_llvm_scalar_ty(ty, alias_bases) || is_mir_text_ty(ty, alias_bases)
}

fn is_pure_scalar_record(
    rname: &str,
    records: &BTreeMap<String, LlvmRecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    let Some(lay) = records.get(rname) else {
        return false;
    };
    lay.c_layout.is_none()
        && lay.rc_mask == 0
        && !lay.fields.is_empty()
        && lay
            .fields
            .iter()
            .all(|fld| is_mir_llvm_scalar_ty(&fld.ty, alias_bases))
}

fn is_local_prim_list_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
            matches!(
                resolve_alias_ty(&args[0], alias_bases),
                TypeExpr::Named { ref name, ref args, .. }
                    if args.is_empty()
                        && matches!(
                            name.as_str(),
                            "Int"
                                | "Int64"
                                | "ISize"
                                | "Int32"
                                | "Int16"
                                | "Int8"
                                | "UInt64"
                                | "USize"
                                | "UInt32"
                                | "UInt16"
                                | "UInt8"
                                | "Byte"
                                | "Bool"
                                | "Float"
                                | "Float64"
                        )
            )
        }
        _ => false,
    }
}

fn ty_allowed_in_mir_body(
    ty: &TypeExpr,
    records: &BTreeMap<String, LlvmRecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    if is_mir_llvm_sig_ty(ty, alias_bases) || is_local_prim_list_ty(ty, alias_bases) {
        return true;
    }
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Tuple(elems, _)
            if !elems.is_empty()
                && elems.iter().all(|et| is_mir_llvm_scalar_ty(et, alias_bases)) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if name == "Option"
                && args.len() == 1
                && is_mir_llvm_scalar_ty(&args[0], alias_bases) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if name == "Result"
                && args.len() == 2
                && is_mir_llvm_scalar_ty(&args[0], alias_bases)
                && is_mir_llvm_scalar_ty(&args[1], alias_bases) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if args.is_empty() && is_pure_scalar_record(&name, records, alias_bases) =>
        {
            true
        }
        _ => false,
    }
}

fn expr_uses_only_mir_llvm_types(
    e: &Expr,
    records: &BTreeMap<String, LlvmRecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::Ident(_) => true,
        ExprKind::Tuple(elems) => elems
            .iter()
            .all(|el| expr_uses_only_mir_llvm_types(el, records, alias_bases)),
        ExprKind::TupleIndex { target, .. } => {
            expr_uses_only_mir_llvm_types(target, records, alias_bases)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_uses_only_mir_llvm_types(scrutinee, records, alias_bases)
                && arms.iter().all(|a| {
                    a.guard
                        .as_ref()
                        .is_none_or(|g| expr_uses_only_mir_llvm_types(g, records, alias_bases))
                        && expr_uses_only_mir_llvm_types(&a.body, records, alias_bases)
                })
        }
        ExprKind::Unary { expr, .. } => expr_uses_only_mir_llvm_types(expr, records, alias_bases),
        ExprKind::Binary { left, right, .. } => {
            expr_uses_only_mir_llvm_types(left, records, alias_bases)
                && expr_uses_only_mir_llvm_types(right, records, alias_bases)
        }
        ExprKind::Cast { expr, ty } => {
            let cast_ok = match resolve_alias_ty(ty, alias_bases) {
                TypeExpr::Named { name, args, .. }
                    if (name == "Ptr" || name == "MutPtr") && args.len() == 1 =>
                {
                    is_mir_llvm_ptr_elem_ty(&args[0], alias_bases)
                }
                TypeExpr::Named { name, args, .. } if args.is_empty() => matches!(
                    name.as_str(),
                    "Int"
                        | "Int64"
                        | "ISize"
                        | "Int32"
                        | "Int16"
                        | "Int8"
                        | "UInt64"
                        | "USize"
                        | "UInt32"
                        | "UInt16"
                        | "UInt8"
                        | "Byte"
                        | "Bool"
                        | "Float"
                        | "Float64"
                        | "CStr"
                ),
                _ => false,
            };
            cast_ok && expr_uses_only_mir_llvm_types(expr, records, alias_bases)
        }
        ExprKind::TryCast { expr, ty } => {
            let cast_ok = match resolve_alias_ty(ty, alias_bases) {
                TypeExpr::Named { name, args, .. } if args.is_empty() => matches!(
                    name.as_str(),
                    "Int"
                        | "Int64"
                        | "ISize"
                        | "Int32"
                        | "Int16"
                        | "Int8"
                        | "UInt64"
                        | "USize"
                        | "UInt32"
                        | "UInt16"
                        | "UInt8"
                        | "Byte"
                ),
                _ => false,
            };
            cast_ok && expr_uses_only_mir_llvm_types(expr, records, alias_bases)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_uses_only_mir_llvm_types(cond, records, alias_bases)
                && block_uses_only_mir_llvm_types(then_block, records, alias_bases)
                && else_branch
                    .as_ref()
                    .is_none_or(|eb| expr_uses_only_mir_llvm_types(eb, records, alias_bases))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) => {
            block_uses_only_mir_llvm_types(b, records, alias_bases)
        }
        ExprKind::Call { callee, args, .. } => {
            let callee_ok = match &callee.kind {
                ExprKind::Ident(_) => true,
                ExprKind::Field { target, .. } => matches!(target.kind, ExprKind::Ident(_)),
                _ => false,
            };
            callee_ok
                && args
                    .iter()
                    .all(|a| expr_uses_only_mir_llvm_types(&a.value, records, alias_bases))
        }
        ExprKind::RecordLit { name, fields, .. } => {
            is_pure_scalar_record(name, records, alias_bases)
                && fields
                    .iter()
                    .all(|(_, v)| expr_uses_only_mir_llvm_types(v, records, alias_bases))
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_uses_only_mir_llvm_types(base, records, alias_bases)
                && fields
                    .iter()
                    .all(|(_, v)| expr_uses_only_mir_llvm_types(v, records, alias_bases))
        }
        ExprKind::Field { target, .. } => {
            expr_uses_only_mir_llvm_types(target, records, alias_bases)
        }
        ExprKind::List(elems) => elems
            .iter()
            .all(|el| expr_uses_only_mir_llvm_types(el, records, alias_bases)),
        ExprKind::Index { target, index } => {
            !matches!(index.kind, ExprKind::Range { .. })
                && expr_uses_only_mir_llvm_types(target, records, alias_bases)
                && expr_uses_only_mir_llvm_types(index, records, alias_bases)
        }
        _ => false,
    }
}

fn block_uses_only_mir_llvm_types(
    blk: &Block,
    records: &BTreeMap<String, LlvmRecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    for st in &blk.stmts {
        let ok = match st {
            Stmt::Let { ty, value, .. } => {
                ty.as_ref()
                    .is_none_or(|t| ty_allowed_in_mir_body(t, records, alias_bases))
                    && expr_uses_only_mir_llvm_types(value, records, alias_bases)
            }
            Stmt::LetTuple { ty, value, .. } => {
                let ty_ok = ty.as_ref().is_none_or(|t| match resolve_alias_ty(t, alias_bases) {
                    TypeExpr::Tuple(ts, _) => ts
                        .iter()
                        .all(|et| is_mir_llvm_scalar_ty(et, alias_bases)),
                    _ => false,
                });
                ty_ok && expr_uses_only_mir_llvm_types(value, records, alias_bases)
            }
            Stmt::Assign { target, value, .. } => {
                expr_uses_only_mir_llvm_types(target, records, alias_bases)
                    && expr_uses_only_mir_llvm_types(value, records, alias_bases)
            }
            Stmt::Return { value, .. } => value
                .as_ref()
                .is_none_or(|v| expr_uses_only_mir_llvm_types(v, records, alias_bases)),
            Stmt::Expr { expr, .. } => expr_uses_only_mir_llvm_types(expr, records, alias_bases),
            Stmt::While { cond, body, .. } => {
                expr_uses_only_mir_llvm_types(cond, records, alias_bases)
                    && block_uses_only_mir_llvm_types(body, records, alias_bases)
            }
            Stmt::For {
                iter,
                step,
                body,
                ..
            } => {
                let iter_ok = match &iter.kind {
                    ExprKind::Range { start, end, .. } => {
                        expr_uses_only_mir_llvm_types(start, records, alias_bases)
                            && expr_uses_only_mir_llvm_types(end, records, alias_bases)
                    }
                    _ => false,
                };
                let step_ok = step
                    .as_ref()
                    .is_none_or(|s| expr_uses_only_mir_llvm_types(s, records, alias_bases));
                iter_ok && step_ok && block_uses_only_mir_llvm_types(body, records, alias_bases)
            }
            Stmt::Mutate { body, .. } | Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                block_uses_only_mir_llvm_types(body, records, alias_bases)
            }
            Stmt::Break { value, .. } => value
                .as_ref()
                .is_none_or(|v| expr_uses_only_mir_llvm_types(v, records, alias_bases)),
            Stmt::Continue { .. } | Stmt::Ghost { .. } => true,
            Stmt::Assert { cond, proof, .. } => {
                if proof.is_some() || matches!(cond.kind, ExprKind::Block(_)) {
                    true
                } else {
                    expr_uses_only_mir_llvm_types(cond, records, alias_bases)
                }
            }
        };
        if !ok {
            return false;
        }
    }
    blk.tail
        .as_ref()
        .is_none_or(|t| expr_uses_only_mir_llvm_types(t, records, alias_bases))
}

pub(super) struct MirLlvmLowerer<'a> {
    pub(super) mfn: &'a MirFunction,
    pub(super) f: &'a FnDecl,
    pub(super) alias_bases: &'a BTreeMap<String, TypeExpr>,
    pub(super) records: &'a BTreeMap<String, LlvmRecordLayout>,
    pub(super) fn_metas: &'a BTreeMap<String, LlvmFnMeta>,
    pub(super) enum_tags: &'a BTreeMap<String, i64>,
    pub(super) syscall_map: &'a BTreeMap<String, &'static str>,
    pub(super) extern_fns: &'a BTreeMap<String, ExternFnDecl>,
    pub(super) rodata_arrays: &'a BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
    pub(super) sret_pod_fns: &'a BTreeMap<String, LlvmRecordLayout>,
    pub(super) opt_unboxed_fns: &'a BTreeSet<String>,
    pub(super) checked_overflow: bool,
    pub(super) trace_active: bool,
    pub(super) no_cow_active: bool,
    pub(super) ret_is_text: bool,
    pub(super) tmp_seq: usize,
    pub(super) lbl_seq: usize,
    pub(super) entry_allocas: String,
    pub(super) local_slots: BTreeMap<String, String>,
    pub(super) val_operands: BTreeMap<MirVal, String>,
    pub(super) const_text_globals: BTreeMap<MirVal, String>,
    pub(super) val_record_names: BTreeMap<MirVal, String>,
    pub(super) local_record_names: BTreeMap<String, String>,
    /// Stack-allocated pure-scalar non-escaping tuples (`AllocTuple` -> `TupleLoad`).
    pub(super) val_tuple_elem_tys: BTreeMap<MirVal, Vec<MirType>>,
    pub(super) local_tuple_elem_tys: BTreeMap<String, Vec<MirType>>,
    /// Stack-allocated pure-scalar non-escaping enums (`AllocEnum` -> `EnumTagEq` / `EnumFieldLoad`).
    pub(super) val_enum_names: BTreeMap<MirVal, String>,
    pub(super) local_enum_names: BTreeMap<String, String>,
    /// Per-enum max payload slot count across reachable `AllocEnum` instructions.
    pub(super) enum_max_arities: BTreeMap<String, usize>,
    /// Owned local `List[Int | Bool | Float]` slots allocated once outside loops (may self-push
    /// in-place via `xs = push(xs, v)` even inside loops), guaranteed non-escaping so every
    /// `Return` emits a balanced `@__tn_rc_dec`.
    pub(super) owned_list_locals: BTreeSet<String>,
    pub(super) val_is_list: BTreeSet<MirVal>,
    pub(super) val_list_elem_ty: BTreeMap<MirVal, MirType>,
    pub(super) local_list_elem_ty: BTreeMap<String, MirType>,
    /// Owned heap-allocated `Text` locals (from `str_concat` or `Text`-returning calls) stored once
    /// outside loops and released cleanly at every `Return`.
    pub(super) owned_text_locals: BTreeSet<String>,
    /// Fresh heap `Text` SSA values moved directly into `Return(Some(v))` with zero local binding.
    pub(super) direct_return_heap_text: BTreeSet<MirVal>,
    /// Intermediate fresh heap `Text` SSA values (e.g. `a ++ "-"`) consumed solely inside their
    /// defining block and dropped immediately after their last use (`(bb_id, inst_idx) -> vals`).
    pub(super) temp_heap_text_drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>>,
    /// Constant integer values of `MirInst::ConstInt` instructions for switch-chain folding.
    pub(super) const_ints: BTreeMap<MirVal, i64>,
    /// Source local name for `MirInst::LoadLocal` values (for switch-chain scrutinee matching).
    pub(super) load_local_names: BTreeMap<MirVal, String>,
    /// Reachable CFG predecessor counts per block id (for safe switch-chain absorption).
    pub(super) block_pred_counts: BTreeMap<u32, usize>,
    /// Blocks absorbed into a predecessor's LLVM `switch i64` jump table.
    pub(super) skipped_switch_blocks: BTreeSet<u32>,
    pub(super) inferred_val_ty: BTreeMap<MirVal, MirType>,
    pub(super) local_scalar_tys: BTreeMap<String, MirType>,
    /// D-37: Address-taken scalar local slots (`slot -> (width_bytes, signed, is_float)`).
    pub(super) addr_taken_locals: BTreeMap<String, (u8, bool, bool)>,
}

impl<'a> MirLlvmLowerer<'a> {
    pub(super) fn eff_val_ty(&self, v: MirVal, fallback: MirType) -> MirType {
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

    pub(super) fn fresh_tmp(&mut self) -> String {
        let id = self.tmp_seq;
        self.tmp_seq += 1;
        format!("%mt{}", id)
    }

    pub(super) fn fresh_lbl(&mut self, prefix: &str) -> String {
        let id = self.lbl_seq;
        self.lbl_seq += 1;
        format!("m_{}_{}", prefix, id)
    }

    pub(super) fn val_reg(&self, v: MirVal) -> String {
        self.val_operands
            .get(&v)
            .cloned()
            .unwrap_or_else(|| format!("%mv_{}", v.0))
    }

    pub(super) fn val_is_aggregate(&self, v: &MirVal) -> bool {
        self.val_record_names.contains_key(v)
            || self.val_is_list.contains(v)
            || self.val_tuple_elem_tys.contains_key(v)
            || self.val_enum_names.contains_key(v)
    }

    pub(super) fn resolve_enum_tag_id(&self, enum_name: &str, variant: &str) -> i64 {
        let qk = format!("{}.{}", enum_name, variant);
        if let Some(&t) = self.enum_tags.get(&qk) {
            return t;
        }
        if let Some(&t) = self.enum_tags.get(variant) {
            return t;
        }
        match variant {
            "None" | "Err" => 0,
            "Some" | "Ok" => 1,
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

    pub(super) fn val_line(&self, v: MirVal) -> usize {
        self.mfn
            .val_lines
            .get(&v)
            .copied()
            .filter(|&l| l > 0)
            .map(|l| l as usize)
            .unwrap_or(self.f.span.line)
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
                    MirTerminator::Branch {
                        then_bb, else_bb, ..
                    } => vec![then_bb.0, else_bb.0],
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

    /// Strict fail-closed pre-validation of all reachable blocks & instructions.
    fn check_eligibility(&mut self, reachable: &[usize]) -> bool {
        if reachable.is_empty() {
            return false;
        }
        // Inout parameters must refer to valid pure-scalar parameters (never aggregates or Text).
        if self.mfn.inout_params.iter().any(|&idx| {
            idx >= self.f.params.len()
                || !self.f.params[idx].is_inout
                || !is_mir_llvm_scalar_ty(&self.f.params[idx].ty, self.alias_bases)
        }) {
            return false;
        }
        let loop_blocks: BTreeSet<u32> = self
            .mfn
            .loops
            .iter()
            .flat_map(|lp| lp.loop_blocks.iter().map(|b| b.0))
            .collect();

        // Seed parameter scalar/Text types so `LoadLocal` knows `Text` parameters immediately.
        for p in &self.f.params {
            if is_mir_text_ty(&p.ty, self.alias_bases) {
                self.local_scalar_tys.insert(p.name.clone(), MirType::Text);
            } else if is_float_type_expr(&p.ty, self.alias_bases) {
                self.local_scalar_tys.insert(p.name.clone(), MirType::Float);
            }
        }

        // Map `LoadLocal` values to their source local slot name so we can verify consuming `xs = push(xs, v)`.
        let mut load_source_local: BTreeMap<MirVal, String> = BTreeMap::new();
        for &bi in reachable {
            for inst in &self.mfn.blocks[bi].insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst {
                    load_source_local.insert(*dst, name.clone());
                }
            }
        }

        // Track value kinds (`Record(name)`, `Tuple`, `Enum`, `List`, `Text`, scalar) until fixed point.
        let mut push_result_owner: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut changed = true;
        let mut iters = 0usize;
        while changed && iters < 10 {
            changed = false;
            iters += 1;
            for &bi in reachable {
                let bb = &self.mfn.blocks[bi];
                for inst in &bb.insts {
                    match inst {
                        MirInst::ConstText { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Text) != Some(MirType::Text) {
                                changed = true;
                            }
                        }
                        MirInst::ConstCStr { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int) {
                                changed = true;
                            }
                        }
                        MirInst::AllocRecord { dst, record, .. } => {
                            if !is_pure_scalar_record(record, self.records, self.alias_bases) {
                                return false;
                            }
                            if self
                                .val_record_names
                                .insert(*dst, record.clone())
                                .as_deref()
                                != Some(record.as_str())
                            {
                                changed = true;
                            }
                        }
                        MirInst::FieldStore { dst, target, .. } => {
                            if let Some(rn) = self.val_record_names.get(target).cloned() {
                                if self.val_record_names.insert(*dst, rn.clone()).as_deref()
                                    != Some(rn.as_str())
                                {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::AllocList { dst, elems } => {
                            if loop_blocks.contains(&bb.id.0) {
                                return false;
                            }
                            if self.val_is_list.insert(*dst) {
                                changed = true;
                            }
                            let elem_ty = elems
                                .first()
                                .map(|el| self.eff_val_ty(*el, MirType::Int))
                                .map(|t| if t == MirType::Float { MirType::Float } else { MirType::Int })
                                .unwrap_or(MirType::Int);
                            if !self.val_list_elem_ty.contains_key(dst) {
                                self.val_list_elem_ty.insert(*dst, elem_ty);
                                changed = true;
                            }
                        }
                        MirInst::AllocTuple { dst, elems } => {
                            let etys: Vec<MirType> = elems
                                .iter()
                                .map(|el| self.eff_val_ty(*el, MirType::Int))
                                .collect();
                            if self.val_tuple_elem_tys.get(dst) != Some(&etys) {
                                self.val_tuple_elem_tys.insert(*dst, etys);
                                changed = true;
                            }
                        }
                        MirInst::TupleLoad { dst, target, index, .. } => {
                            if let Some(etys) = self.val_tuple_elem_tys.get(target)
                                && let Some(&ety) = etys.get(*index)
                                && ety != MirType::Any
                                && self.inferred_val_ty.insert(*dst, ety) != Some(ety)
                            {
                                changed = true;
                            }
                        }
                        MirInst::AllocEnum { dst, enum_name, fields, .. } => {
                            let entry = self.enum_max_arities.entry(enum_name.clone()).or_insert(0);
                            if fields.len() > *entry {
                                *entry = fields.len();
                            }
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
                        MirInst::Call { dst, callee, args, ty } => {
                            if callee == "push" && args.len() == 2 {
                                if let Some(src_local) = load_source_local.get(&args[0]).cloned()
                                    && self.owned_list_locals.contains(&src_local)
                                {
                                    if self.val_is_list.insert(*dst) {
                                        changed = true;
                                    }
                                    if push_result_owner.insert(*dst, src_local.clone()).as_deref()
                                        != Some(src_local.as_str())
                                    {
                                        changed = true;
                                    }
                                    let et = self.eff_val_ty(args[1], MirType::Int);
                                    if et == MirType::Float {
                                        if self.local_list_elem_ty.insert(src_local, MirType::Float)
                                            != Some(MirType::Float)
                                        {
                                            changed = true;
                                        }
                                        if self.val_list_elem_ty.insert(*dst, MirType::Float)
                                            != Some(MirType::Float)
                                        {
                                            changed = true;
                                        }
                                    }
                                }
                            } else if (callee == "str_concat" && args.len() == 2)
                                || (callee == "buf_finish" && args.len() == 1)
                            {
                                if self.inferred_val_ty.insert(*dst, MirType::Text)
                                    != Some(MirType::Text)
                                {
                                    changed = true;
                                }
                            } else if callee == "buf_new" || callee == "buf_push_str" {
                                if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int) {
                                    changed = true;
                                }
                            } else if callee == "len" || callee == "text_eq" || callee == "__mir_to_int" {
                                if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int) {
                                    changed = true;
                                }
                            } else if callee == "__mir_to_float" {
                                if self.inferred_val_ty.insert(*dst, MirType::Float) != Some(MirType::Float) {
                                    changed = true;
                                }
                            } else if let Some(meta) = self.fn_metas.get(callee) {
                                if meta
                                    .ret_ty
                                    .as_ref()
                                    .is_some_and(|rt| is_mir_text_ty(rt, self.alias_bases))
                                {
                                    if self.inferred_val_ty.insert(*dst, MirType::Text)
                                        != Some(MirType::Text)
                                    {
                                        changed = true;
                                    }
                                } else if *ty != MirType::Any
                                    && self.inferred_val_ty.insert(*dst, ty.base_kind())
                                        != Some(ty.base_kind())
                                {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            if let Some(rn) = self.val_record_names.get(val).cloned() {
                                if self.local_record_names.insert(name.clone(), rn.clone()).as_deref()
                                    != Some(rn.as_str())
                                {
                                    changed = true;
                                }
                            }
                            if let Some(etys) = self.val_tuple_elem_tys.get(val).cloned() {
                                if self.local_tuple_elem_tys.get(name) != Some(&etys) {
                                    self.local_tuple_elem_tys.insert(name.clone(), etys);
                                    changed = true;
                                }
                            }
                            if let Some(en) = self.val_enum_names.get(val).cloned() {
                                if self.local_enum_names.insert(name.clone(), en.clone()).as_deref()
                                    != Some(en.as_str())
                                {
                                    changed = true;
                                }
                            }
                            if self.val_is_list.contains(val) {
                                if self.owned_list_locals.insert(name.clone()) {
                                    changed = true;
                                }
                                if let Some(&ety) = self.val_list_elem_ty.get(val)
                                    && self.local_list_elem_ty.insert(name.clone(), ety) != Some(ety)
                                {
                                    changed = true;
                                }
                            } else if !self.val_is_aggregate(val) {
                                let vty = self.eff_val_ty(*val, MirType::Any);
                                if vty != MirType::Any
                                    && self.local_scalar_tys.insert(name.clone(), vty) != Some(vty)
                                {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            if let Some(rn) = self.local_record_names.get(name).cloned() {
                                if self.val_record_names.insert(*dst, rn.clone()).as_deref()
                                    != Some(rn.as_str())
                                {
                                    changed = true;
                                }
                            }
                            if let Some(etys) = self.local_tuple_elem_tys.get(name).cloned() {
                                if self.val_tuple_elem_tys.get(dst) != Some(&etys) {
                                    self.val_tuple_elem_tys.insert(*dst, etys);
                                    changed = true;
                                }
                            }
                            if let Some(en) = self.local_enum_names.get(name).cloned() {
                                if self.val_enum_names.insert(*dst, en.clone()).as_deref()
                                    != Some(en.as_str())
                                {
                                    changed = true;
                                }
                            }
                            if self.owned_list_locals.contains(name) {
                                if self.val_is_list.insert(*dst) {
                                    changed = true;
                                }
                                if let Some(&ety) = self.local_list_elem_ty.get(name)
                                    && self.val_list_elem_ty.insert(*dst, ety) != Some(ety)
                                {
                                    changed = true;
                                }
                            } else if let Some(&sty) = self.local_scalar_tys.get(name) {
                                if self.inferred_val_ty.insert(*dst, sty) != Some(sty) {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::LoadIndex { dst, target, .. } => {
                            if self.val_is_list.contains(target) {
                                let ety = self
                                    .val_list_elem_ty
                                    .get(target)
                                    .copied()
                                    .unwrap_or(MirType::Int);
                                if self.inferred_val_ty.insert(*dst, ety) != Some(ety) {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::FieldLoad {
                            dst, target, field, ..
                        } => {
                            if let Some(rn) = self.val_record_names.get(target)
                                && let Some(lay) = self.records.get(rn)
                                && let Some(fl) = lay.fields.iter().find(|fl| fl.name == *field)
                            {
                                let fty = if is_float_type_expr(&fl.ty, self.alias_bases) {
                                    MirType::Float
                                } else {
                                    MirType::Int
                                };
                                if self.inferred_val_ty.insert(*dst, fty) != Some(fty) {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::BinOp {
                            dst,
                            op,
                            lhs,
                            rhs,
                            ty,
                            ..
                        } => {
                            let lt = self.eff_val_ty(*lhs, *ty);
                            let rt = self.eff_val_ty(*rhs, *ty);
                            let res_ty = match op.as_str() {
                                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge"
                                | "ULt" | "ULe" | "UGt" | "UGe"
                                | "And" | "Or" | "Implies" => MirType::Bool,
                                "Concat" if lt == MirType::Text || rt == MirType::Text => MirType::Text,
                                _ => lt.unify(rt),
                            };
                            if res_ty != MirType::Any
                                && self.inferred_val_ty.insert(*dst, res_ty) != Some(res_ty)
                            {
                                changed = true;
                            }
                        }
                        MirInst::AddrOfLocal { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int)
                            {
                                changed = true;
                            }
                        }
                        MirInst::MemLoad {
                            dst,
                            is_float,
                            is_bool,
                            ..
                        } => {
                            let ty = if *is_bool {
                                MirType::Bool
                            } else if *is_float {
                                MirType::Float
                            } else {
                                MirType::Int
                            };
                            if self.inferred_val_ty.insert(*dst, ty) != Some(ty) {
                                changed = true;
                            }
                        }
                        _ => {}
                    }
                }
                let edge_targets: Vec<(u32, &[MirVal])> = match &bb.term {
                    MirTerminator::Jump { target, args } => vec![(target.0, args.as_slice())],
                    MirTerminator::Branch {
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                        ..
                    } => vec![
                        (then_bb.0, then_args.as_slice()),
                        (else_bb.0, else_args.as_slice()),
                    ],
                    MirTerminator::Return(_) | MirTerminator::Unreachable => Vec::new(),
                };
                for (tgt_id, args) in edge_targets {
                    if let Some(tbb) = self.mfn.blocks.iter().find(|b| b.id.0 == tgt_id) {
                        for (bp, arg) in tbb.params.iter().zip(args.iter()) {
                            if let Some(rn) = self.val_record_names.get(arg).cloned() {
                                if self.val_record_names.insert(bp.val, rn.clone()).as_deref()
                                    != Some(rn.as_str())
                                {
                                    changed = true;
                                }
                            }
                            if let Some(etys) = self.val_tuple_elem_tys.get(arg).cloned() {
                                if self.val_tuple_elem_tys.get(&bp.val) != Some(&etys) {
                                    self.val_tuple_elem_tys.insert(bp.val, etys);
                                    changed = true;
                                }
                            }
                            if let Some(en) = self.val_enum_names.get(arg).cloned() {
                                if self.val_enum_names.insert(bp.val, en.clone()).as_deref()
                                    != Some(en.as_str())
                                {
                                    changed = true;
                                }
                            }
                            if !self.val_is_aggregate(arg) {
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
        }

        // Verify every instruction & terminator in every reachable block, tracking exact ownership of
        // heap lists and heap `Text` values to guarantee zero leaks (`live_objects == 0`).
        let mut list_alloc_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut list_init_store_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut push_vals_consumed: BTreeSet<MirVal> = BTreeSet::new();
        let mut buf_new_cnt = 0usize;
        let mut buf_finish_cnt = 0usize;
        let mut fresh_heap_text_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut heap_text_def_pos: BTreeMap<MirVal, (u32, usize)> = BTreeMap::new();
        let mut heap_text_use_locs: BTreeMap<MirVal, Vec<(u32, usize)>> = BTreeMap::new();
        let mut heap_text_store_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut heap_text_val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
        let mut heap_text_stored_vals: BTreeSet<MirVal> = BTreeSet::new();

        for &bi in reachable {
            let bb = &self.mfn.blocks[bi];
            for bp in &bb.params {
                let is_scalar = matches!(
                    self.eff_val_ty(bp.val, bp.ty),
                    MirType::Int | MirType::Bool | MirType::Float | MirType::Unit | MirType::Text
                );
                let is_stack_agg = self.val_record_names.contains_key(&bp.val)
                    || self.val_tuple_elem_tys.contains_key(&bp.val)
                    || self.val_enum_names.contains_key(&bp.val);
                if !is_scalar && !is_stack_agg {
                    return false;
                }
            }
            for (inst_idx, inst) in bb.insts.iter().enumerate() {
                for u in taut_mir::verify::inst_uses(inst) {
                    *heap_text_val_uses.entry(u).or_insert(0) += 1;
                    heap_text_use_locs.entry(u).or_default().push((bb.id.0, inst_idx));
                }
                match inst {
                    MirInst::ConstInt { .. }
                    | MirInst::ConstFloat { .. }
                    | MirInst::ConstBool { .. }
                    | MirInst::ConstText { .. }
                    | MirInst::ConstCStr { .. }
                    | MirInst::ConstUnit { .. }
                    | MirInst::RcMove { .. }
                    | MirInst::Trap { .. } => {}
                    MirInst::AddrOfLocal {
                        name,
                        width_bytes,
                        signed,
                        is_float,
                        ..
                    } => {
                        if (*is_float && *width_bytes == 4)
                            || self.local_record_names.contains_key(name)
                            || self.local_tuple_elem_tys.contains_key(name)
                            || self.local_enum_names.contains_key(name)
                            || self.owned_list_locals.contains(name)
                            || self.owned_text_locals.contains(name)
                        {
                            return false;
                        }
                        self.addr_taken_locals
                            .insert(name.clone(), (*width_bytes, *signed, *is_float));
                    }
                    MirInst::MemLoad {
                        ptr,
                        width_bytes,
                        is_float,
                        ..
                    } => {
                        if (*is_float && *width_bytes == 4) || self.val_is_aggregate(ptr) {
                            return false;
                        }
                    }
                    MirInst::MemStore {
                        ptr,
                        val,
                        width_bytes,
                        is_float,
                        ..
                    } => {
                        if (*is_float && *width_bytes == 4)
                            || self.val_is_aggregate(ptr)
                            || self.val_is_aggregate(val)
                        {
                            return false;
                        }
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        let is_scalar = matches!(
                            self.eff_val_ty(*dst, *ty),
                            MirType::Int | MirType::Bool | MirType::Float | MirType::Unit | MirType::Text
                        );
                        if !is_scalar
                            && !self.local_record_names.contains_key(name)
                            && !self.local_tuple_elem_tys.contains_key(name)
                            && !self.local_enum_names.contains_key(name)
                            && !self.owned_list_locals.contains(name)
                        {
                            return false;
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if self.val_is_list.contains(val) {
                            if list_alloc_vals.contains(val) {
                                let cnt = list_init_store_counts.entry(name.clone()).or_insert(0);
                                *cnt += 1;
                                if *cnt > 1 || loop_blocks.contains(&bb.id.0) {
                                    return false;
                                }
                            } else if push_result_owner.get(val).map(|s| s.as_str()) == Some(name.as_str()) {
                                // Consuming self-update `xs = push(xs, v)` keeps exact single ownership!
                                push_vals_consumed.insert(*val);
                            } else {
                                return false;
                            }
                        } else if fresh_heap_text_vals.contains(val) {
                            // Fresh heap Text must be stored once outside loops into a dedicated owned local.
                            if loop_blocks.contains(&bb.id.0) {
                                return false;
                            }
                            let cnt = heap_text_store_counts.entry(name.clone()).or_insert(0);
                            *cnt += 1;
                            if *cnt > 1 {
                                return false;
                            }
                            self.owned_text_locals.insert(name.clone());
                            heap_text_stored_vals.insert(*val);
                        } else if self.owned_text_locals.contains(name) {
                            // Reject overwriting an owned heap-Text slot (would leak previous value).
                            return false;
                        }
                    }
                    MirInst::UnaryOp { op, operand, ty, .. } => {
                        let op_ty = self.eff_val_ty(*operand, *ty);
                        let ok = match (op.as_str(), op_ty) {
                            ("Neg", MirType::Int | MirType::Float) => true,
                            ("Not", MirType::Bool | MirType::Int) => true,
                            ("BitNot", MirType::Int) => true,
                            _ => false,
                        };
                        if !ok {
                            return false;
                        }
                    }
                    MirInst::BinOp {
                        dst,
                        op,
                        lhs,
                        rhs,
                        ty,
                        ..
                    } => {
                        if self.val_is_aggregate(lhs) || self.val_is_aggregate(rhs) {
                            return false;
                        }
                        let lt = self.eff_val_ty(*lhs, *ty);
                        let rt = self.eff_val_ty(*rhs, *ty);
                        if lt == MirType::Text || rt == MirType::Text {
                            if lt != MirType::Text || rt != MirType::Text {
                                return false;
                            }
                            match op.as_str() {
                                "Eq" | "Ne" => {}
                                "Concat" => {
                                    if loop_blocks.contains(&bb.id.0) {
                                        return false;
                                    }
                                    fresh_heap_text_vals.insert(*dst);
                                    heap_text_def_pos.insert(*dst, (bb.id.0, inst_idx));
                                }
                                _ => return false,
                            }
                        } else {
                            if !matches!(lt, MirType::Int | MirType::Bool | MirType::Float)
                                || !matches!(rt, MirType::Int | MirType::Bool | MirType::Float)
                            {
                                return false;
                            }
                            let op_ok = match op.as_str() {
                                "Add" | "Sub" | "Mul" | "Div" | "Lt" | "Le" | "Gt" | "Ge" | "Eq"
                                | "Ne" => true,
                                "UDiv" | "UMod" | "UShr" | "ULt" | "ULe" | "UGt" | "UGe"
                                | "Mod" | "BitAnd" | "BitOr" | "BitXor" | "Shl" | "Shr" => {
                                    lt != MirType::Float && rt != MirType::Float
                                }
                                "And" | "Or" | "Implies" => {
                                    lt != MirType::Float && rt != MirType::Float
                                }
                                _ => false,
                            };
                            if !op_ok {
                                return false;
                            }
                        }
                    }
                    MirInst::CastInt { bits, .. } => {
                        if !matches!(*bits, 8 | 16 | 32 | 64) {
                            return false;
                        }
                    }
                    MirInst::AllocRecord { record, fields, .. } => {
                        let Some(lay) = self.records.get(record) else {
                            return false;
                        };
                        if !is_pure_scalar_record(record, self.records, self.alias_bases) {
                            return false;
                        }
                        if fields.len() != lay.fields.len() {
                            return false;
                        }
                    }
                    MirInst::FieldLoad { target, field, .. } => {
                        let Some(rn) = self.val_record_names.get(target) else {
                            return false;
                        };
                        let Some(lay) = self.records.get(rn) else {
                            return false;
                        };
                        if !lay.fields.iter().any(|fl| fl.name == *field) {
                            return false;
                        }
                    }
                    MirInst::FieldStore {
                        target, field, val, ..
                    } => {
                        let Some(rn) = self.val_record_names.get(target) else {
                            return false;
                        };
                        let Some(lay) = self.records.get(rn) else {
                            return false;
                        };
                        if !lay.fields.iter().any(|fl| fl.name == *field) {
                            return false;
                        }
                        if self.val_is_aggregate(val)
                            || self.eff_val_ty(*val, MirType::Any) == MirType::Text
                        {
                            return false;
                        }
                    }
                    MirInst::AllocTuple { elems, .. } => {
                        if elems.is_empty()
                            || elems.iter().any(|el| {
                                self.val_is_aggregate(el)
                                    || !matches!(
                                        self.eff_val_ty(*el, MirType::Any),
                                        MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
                                    )
                            })
                        {
                            return false;
                        }
                    }
                    MirInst::TupleLoad { target, index, .. } => {
                        let Some(etys) = self.val_tuple_elem_tys.get(target) else {
                            return false;
                        };
                        if *index >= etys.len() {
                            return false;
                        }
                    }
                    MirInst::AllocEnum { fields, .. } => {
                        if fields.iter().any(|fv| {
                            self.val_is_aggregate(fv)
                                || !matches!(
                                    self.eff_val_ty(*fv, MirType::Any),
                                    MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
                                )
                        }) {
                            return false;
                        }
                    }
                    MirInst::EnumTagEq { target, .. } => {
                        if !self.val_enum_names.contains_key(target) {
                            return false;
                        }
                    }
                    MirInst::EnumFieldLoad { target, index, .. } => {
                        let Some(en) = self.val_enum_names.get(target) else {
                            return false;
                        };
                        let max_a = self.enum_max_arities.get(en).copied().unwrap_or(0);
                        if *index >= max_a {
                            return false;
                        }
                    }
                    MirInst::AllocList { dst, elems } => {
                        let expected_ety = self
                            .val_list_elem_ty
                            .get(dst)
                            .copied()
                            .unwrap_or(MirType::Int);
                        if elems.iter().any(|el| {
                            let et = self.eff_val_ty(*el, MirType::Any);
                            match expected_ety {
                                MirType::Float => et != MirType::Float,
                                _ => !matches!(et, MirType::Int | MirType::Bool),
                            }
                        }) {
                            return false;
                        }
                        list_alloc_vals.insert(*dst);
                    }
                    MirInst::LoadIndex { target, index, .. } => {
                        if !self.val_is_list.contains(target)
                            || !self
                                .mfn
                                .val_types
                                .get(index)
                                .copied()
                                .is_some_and(MirType::is_int_like)
                        {
                            return false;
                        }
                    }
                    MirInst::StoreIndex {
                        target, index, val, ..
                    } => {
                        let expected_ety = self
                            .local_list_elem_ty
                            .get(target)
                            .copied()
                            .unwrap_or(MirType::Int);
                        let vt = self.eff_val_ty(*val, MirType::Any);
                        let val_ok = match expected_ety {
                            MirType::Float => vt == MirType::Float,
                            _ => matches!(vt, MirType::Int | MirType::Bool),
                        };
                        if !self.owned_list_locals.contains(target)
                            || !self
                                .mfn
                                .val_types
                                .get(index)
                                .copied()
                                .is_some_and(MirType::is_int_like)
                            || !val_ok
                        {
                            return false;
                        }
                    }
                    MirInst::Call {
                        dst,
                        callee,
                        args,
                        ty,
                    } => {
                        if callee == "__mir_assert" && args.len() == 1 {
                            continue;
                        }
                        if matches!(
                            callee.as_str(),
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
                            if self.val_is_aggregate(&args[0]) {
                                return false;
                            }
                            continue;
                        }
                        if callee == "len" && args.len() == 1 {
                            let is_list_or_text = self.val_is_list.contains(&args[0])
                                || self.eff_val_ty(args[0], MirType::Any) == MirType::Text;
                            if !is_list_or_text {
                                return false;
                            }
                            continue;
                        }
                        if callee == "buf_new" && args.is_empty() {
                            if loop_blocks.contains(&bb.id.0) {
                                return false;
                            }
                            buf_new_cnt += 1;
                            continue;
                        }
                        if callee == "buf_push_str" && args.len() == 2 {
                            if self.val_is_aggregate(&args[0])
                                || self.eff_val_ty(args[1], MirType::Any) != MirType::Text
                            {
                                return false;
                            }
                            continue;
                        }
                        if callee == "buf_finish" && args.len() == 1 {
                            if loop_blocks.contains(&bb.id.0) || self.val_is_aggregate(&args[0]) {
                                return false;
                            }
                            buf_finish_cnt += 1;
                            fresh_heap_text_vals.insert(*dst);
                            heap_text_def_pos.insert(*dst, (bb.id.0, inst_idx));
                            continue;
                        }
                        if callee == "str_concat" && args.len() == 2 {
                            if loop_blocks.contains(&bb.id.0)
                                || self.eff_val_ty(args[0], MirType::Any) != MirType::Text
                                || self.eff_val_ty(args[1], MirType::Any) != MirType::Text
                            {
                                return false;
                            }
                            fresh_heap_text_vals.insert(*dst);
                            heap_text_def_pos.insert(*dst, (bb.id.0, inst_idx));
                            continue;
                        }
                        if callee == "text_eq" && args.len() == 2 {
                            if self.eff_val_ty(args[0], MirType::Any) != MirType::Text
                                || self.eff_val_ty(args[1], MirType::Any) != MirType::Text
                            {
                                return false;
                            }
                            continue;
                        }
                        if callee == "push" && args.len() == 2 {
                            let Some(owner) = push_result_owner.get(dst) else {
                                return false;
                            };
                            let expected_ety = self
                                .local_list_elem_ty
                                .get(owner)
                                .copied()
                                .unwrap_or(MirType::Int);
                            let vt = self.eff_val_ty(args[1], MirType::Any);
                            let elem_ok = match expected_ety {
                                MirType::Float => vt == MirType::Float,
                                _ => matches!(vt, MirType::Int | MirType::Bool),
                            };
                            if !elem_ok || self.val_is_aggregate(&args[1]) {
                                return false;
                            }
                            continue;
                        }
                        if let Some((tname, _)) = taut_mir::parse_rodata_load_callee(callee)
                            && args.len() == 1
                            && self.rodata_arrays.contains_key(tname)
                        {
                            if self.val_is_aggregate(&args[0]) {
                                return false;
                            }
                            continue;
                        }
                        if matches!(
                            callee.as_str(),
                            "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                        ) && args.len() == 2
                        {
                            if args.iter().any(|a| self.val_is_aggregate(a)) {
                                return false;
                            }
                            continue;
                        }
                        if matches!(
                            callee.as_str(),
                            "__mir_to_int" | "__mir_to_float" | "float_to_int" | "int_to_float"
                        ) && args.len() == 1
                        {
                            if self.val_is_aggregate(&args[0]) {
                                return false;
                            }
                            continue;
                        }
                        if self.extern_fns.contains_key(callee)
                            || self.syscall_map.contains_key(callee)
                            || self.sret_pod_fns.contains_key(callee)
                            || self.opt_unboxed_fns.contains(callee)
                        {
                            return false;
                        }
                        let Some(meta) = self.fn_metas.get(callee) else {
                            return false;
                        };
                        let ret_is_text_call = meta
                            .ret_ty
                            .as_ref()
                            .is_some_and(|rt| is_mir_text_ty(rt, self.alias_bases));
                        if (meta.returns_rc && !ret_is_text_call)
                            || meta.param_tys.len() != args.len()
                            || meta
                                .param_tys
                                .iter()
                                .any(|pt| !is_mir_llvm_sig_ty(pt, self.alias_bases))
                            || meta
                                .ret_ty
                                .as_ref()
                                .is_some_and(|rt| !is_mir_llvm_sig_ty(rt, self.alias_bases))
                        {
                            return false;
                        }
                        if ret_is_text_call {
                            if loop_blocks.contains(&bb.id.0) {
                                return false;
                            }
                            fresh_heap_text_vals.insert(*dst);
                            heap_text_def_pos.insert(*dst, (bb.id.0, inst_idx));
                        }
                        if meta.params_inout.iter().any(|&io| io) {
                            let Some(wbs) = self.mfn.call_inout_writebacks.get(dst) else {
                                return false;
                            };
                            for (pidx, &is_io) in meta.params_inout.iter().enumerate() {
                                if !is_io {
                                    continue;
                                }
                                let Some((_, slot_name)) =
                                    wbs.iter().find(|(i, _)| *i == pidx)
                                else {
                                    return false;
                                };
                                if self.local_record_names.contains_key(slot_name)
                                    || self.local_tuple_elem_tys.contains_key(slot_name)
                                    || self.local_enum_names.contains_key(slot_name)
                                    || self.owned_list_locals.contains(slot_name)
                                    || self.owned_text_locals.contains(slot_name)
                                    || self.local_scalar_tys.get(slot_name) == Some(&MirType::Text)
                                {
                                    return false;
                                }
                            }
                        }
                        if !matches!(
                            ty,
                            MirType::Int
                                | MirType::Bool
                                | MirType::Float
                                | MirType::Unit
                                | MirType::Text
                        ) {
                            return false;
                        }
                        if args.iter().any(|a| self.val_is_aggregate(a)) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            match &bb.term {
                MirTerminator::Jump { args, .. } => {
                    if args
                        .iter()
                        .any(|a| self.val_is_list.contains(a) || fresh_heap_text_vals.contains(a))
                    {
                        return false;
                    }
                }
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    if then_bb == else_bb && (!then_args.is_empty() || !else_args.is_empty()) {
                        return false;
                    }
                    if then_args
                        .iter()
                        .chain(else_args.iter())
                        .any(|a| self.val_is_list.contains(a) || fresh_heap_text_vals.contains(a))
                    {
                        return false;
                    }
                }
                MirTerminator::Return(Some(v)) => {
                    if self.val_is_aggregate(v) {
                        return false;
                    }
                    if fresh_heap_text_vals.contains(v) {
                        *heap_text_val_uses.entry(*v).or_insert(0) += 1;
                        self.direct_return_heap_text.insert(*v);
                    }
                }
                MirTerminator::Return(None) | MirTerminator::Unreachable => {}
            }
        }

        // Every allocated list must be stored once into its tracked owned local, and every `push`
        // result must be stored back into its owning list slot (zero leaked list handles).
        if !list_alloc_vals.is_empty() && self.owned_list_locals.len() != list_alloc_vals.len() {
            return false;
        }
        if push_vals_consumed.len() != push_result_owner.len() || buf_new_cnt != buf_finish_cnt {
            return false;
        }
        // Every fresh heap `Text` must be EITHER:
        // 1. Stored once into an owned local (dropped at every `Return`), OR
        // 2. Directly returned (`Return(Some(v))`) with zero other uses, OR
        // 3. A single-block temporary (e.g. `(a ++ "-") ++ b`) used only within its defining block,
        //    automatically dropped via `@__tn_rc_dec` right after its final use instruction!
        for fv in &fresh_heap_text_vals {
            let stored = heap_text_stored_vals.contains(fv);
            let direct_ret = self.direct_return_heap_text.contains(fv);
            let uses = heap_text_val_uses.get(fv).copied().unwrap_or(0);
            if stored && !direct_ret && uses == 1 {
                continue;
            }
            if !stored && direct_ret && uses == 1 && self.ret_is_text {
                continue;
            }
            if !stored && !direct_ret {
                if let Some(&(def_bb, def_idx)) = heap_text_def_pos.get(fv) {
                    let locs = heap_text_use_locs.get(fv).map(|v| v.as_slice()).unwrap_or(&[]);
                    if locs.iter().all(|&(ubb, _)| ubb == def_bb) {
                        let last_idx = locs.iter().map(|&(_, ii)| ii).max().unwrap_or(def_idx);
                        self.temp_heap_text_drops_after_inst
                            .entry((def_bb, last_idx))
                            .or_default()
                            .push(*fv);
                        continue;
                    }
                }
            }
            return false;
        }
        true
    }
}

/// Attempts single-source `taut-mir` -> LLVM 22 IR emission for `f`.
/// Returns `Ok(Some(llvm_fn_ir))` if `f` is within the verified MIR lowering subset,
/// or `Ok(None)` (strictly fail-closed) to fall back to `LlvmFnGen::emit_sync_fn`.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_emit_sync_fn_from_mir(
    f: &FnDecl,
    mfn: &MirFunction,
    export_external: bool,
    cg: &mut LlvmFnGen<'_>,
) -> Result<Option<String>, String> {
    if f.is_async
        || cg.debug_sp_id.is_some()
        || f.attrs.iter().any(|a| {
            matches!(
                a.name.as_str(),
                "mem.arena"
                    | "codegen.musttail"
                    | "musttail"
                    | "codegen.link_section"
                    | "codegen.naked"
                    | "codegen.used"
            )
        })
        || llvm_fn_is_preemptible(f)
        || ((f.name == "main" || f.is_test) && cg.has_drops)
        || cg.sret_pod_fns.contains_key(&f.name)
        || cg.opt_unboxed_fns.contains(&f.name)
        || cg
            .non_escaping_pod_params
            .iter()
            .any(|(fn_name, _)| fn_name == &f.name)
    {
        return Ok(None);
    }

    if f.params
        .iter()
        .any(|p| !is_mir_llvm_sig_ty(&p.ty, cg.alias_bases))
    {
        return Ok(None);
    }
    if f.ret_ty
        .as_ref()
        .is_some_and(|rt| !is_mir_llvm_sig_ty(rt, cg.alias_bases))
    {
        return Ok(None);
    }
    if !block_uses_only_mir_llvm_types(&f.body, cg.records, cg.alias_bases) {
        return Ok(None);
    }

    let ret_is_text = f
        .ret_ty
        .as_ref()
        .is_some_and(|rt| is_mir_text_ty(rt, cg.alias_bases));

    let skip_trace_attr = f
        .attrs
        .iter()
        .any(|a| matches!(a.name.as_str(), "mem.no_heap" | "mem.fip" | "inline"));
    let trace_active = cg.enable_trace && !f.name.starts_with("__") && !skip_trace_attr;
    let no_cow_active = !cg.no_runtime && (mfn.is_no_cow || f.attrs.iter().any(|a| a.name == "mem.no_cow"));

    let mut lowerer = MirLlvmLowerer {
        mfn,
        f,
        alias_bases: cg.alias_bases,
        records: cg.records,
        fn_metas: cg.fn_metas,
        enum_tags: cg.enum_tags,
        syscall_map: cg.syscall_map,
        extern_fns: cg.extern_fns,
        rodata_arrays: cg.rodata_arrays,
        sret_pod_fns: cg.sret_pod_fns,
        opt_unboxed_fns: cg.opt_unboxed_fns,
        checked_overflow: cg.checked_overflow,
        trace_active,
        no_cow_active,
        ret_is_text,
        tmp_seq: 0,
        lbl_seq: 0,
        entry_allocas: String::new(),
        local_slots: BTreeMap::new(),
        val_operands: BTreeMap::new(),
        const_text_globals: BTreeMap::new(),
        val_record_names: BTreeMap::new(),
        local_record_names: BTreeMap::new(),
        val_tuple_elem_tys: BTreeMap::new(),
        local_tuple_elem_tys: BTreeMap::new(),
        val_enum_names: BTreeMap::new(),
        local_enum_names: BTreeMap::new(),
        enum_max_arities: BTreeMap::new(),
        owned_list_locals: BTreeSet::new(),
        val_is_list: BTreeSet::new(),
        val_list_elem_ty: BTreeMap::new(),
        local_list_elem_ty: BTreeMap::new(),
        owned_text_locals: BTreeSet::new(),
        direct_return_heap_text: BTreeSet::new(),
        temp_heap_text_drops_after_inst: BTreeMap::new(),
        const_ints: BTreeMap::new(),
        load_local_names: BTreeMap::new(),
        block_pred_counts: BTreeMap::new(),
        skipped_switch_blocks: BTreeSet::new(),
        inferred_val_ty: BTreeMap::new(),
        local_scalar_tys: BTreeMap::new(),
        addr_taken_locals: BTreeMap::new(),
    };

    let reachable = lowerer.compute_reachable_blocks();
    if !lowerer.check_eligibility(&reachable) {
        return Ok(None);
    }

    // Pre-populate scalar constant operands, intern immortal string globals, and compute block pred counts.
    for &bi in &reachable {
        let bb = &mfn.blocks[bi];
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    lowerer.val_operands.insert(*dst, val.to_string());
                    lowerer.const_ints.insert(*dst, *val);
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    lowerer.load_local_names.insert(*dst, name.clone());
                }
                MirInst::ConstFloat { dst, val } => {
                    lowerer
                        .val_operands
                        .insert(*dst, (val.to_bits() as i64).to_string());
                }
                MirInst::ConstBool { dst, val } => {
                    lowerer
                        .val_operands
                        .insert(*dst, if *val { "1" } else { "0" }.to_string());
                }
                MirInst::ConstUnit { dst } => {
                    lowerer.val_operands.insert(*dst, "0".to_string());
                }
                MirInst::ConstText { dst, val } => {
                    let gname = cg.intern_string_global(val);
                    lowerer.const_text_globals.insert(*dst, gname);
                }
                MirInst::ConstCStr { dst, bytes } => {
                    let gname = cg.intern_cstr_global(bytes);
                    lowerer.const_text_globals.insert(*dst, gname);
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                *lowerer.block_pred_counts.entry(target.0).or_insert(0) += 1;
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                *lowerer.block_pred_counts.entry(then_bb.0).or_insert(0) += 1;
                *lowerer.block_pred_counts.entry(else_bb.0).or_insert(0) += 1;
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }

    // Allocate entry-block stack slots `%v_<name>_<id>` matching Translation Validation naming!
    let mut all_locals: BTreeSet<String> = mfn.local_types.keys().cloned().collect();
    for (pname, _) in &mfn.params {
        all_locals.insert(pname.clone());
    }
    for &bi in &reachable {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. } => {
                    all_locals.insert(name.clone());
                }
                MirInst::StoreIndex { target, .. } => {
                    all_locals.insert(target.clone());
                }
                _ => {}
            }
        }
    }
    for (_, wbs) in &mfn.call_inout_writebacks {
        for (_, slot_name) in wbs {
            all_locals.insert(slot_name.clone());
        }
    }
    let inout_param_indices: BTreeMap<String, usize> = f
        .params
        .iter()
        .enumerate()
        .filter(|(_, p)| p.is_inout)
        .map(|(i, p)| (p.name.clone(), i))
        .collect();
    for (slot_idx, lname) in all_locals.iter().enumerate() {
        if let Some(&pidx) = inout_param_indices.get(lname) {
            lowerer
                .local_slots
                .insert(lname.clone(), format!("%io_ptr_{}", pidx));
            continue;
        }
        let slot_reg = format!("%v_{}_{}", sanitize(lname), slot_idx);
        lowerer
            .entry_allocas
            .push_str(&format!("  {} = alloca i64\n", slot_reg));
        lowerer.local_slots.insert(lname.clone(), slot_reg);
    }

    // Emit parameter stores (or `inttoptr` for `inout` params) and optional trace push into entry prologue.
    let mut entry_prologue = String::new();
    let mut param_list = Vec::with_capacity(f.params.len());
    let mut param_names: BTreeSet<String> = BTreeSet::new();
    for (i, p) in f.params.iter().enumerate() {
        let pname = format!("%arg_{}", i);
        param_list.push(format!("i64 {}", pname));
        param_names.insert(p.name.clone());
        if p.is_inout {
            entry_prologue.push_str(&format!(
                "  %io_ptr_{} = inttoptr i64 {} to ptr\n",
                i, pname
            ));
        } else if let Some(slot) = lowerer.local_slots.get(&p.name) {
            entry_prologue.push_str(&format!("  store i64 {}, ptr {}\n", pname, slot));
        }
    }
    for lname in &all_locals {
        if !param_names.contains(lname)
            && let Some(slot) = lowerer.local_slots.get(lname)
        {
            entry_prologue.push_str(&format!("  store i64 0, ptr {}\n", slot));
        }
    }
    if no_cow_active {
        let fn_p = cg.emit_cstr_ptr_i64(&f.name);
        entry_prologue.push_str(&std::mem::take(&mut cg.code));
        entry_prologue.push_str(&format!("  call void @taut_no_cow_enter(i64 {})\n", fn_p));
    }
    if trace_active {
        let fn_p = cg.emit_cstr_ptr_i64(&f.name);
        let file_s = cg.source_file_for_span(f.span);
        let file_p = cg.emit_cstr_ptr_i64(&file_s);
        entry_prologue.push_str(&std::mem::take(&mut cg.code));
        entry_prologue.push_str(&format!(
            "  call void @taut_trace_push(i64 {}, i64 {}, i64 {})\n",
            fn_p, file_p, f.span.line
        ));
    }

    // Pass 1: emit each reachable block's instructions + terminators, collecting exact predecessor labels.
    let mut phi_edges: BTreeMap<(u32, usize), Vec<(String, String)>> = BTreeMap::new();
    let mut block_bodies: Vec<(u32, String, String)> = Vec::with_capacity(reachable.len());
    for &bi in &reachable {
        let bb = &mfn.blocks[bi];
        if lowerer.skipped_switch_blocks.contains(&bb.id.0) {
            continue;
        }
        let lbl = if bb.id.0 == 0 {
            "entry".to_string()
        } else {
            format!("bb_{}", bb.id.0)
        };
        let body = lowerer.emit_block_body(bb, lbl.clone(), &mut phi_edges)?;
        block_bodies.push((bb.id.0, lbl, body));
    }

    // Pass 2: assemble final LLVM IR with exact SSA `phi` nodes at every block-param merge!
    let linkage = if (f.name == "main" && !cg.lib_export_mode) || f.is_test || export_external {
        ""
    } else if cg.cross_unit_linkage {
        "hidden "
    } else {
        "internal "
    };
    let mut fn_attrs = String::new();
    if f.attrs.iter().any(|a| a.name == "inline") {
        fn_attrs.push_str(" alwaysinline");
    }
    if cg.target_cpu_attr {
        fn_attrs.push_str(" #0");
    }

    let mut out = String::with_capacity(512);
    out.push_str(&format!(
        "; lowered from single-source taut-mir\ndefine {}i64 @taut_fn_{}({}){} {{\n",
        linkage,
        sanitize(&f.name),
        param_list.join(", "),
        fn_attrs
    ));

    let id_to_bb: BTreeMap<u32, &BasicBlock> = mfn.blocks.iter().map(|b| (b.id.0, b)).collect();
    for (bid, lbl, body) in block_bodies {
        out.push_str(&format!("{}:\n", lbl));
        if bid == 0 {
            out.push_str(&lowerer.entry_allocas);
            out.push_str(&entry_prologue);
        }
        if let Some(bb) = id_to_bb.get(&bid) {
            for (pi, bp) in bb.params.iter().enumerate() {
                let incoming = phi_edges.get(&(bid, pi)).cloned().unwrap_or_default();
                if incoming.is_empty() {
                    return Ok(None);
                }
                let arms: Vec<String> = incoming
                    .iter()
                    .map(|(pred, val)| format!("[ {}, %{} ]", val, pred))
                    .collect();
                out.push_str(&format!(
                    "  %mv_{} = phi i64 {}\n",
                    bp.val.0,
                    arms.join(", ")
                ));
            }
        }
        out.push_str(&body);
    }
    out.push_str("}\n");
    Ok(Some(out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_syntax::parse;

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
    mutate p {
        p.a = p.a + 3
        p.b = p.b * 2
    }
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
        let prog = parse(src).expect("parse mir_lower expanded program");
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
    let s Int32 = a + (5 as Int32)
    let u UInt16 = b + (3 as UInt16)
    (s as Int) + (u as Int)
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
    let n = narrow_arith(10 as Int32, 4 as UInt16)
    let l = list_push_loop(3)
    let g = greet_tag("hi", "taut")
    let g_ok = if g == "hi-taut" && len(g) == 7 { 100 } else { 0 }
    var c = 0
    let before_defer = defer_counter(c)
    // d=30, n=22, l=1+2+10+11+12=36, g_ok=100, before_defer=3, c=10 => 201
    d + n + l + g_ok + before_defer + c
}
"#;
        let prog = parse(src).expect("parse mir_lower wave2 program");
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
}
