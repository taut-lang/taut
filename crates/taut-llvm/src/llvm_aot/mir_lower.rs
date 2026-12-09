//! Progressive Single-Source `taut-mir` -> LLVM AOT Codegen (`mir_lower.rs`).
//!
//! Lowers verified `taut_mir::MirFunction` SSA/CFG directly into LLVM 22 IR, reusing
//! MIR-level proof annotations (`proved_no_overflow`, `proved_in_bounds`, `stack_promoted`,
//! `is_last_use_move`, `proved_no_overflow_vals`) and exact per-value source line numbers
//! (`val_lines`) without re-lowering from the AST.
//!
//! Strictly fail-closed: any function containing types, attributes, or `MirInst` variants
//! outside the verified pure scalar / control-flow / stack-record / local-list subset
//! returns `None` and transparently falls back to `LlvmFnGen::emit_sync_fn`.

use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{BasicBlock, MirFunction, MirInst, MirTerminator, MirType, MirVal};

/// Summary statistics for progressive MIR -> LLVM AOT lowering (used by diagnostics & tests).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MirLlvmLoweringStats {
    pub lowered_from_mir: Vec<String>,
    pub fallback_to_ast: Vec<String>,
}

fn is_pure_i64_scalar_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Tuple(elems, _) if elems.is_empty() => true,
        TypeExpr::Named { name, args, .. } if args.is_empty() => matches!(
            name.as_str(),
            "Int" | "Int64" | "ISize" | "Bool" | "Float" | "Float64" | "Unit"
        ),
        _ => false,
    }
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
            .all(|fld| is_pure_i64_scalar_ty(&fld.ty, alias_bases))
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
                            "Int" | "Int64" | "ISize" | "Bool" | "Float" | "Float64"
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
    if is_pure_i64_scalar_ty(ty, alias_bases) || is_local_prim_list_ty(ty, alias_bases) {
        return true;
    }
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Tuple(elems, _)
            if !elems.is_empty()
                && elems.iter().all(|et| is_pure_i64_scalar_ty(et, alias_bases)) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if name == "Option"
                && args.len() == 1
                && is_pure_i64_scalar_ty(&args[0], alias_bases) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if name == "Result"
                && args.len() == 2
                && is_pure_i64_scalar_ty(&args[0], alias_bases)
                && is_pure_i64_scalar_ty(&args[1], alias_bases) =>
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
            // Allow narrow signed/unsigned casts down to <=32 bits and signed i64 (handled by MirInst::CastInt).
            let cast_ok = match resolve_alias_ty(ty, alias_bases) {
                TypeExpr::Named { name, args, .. } if args.is_empty() => matches!(
                    name.as_str(),
                    "Int" | "Int64" | "ISize" | "Int32" | "UInt32" | "Int16" | "UInt16" | "Int8" | "UInt8" | "Byte"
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
        ExprKind::Block(b) => block_uses_only_mir_llvm_types(b, records, alias_bases),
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
                        .all(|et| is_pure_i64_scalar_ty(et, alias_bases)),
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
            Stmt::Mutate { body, .. } => block_uses_only_mir_llvm_types(body, records, alias_bases),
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
            _ => false,
        };
        if !ok {
            return false;
        }
    }
    blk.tail
        .as_ref()
        .is_none_or(|t| expr_uses_only_mir_llvm_types(t, records, alias_bases))
}

struct MirLlvmLowerer<'a> {
    mfn: &'a MirFunction,
    f: &'a FnDecl,
    alias_bases: &'a BTreeMap<String, TypeExpr>,
    records: &'a BTreeMap<String, LlvmRecordLayout>,
    fn_metas: &'a BTreeMap<String, LlvmFnMeta>,
    enum_tags: &'a BTreeMap<String, i64>,
    syscall_map: &'a BTreeMap<String, &'static str>,
    extern_fns: &'a BTreeMap<String, ExternFnDecl>,
    sret_pod_fns: &'a BTreeMap<String, LlvmRecordLayout>,
    opt_unboxed_fns: &'a BTreeSet<String>,
    checked_overflow: bool,
    trace_active: bool,
    tmp_seq: usize,
    lbl_seq: usize,
    entry_allocas: String,
    local_slots: BTreeMap<String, String>,
    val_operands: BTreeMap<MirVal, String>,
    val_record_names: BTreeMap<MirVal, String>,
    local_record_names: BTreeMap<String, String>,
    /// Stack-allocated pure-scalar non-escaping tuples (`AllocTuple` -> `TupleLoad`).
    val_tuple_elem_tys: BTreeMap<MirVal, Vec<MirType>>,
    local_tuple_elem_tys: BTreeMap<String, Vec<MirType>>,
    /// Stack-allocated pure-scalar non-escaping enums (`AllocEnum` -> `EnumTagEq` / `EnumFieldLoad`).
    val_enum_names: BTreeMap<MirVal, String>,
    local_enum_names: BTreeMap<String, String>,
    /// Per-enum max payload slot count across reachable `AllocEnum` instructions.
    enum_max_arities: BTreeMap<String, usize>,
    /// Owned local `List[Int | Bool | Float]` slots allocated once at function entry / straight-line scope,
    /// guaranteed non-escaping so every `Return` emits a balanced `@__tn_rc_dec`.
    owned_list_locals: BTreeSet<String>,
    val_is_list: BTreeSet<MirVal>,
    val_list_elem_ty: BTreeMap<MirVal, MirType>,
    local_list_elem_ty: BTreeMap<String, MirType>,
    inferred_val_ty: BTreeMap<MirVal, MirType>,
    local_scalar_tys: BTreeMap<String, MirType>,
}

impl<'a> MirLlvmLowerer<'a> {
    fn eff_val_ty(&self, v: MirVal, fallback: MirType) -> MirType {
        if let Some(&t) = self.inferred_val_ty.get(&v) {
            if t != MirType::Any {
                return t;
            }
        }
        if let Some(&t) = self.mfn.val_types.get(&v) {
            if t != MirType::Any {
                return t;
            }
        }
        fallback
    }
    fn fresh_tmp(&mut self) -> String {
        let id = self.tmp_seq;
        self.tmp_seq += 1;
        format!("%mt{}", id)
    }

    fn fresh_lbl(&mut self, prefix: &str) -> String {
        let id = self.lbl_seq;
        self.lbl_seq += 1;
        format!("m_{}_{}", prefix, id)
    }

    fn val_reg(&self, v: MirVal) -> String {
        self.val_operands
            .get(&v)
            .cloned()
            .unwrap_or_else(|| format!("%mv_{}", v.0))
    }

    fn val_is_aggregate(&self, v: &MirVal) -> bool {
        self.val_record_names.contains_key(v)
            || self.val_is_list.contains(v)
            || self.val_tuple_elem_tys.contains_key(v)
            || self.val_enum_names.contains_key(v)
    }

    fn resolve_enum_tag_id(&self, enum_name: &str, variant: &str) -> i64 {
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

    fn val_line(&self, v: MirVal) -> usize {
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
        // Inout parameters must refer to valid pure-scalar parameters (never aggregates).
        if self
            .mfn
            .inout_params
            .iter()
            .any(|&idx| idx >= self.f.params.len() || !self.f.params[idx].is_inout)
        {
            return false;
        }
        let loop_blocks: BTreeSet<u32> = self
            .mfn
            .loops
            .iter()
            .flat_map(|lp| lp.loop_blocks.iter().map(|b| b.0))
            .collect();

        // Track value kinds (`Record(name)` or `List`) across blocks iteratively until fixed point
        // so we reject any escaping/aliased heap list or unknown record cleanly.
        let mut list_store_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut changed = true;
        let mut iters = 0usize;
        while changed && iters < 8 {
            changed = false;
            iters += 1;
            for &bi in reachable {
                let bb = &self.mfn.blocks[bi];
                for inst in &bb.insts {
                    match inst {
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
                                // Avoid unbounded heap list allocation inside loops without loop-scoped cleanup.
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
                            if self.val_list_elem_ty.insert(*dst, elem_ty) != Some(elem_ty) {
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
                            let fty = if *ty != MirType::Any { *ty } else { MirType::Int };
                            if self.inferred_val_ty.insert(*dst, fty) != Some(fty) {
                                changed = true;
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
                                _ => lt.unify(rt),
                            };
                            if res_ty != MirType::Any
                                && self.inferred_val_ty.insert(*dst, res_ty) != Some(res_ty)
                            {
                                changed = true;
                            }
                        }
                        _ => {}
                    }
                }
                // Propagate aggregate/scalar kinds across CFG Jump/Branch block arguments to target block params.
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

        // Verify every instruction & terminator in every reachable block.
        let mut list_alloc_vals: BTreeSet<MirVal> = BTreeSet::new();
        for &bi in reachable {
            let bb = &self.mfn.blocks[bi];
            for bp in &bb.params {
                let is_scalar = matches!(
                    self.eff_val_ty(bp.val, bp.ty),
                    MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
                );
                let is_stack_agg = self.val_record_names.contains_key(&bp.val)
                    || self.val_tuple_elem_tys.contains_key(&bp.val)
                    || self.val_enum_names.contains_key(&bp.val);
                if !is_scalar && !is_stack_agg {
                    return false;
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { .. }
                    | MirInst::ConstFloat { .. }
                    | MirInst::ConstBool { .. }
                    | MirInst::ConstUnit { .. }
                    | MirInst::RcMove { .. } => {}
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        let is_scalar = matches!(
                            self.eff_val_ty(*dst, *ty),
                            MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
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
                            // Only permit storing a freshly-allocated `AllocList` once into one local
                            // (no aliasing `let b = a` and no overwriting an already-owned list slot).
                            if !list_alloc_vals.contains(val) {
                                return false;
                            }
                            let cnt = list_store_counts.entry(name.clone()).or_insert(0);
                            *cnt += 1;
                            if *cnt > 1 || loop_blocks.contains(&bb.id.0) {
                                return false;
                            }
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
                        op, lhs, rhs, ty, ..
                    } => {
                        if self.val_is_aggregate(lhs) || self.val_is_aggregate(rhs) {
                            return false;
                        }
                        let lt = self.eff_val_ty(*lhs, *ty);
                        let rt = self.eff_val_ty(*rhs, *ty);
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
                        if self.val_record_names.contains_key(val) || self.val_is_list.contains(val)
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
                            || self.mfn.val_types.get(index).copied() != Some(MirType::Int)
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
                            || self.mfn.val_types.get(index).copied() != Some(MirType::Int)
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
                        if meta.returns_rc
                            || meta.param_tys.len() != args.len()
                            || meta
                                .param_tys
                                .iter()
                                .any(|pt| !is_pure_i64_scalar_ty(pt, self.alias_bases))
                            || meta
                                .ret_ty
                                .as_ref()
                                .is_some_and(|rt| !is_pure_i64_scalar_ty(rt, self.alias_bases))
                        {
                            return false;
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
                                {
                                    return false;
                                }
                            }
                        }
                        if !matches!(
                            ty,
                            MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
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
                    if args.iter().any(|a| self.val_is_list.contains(a)) {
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
                        .any(|a| self.val_is_list.contains(a))
                    {
                        return false;
                    }
                }
                MirTerminator::Return(Some(v)) => {
                    if self.val_is_aggregate(v) {
                        return false;
                    }
                }
                MirTerminator::Return(None) | MirTerminator::Unreachable => {}
            }
        }

        // Every allocated list must be stored into a tracked owned local so exit cleanup is exact.
        if !list_alloc_vals.is_empty() && self.owned_list_locals.len() != list_alloc_vals.len() {
            return false;
        }
        true
    }

    fn emit_block_body(
        &mut self,
        bb: &BasicBlock,
        mut cur_lbl: String,
        phi_edges: &mut BTreeMap<(u32, usize), Vec<(String, String)>>,
    ) -> Result<String, String> {
        let mut code = String::new();
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { .. }
                | MirInst::ConstFloat { .. }
                | MirInst::ConstBool { .. }
                | MirInst::ConstUnit { .. }
                | MirInst::RcMove { .. } => {}
                MirInst::LoadLocal { dst, name, .. } => {
                    let slot = self
                        .local_slots
                        .get(name)
                        .ok_or_else(|| format!("MIR local `{}` missing slot", name))?;
                    code.push_str(&format!("  %mv_{} = load i64, ptr {}\n", dst.0, slot));
                }
                MirInst::StoreLocal { name, val } => {
                    let slot = self
                        .local_slots
                        .get(name)
                        .ok_or_else(|| format!("MIR local `{}` missing slot", name))?;
                    let vr = self.val_reg(*val);
                    code.push_str(&format!("  store i64 {}, ptr {}\n", vr, slot));
                }
                MirInst::UnaryOp {
                    dst,
                    op,
                    operand,
                    ty,
                } => {
                    let op_r = self.val_reg(*operand);
                    let op_ty = self.eff_val_ty(*operand, *ty);
                    match (op.as_str(), op_ty) {
                        ("Neg", MirType::Float) => {
                            let fv = self.fresh_tmp();
                            let nf = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = bitcast i64 {} to double\n  {} = fneg double {}\n  %mv_{} = bitcast double {} to i64\n",
                                fv, op_r, nf, fv, dst.0, nf
                            ));
                        }
                        ("Neg", _) => {
                            let proved = self.mfn.proved_no_overflow_vals.contains(dst);
                            if self.checked_overflow && !proved {
                                let line = self.val_line(*dst);
                                let ov_tup = self.fresh_tmp();
                                let ov_bit = self.fresh_tmp();
                                let ok_lbl = self.fresh_lbl("neg_ok");
                                let trap_lbl = self.fresh_lbl("neg_trap");
                                code.push_str(&format!(
                                    "  {} = call {{ i64, i1 }} @llvm.ssub.with.overflow.i64(i64 0, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                    ov_tup, op_r, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                                ));
                                cur_lbl = ok_lbl;
                            } else if proved {
                                code.push_str(&format!("  %mv_{} = sub nsw i64 0, {}\n", dst.0, op_r));
                            } else {
                                code.push_str(&format!("  %mv_{} = sub i64 0, {}\n", dst.0, op_r));
                            }
                        }
                        ("Not", _) => {
                            let c = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = icmp eq i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                                c, op_r, dst.0, c
                            ));
                        }
                        ("BitNot", _) => {
                            code.push_str(&format!("  %mv_{} = xor i64 {}, -1\n", dst.0, op_r));
                        }
                        (other, _) => return Err(format!("unsupported MIR unary `{}`", other)),
                    }
                }
                MirInst::BinOp {
                    dst,
                    op,
                    lhs,
                    rhs,
                    ty,
                    proved_no_overflow,
                } => {
                    let lr = self.val_reg(*lhs);
                    let rr = self.val_reg(*rhs);
                    let op_ty = self.eff_val_ty(*lhs, *ty);
                    if op_ty == MirType::Float {
                        let lf = self.fresh_tmp();
                        let rf = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = bitcast i64 {} to double\n  {} = bitcast i64 {} to double\n",
                            lf, lr, rf, rr
                        ));
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" | "Div" => {
                                let fop = match op.as_str() {
                                    "Add" => "fadd",
                                    "Sub" => "fsub",
                                    "Mul" => "fmul",
                                    _ => "fdiv",
                                };
                                let fres = self.fresh_tmp();
                                code.push_str(&format!(
                                    "  {} = {} double {}, {}\n  %mv_{} = bitcast double {} to i64\n",
                                    fres, fop, lf, rf, dst.0, fres
                                ));
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                                let pred = match op.as_str() {
                                    "Eq" => "oeq",
                                    "Ne" => "une",
                                    "Lt" => "olt",
                                    "Le" => "ole",
                                    "Gt" => "ogt",
                                    _ => "oge",
                                };
                                let c = self.fresh_tmp();
                                code.push_str(&format!(
                                    "  {} = fcmp {} double {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                                    c, pred, lf, rf, dst.0, c
                                ));
                            }
                            other => return Err(format!("unsupported MIR float op `{}`", other)),
                        }
                    } else {
                        let line = self.val_line(*dst);
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" => {
                                if self.checked_overflow && !*proved_no_overflow {
                                    let intr = match op.as_str() {
                                        "Add" => "@llvm.sadd.with.overflow.i64",
                                        "Sub" => "@llvm.ssub.with.overflow.i64",
                                        _ => "@llvm.smul.with.overflow.i64",
                                    };
                                    let ov_tup = self.fresh_tmp();
                                    let ov_bit = self.fresh_tmp();
                                    let ok_lbl = self.fresh_lbl("ov_ok");
                                    let trap_lbl = self.fresh_lbl("ov_trap");
                                    code.push_str(&format!(
                                        "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                        ov_tup, intr, lr, rr, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                                    ));
                                    cur_lbl = ok_lbl;
                                } else {
                                    let iop = match op.as_str() {
                                        "Add" => "add",
                                        "Sub" => "sub",
                                        _ => "mul",
                                    };
                                    let fl = if *proved_no_overflow { " nsw" } else { "" };
                                    code.push_str(&format!(
                                        "  %mv_{} = {}{} i64 {}, {}\n",
                                        dst.0, iop, fl, lr, rr
                                    ));
                                }
                            }
                            "Div" | "Mod" => {
                                let is_rem = op == "Mod";
                                if self.checked_overflow && !*proved_no_overflow {
                                    let is_min = self.fresh_tmp();
                                    let is_m1 = self.fresh_tmp();
                                    let bad = self.fresh_tmp();
                                    let ok_lbl = self.fresh_lbl(if is_rem { "rem_ok" } else { "div_ok" });
                                    let trap_lbl =
                                        self.fresh_lbl(if is_rem { "rem_trap" } else { "div_trap" });
                                    code.push_str(&format!(
                                        "  {} = icmp eq i64 {}, {}\n  {} = icmp eq i64 {}, -1\n  {} = and i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                                        is_min, lr, i64::MIN, is_m1, rr, bad, is_min, is_m1, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                                    ));
                                    cur_lbl = ok_lbl;
                                }
                                let iop = if is_rem { "srem" } else { "sdiv" };
                                code.push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
                            }
                            "UDiv" | "UMod" => {
                                let is_rem = op == "UMod";
                                if self.checked_overflow && !*proved_no_overflow {
                                    let is_z = self.fresh_tmp();
                                    let ok_lbl = self.fresh_lbl(if is_rem { "urem_ok" } else { "udiv_ok" });
                                    let trap_lbl = self.fresh_lbl(if is_rem { "urem_trap" } else { "udiv_trap" });
                                    code.push_str(&format!(
                                        "  {} = icmp eq i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                                        is_z, rr, is_z, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                                    ));
                                    cur_lbl = ok_lbl;
                                }
                                let iop = if is_rem { "urem" } else { "udiv" };
                                code.push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
                            }
                            "Shl" | "Shr" | "UShr" => {
                                let iop = match op.as_str() {
                                    "Shl" => "shl",
                                    "UShr" => "lshr",
                                    _ => "ashr",
                                };
                                if self.checked_overflow && !*proved_no_overflow {
                                    let bad = self.fresh_tmp();
                                    let ok_lbl = self.fresh_lbl("shift_ok");
                                    let trap_lbl = self.fresh_lbl("shift_trap");
                                    code.push_str(&format!(
                                        "  {} = icmp uge i64 {}, 64\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                                        bad, rr, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                                    ));
                                    cur_lbl = ok_lbl;
                                }
                                code.push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
                            }
                            "BitAnd" => {
                                code.push_str(&format!("  %mv_{} = and i64 {}, {}\n", dst.0, lr, rr));
                            }
                            "BitOr" => {
                                code.push_str(&format!("  %mv_{} = or i64 {}, {}\n", dst.0, lr, rr));
                            }
                            "BitXor" => {
                                code.push_str(&format!("  %mv_{} = xor i64 {}, {}\n", dst.0, lr, rr));
                            }
                            "And" | "Or" | "Implies" => {
                                let lb = self.fresh_tmp();
                                let rb = self.fresh_tmp();
                                let comb = self.fresh_tmp();
                                let lpred = if op == "Implies" { "eq" } else { "ne" };
                                let lop = if op == "And" { "and" } else { "or" };
                                code.push_str(&format!(
                                    "  {} = icmp {} i64 {}, 0\n  {} = icmp ne i64 {}, 0\n  {} = {} i1 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                                    lb, lpred, lr, rb, rr, comb, lop, lb, rb, dst.0, comb
                                ));
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                                let pred = match op.as_str() {
                                    "Eq" => "eq",
                                    "Ne" => "ne",
                                    "Lt" => "slt",
                                    "Le" => "sle",
                                    "Gt" => "sgt",
                                    "Ge" => "sge",
                                    "ULt" => "ult",
                                    "ULe" => "ule",
                                    "UGt" => "ugt",
                                    _ => "uge",
                                };
                                let c = self.fresh_tmp();
                                code.push_str(&format!(
                                    "  {} = icmp {} i64 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                                    c, pred, lr, rr, dst.0, c
                                ));
                            }
                            other => return Err(format!("unsupported MIR binop `{}`", other)),
                        }
                    }
                }
                MirInst::CastInt {
                    dst,
                    operand,
                    bits,
                    signed,
                } => {
                    let op_r = self.val_reg(*operand);
                    if *bits == 64 {
                        code.push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, op_r));
                    } else {
                        let tr = self.fresh_tmp();
                        let ext = if *signed { "sext" } else { "zext" };
                        code.push_str(&format!(
                            "  {} = trunc i64 {} to i{}\n  %mv_{} = {} i{} {} to i64\n",
                            tr, op_r, bits, dst.0, ext, bits, tr
                        ));
                    }
                }
                MirInst::AllocRecord {
                    dst,
                    record,
                    fields,
                    ..
                } => {
                    let lay = self
                        .records
                        .get(record)
                        .ok_or_else(|| format!("missing record layout `{}`", record))?;
                    let n = lay.fields.len();
                    let sptr = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        sptr, n
                    ));
                    for (fname, fval) in fields {
                        let fidx = lay
                            .fields
                            .iter()
                            .position(|fl| fl.name == *fname)
                            .ok_or_else(|| format!("missing field `{}` on `{}`", fname, record))?;
                        let gep = self.fresh_tmp();
                        let vr = self.val_reg(*fval);
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}\n",
                            gep, n, sptr, fidx, vr, gep
                        ));
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, sptr));
                }
                MirInst::FieldLoad {
                    dst,
                    target,
                    field,
                    ..
                } => {
                    let rn = self
                        .val_record_names
                        .get(target)
                        .ok_or_else(|| "FieldLoad target missing record type".to_string())?;
                    let lay = self.records.get(rn).unwrap();
                    let n = lay.fields.len();
                    let fidx = lay
                        .fields
                        .iter()
                        .position(|fl| fl.name == *field)
                        .unwrap();
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let gep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  %mv_{} = load i64, ptr {}\n",
                        p, tr, gep, n, p, fidx, dst.0, gep
                    ));
                }
                MirInst::FieldStore {
                    dst,
                    target,
                    field,
                    val,
                } => {
                    let rn = self
                        .val_record_names
                        .get(target)
                        .ok_or_else(|| "FieldStore target missing record type".to_string())?;
                    let lay = self.records.get(rn).unwrap();
                    let n = lay.fields.len();
                    let fidx = lay
                        .fields
                        .iter()
                        .position(|fl| fl.name == *field)
                        .unwrap();
                    let tr = self.val_reg(*target);
                    let vr = self.val_reg(*val);
                    let old_p = self.fresh_tmp();
                    let new_p = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        new_p, n
                    ));
                    code.push_str(&format!("  {} = inttoptr i64 {} to ptr\n", old_p, tr));
                    for i in 0..n {
                        let dst_gep = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n",
                            dst_gep, n, new_p, i
                        ));
                        if i == fidx {
                            code.push_str(&format!("  store i64 {}, ptr {}\n", vr, dst_gep));
                        } else {
                            let src_gep = self.fresh_tmp();
                            let fv = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = load i64, ptr {}\n  store i64 {}, ptr {}\n",
                                src_gep, n, old_p, i, fv, src_gep, fv, dst_gep
                            ));
                        }
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, new_p));
                }
                MirInst::AllocTuple { dst, elems } => {
                    let n = elems.len();
                    let sptr = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        sptr, n
                    ));
                    for (i, el) in elems.iter().enumerate() {
                        let gep = self.fresh_tmp();
                        let vr = self.val_reg(*el);
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}\n",
                            gep, n, sptr, i, vr, gep
                        ));
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, sptr));
                }
                MirInst::TupleLoad { dst, target, index, .. } => {
                    let n = self
                        .val_tuple_elem_tys
                        .get(target)
                        .map(|v| v.len())
                        .ok_or_else(|| "TupleLoad target missing tuple arity".to_string())?;
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let gep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  %mv_{} = load i64, ptr {}\n",
                        p, tr, gep, n, p, index, dst.0, gep
                    ));
                }
                MirInst::AllocEnum { dst, enum_name, variant, fields } => {
                    let slots = 1 + self.enum_max_arities.get(enum_name).copied().unwrap_or(fields.len());
                    let tag_id = self.resolve_enum_tag_id(enum_name, variant);
                    let sptr = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        sptr, slots
                    ));
                    let tgep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 {}, ptr {}\n",
                        tgep, slots, sptr, tag_id, tgep
                    ));
                    for (i, fv) in fields.iter().enumerate() {
                        let fgep = self.fresh_tmp();
                        let vr = self.val_reg(*fv);
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}\n",
                            fgep, slots, sptr, i + 1, vr, fgep
                        ));
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, sptr));
                }
                MirInst::EnumTagEq { dst, target, variant } => {
                    let en = self
                        .val_enum_names
                        .get(target)
                        .cloned()
                        .ok_or_else(|| "EnumTagEq target missing enum type".to_string())?;
                    let slots = 1 + self.enum_max_arities.get(&en).copied().unwrap_or(0);
                    let expected_tag = self.resolve_enum_tag_id(&en, variant);
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let tgep = self.fresh_tmp();
                    let tv = self.fresh_tmp();
                    let c = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  {} = load i64, ptr {}\n  {} = icmp eq i64 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                        p, tr, tgep, slots, p, tv, tgep, c, tv, expected_tag, dst.0, c
                    ));
                }
                MirInst::EnumFieldLoad { dst, target, index, .. } => {
                    let en = self
                        .val_enum_names
                        .get(target)
                        .cloned()
                        .ok_or_else(|| "EnumFieldLoad target missing enum type".to_string())?;
                    let slots = 1 + self.enum_max_arities.get(&en).copied().unwrap_or(index + 1);
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let fgep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  %mv_{} = load i64, ptr {}\n",
                        p, tr, fgep, slots, p, index + 1, dst.0, fgep
                    ));
                }
                MirInst::AllocList { dst, elems } => {
                    code.push_str(&format!(
                        "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                        dst.0,
                        TAG_LIST,
                        elems.len()
                    ));
                    for (i, el) in elems.iter().enumerate() {
                        let er = self.val_reg(*el);
                        code.push_str(&format!(
                            "  call void @__tn_slot_set_prim(i64 %mv_{}, i64 {}, i64 {})\n",
                            dst.0, i, er
                        ));
                    }
                }
                MirInst::LoadIndex {
                    dst,
                    target,
                    index,
                    proved_in_bounds,
                } => {
                    let tr = self.val_reg(*target);
                    let ir = self.val_reg(*index);
                    let helper = if *proved_in_bounds {
                        "@__tn_list_get_unchecked"
                    } else {
                        "@__tn_list_get"
                    };
                    code.push_str(&format!(
                        "  %mv_{} = call i64 {}(i64 {}, i64 {})\n",
                        dst.0, helper, tr, ir
                    ));
                }
                MirInst::StoreIndex {
                    target,
                    index,
                    val,
                    proved_in_bounds,
                } => {
                    let slot = self
                        .local_slots
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("MIR list local `{}` missing slot", target))?;
                    let h = self.fresh_tmp();
                    let ir = self.val_reg(*index);
                    let vr = self.val_reg(*val);
                    let helper = if *proved_in_bounds {
                        "@__tn_list_set_prim_unchecked"
                    } else {
                        "@__tn_list_set_prim"
                    };
                    code.push_str(&format!(
                        "  {} = load i64, ptr {}\n  call void {}(i64 {}, i64 {}, i64 {})\n",
                        h, slot, helper, h, ir, vr
                    ));
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if callee == "__mir_assert" && args.len() == 1 {
                        let cr = self.val_reg(args[0]);
                        let line = self.val_line(*dst);
                        let c1 = self.fresh_tmp();
                        let ok_lbl = self.fresh_lbl("assert_ok");
                        let fail_lbl = self.fresh_lbl("assert_fail");
                        code.push_str(&format!(
                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_assert_fail(i64 {})\n  unreachable\n{}:\n",
                            c1, cr, c1, ok_lbl, fail_lbl, fail_lbl, line, ok_lbl
                        ));
                        cur_lbl = ok_lbl;
                    } else {
                        let params_inout = self
                            .fn_metas
                            .get(callee)
                            .map(|m| m.params_inout.as_slice())
                            .unwrap_or(&[]);
                        let wbs = self.mfn.call_inout_writebacks.get(dst);
                        let mut cargs: Vec<String> = Vec::with_capacity(args.len());
                        let mut writebacks: Vec<(String, String)> = Vec::new();
                        for (idx, a) in args.iter().enumerate() {
                            let is_io = params_inout.get(idx).copied().unwrap_or(false);
                            if is_io {
                                let (_, slot_name) = wbs
                                    .and_then(|list| list.iter().find(|(i, _)| *i == idx))
                                    .ok_or_else(|| {
                                        format!("missing inout writeback for call `{}` arg {}", callee, idx)
                                    })?;
                                let tmp_slot = format!("%mio_{}_{}", dst.0, idx);
                                self.entry_allocas
                                    .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                                let addr_i = self.fresh_tmp();
                                code.push_str(&format!(
                                    "  store i64 {}, ptr {}, align 8\n  {} = ptrtoint ptr {} to i64\n",
                                    self.val_reg(*a),
                                    tmp_slot,
                                    addr_i,
                                    tmp_slot
                                ));
                                cargs.push(format!("i64 {}", addr_i));
                                writebacks.push((slot_name.clone(), tmp_slot));
                            } else {
                                cargs.push(format!("i64 {}", self.val_reg(*a)));
                            }
                        }
                        code.push_str(&format!(
                            "  %mv_{} = call i64 @taut_fn_{}({})\n",
                            dst.0,
                            sanitize(callee),
                            cargs.join(", ")
                        ));
                        for (slot_name, tmp_slot) in writebacks {
                            let dst_ptr = self.local_slots.get(&slot_name).cloned().ok_or_else(|| {
                                format!("missing local slot `{}` for inout writeback", slot_name)
                            })?;
                            let updated = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = load i64, ptr {}, align 8\n  store i64 {}, ptr {}\n",
                                updated, tmp_slot, updated, dst_ptr
                            ));
                        }
                    }
                }
                other => return Err(format!("unsupported MIR inst in LLVM lowering: {:?}", other)),
            }
        }

        match &bb.term {
            MirTerminator::Jump { target, args } => {
                for (pi, a) in args.iter().enumerate() {
                    phi_edges
                        .entry((target.0, pi))
                        .or_default()
                        .push((cur_lbl.clone(), self.val_reg(*a)));
                }
                let tgt_lbl = if target.0 == 0 {
                    "entry".to_string()
                } else {
                    format!("bb_{}", target.0)
                };
                code.push_str(&format!("  br label %{}\n", tgt_lbl));
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let cr = self.val_reg(*cond);
                let c1 = self.fresh_tmp();
                let t_lbl = if then_bb.0 == 0 {
                    "entry".to_string()
                } else {
                    format!("bb_{}", then_bb.0)
                };
                let e_lbl = if else_bb.0 == 0 {
                    "entry".to_string()
                } else {
                    format!("bb_{}", else_bb.0)
                };
                for (pi, a) in then_args.iter().enumerate() {
                    phi_edges
                        .entry((then_bb.0, pi))
                        .or_default()
                        .push((cur_lbl.clone(), self.val_reg(*a)));
                }
                for (pi, a) in else_args.iter().enumerate() {
                    phi_edges
                        .entry((else_bb.0, pi))
                        .or_default()
                        .push((cur_lbl.clone(), self.val_reg(*a)));
                }
                code.push_str(&format!(
                    "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n",
                    c1, cr, c1, t_lbl, e_lbl
                ));
            }
            MirTerminator::Return(opt_v) => {
                let rv = opt_v
                    .map(|v| self.val_reg(v))
                    .unwrap_or_else(|| "0".to_string());
                let owned: Vec<String> = self.owned_list_locals.iter().cloned().collect();
                for name in owned.iter().rev() {
                    if let Some(slot) = self.local_slots.get(name).cloned() {
                        let h = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = load i64, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                            h, slot, h
                        ));
                    }
                }
                if self.trace_active {
                    code.push_str("  call void @taut_trace_pop()\n");
                }
                code.push_str(&format!("  ret i64 {}\n", rv));
            }
            MirTerminator::Unreachable => {
                code.push_str("  unreachable\n");
            }
        }
        Ok(code)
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
        || f.attrs.iter().any(|a| a.name == "mem.arena")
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

    // Require pure 64-bit scalar signature (including scalar `inout` params passed as ptrtoint i64)
    // so ABI matches `@taut_fn_*` identically.
    if f.params
        .iter()
        .any(|p| !is_pure_i64_scalar_ty(&p.ty, cg.alias_bases))
    {
        return Ok(None);
    }
    if f.ret_ty
        .as_ref()
        .is_some_and(|rt| !is_pure_i64_scalar_ty(rt, cg.alias_bases))
    {
        return Ok(None);
    }
    if !block_uses_only_mir_llvm_types(&f.body, cg.records, cg.alias_bases) {
        return Ok(None);
    }

    let skip_trace_attr = f
        .attrs
        .iter()
        .any(|a| matches!(a.name.as_str(), "mem.no_heap" | "mem.fip" | "inline"));
    let trace_active = cg.enable_trace && !f.name.starts_with("__") && !skip_trace_attr;

    let mut lowerer = MirLlvmLowerer {
        mfn,
        f,
        alias_bases: cg.alias_bases,
        records: cg.records,
        fn_metas: cg.fn_metas,
        enum_tags: cg.enum_tags,
        syscall_map: cg.syscall_map,
        extern_fns: cg.extern_fns,
        sret_pod_fns: cg.sret_pod_fns,
        opt_unboxed_fns: cg.opt_unboxed_fns,
        checked_overflow: cg.checked_overflow,
        trace_active,
        tmp_seq: 0,
        lbl_seq: 0,
        entry_allocas: String::new(),
        local_slots: BTreeMap::new(),
        val_operands: BTreeMap::new(),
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
        inferred_val_ty: BTreeMap::new(),
        local_scalar_tys: BTreeMap::new(),
    };

    let reachable = lowerer.compute_reachable_blocks();
    if !lowerer.check_eligibility(&reachable) {
        return Ok(None);
    }

    // Pre-populate scalar constant operands so forward/backward block order is irrelevant.
    for &bi in &reachable {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    lowerer.val_operands.insert(*dst, val.to_string());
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
                _ => {}
            }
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
                MirInst::LoadLocal { name, .. } | MirInst::StoreLocal { name, .. } => {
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
            // `inout` scalar params arrive as `ptrtoint` `i64 %arg_<i>`; bind their local slot
            // directly to `%io_ptr_<i>` so reads/writes observe caller storage live (matching `fn_gen.rs`).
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
    if trace_active {
        let fn_p = cg.emit_cstr_ptr_i64(&f.name);
        let file_s = cg.source_file_for_span(f.span);
        let file_p = cg.emit_cstr_ptr_i64(&file_s);
        // Move the two GEP+ptrtoint lines emitted onto `cg.code` into `entry_prologue`.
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
    // scale=2.0 => 1.5 + 5.0 + 4.0 = 10.5
    if total > 10.4 && total < 10.6 { 11 } else { 0 }
}

pub fn main() Int {
    var acc = 10
    let r1 = add_twice_nested_inout(acc, 5)
    let r2 = sum_for_range(5)
    let r3 = mutate_pair_sum(4, 6)
    let r4 = scalar_option_result_sum(true, 7)
    let r5 = float_list_dot_scale(2.0)
    // acc=20, r1=20, r2=15, r3=7+12=19, r4=7+8=15, r5=11 => 100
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
        let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit llvm ir");
        for fn_name in [
            "add_inout",
            "add_twice_nested_inout",
            "sum_for_range",
            "mutate_pair_sum",
            "scalar_option_result_sum",
            "float_list_dot_scale",
            "main",
        ] {
            let marker = format!(
                "; lowered from single-source taut-mir\ndefine"
            );
            let fn_sig = format!("@taut_fn_{}(", fn_name);
            let pos = ir.find(&fn_sig).unwrap_or_else(|| {
                panic!("missing LLVM fn `{}` in IR", fn_name);
            });
            let prefix = &ir[pos.saturating_sub(96)..pos];
            assert!(
                prefix.contains(&marker),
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
}
