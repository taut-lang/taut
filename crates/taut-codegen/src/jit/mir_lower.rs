//! Progressive Single-Source `taut-mir` -> Cranelift JIT Codegen (`mir_lower.rs`).
//!
//! Lowers verified `taut_mir::MirFunction` SSA/CFG directly into Cranelift IR using
//! native MLIR-style basic-block parameters (`append_block_param`), reusing MIR-level
//! proof annotations (`proved_no_overflow`, `proved_in_bounds`, `proved_no_overflow_vals`),
//! exact integer widths (`val_int_widths`), and per-value source line numbers (`val_lines`)
//! without re-lowering from the AST.
//!
//! Strictly fail-closed: any function containing types, attributes, or `MirInst` variants
//! outside the verified MIR-to-JIT subset returns `Ok(false)` and transparently falls back
//! to `FnLower::lower_block`.

use super::*;
use cranelift_codegen::ir::BlockArg;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BasicBlock, MirFunction, MirInst, MirTerminator, MirType, MirVal};

fn is_mir_jit_ptr_elem_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() && name == "CVoid" => true,
        _ => is_mir_jit_scalar_ty(ty, alias_bases),
    }
}

fn is_mir_jit_scalar_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Tuple(elems, _) if elems.is_empty() => true,
        TypeExpr::Named { name, args, .. }
            if (name == "Ptr" || name == "MutPtr") && args.len() == 1 =>
        {
            is_mir_jit_ptr_elem_ty(&args[0], alias_bases)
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

pub(super) fn is_mir_text_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_alias_ty(ty, alias_bases),
        TypeExpr::Named { ref name, ref args, .. } if args.is_empty() && name == "Text"
    )
}

fn is_mir_jit_sig_ty(ty: &TypeExpr, alias_bases: &BTreeMap<String, TypeExpr>) -> bool {
    is_mir_jit_scalar_ty(ty, alias_bases) || is_mir_text_ty(ty, alias_bases)
}

fn is_pure_scalar_record(
    rname: &str,
    records: &BTreeMap<String, RecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    drop_types: &BTreeSet<String>,
) -> bool {
    if drop_types.contains(rname) {
        return false;
    }
    let Some(lay) = records.get(rname) else {
        return false;
    };
    lay.c_layout.is_none()
        && lay.rc_mask == 0
        && lay.rc_mask_words.is_empty()
        && !lay.fields.is_empty()
        && lay
            .fields
            .iter()
            .all(|fld| is_mir_jit_scalar_ty(&fld.ty, alias_bases))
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
    records: &BTreeMap<String, RecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    drop_types: &BTreeSet<String>,
) -> bool {
    if is_mir_jit_sig_ty(ty, alias_bases) || is_local_prim_list_ty(ty, alias_bases) {
        return true;
    }
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Tuple(elems, _)
            if !elems.is_empty()
                && elems.iter().all(|et| is_mir_jit_scalar_ty(et, alias_bases)) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if name == "Option"
                && args.len() == 1
                && is_mir_jit_scalar_ty(&args[0], alias_bases) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if name == "Result"
                && args.len() == 2
                && is_mir_jit_scalar_ty(&args[0], alias_bases)
                && is_mir_jit_scalar_ty(&args[1], alias_bases) =>
        {
            true
        }
        TypeExpr::Named { name, args, .. }
            if args.is_empty() && is_pure_scalar_record(&name, records, alias_bases, drop_types) =>
        {
            true
        }
        _ => false,
    }
}

fn expr_uses_only_mir_jit_types(
    e: &Expr,
    records: &BTreeMap<String, RecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    drop_types: &BTreeSet<String>,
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
            .all(|el| expr_uses_only_mir_jit_types(el, records, alias_bases, drop_types)),
        ExprKind::TupleIndex { target, .. } => {
            expr_uses_only_mir_jit_types(target, records, alias_bases, drop_types)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_uses_only_mir_jit_types(scrutinee, records, alias_bases, drop_types)
                && arms.iter().all(|a| {
                    a.guard.as_ref().is_none_or(|g| {
                        expr_uses_only_mir_jit_types(g, records, alias_bases, drop_types)
                    }) && expr_uses_only_mir_jit_types(&a.body, records, alias_bases, drop_types)
                })
        }
        ExprKind::Unary { expr, .. } => {
            expr_uses_only_mir_jit_types(expr, records, alias_bases, drop_types)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_uses_only_mir_jit_types(left, records, alias_bases, drop_types)
                && expr_uses_only_mir_jit_types(right, records, alias_bases, drop_types)
        }
        ExprKind::Cast { expr, ty } => {
            let cast_ok = match resolve_alias_ty(ty, alias_bases) {
                TypeExpr::Named { name, args, .. }
                    if (name == "Ptr" || name == "MutPtr") && args.len() == 1 =>
                {
                    is_mir_jit_ptr_elem_ty(&args[0], alias_bases)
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
            cast_ok && expr_uses_only_mir_jit_types(expr, records, alias_bases, drop_types)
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
            cast_ok && expr_uses_only_mir_jit_types(expr, records, alias_bases, drop_types)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_uses_only_mir_jit_types(cond, records, alias_bases, drop_types)
                && block_uses_only_mir_jit_types(then_block, records, alias_bases, drop_types)
                && else_branch.as_ref().is_none_or(|eb| {
                    expr_uses_only_mir_jit_types(eb, records, alias_bases, drop_types)
                })
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) => {
            block_uses_only_mir_jit_types(b, records, alias_bases, drop_types)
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
                    .all(|a| expr_uses_only_mir_jit_types(&a.value, records, alias_bases, drop_types))
        }
        ExprKind::RecordLit { name, fields, .. } => {
            is_pure_scalar_record(name, records, alias_bases, drop_types)
                && fields
                    .iter()
                    .all(|(_, v)| expr_uses_only_mir_jit_types(v, records, alias_bases, drop_types))
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_uses_only_mir_jit_types(base, records, alias_bases, drop_types)
                && fields
                    .iter()
                    .all(|(_, v)| expr_uses_only_mir_jit_types(v, records, alias_bases, drop_types))
        }
        ExprKind::Field { target, .. } => {
            expr_uses_only_mir_jit_types(target, records, alias_bases, drop_types)
        }
        ExprKind::List(elems) => elems
            .iter()
            .all(|el| expr_uses_only_mir_jit_types(el, records, alias_bases, drop_types)),
        ExprKind::Index { target, index } => {
            !matches!(index.kind, ExprKind::Range { .. })
                && expr_uses_only_mir_jit_types(target, records, alias_bases, drop_types)
                && expr_uses_only_mir_jit_types(index, records, alias_bases, drop_types)
        }
        _ => false,
    }
}

fn block_uses_only_mir_jit_types(
    blk: &Block,
    records: &BTreeMap<String, RecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    drop_types: &BTreeSet<String>,
) -> bool {
    for st in &blk.stmts {
        let ok = match st {
            Stmt::Let { ty, value, .. } => {
                ty.as_ref()
                    .is_none_or(|t| ty_allowed_in_mir_body(t, records, alias_bases, drop_types))
                    && expr_uses_only_mir_jit_types(value, records, alias_bases, drop_types)
            }
            Stmt::LetTuple { ty, value, .. } => {
                let ty_ok = ty.as_ref().is_none_or(|t| match resolve_alias_ty(t, alias_bases) {
                    TypeExpr::Tuple(ts, _) => ts
                        .iter()
                        .all(|et| is_mir_jit_scalar_ty(et, alias_bases)),
                    _ => false,
                });
                ty_ok && expr_uses_only_mir_jit_types(value, records, alias_bases, drop_types)
            }
            Stmt::Assign { target, value, .. } => {
                expr_uses_only_mir_jit_types(target, records, alias_bases, drop_types)
                    && expr_uses_only_mir_jit_types(value, records, alias_bases, drop_types)
            }
            Stmt::Return { value, .. } => value
                .as_ref()
                .is_none_or(|v| expr_uses_only_mir_jit_types(v, records, alias_bases, drop_types)),
            Stmt::Expr { expr, .. } => {
                expr_uses_only_mir_jit_types(expr, records, alias_bases, drop_types)
            }
            Stmt::While { cond, body, .. } => {
                expr_uses_only_mir_jit_types(cond, records, alias_bases, drop_types)
                    && block_uses_only_mir_jit_types(body, records, alias_bases, drop_types)
            }
            Stmt::For {
                iter,
                step,
                body,
                ..
            } => {
                let iter_ok = match &iter.kind {
                    ExprKind::Range { start, end, .. } => {
                        expr_uses_only_mir_jit_types(start, records, alias_bases, drop_types)
                            && expr_uses_only_mir_jit_types(end, records, alias_bases, drop_types)
                    }
                    _ => false,
                };
                let step_ok = step
                    .as_ref()
                    .is_none_or(|s| expr_uses_only_mir_jit_types(s, records, alias_bases, drop_types));
                iter_ok
                    && step_ok
                    && block_uses_only_mir_jit_types(body, records, alias_bases, drop_types)
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                block_uses_only_mir_jit_types(body, records, alias_bases, drop_types)
            }
            Stmt::Break { value, .. } => value
                .as_ref()
                .is_none_or(|v| expr_uses_only_mir_jit_types(v, records, alias_bases, drop_types)),
            Stmt::Continue { .. } | Stmt::Ghost { .. } => true,
            Stmt::Assert { cond, proof, .. } => {
                if proof.is_some() || matches!(cond.kind, ExprKind::Block(_)) {
                    true
                } else {
                    expr_uses_only_mir_jit_types(cond, records, alias_bases, drop_types)
                }
            }
        };
        if !ok {
            return false;
        }
    }
    blk.tail
        .as_ref()
        .is_none_or(|t| expr_uses_only_mir_jit_types(t, records, alias_bases, drop_types))
}

pub(super) struct MirJitPlan<'a> {
    pub(super) mfn: &'a MirFunction,
    pub(super) f: &'a FnDecl,
    pub(super) alias_bases: &'a BTreeMap<String, TypeExpr>,
    pub(super) records: &'a BTreeMap<String, RecordLayout>,
    pub(super) fn_metas: &'a BTreeMap<String, FnMeta>,
    pub(super) func_ids: &'a BTreeMap<String, FuncId>,
    enum_tags: &'a BTreeMap<String, i64>,
    extern_fns: &'a BTreeMap<String, ExternFnDecl>,
    drop_types: &'a BTreeSet<String>,
    pub(super) rodata_array_ptrs: &'a BTreeMap<String, (i64, taut_syntax::ast_helpers::RodataArraySpec)>,
    syscall_names: BTreeSet<&'static str>,
    pub(super) ret_is_text: bool,
    pub(super) val_record_names: BTreeMap<MirVal, String>,
    local_record_names: BTreeMap<String, String>,
    val_tuple_elem_tys: BTreeMap<MirVal, Vec<MirType>>,
    local_tuple_elem_tys: BTreeMap<String, Vec<MirType>>,
    pub(super) val_enum_names: BTreeMap<MirVal, String>,
    local_enum_names: BTreeMap<String, String>,
    pub(super) enum_max_arities: BTreeMap<String, usize>,
    pub(super) owned_list_locals: BTreeSet<String>,
    val_is_list: BTreeSet<MirVal>,
    val_list_elem_ty: BTreeMap<MirVal, MirType>,
    local_list_elem_ty: BTreeMap<String, MirType>,
    pub(super) owned_text_locals: BTreeSet<String>,
    pub(super) direct_return_heap_text: BTreeSet<MirVal>,
    pub(super) temp_heap_text_drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>>,
    inferred_val_ty: BTreeMap<MirVal, MirType>,
    local_scalar_tys: BTreeMap<String, MirType>,
    /// D-37: Address-taken scalar local slots (`slot -> (width_bytes, signed, is_float)`).
    pub(super) addr_taken_locals: BTreeMap<String, (u8, bool, bool)>,
}

impl<'a> MirJitPlan<'a> {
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

    fn val_is_aggregate(&self, v: &MirVal) -> bool {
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

    /// Dominator-preserving Reverse Post-Order over reachable CFG blocks from entry `blocks[0]`.
    fn compute_rpo_blocks(&self) -> Vec<usize> {
        let mut id_to_idx: BTreeMap<u32, usize> = BTreeMap::new();
        for (i, bb) in self.mfn.blocks.iter().enumerate() {
            id_to_idx.insert(bb.id.0, i);
        }
        let mut visited: BTreeSet<u32> = BTreeSet::new();
        let mut postorder: Vec<usize> = Vec::new();
        fn dfs(
            bid: u32,
            blocks: &[BasicBlock],
            id_to_idx: &BTreeMap<u32, usize>,
            visited: &mut BTreeSet<u32>,
            postorder: &mut Vec<usize>,
        ) {
            if !visited.insert(bid) {
                return;
            }
            let Some(&idx) = id_to_idx.get(&bid) else {
                return;
            };
            let bb = &blocks[idx];
            match &bb.term {
                MirTerminator::Jump { target, .. } => {
                    dfs(target.0, blocks, id_to_idx, visited, postorder);
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    dfs(then_bb.0, blocks, id_to_idx, visited, postorder);
                    dfs(else_bb.0, blocks, id_to_idx, visited, postorder);
                }
                MirTerminator::Return(_) | MirTerminator::Unreachable => {}
            }
            postorder.push(idx);
        }
        if let Some(first) = self.mfn.blocks.first() {
            dfs(
                first.id.0,
                &self.mfn.blocks,
                &id_to_idx,
                &mut visited,
                &mut postorder,
            );
        }
        postorder.reverse();
        postorder
    }

    fn check_eligibility(&mut self, reachable: &[usize]) -> bool {
        if reachable.is_empty() || !self.mfn.blocks[reachable[0]].params.is_empty() {
            return false;
        }
        if self.mfn.inout_params.iter().any(|&idx| {
            idx >= self.f.params.len()
                || !self.f.params[idx].is_inout
                || !is_mir_jit_scalar_ty(&self.f.params[idx].ty, self.alias_bases)
        }) {
            return false;
        }
        let loop_blocks: BTreeSet<u32> = self
            .mfn
            .loops
            .iter()
            .flat_map(|lp| lp.loop_blocks.iter().map(|b| b.0))
            .collect();

        for p in &self.f.params {
            if is_mir_text_ty(&p.ty, self.alias_bases) {
                self.local_scalar_tys.insert(p.name.clone(), MirType::Text);
            } else if is_float_type_expr(&p.ty, self.alias_bases) {
                self.local_scalar_tys.insert(p.name.clone(), MirType::Float);
            }
        }

        let mut load_source_local: BTreeMap<MirVal, String> = BTreeMap::new();
        for &bi in reachable {
            for inst in &self.mfn.blocks[bi].insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst {
                    load_source_local.insert(*dst, name.clone());
                }
            }
        }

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
                            if self.inferred_val_ty.insert(*dst, MirType::Text) != Some(MirType::Text)
                            {
                                changed = true;
                            }
                        }
                        MirInst::ConstCStr { dst, .. } => {
                            if self.inferred_val_ty.insert(*dst, MirType::Int) != Some(MirType::Int)
                            {
                                changed = true;
                            }
                        }
                        MirInst::AllocRecord { dst, record, .. } => {
                            if !is_pure_scalar_record(
                                record,
                                self.records,
                                self.alias_bases,
                                self.drop_types,
                            ) {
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
                                .map(|t| {
                                    if t == MirType::Float {
                                        MirType::Float
                                    } else {
                                        MirType::Int
                                    }
                                })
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
                        MirInst::TupleLoad {
                            dst, target, index, ..
                        } => {
                            if let Some(etys) = self.val_tuple_elem_tys.get(target)
                                && let Some(&ety) = etys.get(*index)
                                && ety != MirType::Any
                                && self.inferred_val_ty.insert(*dst, ety) != Some(ety)
                            {
                                changed = true;
                            }
                        }
                        MirInst::AllocEnum {
                            dst,
                            enum_name,
                            fields,
                            ..
                        } => {
                            if self.drop_types.contains(enum_name) {
                                return false;
                            }
                            let entry = self
                                .enum_max_arities
                                .entry(enum_name.clone())
                                .or_insert(0);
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
                            if self.inferred_val_ty.insert(*dst, MirType::Bool)
                                != Some(MirType::Bool)
                            {
                                changed = true;
                            }
                        }
                        MirInst::EnumFieldLoad { dst, ty, .. } => {
                            let fty = if *ty != MirType::Any {
                                ty.base_kind()
                            } else {
                                MirType::Int
                            };
                            if self.inferred_val_ty.insert(*dst, fty) != Some(fty) {
                                changed = true;
                            }
                        }
                        MirInst::Call {
                            dst,
                            callee,
                            args,
                            ty,
                        } => {
                            if callee == "push" && args.len() == 2 {
                                if let Some(src_local) = load_source_local.get(&args[0]).cloned()
                                    && self.owned_list_locals.contains(&src_local)
                                {
                                    if self.val_is_list.insert(*dst) {
                                        changed = true;
                                    }
                                    if push_result_owner
                                        .insert(*dst, src_local.clone())
                                        .as_deref()
                                        != Some(src_local.as_str())
                                    {
                                        changed = true;
                                    }
                                    let et = self.eff_val_ty(args[1], MirType::Int);
                                    if et == MirType::Float {
                                        if self
                                            .local_list_elem_ty
                                            .insert(src_local, MirType::Float)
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
                            } else if callee == "buf_new"
                                || callee == "buf_push_str"
                                || callee == "len"
                                || callee == "text_eq"
                                || callee == "__mir_to_int"
                            {
                                if self.inferred_val_ty.insert(*dst, MirType::Int)
                                    != Some(MirType::Int)
                                {
                                    changed = true;
                                }
                            } else if callee == "__mir_to_float" {
                                if self.inferred_val_ty.insert(*dst, MirType::Float)
                                    != Some(MirType::Float)
                                {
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
                                if self
                                    .local_record_names
                                    .insert(name.clone(), rn.clone())
                                    .as_deref()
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
                                if self
                                    .local_enum_names
                                    .insert(name.clone(), en.clone())
                                    .as_deref()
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
                                    && self.local_list_elem_ty.insert(name.clone(), ety)
                                        != Some(ety)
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
                                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                                | "UGe" | "And" | "Or" | "Implies" => MirType::Bool,
                                "Concat" if lt == MirType::Text || rt == MirType::Text => {
                                    MirType::Text
                                }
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
                    heap_text_use_locs
                        .entry(u)
                        .or_default()
                        .push((bb.id.0, inst_idx));
                }
                match inst {
                    MirInst::ConstInt { .. }
                    | MirInst::ConstFloat { .. }
                    | MirInst::ConstBool { .. }
                    | MirInst::ConstText { .. }
                    | MirInst::ConstCStr { .. }
                    | MirInst::ConstUnit { .. }
                    | MirInst::RcMove { .. }
                    | MirInst::DropLocal { .. }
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
                            MirType::Int
                                | MirType::Bool
                                | MirType::Float
                                | MirType::Unit
                                | MirType::Text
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
                            } else if push_result_owner.get(val).map(|s| s.as_str())
                                == Some(name.as_str())
                            {
                                push_vals_consumed.insert(*val);
                            } else {
                                return false;
                            }
                        } else if fresh_heap_text_vals.contains(val) {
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
                            return false;
                        }
                    }
                    MirInst::UnaryOp {
                        op, operand, ty, ..
                    } => {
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
                                "Add" | "Sub" | "Mul" | "Div" | "Lt" | "Le" | "Gt" | "Ge"
                                | "Eq" | "Ne" => true,
                                "UDiv" | "UMod" | "UShr" | "ULt" | "ULe" | "UGt" | "UGe"
                                | "Mod" | "BitAnd" | "BitOr" | "BitXor" | "Shl" | "Shr"
                                | "And" | "Or" | "Implies" => {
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
                        if !is_pure_scalar_record(
                            record,
                            self.records,
                            self.alias_bases,
                            self.drop_types,
                        ) || fields.len() != lay.fields.len()
                        {
                            return false;
                        }
                        if loop_blocks.contains(&bb.id.0) && self.local_record_names.len() > 1 {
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
                        if loop_blocks.contains(&bb.id.0) && self.local_record_names.len() > 1 {
                            return false;
                        }
                    }
                    MirInst::AllocTuple { elems, .. } => {
                        if elems.is_empty()
                            || (loop_blocks.contains(&bb.id.0) && self.local_tuple_elem_tys.len() > 1)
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
                    MirInst::AllocEnum {
                        enum_name, fields, ..
                    } => {
                        if self.drop_types.contains(enum_name)
                            || (loop_blocks.contains(&bb.id.0) && self.local_enum_names.len() > 1)
                            || fields.iter().any(|fv| {
                                self.val_is_aggregate(fv)
                                    || !matches!(
                                        self.eff_val_ty(*fv, MirType::Any),
                                        MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
                                    )
                            })
                        {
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
                            || self.eff_val_ty(*index, MirType::Any) != MirType::Int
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
                            || self.eff_val_ty(*index, MirType::Any) != MirType::Int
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
                            if loop_blocks.contains(&bb.id.0)
                                || !self.func_ids.contains_key("buf_new")
                            {
                                return false;
                            }
                            buf_new_cnt += 1;
                            continue;
                        }
                        if callee == "buf_push_str" && args.len() == 2 {
                            if self.val_is_aggregate(&args[0])
                                || self.eff_val_ty(args[1], MirType::Any) != MirType::Text
                                || !self.func_ids.contains_key("buf_push_str")
                            {
                                return false;
                            }
                            continue;
                        }
                        if callee == "buf_finish" && args.len() == 1 {
                            if loop_blocks.contains(&bb.id.0)
                                || self.val_is_aggregate(&args[0])
                                || !self.func_ids.contains_key("buf_finish")
                            {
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
                            && self.rodata_array_ptrs.contains_key(tname)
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
                            || self.syscall_names.contains(callee.as_str())
                        {
                            return false;
                        }
                        let Some(meta) = self.fn_metas.get(callee) else {
                            return false;
                        };
                        if !self.func_ids.contains_key(callee) {
                            return false;
                        }
                        let ret_is_text_call = meta
                            .ret_ty
                            .as_ref()
                            .is_some_and(|rt| is_mir_text_ty(rt, self.alias_bases));
                        if (meta.returns_rc && !ret_is_text_call)
                            || meta.param_tys.len() != args.len()
                            || meta
                                .param_tys
                                .iter()
                                .any(|pt| !is_mir_jit_sig_ty(pt, self.alias_bases))
                            || meta
                                .ret_ty
                                .as_ref()
                                .is_some_and(|rt| !is_mir_jit_sig_ty(rt, self.alias_bases))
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

        if !list_alloc_vals.is_empty() && self.owned_list_locals.len() != list_alloc_vals.len() {
            return false;
        }
        if push_vals_consumed.len() != push_result_owner.len() || buf_new_cnt != buf_finish_cnt {
            return false;
        }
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
                    let locs = heap_text_use_locs
                        .get(fv)
                        .map(|v| v.as_slice())
                        .unwrap_or(&[]);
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


use super::mir_lower_emit::MirJitEmitter;

#[allow(clippy::too_many_arguments)]
pub(super) fn try_compile_sync_fn_from_mir(
    f: &FnDecl,
    mfn: &MirFunction,
    module: &mut JITModule,
    ctx_func: &mut cranelift_codegen::ir::Function,
    fb_ctx: &mut FunctionBuilderContext,
    rt: RtFuncs,
    func_ids: &BTreeMap<String, FuncId>,
    fn_metas: &BTreeMap<String, FnMeta>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
    enum_tags: &BTreeMap<String, i64>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    drop_types: &BTreeSet<String>,
    rodata_array_ptrs: &BTreeMap<String, (i64, taut_syntax::ast_helpers::RodataArraySpec)>,
    interned_strings: &mut Vec<Box<[u8]>>,
    overflow_rc_masks: &mut Vec<Box<[u64]>>,
    source_files: &[String],
    check_host_errors: bool,
    checked_overflow: bool,
) -> Result<bool, String> {
    if f.is_async
        || f.is_ghost
        || f.attrs.iter().any(|a| a.name == "mem.arena")
        || f.params
            .iter()
            .any(|p| !is_mir_jit_sig_ty(&p.ty, alias_bases))
        || f.ret_ty
            .as_ref()
            .is_some_and(|rt| !is_mir_jit_sig_ty(rt, alias_bases))
    {
        return Ok(false);
    }
    if !block_uses_only_mir_jit_types(&f.body, records, alias_bases, drop_types) {
        return Ok(false);
    }

    let ret_is_text = f
        .ret_ty
        .as_ref()
        .is_some_and(|r| is_mir_text_ty(r, alias_bases));
    let syscall_names: BTreeSet<&'static str> =
        CORE_SYSCALLS.iter().map(|s| s.taut_name).collect();

    let mut plan = MirJitPlan {
        mfn,
        f,
        alias_bases,
        records,
        fn_metas,
        func_ids,
        enum_tags,
        extern_fns,
        drop_types,
        rodata_array_ptrs,
        syscall_names,
        ret_is_text,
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
        inferred_val_ty: BTreeMap::new(),
        local_scalar_tys: BTreeMap::new(),
        addr_taken_locals: BTreeMap::new(),
    };

    let rpo = plan.compute_rpo_blocks();
    if !plan.check_eligibility(&rpo) {
        return Ok(false);
    }

    let mut all_locals: BTreeSet<String> = mfn.local_types.keys().cloned().collect();
    for (pname, _) in &mfn.params {
        all_locals.insert(pname.clone());
    }
    for &bi in &rpo {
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

    let mut builder = FunctionBuilder::new(ctx_func, fb_ctx);
    let mut clif_blocks: BTreeMap<u32, ClifBlock> = BTreeMap::new();
    for &bi in &rpo {
        let bb = &mfn.blocks[bi];
        let cbb = builder.create_block();
        if bi == rpo[0] {
            builder.append_block_params_for_function_params(cbb);
        } else {
            for _ in &bb.params {
                builder.append_block_param(cbb, types::I64);
            }
        }
        clif_blocks.insert(bb.id.0, cbb);
    }

    let entry_clif = clif_blocks[&mfn.blocks[rpo[0]].id.0];
    builder.switch_to_block(entry_clif);

    let mut local_vars: BTreeMap<String, Variable> = BTreeMap::new();
    let mut addr_taken_slots: BTreeMap<String, cranelift_codegen::ir::StackSlot> = BTreeMap::new();
    let mut inout_locals: BTreeSet<String> = BTreeSet::new();
    let mut param_map: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        param_map.insert(p.name.clone(), idx);
        if p.is_inout {
            inout_locals.insert(p.name.clone());
        }
    }
    let zero_init = builder.ins().iconst(types::I64, 0);
    for lname in &all_locals {
        let init_v = if let Some(&pidx) = param_map.get(lname) {
            builder.block_params(entry_clif)[pidx]
        } else {
            zero_init
        };
        if plan.addr_taken_locals.contains_key(lname) && !inout_locals.contains(lname) {
            let ss = builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                8,
                3,
            ));
            builder.ins().stack_store(init_v, ss, 0);
            addr_taken_slots.insert(lname.clone(), ss);
        }
        let var = builder.declare_var(types::I64);
        builder.def_var(var, init_v);
        local_vars.insert(lname.clone(), var);
    }

    let trace_active = !f.name.starts_with("__");
    let no_cow_active = mfn.is_no_cow || f.attrs.iter().any(|a| a.name == "mem.no_cow");
    let mut emitter = MirJitEmitter {
        plan: &plan,
        module,
        builder: &mut builder,
        rt,
        interned_strings,
        overflow_rc_masks,
        source_files,
        trace_active,
        no_cow_active,
        check_host_errors,
        checked_overflow,
        local_vars,
        addr_taken_slots,
        inout_locals,
        val_map: BTreeMap::new(),
        live_temp_heap_texts: Vec::new(),
    };
    if no_cow_active {
        emitter.emit_no_cow_enter();
    }
    if trace_active {
        emitter.emit_trace_push();
    }

    for (pos, &bi) in rpo.iter().enumerate() {
        let bb = &mfn.blocks[bi];
        let cbb = clif_blocks[&bb.id.0];
        if pos > 0 {
            emitter.builder.switch_to_block(cbb);
            let bparams: Vec<Value> = emitter.builder.block_params(cbb).to_vec();
            for (bp, val) in bb.params.iter().zip(bparams.into_iter()) {
                emitter.val_map.insert(bp.val, val);
            }
        }
        emitter.live_temp_heap_texts.clear();

        let mut terminated = false;
        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            if emitter.emit_inst(bb.id.0, inst_idx, inst)? {
                terminated = true;
                break;
            }
        }
        if terminated {
            continue;
        }

        match &bb.term {
            MirTerminator::Jump { target, args } => {
                let tgt_cbb = clif_blocks[&target.0];
                let mut cargs: Vec<BlockArg> = Vec::with_capacity(args.len());
                for a in args {
                    cargs.push(emitter.get_val(*a)?.into());
                }
                emitter.builder.ins().jump(tgt_cbb, &cargs);
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let cv = emitter.get_val(*cond)?;
                let z = emitter.builder.ins().iconst(types::I64, 0);
                let c1 = emitter.builder.ins().icmp(IntCC::NotEqual, cv, z);
                let t_cbb = clif_blocks[&then_bb.0];
                let e_cbb = clif_blocks[&else_bb.0];
                let mut targs: Vec<BlockArg> = Vec::with_capacity(then_args.len());
                for a in then_args {
                    targs.push(emitter.get_val(*a)?.into());
                }
                let mut eargs: Vec<BlockArg> = Vec::with_capacity(else_args.len());
                for a in else_args {
                    eargs.push(emitter.get_val(*a)?.into());
                }
                emitter
                    .builder
                    .ins()
                    .brif(c1, t_cbb, &targs, e_cbb, &eargs);
            }
            MirTerminator::Return(opt_v) => {
                let rv = if let Some(v) = opt_v {
                    emitter.get_val(*v)?
                } else {
                    emitter.builder.ins().iconst(types::I64, 0)
                };
                if emitter.plan.ret_is_text {
                    let is_direct_fresh = opt_v
                        .is_some_and(|v| emitter.plan.direct_return_heap_text.contains(&v));
                    if !is_direct_fresh {
                        let _ = emitter.call_1(emitter.rt.rc_inc, rv);
                    }
                }
                emitter.emit_cleanup_owned_rc(false);
                if emitter.no_cow_active {
                    emitter.call_0_void(emitter.rt.no_cow_exit);
                }
                if emitter.trace_active {
                    emitter.call_0_void(emitter.rt.trace_pop);
                }
                emitter.builder.ins().return_(&[rv]);
            }
            MirTerminator::Unreachable => {
                emitter.builder.ins().trap(TrapCode::unwrap_user(1));
            }
        }
    }

    builder.seal_all_blocks();
    builder.finalize();
    Ok(true)
}
