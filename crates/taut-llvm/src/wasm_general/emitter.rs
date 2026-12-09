//! Wasm 1.0 MVP function-body emitter for `wasm_general`.

use super::runtime::WasmRtIds;
use super::{
    conversion, push_sleb32, push_sleb64, push_uleb, resolve_alias_base, ty_to_scalar_kind,
    ty_to_wasm, FnSigWasm, WasmModuleMeta, WasmTy,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

struct WasmFnEmitter<'a> {
    fn_name: &'a str,
    sigs: &'a BTreeMap<String, FnSigWasm>,
    meta: &'a WasmModuleMeta,
    rt: &'a WasmRtIds,
    return_ty: Option<WasmTy>,
    return_taut_ty: Option<TypeExpr>,
    proved_no_overflow: Option<&'a taut_syntax::ProofSet>,
    locals: BTreeMap<String, (u32, WasmTy)>,
    inout_locals: BTreeSet<String>,
    local_scalars: BTreeMap<String, Option<ScalarKind>>,
    local_taut_tys: BTreeMap<String, TypeExpr>,
    extra_locals: Vec<WasmTy>,
    next_local: u32,
    code: Vec<u8>,
    nesting: u32,
    /// `(break_nest, cont_nest, defer_scope_depth)`
    loop_depths: Vec<(u32, u32, usize)>,
    defer_scopes: Vec<Vec<Block>>,
}

impl<'a> WasmFnEmitter<'a> {
    fn is_proved_no_ov(&self, id: NodeId) -> bool {
        self.proved_no_overflow
            .is_some_and(|ps| ps.contains_for(id, Some(self.fn_name)))
    }

    fn emit_i32_const(&mut self, v: i32) {
        self.code.push(0x41);
        push_sleb32(&mut self.code, v);
    }

    fn emit_i64_const(&mut self, v: i64) {
        self.code.push(0x42);
        push_sleb64(&mut self.code, v);
    }

    fn emit_local_get(&mut self, idx: u32) {
        self.code.push(0x20);
        push_uleb(&mut self.code, idx);
    }

    fn emit_local_set(&mut self, idx: u32) {
        self.code.push(0x21);
        push_uleb(&mut self.code, idx);
    }

    fn emit_call(&mut self, fn_idx: u32) {
        self.code.push(0x10);
        push_uleb(&mut self.code, fn_idx);
    }

    fn emit_trap_if_top_i32(&mut self) {
        self.code.extend_from_slice(&[0x04, 0x40, 0x00, 0x0B]);
    }

    fn alloc_temp(&mut self, ty: WasmTy) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        self.extra_locals.push(ty);
        idx
    }

    fn alloc_local(&mut self, name: &str, ty: WasmTy) -> u32 {
        let idx = self.alloc_temp(ty);
        self.locals.insert(name.to_string(), (idx, ty));
        self.inout_locals.remove(name);
        idx
    }

    fn emit_pack_to_i64_bits(&mut self, ty: WasmTy) {
        match ty {
            WasmTy::I64 => {}
            WasmTy::F64 => self.code.push(0xBD), // i64.reinterpret_f64
            WasmTy::F32 => {
                self.code.push(0xBC); // i32.reinterpret_f32
                self.code.push(0xAD); // i64.extend_i32_u
            }
        }
    }

    fn emit_unpack_from_i64_bits(&mut self, ty: WasmTy) {
        match ty {
            WasmTy::I64 => {}
            WasmTy::F64 => self.code.push(0xBF), // f64.reinterpret_i64
            WasmTy::F32 => {
                self.code.push(0xA7); // i32.wrap_i64
                self.code.push(0xBE); // f32.reinterpret_i32
            }
        }
    }

    fn emit_alloc_bytes(&mut self, bytes: i32) {
        self.emit_i32_const(bytes);
        self.emit_call(self.rt.alloc);
    }

    fn emit_load_slot_from_local(&mut self, ptr_local: u32, byte_off: u32, val_ty: WasmTy) {
        self.emit_local_get(ptr_local);
        self.code.push(0xA7); // i32.wrap_i64
        self.code.extend_from_slice(&[0x29, 0x00]); // i64.load align=0
        push_uleb(&mut self.code, byte_off);
        self.emit_unpack_from_i64_bits(val_ty);
    }

    fn emit_store_slot_to_local(&mut self, ptr_local: u32, byte_off: u32, val_ty: WasmTy) {
        let vtmp = self.alloc_temp(val_ty);
        self.emit_local_set(vtmp);
        self.emit_local_get(ptr_local);
        self.code.push(0xA7); // i32.wrap_i64
        self.emit_local_get(vtmp);
        self.emit_pack_to_i64_bits(val_ty);
        self.code.extend_from_slice(&[0x37, 0x00]); // i64.store align=0
        push_uleb(&mut self.code, byte_off);
    }

    fn emit_read_named_local(&mut self, name: &str) -> Result<WasmTy, String> {
        let Some(&(idx, ty)) = self.locals.get(name) else {
            return Err(format!("unknown identifier `{}` in wasm32 backend", name));
        };
        if self.inout_locals.contains(name) {
            self.emit_load_slot_from_local(idx, 0, ty);
        } else {
            self.emit_local_get(idx);
        }
        Ok(ty)
    }

    fn emit_write_named_local(&mut self, name: &str) -> Result<(), String> {
        let Some(&(idx, ty)) = self.locals.get(name) else {
            return Err(format!("unknown local `{}` in wasm32 assign", name));
        };
        if self.inout_locals.contains(name) {
            self.emit_store_slot_to_local(idx, 0, ty);
        } else {
            self.emit_local_set(idx);
        }
        Ok(())
    }

    fn emit_normalize_int_scalar(&mut self, sk: ScalarKind) {
        match sk {
            ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32 => {
                self.emit_i64_const(sk.mask_u64() as i64);
                self.code.push(0x83); // i64.and
            }
            ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32 => {
                let sh = (64 - sk.bit_width()) as i64;
                self.emit_i64_const(sh);
                self.code.push(0x86); // i64.shl
                self.emit_i64_const(sh);
                self.code.push(0x87); // i64.shr_s
            }
            _ => {}
        }
    }

    fn emit_normalize_float_scalar(&mut self, sk: ScalarKind) {
        match sk {
            ScalarKind::F16 => self.emit_call(self.rt.round_f16),
            ScalarKind::BF16 => self.emit_call(self.rt.round_bf16),
            _ => {}
        }
    }

    fn scalar_kind_of_expr(&self, expr: &Expr) -> Option<ScalarKind> {
        match &expr.kind {
            ExprKind::Ident(s) => self.local_scalars.get(s).copied().flatten(),
            ExprKind::Cast { ty, .. } => ty_to_scalar_kind(ty, &self.meta.aliases),
            ExprKind::Call { callee, .. } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    self.sigs.get(fname).and_then(|s| s.ret_scalar)
                } else {
                    None
                }
            }
            ExprKind::Field { target, field } => {
                let tt = self.infer_expr_taut_ty(target)?;
                let (_, fty) = self.resolve_record_field(&tt, field)?;
                ty_to_scalar_kind(&fty, &self.meta.aliases)
            }
            ExprKind::TupleIndex { target, index } => {
                let tt = self.infer_expr_taut_ty(target)?;
                if let TypeExpr::Tuple(ts, _) = resolve_alias_base(&tt, &self.meta.aliases) {
                    ts.get(*index)
                        .and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases))
                } else {
                    None
                }
            }
            ExprKind::Index { target, .. } => {
                let tt = self.infer_expr_taut_ty(target)?;
                let et = self.list_elem_ty(&tt)?;
                ty_to_scalar_kind(&et, &self.meta.aliases)
            }
            ExprKind::Unary { op: UnOp::Neg | UnOp::BitNot, expr: inner } => {
                self.scalar_kind_of_expr(inner)
            }
            ExprKind::Binary { op, left, right }
                if !matches!(
                    op,
                    BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                        | BinOp::And
                        | BinOp::Or
                ) =>
            {
                let lk = self.scalar_kind_of_expr(left);
                let rk = self.scalar_kind_of_expr(right);
                match (lk, rk) {
                    (Some(k), _) if k != ScalarKind::I64 => Some(k),
                    (_, Some(k)) if k != ScalarKind::I64 => Some(k),
                    (Some(k), _) | (_, Some(k)) => Some(k),
                    _ => None,
                }
            }
            ExprKind::If { then_block, else_branch, .. } => then_block
                .tail
                .as_deref()
                .and_then(|t| self.scalar_kind_of_expr(t))
                .or_else(|| else_branch.as_deref().and_then(|e| self.scalar_kind_of_expr(e))),
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                b.tail.as_deref().and_then(|t| self.scalar_kind_of_expr(t))
            }
            _ => None,
        }
    }

    fn named_ty(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
        TypeExpr::Named {
            name: name.to_string(),
            version: None,
            args,
            span: Span::default(),
        }
    }

    fn resolve_record_field(&self, ty: &TypeExpr, field: &str) -> Option<(usize, TypeExpr)> {
        let TypeExpr::Named { name, .. } = resolve_alias_base(ty, &self.meta.aliases) else {
            return None;
        };
        let fields = self.meta.records.get(name)?;
        fields
            .iter()
            .enumerate()
            .find(|(_, (fnm, _))| fnm == field)
            .map(|(i, (_, fty))| (i, fty.clone()))
    }

    fn list_elem_ty(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        match resolve_alias_base(ty, &self.meta.aliases) {
            TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
                Some(args[0].clone())
            }
            TypeExpr::Array { elem, .. } => Some((**elem).clone()),
            _ => None,
        }
    }

    fn is_text_ty(&self, ty: &TypeExpr) -> bool {
        matches!(resolve_alias_base(ty, &self.meta.aliases), TypeExpr::Named { name, .. } if name == "Text")
    }

    fn infer_expr_taut_ty(&self, expr: &Expr) -> Option<TypeExpr> {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::UnitValue { .. } => Some(Self::named_ty("Int", vec![])),
            ExprKind::Float(_) => Some(Self::named_ty("Float", vec![])),
            ExprKind::Bool(_) => Some(Self::named_ty("Bool", vec![])),
            ExprKind::Str(_) => Some(Self::named_ty("Text", vec![])),
            ExprKind::Ident(s) => {
                if let Some(t) = self.local_taut_tys.get(s) {
                    return Some(t.clone());
                }
                if let Some(en) = self.meta.variant_enum.get(s) {
                    return Some(Self::named_ty(en, vec![]));
                }
                None
            }
            ExprKind::Cast { ty, .. } => Some(ty.clone()),
            ExprKind::TryCast { ty, .. } => Some(Self::named_ty(
                "Result",
                vec![ty.clone(), Self::named_ty("Text", vec![])],
            )),
            ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. } => {
                Some(Self::named_ty(name, vec![]))
            }
            ExprKind::Tuple(es) => {
                let ts: Vec<TypeExpr> = es
                    .iter()
                    .map(|e| self.infer_expr_taut_ty(e).unwrap_or_else(|| Self::named_ty("Int", vec![])))
                    .collect();
                Some(TypeExpr::Tuple(ts, Span::default()))
            }
            ExprKind::List(es) => {
                let elem = es
                    .first()
                    .and_then(|e| self.infer_expr_taut_ty(e))
                    .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                Some(Self::named_ty("List", vec![elem]))
            }
            ExprKind::ArrayRepeat { value, len } => {
                let elem = self
                    .infer_expr_taut_ty(value)
                    .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                Some(TypeExpr::Array {
                    elem: Box::new(elem),
                    len: *len,
                    span: Span::default(),
                })
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(en) = &target.kind {
                    let qual = format!("{en}.{field}");
                    if self.meta.enum_tags.contains_key(&qual) {
                        return Some(Self::named_ty(en, vec![]));
                    }
                }
                let tt = self.infer_expr_taut_ty(target)?;
                let (_, fty) = self.resolve_record_field(&tt, field)?;
                Some(fty)
            }
            ExprKind::TupleIndex { target, index } => {
                let tt = self.infer_expr_taut_ty(target)?;
                if let TypeExpr::Tuple(ts, _) = resolve_alias_base(&tt, &self.meta.aliases) {
                    ts.get(*index).cloned()
                } else {
                    None
                }
            }
            ExprKind::Index { target, index } => {
                let tt = self.infer_expr_taut_ty(target)?;
                if matches!(&index.kind, ExprKind::Range { .. }) {
                    return Some(tt);
                }
                self.list_elem_ty(&tt)
            }
            ExprKind::Try(inner) => {
                let tt = self.infer_expr_taut_ty(inner)?;
                if let TypeExpr::Named { name, args, .. } = resolve_alias_base(&tt, &self.meta.aliases) {
                    if (name == "Option" || name == "Result") && !args.is_empty() {
                        return Some(args[0].clone());
                    }
                }
                None
            }
            ExprKind::Call { callee, args } => {
                match &callee.kind {
                    ExprKind::Ident(fname) => {
                        if fname == "Some" {
                            let inner = args
                                .first()
                                .and_then(|a| self.infer_expr_taut_ty(&a.value))
                                .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                            return Some(Self::named_ty("Option", vec![inner]));
                        }
                        if fname == "Ok" {
                            let inner = args
                                .first()
                                .and_then(|a| self.infer_expr_taut_ty(&a.value))
                                .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                            return Some(Self::named_ty("Result", vec![inner, Self::named_ty("Int", vec![])]));
                        }
                        if fname == "Err" {
                            let e = args
                                .first()
                                .and_then(|a| self.infer_expr_taut_ty(&a.value))
                                .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                            return Some(Self::named_ty("Result", vec![Self::named_ty("Int", vec![]), e]));
                        }
                        if fname == "buf_to_text" || fname == "buf_finish" || fname == "buf_str" {
                            return Some(Self::named_ty("Text", vec![]));
                        }
                        if fname == "len" {
                            return Some(Self::named_ty("Int", vec![]));
                        }
                        if fname == "list_filled" {
                            let elem = args
                                .get(1)
                                .and_then(|a| self.infer_expr_taut_ty(&a.value))
                                .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                            return Some(Self::named_ty("List", vec![elem]));
                        }
                        if let Some(en) = self.meta.variant_enum.get(fname) {
                            return Some(Self::named_ty(en, vec![]));
                        }
                        self.sigs.get(fname).and_then(|s| s.ret_taut_ty.clone())
                    }
                    ExprKind::Field { target, field } => {
                        if let ExprKind::Ident(en) = &target.kind {
                            let qual = format!("{en}.{field}");
                            if self.meta.enum_tags.contains_key(&qual) {
                                if en == "Option" && field == "Some" {
                                    let inner = args
                                        .first()
                                        .and_then(|a| self.infer_expr_taut_ty(&a.value))
                                        .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                                    return Some(Self::named_ty("Option", vec![inner]));
                                }
                                if en == "Result" && field == "Ok" {
                                    let inner = args
                                        .first()
                                        .and_then(|a| self.infer_expr_taut_ty(&a.value))
                                        .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                                    return Some(Self::named_ty("Result", vec![inner, Self::named_ty("Int", vec![])]));
                                }
                                return Some(Self::named_ty(en, vec![]));
                            }
                        }
                        if field == "len" {
                            return Some(Self::named_ty("Int", vec![]));
                        }
                        if field == "pop" {
                            let elem = self
                                .infer_expr_taut_ty(target)
                                .and_then(|t| self.list_elem_ty(&t))
                                .unwrap_or_else(|| Self::named_ty("Int", vec![]));
                            return Some(Self::named_ty("Option", vec![elem]));
                        }
                        None
                    }
                    _ => None,
                }
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => {
                    Some(Self::named_ty("Bool", vec![]))
                }
                BinOp::Concat => self.infer_expr_taut_ty(left).or_else(|| self.infer_expr_taut_ty(right)),
                _ => self.infer_expr_taut_ty(left).or_else(|| self.infer_expr_taut_ty(right)),
            },
            ExprKind::Unary { op, expr } => {
                if *op == UnOp::Not {
                    Some(Self::named_ty("Bool", vec![]))
                } else {
                    self.infer_expr_taut_ty(expr)
                }
            }
            ExprKind::If { then_block, else_branch, .. } => then_block
                .tail
                .as_deref()
                .and_then(|t| self.infer_expr_taut_ty(t))
                .or_else(|| else_branch.as_deref().and_then(|e| self.infer_expr_taut_ty(e))),
            ExprKind::Match { arms, .. } => arms
                .iter()
                .find_map(|a| self.infer_expr_taut_ty(&a.body)),
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                b.tail.as_deref().and_then(|t| self.infer_expr_taut_ty(t))
            }
            _ => None,
        }
    }

    fn resolve_variant_payload_tys(&self, scrut_ty: Option<&TypeExpr>, vname: &str) -> Vec<TypeExpr> {
        let short = vname.rsplit('.').next().unwrap_or(vname);
        if let Some(st) = scrut_ty {
            if let TypeExpr::Named { name, args, .. } = resolve_alias_base(st, &self.meta.aliases) {
                if name == "Option" && short == "Some" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
                if name == "Result" && short == "Ok" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
                if name == "Result" && short == "Err" && args.len() >= 2 {
                    return vec![args[1].clone()];
                }
                let qual = format!("{name}.{short}");
                if let Some(ps) = self.meta.variant_payloads.get(&qual) {
                    return ps.clone();
                }
            }
        }
        self.meta
            .variant_payloads
            .get(vname)
            .or_else(|| self.meta.variant_payloads.get(short))
            .cloned()
            .unwrap_or_default()
    }

    fn resolve_variant_tag(&self, scrut_ty: Option<&TypeExpr>, vname: &str) -> Result<i64, String> {
        if let Some(&t) = self.meta.enum_tags.get(vname) {
            return Ok(t);
        }
        let short = vname.rsplit('.').next().unwrap_or(vname);
        if let Some(st) = scrut_ty {
            if let TypeExpr::Named { name, .. } = resolve_alias_base(st, &self.meta.aliases) {
                let qual = format!("{name}.{short}");
                if let Some(&t) = self.meta.enum_tags.get(&qual) {
                    return Ok(t);
                }
            }
        }
        self.meta
            .enum_tags
            .get(short)
            .copied()
            .ok_or_else(|| format!("unknown enum variant `{}` in wasm32 backend", vname))
    }

    fn emit_defers_from(&mut self, start_depth: usize) -> Result<(), String> {
        let scopes: Vec<Vec<Block>> = self.defer_scopes[start_depth..].to_vec();
        for scope in scopes.into_iter().rev() {
            for blk in scope.into_iter().rev() {
                let _ = self.emit_block(&blk, false)?;
            }
        }
        Ok(())
    }

    fn emit_checked_i64_arith(
        &mut self,
        op: BinOp,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
    ) {
        if proved_no_ov {
            match op {
                BinOp::Add => self.code.push(0x7C),
                BinOp::Sub => self.code.push(0x7D),
                _ => self.code.push(0x7E),
            }
            if let Some(k) = sk {
                self.emit_normalize_int_scalar(k);
            }
            return;
        }
        let r_tmp = self.alloc_temp(WasmTy::I64);
        let l_tmp = self.alloc_temp(WasmTy::I64);
        let res_tmp = self.alloc_temp(WasmTy::I64);
        self.emit_local_set(r_tmp);
        self.emit_local_set(l_tmp);
        match (sk, op) {
            (None | Some(ScalarKind::I64), BinOp::Add) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x7C);
                self.emit_local_set(res_tmp);
                self.emit_local_get(res_tmp);
                self.emit_local_get(l_tmp);
                self.code.push(0x85);
                self.emit_local_get(res_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x85);
                self.code.push(0x83);
                self.emit_i64_const(0);
                self.code.push(0x53);
                self.emit_trap_if_top_i32();
                self.emit_local_get(res_tmp);
            }
            (None | Some(ScalarKind::I64), BinOp::Sub) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x7D);
                self.emit_local_set(res_tmp);
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x85);
                self.emit_local_get(l_tmp);
                self.emit_local_get(res_tmp);
                self.code.push(0x85);
                self.code.push(0x83);
                self.emit_i64_const(0);
                self.code.push(0x53);
                self.emit_trap_if_top_i32();
                self.emit_local_get(res_tmp);
            }
            (None | Some(ScalarKind::I64), BinOp::Mul) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x7E);
                self.emit_local_set(res_tmp);
                self.emit_local_get(l_tmp);
                self.emit_i64_const(0);
                self.code.push(0x52);
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_local_get(l_tmp);
                self.emit_i64_const(-1);
                self.code.push(0x51);
                self.emit_local_get(r_tmp);
                self.emit_i64_const(i64::MIN);
                self.code.push(0x51);
                self.code.push(0x71);
                self.emit_trap_if_top_i32();
                self.emit_local_get(res_tmp);
                self.emit_local_get(l_tmp);
                self.code.push(0x7F);
                self.emit_local_get(r_tmp);
                self.code.push(0x52);
                self.emit_trap_if_top_i32();
                self.code.push(0x0B);
                self.emit_local_get(res_tmp);
            }
            (Some(ScalarKind::U64), BinOp::Add) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x7C);
                self.emit_local_set(res_tmp);
                self.emit_local_get(res_tmp);
                self.emit_local_get(l_tmp);
                self.code.push(0x54);
                self.emit_trap_if_top_i32();
                self.emit_local_get(res_tmp);
            }
            (Some(ScalarKind::U64), BinOp::Sub) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x54);
                self.emit_trap_if_top_i32();
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x7D);
            }
            (Some(ScalarKind::U64), BinOp::Mul) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x7E);
                self.emit_local_set(res_tmp);
                self.emit_local_get(l_tmp);
                self.emit_i64_const(0);
                self.code.push(0x52);
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_local_get(res_tmp);
                self.emit_local_get(l_tmp);
                self.code.push(0x80);
                self.emit_local_get(r_tmp);
                self.code.push(0x52);
                self.emit_trap_if_top_i32();
                self.code.push(0x0B);
                self.emit_local_get(res_tmp);
            }
            (Some(k @ (ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32)), _) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(match op {
                    BinOp::Add => 0x7C,
                    BinOp::Sub => 0x7D,
                    _ => 0x7E,
                });
                self.emit_local_set(res_tmp);
                let lo = k.min_i128().unwrap() as i64;
                let hi = k.max_i128().unwrap() as i64;
                self.emit_local_get(res_tmp);
                self.emit_i64_const(lo);
                self.code.push(0x53);
                self.emit_local_get(res_tmp);
                self.emit_i64_const(hi);
                self.code.push(0x55);
                self.code.push(0x72);
                self.emit_trap_if_top_i32();
                self.emit_local_get(res_tmp);
            }
            (Some(k @ (ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32)), BinOp::Sub) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x54);
                self.emit_trap_if_top_i32();
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(0x7D);
                self.emit_normalize_int_scalar(k);
            }
            (Some(k @ (ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32)), _) => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(if op == BinOp::Add { 0x7C } else { 0x7E });
                self.emit_local_set(res_tmp);
                let hi = k.max_i128().unwrap() as i64;
                self.emit_local_get(res_tmp);
                self.emit_i64_const(hi);
                self.code.push(0x56);
                self.emit_trap_if_top_i32();
                self.emit_local_get(res_tmp);
                self.emit_normalize_int_scalar(k);
            }
            _ => {
                self.emit_local_get(l_tmp);
                self.emit_local_get(r_tmp);
                self.code.push(match op {
                    BinOp::Add => 0x7C,
                    BinOp::Sub => 0x7D,
                    _ => 0x7E,
                });
            }
        }
    }

    fn emit_checked_i64_div_rem(
        &mut self,
        is_rem: bool,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
    ) {
        let is_unsigned = sk.is_some_and(|k| k.is_unsigned());
        if is_unsigned {
            self.code.push(if is_rem { 0x82 } else { 0x80 });
            if let Some(k) = sk {
                self.emit_normalize_int_scalar(k);
            }
            return;
        }
        if !proved_no_ov {
            let r_tmp = self.alloc_temp(WasmTy::I64);
            let l_tmp = self.alloc_temp(WasmTy::I64);
            self.emit_local_set(r_tmp);
            self.emit_local_set(l_tmp);
            let ty_min = sk.and_then(|k| k.min_i128()).unwrap_or(i64::MIN as i128) as i64;
            self.emit_local_get(l_tmp);
            self.emit_i64_const(ty_min);
            self.code.push(0x51);
            self.emit_local_get(r_tmp);
            self.emit_i64_const(-1);
            self.code.push(0x51);
            self.code.push(0x71);
            self.emit_trap_if_top_i32();
            self.emit_local_get(l_tmp);
            self.emit_local_get(r_tmp);
        }
        self.code.push(if is_rem { 0x81 } else { 0x7F });
        if let Some(k) = sk {
            self.emit_normalize_int_scalar(k);
        }
    }

    fn emit_checked_i64_shift(
        &mut self,
        is_shl: bool,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
    ) {
        let is_unsigned = sk.is_some_and(|k| k.is_unsigned());
        let bits = sk.map(|k| k.bit_width()).unwrap_or(64) as i64;
        if !proved_no_ov {
            let r_tmp = self.alloc_temp(WasmTy::I64);
            self.emit_local_set(r_tmp);
            self.emit_local_get(r_tmp);
            self.emit_i64_const(bits);
            self.code.push(0x5A);
            self.emit_trap_if_top_i32();
            self.emit_local_get(r_tmp);
        }
        let op_byte = if is_shl {
            0x86
        } else if is_unsigned {
            0x88
        } else {
            0x87
        };
        self.code.push(op_byte);
        if let Some(k) = sk {
            self.emit_normalize_int_scalar(k);
        }
    }

    fn emit_as(&mut self, value: &Expr, ty: WasmTy) -> Result<(), String> {
        let actual = self.emit_expr(value)?;
        self.code.extend(conversion(actual, ty));
        Ok(())
    }

    fn emit_block(&mut self, blk: &Block, want_val: bool) -> Result<WasmTy, String> {
        Ok(self.emit_block_branch(blk, want_val)?.unwrap_or(WasmTy::I64))
    }

    fn emit_block_branch(&mut self, blk: &Block, want_val: bool) -> Result<Option<WasmTy>, String> {
        let saved_locals = self.locals.clone();
        let saved_inout = self.inout_locals.clone();
        let saved_scalars = self.local_scalars.clone();
        let saved_taut = self.local_taut_tys.clone();
        self.defer_scopes.push(Vec::new());
        let res = (|| -> Result<Option<WasmTy>, String> {
            for s in &blk.stmts {
                self.emit_stmt(s)?;
            }
            let defers = self.defer_scopes.pop().unwrap_or_default();
            if let Some(t) = &blk.tail {
                let maybe_ty = self.emit_expr_opt(t)?;
                match maybe_ty {
                    Some(ty) => {
                        if !defers.is_empty() {
                            if want_val {
                                let tmp = self.alloc_temp(ty);
                                self.emit_local_set(tmp);
                                for d in defers.into_iter().rev() {
                                    let _ = self.emit_block(&d, false)?;
                                }
                                self.emit_local_get(tmp);
                            } else {
                                self.code.push(0x1A);
                                for d in defers.into_iter().rev() {
                                    let _ = self.emit_block(&d, false)?;
                                }
                            }
                        } else if !want_val {
                            self.code.push(0x1A);
                        }
                        Ok(Some(ty))
                    }
                    None => Ok(None),
                }
            } else {
                let diverges = matches!(
                    blk.stmts.last(),
                    Some(Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. })
                );
                if diverges {
                    Ok(None)
                } else {
                    for d in defers.into_iter().rev() {
                        let _ = self.emit_block(&d, false)?;
                    }
                    if want_val {
                        self.emit_i64_const(0);
                    }
                    Ok(Some(WasmTy::I64))
                }
            }
        })();
        self.locals = saved_locals;
        self.inout_locals = saved_inout;
        self.local_scalars = saved_scalars;
        self.local_taut_tys = saved_taut;
        res
    }

    fn emit_expr_opt(&mut self, expr: &Expr) -> Result<Option<WasmTy>, String> {
        match &expr.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let _ = self.emit_expr(cond)?;
                self.code.extend_from_slice(&[0x42, 0x00, 0x52]); // i64 != 0 -> i32
                let has_else = else_branch.is_some();
                let if_ty_pos = self.code.len() + 1;
                if has_else {
                    self.code.extend_from_slice(&[0x04, WasmTy::I64.byte()]);
                } else {
                    self.code.extend_from_slice(&[0x04, 0x40]);
                }
                self.nesting += 1;
                let t_ty = self.emit_block_branch(then_block, has_else)?;
                let mut both_diverge = false;
                let final_ty = if let Some(eb) = else_branch {
                    let then_end = self.code.len();
                    self.code.push(0x05); // else
                    let e_ty = match &eb.kind {
                        ExprKind::Block(b) | ExprKind::Unsafe(b) => self.emit_block_branch(b, true)?,
                        _ => self.emit_expr_opt(eb)?,
                    };
                    match (t_ty, e_ty) {
                        (Some(a), Some(b)) if a == b => {
                            self.code[if_ty_pos] = a.byte();
                            Some(a)
                        }
                        (Some(WasmTy::F32), Some(WasmTy::F64))
                        | (Some(WasmTy::F64), Some(WasmTy::F32)) => {
                            if t_ty == Some(WasmTy::F32) {
                                self.code.insert(then_end, 0xBB);
                            }
                            if e_ty == Some(WasmTy::F32) {
                                self.code.push(0xBB);
                            }
                            self.code[if_ty_pos] = WasmTy::F64.byte();
                            Some(WasmTy::F64)
                        }
                        (Some(a), None) => {
                            self.code[if_ty_pos] = a.byte();
                            Some(a)
                        }
                        (None, Some(b)) => {
                            self.code[if_ty_pos] = b.byte();
                            Some(b)
                        }
                        (None, None) => {
                            self.code[if_ty_pos] = 0x40;
                            both_diverge = true;
                            None
                        }
                        (Some(a), Some(b)) => {
                            return Err(format!(
                                "wasm32 if/else branch type mismatch: {:?} vs {:?}",
                                a, b
                            ));
                        }
                    }
                } else {
                    Some(WasmTy::I64)
                };
                self.nesting -= 1;
                self.code.push(0x0B); // end
                if both_diverge {
                    self.code.push(0x00); // unreachable
                } else if !has_else {
                    self.emit_i64_const(0);
                }
                Ok(final_ty)
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                self.emit_block_branch(b, true)
            }
            _ => Ok(Some(self.emit_expr(expr)?)),
        }
    }

    fn emit_compound_op(
        &mut self,
        vty: WasmTy,
        op: &AssignOp,
        sk: Option<ScalarKind>,
        proved: bool,
    ) -> Result<(), String> {
        match (vty, op) {
            (WasmTy::I64, AssignOp::AddSet) => self.emit_checked_i64_arith(BinOp::Add, sk, proved),
            (WasmTy::I64, AssignOp::SubSet) => self.emit_checked_i64_arith(BinOp::Sub, sk, proved),
            (WasmTy::I64, AssignOp::MulSet) => self.emit_checked_i64_arith(BinOp::Mul, sk, proved),
            (WasmTy::I64, AssignOp::DivSet) => self.emit_checked_i64_div_rem(false, sk, proved),
            (WasmTy::I64, AssignOp::BitAndSet) => {
                self.code.push(0x83);
                if let Some(k) = sk {
                    self.emit_normalize_int_scalar(k);
                }
            }
            (WasmTy::I64, AssignOp::BitOrSet) => {
                self.code.push(0x84);
                if let Some(k) = sk {
                    self.emit_normalize_int_scalar(k);
                }
            }
            (WasmTy::I64, AssignOp::BitXorSet) => {
                self.code.push(0x85);
                if let Some(k) = sk {
                    self.emit_normalize_int_scalar(k);
                }
            }
            (WasmTy::I64, AssignOp::ShlSet) => self.emit_checked_i64_shift(true, sk, proved),
            (WasmTy::I64, AssignOp::ShrSet) => self.emit_checked_i64_shift(false, sk, proved),
            (WasmTy::F32, AssignOp::AddSet) => {
                self.code.push(0x92);
                if let Some(k) = sk {
                    self.emit_normalize_float_scalar(k);
                }
            }
            (WasmTy::F32, AssignOp::SubSet) => {
                self.code.push(0x93);
                if let Some(k) = sk {
                    self.emit_normalize_float_scalar(k);
                }
            }
            (WasmTy::F32, AssignOp::MulSet) => {
                self.code.push(0x94);
                if let Some(k) = sk {
                    self.emit_normalize_float_scalar(k);
                }
            }
            (WasmTy::F32, AssignOp::DivSet) => {
                self.code.push(0x95);
                if let Some(k) = sk {
                    self.emit_normalize_float_scalar(k);
                }
            }
            (WasmTy::F64, AssignOp::AddSet) => self.code.push(0xA0),
            (WasmTy::F64, AssignOp::SubSet) => self.code.push(0xA1),
            (WasmTy::F64, AssignOp::MulSet) => self.code.push(0xA2),
            (WasmTy::F64, AssignOp::DivSet) => self.code.push(0xA3),
            _ => return Err(format!("unsupported assign op {:?} in wasm32", op)),
        }
        Ok(())
    }

    fn emit_stmt(&mut self, stmt: &Stmt) -> Result<(), String> {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let vty = self.emit_expr(value)?;
                let target_ty = ty
                    .as_ref()
                    .map(|t| ty_to_wasm(t, &self.meta.aliases))
                    .unwrap_or(vty);
                let sk = ty
                    .as_ref()
                    .and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases))
                    .or_else(|| self.scalar_kind_of_expr(value));
                let taut_ty = ty.clone().or_else(|| self.infer_expr_taut_ty(value));
                if name == "_" {
                    self.code.push(0x1A); // drop
                } else {
                    self.code.extend(conversion(vty, target_ty));
                    if target_ty == WasmTy::I64 {
                        if let Some(k) = sk {
                            self.emit_normalize_int_scalar(k);
                        }
                    } else if target_ty == WasmTy::F32 {
                        if let Some(k) = sk {
                            self.emit_normalize_float_scalar(k);
                        }
                    }
                    let idx = self.alloc_local(name, target_ty);
                    self.local_scalars.insert(name.clone(), sk);
                    if let Some(tt) = taut_ty {
                        self.local_taut_tys.insert(name.clone(), tt);
                    }
                    self.emit_local_set(idx);
                }
            }
            Stmt::LetTuple { names, ty, value, .. } => {
                let _ = self.emit_expr(value)?;
                let tup_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_local_set(tup_ptr);
                let tup_ty = ty.clone().or_else(|| self.infer_expr_taut_ty(value));
                let elem_tys: Vec<Option<TypeExpr>> = match tup_ty
                    .as_ref()
                    .map(|t| resolve_alias_base(t, &self.meta.aliases))
                {
                    Some(TypeExpr::Tuple(ts, _)) => ts.iter().cloned().map(Some).collect(),
                    _ => vec![None; names.len()],
                };
                for (i, nm) in names.iter().enumerate() {
                    if nm == "_" {
                        continue;
                    }
                    let et = elem_tys.get(i).and_then(|o| o.clone());
                    let wty = et
                        .as_ref()
                        .map(|t| ty_to_wasm(t, &self.meta.aliases))
                        .unwrap_or(WasmTy::I64);
                    let sk = et
                        .as_ref()
                        .and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases));
                    self.emit_load_slot_from_local(tup_ptr, (i * 8) as u32, wty);
                    let lidx = self.alloc_local(nm, wty);
                    self.local_scalars.insert(nm.clone(), sk);
                    if let Some(t) = et {
                        self.local_taut_tys.insert(nm.clone(), t);
                    }
                    self.emit_local_set(lidx);
                }
            }
            Stmt::Assign {
                id: stmt_id,
                target,
                op,
                value,
                ..
            } => {
                let proved = self.is_proved_no_ov(*stmt_id);
                match &target.kind {
                    ExprKind::Ident(vname) => {
                        let Some(&(_, vty)) = self.locals.get(vname) else {
                            return Err(format!("unknown local `{}` in wasm32 assign", vname));
                        };
                        let sk = self.local_scalars.get(vname).copied().flatten();
                        if *op == AssignOp::Set {
                            self.emit_as(value, vty)?;
                            if vty == WasmTy::I64 {
                                if let Some(k) = sk {
                                    self.emit_normalize_int_scalar(k);
                                }
                            } else if vty == WasmTy::F32 {
                                if let Some(k) = sk {
                                    self.emit_normalize_float_scalar(k);
                                }
                            }
                        } else {
                            self.emit_read_named_local(vname)?;
                            self.emit_as(value, vty)?;
                            self.emit_compound_op(vty, op, sk, proved)?;
                        }
                        self.emit_write_named_local(vname)?;
                    }
                    ExprKind::Field { target: rec_expr, field } => {
                        let rec_ty = self
                            .infer_expr_taut_ty(rec_expr)
                            .ok_or_else(|| format!("cannot infer record type for `.{}` assign in wasm32", field))?;
                        let (fidx, fty) = self
                            .resolve_record_field(&rec_ty, field)
                            .ok_or_else(|| format!("unknown field `{}` in wasm32 assign", field))?;
                        let fwty = ty_to_wasm(&fty, &self.meta.aliases);
                        let fsk = ty_to_scalar_kind(&fty, &self.meta.aliases);
                        let _ = self.emit_expr(rec_expr)?;
                        let rptr = self.alloc_temp(WasmTy::I64);
                        self.emit_local_set(rptr);
                        if *op == AssignOp::Set {
                            self.emit_as(value, fwty)?;
                            if fwty == WasmTy::I64 {
                                if let Some(k) = fsk {
                                    self.emit_normalize_int_scalar(k);
                                }
                            } else if fwty == WasmTy::F32 {
                                if let Some(k) = fsk {
                                    self.emit_normalize_float_scalar(k);
                                }
                            }
                        } else {
                            self.emit_load_slot_from_local(rptr, (fidx * 8) as u32, fwty);
                            self.emit_as(value, fwty)?;
                            self.emit_compound_op(fwty, op, fsk, proved)?;
                        }
                        self.emit_store_slot_to_local(rptr, (fidx * 8) as u32, fwty);
                    }
                    ExprKind::Index { target: arr_expr, index } => {
                        let elem_ty = self
                            .infer_expr_taut_ty(arr_expr)
                            .and_then(|t| self.list_elem_ty(&t));
                        let ewty = elem_ty
                            .as_ref()
                            .map(|t| ty_to_wasm(t, &self.meta.aliases))
                            .unwrap_or(WasmTy::I64);
                        let esk = elem_ty
                            .as_ref()
                            .and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases));
                        let _ = self.emit_expr(arr_expr)?;
                        let hdr = self.alloc_temp(WasmTy::I64);
                        self.emit_local_set(hdr);
                        let _ = self.emit_expr(index)?;
                        let idx_tmp = self.alloc_temp(WasmTy::I64);
                        self.emit_local_set(idx_tmp);
                        // Bounds check: idx < 0 || idx >= len => trap
                        self.emit_local_get(idx_tmp);
                        self.emit_i64_const(0);
                        self.code.push(0x53); // lt_s
                        self.emit_local_get(idx_tmp);
                        self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                        self.code.push(0x59); // ge_s
                        self.code.push(0x72); // i32.or
                        self.emit_trap_if_top_i32();
                        // slot_ptr = data_ptr + idx * 8
                        let slot_ptr = self.alloc_temp(WasmTy::I64);
                        self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                        self.emit_local_get(idx_tmp);
                        self.emit_i64_const(3);
                        self.code.push(0x86); // shl 3
                        self.code.push(0x7C); // i64.add
                        self.emit_local_set(slot_ptr);
                        if *op == AssignOp::Set {
                            self.emit_as(value, ewty)?;
                            if ewty == WasmTy::I64 {
                                if let Some(k) = esk {
                                    self.emit_normalize_int_scalar(k);
                                }
                            } else if ewty == WasmTy::F32 {
                                if let Some(k) = esk {
                                    self.emit_normalize_float_scalar(k);
                                }
                            }
                        } else {
                            self.emit_load_slot_from_local(slot_ptr, 0, ewty);
                            self.emit_as(value, ewty)?;
                            self.emit_compound_op(ewty, op, esk, proved)?;
                        }
                        self.emit_store_slot_to_local(slot_ptr, 0, ewty);
                    }
                    _ => return Err("unsupported assignment target in wasm32 backend".into()),
                }
            }
            Stmt::Return { value, .. } => {
                let has_defers = self.defer_scopes.iter().any(|s| !s.is_empty());
                if let Some(v) = value {
                    let ty = self
                        .return_ty
                        .ok_or("value returned from a void wasm32 function")?;
                    self.emit_as(v, ty)?;
                    if has_defers {
                        let rtmp = self.alloc_temp(ty);
                        self.emit_local_set(rtmp);
                        self.emit_defers_from(0)?;
                        self.emit_local_get(rtmp);
                    }
                } else if has_defers {
                    self.emit_defers_from(0)?;
                }
                self.code.push(0x0F); // return
            }
            Stmt::While { cond, body, .. } => {
                self.code.extend_from_slice(&[0x02, 0x40]); // block void
                self.code.extend_from_slice(&[0x03, 0x40]); // loop void
                let break_nest = self.nesting + 1;
                let cont_nest = self.nesting + 2;
                let defer_depth = self.defer_scopes.len();
                self.nesting += 2;
                self.loop_depths.push((break_nest, cont_nest, defer_depth));

                let _ = self.emit_expr(cond)?;
                self.code.push(0x50); // i64.eqz
                self.code.push(0x0D); // br_if 1 ($break)
                push_uleb(&mut self.code, 1);

                let _ = self.emit_block(body, false)?;
                self.code.push(0x0C); // br 0 ($cont)
                push_uleb(&mut self.code, 0);

                self.loop_depths.pop();
                self.nesting -= 2;
                self.code.push(0x0B); // end loop
                self.code.push(0x0B); // end block
            }
            Stmt::For {
                binding,
                iter,
                step,
                body,
                ..
            } => {
                self.emit_for_stmt(binding, iter, step.as_deref(), body)?;
            }
            Stmt::Break { .. } => {
                if let Some(&(break_nest, _, defer_depth)) = self.loop_depths.last() {
                    self.emit_defers_from(defer_depth)?;
                    let rel = self.nesting - break_nest;
                    self.code.push(0x0C);
                    push_uleb(&mut self.code, rel);
                }
            }
            Stmt::Continue { .. } => {
                if let Some(&(_, cont_nest, defer_depth)) = self.loop_depths.last() {
                    self.emit_defers_from(defer_depth)?;
                    let rel = self.nesting - cont_nest;
                    self.code.push(0x0C);
                    push_uleb(&mut self.code, rel);
                }
            }
            Stmt::Defer { body, .. } => {
                if let Some(scope) = self.defer_scopes.last_mut() {
                    scope.push(body.clone());
                }
            }
            Stmt::Mutate { target, body, .. } => {
                // Ensure value-semantics isolation: shallow-copy record/list header if known
                if let Some(tt) = self.local_taut_tys.get(target).cloned() {
                    if let TypeExpr::Named { name, .. } = resolve_alias_base(&tt, &self.meta.aliases) {
                        if let Some(fields) = self.meta.records.get(name).cloned() {
                            let nbytes = (fields.len().max(1) * 8) as i32;
                            let old_ptr = self.alloc_temp(WasmTy::I64);
                            self.emit_read_named_local(target)?;
                            self.emit_local_set(old_ptr);
                            let new_ptr = self.alloc_temp(WasmTy::I64);
                            self.emit_alloc_bytes(nbytes);
                            self.emit_local_set(new_ptr);
                            for i in 0..fields.len() {
                                self.emit_load_slot_from_local(old_ptr, (i * 8) as u32, WasmTy::I64);
                                self.emit_store_slot_to_local(new_ptr, (i * 8) as u32, WasmTy::I64);
                            }
                            self.emit_local_get(new_ptr);
                            self.emit_write_named_local(target)?;
                        }
                    }
                }
                let _ = self.emit_block(body, false)?;
            }
            Stmt::Phase { body, .. } => {
                let _ = self.emit_block(body, false)?;
            }
            Stmt::Assert { cond, .. } => {
                let _ = self.emit_expr(cond)?;
                self.code.push(0x50);
                self.emit_trap_if_top_i32();
            }
            Stmt::Expr { expr, .. } => {
                if let ExprKind::Match { scrutinee, arms } = &expr.kind {
                    let _ = self.emit_match(scrutinee, arms, false)?;
                } else {
                    let _ = self.emit_expr(expr)?;
                    self.code.push(0x1A); // drop
                }
            }
            Stmt::Ghost { .. } => {}
        }
        Ok(())
    }

    fn emit_for_stmt(
        &mut self,
        binding: &ForBinding,
        iter: &Expr,
        step: Option<&Expr>,
        body: &Block,
    ) -> Result<(), String> {
        let saved_locals = self.locals.clone();
        let saved_inout = self.inout_locals.clone();
        let saved_scalars = self.local_scalars.clone();
        let saved_taut = self.local_taut_tys.clone();

        if let ExprKind::Range { start, end } = &iter.kind {
            let i_var = self.alloc_temp(WasmTy::I64);
            let end_var = self.alloc_temp(WasmTy::I64);
            let step_var = self.alloc_temp(WasmTy::I64);
            self.emit_as(start, WasmTy::I64)?;
            self.emit_local_set(i_var);
            self.emit_as(end, WasmTy::I64)?;
            self.emit_local_set(end_var);
            if let Some(st) = step {
                self.emit_as(st, WasmTy::I64)?;
            } else {
                self.emit_i64_const(1);
            }
            self.emit_local_set(step_var);
            if let ForBinding::Ident(nm) = binding {
                if nm != "_" {
                    self.locals.insert(nm.clone(), (i_var, WasmTy::I64));
                    self.inout_locals.remove(nm);
                    self.local_scalars.insert(nm.clone(), Some(ScalarKind::I64));
                    self.local_taut_tys
                        .insert(nm.clone(), Self::named_ty("Int", vec![]));
                }
            }

            // block $break; loop $head; check exit; block $cont; body; end $cont; i += step; br $head; end; end
            self.code.extend_from_slice(&[0x02, 0x40]); // block $break
            self.code.extend_from_slice(&[0x03, 0x40]); // loop $head
            // exit if (step > 0 && i >= end) || (step < 0 && i <= end) || step == 0
            self.emit_local_get(step_var);
            self.emit_i64_const(0);
            self.code.push(0x55); // gt_s
            self.emit_local_get(i_var);
            self.emit_local_get(end_var);
            self.code.push(0x59); // ge_s
            self.code.push(0x71); // i32.and
            self.emit_local_get(step_var);
            self.emit_i64_const(0);
            self.code.push(0x53); // lt_s
            self.emit_local_get(i_var);
            self.emit_local_get(end_var);
            self.code.push(0x57); // le_s
            self.code.push(0x71);
            self.code.push(0x72); // i32.or
            self.emit_local_get(step_var);
            self.code.push(0x50); // eqz
            self.code.push(0x72); // i32.or
            self.code.extend_from_slice(&[0x0D, 0x01]); // br_if $break

            self.code.extend_from_slice(&[0x02, 0x40]); // block $cont
            let break_nest = self.nesting + 1;
            let cont_nest = self.nesting + 3;
            let defer_depth = self.defer_scopes.len();
            self.nesting += 3;
            self.loop_depths.push((break_nest, cont_nest, defer_depth));

            let _ = self.emit_block(body, false)?;

            self.loop_depths.pop();
            self.nesting -= 3;
            self.code.push(0x0B); // end $cont
            // i += step
            self.emit_local_get(i_var);
            self.emit_local_get(step_var);
            self.code.push(0x7C); // i64.add
            self.emit_local_set(i_var);
            self.code.extend_from_slice(&[0x0C, 0x00]); // br $head
            self.code.push(0x0B); // end $head
            self.code.push(0x0B); // end $break
        } else {
            // Iterate over a List/Array
            let elem_ty = self
                .infer_expr_taut_ty(iter)
                .and_then(|t| self.list_elem_ty(&t));
            let ewty = elem_ty
                .as_ref()
                .map(|t| ty_to_wasm(t, &self.meta.aliases))
                .unwrap_or(WasmTy::I64);
            let esk = elem_ty
                .as_ref()
                .and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases));
            let list_hdr = self.alloc_temp(WasmTy::I64);
            self.emit_as(iter, WasmTy::I64)?;
            self.emit_local_set(list_hdr);
            let len_var = self.alloc_temp(WasmTy::I64);
            self.emit_load_slot_from_local(list_hdr, 0, WasmTy::I64);
            self.emit_local_set(len_var);
            let data_var = self.alloc_temp(WasmTy::I64);
            self.emit_load_slot_from_local(list_hdr, 16, WasmTy::I64);
            self.emit_local_set(data_var);
            let idx_var = self.alloc_temp(WasmTy::I64);
            self.emit_i64_const(0);
            self.emit_local_set(idx_var);

            self.code.extend_from_slice(&[0x02, 0x40]); // block $break
            self.code.extend_from_slice(&[0x03, 0x40]); // loop $head
            self.emit_local_get(idx_var);
            self.emit_local_get(len_var);
            self.code.push(0x59); // ge_s
            self.code.extend_from_slice(&[0x0D, 0x01]); // br_if $break

            self.code.extend_from_slice(&[0x02, 0x40]); // block $cont
            // Load element at data_var + idx * 8
            let slot_ptr = self.alloc_temp(WasmTy::I64);
            self.emit_local_get(data_var);
            self.emit_local_get(idx_var);
            self.emit_i64_const(3);
            self.code.push(0x86);
            self.code.push(0x7C);
            self.emit_local_set(slot_ptr);

            match binding {
                ForBinding::Ident(nm) => {
                    if nm != "_" {
                        self.emit_load_slot_from_local(slot_ptr, 0, ewty);
                        let ev = self.alloc_local(nm, ewty);
                        self.local_scalars.insert(nm.clone(), esk);
                        if let Some(et) = &elem_ty {
                            self.local_taut_tys.insert(nm.clone(), et.clone());
                        }
                        self.emit_local_set(ev);
                    }
                }
                ForBinding::Tuple(nms) => {
                    let tup_ptr = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(slot_ptr, 0, WasmTy::I64);
                    self.emit_local_set(tup_ptr);
                    let elem_parts: Vec<Option<TypeExpr>> = match elem_ty
                        .as_ref()
                        .map(|t| resolve_alias_base(t, &self.meta.aliases))
                    {
                        Some(TypeExpr::Tuple(ts, _)) => ts.iter().cloned().map(Some).collect(),
                        _ => vec![None; nms.len()],
                    };
                    for (j, nm) in nms.iter().enumerate() {
                        if nm == "_" {
                            continue;
                        }
                        let pt = elem_parts.get(j).and_then(|o| o.clone());
                        let pwty = pt
                            .as_ref()
                            .map(|t| ty_to_wasm(t, &self.meta.aliases))
                            .unwrap_or(WasmTy::I64);
                        let psk = pt
                            .as_ref()
                            .and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases));
                        self.emit_load_slot_from_local(tup_ptr, (j * 8) as u32, pwty);
                        let lv = self.alloc_local(nm, pwty);
                        self.local_scalars.insert(nm.clone(), psk);
                        if let Some(t) = pt {
                            self.local_taut_tys.insert(nm.clone(), t);
                        }
                        self.emit_local_set(lv);
                    }
                }
            }

            let break_nest = self.nesting + 1;
            let cont_nest = self.nesting + 3;
            let defer_depth = self.defer_scopes.len();
            self.nesting += 3;
            self.loop_depths.push((break_nest, cont_nest, defer_depth));

            let _ = self.emit_block(body, false)?;

            self.loop_depths.pop();
            self.nesting -= 3;
            self.code.push(0x0B); // end $cont
            self.emit_local_get(idx_var);
            self.emit_i64_const(1);
            self.code.push(0x7C);
            self.emit_local_set(idx_var);
            self.code.extend_from_slice(&[0x0C, 0x00]); // br $head
            self.code.push(0x0B); // end $head
            self.code.push(0x0B); // end $break
        }

        self.locals = saved_locals;
        self.inout_locals = saved_inout;
        self.local_scalars = saved_scalars;
        self.local_taut_tys = saved_taut;
        Ok(())
    }

    fn emit_pattern_check_and_bind(
        &mut self,
        val_local: u32,
        val_wty: WasmTy,
        val_taut_ty: Option<&TypeExpr>,
        pat: &Pattern,
        ok_local: u32,
    ) -> Result<(), String> {
        match pat {
            Pattern::Wildcard(_) => {}
            Pattern::ConstRange { span, .. } => {
                return Err(format!("unexpanded ConstRange pattern at {}", span));
            }
            Pattern::Ident(name, _) => {
                if name != "_" {
                    let lidx = self.alloc_local(name, val_wty);
                    let sk = val_taut_ty.and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases));
                    self.local_scalars.insert(name.clone(), sk);
                    if let Some(tt) = val_taut_ty {
                        self.local_taut_tys.insert(name.clone(), tt.clone());
                    }
                    self.emit_local_get(val_local);
                    self.emit_local_set(lidx);
                }
            }
            Pattern::Int(n, _) => {
                self.emit_local_get(val_local);
                self.emit_i64_const(*n);
                self.code.push(0x52); // ne -> i32
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_i64_const(0);
                self.emit_local_set(ok_local);
                self.code.push(0x0B);
            }
            Pattern::Bool(b, _) => {
                self.emit_local_get(val_local);
                self.emit_i64_const(if *b { 1 } else { 0 });
                self.code.push(0x52);
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_i64_const(0);
                self.emit_local_set(ok_local);
                self.code.push(0x0B);
            }
            Pattern::Str(s, _) => {
                let off = *self
                    .meta
                    .string_offsets
                    .get(s)
                    .ok_or_else(|| format!("uninterned pattern string `{}`", s))?;
                self.emit_local_get(val_local);
                self.emit_i64_const(off as i64);
                self.emit_call(self.rt.str_eq);
                self.code.push(0x50); // eqz -> i32
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_i64_const(0);
                self.emit_local_set(ok_local);
                self.code.push(0x0B);
            }
            Pattern::Range { start, end, inclusive, .. } => {
                // fail if val < start || (inclusive ? val > end : val >= end)
                self.emit_local_get(val_local);
                self.emit_i64_const(*start);
                self.code.push(0x53); // lt_s
                self.emit_local_get(val_local);
                self.emit_i64_const(*end);
                self.code.push(if *inclusive { 0x55 } else { 0x59 }); // gt_s / ge_s
                self.code.push(0x72); // i32.or
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_i64_const(0);
                self.emit_local_set(ok_local);
                self.code.push(0x0B);
            }
            Pattern::Bind { name, pat: inner, .. } => {
                if name != "_" {
                    let lidx = self.alloc_local(name, val_wty);
                    let sk = val_taut_ty.and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases));
                    self.local_scalars.insert(name.clone(), sk);
                    if let Some(tt) = val_taut_ty {
                        self.local_taut_tys.insert(name.clone(), tt.clone());
                    }
                    self.emit_local_get(val_local);
                    self.emit_local_set(lidx);
                }
                self.emit_pattern_check_and_bind(val_local, val_wty, val_taut_ty, inner, ok_local)?;
            }
            Pattern::Tuple(pats, _) => {
                let elem_tys: Vec<Option<TypeExpr>> = match val_taut_ty
                    .map(|t| resolve_alias_base(t, &self.meta.aliases))
                {
                    Some(TypeExpr::Tuple(ts, _)) => ts.iter().cloned().map(Some).collect(),
                    _ => vec![None; pats.len()],
                };
                for (i, sp) in pats.iter().enumerate() {
                    if matches!(sp, Pattern::Wildcard(_)) {
                        continue;
                    }
                    let et = elem_tys.get(i).and_then(|o| o.clone());
                    let ewty = et
                        .as_ref()
                        .map(|t| ty_to_wasm(t, &self.meta.aliases))
                        .unwrap_or(WasmTy::I64);
                    let stmp = self.alloc_temp(ewty);
                    self.emit_local_get(ok_local);
                    self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0x04, 0x40]);
                    self.nesting += 1;
                    self.emit_load_slot_from_local(val_local, (i * 8) as u32, ewty);
                    self.emit_local_set(stmp);
                    self.emit_pattern_check_and_bind(stmp, ewty, et.as_ref(), sp, ok_local)?;
                    self.nesting -= 1;
                    self.code.push(0x0B);
                }
            }
            Pattern::Record { name, fields, .. } => {
                let rty = Self::named_ty(name, vec![]);
                for (fname, sp) in fields {
                    let (fidx, fty) = self
                        .resolve_record_field(&rty, fname)
                        .ok_or_else(|| format!("unknown field `{}.{}` in wasm32 pattern", name, fname))?;
                    let fwty = ty_to_wasm(&fty, &self.meta.aliases);
                    let ftmp = self.alloc_temp(fwty);
                    self.emit_local_get(ok_local);
                    self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0x04, 0x40]);
                    self.nesting += 1;
                    self.emit_load_slot_from_local(val_local, (fidx * 8) as u32, fwty);
                    self.emit_local_set(ftmp);
                    self.emit_pattern_check_and_bind(ftmp, fwty, Some(&fty), sp, ok_local)?;
                    self.nesting -= 1;
                    self.code.push(0x0B);
                }
            }
            Pattern::Variant { name, binding, .. } => {
                let tag = self.resolve_variant_tag(val_taut_ty, name)?;
                self.emit_load_slot_from_local(val_local, 0, WasmTy::I64);
                self.emit_i64_const(tag);
                self.code.push(0x52); // ne -> i32
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_i64_const(0);
                self.emit_local_set(ok_local);
                self.code.push(0x0B);
                if let Some(bn) = binding {
                    if bn != "_" {
                        let ptys = self.resolve_variant_payload_tys(val_taut_ty, name);
                        let p0 = ptys.first().cloned();
                        let pwty = p0
                            .as_ref()
                            .map(|t| ty_to_wasm(t, &self.meta.aliases))
                            .unwrap_or(WasmTy::I64);
                        let psk = p0
                            .as_ref()
                            .and_then(|t| ty_to_scalar_kind(t, &self.meta.aliases));
                        let lidx = self.alloc_local(bn, pwty);
                        self.local_scalars.insert(bn.clone(), psk);
                        if let Some(t) = p0 {
                            self.local_taut_tys.insert(bn.clone(), t);
                        }
                        self.emit_local_get(ok_local);
                        self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0x04, 0x40]);
                        self.emit_load_slot_from_local(val_local, 8, pwty);
                        self.emit_local_set(lidx);
                        self.code.push(0x0B);
                    }
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let tag = self.resolve_variant_tag(val_taut_ty, name)?;
                self.emit_load_slot_from_local(val_local, 0, WasmTy::I64);
                self.emit_i64_const(tag);
                self.code.push(0x52);
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.emit_i64_const(0);
                self.emit_local_set(ok_local);
                self.code.push(0x0B);
                let ptys = self.resolve_variant_payload_tys(val_taut_ty, name);
                for (i, sp) in patterns.iter().enumerate() {
                    if matches!(sp, Pattern::Wildcard(_)) {
                        continue;
                    }
                    let pt = ptys.get(i).cloned();
                    let pwty = pt
                        .as_ref()
                        .map(|t| ty_to_wasm(t, &self.meta.aliases))
                        .unwrap_or(WasmTy::I64);
                    let ptmp = self.alloc_temp(pwty);
                    self.emit_local_get(ok_local);
                    self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0x04, 0x40]);
                    self.nesting += 1;
                    self.emit_load_slot_from_local(val_local, ((1 + i) * 8) as u32, pwty);
                    self.emit_local_set(ptmp);
                    self.emit_pattern_check_and_bind(ptmp, pwty, pt.as_ref(), sp, ok_local)?;
                    self.nesting -= 1;
                    self.code.push(0x0B);
                }
            }
        }
        Ok(())
    }

    fn emit_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        want_val: bool,
    ) -> Result<WasmTy, String> {
        let scrut_taut_ty = self.infer_expr_taut_ty(scrutinee);
        let scrut_wty = self.emit_expr(scrutinee)?;
        let scrut_tmp = self.alloc_temp(scrut_wty);
        self.emit_local_set(scrut_tmp);

        let res_ty = if want_val {
            arms.iter()
                .find_map(|a| {
                    let t = self.infer_expr_taut_ty(&a.body)?;
                    Some(ty_to_wasm(&t, &self.meta.aliases))
                })
                .unwrap_or(WasmTy::I64)
        } else {
            WasmTy::I64
        };
        let matched = self.alloc_temp(WasmTy::I64);
        self.emit_i64_const(0);
        self.emit_local_set(matched);
        let res_tmp = if want_val {
            Some(self.alloc_temp(res_ty))
        } else {
            None
        };

        for arm in arms {
            for pat in &arm.patterns {
                self.emit_local_get(matched);
                self.code.push(0x50); // matched == 0 -> i32
                self.code.extend_from_slice(&[0x04, 0x40]); // if (void)
                self.nesting += 1;

                let saved_locals = self.locals.clone();
                let saved_inout = self.inout_locals.clone();
                let saved_scalars = self.local_scalars.clone();
                let saved_taut = self.local_taut_tys.clone();

                let ok = self.alloc_temp(WasmTy::I64);
                self.emit_i64_const(1);
                self.emit_local_set(ok);
                self.emit_pattern_check_and_bind(
                    scrut_tmp,
                    scrut_wty,
                    scrut_taut_ty.as_ref(),
                    pat,
                    ok,
                )?;
                if let Some(g) = &arm.guard {
                    self.emit_local_get(ok);
                    self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0x04, 0x40]);
                    self.nesting += 1;
                    let _ = self.emit_expr(g)?;
                    self.emit_local_set(ok);
                    self.nesting -= 1;
                    self.code.push(0x0B);
                }
                self.emit_local_get(ok);
                self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0x04, 0x40]);
                self.nesting += 1;
                self.emit_i64_const(1);
                self.emit_local_set(matched);
                if let Some(rtmp) = res_tmp {
                    if let Some(bty) = self.emit_expr_opt(&arm.body)? {
                        self.code.extend(conversion(bty, res_ty));
                        self.emit_local_set(rtmp);
                    }
                } else if let Some(_) = self.emit_expr_opt(&arm.body)? {
                    self.code.push(0x1A); // drop
                }
                self.nesting -= 1;
                self.code.push(0x0B);

                self.locals = saved_locals;
                self.inout_locals = saved_inout;
                self.local_scalars = saved_scalars;
                self.local_taut_tys = saved_taut;

                self.nesting -= 1;
                self.code.push(0x0B);
            }
        }

        if let Some(rtmp) = res_tmp {
            self.emit_local_get(matched);
            self.code.push(0x50); // matched == 0 -> trap (exhaustive)
            self.emit_trap_if_top_i32();
            self.emit_local_get(rtmp);
            Ok(res_ty)
        } else {
            Ok(WasmTy::I64)
        }
    }

    fn emit_alloc_enum(&mut self, tag: i64, args: &[CallArg]) -> Result<WasmTy, String> {
        let ptr = self.alloc_temp(WasmTy::I64);
        self.emit_alloc_bytes(((1 + args.len()) * 8) as i32);
        self.emit_local_set(ptr);
        self.emit_i64_const(tag);
        self.emit_store_slot_to_local(ptr, 0, WasmTy::I64);
        for (i, a) in args.iter().enumerate() {
            let aty = self.emit_expr(&a.value)?;
            self.emit_store_slot_to_local(ptr, ((1 + i) * 8) as u32, aty);
        }
        self.emit_local_get(ptr);
        Ok(WasmTy::I64)
    }

    fn emit_expr(&mut self, expr: &Expr) -> Result<WasmTy, String> {
        match &expr.kind {
            ExprKind::Int(n) => {
                self.emit_i64_const(*n);
                Ok(WasmTy::I64)
            }
            ExprKind::UnitValue { value, unit } => {
                self.emit_i64_const(taut_syntax::unit_value_scaled(*value, unit));
                Ok(WasmTy::I64)
            }
            ExprKind::Float(x) => {
                self.code.push(0x44); // f64.const
                self.code.extend_from_slice(&x.to_le_bytes());
                Ok(WasmTy::F64)
            }
            ExprKind::Bool(b) => {
                self.emit_i64_const(if *b { 1 } else { 0 });
                Ok(WasmTy::I64)
            }
            ExprKind::Str(s) => {
                let off = *self
                    .meta
                    .string_offsets
                    .get(s)
                    .ok_or_else(|| format!("uninterned string literal `{}`", s))?;
                self.emit_i64_const(off as i64);
                Ok(WasmTy::I64)
            }
            ExprKind::Ident(s) => {
                if self.locals.contains_key(s) {
                    return self.emit_read_named_local(s);
                }
                if let Some(&tag) = self.meta.enum_tags.get(s) {
                    return self.emit_alloc_enum(tag, &[]);
                }
                Err(format!("unknown identifier `{}` in wasm32 backend", s))
            }
            ExprKind::Unary { op, expr: inner } => {
                let sk = self.scalar_kind_of_expr(inner);
                let ty = self.emit_expr(inner)?;
                match (ty, op) {
                    (WasmTy::I64, UnOp::Neg) => {
                        let tmp = self.alloc_temp(WasmTy::I64);
                        self.emit_local_set(tmp);
                        if !self.is_proved_no_ov(expr.id) {
                            if sk.is_some_and(|k| k.is_unsigned()) {
                                self.emit_local_get(tmp);
                                self.emit_i64_const(0);
                                self.code.push(0x52);
                                self.emit_trap_if_top_i32();
                            } else {
                                let ty_min =
                                    sk.and_then(|k| k.min_i128()).unwrap_or(i64::MIN as i128) as i64;
                                self.emit_local_get(tmp);
                                self.emit_i64_const(ty_min);
                                self.code.push(0x51);
                                self.emit_trap_if_top_i32();
                            }
                        }
                        self.emit_i64_const(0);
                        self.emit_local_get(tmp);
                        self.code.push(0x7D);
                        if let Some(k) = sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, UnOp::Neg) => {
                        self.code.push(0x8C);
                        Ok(WasmTy::F32)
                    }
                    (WasmTy::F64, UnOp::Neg) => {
                        self.code.push(0x9A);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::I64, UnOp::Not) => {
                        self.code.push(0x50);
                        self.code.push(0xAD);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, UnOp::BitNot) => {
                        self.emit_i64_const(-1);
                        self.code.push(0x85);
                        if let Some(k) = sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    _ => Err(format!("unsupported unary op {:?} in wasm32", op)),
                }
            }
            ExprKind::Binary { op, left, right } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    let lt = self.emit_expr(left)?;
                    if lt != WasmTy::I64 {
                        return Err(format!("logical {:?} requires Bool/I64 operand in wasm32", op));
                    }
                    self.code.extend_from_slice(&[0x42, 0x00, 0x52]);
                    self.code.extend_from_slice(&[0x04, WasmTy::I64.byte()]);
                    self.nesting += 1;
                    if *op == BinOp::And {
                        let rt = self.emit_expr(right)?;
                        if rt != WasmTy::I64 {
                            return Err("logical && RHS must be Bool/I64 in wasm32".into());
                        }
                        self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0xAD]);
                        self.code.push(0x05);
                        self.code.extend_from_slice(&[0x42, 0x00]);
                    } else {
                        self.code.extend_from_slice(&[0x42, 0x01]);
                        self.code.push(0x05);
                        let rt = self.emit_expr(right)?;
                        if rt != WasmTy::I64 {
                            return Err("logical || RHS must be Bool/I64 in wasm32".into());
                        }
                        self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0xAD]);
                    }
                    self.nesting -= 1;
                    self.code.push(0x0B);
                    return Ok(WasmTy::I64);
                }
                if *op == BinOp::Concat {
                    let is_text = self
                        .infer_expr_taut_ty(left)
                        .is_some_and(|t| self.is_text_ty(&t))
                        || self
                            .infer_expr_taut_ty(right)
                            .is_some_and(|t| self.is_text_ty(&t));
                    self.emit_as(left, WasmTy::I64)?;
                    self.emit_as(right, WasmTy::I64)?;
                    self.emit_call(if is_text {
                        self.rt.str_concat
                    } else {
                        self.rt.list_concat
                    });
                    return Ok(WasmTy::I64);
                }
                if matches!(op, BinOp::Eq | BinOp::Ne) {
                    let is_text = self
                        .infer_expr_taut_ty(left)
                        .is_some_and(|t| self.is_text_ty(&t))
                        || self
                            .infer_expr_taut_ty(right)
                            .is_some_and(|t| self.is_text_ty(&t));
                    if is_text {
                        self.emit_as(left, WasmTy::I64)?;
                        self.emit_as(right, WasmTy::I64)?;
                        self.emit_call(self.rt.str_eq);
                        if *op == BinOp::Ne {
                            self.code.push(0x50); // eqz
                            self.code.push(0xAD); // extend_i32_u
                        }
                        return Ok(WasmTy::I64);
                    }
                }
                let lt = self.emit_expr(left)?;
                let left_end = self.code.len();
                let rt = self.emit_expr(right)?;
                let op_ty = if lt == WasmTy::F32 || rt == WasmTy::F32 {
                    if let Some(insn) = conversion(lt, WasmTy::F32) {
                        self.code.insert(left_end, insn);
                    }
                    self.code.extend(conversion(rt, WasmTy::F32));
                    WasmTy::F32
                } else {
                    lt
                };
                let eff_sk = match (
                    self.scalar_kind_of_expr(left),
                    self.scalar_kind_of_expr(right),
                ) {
                    (Some(k), _) if k != ScalarKind::I64 => Some(k),
                    (_, Some(k)) if k != ScalarKind::I64 => Some(k),
                    (Some(k), _) | (_, Some(k)) => Some(k),
                    _ => None,
                };
                let is_unsigned = eff_sk.is_some_and(|k| k.is_unsigned());
                let proved = self.is_proved_no_ov(expr.id);
                match (op_ty, op) {
                    (WasmTy::I64, BinOp::Add | BinOp::Sub | BinOp::Mul) => {
                        self.emit_checked_i64_arith(*op, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Div) => {
                        self.emit_checked_i64_div_rem(false, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Mod) => {
                        self.emit_checked_i64_div_rem(true, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::BitAnd) => {
                        self.code.push(0x83);
                        if let Some(k) = eff_sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::BitOr) => {
                        self.code.push(0x84);
                        if let Some(k) = eff_sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::BitXor) => {
                        self.code.push(0x85);
                        if let Some(k) = eff_sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Shl) => {
                        self.emit_checked_i64_shift(true, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Shr) => {
                        self.emit_checked_i64_shift(false, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Eq) => {
                        self.code.extend_from_slice(&[0x51, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Ne) => {
                        self.code.extend_from_slice(&[0x52, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Lt) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x54 } else { 0x53 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Gt) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x56 } else { 0x55 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Le) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x58 } else { 0x57 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Ge) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x5A } else { 0x59 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) => {
                        self.code.push(match op {
                            BinOp::Add => 0x92,
                            BinOp::Sub => 0x93,
                            BinOp::Mul => 0x94,
                            _ => 0x95,
                        });
                        if let Some(k) = eff_sk {
                            self.emit_normalize_float_scalar(k);
                        }
                        Ok(WasmTy::F32)
                    }
                    (WasmTy::F32, BinOp::Eq) => {
                        self.code.extend_from_slice(&[0x5B, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Ne) => {
                        self.code.extend_from_slice(&[0x5C, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Lt) => {
                        self.code.extend_from_slice(&[0x5D, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Gt) => {
                        self.code.extend_from_slice(&[0x5E, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Le) => {
                        self.code.extend_from_slice(&[0x5F, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Ge) => {
                        self.code.extend_from_slice(&[0x60, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Add) => {
                        self.code.push(0xA0);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Sub) => {
                        self.code.push(0xA1);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Mul) => {
                        self.code.push(0xA2);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Div) => {
                        self.code.push(0xA3);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Eq) => {
                        self.code.extend_from_slice(&[0x61, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Ne) => {
                        self.code.extend_from_slice(&[0x62, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Lt) => {
                        self.code.extend_from_slice(&[0x63, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Gt) => {
                        self.code.extend_from_slice(&[0x64, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Le) => {
                        self.code.extend_from_slice(&[0x65, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Ge) => {
                        self.code.extend_from_slice(&[0x66, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    _ => Err(format!("unsupported binary op {:?} in wasm32", op)),
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                let src = self.emit_expr(inner)?;
                let dst = ty_to_wasm(ty, &self.meta.aliases);
                self.code.extend(conversion(src, dst));
                if dst == WasmTy::I64 {
                    if let Some(k) = ty_to_scalar_kind(ty, &self.meta.aliases) {
                        self.emit_normalize_int_scalar(k);
                    }
                } else if dst == WasmTy::F32 {
                    if let Some(k) = ty_to_scalar_kind(ty, &self.meta.aliases) {
                        self.emit_normalize_float_scalar(k);
                    }
                }
                Ok(dst)
            }
            ExprKind::TryCast { expr: inner, ty } => {
                // Returns Result[T, Text]: Ok(v) (tag=0, payload=v) if in range, else Err("cast overflow") (tag=1)
                let err_msg_off = self
                    .meta
                    .string_offsets
                    .get("cast overflow")
                    .copied()
                    .unwrap_or(16) as i64;
                let src_sk = self.scalar_kind_of_expr(inner);
                let src_ty = self.emit_expr(inner)?;
                let dst_sk = ty_to_scalar_kind(ty, &self.meta.aliases);
                let dst_ty = ty_to_wasm(ty, &self.meta.aliases);
                let out_res = self.alloc_temp(WasmTy::I64);
                if src_ty == WasmTy::I64 && dst_ty == WasmTy::I64 {
                    let vtmp = self.alloc_temp(WasmTy::I64);
                    self.emit_local_set(vtmp);
                    let src_unsigned = src_sk.is_some_and(|k| k.is_unsigned());
                    if let Some(k) = dst_sk {
                        let lo = k.min_i128().unwrap_or(i64::MIN as i128);
                        let hi = k.max_i128().unwrap_or(i64::MAX as i128);
                        if src_unsigned {
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(hi as i64);
                            self.code.push(0x58); // le_u
                        } else if k == ScalarKind::U64 {
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(0);
                            self.code.push(0x59); // ge_s
                        } else {
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(lo as i64);
                            self.code.push(0x59); // ge_s
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(hi as i64);
                            self.code.push(0x57); // le_s
                            self.code.push(0x71); // i32.and
                        }
                    } else {
                        self.emit_i32_const(1);
                    }
                    self.code.extend_from_slice(&[0x04, 0x40]);
                    // Ok(normalized(vtmp)) -> tag = 0
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_res);
                    self.emit_i64_const(0);
                    self.emit_store_slot_to_local(out_res, 0, WasmTy::I64);
                    self.emit_local_get(vtmp);
                    if let Some(k) = dst_sk {
                        self.emit_normalize_int_scalar(k);
                    }
                    self.emit_store_slot_to_local(out_res, 8, WasmTy::I64);
                    self.code.push(0x05); // else Err("cast overflow") -> tag = 1
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_res);
                    self.emit_i64_const(1);
                    self.emit_store_slot_to_local(out_res, 0, WasmTy::I64);
                    self.emit_i64_const(err_msg_off);
                    self.emit_store_slot_to_local(out_res, 8, WasmTy::I64);
                    self.code.push(0x0B);
                } else {
                    self.code.extend(conversion(src_ty, dst_ty));
                    if dst_ty == WasmTy::F32 {
                        if let Some(k) = dst_sk {
                            self.emit_normalize_float_scalar(k);
                        }
                    }
                    let vtmp = self.alloc_temp(dst_ty);
                    self.emit_local_set(vtmp);
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_res);
                    self.emit_i64_const(0);
                    self.emit_store_slot_to_local(out_res, 0, WasmTy::I64);
                    self.emit_local_get(vtmp);
                    self.emit_store_slot_to_local(out_res, 8, dst_ty);
                }
                self.emit_local_get(out_res);
                Ok(WasmTy::I64)
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let decl_fields = self
                    .meta
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record `{}` in wasm32 backend", name))?;
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((decl_fields.len().max(1) * 8) as i32);
                self.emit_local_set(ptr);
                for (fname, fexpr) in fields {
                    let Some((fidx, (_, fty))) = decl_fields
                        .iter()
                        .enumerate()
                        .find(|(_, (dn, _))| dn == fname)
                    else {
                        continue;
                    };
                    let fwty = ty_to_wasm(fty, &self.meta.aliases);
                    let fsk = ty_to_scalar_kind(fty, &self.meta.aliases);
                    self.emit_as(fexpr, fwty)?;
                    if fwty == WasmTy::I64 {
                        if let Some(k) = fsk {
                            self.emit_normalize_int_scalar(k);
                        }
                    } else if fwty == WasmTy::F32 {
                        if let Some(k) = fsk {
                            self.emit_normalize_float_scalar(k);
                        }
                    }
                    self.emit_store_slot_to_local(ptr, (fidx * 8) as u32, fwty);
                }
                self.emit_local_get(ptr);
                Ok(WasmTy::I64)
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let decl_fields = self
                    .meta
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record `{}` in wasm32 update", name))?;
                let base_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(base, WasmTy::I64)?;
                self.emit_local_set(base_ptr);
                let new_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((decl_fields.len().max(1) * 8) as i32);
                self.emit_local_set(new_ptr);
                for i in 0..decl_fields.len() {
                    self.emit_load_slot_from_local(base_ptr, (i * 8) as u32, WasmTy::I64);
                    self.emit_store_slot_to_local(new_ptr, (i * 8) as u32, WasmTy::I64);
                }
                for (fname, fexpr) in fields {
                    let Some((fidx, (_, fty))) = decl_fields
                        .iter()
                        .enumerate()
                        .find(|(_, (dn, _))| dn == fname)
                    else {
                        continue;
                    };
                    let fwty = ty_to_wasm(fty, &self.meta.aliases);
                    let fsk = ty_to_scalar_kind(fty, &self.meta.aliases);
                    self.emit_as(fexpr, fwty)?;
                    if fwty == WasmTy::I64 {
                        if let Some(k) = fsk {
                            self.emit_normalize_int_scalar(k);
                        }
                    } else if fwty == WasmTy::F32 {
                        if let Some(k) = fsk {
                            self.emit_normalize_float_scalar(k);
                        }
                    }
                    self.emit_store_slot_to_local(new_ptr, (fidx * 8) as u32, fwty);
                }
                self.emit_local_get(new_ptr);
                Ok(WasmTy::I64)
            }
            ExprKind::Field { target, field } => {
                // Unit enum variant `Enum.Variant` / `Option.None`
                if let ExprKind::Ident(en) = &target.kind {
                    let qual = format!("{en}.{field}");
                    if let Some(&tag) = self.meta.enum_tags.get(&qual) {
                        return self.emit_alloc_enum(tag, &[]);
                    }
                }
                let rec_ty = self
                    .infer_expr_taut_ty(target)
                    .ok_or_else(|| format!("cannot infer record type for `.{}` in wasm32", field))?;
                let (fidx, fty) = self
                    .resolve_record_field(&rec_ty, field)
                    .ok_or_else(|| format!("unknown record field `{}` in wasm32", field))?;
                let fwty = ty_to_wasm(&fty, &self.meta.aliases);
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(target, WasmTy::I64)?;
                self.emit_local_set(ptr);
                self.emit_load_slot_from_local(ptr, (fidx * 8) as u32, fwty);
                Ok(fwty)
            }
            ExprKind::Tuple(elems) => {
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((elems.len().max(1) * 8) as i32);
                self.emit_local_set(ptr);
                for (i, el) in elems.iter().enumerate() {
                    let ety = self.emit_expr(el)?;
                    self.emit_store_slot_to_local(ptr, (i * 8) as u32, ety);
                }
                self.emit_local_get(ptr);
                Ok(WasmTy::I64)
            }
            ExprKind::TupleIndex { target, index } => {
                let tup_ty = self.infer_expr_taut_ty(target);
                let ewty = match tup_ty
                    .as_ref()
                    .map(|t| resolve_alias_base(t, &self.meta.aliases))
                {
                    Some(TypeExpr::Tuple(ts, _)) => ts
                        .get(*index)
                        .map(|t| ty_to_wasm(t, &self.meta.aliases))
                        .unwrap_or(WasmTy::I64),
                    _ => WasmTy::I64,
                };
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(target, WasmTy::I64)?;
                self.emit_local_set(ptr);
                self.emit_load_slot_from_local(ptr, (*index * 8) as u32, ewty);
                Ok(ewty)
            }
            ExprKind::List(elems) => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let cap = elems.len().max(4);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((cap * 8) as i32);
                self.emit_local_set(data);
                self.emit_i64_const(elems.len() as i64);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_i64_const(cap as i64);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                for (i, el) in elems.iter().enumerate() {
                    let ety = self.emit_expr(el)?;
                    self.emit_store_slot_to_local(data, (i * 8) as u32, ety);
                }
                self.emit_local_get(hdr);
                Ok(WasmTy::I64)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let val_ty = self.emit_expr(value)?;
                let val_bits = self.alloc_temp(WasmTy::I64);
                self.emit_pack_to_i64_bits(val_ty);
                self.emit_local_set(val_bits);
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let cap = (*len).max(1);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((cap * 8) as i32);
                self.emit_local_set(data);
                self.emit_i64_const(*len as i64);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_i64_const(cap as i64);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                // Fill loop 0..len
                let i_var = self.alloc_temp(WasmTy::I64);
                self.emit_i64_const(0);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
                self.emit_local_get(i_var);
                self.emit_i64_const(*len as i64);
                self.code.push(0x59); // ge_s
                self.code.extend_from_slice(&[0x0D, 0x01]);
                self.emit_local_get(data);
                self.emit_local_get(i_var);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.code.push(0xA7); // i32.wrap_i64
                self.emit_local_get(val_bits);
                self.code.extend_from_slice(&[0x37, 0x00, 0x00]);
                self.emit_local_get(i_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
                self.emit_local_get(hdr);
                Ok(WasmTy::I64)
            }
            ExprKind::Index { target, index } => {
                if let ExprKind::Range { start, end } = &index.kind {
                    // List slice xs[start..end]
                    let hdr = self.alloc_temp(WasmTy::I64);
                    self.emit_as(target, WasmTy::I64)?;
                    self.emit_local_set(hdr);
                    let s_var = self.alloc_temp(WasmTy::I64);
                    let e_var = self.alloc_temp(WasmTy::I64);
                    self.emit_as(start, WasmTy::I64)?;
                    self.emit_local_set(s_var);
                    self.emit_as(end, WasmTy::I64)?;
                    self.emit_local_set(e_var);
                    let slen = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(e_var);
                    self.emit_local_get(s_var);
                    self.code.push(0x7D); // sub
                    self.emit_local_set(slen);
                    let nhdr = self.alloc_temp(WasmTy::I64);
                    self.emit_alloc_bytes(24);
                    self.emit_local_set(nhdr);
                    let ndata = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(slen);
                    self.emit_i64_const(1);
                    self.code.push(0x7C);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0xA7);
                    self.emit_call(self.rt.alloc);
                    self.emit_local_set(ndata);
                    self.emit_local_get(slen);
                    self.emit_store_slot_to_local(nhdr, 0, WasmTy::I64);
                    self.emit_local_get(slen);
                    self.emit_i64_const(1);
                    self.code.push(0x7C);
                    self.emit_store_slot_to_local(nhdr, 8, WasmTy::I64);
                    self.emit_local_get(ndata);
                    self.emit_store_slot_to_local(nhdr, 16, WasmTy::I64);
                    let src_data = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                    self.emit_local_set(src_data);
                    let i_var = self.alloc_temp(WasmTy::I64);
                    self.emit_i64_const(0);
                    self.emit_local_set(i_var);
                    self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
                    self.emit_local_get(i_var);
                    self.emit_local_get(slen);
                    self.code.push(0x59);
                    self.code.extend_from_slice(&[0x0D, 0x01]);
                    self.emit_local_get(ndata);
                    self.emit_local_get(i_var);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0x7C);
                    self.code.push(0xA7);
                    self.emit_local_get(src_data);
                    self.emit_local_get(s_var);
                    self.emit_local_get(i_var);
                    self.code.push(0x7C);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0x7C);
                    self.code.push(0xA7);
                    self.code.extend_from_slice(&[0x29, 0x00, 0x00]);
                    self.code.extend_from_slice(&[0x37, 0x00, 0x00]);
                    self.emit_local_get(i_var);
                    self.emit_i64_const(1);
                    self.code.push(0x7C);
                    self.emit_local_set(i_var);
                    self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
                    self.emit_local_get(nhdr);
                    return Ok(WasmTy::I64);
                }
                let elem_ty = self
                    .infer_expr_taut_ty(target)
                    .and_then(|t| self.list_elem_ty(&t));
                let ewty = elem_ty
                    .as_ref()
                    .map(|t| ty_to_wasm(t, &self.meta.aliases))
                    .unwrap_or(WasmTy::I64);
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_as(target, WasmTy::I64)?;
                self.emit_local_set(hdr);
                let idx_tmp = self.alloc_temp(WasmTy::I64);
                self.emit_as(index, WasmTy::I64)?;
                self.emit_local_set(idx_tmp);
                // Bounds check
                self.emit_local_get(idx_tmp);
                self.emit_i64_const(0);
                self.code.push(0x53);
                self.emit_local_get(idx_tmp);
                self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                self.code.push(0x59);
                self.code.push(0x72);
                self.emit_trap_if_top_i32();
                let slot_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                self.emit_local_get(idx_tmp);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.emit_local_set(slot_ptr);
                self.emit_load_slot_from_local(slot_ptr, 0, ewty);
                Ok(ewty)
            }
            ExprKind::Try(inner) => {
                let inner_ty = self.infer_expr_taut_ty(inner);
                let is_result = inner_ty
                    .as_ref()
                    .is_some_and(|t| matches!(resolve_alias_base(t, &self.meta.aliases), TypeExpr::Named { name, .. } if name == "Result"))
                    || self.return_taut_ty.as_ref().is_some_and(|t| matches!(resolve_alias_base(t, &self.meta.aliases), TypeExpr::Named { name, .. } if name == "Result"));
                let err_tag = if is_result { 1i64 } else { 0i64 };
                let ok_ty = inner_ty
                    .as_ref()
                    .and_then(|t| match resolve_alias_base(t, &self.meta.aliases) {
                        TypeExpr::Named { args, .. } if !args.is_empty() => {
                            Some(ty_to_wasm(&args[0], &self.meta.aliases))
                        }
                        _ => None,
                    })
                    .unwrap_or(WasmTy::I64);
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(inner, WasmTy::I64)?;
                self.emit_local_set(ptr);
                self.emit_load_slot_from_local(ptr, 0, WasmTy::I64);
                self.emit_i64_const(err_tag);
                self.code.push(0x51); // eq -> early return
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.nesting += 1;
                self.emit_defers_from(0)?;
                self.emit_local_get(ptr);
                self.code.push(0x0F); // return Option/Result ptr
                self.nesting -= 1;
                self.code.push(0x0B);
                self.emit_load_slot_from_local(ptr, 8, ok_ty);
                Ok(ok_ty)
            }
            ExprKind::Match { scrutinee, arms } => self.emit_match(scrutinee, arms, true),
            ExprKind::If { .. }
            | ExprKind::Block(_)
            | ExprKind::Unsafe(_)
            | ExprKind::Comptime(_) => Ok(self.emit_expr_opt(expr)?.unwrap_or(WasmTy::I64)),
            ExprKind::Call { callee, args } => self.emit_call_expr(callee, args),
            _ => Err(format!(
                "unsupported expr in general wasm32 MVP: {:?}",
                expr.kind
            )),
        }
    }

    fn emit_call_expr(&mut self, callee: &Expr, args: &[CallArg]) -> Result<WasmTy, String> {
        // Method calls & qualified enum constructors `X.m(...)`
        if let ExprKind::Field { target, field } = &callee.kind {
            if let ExprKind::Ident(en) = &target.kind {
                let qual = format!("{en}.{field}");
                if let Some(&tag) = self.meta.enum_tags.get(&qual) {
                    return self.emit_alloc_enum(tag, args);
                }
            }
            match field.as_str() {
                "len" if args.is_empty() => {
                    let hdr = self.alloc_temp(WasmTy::I64);
                    self.emit_as(target, WasmTy::I64)?;
                    self.emit_local_set(hdr);
                    self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                    return Ok(WasmTy::I64);
                }
                "abs" if args.is_empty() => {
                    let ty = self.emit_expr(target)?;
                    match ty {
                        WasmTy::F32 => {
                            self.code.push(0x8B);
                            return Ok(WasmTy::F32);
                        }
                        WasmTy::F64 => {
                            self.code.push(0x99);
                            return Ok(WasmTy::F64);
                        }
                        WasmTy::I64 => {
                            let tmp = self.alloc_temp(WasmTy::I64);
                            self.emit_local_set(tmp);
                            self.emit_local_get(tmp);
                            self.emit_i64_const(0);
                            self.code.push(0x53);
                            self.code.extend_from_slice(&[0x04, WasmTy::I64.byte()]);
                            self.emit_i64_const(0);
                            self.emit_local_get(tmp);
                            self.code.push(0x7D);
                            self.code.push(0x05);
                            self.emit_local_get(tmp);
                            self.code.push(0x0B);
                            return Ok(WasmTy::I64);
                        }
                    }
                }
                "push" if args.len() == 1 => {
                    self.emit_as(target, WasmTy::I64)?;
                    let ety = self.emit_expr(&args[0].value)?;
                    self.emit_pack_to_i64_bits(ety);
                    self.emit_call(self.rt.list_push);
                    return Ok(WasmTy::I64);
                }
                "pop" if args.is_empty() => {
                    let hdr = self.alloc_temp(WasmTy::I64);
                    self.emit_as(target, WasmTy::I64)?;
                    self.emit_local_set(hdr);
                    let len_v = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                    self.emit_local_set(len_v);
                    let out_opt = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(len_v);
                    self.emit_i64_const(0);
                    self.code.push(0x55); // gt_s
                    self.code.extend_from_slice(&[0x04, 0x40]);
                    // decrement len, load last slot, wrap in Some
                    let nlen = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(len_v);
                    self.emit_i64_const(1);
                    self.code.push(0x7D);
                    self.emit_local_set(nlen);
                    self.emit_local_get(nlen);
                    self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                    let slot_ptr = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                    self.emit_local_get(nlen);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0x7C);
                    self.emit_local_set(slot_ptr);
                    let val_bits = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(slot_ptr, 0, WasmTy::I64);
                    self.emit_local_set(val_bits);
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_opt);
                    self.emit_i64_const(1);
                    self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                    self.emit_local_get(val_bits);
                    self.emit_store_slot_to_local(out_opt, 8, WasmTy::I64);
                    self.code.push(0x05); // else None
                    self.emit_alloc_bytes(8);
                    self.emit_local_set(out_opt);
                    self.emit_i64_const(0);
                    self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                    self.code.push(0x0B);
                    self.emit_local_get(out_opt);
                    return Ok(WasmTy::I64);
                }
                _ => {}
            }
            return Err(format!(
                "unsupported method call `.{}` in general wasm32 MVP",
                field
            ));
        }

        let ExprKind::Ident(fname) = &callee.kind else {
            return Err("indirect calls not yet supported in general wasm32 MVP".into());
        };

        // Built-in functions & unqualified enum constructors
        match fname.as_str() {
            "buf_new" if args.is_empty() => {
                let empty_off = self.meta.string_offsets.get("").copied().unwrap_or(16) as i64;
                let cell = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(8);
                self.emit_local_set(cell);
                self.emit_i64_const(empty_off);
                self.emit_store_slot_to_local(cell, 0, WasmTy::I64);
                self.emit_local_get(cell);
                return Ok(WasmTy::I64);
            }
            "buf_push" | "buf_push_str" | "buf_push_text" if args.len() == 2 => {
                let cell = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(cell);
                let rhs = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[1].value, WasmTy::I64)?;
                self.emit_local_set(rhs);
                self.emit_load_slot_from_local(cell, 0, WasmTy::I64);
                self.emit_local_get(rhs);
                self.emit_call(self.rt.str_concat);
                self.emit_store_slot_to_local(cell, 0, WasmTy::I64);
                self.emit_local_get(cell);
                return Ok(WasmTy::I64);
            }
            "buf_to_text" | "buf_finish" if args.len() == 1 => {
                let cell = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(cell);
                self.emit_load_slot_from_local(cell, 0, WasmTy::I64);
                return Ok(WasmTy::I64);
            }
            "len" if args.len() == 1 => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(hdr);
                self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                return Ok(WasmTy::I64);
            }
            "push" | "list_push" if args.len() == 2 => {
                self.emit_as(&args[0].value, WasmTy::I64)?;
                let ety = self.emit_expr(&args[1].value)?;
                self.emit_pack_to_i64_bits(ety);
                self.emit_call(self.rt.list_push);
                return Ok(WasmTy::I64);
            }
            "pop" | "list_pop" if args.len() == 1 => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(hdr);
                let len_v = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                self.emit_local_set(len_v);
                let out_opt = self.alloc_temp(WasmTy::I64);
                self.emit_local_get(len_v);
                self.emit_i64_const(0);
                self.code.push(0x55);
                self.code.extend_from_slice(&[0x04, 0x40]);
                let nlen = self.alloc_temp(WasmTy::I64);
                self.emit_local_get(len_v);
                self.emit_i64_const(1);
                self.code.push(0x7D);
                self.emit_local_set(nlen);
                self.emit_local_get(nlen);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                let slot_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                self.emit_local_get(nlen);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.emit_local_set(slot_ptr);
                let val_bits = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(slot_ptr, 0, WasmTy::I64);
                self.emit_local_set(val_bits);
                self.emit_alloc_bytes(16);
                self.emit_local_set(out_opt);
                self.emit_i64_const(1);
                self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                self.emit_local_get(val_bits);
                self.emit_store_slot_to_local(out_opt, 8, WasmTy::I64);
                self.code.push(0x05);
                self.emit_alloc_bytes(8);
                self.emit_local_set(out_opt);
                self.emit_i64_const(0);
                self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                self.code.push(0x0B);
                self.emit_local_get(out_opt);
                return Ok(WasmTy::I64);
            }
            "list_new" if args.is_empty() => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(32);
                self.emit_local_set(data);
                self.emit_i64_const(0);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_i64_const(4);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                self.emit_local_get(hdr);
                return Ok(WasmTy::I64);
            }
            "list_filled" if args.len() == 2 => {
                let n_var = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(n_var);
                let val_ty = self.emit_expr(&args[1].value)?;
                let val_bits = self.alloc_temp(WasmTy::I64);
                self.emit_pack_to_i64_bits(val_ty);
                self.emit_local_set(val_bits);
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_local_get(n_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0xA7);
                self.emit_call(self.rt.alloc);
                self.emit_local_set(data);
                self.emit_local_get(n_var);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_local_get(n_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                let i_var = self.alloc_temp(WasmTy::I64);
                self.emit_i64_const(0);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
                self.emit_local_get(i_var);
                self.emit_local_get(n_var);
                self.code.push(0x59);
                self.code.extend_from_slice(&[0x0D, 0x01]);
                self.emit_local_get(data);
                self.emit_local_get(i_var);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.code.push(0xA7);
                self.emit_local_get(val_bits);
                self.code.extend_from_slice(&[0x37, 0x00, 0x00]);
                self.emit_local_get(i_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
                self.emit_local_get(hdr);
                return Ok(WasmTy::I64);
            }
            "abs" if args.len() == 1 => {
                let ty = self.emit_expr(&args[0].value)?;
                match ty {
                    WasmTy::F32 => {
                        self.code.push(0x8B); // f32.abs
                        return Ok(WasmTy::F32);
                    }
                    WasmTy::F64 => {
                        self.code.push(0x99); // f64.abs
                        return Ok(WasmTy::F64);
                    }
                    WasmTy::I64 => {
                        let tmp = self.alloc_temp(WasmTy::I64);
                        self.emit_local_set(tmp);
                        self.emit_local_get(tmp);
                        self.emit_i64_const(0);
                        self.code.push(0x53); // lt_s
                        self.code.extend_from_slice(&[0x04, WasmTy::I64.byte()]);
                        self.emit_i64_const(0);
                        self.emit_local_get(tmp);
                        self.code.push(0x7D);
                        self.code.push(0x05);
                        self.emit_local_get(tmp);
                        self.code.push(0x0B);
                        return Ok(WasmTy::I64);
                    }
                }
            }
            "min" | "max" if args.len() == 2 => {
                let lt = self.emit_expr(&args[0].value)?;
                let a = self.alloc_temp(lt);
                self.emit_local_set(a);
                self.emit_as(&args[1].value, lt)?;
                let b = self.alloc_temp(lt);
                self.emit_local_set(b);
                match lt {
                    WasmTy::F32 => {
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.code.push(if fname == "min" { 0x96 } else { 0x97 });
                    }
                    WasmTy::F64 => {
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.code.push(if fname == "min" { 0xA4 } else { 0xA5 });
                    }
                    WasmTy::I64 => {
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.code.push(if fname == "min" { 0x53 } else { 0x55 }); // lt_s / gt_s
                        self.code.push(0x1B); // select
                    }
                }
                return Ok(lt);
            }
            _ => {}
        }

        if let Some(&tag) = self.meta.enum_tags.get(fname) {
            return self.emit_alloc_enum(tag, args);
        }

        let Some(sig) = self.sigs.get(fname) else {
            return Err(format!("unknown wasm32 function `{}`", fname));
        };
        if sig.params.len() != args.len() {
            return Err(format!("wrong argument count for wasm32 function `{fname}`"));
        }

        // Handle `inout` arguments by boxing into an 8-byte linear-memory cell before the call
        // and writing the mutated value back into the caller's variable after the call!
        let mut writebacks: Vec<(String, u32, WasmTy)> = Vec::new();
        for ((arg, &pty), (&is_io, ptaut)) in args
            .iter()
            .zip(&sig.params)
            .zip(sig.param_is_inout.iter().zip(&sig.param_taut_tys))
        {
            if is_io {
                let val_wty = ty_to_wasm(ptaut, &self.meta.aliases);
                if let ExprKind::Ident(vname) = &arg.value.kind {
                    if self.inout_locals.contains(vname) {
                        // Already boxed: forward the pointer directly!
                        let &(pidx, _) = self.locals.get(vname).unwrap();
                        self.emit_local_get(pidx);
                        continue;
                    }
                    let cell = self.alloc_temp(WasmTy::I64);
                    self.emit_alloc_bytes(8);
                    self.emit_local_set(cell);
                    self.emit_as(&arg.value, val_wty)?;
                    self.emit_store_slot_to_local(cell, 0, val_wty);
                    self.emit_local_get(cell);
                    writebacks.push((vname.clone(), cell, val_wty));
                } else {
                    let cell = self.alloc_temp(WasmTy::I64);
                    self.emit_alloc_bytes(8);
                    self.emit_local_set(cell);
                    self.emit_as(&arg.value, val_wty)?;
                    self.emit_store_slot_to_local(cell, 0, val_wty);
                    self.emit_local_get(cell);
                }
            } else {
                self.emit_as(&arg.value, pty)?;
            }
        }
        self.emit_call(sig.idx);
        let ret_ty = sig.ret;
        if !writebacks.is_empty() {
            let ret_tmp = ret_ty.map(|rt| {
                let t = self.alloc_temp(rt);
                self.emit_local_set(t);
                t
            });
            for (vname, cell, val_wty) in writebacks {
                self.emit_load_slot_from_local(cell, 0, val_wty);
                self.emit_write_named_local(&vname)?;
            }
            if let (Some(t), Some(rt)) = (ret_tmp, ret_ty) {
                self.emit_local_get(t);
                return Ok(rt);
            }
            self.emit_i64_const(0);
            return Ok(WasmTy::I64);
        }
        if let Some(rt) = ret_ty {
            Ok(rt)
        } else {
            self.emit_i64_const(0);
            Ok(WasmTy::I64)
        }
    }
}

pub(super) fn compile_wasm_fn(
    f: &FnDecl,
    sigs: &BTreeMap<String, FnSigWasm>,
    meta: &WasmModuleMeta,
    rt: &WasmRtIds,
    proved_no_overflow: Option<&taut_syntax::ProofSet>,
) -> Result<Vec<u8>, String> {
    let mut locals = BTreeMap::new();
    let mut inout_locals = BTreeSet::new();
    let mut local_scalars = BTreeMap::new();
    let mut local_taut_tys = BTreeMap::new();
    for (i, p) in f.params.iter().enumerate() {
        let val_wty = ty_to_wasm(&p.ty, &meta.aliases);
        locals.insert(p.name.clone(), (i as u32, val_wty));
        if p.is_inout {
            inout_locals.insert(p.name.clone());
        }
        local_scalars.insert(p.name.clone(), ty_to_scalar_kind(&p.ty, &meta.aliases));
        local_taut_tys.insert(p.name.clone(), p.ty.clone());
    }
    let return_ty = f.ret_ty.as_ref().map(|ty| ty_to_wasm(ty, &meta.aliases));
    let mut emitter = WasmFnEmitter {
        fn_name: &f.name,
        sigs,
        meta,
        rt,
        return_ty,
        return_taut_ty: f.ret_ty.clone(),
        proved_no_overflow,
        locals,
        inout_locals,
        local_scalars,
        local_taut_tys,
        extra_locals: Vec::new(),
        next_local: f.params.len() as u32,
        code: Vec::new(),
        nesting: 0,
        loop_depths: Vec::new(),
        defer_scopes: Vec::new(),
    };
    let want_ret = f.ret_ty.is_some();
    if let (Some(from), Some(to)) = (emitter.emit_block_branch(&f.body, want_ret)?, return_ty) {
        emitter.code.extend(conversion(from, to));
    }
    emitter.code.push(0x0B); // end function

    let mut body = Vec::new();
    if emitter.extra_locals.is_empty() {
        push_uleb(&mut body, 0);
    } else {
        push_uleb(&mut body, emitter.extra_locals.len() as u32);
        for lt in &emitter.extra_locals {
            push_uleb(&mut body, 1);
            body.push(lt.byte());
        }
    }
    body.extend_from_slice(&emitter.code);
    Ok(body)
}
