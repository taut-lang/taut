//! MIR lowering for `ExprKind::Cast` and `ExprKind::TryCast`.

use super::*;
use super::exprs_calls::int_spec_bounds;

impl<'a> FnLowerer<'a> {
    fn const_int_expr_value(e: &Expr) -> Option<i128> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n as i128),
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => match inner.kind {
                ExprKind::Int(n) if n == i64::MIN => Some(i64::MIN as i128),
                ExprKind::Int(n) => Some(-(n as i128)),
                _ => None,
            },
            _ => None,
        }
    }

    #[inline(never)]
    pub(crate) fn lower_cast_expr(
        &mut self,
        cast_id: NodeId,
        inner: &Expr,
        ty: &TypeExpr,
        mode: CastMode,
    ) -> Option<MirVal> {
        let v = self.lower_expr(inner, None)?;
        let src_ty = self.val_ty(v);
        let resolved_dst_ty = self.resolve_alias_ast(ty);
        let dst_name = resolved_dst_ty.display_name();
        let src_ast_resolved = self
            .val_ast_types
            .get(&v)
            .map(|t| self.resolve_alias_ast(t));
        let src_ast_name = src_ast_resolved.as_ref().map(|t| t.display_name());
        let dst_raw_name = ty.display_name();
        let emit_try_from_unwrap_or_trap = |this: &mut Self, tf_fn: String| -> MirVal {
            let opt_v = this.fresh_val(MirType::Any);
            this.emit(MirInst::Call {
                dst: opt_v,
                callee: tf_fn,
                args: vec![v],
                ty: MirType::Any,
            });
            let is_some = this.fresh_val(MirType::Bool);
            this.emit(MirInst::EnumTagEq {
                dst: is_some,
                target: opt_v,
                variant: "Some".into(),
            });
            let ok_bb = this.new_block("checked_cast_ok");
            let trap_bb = this.new_block("checked_cast_trap");
            this.set_term(MirTerminator::Branch {
                cond: is_some,
                then_bb: ok_bb,
                then_args: Vec::new(),
                else_bb: trap_bb,
                else_args: Vec::new(),
            });
            this.switch_to(trap_bb);
            this.emit(MirInst::Trap {
                reason: format!("checked cast `.as!({})` failed", dst_raw_name),
            });
            this.set_term(MirTerminator::Unreachable);
            this.switch_to(ok_bb);
            let out_ty = resolve_mir_type(&resolved_dst_ty, this.aliases);
            let d = this.fresh_val(out_ty);
            this.record_val_ast_type(d, ty.clone());
            if let TypeExpr::Named { name: rn, .. } = &resolved_dst_ty
                && this.known_records.contains(rn)
            {
                this.val_records.insert(d, rn.clone());
            }
            this.emit(MirInst::EnumFieldLoad {
                dst: d,
                target: opt_v,
                index: 0,
                ty: out_ty,
            });
            d
        };
        if mode != CastMode::Wrapping
            && cast_id.is_valid()
            && let Some(conv) = self.hints.cast_conversions.get(&cast_id).cloned()
        {
            if conv.trait_name == "From" {
                let target_fn = if !conv.resolved_sym.is_empty()
                    && self.fn_ret_types.contains_key(&conv.resolved_sym)
                {
                    Some(conv.resolved_sym)
                } else {
                    self.from_impls
                        .get(&(conv.dst_ty.display_name(), conv.src_ty.display_name()))
                        .cloned()
                };
                if let Some(ffn) = target_fn {
                    let ret_ty = self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
                    let d = self.fresh_val(ret_ty);
                    if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                        self.val_records.insert(d, rn);
                    }
                    if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                        self.record_val_ast_type(d, at);
                    } else {
                        self.record_val_ast_type(d, ty.clone());
                    }
                    let final_ty = self.val_ty(d);
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: ffn,
                        args: vec![v],
                        ty: final_ty,
                    });
                    return Some(d);
                }
            } else if conv.trait_name == "TryFrom" && mode == CastMode::CheckedTrap {
                let target_fn = if !conv.resolved_sym.is_empty()
                    && self.fn_ret_types.contains_key(&conv.resolved_sym)
                {
                    Some(conv.resolved_sym)
                } else {
                    self.try_from_impls
                        .get(&(conv.dst_ty.display_name(), conv.src_ty.display_name()))
                        .cloned()
                };
                if let Some(tf_fn) = target_fn {
                    return Some(emit_try_from_unwrap_or_trap(self, tf_fn));
                }
            } else if conv.trait_name == "Distinct" {
                if mode == CastMode::CheckedTrap && !conv.resolved_sym.is_empty() {
                    let target_fn = if self.fn_ret_types.contains_key(&conv.resolved_sym) {
                        Some(conv.resolved_sym)
                    } else {
                        let q = format!("{}.try_from", dst_raw_name);
                        self.fn_ret_types.contains_key(&q).then_some(q)
                    };
                    if let Some(tf_fn) = target_fn {
                        return Some(emit_try_from_unwrap_or_trap(self, tf_fn));
                    }
                }
                let dst_mty = resolve_mir_type(&resolved_dst_ty, self.aliases);
                if src_ty == dst_mty {
                    self.val_ast_types.insert(v, ty.clone());
                    return Some(v);
                }
            }
        }
        let src_raw_name = self
            .val_ast_types
            .get(&v)
            .map(|t| t.display_name())
            .or_else(|| src_ast_name.clone());
        let src_is_prim = src_ast_name
            .as_deref()
            .is_some_and(|n| taut_syntax::layout::ScalarKind::from_name(n).is_some() || n == "Bool");
        let dst_is_prim = taut_syntax::layout::ScalarKind::from_name(&dst_name).is_some() || dst_name == "Bool";
        if mode != CastMode::Wrapping
            && !(src_is_prim && dst_is_prim)
            && let Some(ref srn) = src_raw_name
            && srn != &dst_raw_name
        {
            if let Some(ffn) = self.from_impls.get(&(dst_raw_name.clone(), srn.clone())).cloned() {
                let ret_ty = self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
                let d = self.fresh_val(ret_ty);
                if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                    self.val_records.insert(d, rn);
                }
                if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                    self.record_val_ast_type(d, at);
                } else {
                    self.record_val_ast_type(d, ty.clone());
                }
                let final_ty = self.val_ty(d);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: ffn,
                    args: vec![v],
                    ty: final_ty,
                });
                return Some(d);
            }
            if mode == CastMode::CheckedTrap
                && let Some(tf_fn) = self.try_from_impls.get(&(dst_raw_name.clone(), srn.clone())).cloned()
            {
                return Some(emit_try_from_unwrap_or_trap(self, tf_fn));
            }
        }
        // IEEE-754 Float16 / BFloat16 widening casts to Float64 / Float32 must run regardless of
        // whether `resolve_mir_type(Float16)` mapped the MIR scalar slot to `Int`, `Float`, or `Any`.
        if matches!(src_ast_name.as_deref(), Some("Float16" | "BFloat16"))
            && matches!(dst_name.as_str(), "Float" | "Float64" | "Float32")
        {
            let callee = if src_ast_name.as_deref() == Some("Float16") {
                "__mir_f16_to_f64"
            } else {
                "__mir_bf16_to_f64"
            };
            let f64_v = self.fresh_val(MirType::Float);
            self.emit(MirInst::Call {
                dst: f64_v,
                callee: callee.into(),
                args: vec![v],
                ty: MirType::Float,
            });
            if dst_name == "Float32" {
                let d = self.fresh_val(MirType::Float32);
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "float_to_f32".into(),
                    args: vec![f64_v],
                    ty: MirType::Float32,
                });
                return Some(d);
            }
            self.val_ast_types.insert(f64_v, resolved_dst_ty);
            return Some(f64_v);
        }
        if let TypeExpr::Named { name, .. } = &resolved_dst_ty
            && matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr")
            && (src_ty.is_int_like() || src_ty == MirType::Any)
        {
            let d = self.fresh_val(MirType::Int);
            self.val_ast_types.insert(d, resolved_dst_ty);
            self.emit(MirInst::CastInt {
                dst: d,
                operand: v,
                bits: 64,
                signed: false,
            });
            return Some(d);
        }
        if src_ty.is_int_like() {
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                // Unified D-08 checked narrowing / sign-changing integer casts:
                // elided when statically proved in-range (`infallible_casts`), wrapped inside
                // `wrapping { ... }`, otherwise runtime range check trapping deterministically.
                let src_is_non_int_ast = matches!(
                    src_ast_resolved.as_ref(),
                    Some(TypeExpr::Named { name, .. })
                        if taut_syntax::layout::ScalarKind::from_name(name)
                            .is_none_or(|k| !k.is_int())
                            && name != "Any"
                );
                if !src_is_non_int_ast && !self.hints.unchecked_overflow {
                    let (src_bits, src_signed) = src_ty.int_spec().unwrap_or((64, true));
                    let (slo, shi) = int_spec_bounds(src_bits, src_signed);
                    let (dlo, dhi) = int_spec_bounds(bits, signed);
                    let is_narrow_or_sign = slo < dlo || shi > dhi;
                    let is_wrapping =
                        self.in_wrapping || self.hints.wrapping_arith_nodes.contains(&cast_id);
                    let is_u64_high_lit = bits == 64
                        && !signed
                        && matches!(
                            inner.kind,
                            ExprKind::Int(n)
                                if n < 0
                                    && inner.span.start < inner.span.end
                                    && inner.span.end == ty.span().start
                        );
                    let is_proved_infallible = is_u64_high_lit
                        || self
                            .hints
                            .infallible_casts
                            .contains_for(cast_id, Some(&self.fn_name))
                        || Self::const_int_expr_value(inner)
                            .is_some_and(|c| c >= dlo && c <= dhi);
                    if is_narrow_or_sign && !is_wrapping && !is_proved_infallible {
                        let in_range =
                            self.emit_int_range_check_cond(v, src_ty, slo, shi, dlo, dhi);
                        let ok_bb = self.new_block("cast_ok");
                        let trap_bb = self.new_block("cast_trap");
                        self.set_term(MirTerminator::Branch {
                            cond: in_range,
                            then_bb: ok_bb,
                            then_args: Vec::new(),
                            else_bb: trap_bb,
                            else_args: Vec::new(),
                        });
                        self.switch_to(trap_bb);
                        self.emit(MirInst::Trap {
                            reason: format!(
                                "integer overflow: cast out of range for `{}`",
                                ty.display_name()
                            ),
                        });
                        self.set_term(MirTerminator::Unreachable);
                        self.switch_to(ok_bb);
                    }
                }
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: v,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: zero,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                    proved_nonzero_div: false,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let src_ast = self.val_ast_types.get(&v).map(|t| t.display_name());
                let is_u64 = src_ty.is_u64();
                let callee = match src_ast.as_deref() {
                    Some("Float16") => "__mir_f16_to_f64",
                    Some("BFloat16") => "__mir_bf16_to_f64",
                    _ if is_u64 && dst_name == "Float32" => "u64_to_f32",
                    _ if is_u64 => "u64_to_f64",
                    _ if dst_name == "Float32" => "int_to_f32",
                    _ => "int_to_float",
                };
                let dst_mty = if dst_name == "Float32" {
                    MirType::Float32
                } else {
                    MirType::Float
                };
                let d = self.fresh_val(dst_mty);
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: callee.into(),
                    args: vec![v],
                    ty: dst_mty,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Bool {
            if dst_name == "Bool" {
                return Some(v);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let t_bb = self.new_block("b2i_true");
                let f_bb = self.new_block("b2i_false");
                let m_bb = self.new_block("b2i_merge");
                let m_val = self.add_block_param(m_bb, MirType::Int);
                self.set_term(MirTerminator::Branch {
                    cond: v,
                    then_bb: t_bb,
                    then_args: Vec::new(),
                    else_bb: f_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(t_bb);
                let one = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: one, val: 1 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![one],
                });
                self.switch_to(f_bb);
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![zero],
                });
                self.switch_to(m_bb);
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: m_val,
                    bits,
                    signed,
                });
                return Some(d);
            }
        } else if src_ty.is_float_like() {
            if matches!(dst_name.as_str(), "Float" | "Float64") {
                if self.is_val_f32(v) {
                    let d = self.fresh_val(MirType::Float);
                    self.val_ast_types.insert(d, ty.clone());
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: "f32_to_f64".into(),
                        args: vec![v],
                        ty: MirType::Float,
                    });
                    return Some(d);
                }
                return Some(v);
            }
            if dst_name == "Float32" {
                let d = self.fresh_val(MirType::Float32);
                self.val_ast_types.insert(d, ty.clone());
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "float_to_f32".into(),
                    args: vec![v],
                    ty: MirType::Float32,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp_ty = if bits == 64 && !signed {
                    MirType::UInt64
                } else {
                    MirType::Int
                };
                let tmp = self.fresh_val(tmp_ty);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: if bits == 64 && !signed {
                        "float_to_uint".into()
                    } else {
                        "float_to_int".into()
                    },
                    args: vec![v],
                    ty: tmp_ty,
                });
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let z = self.fresh_val(MirType::Float);
                self.emit(MirInst::ConstFloat { dst: z, val: 0.0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                    proved_nonzero_div: false,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Any {
            if dst_name == "Bool" {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "__mir_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: tmp,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                    proved_nonzero_div: false,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                let callee = if bits == 64 && !signed && self.is_val_float_like(v) {
                    "float_to_uint"
                } else {
                    "__mir_to_int"
                };
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: callee.into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let is_u64 = self.val_ty(v).is_u64();
                let callee = if is_u64 && dst_name == "Float32" {
                    "u64_to_f32"
                } else if is_u64 {
                    "u64_to_f64"
                } else if dst_name == "Float32" {
                    "__mir_to_f32"
                } else {
                    "__mir_to_float"
                };
                let dst_mty = if dst_name == "Float32" {
                    MirType::Float32
                } else {
                    MirType::Float
                };
                let d = self.fresh_val(dst_mty);
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: callee.into(),
                    args: vec![v],
                    ty: dst_mty,
                });
                return Some(d);
            }
        }
        // Pointer-to-pointer / opaque C pointer casts (representation-identical in MIR/KIR)
        if matches!(dst_name.as_str(), "CPtr" | "CCharPtr" | "RawPtr" | "CStr")
            || dst_name.starts_with("Ptr[")
            || dst_name.starts_with("MutPtr[")
        {
            return Some(v);
        }
        if dst_name == "Bool" {
            let zero = self.fresh_val(MirType::Int);
            self.emit(MirInst::ConstInt { dst: zero, val: 0 });
            let d = self.fresh_val(MirType::Bool);
            self.emit(MirInst::BinOp {
                dst: d,
                op: "Ne".into(),
                lhs: v,
                rhs: zero,
                ty: MirType::Bool,
                proved_no_overflow: true,
                proved_nonzero_div: false,
            });
            return Some(d);
        }
        // IEEE-754 Float16 / BFloat16 half-precision scalar casts
        if matches!(dst_name.as_str(), "Float16" | "BFloat16") {
            let d = self.fresh_val(MirType::Int);
            self.val_ast_types.insert(d, ty.clone());
            self.emit(MirInst::Call {
                dst: d,
                callee: if dst_name == "Float16" {
                    "__mir_to_f16".into()
                } else {
                    "__mir_to_bf16".into()
                },
                args: vec![v],
                ty: MirType::Int,
            });
            return Some(d);
        }
        // Statically-verified refined scalar alias casts (`x as Range2to6`); note `as?`
        // routes through `lower_try_cast_expr` which keeps refined aliases fail-closed.
        let no_refined = BTreeSet::new();
        if let Some((bits, signed)) = resolve_int_cast_spec(ty, self.aliases, &no_refined) {
            let op_v = if src_ty.is_int_like() {
                v
            } else {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: if src_ty.is_float_like() || self.is_val_float_like(v) {
                        if bits == 64 && !signed {
                            "float_to_uint".into()
                        } else {
                            "float_to_int".into()
                        }
                    } else {
                        "__mir_to_int".into()
                    },
                    args: vec![v],
                    ty: MirType::Int,
                });
                tmp
            };
            let d = self.fresh_val(MirType::from_int_spec(bits, signed));
            self.emit(MirInst::CastInt {
                dst: d,
                operand: op_v,
                bits,
                signed,
            });
            return Some(d);
        }
        let d = self.fresh_val(MirType::Any);
        self.emit(MirInst::Unsupported {
            dst: d,
            reason: format!("cast to `{}` not modeled in MIR Milestone 3", dst_name),
        });
        Some(d)
    }


    #[inline(never)]
    pub(crate) fn lower_try_cast_expr(
        &mut self,
        expr: &Expr,
        inner: &Expr,
        ty: &TypeExpr,
        returns_option: &bool,
    ) -> Option<MirVal> {
                // Lower `x.as?(T)` -> `Option[T]` (0 heap alloc) or legacy `x as? T` -> `Result[T, Text]`.
                let (enum_nm, ok_var, err_var, result_ast_ty) = if *returns_option {
                    (
                        "Option",
                        "Some",
                        "None",
                        TypeExpr::Named {
                            name: "Option".into(),
                            version: None,
                            args: vec![ty.clone()],
                            span: expr.span,
                        },
                    )
                } else {
                    (
                        "Result",
                        "Ok",
                        "Err",
                        TypeExpr::Named {
                            name: "Result".into(),
                            version: None,
                            args: vec![
                                ty.clone(),
                                TypeExpr::Named {
                                    name: "Text".into(),
                                    version: None,
                                    args: Vec::new(),
                                    span: expr.span,
                                },
                            ],
                            span: expr.span,
                        },
                    )
                };
                let raw = self.lower_expr(inner, None)?;
                let option_ast_ty = TypeExpr::Named {
                    name: "Option".into(),
                    version: None,
                    args: vec![ty.clone()],
                    span: expr.span,
                };
                let dst_raw_name = ty.display_name();
                let src_raw_name = self
                    .val_ast_types
                    .get(&raw)
                    .map(|t| t.display_name())
                    .or_else(|| self.peek_expr_ast_type(inner).map(|t| t.display_name()));
                if expr.id.is_valid()
                    && let Some(conv) = self.hints.cast_conversions.get(&expr.id).cloned()
                {
                    if conv.trait_name == "TryFrom"
                        || (*returns_option && conv.trait_name == "Distinct")
                    {
                        let target_fn = if !conv.resolved_sym.is_empty()
                            && self.fn_ret_types.contains_key(&conv.resolved_sym)
                        {
                            Some(conv.resolved_sym)
                        } else if conv.trait_name == "TryFrom" {
                            self.try_from_impls
                                .get(&(conv.dst_ty.display_name(), conv.src_ty.display_name()))
                                .cloned()
                        } else {
                            let q = format!("{}.try_from", dst_raw_name);
                            self.fn_ret_types.contains_key(&q).then_some(q)
                        };
                        if let Some(tf_fn) = target_fn {
                            let d = self.fresh_val(MirType::Any);
                            self.val_ast_types.insert(d, option_ast_ty);
                            self.emit(MirInst::Call {
                                dst: d,
                                callee: tf_fn,
                                args: vec![raw],
                                ty: MirType::Any,
                            });
                            return Some(d);
                        }
                        let some_val = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(some_val, option_ast_ty);
                        self.emit(MirInst::AllocEnum {
                            dst: some_val,
                            enum_name: "Option".into(),
                            variant: "Some".into(),
                            fields: vec![raw],
                        });
                        return Some(some_val);
                    }
                }
                if let Some(ref srn) = src_raw_name
                    && let Some(tf_fn) = self.try_from_impls.get(&(dst_raw_name.clone(), srn.clone())).cloned()
                {
                    let d = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(d, option_ast_ty);
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: tf_fn,
                        args: vec![raw],
                        ty: MirType::Any,
                    });
                    return Some(d);
                }
                if *returns_option
                    && let TypeExpr::Named { name: dn, .. } = ty
                    && self.distinct_aliases.contains(dn)
                {
                    let q = format!("{}.try_from", dn);
                    if self.fn_ret_types.contains_key(&q) {
                        let d = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(d, option_ast_ty);
                        self.emit(MirInst::Call {
                            dst: d,
                            callee: q,
                            args: vec![raw],
                            ty: MirType::Any,
                        });
                        return Some(d);
                    }
                    let some_val = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(some_val, option_ast_ty);
                    self.emit(MirInst::AllocEnum {
                        dst: some_val,
                        enum_name: "Option".into(),
                        variant: "Some".into(),
                        fields: vec![raw],
                    });
                    return Some(some_val);
                }
                let orig_src_ty = self.val_ty(raw);
                if let Some((bits, signed)) =
                    resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
                    && (orig_src_ty.is_int_like() || orig_src_ty == MirType::Any)
                {
                    let (check_val, src_ty) = if orig_src_ty.is_int_like() {
                        (raw, orig_src_ty)
                    } else {
                        let ast_int_ty_opt = self
                            .val_ast_types
                            .get(&raw)
                            .cloned()
                            .or_else(|| self.peek_expr_ast_type(inner))
                            .map(|at| resolve_mir_type(&at, self.aliases))
                            .filter(|mt| mt.is_int_like());
                        let Some(ast_int_ty) = ast_int_ty_opt else {
                            let d = self.fresh_val(MirType::Any);
                            self.emit(MirInst::Unsupported {
                                dst: d,
                                reason: "ambiguous `Any` source type for integer `as?` cast".into(),
                            });
                            return Some(d);
                        };
                        let tmp = self.fresh_val(ast_int_ty);
                        self.emit(MirInst::Call {
                            dst: tmp,
                            callee: "__mir_to_int".into(),
                            args: vec![raw],
                            ty: ast_int_ty,
                        });
                        (tmp, ast_int_ty)
                    };
                    let (src_bits, src_signed) = src_ty.int_spec().unwrap_or((64, true));
                    let (slo, shi) = super::exprs_calls::int_spec_bounds(src_bits, src_signed);
                    let (dlo, dhi) = super::exprs_calls::int_spec_bounds(bits, signed);
                    if slo < dlo || shi > dhi {
                        let in_range =
                            self.emit_int_range_check_cond(check_val, src_ty, slo, shi, dlo, dhi);
                        let ok_bb = self.new_block("trycast_ok");
                        let err_bb = self.new_block("trycast_err");
                        let join_bb = self.new_block("trycast_join");
                        let join_param = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(join_param, result_ast_ty.clone());
                        self.blocks[join_bb.0 as usize].params.push(crate::BlockParam {
                            val: join_param,
                            ty: MirType::Any,
                        });
                        self.set_term(MirTerminator::Branch {
                            cond: in_range,
                            then_bb: ok_bb,
                            then_args: Vec::new(),
                            else_bb: err_bb,
                            else_args: Vec::new(),
                        });
                        self.switch_to(ok_bb);
                        let casted = self.fresh_val(MirType::from_int_spec(bits, signed));
                        self.val_ast_types.insert(casted, ty.clone());
                        self.emit(MirInst::CastInt {
                            dst: casted,
                            operand: check_val,
                            bits,
                            signed,
                        });
                        let ok_val = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(ok_val, result_ast_ty.clone());
                        self.emit(MirInst::AllocEnum {
                            dst: ok_val,
                            enum_name: enum_nm.into(),
                            variant: ok_var.into(),
                            fields: vec![casted],
                        });
                        self.set_term(MirTerminator::Jump {
                            target: join_bb,
                            args: vec![ok_val],
                        });
                        self.switch_to(err_bb);
                        let err_fields = if *returns_option {
                            Vec::new()
                        } else {
                            let err_msg = self.fresh_val(MirType::Any);
                            self.emit(MirInst::ConstText {
                                dst: err_msg,
                                val: format!("try-cast out of range for {}", ty.display_name()),
                            });
                            vec![err_msg]
                        };
                        let err_val = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(err_val, result_ast_ty);
                        self.emit(MirInst::AllocEnum {
                            dst: err_val,
                            enum_name: enum_nm.into(),
                            variant: err_var.into(),
                            fields: err_fields,
                        });
                        self.set_term(MirTerminator::Jump {
                            target: join_bb,
                            args: vec![err_val],
                        });
                        self.switch_to(join_bb);
                        return Some(join_param);
                    }
                    let casted = self.fresh_val(MirType::from_int_spec(bits, signed));
                    self.val_ast_types.insert(casted, ty.clone());
                    self.emit(MirInst::CastInt {
                        dst: casted,
                        operand: check_val,
                        bits,
                        signed,
                    });
                    let ok_val = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(ok_val, result_ast_ty);
                    self.emit(MirInst::AllocEnum {
                        dst: ok_val,
                        enum_name: enum_nm.into(),
                        variant: ok_var.into(),
                        fields: vec![casted],
                    });
                    return Some(ok_val);
                }
                let ok_val = self.fresh_val(MirType::Any);
                self.val_ast_types.insert(ok_val, result_ast_ty);
                self.emit(MirInst::AllocEnum {
                    dst: ok_val,
                    enum_name: enum_nm.into(),
                    variant: ok_var.into(),
                    fields: vec![raw],
                });
                Some(ok_val)
    }
}
