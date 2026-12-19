//! MIR-level `@layout.niche(val)` representation lowering and value AST-type metadata helpers.
//!
//! Maps `Option[NicheT]` directly to its backing machine scalar (`MirType::from_scalar_kind`)
//! across construction (`None`, `Some(x)`), tag testing (`emit_enum_tag_eq`), and payload
//! projection (`emit_enum_payload_load`), giving MIR Eval, Cranelift JIT, LLVM AOT, and Kova
//! identical 0-tag-byte scalar semantics with zero AST `match` rewriting.

use super::*;

impl<'a> FnLowerer<'a> {
    #[inline]
    pub(crate) fn resolve_mir_ty(&self, ty: &TypeExpr) -> MirType {
        resolve_mir_type_with_niches(
            ty,
            self.aliases,
            self.distinct_aliases,
            self.niche_types,
            self.ptr_width,
        )
    }

    #[inline]
    pub(crate) fn niche_spec_for_type(
        &self,
        ty: &TypeExpr,
    ) -> Option<taut_syntax::layout::NicheSpec> {
        niche_spec_for_type_mir(ty, self.aliases, self.distinct_aliases, self.niche_types)
    }

    #[inline]
    pub(crate) fn niche_option_spec(
        &self,
        ty: &TypeExpr,
    ) -> Option<taut_syntax::layout::NicheSpec> {
        niche_option_spec_mir(ty, self.aliases, self.distinct_aliases, self.niche_types)
    }

    #[inline]
    pub(crate) fn val_niche_option_spec(
        &self,
        v: MirVal,
    ) -> Option<(taut_syntax::layout::NicheSpec, TypeExpr)> {
        let at = self.val_ast_types.get(&v)?;
        let spec = self.niche_option_spec(at)?;
        Some((spec, at.clone()))
    }

    pub(crate) fn lower_expr_with_expected(
        &mut self,
        expr: &Expr,
        bind_name: Option<&str>,
        expected: Option<TypeExpr>,
    ) -> Option<MirVal> {
        let prev = std::mem::replace(&mut self.pending_expected_ast, expected);
        let res = self.lower_expr(expr, bind_name);
        self.pending_expected_ast = prev;
        res
    }

    pub(crate) fn expected_niche_option_for_none(
        &self,
        expr_id: NodeId,
        explicit_opt: Option<&TypeExpr>,
    ) -> Option<(taut_syntax::layout::NicheSpec, TypeExpr)> {
        if let Some(t) = explicit_opt
            && let Some(spec) = self.niche_option_spec(t)
        {
            return Some((spec, t.clone()));
        }
        if let Some(t) = self.hints.expr_type(expr_id)
            && let Some(spec) = self.niche_option_spec(t)
        {
            return Some((spec, t.clone()));
        }
        if let Some(t) = self.pending_expected_ast.as_ref()
            && let Some(spec) = self.niche_option_spec(t)
        {
            return Some((spec, t.clone()));
        }
        None
    }

    pub(crate) fn expected_niche_option_for_some(
        &self,
        expr_id: NodeId,
        arg_val: MirVal,
        explicit_opt: Option<&TypeExpr>,
        span: Span,
    ) -> Option<(taut_syntax::layout::NicheSpec, TypeExpr)> {
        if let Some(hit) = self.expected_niche_option_for_none(expr_id, explicit_opt) {
            return Some(hit);
        }
        // If any authoritative expected/HIR type already fixes this `Some(...)` to a concrete
        // non-niche `Option[T]` (e.g. `Option[Int32]` from `fd_opt ??.raw()` or
        // `Option[Option[ValidFd]]`), do NOT override it using `arg_val`'s nominal AST type.
        for candidate in [
            explicit_opt,
            self.hints.expr_type(expr_id),
            self.pending_expected_ast.as_ref(),
        ]
        .into_iter()
        .flatten()
        {
            if let TypeExpr::Named { name, args, .. } = self.resolve_alias_ast(candidate)
                && name == "Option"
                && args.len() == 1
                && args[0].display_name() != "Any"
            {
                return None;
            }
        }
        if let Some(arg_at) = self.val_ast_types.get(&arg_val)
            && let Some(spec) = self.niche_spec_for_type(arg_at)
        {
            return Some((
                spec,
                TypeExpr::Named {
                    name: "Option".into(),
                    version: None,
                    args: vec![arg_at.clone()],
                    span,
                },
            ));
        }
        None
    }

    pub(crate) fn emit_option_none(
        &mut self,
        expr_id: NodeId,
        explicit_opt: Option<&TypeExpr>,
    ) -> MirVal {
        if let Some((spec, opt_ast)) = self.expected_niche_option_for_none(expr_id, explicit_opt) {
            let mty = MirType::from_scalar_kind(spec.scalar);
            let d = self.fresh_val(mty);
            self.val_ast_types.insert(d, opt_ast);
            self.emit(MirInst::ConstInt {
                dst: d,
                val: spec.raw_i64(),
            });
            return d;
        }
        let d = self.fresh_val(MirType::Any);
        if let Some(t) = explicit_opt
            .or_else(|| self.hints.expr_type(expr_id))
            .or(self.pending_expected_ast.as_ref())
            .cloned()
        {
            self.val_ast_types.insert(d, t);
        }
        self.emit(MirInst::AllocEnum {
            dst: d,
            enum_name: "Option".into(),
            variant: "None".into(),
            fields: Vec::new(),
        });
        d
    }

    pub(crate) fn emit_option_some(
        &mut self,
        inner: MirVal,
        expr_id: NodeId,
        explicit_opt: Option<&TypeExpr>,
        span: Span,
    ) -> MirVal {
        if let Some((spec, opt_ast)) =
            self.expected_niche_option_for_some(expr_id, inner, explicit_opt, span)
        {
            let mty = MirType::from_scalar_kind(spec.scalar);
            let (bits, signed) = mty.int_spec().unwrap_or((64, true));
            let d = self.fresh_val(mty);
            self.val_ast_types.insert(d, opt_ast);
            self.emit(MirInst::CastInt {
                dst: d,
                operand: inner,
                bits,
                signed,
            });
            return d;
        }
        let d = self.fresh_val(MirType::Any);
        if let Some(t) = explicit_opt.cloned() {
            self.val_ast_types.insert(d, t);
        } else if let Some(ity) = self.val_ast_types.get(&inner).cloned() {
            self.val_ast_types.insert(
                d,
                TypeExpr::Named {
                    name: "Option".into(),
                    version: None,
                    args: vec![ity],
                    span,
                },
            );
        } else if let Some(ht) = self.hints.expr_type(expr_id).cloned() {
            self.val_ast_types.insert(d, ht);
        }
        self.emit(MirInst::AllocEnum {
            dst: d,
            enum_name: "Option".into(),
            variant: "Some".into(),
            fields: vec![inner],
        });
        d
    }

    pub(crate) fn emit_enum_tag_eq(&mut self, target: MirVal, variant: &str) -> MirVal {
        if matches!(variant, "None" | "Some")
            && let Some((spec, _)) = self.val_niche_option_spec(target)
        {
            let mty = MirType::from_scalar_kind(spec.scalar);
            let c = self.fresh_val(mty);
            self.emit(MirInst::ConstInt {
                dst: c,
                val: spec.raw_i64(),
            });
            let eq = self.fresh_val(MirType::Bool);
            self.emit(MirInst::BinOp {
                dst: eq,
                op: if variant == "None" { "Eq" } else { "Ne" }.into(),
                lhs: target,
                rhs: c,
                ty: MirType::Bool,
                proved_no_overflow: true,
                proved_nonzero_div: false,
            });
            return eq;
        }
        let eq = self.fresh_val(MirType::Bool);
        self.emit(MirInst::EnumTagEq {
            dst: eq,
            target,
            variant: variant.to_string(),
        });
        eq
    }

    pub(crate) fn emit_enum_payload_load(
        &mut self,
        target: MirVal,
        variant: &str,
        index: usize,
        payload_ast: Option<TypeExpr>,
    ) -> MirVal {
        if variant == "Some"
            && index == 0
            && let Some((spec, opt_ast)) = self.val_niche_option_spec(target)
        {
            let mty = MirType::from_scalar_kind(spec.scalar);
            let (bits, signed) = mty.int_spec().unwrap_or((64, true));
            let d = self.fresh_val(mty);
            let inner_ast = payload_ast.or_else(|| {
                if let TypeExpr::Named { name, args, .. } = self.resolve_alias_ast(&opt_ast)
                    && name == "Option"
                {
                    args.into_iter().next()
                } else {
                    None
                }
            });
            if let Some(at) = inner_ast {
                self.record_val_ast_type(d, at);
            }
            self.emit(MirInst::CastInt {
                dst: d,
                operand: target,
                bits,
                signed,
            });
            return d;
        }
        let fty = payload_ast
            .as_ref()
            .map(|t| self.resolve_mir_ty(t))
            .unwrap_or(MirType::Any);
        let fv = self.fresh_val(fty);
        if let Some(pt) = payload_ast {
            self.record_val_ast_type(fv, pt);
        }
        self.emit(MirInst::EnumFieldLoad {
            dst: fv,
            target,
            index,
            ty: fty,
        });
        fv
    }

    pub(crate) fn record_val_ast_type(&mut self, d: MirVal, ty: TypeExpr) {
        let mty = self.resolve_mir_ty(&ty);
        if mty != MirType::Any {
            let cur = self.val_ty(d);
            if cur == MirType::Any || cur == MirType::Int || cur == MirType::Float {
                self.val_types.insert(d, mty);
            }
        }
        if let Some(rn) = resolve_record_name_ty(&ty, self.aliases, self.known_records) {
            self.val_records.insert(d, rn);
        }
        self.val_ast_types.insert(d, ty);
    }

    pub(crate) fn resolve_val_record_name(&self, v: MirVal) -> Option<String> {
        self.val_records.get(&v).cloned().or_else(|| {
            self.val_ast_types
                .get(&v)
                .and_then(|t| resolve_record_name_ty(t, self.aliases, self.known_records))
        })
    }

    pub(crate) fn resolve_seq_elem_ast(&self, target_ast: &TypeExpr) -> Option<TypeExpr> {
        let resolved = self.resolve_alias_ast(target_ast);
        match resolved {
            TypeExpr::Named { name, args, .. }
                if matches!(name.as_str(), "List" | "Array" | "Slice") && args.len() == 1 =>
            {
                Some(args[0].clone())
            }
            TypeExpr::Named { name, span, .. } if name == "Bytes" => Some(TypeExpr::Named {
                name: "UInt8".into(),
                version: None,
                args: Vec::new(),
                span,
            }),
            TypeExpr::Array { elem, .. } => Some(*elem),
            _ => None,
        }
    }

    pub(crate) fn is_val_float_like(&self, v: MirVal) -> bool {
        self.val_ty(v).is_float_like()
            || self
                .val_ast_types
                .get(&v)
                .is_some_and(|t| resolve_mir_type(t, self.aliases, self.ptr_width).is_float_like())
    }

    pub(crate) fn is_val_f32(&self, v: MirVal) -> bool {
        self.val_ty(v) == MirType::Float32
            || self
                .val_ast_types
                .get(&v)
                .is_some_and(|t| self.resolve_alias_ast(t).display_name() == "Float32")
    }

    pub(crate) fn binary_int_result_ty(&self, op: BinOp, l: MirVal, r: MirVal) -> MirType {
        let l_ty = self.val_ty(l);
        let r_ty = self.val_ty(r);
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            if l_ty != MirType::Any {
                l_ty
            } else {
                MirType::Int
            }
        } else if self.val_is_int_lit.contains(&l) && r_ty.is_int_like() {
            r_ty
        } else if l_ty.is_int_like() {
            l_ty
        } else if r_ty.is_int_like() {
            r_ty
        } else {
            l_ty.unify(r_ty)
        }
    }

    pub(crate) fn unify_merge_vals_ty(&self, vals: &[MirVal]) -> MirType {
        let mut acc = MirType::Any;
        let mut acc_is_int_lit = false;
        for &v in vals {
            let vt = self.val_ty(v);
            let v_is_lit = self.val_is_int_lit.contains(&v);
            if acc == MirType::Any {
                acc = vt;
                acc_is_int_lit = vt == MirType::Int && v_is_lit;
            } else if vt == MirType::Any {
                continue;
            } else if acc.is_int_like() && vt.is_int_like() {
                if acc_is_int_lit && vt != MirType::Int {
                    acc = vt;
                    acc_is_int_lit = false;
                } else if acc_is_int_lit && !v_is_lit {
                    acc_is_int_lit = false;
                }
            } else {
                acc = acc.unify(vt);
                acc_is_int_lit = false;
            }
        }
        acc
    }

    /// Normalizes a pre-lowering `MirProofHints::expr_type` to match post-`taut-lower` MIR types
    /// (erasing non-niche `@distinct` aliases per Pass 4.4 and expanding generic aliases while
    /// preserving direct `Option[NicheT]` and top-level `NicheT`), returning `None` for untyped
    /// numeric literals or unresolved/un-monomorphized generic types.
    pub(crate) fn normalize_and_validate_hint_type(
        &self,
        expr: &Expr,
        hint_ty: &TypeExpr,
    ) -> Option<TypeExpr> {
        let norm = self.normalize_hint_type(hint_ty, 0)?;
        if let TypeExpr::Named { name, args, .. } = &norm
            && args.is_empty()
        {
            match (&expr.kind, name.as_str()) {
                (ExprKind::Int(_), "Int") | (ExprKind::Float(_), "Float") => return None,
                (ExprKind::Unary { op: UnOp::Neg, expr: inner }, "Float")
                    if matches!(inner.kind, ExprKind::Float(_)) =>
                {
                    return None;
                }
                _ => {}
            }
        }
        Some(norm)
    }

    fn normalize_hint_type(&self, ty: &TypeExpr, depth: usize) -> Option<TypeExpr> {
        if depth > 16 {
            return None;
        }
        // Preserve direct `Option[NicheT]` (even through transparent aliases such as
        // `alias MaybeFd = Option[ValidFd]`) at any nesting depth (matching Pass 4.4
        // `distinct_erase.rs` so `Option[ValidFd]`, `Option[Option[ValidFd]]`, and
        // `List[Option[ValidFd]]` retain niche identity for MIR lowering).
        if self.niche_option_spec(ty).is_some() {
            let cur = resolve_transparent_alias_mir(
                ty,
                self.aliases,
                self.distinct_aliases,
                self.niche_types,
            );
            if let TypeExpr::Named { name, version, args, span } = cur
                && name == "Option"
                && args.len() == 1
            {
                let inner = resolve_transparent_alias_mir(
                    &args[0],
                    self.aliases,
                    self.distinct_aliases,
                    self.niche_types,
                );
                return Some(TypeExpr::Named {
                    name,
                    version,
                    args: vec![inner],
                    span,
                });
            }
        }
        // At top level (`depth == 0`), preserve direct `NicheT` (e.g. `ValidFd` or `Mode`)
        // so `Some(x)` infers `Option[NicheT]`, while still erasing container-nested
        // `@distinct` aliases (`List[BlockId] -> List[Int32]`, `List[ValidFd] -> List[Int32]`).
        if depth == 0 && self.niche_spec_for_type(ty).is_some() {
            return Some(resolve_transparent_alias_mir(
                ty,
                self.aliases,
                self.distinct_aliases,
                self.niche_types,
            ));
        }
        match ty {
            TypeExpr::Named { name, version, args, span } => {
                let s = name.as_str();
                if s.is_empty()
                    || matches!(s, "Any" | "Unknown" | "_" | "Self" | "Never" | "Error")
                    || s.starts_with("__named__:")
                    || s.contains('.')
                {
                    return None;
                }
                if let Some(ta) = self.full_type_aliases.get(s) {
                    // Match `taut-lower` Pass 4.4 (`erase_distinct_type_aliases`) and generic
                    // alias expansion: pre-lowering `VerifiedHir` types may still name erased
                    // `@distinct` (`type BlockId = Int32`) or generic aliases (`NonNegative[Int]`).
                    if ta.is_distinct || !ta.type_params.is_empty() || ta.variadic_param.is_some() {
                        if ta.variadic_param.is_some() {
                            return None;
                        }
                        let inst = taut_syntax::instantiate_alias_base(ta, args);
                        return self.normalize_hint_type(&inst, depth + 1);
                    }
                    if !args.is_empty() {
                        return None;
                    }
                    return Some(TypeExpr::Named {
                        name: name.clone(),
                        version: version.clone(),
                        args: Vec::new(),
                        span: *span,
                    });
                }
                let mut norm_args = Vec::with_capacity(args.len());
                for a in args {
                    norm_args.push(self.normalize_hint_type(a, depth + 1)?);
                }
                let is_known_head = if !norm_args.is_empty() {
                    // Post-`taut-lower` MIR only keeps type arguments on built-in generic heads;
                    // user generic records/enums are monomorphized to 0-arg `__mono__` names.
                    matches!(
                        s,
                        "List" | "Option" | "Result" | "Tuple" | "Array" | "Future" | "Task"
                        | "Cell" | "Ptr" | "MutPtr" | "FnPtr" | "Channel" | "Mutex" | "Weak"
                        | "RwLock" | "Span" | "Range" | "Map" | "Set" | "OrderedMap"
                        | "OrderedSet"
                    )
                } else {
                    matches!(
                        s,
                        "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" | "UInt8"
                        | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte" | "Bool" | "Float"
                        | "Float16" | "BFloat16" | "Float32" | "Float64" | "Char" | "Unit" | "()"
                        | "Text" | "Bytes" | "BytesSlice" | "CStr" | "CPtr" | "CCharPtr"
                        | "RawPtr" | "CVoid" | "CInt" | "CUInt" | "CSize" | "CChar" | "CSChar"
                        | "CUChar" | "CShort" | "CUShort" | "CLong" | "CULong" | "CLongLong"
                        | "CULongLong" | "AtomicInt" | "CondVar" | "Arena" | "StringBuf" | "Buf"
                        | "TextBuf" | "File" | "TcpStream" | "TcpListener" | "HttpStream"
                        | "ThreadHandle" | "TaskHandle" | "Reactor" | "Range" | "Task"
                        | "Float32x4" | "F32x4" | "Float64x4" | "F64x4" | "Int32x4" | "I32x4"
                        | "Int64x4" | "I64x4" | "UInt8x16" | "U8x16" | "Float32x8" | "F32x8"
                        | "Float16x8" | "F16x8"
                    ) || self.known_records.contains(s)
                        || self.known_enums.contains(s)
                        || self.bitfields.contains_key(s)
                };
                if !is_known_head {
                    return None;
                }
                Some(TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: norm_args,
                    span: *span,
                })
            }
            TypeExpr::Dyn { interface, args, span } => {
                if interface.is_empty() || interface == "Any" {
                    return None;
                }
                let mut norm_args = Vec::with_capacity(args.len());
                for a in args {
                    norm_args.push(self.normalize_hint_type(a, depth + 1)?);
                }
                Some(TypeExpr::Dyn {
                    interface: interface.clone(),
                    args: norm_args,
                    span: *span,
                })
            }
            TypeExpr::Tuple(elems, span) => {
                let mut norm_elems = Vec::with_capacity(elems.len());
                for e in elems {
                    norm_elems.push(self.normalize_hint_type(e, depth + 1)?);
                }
                Some(TypeExpr::Tuple(norm_elems, *span))
            }
            TypeExpr::Fn { params, ret, effects, contract, span } => {
                let mut norm_params = Vec::with_capacity(params.len());
                for p in params {
                    norm_params.push(self.normalize_hint_type(p, depth + 1)?);
                }
                let norm_ret = match ret {
                    Some(r) => Some(Box::new(self.normalize_hint_type(r, depth + 1)?)),
                    None => None,
                };
                Some(TypeExpr::Fn {
                    params: norm_params,
                    ret: norm_ret,
                    effects: effects.clone(),
                    contract: contract.clone(),
                    span: *span,
                })
            }
            TypeExpr::Array { elem, len, span } => Some(TypeExpr::Array {
                elem: Box::new(self.normalize_hint_type(elem, depth + 1)?),
                len: *len,
                span: *span,
            }),
        }
    }
}
