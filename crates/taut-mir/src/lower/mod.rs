mod exprs;
mod exprs_calls;
mod exprs_casts;

use super::*;

#[derive(Debug, Clone)]
pub(crate) struct LoopFrame {
    pub(crate) label: Option<String>,
    pub(crate) hdr_bb: BlockId,
    pub(crate) exit_bb: BlockId,
    pub(crate) loop_info_idx: Option<usize>,
    pub(crate) result_slot: Option<String>,
    pub(crate) defer_depth: usize,
    pub(crate) local_depth: usize,
}

#[derive(Debug, Clone)]
pub(crate) enum MirConst {
    Int(i64),
    Bool(bool),
    Float(f64),
    Text(String),
    CStr(Vec<u8>),
}

#[derive(Debug, Clone)]
pub(crate) enum SavedMirPlace {
    Ident {
        name: String,
        id: NodeId,
    },
    Field {
        target: Box<SavedMirPlace>,
        field: String,
    },
    Index {
        target: Box<SavedMirPlace>,
        idx_val: MirVal,
        safe: bool,
    },
}

pub(crate) struct FnLowerer<'a> {
    pub(crate) hints: &'a MirProofHints,
    pub(crate) aliases: &'a BTreeMap<String, TypeExpr>,
    pub(crate) full_type_aliases: &'a BTreeMap<String, taut_syntax::TypeAliasDecl>,
    pub(crate) refined_aliases: &'a BTreeSet<String>,
    pub(crate) distinct_aliases: &'a BTreeSet<String>,
    pub(crate) bitfields: &'a BTreeMap<String, taut_syntax::layout::BitfieldLayout>,
    pub(crate) known_records: &'a BTreeSet<String>,
    pub(crate) known_enums: &'a BTreeSet<String>,
    pub(crate) c_value_records: &'a BTreeSet<String>,
    pub(crate) record_field_types: &'a BTreeMap<(String, String), MirType>,
    pub(crate) record_field_ast_types: &'a BTreeMap<(String, String), TypeExpr>,
    pub(crate) record_field_defaults: &'a BTreeMap<String, Vec<(String, Expr)>>,
    pub(crate) fn_ret_types: &'a BTreeMap<String, MirType>,
    pub(crate) fn_ret_records: &'a BTreeMap<String, String>,
    pub(crate) fn_overloads: &'a BTreeMap<String, Vec<(String, Vec<MirType>, Option<MirType>)>>,
    pub(crate) fn_variadic: &'a BTreeMap<String, (usize, MirType)>,
    pub(crate) const_values: &'a BTreeMap<String, MirConst>,
    pub(crate) const_exprs: &'a BTreeMap<String, Expr>,
    pub(crate) rodata_arrays: &'a BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
    pub(crate) static_globals: &'a BTreeMap<String, MirStaticGlobal>,
    pub(crate) static_global_ast_types: &'a BTreeMap<String, TypeExpr>,
    /// Maps unqualified variant name (e.g. `Takeover`, `TermNone`, `Ok`) or qualified
    /// `Enum.Variant` to `(enum_name, arity)`.
    pub(crate) enum_variants: &'a BTreeMap<String, (String, usize)>,
    pub(crate) enum_variant_fields: &'a BTreeMap<String, crate::EnumVariantFieldSpec>,
    /// Set of known enum / static collection type names (e.g. `Map`, `Set`, `LeaseEvent`).
    pub(crate) known_type_names: &'a BTreeSet<String>,
    /// Set of method names known to mutate `inout self` (both stdlib collections and user impls).
    pub(crate) inout_self_methods: &'a BTreeSet<String>,
    /// Map of function name -> indices of `inout` parameters for free-function `inout` writebacks.
    pub(crate) fn_inout_params: &'a BTreeMap<String, Vec<usize>>,
    /// `From[Src] for Dst`: `(dst_ty_name, src_ty_name) -> mir_fn_name`.
    pub(crate) from_impls: &'a BTreeMap<(String, String), String>,
    /// `TryFrom[Src] for Dst`: `(dst_ty_name, src_ty_name) -> mir_fn_name`.
    pub(crate) try_from_impls: &'a BTreeMap<(String, String), String>,
    /// AST return types for functions and methods (for `?` `From` conversion and `.into()`).
    pub(crate) fn_ret_ast: &'a BTreeMap<String, TypeExpr>,
    /// Program-wide AST provenance table for propagating `DesugarOrigin` into MIR metadata.
    pub(crate) node_provenance: &'a BTreeMap<NodeId, NodeProvenance>,
    /// Enclosing `impl` target type name for `Self` substitution.
    pub(crate) self_type_name: Option<String>,
    /// Current concrete function name (for instantiation-specific proof queries).
    pub(crate) fn_name: String,
    /// Current function's AST return type (for `?` `From` conversion and `return x.into()`).
    pub(crate) cur_fn_ret_ast: Option<TypeExpr>,
    /// Current expected AST type (set during typed `let`, `return`, etc. for `.into()`).
    pub(crate) pending_expected_ast: Option<TypeExpr>,
    pub(crate) next_val: u32,
    pub(crate) next_slot_id: u32,
    pub(crate) blocks: Vec<BasicBlock>,
    pub(crate) loops: Vec<MirLoopInfo>,
    pub(crate) loop_stack: Vec<LoopFrame>,
    pub(crate) defer_scopes: Vec<Vec<(BTreeMap<String, String>, Block)>>,
    pub(crate) local_scopes: Vec<Vec<String>>,
    pub(crate) async_frame_vars: BTreeSet<String>,
    pub(crate) cur_bb: usize,
    pub(crate) cur_terminated: bool,
    pub(crate) val_types: BTreeMap<MirVal, MirType>,
    pub(crate) val_lines: BTreeMap<MirVal, u32>,
    pub(crate) val_spans: BTreeMap<MirVal, Span>,
    pub(crate) inst_spans: BTreeMap<(BlockId, usize), Span>,
    pub(crate) term_spans: BTreeMap<BlockId, Span>,
    pub(crate) val_origins: BTreeMap<MirVal, DesugarOrigin>,
    pub(crate) cur_span: Span,
    /// Pure capture-by-value local lambdas (`let f = |x| ...`) inlined at direct call sites.
    pub(crate) local_lambdas: BTreeMap<String, (Vec<String>, Expr, BTreeMap<String, MirVal>)>,
    pub(crate) proved_no_overflow_vals: BTreeSet<MirVal>,
    pub(crate) text_cmp_vals: BTreeSet<MirVal>,
    pub(crate) val_is_int_lit: BTreeSet<MirVal>,
    pub(crate) val_records: BTreeMap<MirVal, String>,
    pub(crate) val_ast_types: BTreeMap<MirVal, TypeExpr>,
    pub(crate) local_types: BTreeMap<String, MirType>,
    pub(crate) local_records: BTreeMap<String, String>,
    pub(crate) local_ast_types: BTreeMap<String, TypeExpr>,
    pub(crate) var_map: BTreeMap<String, String>,
    pub(crate) used_slots: BTreeSet<String>,
    pub(crate) stack_promoted: BTreeSet<String>,
    /// Variables conservatively excluded from Last-Use Move.
    pub(crate) non_movable: BTreeSet<String>,
    pub(crate) call_inout_writebacks: BTreeMap<MirVal, Vec<(usize, String)>>,
    pub(crate) inout_move_out_loads: BTreeMap<MirVal, Vec<MirVal>>,
    pub(crate) has_try_or_closure_or_loop_break: bool,
    pub(crate) seen_load_nodes: BTreeMap<NodeId, usize>,
    pub(crate) in_wrapping: bool,
}

impl<'a> FnLowerer<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        fn_name: &str,
        hints: &'a MirProofHints,
        aliases: &'a BTreeMap<String, TypeExpr>,
        full_type_aliases: &'a BTreeMap<String, taut_syntax::TypeAliasDecl>,
        refined_aliases: &'a BTreeSet<String>,
        distinct_aliases: &'a BTreeSet<String>,
        bitfields: &'a BTreeMap<String, taut_syntax::layout::BitfieldLayout>,
        known_records: &'a BTreeSet<String>,
        known_enums: &'a BTreeSet<String>,
        c_value_records: &'a BTreeSet<String>,
        record_field_types: &'a BTreeMap<(String, String), MirType>,
        record_field_ast_types: &'a BTreeMap<(String, String), TypeExpr>,
        record_field_defaults: &'a BTreeMap<String, Vec<(String, Expr)>>,
        fn_ret_types: &'a BTreeMap<String, MirType>,
        fn_ret_records: &'a BTreeMap<String, String>,
        fn_overloads: &'a BTreeMap<String, Vec<(String, Vec<MirType>, Option<MirType>)>>,
    fn_variadic: &'a BTreeMap<String, (usize, MirType)>,
        const_values: &'a BTreeMap<String, MirConst>,
        const_exprs: &'a BTreeMap<String, Expr>,
        rodata_arrays: &'a BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
        static_globals: &'a BTreeMap<String, MirStaticGlobal>,
        static_global_ast_types: &'a BTreeMap<String, TypeExpr>,
        enum_variants: &'a BTreeMap<String, (String, usize)>,
        enum_variant_fields: &'a BTreeMap<String, crate::EnumVariantFieldSpec>,
        known_type_names: &'a BTreeSet<String>,
        inout_self_methods: &'a BTreeSet<String>,
        fn_inout_params: &'a BTreeMap<String, Vec<usize>>,
        from_impls: &'a BTreeMap<(String, String), String>,
        try_from_impls: &'a BTreeMap<(String, String), String>,
        fn_ret_ast: &'a BTreeMap<String, TypeExpr>,
        node_provenance: &'a BTreeMap<NodeId, NodeProvenance>,
        self_type_name: Option<String>,
        cur_fn_ret_ast: Option<TypeExpr>,
    ) -> Self {
        let stack_promoted = hints
            .stack_promotable_vars
            .get(fn_name)
            .cloned()
            .unwrap_or_default();
        let entry = BasicBlock {
            id: BlockId(0),
            label: "entry".into(),
            params: Vec::new(),
            insts: Vec::new(),
            term: MirTerminator::Unreachable,
        };
        Self {
            hints,
            aliases,
            full_type_aliases,
            refined_aliases,
            distinct_aliases,
            bitfields,
            known_records,
            known_enums,
            c_value_records,
            record_field_types,
            record_field_ast_types,
            record_field_defaults,
            fn_ret_types,
            fn_ret_records,
            fn_overloads,
            fn_variadic,
            const_values,
            const_exprs,
            rodata_arrays,
            static_globals,
            static_global_ast_types,
            enum_variants,
            enum_variant_fields,
            known_type_names,
            inout_self_methods,
            fn_inout_params,
            from_impls,
            try_from_impls,
            fn_ret_ast,
            node_provenance,
            self_type_name,
            fn_name: fn_name.to_string(),
            cur_fn_ret_ast,
            pending_expected_ast: None,
            next_val: 0,
            next_slot_id: 0,
            blocks: vec![entry],
            loops: Vec::new(),
            loop_stack: Vec::new(),
            defer_scopes: Vec::new(),
            local_scopes: Vec::new(),
            async_frame_vars: BTreeSet::new(),
            cur_bb: 0,
            cur_terminated: false,
            val_types: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            cur_span: Span::default(),
            local_lambdas: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            text_cmp_vals: BTreeSet::new(),
            val_is_int_lit: BTreeSet::new(),
            val_records: BTreeMap::new(),
            val_ast_types: BTreeMap::new(),
            local_types: BTreeMap::new(),
            local_records: BTreeMap::new(),
            local_ast_types: BTreeMap::new(),
            var_map: BTreeMap::new(),
            used_slots: BTreeSet::new(),
            stack_promoted,
            non_movable: BTreeSet::new(),
            call_inout_writebacks: BTreeMap::new(),
            inout_move_out_loads: BTreeMap::new(),
            has_try_or_closure_or_loop_break: false,
            seen_load_nodes: BTreeMap::new(),
            in_wrapping: false,
        }
    }

    pub(crate) fn emit_assign_binop(
        &mut self,
        op: AssignOp,
        lhs: MirVal,
        rhs: MirVal,
        ty: MirType,
        is_u64: bool,
        stmt_id: NodeId,
        assign_span: Span,
    ) -> MirVal {
        let d = self.fresh_val(ty);
        self.val_lines.insert(d, assign_span.line as u32);
        self.val_spans.insert(d, assign_span);
        if self.in_wrapping && !ty.is_float_like() {
            if let Some(wfn) = match op {
                AssignOp::AddSet => Some("wrapping_add"),
                AssignOp::SubSet => Some("wrapping_sub"),
                AssignOp::MulSet => Some("wrapping_mul"),
                _ => None,
            } {
                self.emit(MirInst::Call {
                    dst: d,
                    callee: wfn.to_string(),
                    args: vec![lhs, rhs],
                    ty,
                });
                return d;
            }
        }
        let bop = assign_op_mir_name(op, is_u64);
        let nsw = self
            .hints
            .proved_no_overflow
            .contains_for(stmt_id, Some(&self.fn_name));
        let nonzero_div = matches!(op, AssignOp::DivSet)
            && self
                .hints
                .proved_nonzero_divs
                .contains_for(stmt_id, Some(&self.fn_name));
        self.emit(MirInst::BinOp {
            dst: d,
            op: bop.to_string(),
            lhs,
            rhs,
            ty,
            proved_no_overflow: nsw,
            proved_nonzero_div: nonzero_div,
        });
        d
    }

    pub(crate) fn maybe_normalize_int(&mut self, v: MirVal, spec: (u8, bool)) -> MirVal {
        let target_ty = MirType::from_int_spec(spec.0, spec.1);
        if spec.0 < 64 && self.val_ty(v).is_int_like() {
            let norm = self.fresh_val(target_ty);
            if let Some(at) = self.val_ast_types.get(&v).cloned()
                && self.resolve_val_bitfield(v).is_some()
            {
                self.val_ast_types.insert(norm, at);
            }
            self.emit(MirInst::CastInt {
                dst: norm,
                operand: v,
                bits: spec.0,
                signed: spec.1,
            });
            norm
        } else {
            v
        }
    }

    /// Uniformly records an AST `TypeExpr` onto `d` together with its refined scalar `MirType`
    /// and concrete record name (`val_records`), chasing type aliases.
    pub(crate) fn bind_local_from_val(&mut self, name: &str, val: MirVal) {
        let vty = self.val_ty(val);
        let slot = self.alloc_local_slot(name, vty);
        if let Some(rn) = self.val_records.get(&val).cloned() {
            self.local_records.insert(slot.clone(), rn);
        }
        if let Some(at) = self.val_ast_types.get(&val).cloned() {
            self.local_ast_types.insert(slot.clone(), at);
        }
        self.emit(MirInst::StoreLocal { name: slot, val });
    }

    pub(crate) fn record_val_ast_type(&mut self, d: MirVal, ty: TypeExpr) {
        let mty = resolve_mir_type(&ty, self.aliases);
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
                .is_some_and(|t| resolve_mir_type(t, self.aliases).is_float_like())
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

    pub(crate) fn record_builtin_call_meta(&mut self, d: MirVal, callee: &str, span: Span) {
        let named = |n: &str| TypeExpr::Named {
            name: n.into(),
            version: None,
            args: Vec::new(),
            span,
        };
        match callee {
            "Float32.from_bits" | "f32_from_bits" | "Float32.parse_lossy" | "parse_f32" => {
                self.record_val_ast_type(d, named("Float32"));
            }
            "Float.from_bits" | "Float64.from_bits" | "f64_from_bits" | "Float.parse_lossy" => {
                self.record_val_ast_type(d, named("Float"));
            }
            "bytes_read_u64_le" | "bytes_read_u64_be" => {
                self.record_val_ast_type(d, named("UInt64"));
            }
            "bytes_read_u32_le" | "bytes_read_u32_be" => {
                self.record_val_ast_type(d, named("UInt32"));
            }
            "bytes_read_u16_le" | "bytes_read_u16_be" => {
                self.record_val_ast_type(d, named("UInt16"));
            }
            "bytes_get" => {
                self.record_val_ast_type(d, named("UInt8"));
            }
            "Bytes.new" | "Bytes.filled" | "bytes_new" | "bytes_filled" | "Bytes.from_text" => {
                self.record_val_ast_type(d, named("Bytes"));
            }
            _ => {}
        }
    }

    /// Propagates `val_ast_types`, `val_records`, and refined scalar `MirType` across CFG merge
    /// points (`if`/`else`, scalar `match`, and general `match`).
    pub(crate) fn propagate_merge_meta(&mut self, merge_param: MirVal, arm_vals: &[MirVal]) {
        let Some(first) = arm_vals.first() else {
            return;
        };
        if let Some(at) = self.val_ast_types.get(first).cloned() {
            if arm_vals.iter().all(|v| {
                self.val_ast_types
                    .get(v)
                    .is_some_and(|ot| ot.display_name() == at.display_name())
            }) {
                self.val_ast_types.insert(merge_param, at);
            }
        }
        if let Some(rn) = self.val_records.get(first).cloned() {
            if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                self.val_records.insert(merge_param, rn);
            }
        }
        let merged_ty = self.unify_merge_vals_ty(arm_vals);
        if merged_ty != MirType::Any {
            self.val_types.insert(merge_param, merged_ty);
            for bb in &mut self.blocks {
                for bp in &mut bb.params {
                    if bp.val == merge_param {
                        bp.ty = merged_ty;
                    }
                }
            }
        }
    }

    pub(crate) fn fresh_val(&mut self, ty: MirType) -> MirVal {
        let v = MirVal(self.next_val);
        self.next_val += 1;
        self.val_types.insert(v, ty);
        v
    }

    pub(crate) fn val_ty(&self, v: MirVal) -> MirType {
        self.val_types.get(&v).copied().unwrap_or(MirType::Any)
    }

    pub(crate) fn new_block(&mut self, label: impl Into<String>) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            label: label.into(),
            params: Vec::new(),
            insts: Vec::new(),
            term: MirTerminator::Unreachable,
        });
        id
    }

    pub(crate) fn add_block_param(&mut self, bb: BlockId, ty: MirType) -> MirVal {
        let v = self.fresh_val(ty);
        self.blocks[bb.0 as usize].params.push(BlockParam { val: v, ty });
        v
    }

    pub(crate) fn switch_to(&mut self, bb: BlockId) {
        self.cur_bb = bb.0 as usize;
        self.cur_terminated = !matches!(self.blocks[self.cur_bb].term, MirTerminator::Unreachable);
    }

    pub(crate) fn emit(&mut self, inst: MirInst) {
        if !self.cur_terminated {
            let idx = self.blocks[self.cur_bb].insts.len();
            if self.cur_span.line > 0 {
                let bid = self.blocks[self.cur_bb].id;
                self.inst_spans.insert((bid, idx), self.cur_span);
            }
            self.blocks[self.cur_bb].insts.push(inst);
        }
    }

    pub(crate) fn set_term(&mut self, term: MirTerminator) {
        if !self.cur_terminated {
            if self.cur_span.line > 0 {
                let bid = self.blocks[self.cur_bb].id;
                self.term_spans.insert(bid, self.cur_span);
            }
            self.blocks[self.cur_bb].term = term;
            self.cur_terminated = true;
        }
    }

    pub(crate) fn alloc_local_slot(&mut self, orig: &str, ty: MirType) -> String {
        let slot = if self.used_slots.insert(orig.to_string()) {
            orig.to_string()
        } else {
            loop {
                let cand = format!("{}${}", orig, self.next_slot_id);
                self.next_slot_id += 1;
                if self.used_slots.insert(cand.clone()) {
                    break cand;
                }
            }
        };
        self.var_map.insert(orig.to_string(), slot.clone());
        self.local_types.insert(slot.clone(), ty);
        if let Some(scope) = self.local_scopes.last_mut() {
            scope.push(slot.clone());
        }
        slot
    }

    pub(crate) fn resolve_slot(&self, name: &str) -> String {
        self.var_map
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.to_string())
    }

    pub(crate) fn record_load(&mut self, name: &str, node_id: NodeId) -> MirVal {
        let slot = self.resolve_slot(name);
        let ty = self.local_types.get(&slot).copied().unwrap_or(MirType::Any);
        let d = self.fresh_val(ty);
        if let Some(rn) = self.local_records.get(&slot).cloned() {
            self.val_records.insert(d, rn);
        }
        if let Some(at) = self.local_ast_types.get(&slot).cloned() {
            self.val_ast_types.insert(d, at);
        }
        if node_id.is_valid() {
            *self.seen_load_nodes.entry(node_id).or_insert(0) += 1;
        }
        self.emit(MirInst::LoadLocal {
            dst: d,
            name: slot,
            ty,
            is_last_use_move: false,
            node_id,
        });
        d
    }

    pub(crate) fn emit_unit(&mut self) -> MirVal {
        let d = self.fresh_val(MirType::Unit);
        self.emit(MirInst::ConstUnit { dst: d });
        d
    }

    pub(crate) fn resolve_self_ty(&self, ty: &TypeExpr) -> TypeExpr {
        if let Some(sr) = &self.self_type_name {
            match ty {
                TypeExpr::Named { name, version, args, span } if name == "Self" => TypeExpr::Named {
                    name: sr.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| self.resolve_self_ty(a)).collect(),
                    span: *span,
                },
                TypeExpr::Named { name, version, args, span } => TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| self.resolve_self_ty(a)).collect(),
                    span: *span,
                },
                other => other.clone(),
            }
        } else {
            ty.clone()
        }
    }

    pub(crate) fn val_type_name(&self, v: MirVal) -> Option<String> {
        if let Some(at) = self.val_ast_types.get(&v) {
            let dn = at.display_name();
            if dn != "Any" {
                return Some(dn);
            }
        }
        if let Some(rn) = self.val_records.get(&v) {
            return Some(rn.clone());
        }
        match self.val_ty(v) {
            MirType::Int => Some("Int".into()),
            MirType::UInt64 => Some("UInt64".into()),
            MirType::Int8 => Some("Int8".into()),
            MirType::UInt8 => Some("UInt8".into()),
            MirType::Int16 => Some("Int16".into()),
            MirType::UInt16 => Some("UInt16".into()),
            MirType::Int32 => Some("Int32".into()),
            MirType::UInt32 => Some("UInt32".into()),
            MirType::Float => Some("Float".into()),
            MirType::Float32 => Some("Float32".into()),
            MirType::Bool => Some("Bool".into()),
            MirType::Text => Some("Text".into()),
            _ => None,
        }
    }

    pub(crate) fn lower_place_update_mir<'b>(
        &mut self,
        place: &Expr,
        apply: Box<dyn FnOnce(&mut Self, MirVal) -> Option<(MirVal, Option<MirVal>)> + 'b>,
    ) -> Option<Option<MirVal>> {
        match &place.kind {
            ExprKind::Ident(n) => {
                let cur = self.record_load(n, place.id);
                let (updated, ret) = apply(self, cur)?;
                let slot = self.resolve_slot(n);
                self.non_movable.insert(slot.clone());
                if let Some(rn) = self.val_records.get(&updated).cloned() {
                    self.local_records.insert(slot.clone(), rn);
                }
                self.emit(MirInst::StoreLocal {
                    name: slot,
                    val: updated,
                });
                Some(ret)
            }
            ExprKind::Field { target: obj, field } => {
                let field_owned = field.clone();
                self.lower_place_update_mir(
                    obj,
                    Box::new(move |this, cur_obj| {
                        let rname = this.resolve_val_record_name(cur_obj);
                        let fty = rname
                            .as_ref()
                            .and_then(|rn| {
                                this.record_field_types
                                    .get(&(rn.clone(), field_owned.clone()))
                                    .copied()
                            })
                            .unwrap_or(MirType::Any);
                        let cur_f = this.fresh_val(fty);
                        if let Some(f_ast) = rname.as_ref().and_then(|rn| {
                            this.record_field_ast_types
                                .get(&(rn.clone(), field_owned.clone()))
                                .cloned()
                        }) {
                            this.record_val_ast_type(cur_f, f_ast);
                        }
                        this.emit(MirInst::FieldLoad {
                            dst: cur_f,
                            target: cur_obj,
                            field: field_owned.clone(),
                            ty: fty,
                        });
                        let (updated_f, ret) = apply(this, cur_f)?;
                        let updated_obj = this.fresh_val(MirType::Any);
                        if let Some(at) = this.val_ast_types.get(&cur_obj).cloned() {
                            this.val_ast_types.insert(updated_obj, at);
                        }
                        if let Some(rn) = rname {
                            this.val_records.insert(updated_obj, rn);
                        }
                        this.emit(MirInst::FieldStore {
                            dst: updated_obj,
                            target: cur_obj,
                            field: field_owned,
                            val: updated_f,
                        });
                        Some((updated_obj, ret))
                    }),
                )
            }
            ExprKind::Index { target: arr, index } => {
                let idx_clone = (**index).clone();
                let safe = self
                    .hints
                    .proved_safe_indices
                    .contains_for(place.id, Some(&self.fn_name));
                self.lower_place_update_mir(
                    arr,
                    Box::new(move |this, cur_arr| {
                        let idx = this.lower_expr(&idx_clone, None)?;
                        let cur_elem = this.fresh_val(MirType::Any);
                        let arr_ast = this.val_ast_types.get(&cur_arr).cloned();
                        if let Some(et) = arr_ast
                            .as_ref()
                            .and_then(|a| this.resolve_seq_elem_ast(a))
                        {
                            this.record_val_ast_type(cur_elem, et);
                        }
                        this.emit(MirInst::LoadIndex {
                            dst: cur_elem,
                            target: cur_arr,
                            index: idx,
                            proved_in_bounds: safe,
                        });
                        let (updated_elem, ret) = apply(this, cur_elem)?;
                        let tmp_slot = this.alloc_local_slot("__mir_rmw_idx", MirType::Any);
                        if let Some(at) = arr_ast.clone() {
                            this.local_ast_types.insert(tmp_slot.clone(), at);
                        }
                        this.emit(MirInst::StoreLocal {
                            name: tmp_slot.clone(),
                            val: cur_arr,
                        });
                        this.emit(MirInst::StoreIndex {
                            target: tmp_slot.clone(),
                            index: idx,
                            val: updated_elem,
                            proved_in_bounds: safe,
                        });
                        let updated_arr = this.fresh_val(MirType::Any);
                        if let Some(at) = arr_ast {
                            this.val_ast_types.insert(updated_arr, at);
                        }
                        this.emit(MirInst::LoadLocal {
                            dst: updated_arr,
                            name: tmp_slot,
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        Some((updated_arr, ret))
                    }),
                )
            }
            _ => {
                let cur = self.lower_expr(place, None)?;
                let (_, ret) = apply(self, cur)?;
                Some(ret)
            }
        }
    }

    /// Pre-evaluates all index subexpressions along a mutable place (`a.b.c`, `xs[i]`,
    /// `inst.memories[0].data`) left-to-right BEFORE any `inout` move-out load so Step 2 -> Step 4
    /// executes unconditionally with zero intervening user expression evaluation.
    pub(crate) fn is_mir_mutable_place(place: &Expr) -> bool {
        match &place.kind {
            ExprKind::Ident(_) => true,
            ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
                Self::is_mir_mutable_place(target)
            }
            _ => false,
        }
    }

    pub(crate) fn pre_eval_mir_place(&mut self, place: &Expr) -> Option<SavedMirPlace> {
        match &place.kind {
            ExprKind::Ident(n) => Some(SavedMirPlace::Ident {
                name: n.clone(),
                id: place.id,
            }),
            ExprKind::Field { target, field } => {
                let inner = self.pre_eval_mir_place(target)?;
                Some(SavedMirPlace::Field {
                    target: Box::new(inner),
                    field: field.clone(),
                })
            }
            ExprKind::Index { target, index } => {
                let inner = self.pre_eval_mir_place(target)?;
                let idx_val = self.lower_expr(index, None)?;
                let safe = self
                    .hints
                    .proved_safe_indices
                    .contains_for(place.id, Some(&self.fn_name));
                Some(SavedMirPlace::Index {
                    target: Box::new(inner),
                    idx_val,
                    safe,
                })
            }
            _ => None,
        }
    }

    /// Loads the leaf value of `saved` (using pre-evaluated indices) and, when `record_move_out`
    /// is true and the leaf is a `FieldLoad`/`LoadIndex`, records the ordered ancestor container
    /// `MirVal`s above the leaf's parent into `self.inout_move_out_loads` for zero-CoW `taut_rc_take_slot`.
    pub(crate) fn load_saved_mir_place_for_inout(
        &mut self,
        saved: &SavedMirPlace,
        record_move_out: bool,
    ) -> Option<MirVal> {
        fn walk(
            this: &mut FnLowerer<'_>,
            place: &SavedMirPlace,
            ancestors: &mut Vec<MirVal>,
            is_leaf: bool,
            record_move_out: bool,
        ) -> Option<MirVal> {
            match place {
                SavedMirPlace::Ident { name, id } => {
                    let slot = this.resolve_slot(name);
                    this.non_movable.insert(slot);
                    let v = this.record_load(name, *id);
                    if !is_leaf {
                        ancestors.push(v);
                    }
                    Some(v)
                }
                SavedMirPlace::Field { target, field } => {
                    let cur_obj = walk(this, target, ancestors, false, false)?;
                    let rname = this.resolve_val_record_name(cur_obj);
                    let fty = rname
                        .as_ref()
                        .and_then(|rn| {
                            this.record_field_types
                                .get(&(rn.clone(), field.clone()))
                                .copied()
                        })
                        .unwrap_or(MirType::Any);
                    let cur_f = this.fresh_val(fty);
                    if let Some(f_ast) = rname.as_ref().and_then(|rn| {
                        this.record_field_ast_types
                            .get(&(rn.clone(), field.clone()))
                            .cloned()
                    }) {
                        this.record_val_ast_type(cur_f, f_ast);
                    }
                    this.emit(MirInst::FieldLoad {
                        dst: cur_f,
                        target: cur_obj,
                        field: field.clone(),
                        ty: fty,
                    });
                    if is_leaf {
                        if record_move_out {
                            let anc = ancestors[..ancestors.len().saturating_sub(1)].to_vec();
                            this.inout_move_out_loads.insert(cur_f, anc);
                        }
                    } else {
                        ancestors.push(cur_f);
                    }
                    Some(cur_f)
                }
                SavedMirPlace::Index {
                    target,
                    idx_val,
                    safe,
                } => {
                    let cur_arr = walk(this, target, ancestors, false, false)?;
                    let cur_elem = this.fresh_val(MirType::Any);
                    if let Some(et) = this
                        .val_ast_types
                        .get(&cur_arr)
                        .cloned()
                        .and_then(|a| this.resolve_seq_elem_ast(&a))
                    {
                        this.record_val_ast_type(cur_elem, et);
                    }
                    this.emit(MirInst::LoadIndex {
                        dst: cur_elem,
                        target: cur_arr,
                        index: *idx_val,
                        proved_in_bounds: *safe,
                    });
                    if is_leaf {
                        if record_move_out {
                            let anc = ancestors[..ancestors.len().saturating_sub(1)].to_vec();
                            this.inout_move_out_loads.insert(cur_elem, anc);
                        }
                    } else {
                        ancestors.push(cur_elem);
                    }
                    Some(cur_elem)
                }
            }
        }
        let mut ancestors = Vec::new();
        walk(self, saved, &mut ancestors, true, record_move_out)
    }

    /// Writes `new_val` back to the LIVE root of `saved` (using pre-evaluated indices) WITHOUT
    /// emitting a redundant leaf `FieldLoad`/`LoadIndex` (critical when Step 2 moved out the leaf).
    pub(crate) fn store_saved_mir_place(
        &mut self,
        saved: &SavedMirPlace,
        new_val: MirVal,
    ) -> Option<()> {
        match saved {
            SavedMirPlace::Ident { name, .. } => {
                let slot = self.resolve_slot(name);
                self.non_movable.insert(slot.clone());
                if let Some(rn) = self.val_records.get(&new_val).cloned() {
                    self.local_records.insert(slot.clone(), rn);
                }
                if let Some(at) = self.val_ast_types.get(&new_val).cloned() {
                    self.local_ast_types.insert(slot.clone(), at);
                }
                self.emit(MirInst::StoreLocal {
                    name: slot,
                    val: new_val,
                });
                Some(())
            }
            SavedMirPlace::Index {
                target,
                idx_val,
                safe,
            } if matches!(**target, SavedMirPlace::Ident { .. }) => {
                let SavedMirPlace::Ident { name, .. } = target.as_ref() else {
                    unreachable!();
                };
                let slot = self.resolve_slot(name);
                self.non_movable.insert(slot.clone());
                self.emit(MirInst::StoreIndex {
                    target: slot,
                    index: *idx_val,
                    val: new_val,
                    proved_in_bounds: *safe,
                });
                Some(())
            }
            SavedMirPlace::Field { target, field } => {
                let field_owned = field.clone();
                self.update_saved_mir_place(
                    target,
                    Box::new(move |this, cur_obj| {
                        let rname = this.resolve_val_record_name(cur_obj);
                        let updated_obj = this.fresh_val(MirType::Any);
                        if let Some(at) = this.val_ast_types.get(&cur_obj).cloned() {
                            this.val_ast_types.insert(updated_obj, at);
                        }
                        if let Some(rn) = rname {
                            this.val_records.insert(updated_obj, rn);
                        }
                        this.emit(MirInst::FieldStore {
                            dst: updated_obj,
                            target: cur_obj,
                            field: field_owned,
                            val: new_val,
                        });
                        Some(updated_obj)
                    }),
                )
            }
            SavedMirPlace::Index {
                target,
                idx_val,
                safe,
            } => {
                let iv = *idx_val;
                let is_safe = *safe;
                self.update_saved_mir_place(
                    target,
                    Box::new(move |this, cur_arr| {
                        let arr_ast = this.val_ast_types.get(&cur_arr).cloned();
                        let tmp_slot = this.alloc_local_slot("__mir_rmw_idx", MirType::Any);
                        if let Some(at) = arr_ast.clone() {
                            this.local_ast_types.insert(tmp_slot.clone(), at);
                        }
                        this.emit(MirInst::StoreLocal {
                            name: tmp_slot.clone(),
                            val: cur_arr,
                        });
                        this.emit(MirInst::StoreIndex {
                            target: tmp_slot.clone(),
                            index: iv,
                            val: new_val,
                            proved_in_bounds: is_safe,
                        });
                        let updated_arr = this.fresh_val(MirType::Any);
                        if let Some(at) = arr_ast {
                            this.val_ast_types.insert(updated_arr, at);
                        }
                        this.emit(MirInst::LoadLocal {
                            dst: updated_arr,
                            name: tmp_slot.clone(),
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        this.emit(MirInst::DropLocal { name: tmp_slot });
                        Some(updated_arr)
                    }),
                )
            }
        }
    }

    fn update_saved_mir_place<'b>(
        &mut self,
        place: &SavedMirPlace,
        apply: Box<dyn FnOnce(&mut Self, MirVal) -> Option<MirVal> + 'b>,
    ) -> Option<()> {
        match place {
            SavedMirPlace::Ident { name, id } => {
                let cur = self.record_load(name, *id);
                let updated = apply(self, cur)?;
                let slot = self.resolve_slot(name);
                self.non_movable.insert(slot.clone());
                if let Some(rn) = self.val_records.get(&updated).cloned() {
                    self.local_records.insert(slot.clone(), rn);
                }
                self.emit(MirInst::StoreLocal {
                    name: slot,
                    val: updated,
                });
                Some(())
            }
            SavedMirPlace::Field { target, field } => {
                let field_owned = field.clone();
                self.update_saved_mir_place(
                    target,
                    Box::new(move |this, cur_obj| {
                        let rname = this.resolve_val_record_name(cur_obj);
                        let fty = rname
                            .as_ref()
                            .and_then(|rn| {
                                this.record_field_types
                                    .get(&(rn.clone(), field_owned.clone()))
                                    .copied()
                            })
                            .unwrap_or(MirType::Any);
                        let cur_f = this.fresh_val(fty);
                        if let Some(f_ast) = rname.as_ref().and_then(|rn| {
                            this.record_field_ast_types
                                .get(&(rn.clone(), field_owned.clone()))
                                .cloned()
                        }) {
                            this.record_val_ast_type(cur_f, f_ast);
                        }
                        this.emit(MirInst::FieldLoad {
                            dst: cur_f,
                            target: cur_obj,
                            field: field_owned.clone(),
                            ty: fty,
                        });
                        let updated_f = apply(this, cur_f)?;
                        let updated_obj = this.fresh_val(MirType::Any);
                        if let Some(at) = this.val_ast_types.get(&cur_obj).cloned() {
                            this.val_ast_types.insert(updated_obj, at);
                        }
                        if let Some(rn) = rname {
                            this.val_records.insert(updated_obj, rn);
                        }
                        this.emit(MirInst::FieldStore {
                            dst: updated_obj,
                            target: cur_obj,
                            field: field_owned,
                            val: updated_f,
                        });
                        Some(updated_obj)
                    }),
                )
            }
            SavedMirPlace::Index {
                target,
                idx_val,
                safe,
            } => {
                let iv = *idx_val;
                let is_safe = *safe;
                self.update_saved_mir_place(
                    target,
                    Box::new(move |this, cur_arr| {
                        let cur_elem = this.fresh_val(MirType::Any);
                        let arr_ast = this.val_ast_types.get(&cur_arr).cloned();
                        if let Some(et) = arr_ast
                            .as_ref()
                            .and_then(|a| this.resolve_seq_elem_ast(a))
                        {
                            this.record_val_ast_type(cur_elem, et);
                        }
                        this.emit(MirInst::LoadIndex {
                            dst: cur_elem,
                            target: cur_arr,
                            index: iv,
                            proved_in_bounds: is_safe,
                        });
                        let updated_elem = apply(this, cur_elem)?;
                        let tmp_slot = this.alloc_local_slot("__mir_rmw_idx", MirType::Any);
                        if let Some(at) = arr_ast.clone() {
                            this.local_ast_types.insert(tmp_slot.clone(), at);
                        }
                        this.emit(MirInst::StoreLocal {
                            name: tmp_slot.clone(),
                            val: cur_arr,
                        });
                        this.emit(MirInst::StoreIndex {
                            target: tmp_slot.clone(),
                            index: iv,
                            val: updated_elem,
                            proved_in_bounds: is_safe,
                        });
                        let updated_arr = this.fresh_val(MirType::Any);
                        if let Some(at) = arr_ast {
                            this.val_ast_types.insert(updated_arr, at);
                        }
                        this.emit(MirInst::LoadLocal {
                            dst: updated_arr,
                            name: tmp_slot.clone(),
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        this.emit(MirInst::DropLocal { name: tmp_slot });
                        Some(updated_arr)
                    }),
                )
            }
        }
    }

    pub(crate) fn run_defer_blocks(&mut self, items: Vec<(BTreeMap<String, String>, Block)>) {
        if items.is_empty() || self.cur_terminated {
            return;
        }
        let saved_vars = self.var_map.clone();
        for (vmap, blk) in items {
            if self.cur_terminated {
                break;
            }
            self.var_map = vmap;
            let _ = self.lower_block(&blk);
        }
        self.var_map = saved_vars;
    }

    pub(crate) fn collect_defers_from_depth(&self, min_depth: usize) -> Vec<(BTreeMap<String, String>, Block)> {
        let mut out = Vec::new();
        for scope in self.defer_scopes.iter().skip(min_depth).rev() {
            for item in scope.iter().rev() {
                out.push(item.clone());
            }
        }
        out
    }

    pub(crate) fn slot_may_need_drop(&self, slot: &str) -> bool {
        if self.async_frame_vars.contains(slot) {
            return false;
        }
        let ty = self.local_types.get(slot).copied().unwrap_or(MirType::Any);
        matches!(ty, MirType::Any | MirType::Text)
    }

    pub(crate) fn emit_drop_locals_slice(&mut self, slots: &[String]) {
        if self.cur_terminated {
            return;
        }
        for sl in slots.iter().rev() {
            if self.slot_may_need_drop(sl) {
                self.emit(MirInst::DropLocal { name: sl.clone() });
            }
        }
    }

    pub(crate) fn emit_drop_locals_from_depth(&mut self, min_depth: usize) {
        if self.cur_terminated {
            return;
        }
        let mut to_drop = Vec::new();
        for scope in self.local_scopes.iter().skip(min_depth).rev() {
            for sl in scope.iter().rev() {
                if self.slot_may_need_drop(sl) {
                    to_drop.push(sl.clone());
                }
            }
        }
        for sl in to_drop {
            self.emit(MirInst::DropLocal { name: sl });
        }
    }

    pub(crate) fn lower_block(&mut self, blk: &Block) -> Option<MirVal> {
        let saved_vars = self.var_map.clone();
        let saved_exp = self.pending_expected_ast.take();
        self.defer_scopes.push(Vec::new());
        self.local_scopes.push(Vec::new());
        for stmt in &blk.stmts {
            if self.cur_terminated {
                break;
            }
            match stmt {
                Stmt::Let { name, ty, value, span, .. } => {
                    self.cur_span = *span;
                    if let ExprKind::Lambda { params, body, .. } = &value.kind {
                        if name != "_" {
                            // Capture in-scope local slots by value (MVS) so pure local lambdas
                            // (`let f = |x| x + k; f(5)`) lower cleanly to SSA MIR without `Unsupported`.
                            let mut captured = BTreeMap::new();
                            let pnames: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                            let mut needed_slots = BTreeSet::new();
                            let mut inner_map = self.var_map.clone();
                            for pn in &pnames {
                                inner_map.remove(pn);
                            }
                            collect_bound_slots_in_expr(&inner_map, body, &mut needed_slots);
                            let mut orig_by_slot: BTreeMap<String, String> = BTreeMap::new();
                            for (orig, sl) in &inner_map {
                                if needed_slots.contains(sl) {
                                    orig_by_slot.insert(sl.clone(), orig.clone());
                                }
                            }
                            for (sl, orig) in orig_by_slot {
                                let cv = self.record_load(&orig, NodeId::DUMMY);
                                captured.insert(orig, cv);
                                self.non_movable.insert(sl);
                            }
                            self.local_lambdas.insert(name.clone(), (pnames, (**body).clone(), captured));
                            continue;
                        }
                    }
                    let prev_exp = self.pending_expected_ast.take();
                    if let Some(t) = ty {
                        self.pending_expected_ast = Some(self.resolve_self_ty(t));
                    }
                    let res = self.lower_expr(value, Some(name.as_str()));
                    self.pending_expected_ast = prev_exp;
                    let Some(mut v) = res else {
                        // Early `return` inside `let` RHS terminated control flow!
                        break;
                    };
                    if name != "_" {
                        self.local_lambdas.remove(name);
                        let resolved_ty = ty.as_ref().map(|t| self.resolve_self_ty(t));
                        let mty = resolved_ty
                            .as_ref()
                            .map(|t| resolve_mir_type(t, self.aliases))
                            .filter(|&t| t != MirType::Any)
                            .unwrap_or_else(|| self.val_ty(v));
                        if let Some(spec) = mty.int_spec() {
                            v = self.maybe_normalize_int(v, spec);
                        }
                        let slot = self.alloc_local_slot(name, mty);
                        let rec_name = resolved_ty
                            .as_ref()
                            .and_then(|t| resolve_record_name_ty(t, self.aliases, self.known_records))
                            .or_else(|| self.val_records.get(&v).cloned());
                        if let Some(rn) = rec_name {
                            self.local_records.insert(slot.clone(), rn);
                        }
                        if let Some(at) = resolved_ty.or_else(|| self.val_ast_types.get(&v).cloned()) {
                            self.local_ast_types.insert(slot.clone(), at);
                        }
                        self.emit(MirInst::StoreLocal { name: slot, val: v });
                    }
                }
                Stmt::LetTuple { names, ty, value, span, .. } => {
                    let prev_exp = self.pending_expected_ast.take();
                    if let Some(t) = ty {
                        self.pending_expected_ast = Some(self.resolve_self_ty(t));
                    }
                    let res = self.lower_expr(value, None);
                    self.pending_expected_ast = prev_exp;
                    let Some(v) = res else {
                        break;
                    };
                    let tuple_ast_ty = ty
                        .as_ref()
                        .map(|t| self.resolve_self_ty(t))
                        .or_else(|| self.val_ast_types.get(&v).cloned());
                    let elem_ast_tys: Option<Vec<TypeExpr>> = match tuple_ast_ty {
                        Some(TypeExpr::Tuple(ts, _)) => Some(ts),
                        _ => None,
                    };
                    for (idx, n) in names.iter().enumerate() {
                        if n != "_" {
                            let elem_ast = elem_ast_tys.as_ref().and_then(|ts| ts.get(idx)).cloned();
                            let elem_mty = elem_ast
                                .as_ref()
                                .map(|t| resolve_mir_type(t, self.aliases))
                                .unwrap_or(MirType::Any);
                            let elem = self.fresh_val(elem_mty);
                            self.val_lines.insert(elem, span.line as u32);
                            self.emit(MirInst::TupleLoad {
                                dst: elem,
                                target: v,
                                index: idx,
                                ty: elem_mty,
                            });
                            let slot = self.alloc_local_slot(n, elem_mty);
                            if let Some(at) = elem_ast {
                                if let Some(rn) = resolve_record_name_ty(&at, self.aliases, self.known_records) {
                                    self.local_records.insert(slot.clone(), rn);
                                }
                                self.val_ast_types.insert(elem, at.clone());
                                self.local_ast_types.insert(slot.clone(), at);
                            }
                            self.emit(MirInst::StoreLocal { name: slot, val: elem });
                        }
                    }
                }
                Stmt::LetRecord { ty, fields, value, span, .. } => {
                    if !self.lower_let_record_stmt(ty, fields, value, *span) {
                        break;
                    }
                }
                Stmt::Assign { id: stmt_id, target, op, value, span: assign_span } => {
                    self.cur_span = *assign_span;
                    match &target.kind {
                        ExprKind::Ident(n) => {
                            // Evaluate RHS BEFORE loading LHS for compound assignment (`x += rhs`),
                            // matching Cranelift JIT and LLVM AOT evaluation order!
                            let Some(rhs) = self.lower_expr(value, None) else {
                                break;
                            };
                            if !self.var_map.contains_key(n)
                                && let Some(sg) = self.static_globals.get(n).cloned()
                            {
                                let slot_int_spec = sg.ty.int_spec();
                                let mut store_val = if *op != AssignOp::Set {
                                    let lhs = self.fresh_val(sg.ty);
                                    self.emit(MirInst::Call {
                                        dst: lhs,
                                        callee: format!("__mir_static_load::{}", sg.name),
                                        args: Vec::new(),
                                        ty: sg.ty,
                                    });
                                    let is_u64 = sg.ty.is_u64();
                                    let ty = if matches!(*op, AssignOp::ShlSet | AssignOp::ShrSet) {
                                        sg.ty
                                    } else {
                                        self.val_ty(lhs).unify(self.val_ty(rhs))
                                    };
                                    self.emit_assign_binop(
                                        *op,
                                        lhs,
                                        rhs,
                                        ty,
                                        is_u64,
                                        *stmt_id,
                                        *assign_span,
                                    )
                                } else {
                                    rhs
                                };
                                if let Some(spec) = slot_int_spec {
                                    store_val = self.maybe_normalize_int(store_val, spec);
                                }
                                let unit_d = self.fresh_val(MirType::Unit);
                                self.emit(MirInst::Call {
                                    dst: unit_d,
                                    callee: format!("__mir_static_store::{}", sg.name),
                                    args: vec![store_val],
                                    ty: MirType::Unit,
                                });
                                continue;
                            }
                            let slot = self.resolve_slot(n);
                            let slot_ty = self.local_types.get(&slot).copied().unwrap_or(MirType::Any);
                            let slot_int_spec = slot_ty.int_spec();
                            let mut store_val = if *op != AssignOp::Set {
                                let lhs = self.record_load(n, target.id);
                                let is_u64 = slot_ty.is_u64();
                                let ty = if matches!(*op, AssignOp::ShlSet | AssignOp::ShrSet) {
                                    slot_ty
                                } else {
                                    self.val_ty(lhs).unify(self.val_ty(rhs))
                                };
                                self.emit_assign_binop(*op, lhs, rhs, ty, is_u64, *stmt_id, *assign_span)
                            } else {
                                rhs
                            };
                            if let Some(spec) = slot_int_spec {
                                store_val = self.maybe_normalize_int(store_val, spec);
                            }
                            if let Some(rn) = self.val_records.get(&store_val).cloned() {
                                self.local_records.insert(slot.clone(), rn);
                            }
                            self.emit(MirInst::StoreLocal { name: slot, val: store_val });
                        }
                        ExprKind::Field { target: obj, field } => {
                            if let ExprKind::Ident(n) = &obj.kind {
                                let Some(rhs) = self.lower_expr(value, None) else {
                                    break;
                                };
                                let slot = self.resolve_slot(n);
                                self.non_movable.insert(slot.clone());
                                if let Some(bfl) = self.resolve_slot_bitfield(&slot).cloned() {
                                    let cur_obj = self.record_load(n, obj.id);
                                    if let Some(updated) = self.lower_bitfield_field_update(
                                        cur_obj, &bfl, field, *op, rhs, *stmt_id, *assign_span,
                                    ) {
                                        self.emit(MirInst::StoreLocal { name: slot, val: updated });
                                    }
                                    continue;
                                }
                                let rname = self.local_records.get(&slot).cloned();
                                let field_ty = rname
                                    .as_ref()
                                    .and_then(|rn| {
                                        self.record_field_types
                                            .get(&(rn.clone(), field.clone()))
                                            .copied()
                                    })
                                    .unwrap_or(MirType::Any);
                                let field_int_spec = field_ty.int_spec();
                                let cur_obj = self.record_load(n, obj.id);
                                let mut new_fv = if *op != AssignOp::Set {
                                    let old_f = self.fresh_val(field_ty);
                                    self.emit(MirInst::FieldLoad {
                                        dst: old_f,
                                        target: cur_obj,
                                        field: field.clone(),
                                        ty: field_ty,
                                    });
                                    let is_u64 = field_ty.is_u64();
                                    let ty = if matches!(*op, AssignOp::ShlSet | AssignOp::ShrSet) {
                                        field_ty
                                    } else {
                                        self.val_ty(old_f).unify(self.val_ty(rhs))
                                    };
                                    self.emit_assign_binop(*op, old_f, rhs, ty, is_u64, *stmt_id, *assign_span)
                                } else {
                                    rhs
                                };
                                if let Some(spec) = field_int_spec {
                                    new_fv = self.maybe_normalize_int(new_fv, spec);
                                }
                                let updated = self.fresh_val(MirType::Any);
                                if let Some(rn) = rname {
                                    self.val_records.insert(updated, rn);
                                }
                                self.emit(MirInst::FieldStore {
                                    dst: updated,
                                    target: cur_obj,
                                    field: field.clone(),
                                    val: new_fv,
                                });
                                self.emit(MirInst::StoreLocal { name: slot, val: updated });
                            } else {
                                let field_owned = field.clone();
                                let op_val = *op;
                                let assign_node_id = *stmt_id;
                                let val_clone = value.clone();
                                if self
                                    .lower_place_update_mir(obj, Box::new(move |this, cur_obj| {
                                        let rhs = this.lower_expr(&val_clone, None)?;
                                        let rname = this.resolve_val_record_name(cur_obj);
                                        let field_ty = rname
                                            .as_ref()
                                            .and_then(|rn| {
                                                this.record_field_types
                                                    .get(&(rn.clone(), field_owned.clone()))
                                                    .copied()
                                            })
                                            .unwrap_or(MirType::Any);
                                        let field_int_spec = field_ty.int_spec();
                                        let mut new_fv = if op_val != AssignOp::Set {
                                            let old_f = this.fresh_val(field_ty);
                                            if let Some(f_ast) = rname.as_ref().and_then(|rn| {
                                                this.record_field_ast_types
                                                    .get(&(rn.clone(), field_owned.clone()))
                                                    .cloned()
                                            }) {
                                                this.record_val_ast_type(old_f, f_ast);
                                            }
                                            this.emit(MirInst::FieldLoad {
                                                dst: old_f,
                                                target: cur_obj,
                                                field: field_owned.clone(),
                                                ty: field_ty,
                                            });
                                            let is_u64 = field_ty.is_u64();
                                            let ty = if matches!(op_val, AssignOp::ShlSet | AssignOp::ShrSet) {
                                                field_ty
                                            } else {
                                                this.val_ty(old_f).unify(this.val_ty(rhs))
                                            };
                                            this.emit_assign_binop(op_val, old_f, rhs, ty, is_u64, assign_node_id, this.cur_span)
                                        } else {
                                            rhs
                                        };
                                        if let Some(spec) = field_int_spec {
                                            new_fv = this.maybe_normalize_int(new_fv, spec);
                                        }
                                        let updated = this.fresh_val(MirType::Any);
                                        if let Some(rn) = rname {
                                            this.val_records.insert(updated, rn);
                                        }
                                        this.emit(MirInst::FieldStore {
                                            dst: updated,
                                            target: cur_obj,
                                            field: field_owned,
                                            val: new_fv,
                                        });
                                        Some((updated, None))
                                    }))
                                    .is_none()
                                {
                                    break;
                                }
                            }
                        }
                        ExprKind::Index { target: arr, index } => {
                            if let ExprKind::Ident(s) = &arr.kind {
                                if *op == AssignOp::Set {
                                    let Some(v) = self.lower_expr(value, None) else {
                                        break;
                                    };
                                    let Some(idx) = self.lower_expr(index, None) else {
                                        break;
                                    };
                                    let aname = self.resolve_slot(s);
                                    let safe = self
                                        .hints
                                        .proved_safe_indices
                                        .contains_for(target.id, Some(&self.fn_name));
                                    self.emit(MirInst::StoreIndex {
                                        target: aname,
                                        index: idx,
                                        val: v,
                                        proved_in_bounds: safe,
                                    });
                                } else {
                                    let Some(rhs) = self.lower_expr(value, None) else {
                                        break;
                                    };
                                    let Some(idx) = self.lower_expr(index, None) else {
                                        break;
                                    };
                                    let aname = self.resolve_slot(s);
                                    let cur_arr = self.record_load(s, arr.id);
                                    let safe = self
                                        .hints
                                        .proved_safe_indices
                                        .contains_for(target.id, Some(&self.fn_name));
                                    let old_v = self.fresh_val(MirType::Any);
                                    if let Some(et) = self
                                        .val_ast_types
                                        .get(&cur_arr)
                                        .cloned()
                                        .and_then(|a| self.resolve_seq_elem_ast(&a))
                                    {
                                        self.record_val_ast_type(old_v, et);
                                    }
                                    self.emit(MirInst::LoadIndex {
                                        dst: old_v,
                                        target: cur_arr,
                                        index: idx,
                                        proved_in_bounds: safe,
                                    });
                                    let is_u64 = self.val_ty(old_v).is_u64();
                                    let ty = if matches!(*op, AssignOp::ShlSet | AssignOp::ShrSet) {
                                        self.val_ty(old_v)
                                    } else {
                                        self.val_ty(old_v).unify(self.val_ty(rhs))
                                    };
                                    let d = self.emit_assign_binop(*op, old_v, rhs, ty, is_u64, *stmt_id, *assign_span);
                                    self.emit(MirInst::StoreIndex {
                                        target: aname,
                                        index: idx,
                                        val: d,
                                        proved_in_bounds: safe,
                                    });
                                }
                            } else {
                                // Pre-evaluate outer place indices, `index`, and `value` BEFORE
                                // moving out `arr` via `inout_move_out_loads` (`taut_rc_take_slot`)
                                // so expressions like `s.vals[s.vals.len() - 1] = v` read `s.vals`
                                // intact and unique nested writes execute with ZERO CoW copies!
                                let Some(saved) = self.pre_eval_mir_place(arr) else {
                                    break;
                                };
                                let Some(idx) = self.lower_expr(index, None) else {
                                    break;
                                };
                                let Some(rhs) = self.lower_expr(value, None) else {
                                    break;
                                };
                                let Some(cur_arr) = self.load_saved_mir_place_for_inout(&saved, true)
                                else {
                                    break;
                                };
                                let safe = self
                                    .hints
                                    .proved_safe_indices
                                    .contains_for(target.id, Some(&self.fn_name));
                                let arr_ast = self.val_ast_types.get(&cur_arr).cloned();
                                let new_v = if *op != AssignOp::Set {
                                    let old_v = self.fresh_val(MirType::Any);
                                    if let Some(et) = arr_ast
                                        .as_ref()
                                        .and_then(|a| self.resolve_seq_elem_ast(a))
                                    {
                                        self.record_val_ast_type(old_v, et);
                                    }
                                    self.emit(MirInst::LoadIndex {
                                        dst: old_v,
                                        target: cur_arr,
                                        index: idx,
                                        proved_in_bounds: safe,
                                    });
                                    let is_u64 = self.val_ty(old_v).is_u64();
                                    let ty = if matches!(*op, AssignOp::ShlSet | AssignOp::ShrSet) {
                                        self.val_ty(old_v)
                                    } else {
                                        self.val_ty(old_v).unify(self.val_ty(rhs))
                                    };
                                    self.emit_assign_binop(*op, old_v, rhs, ty, is_u64, *stmt_id, self.cur_span)
                                } else {
                                    rhs
                                };
                                let tmp_slot = self.alloc_local_slot("__mir_rmw_arr", MirType::Any);
                                if let Some(at) = arr_ast.clone() {
                                    self.local_ast_types.insert(tmp_slot.clone(), at);
                                }
                                self.emit(MirInst::StoreLocal {
                                    name: tmp_slot.clone(),
                                    val: cur_arr,
                                });
                                self.emit(MirInst::StoreIndex {
                                    target: tmp_slot.clone(),
                                    index: idx,
                                    val: new_v,
                                    proved_in_bounds: safe,
                                });
                                let updated = self.fresh_val(MirType::Any);
                                if let Some(at) = arr_ast {
                                    self.val_ast_types.insert(updated, at);
                                }
                                self.emit(MirInst::LoadLocal {
                                    dst: updated,
                                    name: tmp_slot.clone(),
                                    ty: MirType::Any,
                                    is_last_use_move: false,
                                    node_id: NodeId::DUMMY,
                                });
                                self.emit(MirInst::DropLocal { name: tmp_slot });
                                if self.store_saved_mir_place(&saved, updated).is_none() {
                                    break;
                                }
                            }
                        }
                        _ => {
                            let _ = self.lower_expr(value, None);
                            if !self.cur_terminated {
                                let _ = self.lower_expr(target, None);
                                let u = self.fresh_val(MirType::Any);
                                self.emit(MirInst::Unsupported {
                                    dst: u,
                                    reason: "non-local assignment target not lowered in MIR Milestone 1".into(),
                                });
                            }
                        }
                    }
                }
                Stmt::Return { value, .. } => {
                    let prev_exp = self.pending_expected_ast.take();
                    self.pending_expected_ast = self.cur_fn_ret_ast.clone();
                    let rv = match value {
                        Some(e) => match self.lower_expr(e, None) {
                            Some(v) => Some(v),
                            None => {
                                self.pending_expected_ast = prev_exp;
                                // `e` itself already executed an inner `return`!
                                break;
                            }
                        },
                        None => None,
                    };
                    self.pending_expected_ast = prev_exp;
                    let defers = self.collect_defers_from_depth(0);
                    self.run_defer_blocks(defers);
                    self.emit_drop_locals_from_depth(0);
                    self.set_term(MirTerminator::Return(rv));
                    break;
                }
                Stmt::Expr { expr, .. } => {
                    if self.lower_expr(expr, None).is_none() {
                        break;
                    }
                }
                Stmt::Assert { cond, proof, span } => {
                    if proof.is_some() || matches!(cond.kind, ExprKind::Block(_)) {
                        // Statically-verified proof blocks (`assert P by { ... }` / `assert { ...; P }`)
                        // are 0-byte erased at runtime, matching `Stmt::Ghost`.
                        continue;
                    }
                    let Some(cv) = self.lower_expr(cond, None) else {
                        break;
                    };
                    let u = self.fresh_val(MirType::Unit);
                    self.val_lines.insert(u, span.line as u32);
                    self.emit(MirInst::Call {
                        dst: u,
                        callee: "__mir_assert".into(),
                        args: vec![cv],
                        ty: MirType::Unit,
                    });
                }
                Stmt::While { label, cond, invariants, decreases, body, .. } => {
                    for frame in &self.loop_stack {
                        if let Some(pidx) = frame.loop_info_idx {
                            self.loops[pidx].has_nested_loop = true;
                        }
                    }
                    let hdr = self.new_block("while_hdr");
                    let bdy = self.new_block("while_body");
                    let exit = self.new_block("while_exit");
                    self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });

                    let entry_var_map = self.var_map.clone();
                    let loop_info_idx = self.loops.len();
                    self.loops.push(MirLoopInfo {
                        hdr_bb: hdr,
                        body_bb: Some(bdy),
                        exit_bb: Some(exit),
                        cond_blocks: BTreeSet::new(),
                        loop_blocks: BTreeSet::new(),
                        entry_var_map,
                        has_break: false,
                        has_continue: false,
                        has_nested_loop: false,
                        cond_has_side_effect_or_exit: false,
                        invariants: invariants.clone(),
                        decreases: decreases.as_deref().cloned(),
                    });

                    self.switch_to(hdr);
                    let slots_before_cond = self.used_slots.clone();
                    let blocks_before_cond = self.blocks.len();
                    let cond_res = self.lower_expr(cond, None);
                    let blocks_after_cond = self.blocks.len();
                    let mut cond_blocks = BTreeSet::new();
                    cond_blocks.insert(hdr);
                    for bi in blocks_before_cond..blocks_after_cond {
                        cond_blocks.insert(BlockId(bi as u32));
                    }
                    if let Some(cv) = cond_res {
                        self.set_term(MirTerminator::Branch {
                            cond: cv,
                            then_bb: bdy,
                            then_args: Vec::new(),
                            else_bb: exit,
                            else_args: Vec::new(),
                        });
                    } else {
                        self.loops[loop_info_idx].cond_has_side_effect_or_exit = true;
                    }
                    let mut cond_impure = cond_res.is_none();
                    for &cb in &cond_blocks {
                        let bb = &self.blocks[cb.0 as usize];
                        if bb.insts.iter().any(|inst| match inst {
                            // Fresh local slots allocated inside `cond` (e.g. `{ let j = i; j > 0 }`
                            // or `match i { v => v > 0 }`) are pure bindings; only stores to slots
                            // existing prior to `cond` (or unresolved external names) mutate outer state.
                            MirInst::StoreLocal { name, .. } => {
                                slots_before_cond.contains(name) || !self.used_slots.contains(name)
                            }
                            MirInst::StoreIndex { .. }
                            | MirInst::Call { .. }
                            | MirInst::AllocRecord { .. }
                            | MirInst::Unsupported { .. } => true,
                            _ => false,
                        }) {
                            cond_impure = true;
                        }
                        match &bb.term {
                            MirTerminator::Return(_) | MirTerminator::Unreachable => {
                                cond_impure = true;
                            }
                            MirTerminator::Jump { target, .. } => {
                                if !cond_blocks.contains(target) && *target != bdy && *target != exit {
                                    cond_impure = true;
                                }
                            }
                            MirTerminator::Branch { then_bb, else_bb, .. } => {
                                if (!cond_blocks.contains(then_bb) && *then_bb != bdy && *then_bb != exit)
                                    || (!cond_blocks.contains(else_bb) && *else_bb != bdy && *else_bb != exit)
                                {
                                    cond_impure = true;
                                }
                            }
                        }
                    }
                    self.loops[loop_info_idx].cond_has_side_effect_or_exit = cond_impure;
                    self.loops[loop_info_idx].cond_blocks = cond_blocks.clone();

                    self.switch_to(bdy);
                    let blocks_before_body = self.blocks.len();
                    self.loop_stack.push(LoopFrame {
                        label: label.clone(),
                        hdr_bb: hdr,
                        exit_bb: exit,
                        loop_info_idx: Some(loop_info_idx),
                        result_slot: None,
                        defer_depth: self.defer_scopes.len(),
                        local_depth: self.local_scopes.len(),
                    });
                    let _ = self.lower_block(body);
                    self.loop_stack.pop();
                    if !self.cur_terminated {
                        self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });
                    }
                    let blocks_after_body = self.blocks.len();
                    let loop_blocks = &mut self.loops[loop_info_idx].loop_blocks;
                    loop_blocks.extend(cond_blocks);
                    loop_blocks.insert(bdy);
                    for bi in blocks_before_body..blocks_after_body {
                        loop_blocks.insert(BlockId(bi as u32));
                    }
                    self.switch_to(exit);
                }
                Stmt::For { label, binding, iter, step: step_expr, invariants, decreases, body, .. } => {
                    self.has_try_or_closure_or_loop_break = true;
                    for frame in &self.loop_stack {
                        if let Some(pidx) = frame.loop_info_idx {
                            self.loops[pidx].has_nested_loop = true;
                        }
                    }
                    let is_range = matches!(&iter.kind, ExprKind::Range { .. });
                    let mut iter_elem_ast: Option<TypeExpr> = None;
                    let mut range_idx_ty = MirType::Int;
                    let (idx_slot, end_slot, step_slot, iter_slot) = if let ExprKind::Range { start, end } = &iter.kind {
                        let Some(sv) = self.lower_expr(start, None) else { break; };
                        let Some(ev) = self.lower_expr(end, None) else { break; };
                        let unified_rty = self.unify_merge_vals_ty(&[sv, ev]);
                        if unified_rty.is_int_like() {
                            range_idx_ty = unified_rty;
                        }
                        let sslot = if let Some(se) = step_expr {
                            let Some(stv) = self.lower_expr(se, None) else { break; };
                            let sl = self.alloc_local_slot("__for_step", range_idx_ty);
                            self.emit(MirInst::StoreLocal { name: sl.clone(), val: stv });
                            Some(sl)
                        } else {
                            None
                        };
                        let islot = self.alloc_local_slot("__for_idx", range_idx_ty);
                        if let Some(at) = self.val_ast_types.get(&sv).cloned() {
                            iter_elem_ast = Some(at.clone());
                            self.local_ast_types.insert(islot.clone(), at);
                        }
                        self.emit(MirInst::StoreLocal { name: islot.clone(), val: sv });
                        let eslot = self.alloc_local_slot("__for_end", range_idx_ty);
                        self.emit(MirInst::StoreLocal { name: eslot.clone(), val: ev });
                        (islot, eslot, sslot, None)
                    } else {
                        let Some(iv) = self.lower_expr(iter, None) else { break; };
                        let lslot = self.alloc_local_slot("__for_iter", MirType::Any);
                        if let Some(at) = self.val_ast_types.get(&iv).cloned() {
                            iter_elem_ast = self.resolve_seq_elem_ast(&at);
                            self.local_ast_types.insert(lslot.clone(), at);
                        }
                        self.emit(MirInst::StoreLocal { name: lslot.clone(), val: iv });
                        let lv = self.fresh_val(MirType::Int);
                        self.emit(MirInst::Call {
                            dst: lv,
                            callee: "len".into(),
                            args: vec![iv],
                            ty: MirType::Int,
                        });
                        let zero = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                        let islot = self.alloc_local_slot("__for_idx", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: islot.clone(), val: zero });
                        let eslot = self.alloc_local_slot("__for_end", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: eslot.clone(), val: lv });
                        (islot, eslot, None, Some(lslot))
                    };

                    let hdr = self.new_block("for_hdr");
                    let bdy = self.new_block("for_body");
                    let step = self.new_block("for_step");
                    let exit = self.new_block("for_exit");
                    self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });

                    let mut entry_var_map = self.var_map.clone();
                    if is_range {
                        if let ForBinding::Ident(var) = binding {
                            if var != "_" {
                                entry_var_map.insert(var.clone(), idx_slot.clone());
                            }
                        }
                    }
                    let mut cond_blocks = BTreeSet::new();
                    cond_blocks.insert(hdr);
                    let loop_info_idx = self.loops.len();
                    self.loops.push(MirLoopInfo {
                        hdr_bb: hdr,
                        body_bb: Some(bdy),
                        exit_bb: Some(exit),
                        cond_blocks,
                        loop_blocks: BTreeSet::new(),
                        entry_var_map,
                        has_break: false,
                        has_continue: false,
                        has_nested_loop: false,
                        cond_has_side_effect_or_exit: false,
                        invariants: invariants.clone(),
                        decreases: decreases.as_deref().cloned(),
                    });

                    self.switch_to(hdr);
                    let cur_i = self.fresh_val(range_idx_ty);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_i,
                        name: idx_slot.clone(),
                        ty: range_idx_ty,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let cur_end = self.fresh_val(range_idx_ty);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_end,
                        name: end_slot,
                        ty: range_idx_ty,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let cond = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::BinOp {
                        dst: cond,
                        op: if range_idx_ty.is_u64() { "ULt" } else { "Lt" }.into(),
                        lhs: cur_i,
                        rhs: cur_end,
                        ty: MirType::Bool,
                        proved_no_overflow: true,
                        proved_nonzero_div: false,
                    });
                    self.set_term(MirTerminator::Branch {
                        cond,
                        then_bb: bdy,
                        then_args: Vec::new(),
                        else_bb: exit,
                        else_args: Vec::new(),
                    });

                    self.switch_to(bdy);
                    let blocks_before_body = self.blocks.len();
                    let for_saved = self.var_map.clone();
                    let cur_i_body = self.fresh_val(range_idx_ty);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_i_body,
                        name: idx_slot.clone(),
                        ty: range_idx_ty,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let item_v = if is_range {
                        if let Some(et) = iter_elem_ast.clone() {
                            self.record_val_ast_type(cur_i_body, et);
                        }
                        cur_i_body
                    } else {
                        let list_v = self.fresh_val(MirType::Any);
                        self.emit(MirInst::LoadLocal {
                            dst: list_v,
                            name: iter_slot.unwrap(),
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        let elem_v = self.fresh_val(MirType::Any);
                        if let Some(et) = iter_elem_ast.clone() {
                            self.record_val_ast_type(elem_v, et);
                        }
                        self.emit(MirInst::LoadIndex {
                            dst: elem_v,
                            target: list_v,
                            index: cur_i_body,
                            proved_in_bounds: true,
                        });
                        elem_v
                    };
                    match binding {
                        ForBinding::Ident(var) => {
                            if var != "_" {
                                let ty = if is_range {
                                    range_idx_ty
                                } else {
                                    iter_elem_ast
                                        .as_ref()
                                        .map(|t| resolve_mir_type(t, self.aliases))
                                        .unwrap_or(MirType::Any)
                                };
                                let slot = self.alloc_local_slot(var, ty);
                                if let Some(rn) = self.val_records.get(&item_v).cloned() {
                                    self.local_records.insert(slot.clone(), rn);
                                }
                                if let Some(at) = self.val_ast_types.get(&item_v).cloned() {
                                    self.local_ast_types.insert(slot.clone(), at);
                                }
                                self.emit(MirInst::StoreLocal { name: slot, val: item_v });
                            }
                        }
                        ForBinding::Tuple(vars) => {
                            let tuple_elems = match iter_elem_ast.map(|t| self.resolve_alias_ast(&t)) {
                                Some(TypeExpr::Tuple(ts, _)) => Some(ts),
                                _ => None,
                            };
                            for (ti, v) in vars.iter().enumerate() {
                                if v != "_" {
                                    let elem_ast = tuple_elems.as_ref().and_then(|ts| ts.get(ti)).cloned();
                                    let elem_mty = elem_ast
                                        .as_ref()
                                        .map(|t| resolve_mir_type(t, self.aliases))
                                        .unwrap_or(MirType::Any);
                                    let te = self.fresh_val(elem_mty);
                                    if let Some(at) = elem_ast.clone() {
                                        self.record_val_ast_type(te, at);
                                    }
                                    self.emit(MirInst::TupleLoad {
                                        dst: te,
                                        target: item_v,
                                        index: ti,
                                        ty: elem_mty,
                                    });
                                    let slot = self.alloc_local_slot(v, elem_mty);
                                    if let Some(rn) = self.val_records.get(&te).cloned() {
                                        self.local_records.insert(slot.clone(), rn);
                                    }
                                    if let Some(at) = self.val_ast_types.get(&te).cloned() {
                                        self.local_ast_types.insert(slot.clone(), at);
                                    }
                                    self.emit(MirInst::StoreLocal { name: slot, val: te });
                                }
                            }
                        }
                    }
                    self.loop_stack.push(LoopFrame {
                        label: label.clone(),
                        hdr_bb: step,
                        exit_bb: exit,
                        loop_info_idx: Some(loop_info_idx),
                        result_slot: None,
                        defer_depth: self.defer_scopes.len(),
                        local_depth: self.local_scopes.len(),
                    });
                    let _ = self.lower_block(body);
                    self.loop_stack.pop();
                    self.var_map = for_saved;
                    if !self.cur_terminated {
                        self.set_term(MirTerminator::Jump { target: step, args: Vec::new() });
                    }
                    let blocks_after_body = self.blocks.len();

                    self.switch_to(step);
                    let prev_i = self.fresh_val(range_idx_ty);
                    self.emit(MirInst::LoadLocal {
                        dst: prev_i,
                        name: idx_slot.clone(),
                        ty: range_idx_ty,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let (inc_v, no_ovf) = if let Some(ref sslot) = step_slot {
                        let sv = self.fresh_val(range_idx_ty);
                        self.emit(MirInst::LoadLocal {
                            dst: sv,
                            name: sslot.clone(),
                            ty: range_idx_ty,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        (sv, false)
                    } else {
                        let one = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: one, val: 1 });
                        (one, true)
                    };
                    let next_i = self.fresh_val(range_idx_ty);
                    self.emit(MirInst::BinOp {
                        dst: next_i,
                        op: "Add".into(),
                        lhs: prev_i,
                        rhs: inc_v,
                        ty: range_idx_ty,
                        // Sound when step==1: loop body only executes after `prev_i < cur_end`, so `prev_i < i64::MAX`.
                        proved_no_overflow: no_ovf,
                        proved_nonzero_div: false,
                    });
                    self.emit(MirInst::StoreLocal { name: idx_slot, val: next_i });
                    self.set_term(MirTerminator::Jump { target: hdr, args: Vec::new() });

                    let loop_blocks = &mut self.loops[loop_info_idx].loop_blocks;
                    loop_blocks.insert(hdr);
                    loop_blocks.insert(bdy);
                    loop_blocks.insert(step);
                    for bi in blocks_before_body..blocks_after_body {
                        loop_blocks.insert(BlockId(bi as u32));
                    }
                    self.switch_to(exit);
                }
                Stmt::Break { label, value, .. } => {
                    self.has_try_or_closure_or_loop_break = true;
                    let target = if let Some(lbl) = label {
                        self.loop_stack.iter().rev().find(|f| f.label.as_deref() == Some(lbl.as_str())).cloned()
                    } else {
                        self.loop_stack.last().cloned()
                    };
                    if let Some(frame) = target {
                        if let Some(vexpr) = value {
                            if let Some(v) = self.lower_expr(vexpr, None) {
                                if let Some(ref rslot) = frame.result_slot {
                                    self.emit(MirInst::StoreLocal { name: rslot.clone(), val: v });
                                }
                            } else {
                                break;
                            }
                        }
                        if let Some(idx) = frame.loop_info_idx {
                            self.loops[idx].has_break = true;
                        }
                        let defers = self.collect_defers_from_depth(frame.defer_depth);
                        self.run_defer_blocks(defers);
                        self.emit_drop_locals_from_depth(frame.local_depth);
                        self.set_term(MirTerminator::Jump {
                            target: frame.exit_bb,
                            args: Vec::new(),
                        });
                    } else {
                        let u = self.fresh_val(MirType::Any);
                        self.emit(MirInst::Unsupported {
                            dst: u,
                            reason: "`break` outside loop".into(),
                        });
                    }
                }
                Stmt::Continue { label, .. } => {
                    self.has_try_or_closure_or_loop_break = true;
                    let target = if let Some(lbl) = label {
                        self.loop_stack.iter().rev().find(|f| f.label.as_deref() == Some(lbl.as_str())).cloned()
                    } else {
                        self.loop_stack.last().cloned()
                    };
                    if let Some(frame) = target {
                        if let Some(idx) = frame.loop_info_idx {
                            self.loops[idx].has_continue = true;
                        }
                        let defers = self.collect_defers_from_depth(frame.defer_depth);
                        self.run_defer_blocks(defers);
                        self.emit_drop_locals_from_depth(frame.local_depth);
                        self.set_term(MirTerminator::Jump {
                            target: frame.hdr_bb,
                            args: Vec::new(),
                        });
                    } else {
                        let u = self.fresh_val(MirType::Any);
                        self.emit(MirInst::Unsupported {
                            dst: u,
                            reason: "`continue` outside loop".into(),
                        });
                    }
                }
                Stmt::Phase { target, body, .. } => {
                    self.non_movable.insert(self.resolve_slot(target));
                    let _ = self.record_load(target, NodeId::DUMMY);
                    let _ = self.lower_block(body);
                }
                Stmt::Defer { body, .. } => {
                    collect_bound_slots_in_block(&self.var_map, body, &mut self.non_movable);
                    if let Some(scope) = self.defer_scopes.last_mut() {
                        scope.push((self.var_map.clone(), body.clone()));
                    }
                }
                Stmt::Ghost { .. } => {}
            }
        }
        let res = if self.cur_terminated {
            None
        } else {
            self.pending_expected_ast = saved_exp;
            let r = match &blk.tail {
                Some(t) => self.lower_expr(t, None),
                None => Some(self.emit_unit()),
            };
            self.pending_expected_ast = None;
            r
        };
        let mut scope_defers = self.defer_scopes.pop().unwrap_or_default();
        let scope_locals = self.local_scopes.pop().unwrap_or_default();
        if !self.cur_terminated {
            if !scope_defers.is_empty() {
                scope_defers.reverse();
                self.run_defer_blocks(scope_defers);
            }
            self.emit_drop_locals_slice(&scope_locals);
        }
        self.var_map = saved_vars;
        res
    }

}
