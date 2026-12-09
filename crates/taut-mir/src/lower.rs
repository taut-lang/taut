use super::*;

#[derive(Debug, Clone)]
pub(crate) struct LoopFrame {
    pub(crate) label: Option<String>,
    pub(crate) hdr_bb: BlockId,
    pub(crate) exit_bb: BlockId,
    pub(crate) loop_info_idx: Option<usize>,
    pub(crate) result_slot: Option<String>,
    pub(crate) defer_depth: usize,
}

#[derive(Debug, Clone)]
pub(crate) enum MirConst {
    Int(i64),
    Bool(bool),
    Float(f64),
    Text(String),
}

pub(crate) struct FnLowerer<'a> {
    pub(crate) hints: &'a MirProofHints,
    pub(crate) aliases: &'a BTreeMap<String, TypeExpr>,
    pub(crate) refined_aliases: &'a BTreeSet<String>,
    pub(crate) known_records: &'a BTreeSet<String>,
    pub(crate) record_field_types: &'a BTreeMap<(String, String), MirType>,
    pub(crate) record_field_int_specs: &'a BTreeMap<(String, String), (u8, bool)>,
    pub(crate) fn_ret_types: &'a BTreeMap<String, MirType>,
    pub(crate) fn_ret_int_specs: &'a BTreeMap<String, (u8, bool)>,
    pub(crate) fn_ret_records: &'a BTreeMap<String, String>,
    pub(crate) fn_overloads: &'a BTreeMap<String, Vec<(String, Vec<MirType>, Option<MirType>)>>,
    pub(crate) fn_variadic: &'a BTreeMap<String, (usize, MirType)>,
    pub(crate) const_values: &'a BTreeMap<String, MirConst>,
    pub(crate) const_exprs: &'a BTreeMap<String, Expr>,
    /// Maps unqualified variant name (e.g. `Takeover`, `TermNone`, `Ok`) or qualified
    /// `Enum.Variant` to `(enum_name, arity)`.
    pub(crate) enum_variants: &'a BTreeMap<String, (String, usize)>,
    /// Set of known enum / static collection type names (e.g. `Map`, `Set`, `LeaseEvent`).
    pub(crate) known_type_names: &'a BTreeSet<String>,
    /// Set of method names known to mutate `inout self` (both stdlib collections and user impls).
    pub(crate) inout_self_methods: &'a BTreeSet<String>,
    /// Map of function name -> indices of `inout` parameters for free-function `inout` writebacks.
    pub(crate) fn_inout_params: &'a BTreeMap<String, Vec<usize>>,
    /// `From[Src] for Dst`: `(dst_ty_name, src_ty_name) -> mir_fn_name`.
    pub(crate) from_impls: &'a BTreeMap<(String, String), String>,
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
    pub(crate) val_int_specs: BTreeMap<MirVal, (u8, bool)>,
    pub(crate) val_is_int_lit: BTreeSet<MirVal>,
    pub(crate) val_records: BTreeMap<MirVal, String>,
    pub(crate) val_ast_types: BTreeMap<MirVal, TypeExpr>,
    pub(crate) local_types: BTreeMap<String, MirType>,
    pub(crate) local_int_specs: BTreeMap<String, (u8, bool)>,
    pub(crate) local_records: BTreeMap<String, String>,
    pub(crate) local_ast_types: BTreeMap<String, TypeExpr>,
    pub(crate) var_map: BTreeMap<String, String>,
    pub(crate) used_slots: BTreeSet<String>,
    pub(crate) stack_promoted: BTreeSet<String>,
    /// Variables conservatively excluded from Last-Use Move.
    pub(crate) non_movable: BTreeSet<String>,
    pub(crate) call_inout_writebacks: BTreeMap<MirVal, Vec<(usize, String)>>,
    pub(crate) has_try_or_closure_or_loop_break: bool,
    pub(crate) seen_load_nodes: BTreeMap<NodeId, usize>,
}

impl<'a> FnLowerer<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        fn_name: &str,
        hints: &'a MirProofHints,
        aliases: &'a BTreeMap<String, TypeExpr>,
        refined_aliases: &'a BTreeSet<String>,
        known_records: &'a BTreeSet<String>,
        record_field_types: &'a BTreeMap<(String, String), MirType>,
        record_field_int_specs: &'a BTreeMap<(String, String), (u8, bool)>,
        fn_ret_types: &'a BTreeMap<String, MirType>,
        fn_ret_int_specs: &'a BTreeMap<String, (u8, bool)>,
        fn_ret_records: &'a BTreeMap<String, String>,
        fn_overloads: &'a BTreeMap<String, Vec<(String, Vec<MirType>, Option<MirType>)>>,
    fn_variadic: &'a BTreeMap<String, (usize, MirType)>,
        const_values: &'a BTreeMap<String, MirConst>,
    const_exprs: &'a BTreeMap<String, Expr>,
        enum_variants: &'a BTreeMap<String, (String, usize)>,
        known_type_names: &'a BTreeSet<String>,
        inout_self_methods: &'a BTreeSet<String>,
        fn_inout_params: &'a BTreeMap<String, Vec<usize>>,
        from_impls: &'a BTreeMap<(String, String), String>,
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
            refined_aliases,
            known_records,
            record_field_types,
            record_field_int_specs,
            fn_ret_types,
            fn_ret_int_specs,
            fn_ret_records,
            fn_overloads,
            fn_variadic,
            const_values,
            const_exprs,
            enum_variants,
            known_type_names,
            inout_self_methods,
            fn_inout_params,
            from_impls,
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
            val_int_specs: BTreeMap::new(),
            val_is_int_lit: BTreeSet::new(),
            val_records: BTreeMap::new(),
            val_ast_types: BTreeMap::new(),
            local_types: BTreeMap::new(),
            local_int_specs: BTreeMap::new(),
            local_records: BTreeMap::new(),
            local_ast_types: BTreeMap::new(),
            var_map: BTreeMap::new(),
            used_slots: BTreeSet::new(),
            stack_promoted,
            non_movable: BTreeSet::new(),
            call_inout_writebacks: BTreeMap::new(),
            has_try_or_closure_or_loop_break: false,
            seen_load_nodes: BTreeMap::new(),
        }
    }

    pub(crate) fn maybe_normalize_int(&mut self, v: MirVal, spec: (u8, bool)) -> MirVal {
        if spec.0 < 64 && self.val_ty(v) == MirType::Int {
            let norm = self.fresh_val(MirType::Int);
            self.emit(MirInst::CastInt {
                dst: norm,
                operand: v,
                bits: spec.0,
                signed: spec.1,
            });
            self.val_int_specs.insert(norm, spec);
            norm
        } else {
            v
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
        if let Some(&spec) = self.local_int_specs.get(&slot) {
            self.val_int_specs.insert(d, spec);
        }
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
            MirType::Float => Some("Float".into()),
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
                        let rname = this.val_records.get(&cur_obj).cloned();
                        let fty = rname
                            .as_ref()
                            .and_then(|rn| {
                                this.record_field_types
                                    .get(&(rn.clone(), field_owned.clone()))
                                    .copied()
                            })
                            .unwrap_or(MirType::Any);
                        let cur_f = this.fresh_val(fty);
                        this.emit(MirInst::FieldLoad {
                            dst: cur_f,
                            target: cur_obj,
                            field: field_owned.clone(),
                            ty: fty,
                        });
                        let (updated_f, ret) = apply(this, cur_f)?;
                        let updated_obj = this.fresh_val(MirType::Any);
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
                        this.emit(MirInst::LoadIndex {
                            dst: cur_elem,
                            target: cur_arr,
                            index: idx,
                            proved_in_bounds: safe,
                        });
                        let (updated_elem, ret) = apply(this, cur_elem)?;
                        let tmp_slot = this.alloc_local_slot("__mir_rmw_idx", MirType::Any);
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

    pub(crate) fn lower_block(&mut self, blk: &Block) -> Option<MirVal> {
        let saved_vars = self.var_map.clone();
        let saved_exp = self.pending_expected_ast.take();
        self.defer_scopes.push(Vec::new());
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
                        let explicit_int_spec = resolved_ty
                            .as_ref()
                            .and_then(|t| resolve_int_cast_spec(t, self.aliases, self.refined_aliases));
                        if let Some(spec) = explicit_int_spec {
                            v = self.maybe_normalize_int(v, spec);
                        }
                        let slot = self.alloc_local_slot(name, mty);
                        if let Some(spec) = explicit_int_spec.or_else(|| self.val_int_specs.get(&v).copied()) {
                            self.local_int_specs.insert(slot.clone(), spec);
                        }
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
                                if let Some(spec) = resolve_int_cast_spec(&at, self.aliases, self.refined_aliases) {
                                    self.local_int_specs.insert(slot.clone(), spec);
                                }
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
                Stmt::Assign { id: stmt_id, target, op, value, span: assign_span } => {
                    self.cur_span = *assign_span;
                    match &target.kind {
                        ExprKind::Ident(n) => {
                            // Evaluate RHS BEFORE loading LHS for compound assignment (`x += rhs`),
                            // matching Cranelift JIT and LLVM AOT evaluation order!
                            let Some(rhs) = self.lower_expr(value, None) else {
                                break;
                            };
                            let slot = self.resolve_slot(n);
                            let slot_int_spec = self.local_int_specs.get(&slot).copied();
                            let mut store_val = if *op != AssignOp::Set {
                                let lhs = self.record_load(n, target.id);
                                let is_u64 = slot_int_spec == Some((64, false));
                                let bop = assign_op_mir_name(*op, is_u64);
                                let ty = self.val_ty(lhs).unify(self.val_ty(rhs));
                                let d = self.fresh_val(ty);
                                let nsw = self
                                    .hints
                                    .proved_no_overflow
                                    .contains_for(*stmt_id, Some(&self.fn_name));
                                self.val_lines.insert(d, assign_span.line as u32);
                                self.val_spans.insert(d, *assign_span);
                                self.emit(MirInst::BinOp {
                                    dst: d,
                                    op: bop.to_string(),
                                    lhs,
                                    rhs,
                                    ty,
                                    proved_no_overflow: nsw,
                                });
                                d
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
                                let rname = self.local_records.get(&slot).cloned();
                                let field_ty = rname
                                    .as_ref()
                                    .and_then(|rn| {
                                        self.record_field_types
                                            .get(&(rn.clone(), field.clone()))
                                            .copied()
                                    })
                                    .unwrap_or(MirType::Any);
                                let field_int_spec = rname.as_ref().and_then(|rn| {
                                    self.record_field_int_specs
                                        .get(&(rn.clone(), field.clone()))
                                        .copied()
                                });
                                let cur_obj = self.record_load(n, obj.id);
                                let mut new_fv = if *op != AssignOp::Set {
                                    let old_f = self.fresh_val(field_ty);
                                    self.emit(MirInst::FieldLoad {
                                        dst: old_f,
                                        target: cur_obj,
                                        field: field.clone(),
                                        ty: field_ty,
                                    });
                                    let is_u64 = field_int_spec == Some((64, false));
                                    let bop = assign_op_mir_name(*op, is_u64);
                                    let ty = self.val_ty(old_f).unify(self.val_ty(rhs));
                                    let d = self.fresh_val(ty);
                                    let nsw = self
                                        .hints
                                        .proved_no_overflow
                                        .contains_for(*stmt_id, Some(&self.fn_name));
                                    self.val_lines.insert(d, assign_span.line as u32);
                                    self.emit(MirInst::BinOp {
                                        dst: d,
                                        op: bop.to_string(),
                                        lhs: old_f,
                                        rhs,
                                        ty,
                                        proved_no_overflow: nsw,
                                    });
                                    d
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
                                        let rname = this.val_records.get(&cur_obj).cloned();
                                        let field_ty = rname
                                            .as_ref()
                                            .and_then(|rn| {
                                                this.record_field_types
                                                    .get(&(rn.clone(), field_owned.clone()))
                                                    .copied()
                                            })
                                            .unwrap_or(MirType::Any);
                                        let field_int_spec = rname.as_ref().and_then(|rn| {
                                            this.record_field_int_specs
                                                .get(&(rn.clone(), field_owned.clone()))
                                                .copied()
                                        });
                                        let mut new_fv = if op_val != AssignOp::Set {
                                            let old_f = this.fresh_val(field_ty);
                                            this.emit(MirInst::FieldLoad {
                                                dst: old_f,
                                                target: cur_obj,
                                                field: field_owned.clone(),
                                                ty: field_ty,
                                            });
                                            let bop = assign_op_name(op_val);
                                            let ty = this.val_ty(old_f).unify(this.val_ty(rhs));
                                            let d = this.fresh_val(ty);
                                            let nsw = this
                                                .hints
                                                .proved_no_overflow
                                                .contains_for(assign_node_id, Some(&this.fn_name));
                                            this.emit(MirInst::BinOp {
                                                dst: d,
                                                op: bop.to_string(),
                                                lhs: old_f,
                                                rhs,
                                                ty,
                                                proved_no_overflow: nsw,
                                            });
                                            d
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
                                    self.emit(MirInst::LoadIndex {
                                        dst: old_v,
                                        target: cur_arr,
                                        index: idx,
                                        proved_in_bounds: safe,
                                    });
                                    let bop = assign_op_name(*op);
                                    let ty = self.val_ty(old_v).unify(self.val_ty(rhs));
                                    let d = self.fresh_val(ty);
                                    let nsw = self
                                        .hints
                                        .proved_no_overflow
                                        .contains_for(*stmt_id, Some(&self.fn_name));
                                    self.val_lines.insert(d, assign_span.line as u32);
                                    self.emit(MirInst::BinOp {
                                        dst: d,
                                        op: bop.to_string(),
                                        lhs: old_v,
                                        rhs,
                                        ty,
                                        proved_no_overflow: nsw,
                                    });
                                    self.emit(MirInst::StoreIndex {
                                        target: aname,
                                        index: idx,
                                        val: d,
                                        proved_in_bounds: safe,
                                    });
                                }
                            } else {
                                let idx_clone = (**index).clone();
                                let val_clone = value.clone();
                                let op_val = *op;
                                let assign_node_id = *stmt_id;
                                let target_node_id = target.id;
                                if self
                                    .lower_place_update_mir(arr, Box::new(move |this, cur_arr| {
                                        let idx = this.lower_expr(&idx_clone, None)?;
                                        let rhs = this.lower_expr(&val_clone, None)?;
                                        let safe = this
                                            .hints
                                            .proved_safe_indices
                                            .contains_for(target_node_id, Some(&this.fn_name));
                                        let new_v = if op_val != AssignOp::Set {
                                            let old_v = this.fresh_val(MirType::Any);
                                            this.emit(MirInst::LoadIndex {
                                                dst: old_v,
                                                target: cur_arr,
                                                index: idx,
                                                proved_in_bounds: safe,
                                            });
                                            let bop = assign_op_name(op_val);
                                            let ty = this.val_ty(old_v).unify(this.val_ty(rhs));
                                            let d = this.fresh_val(ty);
                                            let nsw = this
                                                .hints
                                                .proved_no_overflow
                                                .contains_for(assign_node_id, Some(&this.fn_name));
                                            this.emit(MirInst::BinOp {
                                                dst: d,
                                                op: bop.to_string(),
                                                lhs: old_v,
                                                rhs,
                                                ty,
                                                proved_no_overflow: nsw,
                                            });
                                            d
                                        } else {
                                            rhs
                                        };
                                        let tmp_slot = this.alloc_local_slot("__mir_rmw_arr", MirType::Any);
                                        this.emit(MirInst::StoreLocal {
                                            name: tmp_slot.clone(),
                                            val: cur_arr,
                                        });
                                        this.emit(MirInst::StoreIndex {
                                            target: tmp_slot.clone(),
                                            index: idx,
                                            val: new_v,
                                            proved_in_bounds: safe,
                                        });
                                        let updated = this.fresh_val(MirType::Any);
                                        this.emit(MirInst::LoadLocal {
                                            dst: updated,
                                            name: tmp_slot,
                                            ty: MirType::Any,
                                            is_last_use_move: false,
                                            node_id: NodeId::DUMMY,
                                        });
                                        Some((updated, None))
                                    }))
                                    .is_none()
                                {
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
                    let (idx_slot, end_slot, step_slot, iter_slot) = if let ExprKind::Range { start, end } = &iter.kind {
                        let Some(sv) = self.lower_expr(start, None) else { break; };
                        let Some(ev) = self.lower_expr(end, None) else { break; };
                        let sslot = if let Some(se) = step_expr {
                            let Some(stv) = self.lower_expr(se, None) else { break; };
                            let sl = self.alloc_local_slot("__for_step", MirType::Int);
                            self.emit(MirInst::StoreLocal { name: sl.clone(), val: stv });
                            Some(sl)
                        } else {
                            None
                        };
                        let islot = self.alloc_local_slot("__for_idx", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: islot.clone(), val: sv });
                        let eslot = self.alloc_local_slot("__for_end", MirType::Int);
                        self.emit(MirInst::StoreLocal { name: eslot.clone(), val: ev });
                        (islot, eslot, sslot, None)
                    } else {
                        let Some(iv) = self.lower_expr(iter, None) else { break; };
                        let lslot = self.alloc_local_slot("__for_iter", MirType::Any);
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
                    let cur_i = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_i,
                        name: idx_slot.clone(),
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let cur_end = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_end,
                        name: end_slot,
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let cond = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::BinOp {
                        dst: cond,
                        op: "Lt".into(),
                        lhs: cur_i,
                        rhs: cur_end,
                        ty: MirType::Bool,
                        proved_no_overflow: true,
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
                    let cur_i_body = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: cur_i_body,
                        name: idx_slot.clone(),
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let item_v = if is_range {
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
                                let ty = if is_range { MirType::Int } else { MirType::Any };
                                let slot = self.alloc_local_slot(var, ty);
                                self.emit(MirInst::StoreLocal { name: slot, val: item_v });
                            }
                        }
                        ForBinding::Tuple(vars) => {
                            for (ti, v) in vars.iter().enumerate() {
                                if v != "_" {
                                    let te = self.fresh_val(MirType::Any);
                                    self.emit(MirInst::TupleLoad {
                                        dst: te,
                                        target: item_v,
                                        index: ti,
                                        ty: MirType::Any,
                                    });
                                    let slot = self.alloc_local_slot(v, MirType::Any);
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
                    });
                    let _ = self.lower_block(body);
                    self.loop_stack.pop();
                    self.var_map = for_saved;
                    if !self.cur_terminated {
                        self.set_term(MirTerminator::Jump { target: step, args: Vec::new() });
                    }
                    let blocks_after_body = self.blocks.len();

                    self.switch_to(step);
                    let prev_i = self.fresh_val(MirType::Int);
                    self.emit(MirInst::LoadLocal {
                        dst: prev_i,
                        name: idx_slot.clone(),
                        ty: MirType::Int,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    let (inc_v, no_ovf) = if let Some(ref sslot) = step_slot {
                        let sv = self.fresh_val(MirType::Int);
                        self.emit(MirInst::LoadLocal {
                            dst: sv,
                            name: sslot.clone(),
                            ty: MirType::Int,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        (sv, false)
                    } else {
                        let one = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: one, val: 1 });
                        (one, true)
                    };
                    let next_i = self.fresh_val(MirType::Int);
                    self.emit(MirInst::BinOp {
                        dst: next_i,
                        op: "Add".into(),
                        lhs: prev_i,
                        rhs: inc_v,
                        ty: MirType::Int,
                        // Sound when step==1: loop body only executes after `prev_i < cur_end`, so `prev_i < i64::MAX`.
                        proved_no_overflow: no_ovf,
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
                Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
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
        if !self.cur_terminated && !scope_defers.is_empty() {
            scope_defers.reverse();
            self.run_defer_blocks(scope_defers);
        }
        self.var_map = saved_vars;
        res
    }

    /// Lowers an expression to `Some(MirVal)` if normal control flow continues,
    /// or `None` if evaluating the expression unconditionally terminated (e.g. `return`).
    pub(crate) fn lower_expr(&mut self, expr: &Expr, bind_name: Option<&str>) -> Option<MirVal> {
        if self.cur_terminated {
            return None;
        }
        let prev_span = self.cur_span;
        if expr.span.line > 0 {
            self.cur_span = expr.span;
        }
        let res = self.lower_expr_inner(expr, bind_name);
        if let Some(v) = res {
            if expr.span.line > 0 {
                self.val_spans.entry(v).or_insert(expr.span);
            }
            if expr.id.is_valid() {
                if let Some(prov) = self.node_provenance.get(&expr.id) {
                    if let Some(orig) = prov.desugar_origin {
                        self.val_origins.entry(v).or_insert(orig);
                    }
                }
            }
        }
        self.cur_span = prev_span;
        res
    }

    fn lower_expr_inner(&mut self, expr: &Expr, bind_name: Option<&str>) -> Option<MirVal> {
        match &expr.kind {
            ExprKind::Int(n) => {
                let d = self.fresh_val(MirType::Int);
                self.val_is_int_lit.insert(d);
                self.emit(MirInst::ConstInt { dst: d, val: *n });
                Some(d)
            }
            ExprKind::Float(x) => {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::ConstFloat { dst: d, val: *x });
                Some(d)
            }
            ExprKind::Bool(b) => {
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::ConstBool { dst: d, val: *b });
                Some(d)
            }
            ExprKind::Str(s) => {
                let d = self.fresh_val(MirType::Text);
                self.emit(MirInst::ConstText { dst: d, val: s.clone() });
                Some(d)
            }
            ExprKind::Ident(name) => {
                // 1. Local variable / parameter takes lexical precedence
                if self.var_map.contains_key(name) {
                    return Some(self.record_load(name, expr.id));
                }
                // 2. Top-level scalar `const`
                if let Some(cv) = self.const_values.get(name) {
                    return Some(match cv {
                        MirConst::Int(n) => {
                            let d = self.fresh_val(MirType::Int);
                            self.val_is_int_lit.insert(d);
                            self.emit(MirInst::ConstInt { dst: d, val: *n });
                            d
                        }
                        MirConst::Bool(b) => {
                            let d = self.fresh_val(MirType::Bool);
                            self.emit(MirInst::ConstBool { dst: d, val: *b });
                            d
                        }
                        MirConst::Float(x) => {
                            let d = self.fresh_val(MirType::Float);
                            self.emit(MirInst::ConstFloat { dst: d, val: *x });
                            d
                        }
                        MirConst::Text(s) => {
                            let d = self.fresh_val(MirType::Text);
                            self.emit(MirInst::ConstText { dst: d, val: s.clone() });
                            d
                        }
                    });
                }
                if let Some(cexpr) = self.const_exprs.get(name).cloned() {
                    return self.lower_expr(&cexpr, bind_name);
                }
                // 3. Unit enum variant (`None`, `TermNone`, `Expire`, ...)
                if let Some((enum_name, arity)) = self.enum_variants.get(name) {
                    if *arity == 0 {
                        let d = self.fresh_val(MirType::Any);
                        self.emit(MirInst::AllocEnum {
                            dst: d,
                            enum_name: enum_name.clone(),
                            variant: name.clone(),
                            fields: Vec::new(),
                        });
                        return Some(d);
                    }
                }
                Some(self.record_load(name, expr.id))
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) =>
            {
                // True short-circuit lowering via CFG branching + MLIR block arguments:
                // RHS is evaluated ONLY when LHS does not short-circuit!
                let lv = self.lower_expr(left, None)?;
                let rhs_bb = self.new_block(match op {
                    BinOp::And => "and_rhs",
                    BinOp::Or => "or_rhs",
                    BinOp::Implies => "imp_rhs",
                    _ => "sc_rhs",
                });
                let merge_bb = self.new_block(match op {
                    BinOp::And => "and_merge",
                    BinOp::Or => "or_merge",
                    BinOp::Implies => "imp_merge",
                    _ => "sc_merge",
                });
                let res_param = self.add_block_param(merge_bb, MirType::Bool);
                match op {
                    BinOp::And => {
                        let sc_false = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_false, val: false });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: rhs_bb,
                            then_args: Vec::new(),
                            else_bb: merge_bb,
                            else_args: vec![sc_false],
                        });
                    }
                    BinOp::Or => {
                        let sc_true = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_true, val: true });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: merge_bb,
                            then_args: vec![sc_true],
                            else_bb: rhs_bb,
                            else_args: Vec::new(),
                        });
                    }
                    BinOp::Implies => {
                        let sc_true = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_true, val: true });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: rhs_bb,
                            then_args: Vec::new(),
                            else_bb: merge_bb,
                            else_args: vec![sc_true],
                        });
                    }
                    _ => unreachable!(),
                }
                self.switch_to(rhs_bb);
                if let Some(rv) = self.lower_expr(right, None) {
                    self.set_term(MirTerminator::Jump {
                        target: merge_bb,
                        args: vec![rv],
                    });
                }
                // `merge_bb` is always reachable via the short-circuit edge from the LHS block!
                self.switch_to(merge_bb);
                Some(res_param)
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.lower_expr(left, None)?;
                let r = self.lower_expr(right, None)?;
                let is_cmp = matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                );
                let ty = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        MirType::Bool
                    }
                    BinOp::Concat => MirType::Text,
                    _ => self.val_ty(l).unify(self.val_ty(r)),
                };
                let ls = self.val_int_specs.get(&l).copied();
                let rs = self.val_int_specs.get(&r).copied();
                let eff = match (ls, rs) {
                    (None, Some(k)) if k.0 < 64 && self.val_is_int_lit.contains(&l) => Some(k),
                    (Some((64, true)), Some(k)) if k.0 < 64 && self.val_is_int_lit.contains(&l) => Some(k),
                    (None, Some((64, false))) if self.val_is_int_lit.contains(&l) => Some((64, false)),
                    (Some((64, true)), Some((64, false))) if self.val_is_int_lit.contains(&l) => Some((64, false)),
                    (Some(k), _) => Some(k),
                    (None, k) => k,
                };
                let is_u64 = eff == Some((64, false))
                    && self.val_ty(l) != MirType::Float
                    && self.val_ty(r) != MirType::Float;
                let op_name = binop_mir_name(*op, is_u64);
                let d = self.fresh_val(ty);
                let nsw = self
                    .hints
                    .proved_no_overflow
                    .contains_for(expr.id, Some(&self.fn_name));
                self.val_lines.insert(d, expr.span.line as u32);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: op_name.to_string(),
                    lhs: l,
                    rhs: r,
                    ty,
                    proved_no_overflow: nsw,
                });
                if !is_cmp && ty == MirType::Int {
                    if let Some(spec) = eff {
                        if spec.0 < 64 {
                            return Some(self.maybe_normalize_int(d, spec));
                        }
                        self.val_int_specs.insert(d, spec);
                    }
                }
                Some(d)
            }
            ExprKind::Unary { op, expr: inner } => {
                let ov = self.lower_expr(inner, None)?;
                let ty = match op {
                    UnOp::Not => MirType::Bool,
                    UnOp::Neg | UnOp::BitNot => self.val_ty(ov),
                };
                let d = self.fresh_val(ty);
                self.val_lines.insert(d, expr.span.line as u32);
                if self
                    .hints
                    .proved_no_overflow
                    .contains_for(expr.id, Some(&self.fn_name))
                {
                    self.proved_no_overflow_vals.insert(d);
                }
                self.emit(MirInst::UnaryOp {
                    dst: d,
                    op: format!("{:?}", op),
                    operand: ov,
                    ty,
                });
                if matches!(op, UnOp::Neg | UnOp::BitNot) && ty == MirType::Int {
                    if let Some(&spec) = self.val_int_specs.get(&ov) {
                        if spec.0 < 64 {
                            return Some(self.maybe_normalize_int(d, spec));
                        }
                        self.val_int_specs.insert(d, spec);
                    }
                }
                Some(d)
            }
            ExprKind::Index { target, index } => {
                let t = self.lower_expr(target, None)?;
                if let ExprKind::Range { start, end } = &index.kind {
                    let s = self.lower_expr(start, None)?;
                    let e = self.lower_expr(end, None)?;
                    let d = self.fresh_val(MirType::Any);
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: "__mir_slice".into(),
                        args: vec![t, s, e],
                        ty: MirType::Any,
                    });
                    return Some(d);
                }
                let i = self.lower_expr(index, None)?;
                let d = self.fresh_val(MirType::Any);
                let safe = self
                    .hints
                    .proved_safe_indices
                    .contains_for(expr.id, Some(&self.fn_name));
                self.emit(MirInst::LoadIndex {
                    dst: d,
                    target: t,
                    index: i,
                    proved_in_bounds: safe,
                });
                Some(d)
            }
            ExprKind::Field { target, field } => {
                // Qualified unit enum variant (`LeaseTerminal.TermNone`, `Option.None`, ...)
                if let ExprKind::Ident(ename) = &target.kind {
                    if !self.var_map.contains_key(ename) {
                        let qkey = format!("{}.{}", ename, field);
                        if let Some((enum_name, arity)) = self.enum_variants.get(&qkey) {
                            if *arity == 0 {
                                let d = self.fresh_val(MirType::Any);
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: field.clone(),
                                    fields: Vec::new(),
                                });
                                return Some(d);
                            }
                        }
                    }
                }
                let t = self.lower_expr(target, None)?;
                let rname = self.val_records.get(&t).cloned();
                let fty = rname
                    .as_ref()
                    .and_then(|rn| {
                        self.record_field_types
                            .get(&(rn.clone(), field.clone()))
                            .copied()
                    })
                    .unwrap_or(MirType::Any);
                let d = self.fresh_val(fty);
                if let Some(spec) = rname.as_ref().and_then(|rn| {
                    self.record_field_int_specs
                        .get(&(rn.clone(), field.clone()))
                        .copied()
                }) {
                    self.val_int_specs.insert(d, spec);
                }
                self.emit(MirInst::FieldLoad {
                    dst: d,
                    target: t,
                    field: field.clone(),
                    ty: fty,
                });
                Some(d)
            }
            ExprKind::TupleIndex { target, index } => {
                let t = self.lower_expr(target, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::TupleLoad {
                    dst: d,
                    target: t,
                    index: *index,
                    ty: MirType::Any,
                });
                Some(d)
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let eff_name = if name == "Self" {
                    self.self_type_name.clone().unwrap_or_else(|| name.clone())
                } else {
                    name.clone()
                };
                let mut fvs = Vec::with_capacity(fields.len());
                for (fnm, fex) in fields {
                    let mut fv = self.lower_expr(fex, None)?;
                    if let Some(&spec) = self.record_field_int_specs.get(&(eff_name.clone(), fnm.clone())) {
                        fv = self.maybe_normalize_int(fv, spec);
                    }
                    fvs.push((fnm.clone(), fv));
                }
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, eff_name.clone());
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: eff_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    },
                );
                let stk = bind_name.is_some_and(|bn| self.stack_promoted.contains(bn));
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: eff_name,
                    fields: fvs,
                    stack_promoted: stk,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let eff_name = if name == "Self" {
                    self.self_type_name.clone().unwrap_or_else(|| name.clone())
                } else {
                    name.clone()
                };
                let _bv = self.lower_expr(base, None)?;
                let mut fvs = Vec::with_capacity(fields.len());
                for (fnm, fex) in fields {
                    let mut fv = self.lower_expr(fex, None)?;
                    if let Some(&spec) = self.record_field_int_specs.get(&(eff_name.clone(), fnm.clone())) {
                        fv = self.maybe_normalize_int(fv, spec);
                    }
                    fvs.push((fnm.clone(), fv));
                }
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, eff_name.clone());
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: eff_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    },
                );
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: eff_name,
                    fields: fvs,
                    stack_promoted: false,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::List(elems) => {
                let mut avs = Vec::with_capacity(elems.len());
                for e in elems {
                    avs.push(self.lower_expr(e, None)?);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocList {
                    dst: d,
                    elems: avs,
                });
                Some(d)
            }
            ExprKind::Tuple(elems) => {
                let mut avs = Vec::with_capacity(elems.len());
                for e in elems {
                    avs.push(self.lower_expr(e, None)?);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocTuple {
                    dst: d,
                    elems: avs,
                });
                Some(d)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let v = self.lower_expr(value, None)?;
                if *len <= 64 {
                    let d = self.fresh_val(MirType::Any);
                    self.emit(MirInst::AllocList {
                        dst: d,
                        elems: vec![v; *len],
                    });
                    return Some(d);
                }
                let n = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: n, val: *len as i64 });
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "list_filled".into(),
                    args: vec![n, v],
                    ty: MirType::Any,
                });
                Some(d)
            }
            ExprKind::Call { callee, args } => {
                // 0. Direct call to an immediately-invoked or local pure capture-by-value lambda
                if let ExprKind::Lambda { params, body, .. } = &callee.kind {
                    if params.len() == args.len() {
                        let mut arg_vals = Vec::with_capacity(args.len());
                        for a in args {
                            arg_vals.push(self.lower_expr(&a.value, None)?);
                        }
                        let saved_vars = self.var_map.clone();
                        for (p, av) in params.iter().zip(arg_vals.into_iter()) {
                            let pty = self.val_ty(av);
                            let slot = self.alloc_local_slot(&p.name, pty);
                            if let Some(&spec) = self.val_int_specs.get(&av) {
                                self.local_int_specs.insert(slot.clone(), spec);
                            }
                            if let Some(rn) = self.val_records.get(&av).cloned() {
                                self.local_records.insert(slot.clone(), rn);
                            }
                            if let Some(at) = self.val_ast_types.get(&av).cloned() {
                                self.local_ast_types.insert(slot.clone(), at);
                            }
                            self.emit(MirInst::StoreLocal { name: slot, val: av });
                        }
                        let out = self.lower_expr(body, bind_name);
                        self.var_map = saved_vars;
                        return out;
                    }
                }
                if let ExprKind::Ident(s) = &callee.kind {
                    if let Some((lparams, lbody, captured)) = self.local_lambdas.get(s).cloned() {
                        if lparams.len() == args.len() {
                            let mut arg_vals = Vec::with_capacity(args.len());
                            for a in args {
                                arg_vals.push(self.lower_expr(&a.value, None)?);
                            }
                            let saved_vars = self.var_map.clone();
                            for (cname, cval) in captured {
                                let cty = self.val_ty(cval);
                                let slot = self.alloc_local_slot(&cname, cty);
                                if let Some(&spec) = self.val_int_specs.get(&cval) {
                                    self.local_int_specs.insert(slot.clone(), spec);
                                }
                                if let Some(rn) = self.val_records.get(&cval).cloned() {
                                    self.local_records.insert(slot.clone(), rn);
                                }
                                if let Some(at) = self.val_ast_types.get(&cval).cloned() {
                                    self.local_ast_types.insert(slot.clone(), at);
                                }
                                self.emit(MirInst::StoreLocal { name: slot, val: cval });
                            }
                            for (pname, av) in lparams.into_iter().zip(arg_vals.into_iter()) {
                                let pty = self.val_ty(av);
                                let slot = self.alloc_local_slot(&pname, pty);
                                if let Some(&spec) = self.val_int_specs.get(&av) {
                                    self.local_int_specs.insert(slot.clone(), spec);
                                }
                                if let Some(rn) = self.val_records.get(&av).cloned() {
                                    self.local_records.insert(slot.clone(), rn);
                                }
                                if let Some(at) = self.val_ast_types.get(&av).cloned() {
                                    self.local_ast_types.insert(slot.clone(), at);
                                }
                                self.emit(MirInst::StoreLocal { name: slot, val: av });
                            }
                            let out = self.lower_expr(&lbody, bind_name);
                            self.var_map = saved_vars;
                            return out;
                        }
                    }
                }
                // 1. Direct payload enum constructor (`Ok(x)`, `Err(e)`, `Some(x)`, `Takeover(w)`)
                if let ExprKind::Ident(s) = &callee.kind {
                    if !self.var_map.contains_key(s) && !self.fn_ret_types.contains_key(s) {
                        if let Some((enum_name, arity)) = self.enum_variants.get(s) {
                            if *arity == args.len() {
                                let mut fvs = Vec::with_capacity(args.len());
                                for a in args {
                                    fvs.push(self.lower_expr(&a.value, None)?);
                                }
                                let d = self.fresh_val(MirType::Any);
                                if s == "Err" && fvs.len() == 1 {
                                    if let Some(ety) = self.val_ast_types.get(&fvs[0]).cloned() {
                                        self.val_ast_types.insert(
                                            d,
                                            TypeExpr::Named {
                                                name: "Result".into(),
                                                version: None,
                                                args: vec![
                                                    TypeExpr::Named {
                                                        name: "Any".into(),
                                                        version: None,
                                                        args: Vec::new(),
                                                        span: expr.span,
                                                    },
                                                    ety,
                                                ],
                                                span: expr.span,
                                            },
                                        );
                                    }
                                } else {
                                    self.val_ast_types.insert(
                                        d,
                                        TypeExpr::Named {
                                            name: enum_name.clone(),
                                            version: None,
                                            args: Vec::new(),
                                            span: expr.span,
                                        },
                                    );
                                }
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: s.clone(),
                                    fields: fvs,
                                });
                                return Some(d);
                            }
                        }
                    }
                }
                // 2. Qualified enum constructor OR static type method (`Map.new()`, `Map[K, V].new()`, `Set[Int].from_list(...)`, `LeaseEvent.Takeover(w)`)
                if let ExprKind::Field { target, field } = &callee.kind {
                    let static_ty_name = match &target.kind {
                        ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                            self.self_type_name.clone()
                        }
                        ExprKind::Ident(tn) if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) => Some(tn.clone()),
                        ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                            ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                                self.self_type_name.clone()
                            }
                            ExprKind::Ident(tn) if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) => Some(tn.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = static_ty_name {
                        let qkey = format!("{}.{}", tn, field);
                        if let Some((enum_name, arity)) = self.enum_variants.get(&qkey) {
                            if *arity == args.len() {
                                let mut fvs = Vec::with_capacity(args.len());
                                for a in args {
                                    fvs.push(self.lower_expr(&a.value, None)?);
                                }
                                let d = self.fresh_val(MirType::Any);
                                self.val_ast_types.insert(
                                    d,
                                    TypeExpr::Named {
                                        name: enum_name.clone(),
                                        version: None,
                                        args: Vec::new(),
                                        span: expr.span,
                                    },
                                );
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: field.clone(),
                                    fields: fvs,
                                });
                                return Some(d);
                            }
                        }
                        let mut avs = Vec::with_capacity(args.len());
                        for a in args {
                            avs.push(self.lower_expr(&a.value, None)?);
                        }
                        let mut eff_callee = qkey.clone();
                        if field == "from" && avs.len() == 1 {
                            if let Some(src_name) = self.val_type_name(avs[0]) {
                                if let Some(ffn) = self.from_impls.get(&(tn.clone(), src_name)) {
                                    eff_callee = ffn.clone();
                                }
                            }
                        }
                        let ret_ty = self.fn_ret_types.get(&eff_callee).copied().unwrap_or(MirType::Any);
                        let d = self.fresh_val(ret_ty);
                        if let Some(&spec) = self.fn_ret_int_specs.get(&eff_callee) {
                            self.val_int_specs.insert(d, spec);
                        }
                        if let Some(rn) = self.fn_ret_records.get(&eff_callee).cloned() {
                            self.val_records.insert(d, rn);
                        }
                        if let Some(at) = self.fn_ret_ast.get(&eff_callee).cloned() {
                            self.val_ast_types.insert(d, at);
                        }
                        self.emit(MirInst::Call {
                            dst: d,
                            callee: eff_callee,
                            args: avs,
                            ty: ret_ty,
                        });
                        return Some(d);
                    }

                    // 3. Receiver method call (`recv.method(args)` / `s.field.method(args)`)
                    if let Some(comb_res) = self.try_lower_combinator_method(target, field, args, expr.span) {
                        return comb_res;
                    }
                    // 3a. `.into()` via `From[Src] for Dst`
                    if field == "into" && args.is_empty() {
                        let recv = self.lower_expr(target, None)?;
                        let recv_rec = self.val_records.get(&recv).cloned();
                        let has_explicit_into = recv_rec
                            .as_ref()
                            .is_some_and(|rn| self.fn_ret_types.contains_key(&format!("{}.into", rn)));
                        if !has_explicit_into {
                            if let Some(src_name) = self.val_type_name(recv) {
                                let from_fn_opt = self
                                    .pending_expected_ast
                                    .as_ref()
                                    .and_then(|exp| {
                                        let dname = exp.display_name();
                                        self.from_impls.get(&(dname, src_name.clone())).cloned()
                                    })
                                    .or_else(|| {
                                        let mut matches: Vec<String> = self
                                            .from_impls
                                            .iter()
                                            .filter(|((_, s), _)| s == &src_name)
                                            .map(|(_, f)| f.clone())
                                            .collect();
                                        matches.sort();
                                        matches.dedup();
                                        if matches.len() == 1 {
                                            Some(matches.remove(0))
                                        } else {
                                            None
                                        }
                                    });
                                if let Some(ffn) = from_fn_opt {
                                    let ret_ty = self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
                                    let d = self.fresh_val(ret_ty);
                                    if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                                        self.val_records.insert(d, rn);
                                    }
                                    if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                                        self.val_ast_types.insert(d, at);
                                    }
                                    self.emit(MirInst::Call {
                                        dst: d,
                                        callee: ffn,
                                        args: vec![recv],
                                        ty: ret_ty,
                                    });
                                    return Some(d);
                                }
                            }
                        }
                    }
                    let is_inout = self.inout_self_methods.contains(field);
                    let needs_nested_rmw = is_inout
                        && !matches!(&target.kind, ExprKind::Ident(_))
                        && !matches!(&target.kind, ExprKind::Field { target: obj, .. } if matches!(&obj.kind, ExprKind::Ident(_)));
                    if needs_nested_rmw {
                        self.has_try_or_closure_or_loop_break = true;
                        let field_owned = field.clone();
                        let args_clone: Vec<Expr> = args.iter().map(|a| a.value.clone()).collect();
                        let ret_opt = self.lower_place_update_mir(target, Box::new(move |this, cur_recv| {
                            let mut avs = Vec::with_capacity(args_clone.len());
                            for ae in &args_clone {
                                avs.push(this.lower_expr(ae, None)?);
                            }
                            let tmp_slot = this.alloc_local_slot("__mir_rmw_recv", MirType::Any);
                            this.emit(MirInst::StoreLocal {
                                name: tmp_slot.clone(),
                                val: cur_recv,
                            });
                            let recv_rec = this.val_records.get(&cur_recv).cloned();
                            let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field_owned));
                            let ret_ty = qualified
                                .as_ref()
                                .and_then(|q| this.fn_ret_types.get(q).copied())
                                .unwrap_or(MirType::Any);
                            let d = this.fresh_val(ret_ty);
                            if let Some(q) = &qualified {
                                if let Some(&spec) = this.fn_ret_int_specs.get(q) {
                                    this.val_int_specs.insert(d, spec);
                                }
                                if let Some(rn) = this.fn_ret_records.get(q).cloned() {
                                    this.val_records.insert(d, rn);
                                }
                                if let Some(at) = this.fn_ret_ast.get(q).cloned() {
                                    this.val_ast_types.insert(d, at);
                                }
                            }
                            this.emit(MirInst::MethodCall {
                                dst: d,
                                receiver: cur_recv,
                                method: field_owned,
                                args: avs,
                                ty: ret_ty,
                                inout_slot: Some(tmp_slot.clone()),
                                inout_field: None,
                            });
                            let updated = this.fresh_val(MirType::Any);
                            this.emit(MirInst::LoadLocal {
                                dst: updated,
                                name: tmp_slot,
                                ty: MirType::Any,
                                is_last_use_move: false,
                                node_id: NodeId::DUMMY,
                            });
                            Some((updated, Some(d)))
                        }))?;
                        return Some(ret_opt.unwrap_or_else(|| self.emit_unit()));
                    }
                    let recv = self.lower_expr(target, None)?;
                    let mut avs = Vec::with_capacity(args.len());
                    for a in args {
                        avs.push(self.lower_expr(&a.value, None)?);
                    }
                    let mut inout_slot = None;
                    let mut inout_field = None;
                    if is_inout {
                        self.has_try_or_closure_or_loop_break = true;
                        match &target.kind {
                            ExprKind::Ident(vname) => {
                                let sl = self.resolve_slot(vname);
                                self.non_movable.insert(sl.clone());
                                inout_slot = Some(sl);
                            }
                            ExprKind::Field { target: obj, field: fname } => {
                                if let ExprKind::Ident(vname) = &obj.kind {
                                    let sl = self.resolve_slot(vname);
                                    self.non_movable.insert(sl.clone());
                                    inout_field = Some((sl, fname.clone()));
                                }
                            }
                            _ => {}
                        }
                    }
                    let recv_rec = self.val_records.get(&recv).cloned();
                    let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field));
                    let ret_ty = qualified
                        .as_ref()
                        .and_then(|q| self.fn_ret_types.get(q).copied())
                        .unwrap_or(MirType::Any);
                    let d = self.fresh_val(ret_ty);
                    if let Some(q) = &qualified {
                        if let Some(&spec) = self.fn_ret_int_specs.get(q) {
                            self.val_int_specs.insert(d, spec);
                        }
                        if let Some(rn) = self.fn_ret_records.get(q).cloned() {
                            self.val_records.insert(d, rn);
                        }
                        if let Some(at) = self.fn_ret_ast.get(q).cloned() {
                            self.val_ast_types.insert(d, at);
                        }
                    }
                    self.emit(MirInst::MethodCall {
                        dst: d,
                        receiver: recv,
                        method: field.clone(),
                        args: avs,
                        ty: ret_ty,
                        inout_slot,
                        inout_field,
                    });
                    return Some(d);
                }

                // 4. Plain free function / builtin call
                let mut avs = Vec::with_capacity(args.len() + 1);
                let mut arg_tys = Vec::with_capacity(args.len());
                let raw_ident = match &callee.kind {
                    ExprKind::Ident(s) => Some(s.clone()),
                    _ => {
                        avs.push(self.lower_expr(callee, None)?);
                        None
                    }
                };
                for a in args {
                    let v = self.lower_expr(&a.value, None)?;
                    arg_tys.push(self.val_types.get(&v).copied().unwrap_or(MirType::Any));
                    avs.push(v);
                }
                let cname = if let Some(ref s) = raw_ident {
                    if let Some(ov_list) = self.fn_overloads.get(s) {
                        // Prefer exact non-variadic matches over variadic matches
                        ov_list
                            .iter()
                            .find(|(_, ptys, var_ty)| {
                                var_ty.is_none()
                                    && ptys.len() == arg_tys.len()
                                    && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                        *p == *a || *p == MirType::Any || *a == MirType::Any
                                    })
                            })
                            .or_else(|| {
                                ov_list.iter().find(|(_, ptys, var_ty)| {
                                    if let Some(vt) = var_ty {
                                        arg_tys.len() >= ptys.len()
                                            && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                                *p == *a || *p == MirType::Any || *a == MirType::Any
                                            })
                                            && arg_tys[ptys.len()..].iter().all(|a| {
                                                *vt == *a || *vt == MirType::Any || *a == MirType::Any
                                            })
                                    } else {
                                        false
                                    }
                                })
                            })
                            .or_else(|| ov_list.iter().find(|(_, ptys, v)| v.is_none() && ptys.len() == arg_tys.len()))
                            .or_else(|| ov_list.iter().find(|(_, ptys, v)| v.is_some() && arg_tys.len() >= ptys.len()))
                            .map(|(m, _, _)| m.clone())
                            .unwrap_or_else(|| s.clone())
                    } else {
                        s.clone()
                    }
                } else {
                    "<indirect>".into()
                };
                if raw_ident.is_some() {
                    if let Some(&(fixed_n, _)) = self.fn_variadic.get(&cname) {
                        if avs.len() >= fixed_n {
                            let tail = avs.split_off(fixed_n);
                            let pack_v = self.fresh_val(MirType::Any);
                            self.emit(MirInst::AllocList {
                                dst: pack_v,
                                elems: tail,
                            });
                            avs.push(pack_v);
                        }
                    }
                }
                let ret_ty = if raw_ident.is_some() {
                    self.fn_ret_types
                        .get(&cname)
                        .copied()
                        .unwrap_or(MirType::Any)
                } else {
                    MirType::Any
                };
                let d = self.fresh_val(ret_ty);
                if raw_ident.is_some() {
                    if let Some(inout_idxs) = self.fn_inout_params.get(&cname) {
                        let mut wbs = Vec::new();
                        for &pidx in inout_idxs {
                            if let Some(arg) = args.get(pidx) {
                                if let ExprKind::Ident(vname) = &arg.value.kind {
                                    let slot = self.resolve_slot(vname);
                                    self.non_movable.insert(slot.clone());
                                    wbs.push((pidx, slot));
                                }
                            }
                        }
                        if !wbs.is_empty() {
                            self.call_inout_writebacks.insert(d, wbs);
                        }
                    }
                    if let Some(&spec) = self.fn_ret_int_specs.get(&cname) {
                        self.val_int_specs.insert(d, spec);
                    }
                    if let Some(rn) = self.fn_ret_records.get(&cname).cloned() {
                        self.val_records.insert(d, rn);
                    }
                    if let Some(at) = self.fn_ret_ast.get(&cname).cloned() {
                        self.val_ast_types.insert(d, at);
                    }
                }
                self.emit(MirInst::Call {
                    dst: d,
                    callee: cname,
                    args: avs,
                    ty: ret_ty,
                });
                Some(d)
            }
            ExprKind::If { cond, then_block, else_branch } => {
                let cv = self.lower_expr(cond, None)?;
                let then_bb = self.new_block("if_then");
                let else_bb = self.new_block("if_else");
                let merge_bb = self.new_block("if_merge");
                self.set_term(MirTerminator::Branch {
                    cond: cv,
                    then_bb,
                    then_args: Vec::new(),
                    else_bb,
                    else_args: Vec::new(),
                });

                // Lower `then` branch
                self.switch_to(then_bb);
                let tv = self.lower_block(then_block);
                let then_end = self.cur_bb;
                let then_reaches = !self.cur_terminated;

                // Lower `else` branch
                self.switch_to(else_bb);
                let saved_else = self.var_map.clone();
                let ev = match else_branch {
                    Some(eb) => self.lower_expr(eb, None),
                    None => Some(self.emit_unit()),
                };
                self.var_map = saved_else;
                let else_end = self.cur_bb;
                let else_reaches = !self.cur_terminated;

                // Both branches terminated (e.g. `if flag { return 10 } else { return 20 }`):
                // neither edge connects to `merge_bb`, and control flow terminates here!
                if !then_reaches && !else_reaches {
                    self.cur_terminated = true;
                    return None;
                }

                // Determine unified merge type & attach MLIR block parameter when value-producing
                let res_ty = match (then_reaches, else_reaches, tv, ev) {
                    (true, true, Some(t), Some(e)) => self.val_ty(t).unify(self.val_ty(e)),
                    (true, false, Some(t), _) => self.val_ty(t),
                    (false, true, _, Some(e)) => self.val_ty(e),
                    _ => MirType::Unit,
                };
                if res_ty == MirType::Unit {
                    if then_reaches {
                        self.blocks[then_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    if else_reaches {
                        self.blocks[else_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    self.switch_to(merge_bb);
                    Some(self.emit_unit())
                } else {
                    let merge_param = self.add_block_param(merge_bb, res_ty);
                    let mut arm_vals = Vec::new();
                    if then_reaches {
                        let t_arg = tv.unwrap_or_else(|| {
                            self.switch_to(BlockId(then_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(t_arg);
                        self.blocks[then_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![t_arg],
                        };
                    }
                    if else_reaches {
                        let e_arg = ev.unwrap_or_else(|| {
                            self.switch_to(BlockId(else_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(e_arg);
                        self.blocks[else_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![e_arg],
                        };
                    }
                    if let Some(first) = arm_vals.first() {
                        if let Some(rn) = self.val_records.get(first).cloned() {
                            if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                                self.val_records.insert(merge_param, rn);
                            }
                        }
                        if let Some(&spec) = self.val_int_specs.get(first) {
                            if arm_vals.iter().all(|v| self.val_int_specs.get(v) == Some(&spec)) {
                                self.val_int_specs.insert(merge_param, spec);
                            }
                        }
                    }
                    self.switch_to(merge_bb);
                    Some(merge_param)
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = self.lower_expr(scrutinee, None)?;
                let sv_ty = self.val_ty(sv);
                if !can_lower_scalar_match(sv_ty, arms) {
                    self.has_try_or_closure_or_loop_break = true;
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            collect_bound_slots_in_expr(&self.var_map, g, &mut self.non_movable);
                        }
                        collect_bound_slots_in_expr(&self.var_map, &arm.body, &mut self.non_movable);
                    }
                    return self.lower_general_match(sv, arms);
                }

                let merge_bb = self.new_block("match_merge");
                let mut reaching_arms: Vec<(usize, Option<MirVal>)> = Vec::new();
                let mut covered_bool_true = false;
                let mut covered_bool_false = false;
                let mut exhaustive = false;

                for (arm_idx, arm) in arms.iter().enumerate() {
                    let pat_has_wild_or_ident = arm
                        .patterns
                        .iter()
                        .any(|p| matches!(p, Pattern::Wildcard(_) | Pattern::Ident(_, _)));
                    let mut arm_covers_true = false;
                    let mut arm_covers_false = false;
                    if sv_ty == MirType::Bool {
                        for p in &arm.patterns {
                            match p {
                                Pattern::Bool(true, _) => arm_covers_true = true,
                                Pattern::Bool(false, _) => arm_covers_false = true,
                                Pattern::Wildcard(_) | Pattern::Ident(_, _) => {
                                    arm_covers_true = true;
                                    arm_covers_false = true;
                                }
                                _ => {}
                            }
                        }
                    }
                    let pat_always_matches = pat_has_wild_or_ident
                        || (sv_ty == MirType::Bool
                            && (covered_bool_true || arm_covers_true)
                            && (covered_bool_false || arm_covers_false));
                    let arm_is_exhaustive = arm.guard.is_none() && pat_always_matches;

                    if arm.guard.is_none() && sv_ty == MirType::Bool {
                        covered_bool_true |= arm_covers_true;
                        covered_bool_false |= arm_covers_false;
                    }

                    let next_arm_bb = if arm_is_exhaustive {
                        None
                    } else {
                        Some(self.new_block(format!("match_next_{}", arm_idx)))
                    };

                    if !pat_always_matches {
                        let mut pat_cond: Option<MirVal> = None;
                        for p in &arm.patterns {
                            let lit_v = match p {
                                Pattern::Int(n, _) => {
                                    let c = self.fresh_val(MirType::Int);
                                    self.emit(MirInst::ConstInt { dst: c, val: *n });
                                    c
                                }
                                Pattern::Bool(b, _) => {
                                    let c = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::ConstBool { dst: c, val: *b });
                                    c
                                }
                                _ => unreachable!("validated by can_lower_scalar_match"),
                            };
                            let eq = self.fresh_val(MirType::Bool);
                            self.emit(MirInst::BinOp {
                                dst: eq,
                                op: "Eq".into(),
                                lhs: sv,
                                rhs: lit_v,
                                ty: MirType::Bool,
                                proved_no_overflow: false,
                            });
                            pat_cond = Some(match pat_cond {
                                None => eq,
                                Some(prev) => {
                                    let comb = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: comb,
                                        op: "Or".into(),
                                        lhs: prev,
                                        rhs: eq,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    comb
                                }
                            });
                        }
                        let cond_v = pat_cond.unwrap();
                        let arm_bb = self.new_block(format!("match_arm_{}", arm_idx));
                        self.set_term(MirTerminator::Branch {
                            cond: cond_v,
                            then_bb: arm_bb,
                            then_args: Vec::new(),
                            else_bb: next_arm_bb.unwrap(),
                            else_args: Vec::new(),
                        });
                        self.switch_to(arm_bb);
                    }

                    let saved_arm_vars = self.var_map.clone();
                    if arm.patterns.len() == 1 {
                        if let Pattern::Ident(bname, _) = &arm.patterns[0] {
                            if bname != "_" {
                                let slot = self.alloc_local_slot(bname, sv_ty);
                                self.emit(MirInst::StoreLocal { name: slot, val: sv });
                            }
                        }
                    }

                    if let Some(guard_expr) = &arm.guard {
                        let gres = self.lower_expr(guard_expr, None);
                        if let Some(gv) = gres {
                            let body_bb = self.new_block(format!("match_body_{}", arm_idx));
                            self.set_term(MirTerminator::Branch {
                                cond: gv,
                                then_bb: body_bb,
                                then_args: Vec::new(),
                                else_bb: next_arm_bb.unwrap(),
                                else_args: Vec::new(),
                            });
                            self.switch_to(body_bb);
                        } else {
                            // Guard unconditionally terminated (e.g. `return`/`break`/`continue`).
                            self.var_map = saved_arm_vars;
                            if let Some(nxt) = next_arm_bb {
                                self.switch_to(nxt);
                                continue;
                            } else {
                                exhaustive = true;
                                break;
                            }
                        }
                    }

                    let av = self.lower_expr(&arm.body, None);
                    self.var_map = saved_arm_vars;
                    if !self.cur_terminated {
                        reaching_arms.push((self.cur_bb, av));
                    }

                    if let Some(nxt) = next_arm_bb {
                        self.switch_to(nxt);
                    } else {
                        exhaustive = true;
                        break;
                    }
                }

                if !exhaustive {
                    let u = self.fresh_val(MirType::Any);
                    self.emit(MirInst::Unsupported {
                        dst: u,
                        reason: "non-exhaustive match fallthrough".into(),
                    });
                    reaching_arms.push((self.cur_bb, Some(u)));
                }

                if reaching_arms.is_empty() {
                    self.cur_terminated = true;
                    return None;
                }

                let mut res_ty = MirType::Any;
                for (_, opt_v) in &reaching_arms {
                    if let Some(v) = opt_v {
                        res_ty = res_ty.unify(self.val_ty(*v));
                    } else {
                        res_ty = res_ty.unify(MirType::Unit);
                    }
                }

                if res_ty == MirType::Unit {
                    for (arm_end, _) in reaching_arms {
                        self.blocks[arm_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    self.switch_to(merge_bb);
                    Some(self.emit_unit())
                } else {
                    let merge_param = self.add_block_param(merge_bb, res_ty);
                    let mut arm_vals = Vec::with_capacity(reaching_arms.len());
                    for (arm_end, opt_v) in reaching_arms {
                        let arg = opt_v.unwrap_or_else(|| {
                            self.switch_to(BlockId(arm_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(arg);
                        self.blocks[arm_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![arg],
                        };
                    }
                    if let Some(first) = arm_vals.first() {
                        if let Some(rn) = self.val_records.get(first).cloned() {
                            if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                                self.val_records.insert(merge_param, rn);
                            }
                        }
                        if let Some(&spec) = self.val_int_specs.get(first) {
                            if arm_vals.iter().all(|v| self.val_int_specs.get(v) == Some(&spec)) {
                                self.val_int_specs.insert(merge_param, spec);
                            }
                        }
                    }
                    self.switch_to(merge_bb);
                    Some(merge_param)
                }
            }
            ExprKind::Lambda { body, .. } => {
                self.has_try_or_closure_or_loop_break = true;
                collect_bound_slots_in_expr(&self.var_map, body, &mut self.non_movable);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "closure/lambda not lowered in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Range { start, end } => {
                let sv = self.lower_expr(start, None)?;
                let ev = self.lower_expr(end, None)?;
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, "Range".into());
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: "Range".into(),
                    fields: vec![("start".into(), sv), ("end".into(), ev)],
                    stack_promoted: false,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::Try(inner) => {
                self.has_try_or_closure_or_loop_break = true;
                let v = self.lower_expr(inner, None)?;
                let is_ok = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: is_ok,
                    target: v,
                    variant: "Ok".into(),
                });
                let is_some = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: is_some,
                    target: v,
                    variant: "Some".into(),
                });
                let is_good = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: is_good,
                    op: "Or".into(),
                    lhs: is_ok,
                    rhs: is_some,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                let ok_bb = self.new_block("try_ok");
                let err_bb = self.new_block("try_err");
                self.set_term(MirTerminator::Branch {
                    cond: is_good,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: err_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(err_bb);
                let src_err_name = self.val_ast_types.get(&v).and_then(|t| match t {
                    TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                        Some(args[1].display_name())
                    }
                    _ => None,
                });
                let dst_err_name = self.cur_fn_ret_ast.as_ref().and_then(|t| match t {
                    TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                        Some(args[1].display_name())
                    }
                    _ => None,
                });
                let converted_err = match (src_err_name, dst_err_name) {
                    (Some(se), Some(de)) if se != de => self
                        .from_impls
                        .get(&(de, se))
                        .cloned()
                        .map(|from_fn| {
                            let raw_e = self.fresh_val(MirType::Any);
                            self.emit(MirInst::EnumFieldLoad {
                                dst: raw_e,
                                target: v,
                                index: 0,
                                ty: MirType::Any,
                            });
                            let conv_e = self.fresh_val(MirType::Any);
                            self.emit(MirInst::Call {
                                dst: conv_e,
                                callee: from_fn,
                                args: vec![raw_e],
                                ty: MirType::Any,
                            });
                            let wrapped = self.fresh_val(MirType::Any);
                            self.emit(MirInst::AllocEnum {
                                dst: wrapped,
                                enum_name: "Result".into(),
                                variant: "Err".into(),
                                fields: vec![conv_e],
                            });
                            wrapped
                        }),
                    _ => None,
                };
                self.set_term(MirTerminator::Return(Some(converted_err.unwrap_or(v))));
                self.switch_to(ok_bb);
                let unwrapped = self.fresh_val(MirType::Any);
                self.emit(MirInst::EnumFieldLoad {
                    dst: unwrapped,
                    target: v,
                    index: 0,
                    ty: MirType::Any,
                });
                Some(unwrapped)
            }
            ExprKind::Block(b) => self.lower_block(b),
            ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                let _ = self.lower_block(b)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`unsafe`/`comptime` block not lowered in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Cast { expr: inner, ty } => self.lower_cast_expr(inner, ty),
            ExprKind::TryCast { expr: inner, ty } => {
                // Lower `x as? T` to `Result[T, Text]`: narrow integer targets emit an exact
                // range check branching to `Ok(casted)` vs `Err(0)`; widening / same-width
                // casts emit `Ok(casted)` directly with zero `MirInst::Unsupported`.
                let raw = self.lower_expr(inner, None)?;
                let src_ty = self.val_ty(raw);
                if src_ty == MirType::Int
                    && let Some((bits, signed)) =
                        resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
                {
                    if bits < 64 {
                        let (lo, hi): (i64, i64) = if signed {
                            (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
                        } else {
                            (0, ((1u64 << bits) - 1) as i64)
                        };
                        let lo_v = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: lo_v, val: lo });
                        let hi_v = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: hi_v, val: hi });
                        let ge_lo = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::BinOp {
                            dst: ge_lo,
                            op: "Ge".into(),
                            lhs: raw,
                            rhs: lo_v,
                            ty: MirType::Bool,
                            proved_no_overflow: true,
                        });
                        let le_hi = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::BinOp {
                            dst: le_hi,
                            op: "Le".into(),
                            lhs: raw,
                            rhs: hi_v,
                            ty: MirType::Bool,
                            proved_no_overflow: true,
                        });
                        let in_range = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::BinOp {
                            dst: in_range,
                            op: "And".into(),
                            lhs: ge_lo,
                            rhs: le_hi,
                            ty: MirType::Bool,
                            proved_no_overflow: true,
                        });
                        let ok_bb = self.new_block("trycast_ok");
                        let err_bb = self.new_block("trycast_err");
                        let join_bb = self.new_block("trycast_join");
                        let join_param = self.fresh_val(MirType::Any);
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
                        let casted = self.fresh_val(MirType::Int);
                        self.val_int_specs.insert(casted, (bits, signed));
                        self.emit(MirInst::CastInt {
                            dst: casted,
                            operand: raw,
                            bits,
                            signed,
                        });
                        let ok_val = self.fresh_val(MirType::Any);
                        self.emit(MirInst::AllocEnum {
                            dst: ok_val,
                            enum_name: "Result".into(),
                            variant: "Ok".into(),
                            fields: vec![casted],
                        });
                        self.set_term(MirTerminator::Jump {
                            target: join_bb,
                            args: vec![ok_val],
                        });
                        self.switch_to(err_bb);
                        let err_msg = self.fresh_val(MirType::Any);
                        self.emit(MirInst::ConstText {
                            dst: err_msg,
                            val: format!("try-cast out of range for {}", ty.display_name()),
                        });
                        let err_val = self.fresh_val(MirType::Any);
                        self.emit(MirInst::AllocEnum {
                            dst: err_val,
                            enum_name: "Result".into(),
                            variant: "Err".into(),
                            fields: vec![err_msg],
                        });
                        self.set_term(MirTerminator::Jump {
                            target: join_bb,
                            args: vec![err_val],
                        });
                        self.switch_to(join_bb);
                        return Some(join_param);
                    }
                    let casted = self.fresh_val(MirType::Int);
                    self.val_int_specs.insert(casted, (bits, signed));
                    self.emit(MirInst::CastInt {
                        dst: casted,
                        operand: raw,
                        bits,
                        signed,
                    });
                    let ok_val = self.fresh_val(MirType::Any);
                    self.emit(MirInst::AllocEnum {
                        dst: ok_val,
                        enum_name: "Result".into(),
                        variant: "Ok".into(),
                        fields: vec![casted],
                    });
                    return Some(ok_val);
                }
                let ok_val = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocEnum {
                    dst: ok_val,
                    enum_name: "Result".into(),
                    variant: "Ok".into(),
                    fields: vec![raw],
                });
                Some(ok_val)
            }
            ExprKind::GenericInst { expr: inner, .. } => self.lower_expr(inner, bind_name),
            ExprKind::Await(inner)
            | ExprKind::Old(inner) => {
                let _ = self.lower_expr(inner, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`await`/`old` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Quantifier { body, .. } => {
                collect_bound_slots_in_expr(&self.var_map, body, &mut self.non_movable);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "quantifier expression not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                let _ = self.lower_expr(cond, None);
                let _ = self.lower_block(then_block);
                if let Some(eb) = else_branch {
                    let _ = self.lower_expr(eb, None);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime if` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                let _ = self.lower_expr(iter, None);
                let _ = self.lower_block(body);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime for` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::MacroCall { args, .. } => {
                for a in args {
                    let _ = self.lower_expr(a, None);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "macro call not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::UnitValue { value, unit } => {
                let d = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt {
                    dst: d,
                    val: taut_syntax::unit_value_scaled(*value, unit),
                });
                Some(d)
            }
            ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_) => {
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "unit/quote literal not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
        }
    }

    #[inline(never)]
    pub(crate) fn lower_cast_expr(&mut self, inner: &Expr, ty: &TypeExpr) -> Option<MirVal> {
        let v = self.lower_expr(inner, None)?;
        let src_ty = self.val_ty(v);
        let dst_name = ty.display_name();
        if src_ty == MirType::Int {
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: v,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: if dst_name == "Float32" {
                        "int_to_f32".into()
                    } else {
                        "int_to_float".into()
                    },
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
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
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: m_val,
                    bits,
                    signed,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Float {
            if matches!(dst_name.as_str(), "Float" | "Float64") {
                if self
                    .val_ast_types
                    .get(&v)
                    .is_some_and(|t| t.display_name() == "Float32")
                {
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
                let d = self.fresh_val(MirType::Float);
                self.val_ast_types.insert(d, ty.clone());
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "float_to_f32".into(),
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "float_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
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
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "__mir_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: if dst_name == "Float32" {
                        "__mir_to_f32".into()
                    } else {
                        "__mir_to_float".into()
                    },
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
        }
        let d = self.fresh_val(MirType::Any);
        self.emit(MirInst::Unsupported {
            dst: d,
            reason: format!("cast to `{}` not modeled in MIR Milestone 3", dst_name),
        });
        Some(d)
    }


}
