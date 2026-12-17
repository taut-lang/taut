//! Mutable Place Lowering & Zero-CoW Nested Move-Out Helpers (`SavedMirPlace`).
//! Extracted from `lower/mod.rs` (`H15`) to keep the core MIR lowerer modular.

use super::*;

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

impl<'a> FnLowerer<'a> {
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
        self.update_saved_mir_place_inner(
            place,
            Box::new(move |this, cur, _ancs| apply(this, cur)),
        )
    }

    fn update_saved_mir_place_inner<'b>(
        &mut self,
        place: &SavedMirPlace,
        apply: Box<dyn FnOnce(&mut Self, MirVal, Vec<MirVal>) -> Option<MirVal> + 'b>,
    ) -> Option<()> {
        match place {
            SavedMirPlace::Ident { name, id } => {
                let cur = self.record_load(name, *id);
                let updated = apply(self, cur, vec![cur])?;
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
                self.update_saved_mir_place_inner(
                    target,
                    Box::new(move |this, cur_obj, mut ancs| {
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
                        // Zero-CoW move-out of intermediate field container along nested writeback
                        // chain (`a.b.c = v`, `a.b.c.d = v`, `mem.take(a.b.c, [])`): `apply` only
                        // performs immediate child `FieldStore`/`StoreIndex` with zero user code.
                        let ancs_above = ancs[..ancs.len().saturating_sub(1)].to_vec();
                        this.inout_move_out_loads.insert(cur_f, ancs_above);
                        ancs.push(cur_f);
                        let updated_f = apply(this, cur_f, ancs)?;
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
                self.update_saved_mir_place_inner(
                    target,
                    Box::new(move |this, cur_arr, mut ancs| {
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
                        let ancs_above = ancs[..ancs.len().saturating_sub(1)].to_vec();
                        this.inout_move_out_loads.insert(cur_elem, ancs_above);
                        ancs.push(cur_elem);
                        let updated_elem = apply(this, cur_elem, ancs)?;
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

    pub(crate) fn emit_field_assign_on_obj(
        &mut self,
        cur_obj: MirVal,
        field: &str,
        op: AssignOp,
        rhs: MirVal,
        stmt_id: NodeId,
        assign_span: Span,
    ) -> MirVal {
        let rname = self.resolve_val_record_name(cur_obj);
        let field_ty = rname
            .as_ref()
            .and_then(|rn| {
                self.record_field_types
                    .get(&(rn.clone(), field.to_string()))
                    .copied()
            })
            .unwrap_or(MirType::Any);
        let field_int_spec = field_ty.int_spec();
        let mut new_fv = if op != AssignOp::Set {
            let old_f = self.fresh_val(field_ty);
            if let Some(f_ast) = rname.as_ref().and_then(|rn| {
                self.record_field_ast_types
                    .get(&(rn.clone(), field.to_string()))
                    .cloned()
            }) {
                self.record_val_ast_type(old_f, f_ast);
            }
            self.emit(MirInst::FieldLoad {
                dst: old_f,
                target: cur_obj,
                field: field.to_string(),
                ty: field_ty,
            });
            let is_u64 = field_ty.is_u64();
            let ty = if matches!(op, AssignOp::ShlSet | AssignOp::ShrSet) {
                field_ty
            } else {
                self.val_ty(old_f).unify(self.val_ty(rhs))
            };
            self.emit_assign_binop(op, old_f, rhs, ty, is_u64, stmt_id, assign_span)
        } else {
            rhs
        };
        if let Some(spec) = field_int_spec {
            new_fv = self.maybe_normalize_int(new_fv, spec);
        }
        let updated = self.fresh_val(MirType::Any);
        if let Some(at) = self.val_ast_types.get(&cur_obj).cloned() {
            self.val_ast_types.insert(updated, at);
        }
        if let Some(rn) = rname {
            self.val_records.insert(updated, rn);
        }
        self.emit(MirInst::FieldStore {
            dst: updated,
            target: cur_obj,
            field: field.to_string(),
            val: new_fv,
        });
        updated
    }
}
