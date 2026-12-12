use super::*;

impl<'a, 'b> FnLower<'a, 'b> {
    pub(super) fn lower_block(
        &mut self,
        blk: &Block,
        mode: BlockMode,
        expected_tail_ty: Option<&TypeExpr>,
    ) -> Result<Value, String> {
        let saved = self.save_lexical();
        let scope_idx = self.rc_scopes.len();
        self.rc_scopes.push(Vec::new());

        let mut last = self.builder.ins().iconst(types::I64, 0);
        for stmt in &blk.stmts {
            if self.terminated {
                break;
            }
            match stmt {
                Stmt::Let {
                    name, ty, value, is_mut, ..
                } => {
                    let effective_ty = ty.clone().unwrap_or_else(|| self.infer_expr_type(value));
                    if name != "_"
                        && let Some((elem_ty, alen, stride, false)) = self.array_layout(&effective_ty)
                        && alen > 0
                        && alen * stride <= 65536
                    {
                        let (ss, obj, data_ptr) = self.emit_jit_stack_array_slot(alen, stride);
                        self.emit_jit_init_fixed_array_into_ptr(data_ptr, value, &elem_ty, alen, stride)?;
                        if self.terminated {
                            break;
                        }
                        let var = self.declare_fresh_var(name, types::I64);
                        self.builder.def_var(var, obj);
                        self.var_types.insert(name.clone(), effective_ty);
                        self.owned_rc_vars.remove(name);
                        self.borrowed_rc_vars.insert(name.clone());
                        self.stack_array_slots.insert(name.clone(), (ss, alen, stride));
                        continue;
                    }
                    let produces_rc = self.type_is_rc(&effective_ty) || self.expr_produces_rc(value);
                    let mut v = if produces_rc {
                        if *is_mut
                            && (name.starts_with("__io_val_") || name.starts_with("__rmw_val_"))
                            && let Some(moved) =
                                self.try_lower_inout_move_out_place(name, value, &blk.stmts)?
                        {
                            moved
                        } else {
                            self.lower_expr_owned(value, ty.as_ref().or(Some(&effective_ty)))?
                        }
                    } else {
                        let mut temps = Vec::new();
                        let val = self.lower_expr_borrowed_expected(
                            value,
                            ty.as_ref().or(Some(&effective_ty)),
                            &mut temps,
                        )?;
                        if !self.terminated {
                            self.flush_temps(&temps);
                        }
                        val
                    };
                    if self.terminated {
                        break;
                    }
                    if let Some(sk) = scalar_kind_of_ty(&effective_ty, self.alias_bases) {
                        if sk.is_int() {
                            v = self.normalize_scalar(v, sk);
                        }
                    }
                    let var = self.declare_fresh_var(name, types::I64);
                    self.builder.def_var(var, v);

                    self.var_types.insert(name.clone(), effective_ty);
                    self.owned_rc_vars.remove(name);
                    self.borrowed_rc_vars.remove(name);
                    if produces_rc {
                        self.owned_rc_vars.insert(name.clone());
                        self.rc_scopes[scope_idx].push((name.clone(), var));
                    }
                }
                Stmt::Assign {
                    id: stmt_id,
                    target, op, value, span: assign_span,
                } => match &target.kind {
                    ExprKind::Ident(name) => {
                        let consuming_push = *op == AssignOp::Set
                            && matches!(
                                &value.kind,
                                ExprKind::Call { callee, args }
                                if matches!(&callee.kind, ExprKind::Ident(f) if f == "push")
                                    && args.len() == 2
                                    && args.first().is_some_and(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == name))
                                    && expr_safe_for_consuming_in_place(&args[1].value, name)
                            );
                        let consuming_pop = *op == AssignOp::Set
                            && matches!(
                                &value.kind,
                                ExprKind::Call { callee, args }
                                if matches!(&callee.kind, ExprKind::Ident(f) if f == "list_pop_shrink")
                                    && args.len() == 1
                                    && args.first().is_some_and(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == name))
                            );
                        let consuming_cow = *op == AssignOp::Set
                            && matches!(
                                &value.kind,
                                ExprKind::Call { callee, args }
                                if matches!(&callee.kind, ExprKind::Ident(f) if is_consuming_cow_builtin(f))
                                    && !args.is_empty()
                                    && args.first().is_some_and(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == name))
                                    && args[1..].iter().all(|a| expr_safe_for_consuming_in_place(&a.value, name))
                            );
                        let consuming_in_place = consuming_push || consuming_pop || consuming_cow;
                        let target_ty = self.var_types.get(name).cloned().or_else(|| {
                            self.static_bindings.get(name).map(|b| match b {
                                JitStaticBinding::Global { ty, .. }
                                | JitStaticBinding::ThreadLocal { ty, .. } => ty.clone(),
                            })
                        });
                        if *op == AssignOp::Set
                            && let Some((ss, _, stride)) = self.stack_array_slots.get(name).copied()
                            && let Some(tty) = target_ty.as_ref()
                            && let Some((elem_ty, alen, _, false)) = self.array_layout(tty)
                        {
                            let dp = self.builder.ins().stack_addr(types::I64, ss, 40);
                            self.emit_jit_init_fixed_array_into_ptr(dp, value, &elem_ty, alen, stride)?;
                            continue;
                        }
                        if *op == AssignOp::Set
                            && self.inout_vars.contains(name)
                            && let Some(tty) = target_ty.as_ref()
                            && let Some((elem_ty, alen, stride, false)) = self.array_layout(tty)
                        {
                            let cur_arr = self.load_ident_val(name)?;
                            let uniq_arr = self.emit_jit_ensure_unique_cstruct_or_stack(cur_arr);
                            let var = self.vars[name];
                            let slot_ptr = self.builder.use_var(var);
                            self.builder.ins().store(MemFlags::new(), uniq_arr, slot_ptr, 0);
                            let c40 = self.builder.ins().iconst(types::I64, 40);
                            let dp = self.builder.ins().iadd(uniq_arr, c40);
                            self.emit_jit_init_fixed_array_into_ptr(dp, value, &elem_ty, alen, stride)?;
                            continue;
                        }
                        let is_inout = self.inout_vars.contains(name);
                        let target_is_rc = self.owned_rc_vars.contains(name);
                        let inout_is_rc = is_inout
                            && target_ty.as_ref().is_some_and(|t| self.type_is_rc(t));
                        let rhs = if consuming_push {
                            let ExprKind::Call { args, .. } = &value.kind else {
                                unreachable!()
                            };
                            let elem_is_rc = target_ty
                                .as_ref()
                                .and_then(|t| self.list_elem_ty(t))
                                .is_some_and(|et| self.type_is_rc(&et))
                                || self.expr_produces_rc(&args[1].value);
                            let xs_val = self.load_ident_val(name)?;
                            let val_v = if elem_is_rc {
                                let mv = self.builder.ins().iconst(types::I64, RC_MASK_ALL as i64);
                                self.call_rt_2_void(self.rt.rc_set_rc_mask, xs_val, mv);
                                self.lower_expr_owned(&args[1].value, None)?
                            } else {
                                let mut temps = Vec::new();
                                let v = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                                self.flush_temps(&temps);
                                v
                            };
                            self.call_rt_2_vals(self.rt.list_push, xs_val, val_v)
                        } else if consuming_pop {
                            let xs_val = self.load_ident_val(name)?;
                            self.call_rt_1(self.rt.list_pop_shrink, xs_val)
                        } else if consuming_cow {
                            let ExprKind::Call { callee, args } = &value.kind else {
                                unreachable!()
                            };
                            let ExprKind::Ident(fname) = &callee.kind else {
                                unreachable!()
                            };
                            let fid = *self
                                .func_ids
                                .get(fname)
                                .ok_or_else(|| format!("unknown cow builtin `{}`", fname))?;
                            let mut temps = Vec::new();
                            let mut call_args = Vec::with_capacity(args.len());
                            call_args.push(self.load_ident_val(name)?);
                            for a in &args[1..] {
                                call_args.push(self.lower_expr_borrowed(&a.value, &mut temps)?);
                            }
                            let fref = self.module.declare_func_in_func(fid, self.builder.func);
                            let call = self.builder.ins().call(fref, &call_args);
                            let ret = self.builder.inst_results(call)[0];
                            self.flush_temps(&temps);
                            ret
                        } else if (target_is_rc || inout_is_rc) && *op == AssignOp::Set {
                            self.lower_expr_owned(value, target_ty.as_ref())?
                        } else {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed_expected(value, target_ty.as_ref(), &mut temps)?;
                            if !self.terminated {
                                self.flush_temps(&temps);
                            }
                            v
                        };
                        if self.terminated {
                            break;
                        }

                        if !self.vars.contains_key(name)
                            && let Some(binding) = self.static_bindings.get(name).cloned()
                        {
                            let slot_ptr = self.static_binding_addr(&binding);
                            let sk = target_ty
                                .as_ref()
                                .and_then(|t| scalar_kind_of_ty(t, self.alias_bases))
                                .or_else(|| self.scalar_kind_of_expr(value));
                            let is_flt = target_ty
                                .as_ref()
                                .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                || self.is_float_expr(value);
                            let new_v = if *op == AssignOp::Set {
                                if let Some(k) = sk {
                                    if k.is_int() { self.normalize_scalar(rhs, k) } else { rhs }
                                } else {
                                    rhs
                                }
                            } else {
                                let cur = self.builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
                                self.emit_compound_op(cur, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                            };
                            self.builder.ins().store(MemFlags::new(), new_v, slot_ptr, 0);
                            continue;
                        }
                        let var = *self
                            .vars
                            .get(name)
                            .ok_or_else(|| format!("undefined variable `{}` in assignment", name))?;
                        let sk = target_ty
                            .as_ref()
                            .and_then(|t| scalar_kind_of_ty(t, self.alias_bases))
                            .or_else(|| self.scalar_kind_of_expr(value));
                        if target_is_rc && !consuming_in_place && !is_inout {
                            let old = self.builder.use_var(var);
                            self.builder.def_var(var, rhs);
                            self.call_rt_1_void(self.rt.rc_dec, old);
                        } else if is_inout {
                            let slot_ptr = self.builder.use_var(var);
                            if inout_is_rc && !consuming_in_place && *op == AssignOp::Set {
                                let old = self.builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
                                self.builder.ins().store(MemFlags::new(), rhs, slot_ptr, 0);
                                self.call_rt_1_void(self.rt.rc_dec, old);
                            } else {
                                let is_flt = target_ty
                                    .as_ref()
                                    .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                    || self.is_float_expr(value);
                                let new_v = if *op == AssignOp::Set {
                                    if let Some(k) = sk {
                                        if k.is_int() { self.normalize_scalar(rhs, k) } else { rhs }
                                    } else {
                                        rhs
                                    }
                                } else {
                                    let cur = self.builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
                                    self.emit_compound_op(cur, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                };
                                self.builder.ins().store(MemFlags::new(), new_v, slot_ptr, 0);
                            }
                        } else {
                            let is_flt = target_ty
                                .as_ref()
                                .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                || self.is_float_expr(value);
                            let new_v = if *op == AssignOp::Set {
                                if let Some(k) = sk {
                                    if k.is_int() { self.normalize_scalar(rhs, k) } else { rhs }
                                } else {
                                    rhs
                                }
                            } else {
                                let cur = self.builder.use_var(var);
                                self.emit_compound_op(cur, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                            };
                            self.builder.def_var(var, new_v);
                        }
                    }
                    ExprKind::Field { target: obj, field } => {
                        if let ExprKind::Ident(vname) = &obj.kind {
                            let c_field_info = match resolve_alias_ty(&self.infer_expr_type(obj), self.alias_bases) {
                                TypeExpr::Named { name: rname, .. } => self
                                    .records
                                    .get(&rname)
                                    .and_then(|rl| rl.c_layout.as_ref())
                                    .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                                    .cloned(),
                                _ => None,
                            };
                            if let Some(cfl) = c_field_info {
                                let mut temps = Vec::new();
                                let rhs = self.lower_expr_borrowed(value, &mut temps)?;
                                if self.terminated {
                                    break;
                                }
                                let is_inout = self.inout_vars.contains(vname);
                                let var = *self
                                    .vars
                                    .get(vname)
                                    .ok_or_else(|| format!("undefined variable `{}`", vname))?;
                                let cur_handle = if is_inout {
                                    let slot_ptr = self.builder.use_var(var);
                                    self.builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0)
                                } else {
                                    self.builder.use_var(var)
                                };
                                let uniq_handle = self.call_rt_1(self.rt.rc_ensure_unique, cur_handle);
                                if is_inout {
                                    let slot_ptr = self.builder.use_var(var);
                                    self.builder.ins().store(MemFlags::new(), uniq_handle, slot_ptr, 0);
                                } else {
                                    self.builder.def_var(var, uniq_handle);
                                }
                                let base = self.call_rt_1(self.rt.cstruct_data_ptr, uniq_handle);
                                let sk = scalar_kind_of_ty(&cfl.ty, self.alias_bases);
                                let is_flt = is_float_type_expr(&cfl.ty, self.alias_bases) || self.is_float_expr(value);
                                let new_val = if *op == AssignOp::Set {
                                    rhs
                                } else {
                                    let cur_f = self.emit_mem_load(base, cfl.byte_offset as i32, &cfl.ty, false)?;
                                    self.emit_compound_op(cur_f, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                };
                                self.emit_mem_store(base, cfl.byte_offset as i32, new_val, &cfl.ty, false)?;
                                self.flush_temps(&temps);
                            } else {
                                let (fidx, fl) = self.resolve_field_layout(obj, field)?;
                                let field_is_rc = fl.as_ref().is_some_and(|f| f.is_rc);
                                let field_ty = fl.as_ref().map(|f| f.ty.clone());
                                let is_same_field = |e: &Expr| -> bool {
                                    matches!(
                                        &e.kind,
                                        ExprKind::Field { target: t, field: f }
                                        if f == field
                                            && matches!(&t.kind, ExprKind::Ident(vn) if vn == vname)
                                    )
                                };
                                let consuming_field_push = *op == AssignOp::Set
                                    && matches!(
                                        &value.kind,
                                        ExprKind::Call { callee, args }
                                        if matches!(&callee.kind, ExprKind::Ident(f) if f == "push")
                                            && args.len() == 2
                                            && is_same_field(&args[0].value)
                                            && expr_safe_for_consuming_in_place(&args[1].value, vname)
                                    );
                                let consuming_field_pop = *op == AssignOp::Set
                                    && matches!(
                                        &value.kind,
                                        ExprKind::Call { callee, args }
                                        if matches!(&callee.kind, ExprKind::Ident(f) if f == "list_pop_shrink")
                                            && args.len() == 1
                                            && is_same_field(&args[0].value)
                                    );
                                let consuming_field_cow = *op == AssignOp::Set
                                    && matches!(
                                        &value.kind,
                                        ExprKind::Call { callee, args }
                                        if matches!(&callee.kind, ExprKind::Ident(f) if is_consuming_cow_builtin(f) && self.func_ids.contains_key(f))
                                            && !args.is_empty()
                                            && is_same_field(&args[0].value)
                                            && args[1..].iter().all(|a| expr_safe_for_consuming_in_place(&a.value, vname))
                                    );

                                let ensure_unique_owner = |this: &mut Self| -> Result<Value, String> {
                                    let is_inout = this.inout_vars.contains(vname);
                                    let var = *this
                                        .vars
                                        .get(vname)
                                        .ok_or_else(|| format!("undefined variable `{}`", vname))?;
                                    let cur_handle = if is_inout {
                                        let slot_ptr = this.builder.use_var(var);
                                        this.builder
                                            .ins()
                                            .load(types::I64, MemFlags::new(), slot_ptr, 0)
                                    } else {
                                        this.builder.use_var(var)
                                    };
                                    let uniq_handle = this.call_rt_1(this.rt.rc_ensure_unique, cur_handle);
                                    if is_inout {
                                        let slot_ptr = this.builder.use_var(var);
                                        this.builder
                                            .ins()
                                            .store(MemFlags::new(), uniq_handle, slot_ptr, 0);
                                    } else {
                                        this.builder.def_var(var, uniq_handle);
                                    }
                                    Ok(uniq_handle)
                                };

                                if consuming_field_push {
                                    let ExprKind::Call { args, .. } = &value.kind else {
                                        unreachable!()
                                    };
                                    let elem_is_rc = field_ty
                                        .as_ref()
                                        .and_then(|t| self.list_elem_ty(t))
                                        .is_some_and(|et| self.type_is_rc(&et))
                                        || self.expr_produces_rc(&args[1].value);
                                    let val_v = if elem_is_rc {
                                        self.lower_expr_owned(&args[1].value, None)?
                                    } else {
                                        let mut temps = Vec::new();
                                        let v = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                                        if !self.terminated {
                                            self.flush_temps(&temps);
                                        }
                                        v
                                    };
                                    if self.terminated {
                                        break;
                                    }
                                    let uniq_handle = ensure_unique_owner(self)?;
                                    let idx_v = self.builder.ins().iconst(types::I64, fidx as i64);
                                    let xs_val = self.call_rt_2_vals(self.rt.rc_get_field, uniq_handle, idx_v);
                                    if elem_is_rc {
                                        let mask_v = self.builder.ins().iconst(types::I64, RC_MASK_ALL as i64);
                                        self.call_rt_2_void(self.rt.rc_set_rc_mask, xs_val, mask_v);
                                    }
                                    let fresh = self.call_rt_2_vals(self.rt.list_push, xs_val, val_v);
                                    self.call_rt_3_void(self.rt.rc_set_field_raw, uniq_handle, fidx as i64, fresh);
                                } else if consuming_field_pop {
                                    let uniq_handle = ensure_unique_owner(self)?;
                                    let idx_v = self.builder.ins().iconst(types::I64, fidx as i64);
                                    let xs_val = self.call_rt_2_vals(self.rt.rc_get_field, uniq_handle, idx_v);
                                    let fresh = self.call_rt_1(self.rt.list_pop_shrink, xs_val);
                                    self.call_rt_3_void(self.rt.rc_set_field_raw, uniq_handle, fidx as i64, fresh);
                                } else if consuming_field_cow {
                                    let ExprKind::Call { callee, args } = &value.kind else {
                                        unreachable!()
                                    };
                                    let ExprKind::Ident(fname) = &callee.kind else {
                                        unreachable!()
                                    };
                                    let fid = self.func_ids[fname];
                                    let mut temps = Vec::new();
                                    let mut tail_vals = Vec::with_capacity(args.len().saturating_sub(1));
                                    for a in &args[1..] {
                                        self.temp_rc_scopes.push(temps);
                                        let mut atemps = Vec::new();
                                        let v = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                                        temps = self.temp_rc_scopes.pop().unwrap();
                                        if self.terminated {
                                            break;
                                        }
                                        temps.extend(atemps);
                                        tail_vals.push(v);
                                    }
                                    if self.terminated {
                                        break;
                                    }
                                    let uniq_handle = ensure_unique_owner(self)?;
                                    let idx_v = self.builder.ins().iconst(types::I64, fidx as i64);
                                    let xs_val = self.call_rt_2_vals(self.rt.rc_get_field, uniq_handle, idx_v);
                                    let mut call_args = Vec::with_capacity(args.len());
                                    call_args.push(xs_val);
                                    call_args.extend(tail_vals);
                                    let fref = self.module.declare_func_in_func(fid, self.builder.func);
                                    let call = self.builder.ins().call(fref, &call_args);
                                    let fresh = self.builder.inst_results(call)[0];
                                    self.call_rt_3_void(self.rt.rc_set_field_raw, uniq_handle, fidx as i64, fresh);
                                    self.flush_temps(&temps);
                                } else {
                                    let rhs = if field_is_rc && *op == AssignOp::Set {
                                        self.lower_expr_owned(value, field_ty.as_ref())?
                                    } else {
                                        let mut temps = Vec::new();
                                        let v = self.lower_expr_borrowed(value, &mut temps)?;
                                        if !self.terminated {
                                            self.flush_temps(&temps);
                                        }
                                        v
                                    };
                                    if self.terminated {
                                        break;
                                    }
                                    let uniq_handle = ensure_unique_owner(self)?;
                                    let sk = field_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                    let is_flt = field_ty
                                        .as_ref()
                                        .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                        || self.is_float_expr(value);
                                    let new_field_val = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let idx_v = self.builder.ins().iconst(types::I64, fidx as i64);
                                        let cur_f =
                                            self.call_rt_2_vals(self.rt.rc_get_field, uniq_handle, idx_v);
                                        self.emit_compound_op(cur_f, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    self.call_rt_3_void(
                                        self.rt.rc_set_field,
                                        uniq_handle,
                                        fidx as i64,
                                        new_field_val,
                                    );
                                }
                            }
                        } else {
                            // Arbitrary-depth nested field assignment (`a.b.c = val`, `a.b.c += val`)
                            let mut rev_steps: Vec<(&Expr, &str)> = vec![(obj, field.as_str())];
                            let mut cur_e: &Expr = obj;
                            let root_var: Option<String> = loop {
                                match &cur_e.kind {
                                    ExprKind::Ident(vn) => break Some(vn.clone()),
                                    ExprKind::Field { target: parent, field: pf } => {
                                        rev_steps.push((parent, pf.as_str()));
                                        cur_e = parent;
                                    }
                                    _ => break None,
                                }
                            };
                            let Some(vname) = root_var else {
                                return Err("unsupported nested field assignment target in codegen".into());
                            };
                            rev_steps.reverse();
                            let mut resolved: Vec<(usize, Option<FieldLayout>)> =
                                Vec::with_capacity(rev_steps.len());
                            for (step_obj, step_field) in rev_steps {
                                resolved.push(self.resolve_field_layout(step_obj, step_field)?);
                            }
                            let (leaf_fidx, leaf_fl) = resolved.pop().unwrap();
                            let leaf_is_rc = leaf_fl.as_ref().is_some_and(|f| f.is_rc);
                            let leaf_ty = leaf_fl.as_ref().map(|f| f.ty.clone());
                            let rhs = if leaf_is_rc && *op == AssignOp::Set {
                                self.lower_expr_owned(value, leaf_ty.as_ref())?
                            } else {
                                let mut temps = Vec::new();
                                let v = self.lower_expr_borrowed_expected(value, leaf_ty.as_ref(), &mut temps)?;
                                if !self.terminated {
                                    self.flush_temps(&temps);
                                }
                                v
                            };
                            if self.terminated {
                                break;
                            }
                            let cur_root = self.load_ident_val(&vname)?;
                            let mut cur_h = self.call_rt_1(self.rt.rc_ensure_unique, cur_root);
                            let rvar = self.vars[&vname];
                            if self.inout_vars.contains(&vname) {
                                let slot_ptr = self.builder.use_var(rvar);
                                self.builder.ins().store(MemFlags::new(), cur_h, slot_ptr, 0);
                            } else {
                                self.builder.def_var(rvar, cur_h);
                            }
                            for (mid_fidx, _) in resolved {
                                let idx_v = self.builder.ins().iconst(types::I64, mid_fidx as i64);
                                let child = self.call_rt_2_vals(self.rt.rc_get_field, cur_h, idx_v);
                                let uniq_child = self.call_rt_1(self.rt.rc_ensure_unique, child);
                                self.call_rt_3_void(
                                    self.rt.rc_set_field_raw,
                                    cur_h,
                                    mid_fidx as i64,
                                    uniq_child,
                                );
                                cur_h = uniq_child;
                            }
                            let sk = leaf_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                            let is_flt = leaf_ty
                                .as_ref()
                                .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                || self.is_float_expr(value);
                            let new_fv = if *op == AssignOp::Set {
                                rhs
                            } else {
                                let idx_v = self.builder.ins().iconst(types::I64, leaf_fidx as i64);
                                let cur_f = self.call_rt_2_vals(self.rt.rc_get_field, cur_h, idx_v);
                                self.emit_compound_op(cur_f, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                            };
                            if *op != AssignOp::Set || !leaf_is_rc {
                                self.call_rt_3_void(
                                    self.rt.rc_set_field_raw,
                                    cur_h,
                                    leaf_fidx as i64,
                                    new_fv,
                                );
                            } else {
                                self.call_rt_3_void(
                                    self.rt.rc_set_field,
                                    cur_h,
                                    leaf_fidx as i64,
                                    new_fv,
                                );
                            }
                        }
                    }
                    ExprKind::Index {
                        target: list_expr,
                        index,
                    } => {
                        let mut idx_temps = Vec::new();
                        let idx_v = self.lower_expr_borrowed(index, &mut idx_temps)?;
                        if self.terminated {
                            break;
                        }
                        self.flush_temps(&idx_temps);
                        match &list_expr.kind {
                            ExprKind::Ident(vname) => {
                                let arr_info = self
                                    .var_types
                                    .get(vname)
                                    .cloned()
                                    .and_then(|t| self.array_layout(&t));
                                if let Some((elem_ty, _len, stride, false)) = arr_info {
                                    let mut temps = Vec::new();
                                    let rhs = self.lower_expr_borrowed(value, &mut temps)?;
                                    if self.terminated {
                                        break;
                                    }
                                    let base = if let Some((ss, _, _)) = self.stack_array_slots.get(vname).copied() {
                                        self.builder.ins().stack_addr(types::I64, ss, 40)
                                    } else {
                                        let cur_arr = self.load_ident_val(vname)?;
                                        let uniq_arr = self.emit_jit_ensure_unique_cstruct_or_stack(cur_arr);
                                        let var = self.vars[vname];
                                        if self.inout_vars.contains(vname) {
                                            let slot_ptr = self.builder.use_var(var);
                                            self.builder.ins().store(MemFlags::new(), uniq_arr, slot_ptr, 0);
                                        } else {
                                            self.builder.def_var(var, uniq_arr);
                                        }
                                        let c40 = self.builder.ins().iconst(types::I64, 40);
                                        self.builder.ins().iadd(uniq_arr, c40)
                                    };
                                    let sv = self.builder.ins().iconst(types::I64, stride as i64);
                                    let boff = self.builder.ins().imul(idx_v, sv);
                                    let eptr = self.builder.ins().iadd(base, boff);
                                    let sk = scalar_kind_of_ty(&elem_ty, self.alias_bases);
                                    let is_flt = is_float_type_expr(&elem_ty, self.alias_bases) || self.is_float_expr(value);
                                    let new_val = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur_e = self.emit_mem_load(eptr, 0, &elem_ty, false)?;
                                        self.emit_compound_op(cur_e, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    self.emit_mem_store(eptr, 0, new_val, &elem_ty, false)?;
                                    self.flush_temps(&temps);
                                } else {
                                    let elem_ty = self
                                        .var_types
                                        .get(vname)
                                        .and_then(|t| self.list_elem_ty(t));
                                    let elem_is_rc = elem_ty
                                        .as_ref()
                                        .is_some_and(|et| self.type_is_rc(et))
                                        || self.expr_produces_rc(value);
                                    let rhs = if elem_is_rc && *op == AssignOp::Set {
                                        self.lower_expr_owned(value, elem_ty.as_ref())?
                                    } else {
                                        let mut temps = Vec::new();
                                        let v = self.lower_expr_borrowed_expected(value, elem_ty.as_ref(), &mut temps)?;
                                        if !self.terminated {
                                            self.flush_temps(&temps);
                                        }
                                        v
                                    };
                                    if self.terminated {
                                        break;
                                    }
                                    let cur_list = self.load_ident_val(vname)?;
                                    let uniq_list = self.call_rt_1(self.rt.rc_ensure_unique, cur_list);
                                    let var = self.vars[vname];
                                    if self.inout_vars.contains(vname) {
                                        let slot_ptr = self.builder.use_var(var);
                                        self.builder
                                            .ins()
                                            .store(MemFlags::new(), uniq_list, slot_ptr, 0);
                                    } else {
                                        self.builder.def_var(var, uniq_list);
                                    }
                                    if elem_is_rc {
                                        let mv = self.builder.ins().iconst(types::I64, RC_MASK_ALL as i64);
                                        self.call_rt_2_void(self.rt.rc_set_rc_mask, uniq_list, mv);
                                    }
                                    let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                    let is_flt = elem_ty
                                        .as_ref()
                                        .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                        || self.is_float_expr(value);
                                    let new_val = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur_e = self.call_rt_2_vals(self.rt.rc_get_field, uniq_list, idx_v);
                                        self.emit_compound_op(cur_e, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    let fref = self
                                        .module
                                        .declare_func_in_func(self.rt.rc_set_field, self.builder.func);
                                    self.builder.ins().call(fref, &[uniq_list, idx_v, new_val]);
                                }
                            }
                            ExprKind::Field { target: obj, field }
                                if matches!(&obj.kind, ExprKind::Ident(_)) =>
                            {
                                let ExprKind::Ident(vname) = &obj.kind else {
                                    unreachable!()
                                };
                                if let TypeExpr::Named { name: rname, .. } = resolve_alias_ty(&self.infer_expr_type(obj), self.alias_bases)
                                    && let Some((fld_off, elem_ty, stride)) = self.records.get(&rname).and_then(|rl| rl.c_layout.as_ref()).and_then(|cl| cl.fields.iter().find(|f| f.name == *field)).and_then(|cfl| self.array_layout(&cfl.ty).and_then(|(et, _, st, is_rc)| (!is_rc).then_some((cfl.byte_offset, et, st))))
                                {
                                    self.emit_jit_cstruct_field_array_elem_store(vname, fld_off, &elem_ty, stride, idx_v, *op, value, *stmt_id, assign_span.line)?;
                                    continue;
                                }
                                let (fidx, fl) = self.resolve_field_layout(obj, field)?;
                                let elem_ty = fl.as_ref().and_then(|f| self.list_elem_ty(&f.ty));
                                let elem_is_rc = elem_ty
                                    .as_ref()
                                    .is_some_and(|et| self.type_is_rc(et))
                                    || self.expr_produces_rc(value);
                                let rhs = if elem_is_rc && *op == AssignOp::Set {
                                    self.lower_expr_owned(value, elem_ty.as_ref())?
                                } else {
                                    let mut temps = Vec::new();
                                    let v = self.lower_expr_borrowed_expected(value, elem_ty.as_ref(), &mut temps)?;
                                    if !self.terminated {
                                        self.flush_temps(&temps);
                                    }
                                    v
                                };
                                if self.terminated {
                                    break;
                                }
                                let cur_obj = self.load_ident_val(vname)?;
                                let uniq_obj = self.call_rt_1(self.rt.rc_ensure_unique, cur_obj);
                                let var = self.vars[vname];
                                if self.inout_vars.contains(vname) {
                                    let slot_ptr = self.builder.use_var(var);
                                    self.builder
                                        .ins()
                                        .store(MemFlags::new(), uniq_obj, slot_ptr, 0);
                                } else {
                                    self.builder.def_var(var, uniq_obj);
                                }
                                let fidx_v = self.builder.ins().iconst(types::I64, fidx as i64);
                                let cur_list = self.call_rt_2_vals(self.rt.rc_get_field, uniq_obj, fidx_v);
                                let uniq_list = self.call_rt_1(self.rt.rc_ensure_unique, cur_list);
                                self.call_rt_3_void(
                                    self.rt.rc_set_field_raw,
                                    uniq_obj,
                                    fidx as i64,
                                    uniq_list,
                                );
                                if elem_is_rc {
                                    let mv = self.builder.ins().iconst(types::I64, RC_MASK_ALL as i64);
                                    self.call_rt_2_void(self.rt.rc_set_rc_mask, uniq_list, mv);
                                }
                                let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                let is_flt = elem_ty
                                    .as_ref()
                                    .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                    || self.is_float_expr(value);
                                let new_val = if *op == AssignOp::Set {
                                    rhs
                                } else {
                                    let cur_e = self.call_rt_2_vals(self.rt.rc_get_field, uniq_list, idx_v);
                                    self.emit_compound_op(cur_e, rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                };
                                let fref = self
                                    .module
                                    .declare_func_in_func(self.rt.rc_set_field, self.builder.func);
                                self.builder.ins().call(fref, &[uniq_list, idx_v, new_val]);
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                },
                Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    let _ = self.lower_block(body, BlockMode::Discarded, None)?;
                }
                Stmt::Return { value, .. } => {
                    let mut move_skip_var: Option<Variable> = None;
                    let ret_ty_opt = self.fn_ret_ty.clone();
                    let v = match value {
                        Some(e) => {
                            if self.fn_returns_rc {
                                if let ExprKind::Ident(rname) = &e.kind {
                                    if !self.inout_vars.contains(rname) {
                                        if let Some(&rv) = self.vars.get(rname) {
                                            if self.find_owned_var_in_scopes(rv, 0) {
                                                move_skip_var = Some(rv);
                                                self.builder.use_var(rv)
                                            } else {
                                                self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                            }
                                        } else {
                                            self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                        }
                                    } else {
                                        self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                    }
                                } else {
                                    self.lower_expr_owned(e, ret_ty_opt.as_ref())?
                                }
                            } else {
                                let mut temps = Vec::new();
                                let val = self.lower_expr_borrowed_expected(e, ret_ty_opt.as_ref(), &mut temps)?;
                                if !self.terminated {
                                    self.flush_temps(&temps);
                                }
                                val
                            }
                        }
                        None => self.builder.ins().iconst(types::I64, 0),
                    };
                    if self.terminated {
                        break;
                    }
                    self.emit_cleanup_temp_scopes_from(0);
                    self.emit_cleanup_scopes_from(0, move_skip_var);
                    if self.no_cow_active {
                        self.call_rt_0_void(self.rt.no_cow_exit);
                    }
                    if self.trace_active {
                        self.call_rt_0_void(self.rt.trace_pop);
                    }
                    self.builder.ins().return_(&[v]);
                    self.terminated = true;
                    last = v;
                    break;
                }
                Stmt::Break { label, value, .. } => {
                    let target = if let Some(lbl) = label {
                        self.loop_stack
                            .iter()
                            .rev()
                            .find(|l| l.label.as_deref() == Some(lbl.as_str()))
                    } else {
                        self.loop_stack.last()
                    };
                    let (exit_blk, rc_depth, temp_depth, res_var, res_is_rc, res_expected) = target
                        .map(|l| {
                            (
                                l.exit_blk,
                                l.rc_scope_depth,
                                l.temp_scope_depth,
                                l.res_var,
                                l.res_is_rc,
                                l.res_expected.clone(),
                            )
                        })
                        .ok_or_else(|| "`break` used outside of loop".to_string())?;
                    if let Some(vexpr) = value {
                        if let Some(rv) = res_var {
                            let val = if res_is_rc {
                                self.lower_expr_owned(vexpr, res_expected.as_ref())?
                            } else {
                                let mut btemps = Vec::new();
                                let v = self.lower_expr_borrowed_expected(
                                    vexpr,
                                    res_expected.as_ref(),
                                    &mut btemps,
                                )?;
                                if !self.terminated {
                                    self.flush_temps(&btemps);
                                }
                                v
                            };
                            if self.terminated {
                                break;
                            }
                            self.builder.def_var(rv, val);
                        } else {
                            let _ = self.lower_expr_discarded(vexpr)?;
                            if self.terminated {
                                break;
                            }
                        }
                    }
                    self.emit_cleanup_temp_scopes_from(temp_depth);
                    self.emit_cleanup_scopes_from(rc_depth, None);
                    self.builder.ins().jump(exit_blk, &[]);
                    self.terminated = true;
                    break;
                }
                Stmt::Continue { label, .. } => {
                    let target = if let Some(lbl) = label {
                        self.loop_stack
                            .iter()
                            .rev()
                            .find(|l| l.label.as_deref() == Some(lbl.as_str()))
                    } else {
                        self.loop_stack.last()
                    };
                    let (hdr_blk, rc_depth, temp_depth) = target
                        .map(|l| (l.hdr_blk, l.rc_scope_depth, l.temp_scope_depth))
                        .ok_or_else(|| "`continue` used outside of loop".to_string())?;
                    self.emit_cleanup_temp_scopes_from(temp_depth);
                    self.emit_cleanup_scopes_from(rc_depth, None);
                    self.builder.ins().jump(hdr_blk, &[]);
                    self.terminated = true;
                    break;
                }
                Stmt::Assert { cond, proof, span } => {
                    if proof.is_some() {
                        continue;
                    }
                    let mut temps = Vec::new();
                    let c = self.lower_expr_borrowed(cond, &mut temps)?;
                    if self.terminated {
                        break;
                    }
                    self.flush_temps(&temps);
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    let is_ok = self.builder.ins().icmp(IntCC::NotEqual, c, zero);
                    let fail_blk = self.builder.create_block();
                    let cont_blk = self.builder.create_block();
                    self.builder
                        .ins()
                        .brif(is_ok, cont_blk, &[], fail_blk, &[]);
                    self.builder.switch_to_block(fail_blk);
                    self.builder.seal_block(fail_blk);
                    let line_val = self.builder.ins().iconst(types::I64, span.line as i64);
                    self.call_rt_1_void(self.rt.assert_fail, line_val);
                    // Cleanly unwind all live RC scopes & trace frame immediately so post-assert
                    // statements never execute and `live_objects == 0` holds on failure.
                    self.emit_cleanup_temp_scopes_from(0);
                    self.emit_cleanup_scopes_from(0, None);
                    if self.no_cow_active {
                        self.call_rt_0_void(self.rt.no_cow_exit);
                    }
                    if self.trace_active {
                        self.call_rt_0_void(self.rt.trace_pop);
                    }
                    let ret_zero = self.builder.ins().iconst(types::I64, 0);
                    self.builder.ins().return_(&[ret_zero]);
                    self.builder.switch_to_block(cont_blk);
                    self.builder.seal_block(cont_blk);
                }
                Stmt::While { label, cond, body, .. } => {
                    let can_async_preempt = if let Some(ref actx) = self.async_preempt_ctx {
                        self.rc_scopes.iter().all(|s| s.is_empty())
                            && self.temp_rc_scopes.iter().all(|s| s.is_empty())
                            && self.vars.keys().all(|k| actx.frame_slots.contains_key(k))
                    } else {
                        false
                    };
                    let hdr = self.builder.create_block();
                    let loop_blk = self.builder.create_block();
                    let exit_blk = self.builder.create_block();
                    let async_latch = if can_async_preempt {
                        Some(self.builder.create_block())
                    } else {
                        None
                    };
                    self.builder.ins().jump(hdr, &[]);
                    self.builder.switch_to_block(hdr);
                    let mut cond_temps = Vec::new();
                    let c = self.lower_expr_borrowed(cond, &mut cond_temps)?;
                    if self.terminated {
                        if !can_async_preempt {
                            self.builder.seal_block(hdr);
                            self.builder.seal_block(loop_blk);
                            self.builder.seal_block(exit_blk);
                        }
                        break;
                    }
                    self.flush_temps(&cond_temps);
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    let cmp = self.builder.ins().icmp(IntCC::NotEqual, c, zero);
                    self.builder
                        .ins()
                        .brif(cmp, loop_blk, &[], exit_blk, &[]);
                    self.builder.switch_to_block(loop_blk);
                    self.builder.seal_block(loop_blk);

                    self.loop_stack.push(LoopCtx {
                        label: label.clone(),
                        hdr_blk: async_latch.unwrap_or(hdr),
                        exit_blk,
                        rc_scope_depth: self.rc_scopes.len(),
                        temp_scope_depth: self.temp_rc_scopes.len(),
                        res_var: None,
                        res_is_rc: false,
                        res_expected: None,
                    });
                    let _ = self.lower_block(body, BlockMode::Discarded, None)?;
                    self.loop_stack.pop();

                    if let Some(latch) = async_latch {
                        if !self.terminated {
                            self.builder.ins().jump(latch, &[]);
                        }
                        self.builder.switch_to_block(latch);
                        self.emit_async_preempt_backedge(hdr);
                    } else {
                        if !self.terminated {
                            self.builder.ins().jump(hdr, &[]);
                        }
                        self.builder.seal_block(hdr);
                    }
                    self.terminated = false;
                    self.builder.switch_to_block(exit_blk);
                    if !can_async_preempt {
                        self.builder.seal_block(exit_blk);
                    }
                }
                Stmt::Expr { expr, .. } => {
                    let _ = self.lower_expr_discarded(expr)?;
                }
                Stmt::LetTuple { .. } | Stmt::For { .. } | Stmt::Defer { .. } | Stmt::Ghost { .. } => {}
            }
        }

        let mut move_skip_var: Option<Variable> = None;
        if !self.terminated {
            if let Some(tail) = &blk.tail {
                match mode {
                    BlockMode::Owned => {
                        if let ExprKind::Ident(tname) = &tail.kind {
                            if !self.inout_vars.contains(tname) {
                                if let Some(&tv) = self.vars.get(tname) {
                                    if self.find_owned_var_in_scopes(tv, scope_idx) {
                                        move_skip_var = Some(tv);
                                        last = self.builder.use_var(tv);
                                    } else {
                                        last = self.lower_expr_owned(tail, expected_tail_ty)?;
                                    }
                                } else {
                                    last = self.lower_expr_owned(tail, expected_tail_ty)?;
                                }
                            } else {
                                last = self.lower_expr_owned(tail, expected_tail_ty)?;
                            }
                        } else {
                            last = self.lower_expr_owned(tail, expected_tail_ty)?;
                        }
                    }
                    BlockMode::Discarded => {
                        let _ = self.lower_expr_discarded(tail)?;
                    }
                    BlockMode::Scalar => {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed_expected(tail, expected_tail_ty, &mut temps)?;
                        if !self.terminated {
                            self.flush_temps(&temps);
                        }
                        last = v;
                    }
                }
            }
            if !self.terminated {
                self.emit_cleanup_scopes_from(scope_idx, move_skip_var);
            }
        }

        self.rc_scopes.pop();
        self.restore_lexical(saved);
        Ok(last)
    }

    pub(super) fn emit_async_preempt_backedge(&mut self, target_blk: ClifBlock) {
        let Some(actx) = self.async_preempt_ctx.as_mut() else {
            self.builder.ins().jump(target_blk, &[]);
            return;
        };
        let resume_st = actx.next_state_id;
        actx.next_state_id += 1;
        actx.extra_resume_states.push((resume_st, target_blk));
        let frame_val = actx.frame_val;
        let frame_slots = actx.frame_slots.clone();
        let frame_vars = actx.frame_vars.clone();

        let flag_addr = (&raw const taut_rt::systems::taut_preempt_flag) as usize as i64;
        let flag_ptr = self.builder.ins().iconst(types::I64, flag_addr);
        let pf = self.builder.ins().load(types::I32, MemFlags::new(), flag_ptr, 0);
        let z32 = self.builder.ins().iconst(types::I32, 0);
        let need = self.builder.ins().icmp(IntCC::NotEqual, pf, z32);
        let chk_blk = self.builder.create_block();
        let yield_blk = self.builder.create_block();
        self.builder.ins().brif(need, chk_blk, &[], target_blk, &[]);

        self.builder.switch_to_block(chk_blk);
        let sp = self.call_rt_0(self.rt.async_should_preempt);
        let z64 = self.builder.ins().iconst(types::I64, 0);
        let do_y = self.builder.ins().icmp(IntCC::NotEqual, sp, z64);
        self.builder.ins().brif(do_y, yield_blk, &[], target_blk, &[]);

        self.builder.switch_to_block(yield_blk);
        for (vname, slot) in &frame_slots {
            if let Some(&var) = frame_vars.get(vname) {
                let cur_v = self.builder.use_var(var);
                self.call_rt_3_void(self.rt.rc_set_field_raw, frame_val, *slot, cur_v);
            }
        }
        let zclear = self.builder.ins().iconst(types::I64, 0);
        self.call_rt_3_void(self.rt.rc_set_field_raw, frame_val, 3, zclear);
        let st_v = self.builder.ins().iconst(types::I64, resume_st);
        self.call_rt_3_void(self.rt.rc_set_field_raw, frame_val, 0, st_v);
        let pend_ret = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().return_(&[pend_ret]);
    }

    fn emit_unit_enum_const(&mut self, tag: i64) -> (Value, bool) {
        if let Some(&did) = self.unit_enum_data_ids.get(&tag) {
            let gv = self.module.declare_data_in_func(did, self.builder.func);
            return (self.builder.ins().symbol_value(types::I64, gv), false);
        }
        (self.call_rt_2(self.rt.rc_alloc, tag, 0), true)
    }

    pub(super) fn lower_expr_owned(
        &mut self,
        expr: &Expr,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<Value, String> {
        match &expr.kind {
            ExprKind::Ident(s) => {
                if s == "self" {
                    if let Some(sv) = self.self_var.clone() {
                        let var = self.vars[&sv];
                        return Ok(self.builder.use_var(var));
                    }
                }
                if s == "None" {
                    return Ok(self.emit_unit_enum_const(TAG_NONE).0);
                }
                if let Some(&etag) = self.enum_tags.get(s) {
                    if !self.vars.contains_key(s) {
                        return Ok(self.emit_unit_enum_const(etag).0);
                    }
                }
                let val = self.load_ident_val(s)?;
                if let Some(vt) = self.var_types.get(s).cloned()
                    && self.is_c_value_type(&vt)
                    && (self.stack_array_slots.contains_key(s) || !self.owned_rc_vars.contains(s))
                {
                    let (sz, _) = self.layout_engine.size_and_align(&vt);
                    return Ok(self.emit_jit_materialize_if_stack_cstruct(val, sz));
                }
                let any_into_rc = self
                    .var_types
                    .get(s)
                    .is_some_and(|t| matches!(t, TypeExpr::Named { name, .. } if name == "Any"))
                    && expected_ty.is_some_and(|et| self.type_is_rc(et));
                if self.is_rc_ident(s) || any_into_rc {
                    Ok(self.call_rt_1(self.rt.rc_inc, val))
                } else {
                    Ok(val)
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    let key = format!("{}.{}", ename, field);
                    if let Some(&tag) = self.enum_tags.get(&key) {
                        return Ok(self.emit_unit_enum_const(tag).0);
                    }
                }
                let c_field_info = match resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases) {
                    TypeExpr::Named { name: rname, .. } => self
                        .records
                        .get(&rname)
                        .and_then(|rl| rl.c_layout.as_ref())
                        .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                        .cloned(),
                    _ => None,
                };
                if let Some(cfl) = c_field_info {
                    let mut temps = Vec::new();
                    let obj = self.lower_expr_borrowed(target, &mut temps)?;
                    if self.terminated {
                        return Ok(obj);
                    }
                    let base = self.call_rt_1(self.rt.cstruct_data_ptr, obj);
                    let val = self.emit_mem_load(base, cfl.byte_offset as i32, &cfl.ty, false)?;
                    self.flush_temps(&temps);
                    return Ok(val);
                }
                let (idx, fl) = self.resolve_field_layout(target, field)?;
                let mut temps = Vec::new();
                let obj = self.lower_expr_borrowed(target, &mut temps)?;
                if self.terminated {
                    return Ok(obj);
                }
                let idx_v = self.builder.ins().iconst(types::I64, idx as i64);
                let mut val = self.call_rt_2_vals(self.rt.rc_get_field, obj, idx_v);
                if fl.as_ref().is_some_and(|f| f.is_rc) {
                    val = self.call_rt_1(self.rt.rc_inc, val);
                }
                self.flush_temps(&temps);
                Ok(val)
            }
            ExprKind::Index { target, index } => {
                let target_ty = self.infer_expr_type(target);
                if let Some((elem_ty, _len, stride, false)) = self.array_layout(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok(t);
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok(i);
                    }
                    let base = self.call_rt_1(self.rt.cstruct_data_ptr, t);
                    let sv = self.builder.ins().iconst(types::I64, stride as i64);
                    let boff = self.builder.ins().imul(i, sv);
                    let eptr = self.builder.ins().iadd(base, boff);
                    let res = self.emit_mem_load(eptr, 0, &elem_ty, false)?;
                    self.flush_temps(&itemps);
                    self.flush_temps(&ttemps);
                    return Ok(res);
                }
                let elem_is_rc = self
                    .list_elem_ty(&target_ty)
                    .is_some_and(|et| self.type_is_rc(&et));
                let mut ttemps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                if self.terminated {
                    return Ok(t);
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let i = self.lower_expr_borrowed(index, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok(i);
                }
                let mut res = self.call_rt_2_vals(self.rt.rc_get_field, t, i);
                if elem_is_rc {
                    res = self.call_rt_1(self.rt.rc_inc, res);
                }
                self.flush_temps(&itemps);
                self.flush_temps(&ttemps);
                Ok(res)
            }
            ExprKind::TupleIndex { target, index } => {
                let elem_is_rc = match resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases) {
                    TypeExpr::Tuple(es, _) => es.get(*index).is_some_and(|et| self.type_is_rc(et)),
                    _ => expected_ty.is_some_and(|t| self.type_is_rc(t)),
                };
                let mut temps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut temps)?;
                if self.terminated {
                    return Ok(t);
                }
                let idx_v = self.builder.ins().iconst(types::I64, *index as i64);
                let mut res = self.call_rt_2_vals(self.rt.rc_get_field, t, idx_v);
                if elem_is_rc {
                    res = self.call_rt_1(self.rt.rc_inc, res);
                }
                self.flush_temps(&temps);
                Ok(res)
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(f) if f == "__closure_get") && args.len() == 2 =>
            {
                let mut ttemps = Vec::new();
                let env = self.lower_expr_borrowed(&args[0].value, &mut ttemps)?;
                if self.terminated {
                    return Ok(env);
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let idx = self.lower_expr_borrowed(&args[1].value, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok(idx);
                }
                let mut res = self.call_rt_2_vals(self.rt.rc_get_field, env, idx);
                if expected_ty.is_some_and(|t| self.type_is_rc(t)) {
                    res = self.call_rt_1(self.rt.rc_inc, res);
                }
                self.flush_temps(&itemps);
                self.flush_temps(&ttemps);
                Ok(res)
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let fallback = expected_ty.is_none().then(|| self.infer_expr_type(expr));
                self.lower_if(
                    cond,
                    then_block,
                    else_branch.as_deref(),
                    BlockMode::Owned,
                    expected_ty.or(fallback.as_ref()),
                )
            }
            ExprKind::Match { scrutinee, arms } => {
                let fallback = expected_ty.is_none().then(|| self.infer_expr_type(expr));
                self.lower_match(scrutinee, arms, BlockMode::Owned, expected_ty.or(fallback.as_ref()))
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => self.lower_block(blk, BlockMode::Owned, expected_ty),
            _ => self.lower_expr_fresh(expr, expected_ty),
        }
    }

    pub(super) fn lower_expr_discarded(&mut self, expr: &Expr) -> Result<Value, String> {
        match &expr.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => self.lower_if(cond, then_block, else_branch.as_deref(), BlockMode::Discarded, None),
            ExprKind::Match { scrutinee, arms } => self.lower_match(scrutinee, arms, BlockMode::Discarded, None),
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => self.lower_block(blk, BlockMode::Discarded, None),
            _ => {
                let mut temps = Vec::new();
                let _ = self.lower_expr_borrowed(expr, &mut temps)?;
                if !self.terminated {
                    self.flush_temps(&temps);
                }
                Ok(self.builder.ins().iconst(types::I64, 0))
            }
        }
    }

    pub(super) fn emit_float_lit_for_expected(
        &mut self,
        x: f64,
        expected_ty: Option<&TypeExpr>,
    ) -> Value {
        match expected_ty.and_then(|t| scalar_kind_of_ty(t, self.alias_bases)) {
            Some(ScalarKind::F32) => self
                .builder
                .ins()
                .iconst(types::I64, (x as f32).to_bits() as u32 as i64),
            Some(ScalarKind::F16) => {
                let b = self.builder.ins().iconst(types::I64, x.to_bits() as i64);
                self.call_rt_1(self.rt.f64_to_f16, b)
            }
            Some(ScalarKind::BF16) => {
                let b = self.builder.ins().iconst(types::I64, x.to_bits() as i64);
                self.call_rt_1(self.rt.f64_to_bf16, b)
            }
            _ => self.builder.ins().iconst(types::I64, x.to_bits() as i64),
        }
    }

    pub(super) fn lower_expr_borrowed_expected(
        &mut self,
        expr: &Expr,
        expected_ty: Option<&TypeExpr>,
        temps: &mut Vec<Value>,
    ) -> Result<Value, String> {
        let narrow_float = matches!(
            expected_ty.and_then(|t| scalar_kind_of_ty(t, self.alias_bases)),
            Some(ScalarKind::F32 | ScalarKind::F16 | ScalarKind::BF16)
        );
        if narrow_float {
            match &expr.kind {
                ExprKind::Float(x) => {
                    return Ok(self.emit_float_lit_for_expected(*x, expected_ty));
                }
                ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: inner,
                } if matches!(inner.kind, ExprKind::Float(_)) => {
                    if let ExprKind::Float(x) = inner.kind {
                        return Ok(self.emit_float_lit_for_expected(-x, expected_ty));
                    }
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    return self.lower_if(
                        cond,
                        then_block,
                        else_branch.as_deref(),
                        BlockMode::Scalar,
                        expected_ty,
                    );
                }
                ExprKind::Match { scrutinee, arms } => {
                    return self.lower_match(scrutinee, arms, BlockMode::Scalar, expected_ty);
                }
                ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                    return self.lower_block(blk, BlockMode::Scalar, expected_ty);
                }
                _ => {}
            }
        }
        self.lower_expr_borrowed(expr, temps)
    }

    pub(super) fn lower_expr_borrowed(&mut self, expr: &Expr, temps: &mut Vec<Value>) -> Result<Value, String> {
        match &expr.kind {
            ExprKind::Int(n) => Ok(self.builder.ins().iconst(types::I64, *n)),
            ExprKind::Float(x) => Ok(self.builder.ins().iconst(types::I64, x.to_bits() as i64)),
            ExprKind::Bool(b) => Ok(self
                .builder
                .ins()
                .iconst(types::I64, if *b { 1 } else { 0 })),
            ExprKind::Ident(s) => {
                if s == "self" {
                    if let Some(sv) = self.self_var.clone() {
                        let var = self.vars[&sv];
                        return Ok(self.builder.use_var(var));
                    }
                }
                if s == "None" {
                    let (v, needs_drop) = self.emit_unit_enum_const(TAG_NONE);
                    if needs_drop {
                        temps.push(v);
                    }
                    return Ok(v);
                }
                if let Some(&etag) = self.enum_tags.get(s) {
                    if !self.vars.contains_key(s) {
                        let (v, needs_drop) = self.emit_unit_enum_const(etag);
                        if needs_drop {
                            temps.push(v);
                        }
                        return Ok(v);
                    }
                }
                self.load_ident_val(s)
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    let key = format!("{}.{}", ename, field);
                    if let Some(&tag) = self.enum_tags.get(&key) {
                        let (v, needs_drop) = self.emit_unit_enum_const(tag);
                        if needs_drop {
                            temps.push(v);
                        }
                        return Ok(v);
                    }
                }
                let c_field_info = match resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases) {
                    TypeExpr::Named { name: rname, .. } => self
                        .records
                        .get(&rname)
                        .and_then(|rl| rl.c_layout.as_ref())
                        .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                        .cloned(),
                    _ => None,
                };
                if let Some(cfl) = c_field_info {
                    let obj = self.lower_expr_borrowed(target, temps)?;
                    if self.terminated {
                        return Ok(obj);
                    }
                    let base = self.call_rt_1(self.rt.cstruct_data_ptr, obj);
                    let val = self.emit_mem_load(base, cfl.byte_offset as i32, &cfl.ty, false)?;
                    if self.is_c_value_type(&cfl.ty) {
                        temps.push(val);
                    }
                    return Ok(val);
                }
                let (idx, _) = self.resolve_field_layout(target, field)?;
                let obj = self.lower_expr_borrowed(target, temps)?;
                if self.terminated {
                    return Ok(obj);
                }
                let idx_v = self.builder.ins().iconst(types::I64, idx as i64);
                Ok(self.call_rt_2_vals(self.rt.rc_get_field, obj, idx_v))
            }
            ExprKind::Index { target, index } => {
                let target_ty = self.infer_expr_type(target);
                if let Some((elem_ty, _len, stride, false)) = self.array_layout(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok(t);
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok(i);
                    }
                    temps.extend(ttemps);
                    temps.extend(itemps);
                    let base = self.call_rt_1(self.rt.cstruct_data_ptr, t);
                    let sv = self.builder.ins().iconst(types::I64, stride as i64);
                    let boff = self.builder.ins().imul(i, sv);
                    let eptr = self.builder.ins().iadd(base, boff);
                    let val = self.emit_mem_load(eptr, 0, &elem_ty, false)?;
                    if self.is_c_value_type(&elem_ty) {
                        temps.push(val);
                    }
                    return Ok(val);
                }
                let mut ttemps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                if self.terminated {
                    return Ok(t);
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let i = self.lower_expr_borrowed(index, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok(i);
                }
                temps.extend(ttemps);
                temps.extend(itemps);
                Ok(self.call_rt_2_vals(self.rt.rc_get_field, t, i))
            }
            ExprKind::TupleIndex { target, index } => {
                let t = self.lower_expr_borrowed(target, temps)?;
                if self.terminated {
                    return Ok(t);
                }
                let idx_v = self.builder.ins().iconst(types::I64, *index as i64);
                Ok(self.call_rt_2_vals(self.rt.rc_get_field, t, idx_v))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let want_owned = self.expr_produces_rc(expr);
                let mode = if want_owned { BlockMode::Owned } else { BlockMode::Scalar };
                let v = self.lower_if(cond, then_block, else_branch.as_deref(), mode, None)?;
                if want_owned && !self.terminated {
                    temps.push(v);
                }
                Ok(v)
            }
            ExprKind::Match { scrutinee, arms } => {
                let want_owned = self.expr_produces_rc(expr);
                let mode = if want_owned { BlockMode::Owned } else { BlockMode::Scalar };
                let inferred = want_owned.then(|| self.infer_expr_type(expr));
                let v = self.lower_match(scrutinee, arms, mode, inferred.as_ref())?;
                if want_owned && !self.terminated {
                    temps.push(v);
                }
                Ok(v)
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                let want_owned = self.expr_produces_rc(expr);
                let mode = if want_owned { BlockMode::Owned } else { BlockMode::Scalar };
                let v = self.lower_block(blk, mode, None)?;
                if want_owned && !self.terminated {
                    temps.push(v);
                }
                Ok(v)
            }
            ExprKind::Call { callee, args }
                if args.len() == 1
                    && matches!(
                        &callee.kind,
                        ExprKind::Ident(f) if f == "text_cstr_ptr" || f == "bytes_ptr"
                    ) =>
            {
                let ExprKind::Ident(fname) = &callee.kind else {
                    unreachable!()
                };
                // Keep the backing Text/Bytes temporary alive in caller's `temps`
                // until the enclosing call (e.g. `strlen(text_cstr_ptr(...))`) finishes!
                let arg_v = self.lower_expr_borrowed(&args[0].value, temps)?;
                if self.terminated {
                    return Ok(arg_v);
                }
                let fid = *self
                    .func_ids
                    .get(fname)
                    .ok_or_else(|| format!("missing core syscall `{}`", fname))?;
                Ok(self.call_rt_1(fid, arg_v))
            }
            _ => {
                let v = self.lower_expr_fresh(expr, None)?;
                if self.expr_produces_rc(expr) && !self.terminated {
                    temps.push(v);
                }
                Ok(v)
            }
        }
    }

    pub(super) fn load_ident_val(&mut self, s: &str) -> Result<Value, String> {
        if let Some(&var) = self.vars.get(s) {
            if self.inout_vars.contains(s) {
                let slot_ptr = self.builder.use_var(var);
                Ok(self
                    .builder
                    .ins()
                    .load(types::I64, MemFlags::new(), slot_ptr, 0))
            } else {
                Ok(self.builder.use_var(var))
            }
        } else if let Some(binding) = self.static_bindings.get(s).cloned() {
            let slot_ptr = self.static_binding_addr(&binding);
            Ok(self
                .builder
                .ins()
                .load(types::I64, MemFlags::new(), slot_ptr, 0))
        } else {
            Err(format!("undefined variable `{}` in codegen", s))
        }
    }

    pub(super) fn lower_if(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_branch: Option<&Expr>,
        mode: BlockMode,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<Value, String> {
        let inferred_nf = if expected_ty.is_none() {
            let check_e = |e: &Expr| -> Option<TypeExpr> {
                let ty = self.infer_expr_type(e);
                match scalar_kind_of_ty(&ty, self.alias_bases) {
                    Some(ScalarKind::F32) => Some(named_ty("Float32")),
                    Some(ScalarKind::F16) => Some(named_ty("Float16")),
                    Some(ScalarKind::BF16) => Some(named_ty("BFloat16")),
                    _ => None,
                }
            };
            let t_nf = then_block.tail.as_deref().and_then(check_e);
            let e_nf = else_branch.and_then(|eb| match &eb.kind {
                ExprKind::Block(b) => b.tail.as_deref().and_then(check_e),
                _ => check_e(eb),
            });
            t_nf.or(e_nf)
        } else {
            None
        };
        let eff_expected = expected_ty.or(inferred_nf.as_ref());
        let mut ctemps = Vec::new();
        let c = self.lower_expr_borrowed(cond, &mut ctemps)?;
        if self.terminated {
            return Ok(c);
        }
        self.flush_temps(&ctemps);

        let z = self.builder.ins().iconst(types::I64, 0);
        let cmp = self.builder.ins().icmp(IntCC::NotEqual, c, z);
        let then_b = self.builder.create_block();
        let else_b = self.builder.create_block();
        let merge_b = self.builder.create_block();
        self.builder.append_block_param(merge_b, types::I64);
        self.builder
            .ins()
            .brif(cmp, then_b, &[], else_b, &[]);

        self.builder.switch_to_block(then_b);
        self.builder.seal_block(then_b);
        let tv = self.lower_block(then_block, mode, eff_expected)?;
        let then_term = self.terminated;
        if !then_term {
            self.builder.ins().jump(merge_b, &[tv.into()]);
        }
        self.terminated = false;

        self.builder.switch_to_block(else_b);
        self.builder.seal_block(else_b);
        let ev = match else_branch {
            Some(eb) => match mode {
                BlockMode::Owned => self.lower_expr_owned(eb, eff_expected)?,
                BlockMode::Discarded => self.lower_expr_discarded(eb)?,
                BlockMode::Scalar => {
                    let mut etemps = Vec::new();
                    let v = self.lower_expr_borrowed_expected(eb, eff_expected, &mut etemps)?;
                    if !self.terminated {
                        self.flush_temps(&etemps);
                    }
                    v
                }
            },
            None => self.builder.ins().iconst(types::I64, 0),
        };
        let else_term = self.terminated;
        if !else_term {
            self.builder.ins().jump(merge_b, &[ev.into()]);
        }

        self.builder.switch_to_block(merge_b);
        self.builder.seal_block(merge_b);
        if then_term && else_term {
            self.builder.ins().trap(TrapCode::unwrap_user(1));
            self.terminated = true;
            return Ok(self.builder.block_params(merge_b)[0]);
        }
        self.terminated = false;
        Ok(self.builder.block_params(merge_b)[0])
    }

    pub(super) fn emit_pattern_check(
        &mut self,
        val: Value,
        ty: &TypeExpr,
        pat: &Pattern,
        fail_b: ClifBlock,
        bindings: &mut Vec<(String, Value, TypeExpr)>,
    ) -> Result<(), String> {
        let base = resolve_alias_ty(ty, self.alias_bases);
        match pat {
            Pattern::Wildcard(_) | Pattern::ConstRange { .. } => Ok(()),
            Pattern::Ident(name, _) => {
                if name != "_" {
                    bindings.push((name.clone(), val, ty.clone()));
                }
                Ok(())
            }
            Pattern::Int(n, _) => {
                let pv = self.builder.ins().iconst(types::I64, *n);
                let eq = self.builder.ins().icmp(IntCC::Equal, val, pv);
                let ok_b = self.builder.create_block();
                self.builder.ins().brif(eq, ok_b, &[], fail_b, &[]);
                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                Ok(())
            }
            Pattern::Range { start, end, inclusive, .. } => {
                let is_unsigned = matches!(
                    &base,
                    TypeExpr::Named { name, .. }
                        if matches!(name.as_str(), "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte")
                );
                let lo = self.builder.ins().iconst(types::I64, *start);
                let hi = self.builder.ins().iconst(types::I64, *end);
                let ge_cc = if is_unsigned { IntCC::UnsignedGreaterThanOrEqual } else { IntCC::SignedGreaterThanOrEqual };
                let hi_cc = match (is_unsigned, *inclusive) {
                    (true, true) => IntCC::UnsignedLessThanOrEqual,
                    (true, false) => IntCC::UnsignedLessThan,
                    (false, true) => IntCC::SignedLessThanOrEqual,
                    (false, false) => IntCC::SignedLessThan,
                };
                let c_lo = self.builder.ins().icmp(ge_cc, val, lo);
                let c_hi = self.builder.ins().icmp(hi_cc, val, hi);
                let ok = self.builder.ins().band(c_lo, c_hi);
                let ok_b = self.builder.create_block();
                self.builder.ins().brif(ok, ok_b, &[], fail_b, &[]);
                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                Ok(())
            }
            Pattern::Bind { name, pat, .. } => {
                self.emit_pattern_check(val, ty, pat, fail_b, bindings)?;
                if name != "_" {
                    bindings.push((name.clone(), val, ty.clone()));
                }
                Ok(())
            }
            Pattern::Bool(b, _) => {
                let pv = self.builder.ins().iconst(types::I64, if *b { 1 } else { 0 });
                let eq = self.builder.ins().icmp(IntCC::Equal, val, pv);
                let ok_b = self.builder.create_block();
                self.builder.ins().brif(eq, ok_b, &[], fail_b, &[]);
                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                Ok(())
            }
            Pattern::Str(s, _) => {
                let boxed: Box<[u8]> = s.as_bytes().to_vec().into_boxed_slice();
                let ptr = boxed.as_ptr() as i64;
                let len = boxed.len() as i64;
                self.interned_strings.push(boxed);
                let ptxt = self.call_rt_2(self.rt.text_new, ptr, len);
                let teq = self.call_rt_2_vals(self.rt.text_eq, val, ptxt);
                self.call_rt_1_void(self.rt.rc_dec, ptxt);
                let zero = self.builder.ins().iconst(types::I64, 0);
                let eq = self.builder.ins().icmp(IntCC::NotEqual, teq, zero);
                let ok_b = self.builder.create_block();
                self.builder.ins().brif(eq, ok_b, &[], fail_b, &[]);
                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                Ok(())
            }
            Pattern::Tuple(subpats, _) => {
                let elems = match &base {
                    TypeExpr::Tuple(es, _) => es.clone(),
                    _ => Vec::new(),
                };
                for (idx, sp) in subpats.iter().enumerate() {
                    if matches!(sp, Pattern::Wildcard(_)) {
                        continue;
                    }
                    let idx_v = self.builder.ins().iconst(types::I64, idx as i64);
                    let ev = self.call_rt_2_vals(self.rt.rc_get_field, val, idx_v);
                    let ety = elems.get(idx).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.emit_pattern_check(ev, &ety, sp, fail_b, bindings)?;
                }
                Ok(())
            }
            Pattern::Record { name, fields, .. } => {
                let rname = match &base {
                    TypeExpr::Named { name: sn, .. } if self.records.contains_key(sn) => sn.as_str(),
                    _ => name.rsplit('.').next().unwrap_or(name.as_str()),
                };
                let rec = self
                    .records
                    .get(rname)
                    .cloned()
                    .ok_or_else(|| format!("unknown record `{}` in JIT match pattern", name))?;
                if let Some(cl) = &rec.c_layout {
                    let base_ptr = self.call_rt_1(self.rt.cstruct_data_ptr, val);
                    for (fname, sp) in fields {
                        if matches!(sp, Pattern::Wildcard(_)) {
                            continue;
                        }
                        let cfl = cl
                            .fields
                            .iter()
                            .find(|f| &f.name == fname)
                            .ok_or_else(|| format!("unknown field `{}` on c-struct `{}`", fname, rname))?;
                        let fv = self.emit_mem_load(base_ptr, cfl.byte_offset as i32, &cfl.ty, false)?;
                        self.emit_pattern_check(fv, &cfl.ty, sp, fail_b, bindings)?;
                    }
                } else {
                    for (fname, sp) in fields {
                        if matches!(sp, Pattern::Wildcard(_)) {
                            continue;
                        }
                        let (idx, fl) = rec
                            .fields
                            .iter()
                            .enumerate()
                            .find(|(_, f)| &f.name == fname)
                            .ok_or_else(|| format!("unknown field `{}` on record `{}`", fname, rname))?;
                        let idx_v = self.builder.ins().iconst(types::I64, idx as i64);
                        let fv = self.call_rt_2_vals(self.rt.rc_get_field, val, idx_v);
                        self.emit_pattern_check(fv, &fl.ty, sp, fail_b, bindings)?;
                    }
                }
                Ok(())
            }
            Pattern::Variant { name, binding, .. } => {
                let tag = *self
                    .enum_tags
                    .get(name)
                    .ok_or_else(|| format!("unknown enum variant `{}` in match", name))?;
                let actual_tag = self.call_rt_1(self.rt.rc_get_tag, val);
                let pv = self.builder.ins().iconst(types::I64, tag);
                let eq = self.builder.ins().icmp(IntCC::Equal, actual_tag, pv);
                let ok_b = self.builder.create_block();
                self.builder.ins().brif(eq, ok_b, &[], fail_b, &[]);
                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                if let Some(bname) = binding {
                    if bname != "_" {
                        let zero = self.builder.ins().iconst(types::I64, 0);
                        let payload = self.call_rt_2_vals(self.rt.rc_get_field, val, zero);
                        let bty = self.infer_match_binding_type(ty, name);
                        bindings.push((bname.clone(), payload, bty));
                    }
                }
                Ok(())
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let tag = *self
                    .enum_tags
                    .get(name)
                    .ok_or_else(|| format!("unknown enum variant `{}` in match", name))?;
                let actual_tag = self.call_rt_1(self.rt.rc_get_tag, val);
                let pv = self.builder.ins().iconst(types::I64, tag);
                let eq = self.builder.ins().icmp(IntCC::Equal, actual_tag, pv);
                let ok_b = self.builder.create_block();
                self.builder.ins().brif(eq, ok_b, &[], fail_b, &[]);
                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                let ptys = self.resolve_variant_payload_tys(&base, name);
                for (idx, sp) in patterns.iter().enumerate() {
                    if matches!(sp, Pattern::Wildcard(_)) {
                        continue;
                    }
                    let idx_v = self.builder.ins().iconst(types::I64, idx as i64);
                    let fv = self.call_rt_2_vals(self.rt.rc_get_field, val, idx_v);
                    let pty = ptys.get(idx).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.emit_pattern_check(fv, &pty, sp, fail_b, bindings)?;
                }
                Ok(())
            }
        }
    }

    pub(super) fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        mode: BlockMode,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<Value, String> {
        let scrutinee_ty = self.infer_expr_type(scrutinee);
        let inferred_match_nf = if expected_ty.is_none() {
            arms.iter().find_map(|arm| {
                let mut av = BTreeMap::new();
                for p in &arm.patterns {
                    self.bind_pattern_types_for_infer(&scrutinee_ty, p, &mut av);
                }
                let ty = self.infer_expr_type_with(&arm.body, &av);
                match scalar_kind_of_ty(&ty, self.alias_bases) {
                    Some(ScalarKind::F32) => Some(named_ty("Float32")),
                    Some(ScalarKind::F16) => Some(named_ty("Float16")),
                    Some(ScalarKind::BF16) => Some(named_ty("BFloat16")),
                    _ => None,
                }
            })
        } else {
            None
        };
        let expected_ty = expected_ty.or(inferred_match_nf.as_ref());

        let mut match_temps = Vec::new();
        let sv = self.lower_expr_borrowed(scrutinee, &mut match_temps)?;
        if self.terminated {
            return Ok(sv);
        }
        let temp_scope_idx = self.temp_rc_scopes.len();
        self.temp_rc_scopes.push(match_temps);

        let merge_b = self.builder.create_block();
        self.builder.append_block_param(merge_b, types::I64);
        let mut any_reachable_merge = false;

        for arm in arms {
            let is_unconditional_wild = arm.guard.is_none()
                && arm.patterns.len() == 1
                && matches!(arm.patterns[0], Pattern::Wildcard(_));
            if is_unconditional_wild {
                let v = match mode {
                    BlockMode::Owned => self.lower_expr_owned(&arm.body, expected_ty)?,
                    BlockMode::Discarded => self.lower_expr_discarded(&arm.body)?,
                    BlockMode::Scalar => {
                        let mut atemps = Vec::new();
                        let av = self.lower_expr_borrowed_expected(&arm.body, expected_ty, &mut atemps)?;
                        if !self.terminated {
                            self.flush_temps(&atemps);
                        }
                        av
                    }
                };
                if !self.terminated {
                    self.builder.ins().jump(merge_b, &[v.into()]);
                    any_reachable_merge = true;
                }
                self.terminated = false;
                self.builder.switch_to_block(merge_b);
                self.builder.seal_block(merge_b);
                let mt = self.temp_rc_scopes.pop().unwrap();
                if !any_reachable_merge {
                    self.builder.ins().trap(TrapCode::unwrap_user(2));
                    self.terminated = true;
                    return Ok(self.builder.block_params(merge_b)[0]);
                }
                self.flush_temps(&mt);
                return Ok(self.builder.block_params(merge_b)[0]);
            }

            let next_b = self.builder.create_block();
            let mut bindings: Vec<(String, Value, TypeExpr)> = Vec::new();

            if arm.patterns.len() == 1 {
                self.emit_pattern_check(sv, &scrutinee_ty, &arm.patterns[0], next_b, &mut bindings)?;
            } else {
                let matched_b = self.builder.create_block();
                for (pi, p) in arm.patterns.iter().enumerate() {
                    let fail_target = if pi + 1 < arm.patterns.len() {
                        self.builder.create_block()
                    } else {
                        next_b
                    };
                    let mut pbinds = Vec::new();
                    self.emit_pattern_check(sv, &scrutinee_ty, p, fail_target, &mut pbinds)?;
                    self.builder.ins().jump(matched_b, &[]);
                    if pi + 1 < arm.patterns.len() {
                        self.builder.switch_to_block(fail_target);
                        self.builder.seal_block(fail_target);
                    }
                }
                self.builder.switch_to_block(matched_b);
                self.builder.seal_block(matched_b);
            }

            let saved_arm = self.save_lexical();
            let arm_scope_idx = self.rc_scopes.len();
            self.rc_scopes.push(Vec::new());
            for (bname, bval, bty) in bindings {
                let bvar = self.declare_fresh_var(&bname, types::I64);
                if self.type_is_rc(&bty) {
                    let retained = self.call_rt_1(self.rt.rc_inc, bval);
                    self.builder.def_var(bvar, retained);
                    self.borrowed_rc_vars.remove(&bname);
                    self.owned_rc_vars.insert(bname.clone());
                    self.rc_scopes[arm_scope_idx].push((bname.clone(), bvar));
                } else {
                    self.builder.def_var(bvar, bval);
                    self.owned_rc_vars.remove(&bname);
                    self.borrowed_rc_vars.remove(&bname);
                }
                self.var_types.insert(bname, bty);
            }
            let arm_has_rc_bindings = !self.rc_scopes[arm_scope_idx].is_empty();
            if let Some(guard_expr) = &arm.guard {
                let mut gtemps = Vec::new();
                let gv = self.lower_expr_borrowed(guard_expr, &mut gtemps)?;
                if self.terminated {
                    self.rc_scopes.pop();
                    self.restore_lexical(saved_arm);
                    self.terminated = false;
                    self.builder.switch_to_block(next_b);
                    self.builder.seal_block(next_b);
                    continue;
                }
                self.flush_temps(&gtemps);
                let gz = self.builder.ins().iconst(types::I64, 0);
                let gc = self.builder.ins().icmp(IntCC::NotEqual, gv, gz);
                let body_b = self.builder.create_block();
                if arm_has_rc_bindings {
                    let gfail_b = self.builder.create_block();
                    self.builder.ins().brif(gc, body_b, &[], gfail_b, &[]);
                    self.builder.switch_to_block(gfail_b);
                    self.builder.seal_block(gfail_b);
                    self.emit_cleanup_scopes_from(arm_scope_idx, None);
                    self.builder.ins().jump(next_b, &[]);
                } else {
                    self.builder.ins().brif(gc, body_b, &[], next_b, &[]);
                }
                self.builder.switch_to_block(body_b);
                self.builder.seal_block(body_b);
            }
            let mut move_skip_var: Option<Variable> = None;
            let v = match mode {
                BlockMode::Owned => {
                    if let ExprKind::Ident(tname) = &arm.body.kind {
                        if !self.inout_vars.contains(tname) {
                            if let Some(&tv) = self.vars.get(tname) {
                                if self.find_owned_var_in_scopes(tv, arm_scope_idx) {
                                    move_skip_var = Some(tv);
                                    self.builder.use_var(tv)
                                } else {
                                    self.lower_expr_owned(&arm.body, expected_ty)?
                                }
                            } else {
                                self.lower_expr_owned(&arm.body, expected_ty)?
                            }
                        } else {
                            self.lower_expr_owned(&arm.body, expected_ty)?
                        }
                    } else {
                        self.lower_expr_owned(&arm.body, expected_ty)?
                    }
                }
                BlockMode::Discarded => self.lower_expr_discarded(&arm.body)?,
                BlockMode::Scalar => {
                    let mut atemps = Vec::new();
                    let av = self.lower_expr_borrowed_expected(&arm.body, expected_ty, &mut atemps)?;
                    if !self.terminated {
                        self.flush_temps(&atemps);
                    }
                    av
                }
            };
            if !self.terminated {
                self.emit_cleanup_scopes_from(arm_scope_idx, move_skip_var);
            }
            self.rc_scopes.pop();
            self.restore_lexical(saved_arm);
            if !self.terminated {
                self.builder.ins().jump(merge_b, &[v.into()]);
                any_reachable_merge = true;
            }
            self.terminated = false;

            self.builder.switch_to_block(next_b);
            self.builder.seal_block(next_b);
        }

        let zero = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().jump(merge_b, &[zero.into()]);
        self.builder.switch_to_block(merge_b);
        self.builder.seal_block(merge_b);
        let mt = self.temp_rc_scopes.remove(temp_scope_idx);
        self.flush_temps(&mt);
        Ok(self.builder.block_params(merge_b)[0])
    }

    fn emit_is_unique_rc_obj(&mut self, obj: Value) -> Value {
        let zero = self.builder.ins().iconst(types::I64, 0);
        let is_nn = self.builder.ins().icmp(IntCC::NotEqual, obj, zero);
        let check_blk = self.builder.create_block();
        let merge_blk = self.builder.create_block();
        self.builder.append_block_param(merge_blk, types::I64);
        self.builder
            .ins()
            .brif(is_nn, check_blk, &[], merge_blk, &[zero.into()]);
        self.builder.switch_to_block(check_blk);
        self.builder.seal_block(check_blk);
        let rc_val = self.builder.ins().load(types::I64, MemFlags::new(), obj, 0);
        let one = self.builder.ins().iconst(types::I64, 1);
        let eq1 = self.builder.ins().icmp(IntCC::Equal, rc_val, one);
        let u = self.builder.ins().uextend(types::I64, eq1);
        self.builder.ins().jump(merge_blk, &[u.into()]);
        self.builder.switch_to_block(merge_blk);
        self.builder.seal_block(merge_blk);
        self.builder.block_params(merge_blk)[0]
    }

    /// Zero-copy move-out for `taut-lower`'s 4-step nested `inout` / RMW temporary loads
    /// (`var __io_val_k = <place>`, `var __rmw_val_k = <place>`). Uses `taut_rc_take_slot`
    /// so unique nested paths transfer ownership with `rc == 1` (0 CoW clones) while shared
    /// ancestors transparently fall back to `taut_rc_inc` (preserving MVS CoW semantics).
    fn try_lower_inout_move_out_place(
        &mut self,
        name: &str,
        value: &Expr,
        blk_stmts: &[Stmt],
    ) -> Result<Option<Value>, String> {
        if name.starts_with("__io_val_") {
            let mut io_vals: Vec<&Expr> = Vec::new();
            for st in blk_stmts {
                if let Stmt::Let { name: n, value: v, .. } = st
                    && n.starts_with("__io_val_")
                {
                    io_vals.push(v);
                }
            }
            if io_vals.len() > 1 {
                let mut seen_fields = BTreeSet::new();
                for iv in io_vals {
                    let ExprKind::Field { field, .. } = &iv.kind else {
                        return Ok(None);
                    };
                    if !seen_fields.insert(field.as_str()) {
                        return Ok(None);
                    }
                }
            }
        }
        enum Step<'e> {
            Field(usize),
            Index(&'e Expr),
        }
        let mut rev_steps: Vec<Step<'_>> = Vec::new();
        let mut cur = value;
        loop {
            match &cur.kind {
                ExprKind::Field { target, field } => {
                    let pty = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                    let TypeExpr::Named { name: rname, .. } = pty else {
                        return Ok(None);
                    };
                    if self.records.get(&rname).is_none_or(|rl| rl.c_layout.is_some()) {
                        return Ok(None);
                    }
                    let Ok((fidx, _)) = self.resolve_field_layout(target, field) else {
                        return Ok(None);
                    };
                    rev_steps.push(Step::Field(fidx));
                    cur = target;
                }
                ExprKind::Index { target, index } => {
                    let pty = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                    if self.array_layout(&pty).is_some() {
                        return Ok(None);
                    }
                    let is_rc_list = matches!(&pty, TypeExpr::Named { name: n, .. } if n == "List")
                        && self.list_elem_ty(&pty).is_some_and(|et| self.type_is_rc(&et));
                    if !is_rc_list {
                        return Ok(None);
                    }
                    rev_steps.push(Step::Index(index));
                    cur = target;
                }
                ExprKind::Ident(root_name) => {
                    if rev_steps.is_empty()
                        || !self.vars.contains_key(root_name)
                        || !self.var_types.get(root_name).is_some_and(|t| self.type_is_rc(t))
                    {
                        return Ok(None);
                    }
                    rev_steps.reverse();
                    let mut cur_obj = self.load_ident_val(root_name)?;
                    let mut anc_uniq = self.builder.ins().iconst(types::I64, 1);
                    let last_i = rev_steps.len() - 1;
                    for step in &rev_steps[..last_i] {
                        let u = self.emit_is_unique_rc_obj(cur_obj);
                        anc_uniq = self.builder.ins().band(anc_uniq, u);
                        cur_obj = match step {
                            Step::Field(fidx) => {
                                let iv = self.builder.ins().iconst(types::I64, *fidx as i64);
                                self.call_rt_2_vals(self.rt.rc_get_field, cur_obj, iv)
                            }
                            Step::Index(idx_expr) => {
                                let mut itemps = Vec::new();
                                let iv = self.lower_expr_borrowed(idx_expr, &mut itemps)?;
                                if self.terminated {
                                    return Ok(Some(iv));
                                }
                                let next = self.call_rt_2_vals(self.rt.rc_get_field, cur_obj, iv);
                                self.flush_temps(&itemps);
                                next
                            }
                        };
                    }
                    let res = match &rev_steps[last_i] {
                        Step::Field(fidx) => {
                            let iv = self.builder.ins().iconst(types::I64, *fidx as i64);
                            self.call_rt_3(self.rt.rc_take_slot, cur_obj, iv, anc_uniq)
                        }
                        Step::Index(idx_expr) => {
                            let mut itemps = Vec::new();
                            let iv = self.lower_expr_borrowed(idx_expr, &mut itemps)?;
                            if self.terminated {
                                return Ok(Some(iv));
                            }
                            let taken = self.call_rt_3(self.rt.rc_take_slot, cur_obj, iv, anc_uniq);
                            self.flush_temps(&itemps);
                            taken
                        }
                    };
                    return Ok(Some(res));
                }
                _ => return Ok(None),
            }
        }
    }

}
