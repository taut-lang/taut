use super::*;

pub(in crate::mir_verify) fn verify_single_fn_m5(
    decl: &FnDecl,
    mf: &MirFunction,
    ctx: &M5Ctx<'_>,
    require_post_contract: bool,
) -> MirVerifyOutcome {
    if !decl.type_params.is_empty() || decl.is_ghost {
        return MirVerifyOutcome::Unsupported("generic or ghost fn".into());
    }
    if let Err(ir_errs) = verify_mir_fn(mf) {
        return MirVerifyOutcome::IrInvalid(ir_errs.into_iter().map(|e| e.message).collect());
    }
    if mf.blocks.is_empty() || mf.blocks.len() > 256 {
        return MirVerifyOutcome::Unsupported("empty or oversized MIR CFG in M5".into());
    }
    for bb in &mf.blocks {
        for inst in &bb.insts {
            if let MirInst::Unsupported { reason, .. } = inst {
                if reason != "non-exhaustive match fallthrough" {
                    return MirVerifyOutcome::Unsupported(reason.clone());
                }
            }
        }
    }

    let self_tmap: BTreeMap<String, TypeExpr> = mf
        .name
        .split_once('.')
        .map(|(tname, _)| {
            let mut m = BTreeMap::new();
            m.insert(
                "Self".into(),
                TypeExpr::Named {
                    name: tname.to_string(),
                    version: None,
                    args: Vec::new(),
                    span: Span::default(),
                },
            );
            m
        })
        .unwrap_or_default();

    let mut b = M5SmtBuilder::new();
    let mut entry_env: BTreeMap<String, M5Sym> = BTreeMap::new();
    let mut inout_params: Vec<String> = Vec::new();
    let mut inout_record_names: BTreeSet<String> = BTreeSet::new();
    for p in &decl.params {
        let p_eff_ty = subst_m5_type_expr(&p.effective_type(), &self_tmap);
        let (pshape, ppreds) = match resolve_m5_type(&p_eff_ty, ctx, 0) {
            Ok(v) => v,
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        };
        let pkey = format!("__m5_p_{}", smt_ident(&p.name));
        let psym = match b.declare_shape(&pkey, &pshape, true) {
            Ok(v) => v,
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        };
        if let Err(r) = assume_record_invariants(&psym, ctx, &mut b) {
            return MirVerifyOutcome::Unsupported(r);
        }
        for pred in &ppreds {
            match encode_m5_contract(pred, &BTreeMap::new(), None, Some(&psym), ctx, &mut b) {
                Ok(pv) => match pv.as_bool() {
                    Ok(pb) => b.assert_formula(pb.to_string()),
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                },
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            }
        }
        if let Some(pp) = &p.predicate {
            match encode_m5_contract(pp, &entry_env, None, Some(&psym), ctx, &mut b) {
                Ok(pv) => match pv.as_bool() {
                    Ok(pb) => b.assert_formula(pb.to_string()),
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                },
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            }
        }
        if p.is_inout {
            inout_params.push(p.name.clone());
            if let M5Shape::Record { ref name, .. } = pshape {
                inout_record_names.insert(name.clone());
            }
        }
        if let TypeExpr::Named { name: bf_nm, args: bf_args, .. } = &p_eff_ty
            && bf_args.is_empty()
            && ctx.bitfields.contains_key(bf_nm)
        {
            entry_env.insert(format!("__m5_bf_ty__{}", p.name), M5Sym::Text(bf_nm.clone()));
        }
        entry_env.insert(p.name.clone(), psym);
    }

    let ret_ty_subst = decl.ret_ty.as_ref().map(|rt| subst_m5_type_expr(rt, &self_tmap));
    let ret_resolved: Option<(M5Shape, Vec<Expr>)> = match &ret_ty_subst {
        Some(rt) => match resolve_m5_type(rt, ctx, 0) {
            Ok(v) => Some(v),
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        },
        None => None,
    };
    let mut local_list_elem_preds: BTreeMap<String, Vec<Expr>> = BTreeMap::new();
    for p in &decl.params {
        let ep = extract_list_elem_preds(&p.effective_type(), ctx);
        if !ep.is_empty() {
            local_list_elem_preds.insert(p.name.clone(), ep);
        }
    }
    collect_local_list_elem_preds(&decl.body, ctx, &mut local_list_elem_preds);
    let ret_list_elem_preds = decl
        .ret_ty
        .as_ref()
        .map(|rt| extract_list_elem_preds(rt, ctx))
        .unwrap_or_default();
    let ret_enum_var_preds = decl
        .ret_ty
        .as_ref()
        .map(|rt| extract_enum_variant_preds(rt, ctx))
        .unwrap_or_default();

    let has_ret_refinement = ret_resolved
        .as_ref()
        .is_some_and(|(sh, preds)| !preds.is_empty() || shape_has_record_invariant(sh, ctx))
        || !ret_list_elem_preds.is_empty()
        || !ret_enum_var_preds.is_empty()
        || !local_list_elem_preds.is_empty();
    let decreases_expr = extract_decreases_attr(decl);
    if require_post_contract
        && decl.ensures.is_empty()
        && !has_ret_refinement
        && decreases_expr.is_none()
    {
        return MirVerifyOutcome::Unsupported("no postconditions or return refinement".into());
    }

    for req in &decl.requires {
        match encode_m5_contract(req, &entry_env, None, None, ctx, &mut b) {
            Ok(rv) => match rv.as_bool() {
                Ok(rb) => b.assert_formula(rb.to_string()),
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            },
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        }
    }

    let entry_decreases_term: Option<String> = if let Some(ref dec_e) = decreases_expr {
        match encode_m5_contract(dec_e, &entry_env, None, None, ctx, &mut b)
            .and_then(|v| v.as_int().map(|s| s.to_string()))
        {
            Ok(t) => Some(t),
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        }
    } else {
        None
    };

    let (topo, loop_by_hdr) = match m5_topological_order(mf) {
        Ok(t) => t,
        Err(r) => return MirVerifyOutcome::Unsupported(r),
    };
    let bb_idx_map: BTreeMap<BlockId, usize> = mf
        .blocks
        .iter()
        .enumerate()
        .map(|(i, bb)| (bb.id, i))
        .collect();
    let mut loop_for_idx_init: BTreeMap<usize, (String, String)> = BTreeMap::new();
    let mut loop_dec_havoc: BTreeMap<usize, String> = BTreeMap::new();
    let mut loop_body_to_idx: BTreeMap<usize, usize> = BTreeMap::new();
    for (li, lp) in mf.loops.iter().enumerate() {
        if let Some(body_bb) = lp.body_bb {
            loop_body_to_idx.insert(bb_idx_map[&body_bb], li);
        }
    }

    struct InEdge {
        cond: String,
        args: Vec<M5Sym>,
        slots: BTreeMap<String, M5Sym>,
        tag_eq: BTreeMap<String, usize>,
        tag_ne: BTreeMap<String, BTreeSet<usize>>,
    }
    let mut incoming: BTreeMap<usize, Vec<InEdge>> = BTreeMap::new();
    let mut val_syms: BTreeMap<MirVal, M5Sym> = BTreeMap::new();
    let mut val_list_elem_preds: BTreeMap<MirVal, Vec<Expr>> = BTreeMap::new();
    let mut tag_eq_vals: BTreeMap<MirVal, (String, usize)> = BTreeMap::new();
    let mut list_lit_elems: BTreeMap<MirVal, Vec<M5Sym>> = BTreeMap::new();
    let mut obligations: Vec<(String, String)> = Vec::new();
    let mut mul_obligations: Vec<(String, String)> = Vec::new();
    let mut returns: Vec<(String, Option<M5Sym>, BTreeMap<String, M5Sym>)> = Vec::new();
    let mut has_call_approx = false;
    let mut pure_call_history: Vec<(String, Vec<String>, String)> = Vec::new();

    let is_checkfree = decl.attrs.iter().any(|a| a.name == "verify.checkfree");
    for &bb_idx in &topo {
        let bb = &mf.blocks[bb_idx];
        let (mut rc, mut slots, cur_tag_eq, cur_tag_ne) = if bb_idx == 0 {
            (
                "true".to_string(),
                entry_env.clone(),
                BTreeMap::new(),
                BTreeMap::new(),
            )
        } else {
            let Some(edges) = incoming.get(&bb_idx) else {
                continue;
            };
            if edges.is_empty() {
                continue;
            }
            let rc = if edges.len() == 1 {
                edges[0].cond.clone()
            } else {
                let raw_or = format!(
                    "(or {})",
                    edges
                        .iter()
                        .map(|e| e.cond.as_str())
                        .collect::<Vec<_>>()
                        .join(" ")
                );
                b.bind_fresh("rc", "Bool", raw_or)
            };
            // Intersect exact enum tag facts across incoming edges.
            let mut merged_tag_eq = edges[0].tag_eq.clone();
            let mut merged_tag_ne = edges[0].tag_ne.clone();
            for edge in &edges[1..] {
                merged_tag_eq.retain(|k, v| edge.tag_eq.get(k) == Some(v));
                merged_tag_ne.retain(|k, s| {
                    if let Some(es) = edge.tag_ne.get(k) {
                        s.retain(|vi| es.contains(vi));
                        !s.is_empty()
                    } else {
                        false
                    }
                });
            }
            // Merge block params across incoming edges.
            for (pidx, bp) in bb.params.iter().enumerate() {
                let mut acc = edges[0].args[pidx].clone();
                for edge in &edges[1..] {
                    match b.merge_sym(&edge.cond, &edge.args[pidx], &acc) {
                        Ok(m) => acc = m,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    }
                }
                val_syms.insert(bp.val, acc);
            }
            // Merge local slots across incoming edges.
            let mut all_keys = BTreeSet::new();
            for e in edges {
                all_keys.extend(e.slots.keys().cloned());
            }
            let mut merged_slots = BTreeMap::new();
            for k in all_keys {
                let present: Vec<&InEdge> =
                    edges.iter().filter(|e| e.slots.contains_key(&k)).collect();
                if present.is_empty() {
                    continue;
                }
                let mut acc = present[0].slots[&k].clone();
                for edge in &present[1..] {
                    match b.merge_sym(&edge.cond, &edge.slots[&k], &acc) {
                        Ok(m) => acc = m,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    }
                }
                merged_slots.insert(k, acc);
            }
            (rc, merged_slots, merged_tag_eq, merged_tag_ne)
        };

        // Sound Floyd-Hoare inductive loop cutpoint at loop headers!
        if let Some(&li) = loop_by_hdr.get(&bb_idx) {
            let lp = &mf.loops[li];
            let entry_loop_env = build_m5_loop_env(&slots, &lp.entry_var_map);
            for (ii, inv) in lp.invariants.iter().enumerate() {
                let ib = match encode_m5_contract(inv, &entry_loop_env, None, None, ctx, &mut b)
                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                {
                    Ok(ib) => ib,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                // Check loop entry invariant IMMEDIATELY before assuming any havoc'd loop invariants
                // (prevents an invariant over unmodified variables from proving itself!).
                let ob = implies_cond(&rc, &ib);
                match b.check_obligation(&ob) {
                    SmtOutcome::Proved => {}
                    SmtOutcome::Counterexample(ce) => {
                        return MirVerifyOutcome::Refuted {
                            clause: format!("loop invariant #{} entry check", ii + 1),
                            counterexample: clean_m5_model(ce),
                        };
                    }
                    SmtOutcome::Unknown(r) => {
                        return MirVerifyOutcome::Unknown(format!(
                            "loop invariant #{} entry check undetermined: {}",
                            ii + 1,
                            r
                        ));
                    }
                }
            }
            let unit_for_idx = m5_detect_unit_for_idx_slot(mf, lp);
            if let Some(ref islot) = unit_for_idx {
                if let Some(iv) = slots.get(islot) {
                    if let Ok(iterm) = iv.as_int() {
                        loop_for_idx_init.insert(li, (islot.clone(), iterm.to_string()));
                    }
                }
            }
            let mut modified_slots = BTreeSet::new();
            for &lbid in &lp.loop_blocks {
                let lbb = &mf.blocks[lbid.0 as usize];
                for linst in &lbb.insts {
                    match linst {
                        MirInst::StoreLocal { name, .. } => {
                            modified_slots.insert(name.clone());
                        }
                        MirInst::MethodCall { inout_slot: Some(name), .. } => {
                            modified_slots.insert(name.clone());
                        }
                        _ => {}
                    }
                }
            }
            for mslot in &modified_slots {
                if let Some(orig_sym) = slots.get(mslot).cloned() {
                    let hkey = b.fresh(&format!("lh_{}", smt_ident(mslot)));
                    let hsym = match b.declare_shape(&hkey, &orig_sym.shape(), false) {
                        Ok(s) => s,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    if let Err(r) = assume_record_invariants(&hsym, ctx, &mut b) {
                        return MirVerifyOutcome::Unsupported(r);
                    }
                    slots.insert(mslot.clone(), hsym);
                }
            }
            let havoc_loop_env = build_m5_loop_env(&slots, &lp.entry_var_map);
            for inv in &lp.invariants {
                match encode_m5_contract(inv, &havoc_loop_env, None, None, ctx, &mut b)
                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                {
                    Ok(ib) => b.assert_formula(implies_cond(&rc, &ib)),
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                }
            }
            if let Some((islot, init_term)) = loop_for_idx_init.get(&li) {
                if let Some(hv) = slots.get(islot)
                    && let Ok(hterm) = hv.as_int()
                {
                    b.assert_formula(implies_cond(&rc, &format!("(>= {} {})", hterm, init_term)));
                }
            }
            if let Some(ref dec_e) = lp.decreases {
                match encode_m5_contract(dec_e, &havoc_loop_env, None, None, ctx, &mut b)
                    .and_then(|v| v.as_int().map(|s| s.to_string()))
                {
                    Ok(dt) => {
                        loop_dec_havoc.insert(li, dt);
                    }
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                }
            }
        }
        if let Some(&li) = loop_body_to_idx.get(&bb_idx) {
            if let Some(dec_h) = loop_dec_havoc.get(&li) {
                obligations.push((
                    "loop decreases non-negative on body entry".into(),
                    implies_cond(&rc, &format!("(>= {} 0)", dec_h)),
                ));
            }
        }

        let mut block_dead = false;
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    let term = if *val < 0 {
                        format!("(- {})", val.unsigned_abs())
                    } else {
                        val.to_string()
                    };
                    val_syms.insert(
                        *dst,
                        M5Sym::Int {
                            term,
                            bits: 64,
                            signed: true,
                        },
                    );
                }
                MirInst::ConstBool { dst, val } => {
                    val_syms.insert(*dst, M5Sym::Bool(if *val { "true" } else { "false" }.into()));
                }
                MirInst::ConstFloat { dst, val } => {
                    b.uses_fp = true;
                    let term = match format_fp_const(*val, false) {
                        Ok(t) => t,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    val_syms.insert(*dst, M5Sym::Float { term, is_f32: false });
                }
                MirInst::ConstText { dst, val } => {
                    b.uses_str = true;
                    val_syms.insert(*dst, M5Sym::Text(escape_smt_string(val)));
                }
                MirInst::ConstCStr { dst, .. } => {
                    let sym = b.fresh("cstr_ptr");
                    b.decl_const(sym.clone(), "Int", Some(SmtSort::Int));
                    b.assert_formula(format!("(> {} 0)", sym));
                    val_syms.insert(
                        *dst,
                        M5Sym::Int {
                            term: sym,
                            bits: 64,
                            signed: false,
                        },
                    );
                }
                MirInst::ConstUnit { dst } => {
                    val_syms.insert(
                        *dst,
                        M5Sym::Int {
                            term: "0".into(),
                            bits: 64,
                            signed: true,
                        },
                    );
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    let Some(sv) = slots.get(name).cloned() else {
                        return MirVerifyOutcome::Unsupported(format!(
                            "uninitialized local slot `{}` in M5",
                            name
                        ));
                    };
                    if let Some(ep) = local_list_elem_preds.get(name) {
                        val_list_elem_preds.insert(*dst, ep.clone());
                    }
                    val_syms.insert(*dst, sv);
                }
                MirInst::StoreLocal { name, val } => {
                    let Some(sv) = val_syms.get(val).cloned() else {
                        return MirVerifyOutcome::Unsupported("missing SSA value for StoreLocal".into());
                    };
                    if let (Some(epreds), Some(elems)) =
                        (local_list_elem_preds.get(name), list_lit_elems.get(val))
                    {
                        for (idx, esym) in elems.iter().enumerate() {
                            for ep in epreds {
                                match encode_m5_contract(ep, &BTreeMap::new(), None, Some(esym), ctx, &mut b)
                                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                {
                                    Ok(pb) => obligations.push((
                                        format!("list element #{} refinement of `{}`", idx, name),
                                        implies_cond(&rc, &pb),
                                    )),
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                        }
                    }
                    slots.insert(name.clone(), sv);
                }
                MirInst::UnaryOp {
                    dst, op, operand, ty,
                } => {
                    let Some(ov) = val_syms.get(operand).cloned() else {
                        return MirVerifyOutcome::Unsupported("missing unary operand".into());
                    };
                    let res = match (op.as_str(), ov) {
                        ("Neg" | "-", M5Sym::Int { term, bits, signed }) => {
                            let (eff_bits, eff_signed) = ty.int_spec().unwrap_or((bits, signed));
                            let safe_cond = if eff_signed {
                                let min_abs = 1u128 << (eff_bits.saturating_sub(1));
                                format!("(not (= {} (- {})))", term, min_abs)
                            } else {
                                format!("(= {} 0)", term)
                            };
                            if is_checkfree {
                                obligations.push((
                                    "checked unary integer negation overflow check".into(),
                                    implies_cond(&rc, &safe_cond),
                                ));
                            }
                            // Checked `-x` traps at runtime on `INT_MIN` (or nonzero unsigned);
                            // surviving executions satisfy `safe_cond` and compute exact `(- term)`.
                            rc = if rc == "true" {
                                safe_cond
                            } else {
                                b.bind_fresh("rc_neg", "Bool", format!("(and {} {})", rc, safe_cond))
                            };
                            M5Sym::Int {
                                term: format!("(- {})", term),
                                bits: eff_bits,
                                signed: eff_signed,
                            }
                        }
                        ("Neg" | "-", M5Sym::Float { term, is_f32 }) => M5Sym::Float {
                            term: format!("(fp.neg {})", term),
                            is_f32,
                        },
                        ("Not" | "!", M5Sym::Bool(t)) => M5Sym::Bool(format!("(not {})", t)),
                        ("BitNot" | "~", M5Sym::Int { term, bits, signed }) => {
                            let res_t = if bits == 64 && !signed {
                                format!("(- 18446744073709551615 {})", term)
                            } else {
                                let raw = format!("(- (- 1) {})", term);
                                if bits < 64 {
                                    match encode_cast_int_smt(&raw, bits, signed) {
                                        Ok(c) => c,
                                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                                    }
                                } else {
                                    raw
                                }
                            };
                            M5Sym::Int {
                                term: res_t,
                                bits,
                                signed,
                            }
                        }
                        _ => return MirVerifyOutcome::Unsupported(format!("unsupported unary op `{}`", op)),
                    };
                    val_syms.insert(*dst, res);
                }
                MirInst::BinOp {
                    dst, op, lhs, rhs, ..
                } => {
                    let (Some(lv), Some(rv)) = (val_syms.get(lhs).cloned(), val_syms.get(rhs).cloned()) else {
                        return MirVerifyOutcome::Unsupported("missing binary operands".into());
                    };
                    let res = match encode_m5_mir_binop(
                        op,
                        lv.clone(),
                        rv.clone(),
                        &rc,
                        &mut b,
                        &mut obligations,
                        &mut mul_obligations,
                    ) {
                        Ok(v) => v,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    if matches!(op.as_str(), "Or" | "||") {
                        if matches!(&lv, M5Sym::Bool(s) if s == "false")
                            && let Some(te) = tag_eq_vals.get(rhs).cloned()
                        {
                            tag_eq_vals.insert(*dst, te);
                        } else if matches!(&rv, M5Sym::Bool(s) if s == "false")
                            && let Some(te) = tag_eq_vals.get(lhs).cloned()
                        {
                            tag_eq_vals.insert(*dst, te);
                        }
                    }
                    val_syms.insert(*dst, res);
                }
                MirInst::CastInt {
                    dst,
                    operand,
                    bits,
                    signed,
                } => {
                    let Some(M5Sym::Int {
                        term,
                        bits: src_bits,
                        signed: src_signed,
                    }) = val_syms.get(operand)
                    else {
                        return MirVerifyOutcome::Unsupported("CastInt on non-Int".into());
                    };
                    let casted = if *bits == 64 && !*signed {
                        if *src_bits == 64 && !*src_signed {
                            term.clone()
                        } else {
                            b.bind_fresh(
                                "cast_u64",
                                "Int",
                                format!("(mod {} 18446744073709551616)", term),
                            )
                        }
                    } else if *bits == 64 && *signed {
                        if *src_bits == 64 && !*src_signed {
                            b.bind_fresh(
                                "cast_i64",
                                "Int",
                                format!(
                                    "(ite (>= {} 9223372036854775808) (- {} 18446744073709551616) {})",
                                    term, term, term
                                ),
                            )
                        } else {
                            term.clone()
                        }
                    } else if !*signed
                        && *bits > 0
                        && *bits < 64
                        && b.bit_mask_of(term)
                            .is_some_and(|m| (m & !((1u64 << *bits) - 1)) == 0)
                    {
                        // Value is already provably within `0..2^bits`, so `(mod term 2^bits) == term`.
                        term.clone()
                    } else {
                        match encode_cast_int_smt(term, *bits, *signed) {
                            Ok(t) => t,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        }
                    };
                    val_syms.insert(
                        *dst,
                        M5Sym::Int {
                            term: casted,
                            bits: *bits,
                            signed: *signed,
                        },
                    );
                }
                MirInst::AllocRecord {
                    dst,
                    record,
                    fields,
                    ..
                } => {
                    let mut fsyms = BTreeMap::new();
                    for (fname, fval) in fields {
                        let Some(sv) = val_syms.get(fval).cloned() else {
                            return MirVerifyOutcome::Unsupported("missing record field val".into());
                        };
                        fsyms.insert(fname.clone(), sv);
                    }
                    let rec_sym = M5Sym::Record {
                        name: record.clone(),
                        fields: fsyms,
                    };
                    if let Err(r) =
                        collect_record_obligations(&rc, &rec_sym, ctx, &mut b, &mut obligations)
                    {
                        return MirVerifyOutcome::Unsupported(r);
                    }
                    val_syms.insert(*dst, rec_sym);
                }
                MirInst::FieldLoad {
                    dst, target, field, ..
                } => {
                    let Some(M5Sym::Record { fields, .. }) = val_syms.get(target) else {
                        return MirVerifyOutcome::Unsupported("FieldLoad on non-Record".into());
                    };
                    let Some(fv) = fields.get(field).cloned() else {
                        return MirVerifyOutcome::Unsupported(format!("missing field `{}`", field));
                    };
                    val_syms.insert(*dst, fv);
                }
                MirInst::FieldStore {
                    dst,
                    target,
                    field,
                    val,
                } => {
                    let (Some(M5Sym::Record { name, fields }), Some(fv)) =
                        (val_syms.get(target).cloned(), val_syms.get(val).cloned())
                    else {
                        return MirVerifyOutcome::Unsupported("FieldStore on non-Record".into());
                    };
                    let mut new_fields = fields;
                    new_fields.insert(field.clone(), fv);
                    let updated = M5Sym::Record {
                        name: name.clone(),
                        fields: new_fields,
                    };
                    // For `inout` record methods (e.g. `Ledger.lock(inout self, ...)`), multi-field
                    // conservation mutations temporarily break `where` invariants between stores and
                    // re-establish them before escaping at call/return boundaries (checked at exit).
                    if !inout_record_names.contains(&name) {
                        if let Err(r) =
                            collect_record_obligations(&rc, &updated, ctx, &mut b, &mut obligations)
                        {
                            return MirVerifyOutcome::Unsupported(r);
                        }
                    }
                    val_syms.insert(*dst, updated);
                }
                MirInst::AllocEnum {
                    dst,
                    enum_name,
                    variant,
                    fields,
                } => {
                    let (vshapes, vidx) = if enum_name == "Option" {
                        let Some(vidx) = (match variant.as_str() {
                            "Some" => Some(0usize),
                            "None" => Some(1usize),
                            _ => None,
                        }) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown Option variant `{}`", variant));
                        };
                        let payload_shape = if let Some(f0) = fields.first().and_then(|fv| val_syms.get(fv)) {
                            f0.shape()
                        } else if let Some((M5Shape::Enum { name, variants }, _)) = &ret_resolved {
                            if name == "Option" {
                                variants
                                    .first()
                                    .and_then(|(_, ps)| ps.first().cloned())
                                    .unwrap_or(M5Shape::Int { bits: 64, signed: true })
                            } else {
                                M5Shape::Int { bits: 64, signed: true }
                            }
                        } else {
                            M5Shape::Int { bits: 64, signed: true }
                        };
                        (
                            vec![
                                ("Some".into(), vec![payload_shape]),
                                ("None".into(), Vec::new()),
                            ],
                            vidx,
                        )
                    } else if enum_name == "Result" {
                        let Some(vidx) = (match variant.as_str() {
                            "Ok" => Some(0usize),
                            "Err" => Some(1usize),
                            _ => None,
                        }) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown Result variant `{}`", variant));
                        };
                        let (mut ok_sh, mut err_sh) = (
                            M5Shape::Int { bits: 64, signed: true },
                            M5Shape::Int { bits: 64, signed: true },
                        );
                        if let Some((M5Shape::Enum { name, variants }, _)) = &ret_resolved {
                            if name == "Result" && variants.len() == 2 {
                                if let Some(s) = variants[0].1.first() {
                                    ok_sh = s.clone();
                                }
                                if let Some(s) = variants[1].1.first() {
                                    err_sh = s.clone();
                                }
                            }
                        }
                        if vidx == 0 {
                            if let Some(f0) = fields.first().and_then(|fv| val_syms.get(fv)) {
                                ok_sh = f0.shape();
                            }
                        } else if let Some(f0) = fields.first().and_then(|fv| val_syms.get(fv)) {
                            err_sh = f0.shape();
                        }
                        (
                            vec![("Ok".into(), vec![ok_sh]), ("Err".into(), vec![err_sh])],
                            vidx,
                        )
                    } else {
                        let Some(edecl) = ctx.enums.get(enum_name) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown enum `{}`", enum_name));
                        };
                        let (eshape, _) = match resolve_m5_type(
                            &TypeExpr::Named {
                                name: enum_name.clone(),
                                version: None,
                                args: Vec::new(),
                                span: Span::default(),
                            },
                            ctx,
                            0,
                        ) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let M5Shape::Enum {
                            variants: vshapes, ..
                        } = eshape
                        else {
                            return MirVerifyOutcome::Unsupported("expected Enum shape".into());
                        };
                        let Some(vidx) = edecl.variants.iter().position(|v| v.name == *variant) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown variant `{}`", variant));
                        };
                        (vshapes, vidx)
                    };
                    let mut vsyms = Vec::with_capacity(vshapes.len());
                    for (i, (vn, pshapes)) in vshapes.iter().enumerate() {
                        if i == vidx {
                            let mut ps = Vec::with_capacity(fields.len());
                            for fv in fields {
                                let Some(sv) = val_syms.get(fv).cloned() else {
                                    return MirVerifyOutcome::Unsupported("missing enum payload".into());
                                };
                                ps.push(sv);
                            }
                            vsyms.push((vn.clone(), ps));
                        } else {
                            let mut ps = Vec::with_capacity(pshapes.len());
                            for ps_shape in pshapes {
                                let pfx = b.fresh("ep");
                                match b.declare_shape(&pfx, ps_shape, false) {
                                    Ok(sv) => ps.push(sv),
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                            vsyms.push((vn.clone(), ps));
                        }
                    }
                    val_syms.insert(
                        *dst,
                        M5Sym::Enum {
                            name: enum_name.clone(),
                            tag: vidx.to_string(),
                            variants: vsyms,
                        },
                    );
                }
                MirInst::EnumTagEq {
                    dst,
                    target,
                    variant,
                } => {
                    let Some(M5Sym::Enum {
                        name: enum_name,
                        tag,
                        variants,
                    }) = val_syms.get(target)
                    else {
                        return MirVerifyOutcome::Unsupported("EnumTagEq on non-Enum".into());
                    };
                    let Some(vidx) = variants.iter().position(|(vn, _)| {
                        vn == variant || variant.rsplit('.').next() == Some(vn.as_str())
                    }) else {
                        if matches!(
                            (enum_name.as_str(), variant.as_str()),
                            ("Option", "Ok" | "Err") | ("Result", "Some" | "None")
                        ) {
                            val_syms.insert(*dst, M5Sym::Bool("false".into()));
                            continue;
                        }
                        return MirVerifyOutcome::Unsupported(format!("unknown variant `{}`", variant));
                    };
                    tag_eq_vals.insert(*dst, (tag.clone(), vidx));
                    val_syms.insert(*dst, M5Sym::Bool(format!("(= {} {})", tag, vidx)));
                }
                MirInst::EnumFieldLoad {
                    dst,
                    target,
                    index,
                    ty,
                } => {
                    let Some(M5Sym::Enum {
                        tag, variants, ..
                    }) = val_syms.get(target).cloned()
                    else {
                        return MirVerifyOutcome::Unsupported("EnumFieldLoad on non-Enum".into());
                    };
                    let mut matching: Vec<(usize, M5Sym)> = variants
                        .iter()
                        .enumerate()
                        .filter_map(|(vi, (_, ps))| ps.get(*index).cloned().map(|p| (vi, p)))
                        .collect();
                    if matching.is_empty() {
                        return MirVerifyOutcome::Unsupported("EnumFieldLoad out of range".into());
                    }
                    // Disambiguate heterogeneous enum variants (e.g. `Either[Int, Bool]`)
                    // using path-sensitive `cur_tag_eq` / `cur_tag_ne` facts and `ty`.
                    let acc = if let Some(&exact_vi) = cur_tag_eq.get(&tag)
                        && let Some((_, psym)) = matching.iter().find(|(vi, _)| *vi == exact_vi)
                    {
                        psym.clone()
                    } else {
                        if let Some(excluded) = cur_tag_ne.get(&tag) {
                            let narrowed: Vec<(usize, M5Sym)> = matching
                                .iter()
                                .filter(|(vi, _)| !excluded.contains(vi))
                                .cloned()
                                .collect();
                            if !narrowed.is_empty() {
                                matching = narrowed;
                            }
                        }
                        if matching.len() > 1 {
                            let ty_filtered: Vec<(usize, M5Sym)> = matching
                                .iter()
                                .filter(|(_, s)| match (ty.base_kind(), s) {
                                    (taut_mir::MirType::Bool, M5Sym::Bool(_)) => true,
                                    (taut_mir::MirType::Int, M5Sym::Int { .. }) => true,
                                    (taut_mir::MirType::Float, M5Sym::Float { .. }) => true,
                                    (taut_mir::MirType::Any, _) => true,
                                    _ => false,
                                })
                                .cloned()
                                .collect();
                            if !ty_filtered.is_empty() {
                                matching = ty_filtered;
                            }
                        }
                        let mut merged = matching[0].1.clone();
                        for (vi, psym) in &matching[1..] {
                            if psym.shape() == merged.shape() {
                                match b.merge_sym(&format!("(= {} {})", tag, vi), psym, &merged) {
                                    Ok(m) => merged = m,
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                        }
                        merged
                    };
                    val_syms.insert(*dst, acc);
                }
                MirInst::AllocTuple { dst, elems } => {
                    let mut es = Vec::with_capacity(elems.len());
                    for e in elems {
                        let Some(sv) = val_syms.get(e).cloned() else {
                            return MirVerifyOutcome::Unsupported("missing tuple elem".into());
                        };
                        es.push(sv);
                    }
                    val_syms.insert(*dst, M5Sym::Tuple(es));
                }
                MirInst::TupleLoad { dst, target, index, .. } => {
                    let Some(M5Sym::Tuple(es)) = val_syms.get(target) else {
                        return MirVerifyOutcome::Unsupported("TupleLoad on non-Tuple".into());
                    };
                    let Some(ev) = es.get(*index).cloned() else {
                        return MirVerifyOutcome::Unsupported("TupleLoad index out of bounds".into());
                    };
                    val_syms.insert(*dst, ev);
                }
                MirInst::AllocList { dst, elems } => {
                    b.uses_array = true;
                    let elem_syms: Vec<M5Sym> = match elems
                        .iter()
                        .map(|e| {
                            val_syms
                                .get(e)
                                .cloned()
                                .ok_or_else(|| "missing list elem".to_string())
                        })
                        .collect::<Result<Vec<_>, _>>()
                    {
                        Ok(v) => v,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    let eshape = elem_syms
                        .first()
                        .map(|e| e.shape())
                        .unwrap_or(M5Shape::Int {
                            bits: 64,
                            signed: true,
                        });
                    let storage = if let Some((esmt, _)) = eshape.smt_scalar_sort() {
                        let base_arr = b.fresh("larr");
                        let mut arr_term =
                            b.decl_const(base_arr, &format!("(Array Int {})", esmt), None);
                        for (i, es) in elem_syms.iter().enumerate() {
                            let eterm = match es {
                                M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                                M5Sym::Bool(t) | M5Sym::Text(t) => t.clone(),
                                _ => {
                                    return MirVerifyOutcome::Unsupported(
                                        "non-scalar list elem".into(),
                                    );
                                }
                            };
                            arr_term = format!("(store {} {} {})", arr_term, i, eterm);
                        }
                        M5ListStorage::Scalar(arr_term)
                    } else if let M5Shape::Record {
                        ref name,
                        ref fields,
                    } = eshape
                        && eshape.is_flat_scalar_record()
                    {
                        let mut field_arrs = BTreeMap::new();
                        for (fname, fsh) in fields {
                            let (fsmt, _) = fsh.smt_scalar_sort().unwrap();
                            let base_arr = b.fresh("larr");
                            let mut arr_term =
                                b.decl_const(base_arr, &format!("(Array Int {})", fsmt), None);
                            for (i, es) in elem_syms.iter().enumerate() {
                                let M5Sym::Record { fields: efs, .. } = es else {
                                    return MirVerifyOutcome::Unsupported(
                                        "mixed List[Record] elem".into(),
                                    );
                                };
                                let fval = efs.get(fname).unwrap();
                                let fterm = match fval {
                                    M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => {
                                        term.clone()
                                    }
                                    M5Sym::Bool(t) | M5Sym::Text(t) => t.clone(),
                                    _ => {
                                        return MirVerifyOutcome::Unsupported(
                                            "non-scalar field in List[Record]".into(),
                                        );
                                    }
                                };
                                arr_term = format!("(store {} {} {})", arr_term, i, fterm);
                            }
                            field_arrs.insert(fname.clone(), (fsh.clone(), arr_term));
                        }
                        M5ListStorage::RecordFields {
                            record_name: name.clone(),
                            field_arrs,
                        }
                    } else {
                        return MirVerifyOutcome::Unsupported("non-scalar AllocList element".into());
                    };
                    let elem_count = elem_syms.len();
                    list_lit_elems.insert(*dst, elem_syms);
                    val_syms.insert(
                        *dst,
                        M5Sym::List {
                            elem_shape: eshape,
                            len: elem_count.to_string(),
                            storage,
                        },
                    );
                }
                MirInst::StoreIndex {
                    target,
                    index,
                    val,
                    ..
                } => {
                    b.uses_array = true;
                    let (
                        Some(M5Sym::List {
                            elem_shape,
                            len,
                            storage,
                        }),
                        Some(iv),
                        Some(nv),
                    ) = (
                        slots.get(target).cloned(),
                        val_syms.get(index).cloned(),
                        val_syms.get(val).cloned(),
                    )
                    else {
                        return MirVerifyOutcome::Unsupported("StoreIndex on non-List".into());
                    };
                    let idx_t = match iv.as_int() {
                        Ok(t) => t,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    obligations.push((
                        format!("list index write bounds check on `{}` (0 <= idx < len)", target),
                        implies_cond(&rc, &format!("(and (<= 0 {}) (< {} {}))", idx_t, idx_t, len)),
                    ));
                    if let Some(epreds) = local_list_elem_preds.get(target) {
                        for ep in epreds {
                            match encode_m5_contract(ep, &BTreeMap::new(), None, Some(&nv), ctx, &mut b)
                                .and_then(|v| v.as_bool().map(|s| s.to_string()))
                            {
                                Ok(pb) => obligations.push((
                                    format!("list element refinement on `{}` index write", target),
                                    implies_cond(&rc, &pb),
                                )),
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            }
                        }
                    }
                    let new_storage = match (storage, &nv) {
                        (M5ListStorage::Scalar(arr), _) => {
                            let nterm = match &nv {
                                M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                                M5Sym::Bool(t) | M5Sym::Text(t) => t.clone(),
                                _ => {
                                    return MirVerifyOutcome::Unsupported(
                                        "non-scalar StoreIndex val".into(),
                                    );
                                }
                            };
                            M5ListStorage::Scalar(format!("(store {} {} {})", arr, idx_t, nterm))
                        }
                        (
                            M5ListStorage::RecordFields {
                                record_name,
                                field_arrs,
                            },
                            M5Sym::Record { fields: rfs, .. },
                        ) => {
                            let mut next_farrs = BTreeMap::new();
                            for (fname, (fsh, farr)) in field_arrs {
                                let Some(fv) = rfs.get(&fname) else {
                                    return MirVerifyOutcome::Unsupported(format!(
                                        "missing field `{}` in StoreIndex record",
                                        fname
                                    ));
                                };
                                let fterm = match fv {
                                    M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => {
                                        term.clone()
                                    }
                                    M5Sym::Bool(t) | M5Sym::Text(t) => t.clone(),
                                    _ => {
                                        return MirVerifyOutcome::Unsupported(
                                            "non-scalar StoreIndex record field".into(),
                                        );
                                    }
                                };
                                next_farrs.insert(
                                    fname,
                                    (fsh, format!("(store {} {} {})", farr, idx_t, fterm)),
                                );
                            }
                            M5ListStorage::RecordFields {
                                record_name,
                                field_arrs: next_farrs,
                            }
                        }
                        _ => {
                            return MirVerifyOutcome::Unsupported(
                                "StoreIndex val shape mismatch".into(),
                            );
                        }
                    };
                    slots.insert(
                        target.clone(),
                        M5Sym::List {
                            elem_shape,
                            len,
                            storage: new_storage,
                        },
                    );
                }
                MirInst::LoadIndex {
                    dst, target, index, ..
                } => {
                    let (
                        Some(M5Sym::List {
                            elem_shape,
                            len,
                            storage,
                        }),
                        Some(iv),
                    ) = (val_syms.get(target).cloned(), val_syms.get(index).cloned())
                    else {
                        return MirVerifyOutcome::Unsupported("LoadIndex on non-List".into());
                    };
                    let idx_t = match iv.as_int() {
                        Ok(t) => t,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    obligations.push((
                        "list index bounds check (0 <= idx < len)".into(),
                        implies_cond(&rc, &format!("(and (<= 0 {}) (< {} {}))", idx_t, idx_t, len)),
                    ));
                    match storage {
                        M5ListStorage::Scalar(arr) => {
                            let sel = format!("(select {} {})", arr, idx_t);
                            let elem_sym = wrap_scalar_term(sel, &elem_shape);
                            if let Some(epreds) = val_list_elem_preds.get(target) {
                                let in_bounds = format!("(and (<= 0 {}) (< {} {}))", idx_t, idx_t, len);
                                let guard = conjoin_cond(&rc, &in_bounds);
                                for ep in epreds {
                                    if let Ok(pv) = encode_m5_contract(
                                        ep,
                                        &BTreeMap::new(),
                                        None,
                                        Some(&elem_sym),
                                        ctx,
                                        &mut b,
                                    ) && let Ok(pb) = pv.as_bool()
                                    {
                                        b.assert_formula(implies_cond(&guard, pb));
                                    }
                                }
                            }
                            val_syms.insert(*dst, elem_sym);
                        }
                        M5ListStorage::RecordFields {
                            record_name,
                            field_arrs,
                        } => {
                            let mut fields = BTreeMap::new();
                            for (fname, (fsh, farr)) in field_arrs {
                                let sel = format!("(select {} {})", farr, idx_t);
                                fields.insert(fname, wrap_scalar_term(sel, &fsh));
                            }
                            let rec_sym = M5Sym::Record {
                                name: record_name,
                                fields,
                            };
                            // Assume record `where` invariants on elements loaded from a typed `List[Record]`.
                            let _ = assume_record_invariants(&rec_sym, ctx, &mut b);
                            val_syms.insert(*dst, rec_sym);
                        }
                    }
                }
                MirInst::Call {
                    dst, callee, args, ty
                } => {
                    if callee == "len" && args.len() == 1 {
                        match val_syms.get(&args[0]) {
                            Some(M5Sym::List { len, .. }) => {
                                val_syms.insert(
                                    *dst,
                                    M5Sym::Int {
                                        term: len.clone(),
                                        bits: 64,
                                        signed: true,
                                    },
                                );
                            }
                            Some(M5Sym::Text(t)) => {
                                b.uses_str = true;
                                val_syms.insert(
                                    *dst,
                                    M5Sym::Int {
                                        term: format!("(str.len {})", t),
                                        bits: 64,
                                        signed: true,
                                    },
                                );
                            }
                            _ => return MirVerifyOutcome::Unsupported("len() on non-List/Text".into()),
                        }
                    } else if callee == "str_concat" && args.len() == 2 {
                        let (Some(M5Sym::Text(l)), Some(M5Sym::Text(r))) =
                            (val_syms.get(&args[0]), val_syms.get(&args[1]))
                        else {
                            return MirVerifyOutcome::Unsupported("str_concat() on non-Text".into());
                        };
                        b.uses_str = true;
                        val_syms.insert(*dst, M5Sym::Text(format!("(str.++ {} {})", l, r)));
                    } else if callee == "list_filled" && args.len() == 2 {
                        b.uses_array = true;
                        let (Some(nv), Some(vv)) = (val_syms.get(&args[0]), val_syms.get(&args[1])) else {
                            return MirVerifyOutcome::Unsupported("missing list_filled args".into());
                        };
                        let n_t = match nv.as_int() {
                            Ok(t) => t,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let eshape = vv.shape();
                        let Some((esmt, _)) = eshape.smt_scalar_sort() else {
                            return MirVerifyOutcome::Unsupported("non-scalar list_filled elem".into());
                        };
                        let vterm = match vv {
                            M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                            M5Sym::Bool(t) | M5Sym::Text(t) => t.clone(),
                            _ => return MirVerifyOutcome::Unsupported("non-scalar list_filled elem".into()),
                        };
                        let arr_term = format!("((as const (Array Int {})) {})", esmt, vterm);
                        let len_term = format!("(ite (>= {} 0) {} 0)", n_t, n_t);
                        val_syms.insert(
                            *dst,
                            M5Sym::List {
                                elem_shape: eshape,
                                len: len_term,
                                storage: M5ListStorage::Scalar(arr_term),
                            },
                        );
                    } else if callee == "__mir_to_int" && args.len() == 1 {
                        let Some(av) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported("missing __mir_to_int arg".into());
                        };
                        let (dst_bits, dst_signed) = ty.int_spec().unwrap_or((64, true));
                        match av {
                            M5Sym::Int { term, bits, signed } => {
                                let conv_term = if *bits == 64 && !*signed && dst_signed {
                                    b.bind_fresh(
                                        "u64_to_i64",
                                        "Int",
                                        format!(
                                            "(ite (>= {} 9223372036854775808) (- {} 18446744073709551616) {})",
                                            term, term, term
                                        ),
                                    )
                                } else {
                                    term.clone()
                                };
                                val_syms.insert(
                                    *dst,
                                    M5Sym::Int {
                                        term: conv_term,
                                        bits: dst_bits,
                                        signed: dst_signed,
                                    },
                                );
                            }
                            M5Sym::Bool(t) => {
                                val_syms.insert(
                                    *dst,
                                    M5Sym::Int {
                                        term: format!("(ite {} 1 0)", t),
                                        bits: dst_bits,
                                        signed: dst_signed,
                                    },
                                );
                            }
                            _ => return MirVerifyOutcome::Unsupported("__mir_to_int on non-Int/Bool".into()),
                        }
                    } else if matches!(
                        callee.as_str(),
                        "int_to_f32" | "int_to_float" | "int_to_f64" | "float_to_f32" | "f64_to_f32" | "f32_to_f64"
                    ) && args.len() == 1
                    {
                        b.uses_fp = true;
                        let Some(av) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported("missing float cast arg".into());
                        };
                        let res = match (callee.as_str(), av) {
                            ("int_to_f32", M5Sym::Int { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 8 24) RNE (to_real {}))", term),
                                is_f32: true,
                            },
                            ("int_to_float" | "int_to_f64", M5Sym::Int { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 11 53) RNE (to_real {}))", term),
                                is_f32: false,
                            },
                            ("float_to_f32" | "f64_to_f32", M5Sym::Float { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 8 24) RNE {})", term),
                                is_f32: true,
                            },
                            ("f32_to_f64", M5Sym::Float { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 11 53) RNE {})", term),
                                is_f32: false,
                            },
                            _ => return MirVerifyOutcome::Unsupported(format!("invalid operand for `{}`", callee)),
                        };
                        val_syms.insert(*dst, res);
                    } else if callee == "is_finite" && args.len() == 1 {
                        let Some(M5Sym::Float { term, .. }) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported("is_finite() on non-Float".into());
                        };
                        b.uses_fp = true;
                        val_syms.insert(
                            *dst,
                            M5Sym::Bool(format!(
                                "(not (or (fp.isNaN {}) (fp.isInfinite {})))",
                                term, term
                            )),
                        );
                    } else if callee == "__mir_assert" && args.len() == 1 {
                        let Some(M5Sym::Bool(cond_b)) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported(
                                "__mir_assert() on non-Bool".into(),
                            );
                        };
                        let cond_b = cond_b.clone();
                        let ob = implies_cond(&rc, &cond_b);
                        // Prove assertion BEFORE asserting it into `b` (never circularly assume an unproved assert!).
                        match b.check_obligation(&ob) {
                            SmtOutcome::Proved => {}
                            SmtOutcome::Counterexample(ce) => {
                                if has_call_approx && cond_b != "false" {
                                    return MirVerifyOutcome::Unknown(
                                        "MIR assertion undetermined under abstract call/loop approximation".into(),
                                    );
                                }
                                return MirVerifyOutcome::Refuted {
                                    clause: "MIR assertion / exhaustive match check".into(),
                                    counterexample: clean_m5_model(ce),
                                };
                            }
                            SmtOutcome::Unknown(r) => {
                                return MirVerifyOutcome::Unknown(format!(
                                    "MIR assertion undetermined: {}",
                                    r
                                ));
                            }
                        }
                        if cond_b == "false" {
                            block_dead = true;
                            break;
                        }
                        b.assert_formula(ob);
                    } else if matches!(
                        callee.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                    ) && args.len() == 2
                    {
                        let (
                            Some(M5Sym::Int {
                                term: lt,
                                bits: lbits,
                                signed: lsigned,
                            }),
                            Some(M5Sym::Int { term: rt, .. }),
                        ) = (val_syms.get(&args[0]), val_syms.get(&args[1]))
                        else {
                            return MirVerifyOutcome::Unsupported(format!(
                                "`{}` requires Int operands in M5",
                                callee
                            ));
                        };
                        let (bits, signed) = ty.int_spec().unwrap_or((*lbits, *lsigned));
                        let smt_op = match callee.as_str() {
                            "wrapping_add" => "+",
                            "wrapping_sub" => "-",
                            _ => "*",
                        };
                        let raw = format!("({} {} {})", smt_op, lt, rt);
                        let wrapped = if bits == 64 && !signed {
                            format!("(mod {} 18446744073709551616)", raw)
                        } else if bits == 64 && signed {
                            format!(
                                "(let ((__w (mod {} 18446744073709551616))) (ite (>= __w 9223372036854775808) (- __w 18446744073709551616) __w))",
                                raw
                            )
                        } else {
                            let modulus: i128 = 1i128 << bits;
                            let half: i128 = 1i128 << (bits - 1);
                            if signed {
                                format!(
                                    "(let ((__w (mod {} {}))) (ite (>= __w {}) (- __w {}) __w))",
                                    raw, modulus, half, modulus
                                )
                            } else {
                                format!("(mod {} {})", raw, modulus)
                            }
                        };
                        val_syms.insert(
                            *dst,
                            M5Sym::Int {
                                term: wrapped,
                                bits,
                                signed,
                            },
                        );
                    } else if let Some(cdecl) = ctx.decl_map.get(callee).copied() {
                        if !cdecl.is_pure {
                            return MirVerifyOutcome::Unsupported(format!(
                                "impure callee `{}` unsupported in M5",
                                callee
                            ));
                        }
                        if cdecl.params.len() != args.len() {
                            return MirVerifyOutcome::Unsupported("call arity mismatch".into());
                        }
                        has_call_approx = true;
                        let mut call_env = BTreeMap::new();
                        for (p, av) in cdecl.params.iter().zip(args.iter()) {
                            let Some(sv) = val_syms.get(av).cloned() else {
                                return MirVerifyOutcome::Unsupported("missing call arg".into());
                            };
                            if let M5Sym::Record { ref name, .. } = sv
                                && inout_record_names.contains(name)
                            {
                                if let Err(r) =
                                    collect_record_obligations(&rc, &sv, ctx, &mut b, &mut obligations)
                                {
                                    return MirVerifyOutcome::Unsupported(r);
                                }
                            }
                            call_env.insert(p.name.clone(), sv);
                        }
                        // Self-recursive call: enforce well-founded `@verify.decreases(measure)`!
                        if callee == &decl.name {
                            let (Some(dec_e), Some(entry_m)) =
                                (&decreases_expr, &entry_decreases_term)
                            else {
                                return MirVerifyOutcome::Unsupported(
                                    "recursive pure fn requires `@verify.decreases(measure)` in M5".into(),
                                );
                            };
                            let call_m = match encode_m5_contract(
                                dec_e, &call_env, None, None, ctx, &mut b,
                            )
                            .and_then(|v| v.as_int().map(|s| s.to_string()))
                            {
                                Ok(t) => t,
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            };
                            obligations.push((
                                format!("recursive decreases non-negative on entry of `{}`", callee),
                                implies_cond(&rc, &format!("(>= {} 0)", entry_m)),
                            ));
                            obligations.push((
                                format!("recursive decreases non-negative at call to `{}`", callee),
                                implies_cond(&rc, &format!("(>= {} 0)", call_m)),
                            ));
                            obligations.push((
                                format!("recursive decreases strictly decreasing at call to `{}`", callee),
                                implies_cond(&rc, &format!("(< {} {})", call_m, entry_m)),
                            ));
                        }
                        // Check callee `requires` & param refinements at call site.
                        for req in &cdecl.requires {
                            match encode_m5_contract(req, &call_env, None, None, ctx, &mut b)
                                .and_then(|v| v.as_bool().map(|s| s.to_string()))
                            {
                                Ok(rb) => obligations.push((
                                    format!("precondition of `{}`", callee),
                                    implies_cond(&rc, &rb),
                                )),
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            }
                        }
                        let Some(crt) = &cdecl.ret_ty else {
                            return MirVerifyOutcome::Unsupported("unit callee unsupported in M5".into());
                        };
                        let (crshape, crpreds) = match resolve_m5_type(crt, ctx, 0) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let pfx = b.fresh("cret");
                        let ret_sym = match b.declare_shape(&pfx, &crshape, false) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        // Assume callee `ensures` & return refinement under reachability `rc`.
                        let mut ens_env = call_env.clone();
                        ens_env.insert("result".into(), ret_sym.clone());
                        for cp in &crpreds {
                            if let Ok(pv) = encode_m5_contract(
                                cp,
                                &BTreeMap::new(),
                                None,
                                Some(&ret_sym),
                                ctx,
                                &mut b,
                            ) {
                                if let Ok(pb) = pv.as_bool() {
                                    b.assert_formula(implies_cond(&rc, pb));
                                }
                            }
                        }
                        for ens in &cdecl.ensures {
                            if let Ok(ev) =
                                encode_m5_contract(ens, &ens_env, Some(&call_env), None, ctx, &mut b)
                            {
                                if let Ok(eb) = ev.as_bool() {
                                    b.assert_formula(implies_cond(&rc, eb));
                                }
                            }
                        }
                        // Pure function functional-determinism (EUF congruence): two calls to the
                        // same pure fn on equal scalar arguments always produce equal scalar outputs.
                        let scalar_term = |sym: &M5Sym| -> Option<String> {
                            match sym {
                                M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => {
                                    Some(term.clone())
                                }
                                M5Sym::Bool(t) | M5Sym::Text(t) => Some(t.clone()),
                                _ => None,
                            }
                        };
                        if let Some(rterm) = scalar_term(&ret_sym) {
                            let mut aterms = Vec::with_capacity(args.len());
                            let mut all_scalar = true;
                            for av in args {
                                if let Some(t) = val_syms.get(av).and_then(scalar_term) {
                                    aterms.push(t);
                                } else {
                                    all_scalar = false;
                                    break;
                                }
                            }
                            if all_scalar {
                                for (prev_callee, prev_args, prev_ret) in &pure_call_history {
                                    if prev_callee == callee && prev_args.len() == aterms.len() {
                                        let eq_args = if aterms.is_empty() {
                                            "true".to_string()
                                        } else {
                                            let parts: Vec<String> = aterms
                                                .iter()
                                                .zip(prev_args.iter())
                                                .map(|(a, p)| format!("(= {} {})", a, p))
                                                .collect();
                                            if parts.len() == 1 {
                                                parts[0].clone()
                                            } else {
                                                format!("(and {})", parts.join(" "))
                                            }
                                        };
                                        b.assert_formula(format!(
                                            "(=> {} (= {} {}))",
                                            eq_args, rterm, prev_ret
                                        ));
                                    }
                                }
                                pure_call_history.push((callee.clone(), aterms, rterm));
                            }
                        }
                        val_syms.insert(*dst, ret_sym);
                    } else {
                        return MirVerifyOutcome::Unsupported(format!(
                            "unknown callee `{}` in M5 MIR verifier",
                            callee
                        ));
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    args,
                    inout_slot,
                    ..
                } => {
                    let Some(rv) = val_syms.get(receiver).cloned() else {
                        return MirVerifyOutcome::Unsupported("missing MethodCall receiver".into());
                    };
                    if matches!(method.as_str(), "len" | "byte_len") && args.is_empty() {
                        match rv {
                            M5Sym::List { len, .. } => {
                                val_syms.insert(
                                    *dst,
                                    M5Sym::Int {
                                        term: len,
                                        bits: 64,
                                        signed: true,
                                    },
                                );
                            }
                            M5Sym::Text(t) => {
                                b.uses_str = true;
                                val_syms.insert(
                                    *dst,
                                    M5Sym::Int {
                                        term: format!("(str.len {})", t),
                                        bits: 64,
                                        signed: true,
                                    },
                                );
                            }
                            _ => return MirVerifyOutcome::Unsupported("MethodCall len() on non-List/Text".into()),
                        }
                    } else if method == "push" && args.len() == 1 {
                        b.uses_array = true;
                        let M5Sym::List {
                            elem_shape,
                            len,
                            storage: M5ListStorage::Scalar(arr),
                        } = rv
                        else {
                            return MirVerifyOutcome::Unsupported("MethodCall push() on non-scalar List".into());
                        };
                        let Some(nv) = val_syms.get(&args[0]).cloned() else {
                            return MirVerifyOutcome::Unsupported("missing push arg".into());
                        };
                        let nterm = match &nv {
                            M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                            M5Sym::Bool(t) | M5Sym::Text(t) => t.clone(),
                            _ => return MirVerifyOutcome::Unsupported("non-scalar push elem".into()),
                        };
                        let new_list = M5Sym::List {
                            elem_shape,
                            len: format!("(+ {} 1)", len),
                            storage: M5ListStorage::Scalar(format!("(store {} {} {})", arr, len, nterm)),
                        };
                        if let Some(slot_name) = inout_slot {
                            slots.insert(slot_name.clone(), new_list.clone());
                        }
                        val_syms.insert(*dst, new_list);
                    } else {
                        let rec_name = match &rv {
                            M5Sym::Record { name, .. } => Some(name.as_str()),
                            M5Sym::Enum { name, .. } => Some(name.as_str()),
                            _ => None,
                        };
                        let cdecl_opt = rec_name.and_then(|n| {
                            ctx.decl_map
                                .get(&format!("{}.{}", n, method))
                                .or_else(|| ctx.decl_map.get(&format!("{}__{}", n, method)))
                                .copied()
                        });
                        let Some(cdecl) = cdecl_opt else {
                            return MirVerifyOutcome::Unsupported(format!(
                                "unknown MethodCall `{}` in M5",
                                method
                            ));
                        };
                        if !cdecl.is_pure || cdecl.params.len() != args.len() + 1 {
                            return MirVerifyOutcome::Unsupported(format!(
                                "impure or arity-mismatched MethodCall `{}` in M5",
                                method
                            ));
                        }
                        let mut call_env = BTreeMap::new();
                        call_env.insert(cdecl.params[0].name.clone(), rv.clone());
                        let mut callee_self_tmap = BTreeMap::new();
                        if let Some(rn) = rec_name {
                            callee_self_tmap.insert(
                                "Self".into(),
                                TypeExpr::Named {
                                    name: rn.to_string(),
                                    version: None,
                                    args: Vec::new(),
                                    span: Span::default(),
                                },
                            );
                        }
                        for (p, av) in cdecl.params.iter().skip(1).zip(args.iter()) {
                            let Some(sv) = val_syms.get(av).cloned() else {
                                return MirVerifyOutcome::Unsupported("missing method call arg".into());
                            };
                            let pty = subst_m5_type_expr(&p.effective_type(), &callee_self_tmap);
                            if let Ok((_, ppreds)) = resolve_m5_type(&pty, ctx, 0) {
                                for pp in &ppreds {
                                    match encode_m5_contract(pp, &BTreeMap::new(), None, Some(&sv), ctx, &mut b)
                                        .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                    {
                                        Ok(pb) => obligations.push((
                                            format!("type refinement of param `{}` in `{}`", p.name, method),
                                            implies_cond(&rc, &pb),
                                        )),
                                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                                    }
                                }
                            }
                            if let Some(pp) = &p.predicate {
                                match encode_m5_contract(pp, &call_env, None, Some(&sv), ctx, &mut b)
                                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                {
                                    Ok(pb) => obligations.push((
                                        format!("parameter predicate of `{}` in `{}`", p.name, method),
                                        implies_cond(&rc, &pb),
                                    )),
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                            call_env.insert(p.name.clone(), sv);
                        }
                        for req in &cdecl.requires {
                            match encode_m5_contract(req, &call_env, None, None, ctx, &mut b)
                                .and_then(|v| v.as_bool().map(|s| s.to_string()))
                            {
                                Ok(rb) => obligations.push((
                                    format!("precondition of method `{}`", method),
                                    implies_cond(&rc, &rb),
                                )),
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            }
                        }
                        let Some(crt_raw) = &cdecl.ret_ty else {
                            return MirVerifyOutcome::Unsupported("unit method unsupported in M5".into());
                        };
                        let crt = subst_m5_type_expr(crt_raw, &callee_self_tmap);
                        let (crshape, crpreds) = match resolve_m5_type(&crt, ctx, 0) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let pfx = b.fresh("mret");
                        let ret_sym = match b.declare_shape(&pfx, &crshape, false) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let mut ens_env = call_env.clone();
                        ens_env.insert("result".into(), ret_sym.clone());
                        for cp in &crpreds {
                            if let Ok(pv) = encode_m5_contract(
                                cp,
                                &BTreeMap::new(),
                                None,
                                Some(&ret_sym),
                                ctx,
                                &mut b,
                            ) {
                                if let Ok(pb) = pv.as_bool() {
                                    b.assert_formula(implies_cond(&rc, pb));
                                }
                            }
                        }
                        for ens in &cdecl.ensures {
                            if let Ok(ev) =
                                encode_m5_contract(ens, &ens_env, Some(&call_env), None, ctx, &mut b)
                            {
                                if let Ok(eb) = ev.as_bool() {
                                    b.assert_formula(implies_cond(&rc, eb));
                                }
                            }
                        }
                        val_syms.insert(*dst, ret_sym);
                    }
                }
                MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
                MirInst::Trap { reason }
                    if reason == "non-exhaustive match fallthrough" =>
                {
                    obligations.push((
                        "exhaustive match check (fallthrough unreachable)".into(),
                        implies_cond(&rc, "false"),
                    ));
                    block_dead = true;
                    break;
                }
                MirInst::Trap { reason }
                    if reason.starts_with("integer overflow:") =>
                {
                    if decl.attrs.iter().any(|a| a.name == "verify.checkfree") {
                        obligations.push((reason.clone(), implies_cond(&rc, "false")));
                    }
                    block_dead = true;
                    break;
                }
                MirInst::Unsupported { reason, .. }
                    if reason == "non-exhaustive match fallthrough" =>
                {
                    obligations.push((
                        "exhaustive match check (fallthrough unreachable)".into(),
                        implies_cond(&rc, "false"),
                    ));
                    block_dead = true;
                    break;
                }
                other => {
                    return MirVerifyOutcome::Unsupported(format!(
                        "instruction {:?} outside M5 MIR subset",
                        other
                    ));
                }
            }
        }

        if block_dead {
            continue;
        }

        match &bb.term {
            MirTerminator::Jump { target, args } => {
                let tidx = bb_idx_map[target];
                if let Some(&li) = loop_by_hdr.get(&tidx)
                    && mf.loops[li].loop_blocks.contains(&bb.id)
                {
                    let lp = &mf.loops[li];
                    let post_loop_env = build_m5_loop_env(&slots, &lp.entry_var_map);
                    for (ii, inv) in lp.invariants.iter().enumerate() {
                        match encode_m5_contract(inv, &post_loop_env, None, None, ctx, &mut b)
                            .and_then(|v| v.as_bool().map(|s| s.to_string()))
                        {
                            Ok(ib) => obligations.push((
                                format!("loop invariant #{} preservation check", ii + 1),
                                implies_cond(&rc, &ib),
                            )),
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        }
                    }
                    if let Some((islot, init_term)) = loop_for_idx_init.get(&li) {
                        if let Some(pv) = slots.get(islot)
                            && let Ok(pterm) = pv.as_int()
                        {
                            obligations.push((
                                "for-loop counter lower-bound preservation".into(),
                                implies_cond(&rc, &format!("(>= {} {})", pterm, init_term)),
                            ));
                        }
                    }
                    if let (Some(dec_e), Some(dec_h)) = (&lp.decreases, loop_dec_havoc.get(&li)) {
                        match encode_m5_contract(dec_e, &post_loop_env, None, None, ctx, &mut b)
                            .and_then(|v| v.as_int().map(|s| s.to_string()))
                        {
                            Ok(dp) => {
                                obligations.push((
                                    "loop decreases strictly decreasing check".into(),
                                    implies_cond(&rc, &format!("(< {} {})", dp, dec_h)),
                                ));
                            }
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        }
                    }
                } else {
                    let eargs: Vec<M5Sym> = match args
                        .iter()
                        .map(|a| val_syms.get(a).cloned().ok_or("missing jump arg".to_string()))
                        .collect()
                    {
                        Ok(v) => v,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    incoming.entry(tidx).or_default().push(InEdge {
                        cond: rc,
                        args: eargs,
                        slots,
                        tag_eq: cur_tag_eq,
                        tag_ne: cur_tag_ne,
                    });
                }
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let Some(cv) = val_syms.get(cond) else {
                    return MirVerifyOutcome::Unsupported("missing branch cond".into());
                };
                let cstr = match cv.as_bool() {
                    Ok(s) => s,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                let tcond = b.bind_fresh("brt", "Bool", conjoin_cond(&rc, cstr));
                let econd = b.bind_fresh("bre", "Bool", conjoin_cond(&rc, &format!("(not {})", cstr)));
                let mut then_tag_eq = cur_tag_eq.clone();
                let then_tag_ne = cur_tag_ne.clone();
                let else_tag_eq = cur_tag_eq;
                let mut else_tag_ne = cur_tag_ne;
                if let Some((tag_s, vi)) = tag_eq_vals.get(cond) {
                    then_tag_eq.insert(tag_s.clone(), *vi);
                    else_tag_ne.entry(tag_s.clone()).or_default().insert(*vi);
                }
                let targs: Vec<M5Sym> = match then_args
                    .iter()
                    .map(|a| val_syms.get(a).cloned().ok_or("missing then arg".to_string()))
                    .collect()
                {
                    Ok(v) => v,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                let eargs: Vec<M5Sym> = match else_args
                    .iter()
                    .map(|a| val_syms.get(a).cloned().ok_or("missing else arg".to_string()))
                    .collect()
                {
                    Ok(v) => v,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                incoming
                    .entry(bb_idx_map[then_bb])
                    .or_default()
                    .push(InEdge {
                        cond: tcond,
                        args: targs,
                        slots: slots.clone(),
                        tag_eq: then_tag_eq,
                        tag_ne: then_tag_ne,
                    });
                incoming
                    .entry(bb_idx_map[else_bb])
                    .or_default()
                    .push(InEdge {
                        cond: econd,
                        args: eargs,
                        slots,
                        tag_eq: else_tag_eq,
                        tag_ne: else_tag_ne,
                    });
            }
            MirTerminator::Return(opt_v) => {
                let rv = match opt_v {
                    Some(v) => match val_syms.get(v).cloned() {
                        Some(sv) => Some(sv),
                        None => return MirVerifyOutcome::Unsupported("missing return value".into()),
                    },
                    None => None,
                };
                returns.push((rc, rv, slots));
            }
            MirTerminator::Unreachable => {}
        }
    }

    // Discharge all safety / invariant / bounds / decreases / precondition obligations first!
    for (clause, ob) in &obligations {
        match b.check_obligation(ob) {
            SmtOutcome::Proved => {}
            SmtOutcome::Counterexample(ce) => {
                return MirVerifyOutcome::Refuted {
                    clause: clause.clone(),
                    counterexample: clean_m5_model(ce),
                };
            }
            SmtOutcome::Unknown(reason) => {
                return MirVerifyOutcome::Unknown(format!("{} undetermined: {}", clause, reason));
            }
        }
    }

    // Check multiplication 64-bit bounds conservatively (`Unknown` if wrapping is possible, matching M3).
    for (clause, ob) in &mul_obligations {
        match b.check_obligation(ob) {
            SmtOutcome::Proved => {}
            SmtOutcome::Counterexample(_) => {
                return MirVerifyOutcome::Unknown(format!("{} may overflow 64-bit signed Int (Fail-Closed)", clause));
            }
            SmtOutcome::Unknown(reason) => {
                return MirVerifyOutcome::Unknown(format!("{} undetermined: {}", clause, reason));
            }
        }
    }

    // Verify return refinement predicates & `ensures` clauses on every return site (with `old(...)`
    // evaluating against `entry_env` and `inout` parameters evaluating against post-state `ret_slots`)!
    for (ret_rc, ret_opt, ret_slots) in &returns {
        if let (Some((_, ret_preds)), Some(rv)) = (&ret_resolved, ret_opt) {
            if !ret_enum_var_preds.is_empty() {
                if let M5Sym::Enum { tag, variants, .. } = rv {
                    for (vidx, vpreds) in &ret_enum_var_preds {
                        if let Some((_, ps)) = variants.get(*vidx) {
                            if let Some(p0) = ps.first() {
                                let vcond = conjoin_cond(ret_rc, &format!("(= {} {})", tag, vidx));
                                for vp in vpreds {
                                    let pred = match encode_m5_contract(
                                        vp,
                                        &BTreeMap::new(),
                                        None,
                                        Some(p0),
                                        ctx,
                                        &mut b,
                                    )
                                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                    {
                                        Ok(p) => p,
                                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                                    };
                                    let ob = implies_cond(&vcond, &pred);
                                    match b.check_obligation(&ob) {
                                        SmtOutcome::Proved => {}
                                        SmtOutcome::Counterexample(ce) => {
                                            return MirVerifyOutcome::Refuted {
                                                clause: format!(
                                                    "return enum payload refinement of `{}`",
                                                    decl.name
                                                ),
                                                counterexample: clean_m5_model(ce),
                                            };
                                        }
                                        SmtOutcome::Unknown(r) => {
                                            return MirVerifyOutcome::Unknown(format!(
                                                "return enum refinement undetermined: {}",
                                                r
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for rp in ret_preds {
                let pred = match encode_m5_contract(rp, &BTreeMap::new(), None, Some(rv), ctx, &mut b)
                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                {
                    Ok(p) => p,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                let ob = implies_cond(ret_rc, &pred);
                match b.check_obligation(&ob) {
                    SmtOutcome::Proved => {}
                    SmtOutcome::Counterexample(ce) => {
                        return MirVerifyOutcome::Refuted {
                            clause: format!("return type refinement of `{}`", decl.name),
                            counterexample: clean_m5_model(ce),
                        };
                    }
                    SmtOutcome::Unknown(r) => {
                        return MirVerifyOutcome::Unknown(format!("return refinement undetermined: {}", r));
                    }
                }
            }
        }
        let mut post_env = entry_env.clone();
        for inp in &inout_params {
            if let Some(pv) = ret_slots.get(inp) {
                let mut exit_rec_obs = Vec::new();
                if let Err(r) =
                    collect_record_obligations(ret_rc, pv, ctx, &mut b, &mut exit_rec_obs)
                {
                    return MirVerifyOutcome::Unsupported(r);
                }
                for (clause, ob) in &exit_rec_obs {
                    match b.check_obligation(ob) {
                        SmtOutcome::Proved => {}
                        SmtOutcome::Counterexample(ce) => {
                            return MirVerifyOutcome::Refuted {
                                clause: clause.clone(),
                                counterexample: clean_m5_model(ce),
                            };
                        }
                        SmtOutcome::Unknown(r) => {
                            return MirVerifyOutcome::Unknown(format!("{} undetermined: {}", clause, r));
                        }
                    }
                }
                post_env.insert(inp.clone(), pv.clone());
            }
        }
        if let Some(rv) = ret_opt {
            post_env.insert("result".into(), rv.clone());
            if let Some(TypeExpr::Named { name: bf_nm, args: bf_args, .. }) = &ret_ty_subst
                && bf_args.is_empty()
                && ctx.bitfields.contains_key(bf_nm)
            {
                post_env.insert("__m5_bf_ty__result".into(), M5Sym::Text(bf_nm.clone()));
            }
        }
        fn collect_and_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
            if let ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } = &e.kind
            {
                collect_and_conjuncts(left, out);
                collect_and_conjuncts(right, out);
            } else {
                out.push(e);
            }
        }
        let mut ens_conjuncts: Vec<&Expr> = Vec::new();
        for ens in &decl.ensures {
            collect_and_conjuncts(ens, &mut ens_conjuncts);
        }
        for ens in ens_conjuncts {
            let pred = match encode_m5_contract(ens, &post_env, Some(&entry_env), None, ctx, &mut b)
                .and_then(|v| v.as_bool().map(|s| s.to_string()))
            {
                Ok(p) => p,
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            };
            let ob = implies_cond(ret_rc, &pred);
            match b.check_obligation(&ob) {
                SmtOutcome::Proved => {}
                SmtOutcome::Counterexample(ce) => {
                    return MirVerifyOutcome::Refuted {
                        clause: format!("ensures clause of `{}`", decl.name),
                        counterexample: clean_m5_model(ce),
                    };
                }
                SmtOutcome::Unknown(r) => {
                    return MirVerifyOutcome::Unknown(format!("ensures undetermined: {}", r));
                }
            }
        }
    }

    MirVerifyOutcome::Proved
}

