use super::*;

pub(super) fn format_fp_const(x: f64, is_f32: bool) -> Result<String, String> {
    if is_f32 {
        let bits = (x as f32).to_bits();
        Ok(format!("((_ to_fp 8 24) #x{:08x})", bits))
    } else {
        let bits = x.to_bits();
        Ok(format!("((_ to_fp 11 53) #x{:016x})", bits))
    }
}

pub(super) fn resolve_m5_type(
    ty: &TypeExpr,
    ctx: &M5Ctx<'_>,
    depth: usize,
) -> Result<(M5Shape, Vec<Expr>), String> {
    if depth > 12 {
        return Err(format!("recursive/cyclic type `{}` exceeds M5 depth", ty.display_name()));
    }
    match ty {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Int" | "Int64" | "ISize" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 64, signed: true }, Vec::new()))
            }
            "UInt64" | "USize" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 64, signed: false }, Vec::new()))
            }
            "Int32" | "CInt" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 32, signed: true }, Vec::new()))
            }
            "UInt32" | "CUInt" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 32, signed: false }, Vec::new()))
            }
            "Int16" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 16, signed: true }, Vec::new()))
            }
            "UInt16" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 16, signed: false }, Vec::new()))
            }
            "Int8" if args.is_empty() => Ok((M5Shape::Int { bits: 8, signed: true }, Vec::new())),
            "UInt8" | "Byte" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 8, signed: false }, Vec::new()))
            }
            "Bool" if args.is_empty() => Ok((M5Shape::Bool, Vec::new())),
            "Float" | "Float64" if args.is_empty() => Ok((M5Shape::Float64, Vec::new())),
            "Float32" if args.is_empty() => Ok((M5Shape::Float32, Vec::new())),
            "List" if args.len() == 1 => {
                let (eshape, _) = resolve_m5_type(&args[0], ctx, depth + 1)?;
                if eshape.smt_scalar_sort().is_none() && !eshape.is_flat_scalar_record() {
                    return Err(format!(
                        "List element type `{}` not scalar or flat scalar Record in M5 MIR verifier",
                        args[0].display_name()
                    ));
                }
                Ok((M5Shape::List { elem: Box::new(eshape) }, Vec::new()))
            }
            "Option" if args.len() == 1 => {
                let (tshape, _) = resolve_m5_type(&args[0], ctx, depth + 1)?;
                Ok((
                    M5Shape::Enum {
                        name: "Option".into(),
                        variants: vec![("Some".into(), vec![tshape]), ("None".into(), Vec::new())],
                    },
                    Vec::new(),
                ))
            }
            "Result" if args.len() == 2 => {
                let (oshape, _) = resolve_m5_type(&args[0], ctx, depth + 1)?;
                let (eshape, _) = resolve_m5_type(&args[1], ctx, depth + 1)?;
                Ok((
                    M5Shape::Enum {
                        name: "Result".into(),
                        variants: vec![("Ok".into(), vec![oshape]), ("Err".into(), vec![eshape])],
                    },
                    Vec::new(),
                ))
            }
            other => {
                if let Some(ta) = ctx.type_aliases.get(other)
                    && args.is_empty()
                {
                    if !ta.type_params.is_empty() || ta.variadic_param.is_some() {
                        return Err(format!("parameterized alias `{}` unsupported in M5", other));
                    }
                    let (base_shape, mut preds) = resolve_m5_type(&ta.base, ctx, depth + 1)?;
                    if let Some(p) = &ta.predicate {
                        preds.push(p.clone());
                    }
                    Ok((base_shape, preds))
                } else if let Some(rdecl) = ctx.records.get(other) {
                    if rdecl.type_params.len() != args.len() {
                        return Err(format!(
                            "generic record `{}` expects {} type args, got {}",
                            other,
                            rdecl.type_params.len(),
                            args.len()
                        ));
                    }
                    let tmap: BTreeMap<String, TypeExpr> = rdecl
                        .type_params
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    let mut fields = BTreeMap::new();
                    for f in &rdecl.fields {
                        let fty = subst_m5_type_expr(&f.ty, &tmap);
                        let (fs, _) = resolve_m5_type(&fty, ctx, depth + 1)?;
                        fields.insert(f.name.clone(), fs);
                    }
                    Ok((
                        M5Shape::Record {
                            name: rdecl.name.clone(),
                            fields,
                        },
                        Vec::new(),
                    ))
                } else if let Some(edecl) = ctx.enums.get(other) {
                    if edecl.type_params.len() != args.len() {
                        return Err(format!(
                            "generic enum `{}` expects {} type args, got {}",
                            other,
                            edecl.type_params.len(),
                            args.len()
                        ));
                    }
                    let tmap: BTreeMap<String, TypeExpr> = edecl
                        .type_params
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    let mut variants = Vec::with_capacity(edecl.variants.len());
                    for v in &edecl.variants {
                        let mut psyms = Vec::with_capacity(v.fields.len());
                        for pty in &v.fields {
                            let ity = subst_m5_type_expr(&pty.ty, &tmap);
                            let (ps, _) = resolve_m5_type(&ity, ctx, depth + 1)?;
                            psyms.push(ps);
                        }
                        variants.push((v.name.clone(), psyms));
                    }
                    Ok((
                        M5Shape::Enum {
                            name: edecl.name.clone(),
                            variants,
                        },
                        Vec::new(),
                    ))
                } else {
                    Err(format!("unknown type `{}` in M5 MIR verifier", other))
                }
            }
        },
        TypeExpr::Tuple(elems, _) if !elems.is_empty() => {
            let mut shapes = Vec::with_capacity(elems.len());
            for el in elems {
                let (sh, _) = resolve_m5_type(el, ctx, depth + 1)?;
                shapes.push(sh);
            }
            Ok((M5Shape::Tuple(shapes), Vec::new()))
        }
        TypeExpr::Array { elem, .. } => {
            let (eshape, _) = resolve_m5_type(elem, ctx, depth + 1)?;
            if eshape.smt_scalar_sort().is_none() && !eshape.is_flat_scalar_record() {
                return Err(format!(
                    "Array element type `{}` not scalar or flat scalar Record in M5 MIR verifier",
                    elem.display_name()
                ));
            }
            Ok((M5Shape::List { elem: Box::new(eshape) }, Vec::new()))
        }
        _ => Err(format!("unsupported type `{}` in M5 MIR verifier", ty.display_name())),
    }
}

pub(super) fn subst_m5_type_expr(ty: &TypeExpr, tmap: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    if tmap.is_empty() {
        return ty.clone();
    }
    match ty {
        TypeExpr::Named {
            name,
            version,
            args,
            span,
        } => {
            if args.is_empty()
                && let Some(rep) = tmap.get(name)
            {
                return rep.clone();
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args.iter().map(|a| subst_m5_type_expr(a, tmap)).collect(),
                span: *span,
            }
        }
        TypeExpr::Tuple(es, sp) => TypeExpr::Tuple(
            es.iter().map(|e| subst_m5_type_expr(e, tmap)).collect(),
            *sp,
        ),
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_m5_type_expr(elem, tmap)),
            len: *len,
            span: *span,
        },
        other => other.clone(),
    }
}

pub(super) fn extract_decreases_attr(f: &FnDecl) -> Option<Expr> {
    for a in &f.attrs {
        if (a.name == "verify.decreases" || a.name == "decreases") && a.args.len() == 1 {
            return Some(a.args[0].value.clone());
        }
    }
    None
}

pub(super) fn encode_m5_contract(
    expr: &Expr,
    env: &BTreeMap<String, M5Sym>,
    old_env: Option<&BTreeMap<String, M5Sym>>,
    self_val: Option<&M5Sym>,
    ctx: &M5Ctx<'_>,
    b: &mut M5SmtBuilder,
) -> Result<M5Sym, String> {
    match &expr.kind {
        ExprKind::Int(n) => Ok(M5Sym::Int {
            term: if *n < 0 {
                format!("(- {})", n.unsigned_abs())
            } else {
                n.to_string()
            },
            bits: 64,
            signed: true,
        }),
        ExprKind::UnitValue { value, unit } => {
            let n = taut_syntax::unit_value_scaled(*value, unit);
            Ok(M5Sym::Int {
                term: if n < 0 {
                    format!("(- {})", n.unsigned_abs())
                } else {
                    n.to_string()
                },
                bits: 64,
                signed: true,
            })
        }
        ExprKind::Bool(v) => Ok(M5Sym::Bool(if *v { "true" } else { "false" }.into())),
        ExprKind::Float(x) => {
            b.uses_fp = true;
            Ok(M5Sym::Float {
                term: format_fp_const(*x, false)?,
                is_f32: false,
            })
        }
        ExprKind::Ident(name) => {
            if name == "self" {
                if let Some(sv) = self_val {
                    return Ok(sv.clone());
                }
            }
            if let Some(v) = env.get(name) {
                return Ok(v.clone());
            }
            if let Some(c) = ctx.consts.get(name) {
                return encode_m5_contract(&c.value, &BTreeMap::new(), None, None, ctx, b);
            }
            Err(format!("unresolved contract identifier `{}`", name))
        }
        ExprKind::Field { target, field } => {
            let tv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
            match tv {
                M5Sym::Record { fields, name } => fields
                    .get(field)
                    .cloned()
                    .ok_or_else(|| format!("unknown field `{}.{}` in contract", name, field)),
                other => Err(format!(
                    "field `.{}` on non-record `{:?}` in contract",
                    field,
                    other.shape()
                )),
            }
        }
        ExprKind::TupleIndex { target, index } => {
            let tv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
            match tv {
                M5Sym::Tuple(es) => es
                    .get(*index)
                    .cloned()
                    .ok_or_else(|| format!("tuple index .{} out of range in contract", index)),
                other => Err(format!("tuple index .{} on non-tuple `{:?}` in contract", index, other.shape())),
            }
        }
        ExprKind::Index { target, index } => {
            let tv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
            let iv = encode_m5_contract(index, env, old_env, self_val, ctx, b)?;
            let idx_t = iv.as_int()?;
            match tv {
                M5Sym::List { elem_shape, storage, .. } => match storage {
                    M5ListStorage::Scalar(arr) => {
                        let sel = format!("(select {} {})", arr, idx_t);
                        Ok(wrap_scalar_term(sel, &elem_shape))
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
                        Ok(M5Sym::Record {
                            name: record_name,
                            fields,
                        })
                    }
                },
                other => Err(format!("indexing non-list `{:?}` in contract", other.shape())),
            }
        }
        ExprKind::Old(inner) => {
            let oenv = old_env.ok_or("`old(...)` only valid inside `ensures`")?;
            encode_m5_contract(inner, oenv, None, None, ctx, b)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(cname) = &callee.kind {
                if cname == "old" && args.len() == 1 {
                    let oenv = old_env.ok_or("`old(...)` only valid inside `ensures`")?;
                    return encode_m5_contract(&args[0].value, oenv, None, None, ctx, b);
                }
                if cname == "len" && args.len() == 1 {
                    let lv = encode_m5_contract(&args[0].value, env, old_env, self_val, ctx, b)?;
                    if let M5Sym::List { len, .. } = lv {
                        return Ok(M5Sym::Int {
                            term: len,
                            bits: 64,
                            signed: true,
                        });
                    }
                    return Err("`len(...)` requires List argument in M5 contract".into());
                }
                if cname == "is_finite" && args.len() == 1 {
                    let fv = encode_m5_contract(&args[0].value, env, old_env, self_val, ctx, b)?;
                    if let M5Sym::Float { term, .. } = fv {
                        b.uses_fp = true;
                        return Ok(M5Sym::Bool(format!(
                            "(not (or (fp.isNaN {}) (fp.isInfinite {})))",
                            term, term
                        )));
                    }
                    return Err("`is_finite(...)` requires Float argument".into());
                }
                if cname == "is_nan" && args.len() == 1 {
                    let fv = encode_m5_contract(&args[0].value, env, old_env, self_val, ctx, b)?;
                    if let M5Sym::Float { term, .. } = fv {
                        b.uses_fp = true;
                        return Ok(M5Sym::Bool(format!("(fp.isNaN {})", term)));
                    }
                    return Err("`is_nan(...)` requires Float argument".into());
                }
            }
            if let ExprKind::Field { target, field } = &callee.kind
                && matches!(field.as_str(), "len" | "byte_len")
                && args.is_empty()
            {
                let lv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
                if let M5Sym::List { len, .. } = lv {
                    return Ok(M5Sym::Int {
                        term: len,
                        bits: 64,
                        signed: true,
                    });
                }
                return Err("`.len()` requires List argument in M5 contract".into());
            }
            Err("unsupported call in M5 contract expression".into())
        }
        ExprKind::Cast { expr: inner, ty } => {
            let iv = encode_m5_contract(inner, env, old_env, self_val, ctx, b)?;
            let tname = ty.display_name();
            match tname.as_str() {
                "Float32" => {
                    b.uses_fp = true;
                    match iv {
                        M5Sym::Float { is_f32: true, .. } => Ok(iv),
                        M5Sym::Float { term, is_f32: false } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 8 24) RNE {})", term),
                            is_f32: true,
                        }),
                        M5Sym::Int { term, .. } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 8 24) RNE (to_real {}))", term),
                            is_f32: true,
                        }),
                        _ => Err("unsupported cast to Float32 in M5 contract".into()),
                    }
                }
                "Float" | "Float64" => {
                    b.uses_fp = true;
                    match iv {
                        M5Sym::Float { is_f32: false, .. } => Ok(iv),
                        M5Sym::Float { term, is_f32: true } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 11 53) RNE {})", term),
                            is_f32: false,
                        }),
                        M5Sym::Int { term, .. } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 11 53) RNE (to_real {}))", term),
                            is_f32: false,
                        }),
                        _ => Err("unsupported cast to Float64 in M5 contract".into()),
                    }
                }
                _ => {
                    if let (Ok((M5Shape::Int { bits, signed }, _)), M5Sym::Int { term, bits: src_bits, signed: src_signed }) =
                        (resolve_m5_type(ty, ctx, 0), iv)
                    {
                        let casted = if bits == 64 && !signed {
                            if src_bits == 64 && !src_signed {
                                term
                            } else {
                                format!("(mod {} 18446744073709551616)", term)
                            }
                        } else if bits == 64 && signed {
                            if src_bits == 64 && !src_signed {
                                format!(
                                    "(ite (>= {} 9223372036854775808) (- {} 18446744073709551616) {})",
                                    term, term, term
                                )
                            } else {
                                term
                            }
                        } else {
                            encode_cast_int_smt(&term, bits, signed)?
                        };
                        Ok(M5Sym::Int {
                            term: casted,
                            bits,
                            signed,
                        })
                    } else {
                        Err(format!("unsupported cast to `{}` in M5 contract", tname))
                    }
                }
            }
        }
        ExprKind::Unary { op, expr: inner } => {
            let v = encode_m5_contract(inner, env, old_env, self_val, ctx, b)?;
            match (op, v) {
                (UnOp::Neg, M5Sym::Int { term, bits, signed }) => Ok(M5Sym::Int {
                    term: encode_wrap64_neg(&term),
                    bits,
                    signed,
                }),
                (UnOp::Neg, M5Sym::Float { term, is_f32 }) => Ok(M5Sym::Float {
                    term: format!("(fp.neg {})", term),
                    is_f32,
                }),
                (UnOp::Not, M5Sym::Bool(t)) => Ok(M5Sym::Bool(format!("(not {})", t))),
                (UnOp::BitNot, M5Sym::Int { term, bits, signed }) => {
                    let res_t = if bits == 64 && !signed {
                        format!("(- 18446744073709551615 {})", term)
                    } else {
                        let raw = format!("(- (- 1) {})", term);
                        if bits < 64 {
                            encode_cast_int_smt(&raw, bits, signed)?
                        } else {
                            raw
                        }
                    };
                    Ok(M5Sym::Int {
                        term: res_t,
                        bits,
                        signed,
                    })
                }
                _ => Err("unsupported unary op in M5 contract".into()),
            }
        }
        ExprKind::Binary { op, left, right } => {
            let lv = encode_m5_contract(left, env, old_env, self_val, ctx, b)?;
            let rv = encode_m5_contract(right, env, old_env, self_val, ctx, b)?;
            encode_m5_binop_ast(*op, lv, rv, b)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let cv = encode_m5_contract(cond, env, old_env, self_val, ctx, b)?;
            let tb = then_block
                .tail
                .as_ref()
                .ok_or("if contract branch needs tail expr")?;
            let eb = else_branch
                .as_ref()
                .ok_or("if contract needs else branch")?;
            let tv = encode_m5_contract(tb, env, old_env, self_val, ctx, b)?;
            let ev = encode_m5_contract(eb, env, old_env, self_val, ctx, b)?;
            b.merge_sym(cv.as_bool()?, &tv, &ev)
        }
        _ => Err("unsupported expression in M5 contract".into()),
    }
}

pub(super) fn wrap_scalar_term(term: String, shape: &M5Shape) -> M5Sym {
    match shape {
        M5Shape::Int { bits, signed } => M5Sym::Int {
            term,
            bits: *bits,
            signed: *signed,
        },
        M5Shape::Bool => M5Sym::Bool(term),
        M5Shape::Float64 => M5Sym::Float { term, is_f32: false },
        M5Shape::Float32 => M5Sym::Float { term, is_f32: true },
        _ => M5Sym::Int {
            term,
            bits: 64,
            signed: true,
        },
    }
}

pub(super) fn encode_m5_binop_ast(
    op: BinOp,
    lv: M5Sym,
    rv: M5Sym,
    b: &mut M5SmtBuilder,
) -> Result<M5Sym, String> {
    match (lv, rv) {
        (
            M5Sym::Int {
                term: l,
                bits: lb,
                signed: ls,
            },
            M5Sym::Int {
                term: r,
                bits: rb,
                signed: rs,
            },
        ) => {
            let is_u64 = (lb == 64 && !ls) || (rb == 64 && !rs);
            match op {
            BinOp::Add => Ok(M5Sym::Int {
                term: format!("(+ {} {})", l, r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Sub => Ok(M5Sym::Int {
                term: format!("(- {} {})", l, r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Mul => Ok(M5Sym::Int {
                term: format!("(* {} {})", l, r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Div => Ok(M5Sym::Int {
                term: encode_smt_tdiv(&l, &r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Mod => Ok(M5Sym::Int {
                term: encode_smt_tmod(&l, &r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Eq => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            BinOp::Ne => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            BinOp::Lt => Ok(M5Sym::Bool(format!("(< {} {})", l, r))),
            BinOp::Le => Ok(M5Sym::Bool(format!("(<= {} {})", l, r))),
            BinOp::Gt => Ok(M5Sym::Bool(format!("(> {} {})", l, r))),
            BinOp::Ge => Ok(M5Sym::Bool(format!("(>= {} {})", l, r))),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                b.uses_bv = true;
                let bv_op = match op {
                    BinOp::BitAnd => "bvand",
                    BinOp::BitOr => "bvor",
                    BinOp::BitXor => "bvxor",
                    BinOp::Shl => "bvshl",
                    BinOp::Shr => if is_u64 { "bvlshr" } else { "bvashr" },
                    _ => unreachable!(),
                };
                let term = encode_m5_bv64_binop(bv_op, &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            _ => Err(format!("unsupported int binop {:?} in M5 contract", op)),
            }
        }
        (M5Sym::Bool(l), M5Sym::Bool(r)) => match op {
            BinOp::And => Ok(M5Sym::Bool(format!("(and {} {})", l, r))),
            BinOp::Or => Ok(M5Sym::Bool(format!("(or {} {})", l, r))),
            BinOp::Implies => Ok(M5Sym::Bool(format!("(=> {} {})", l, r))),
            BinOp::Eq => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            BinOp::Ne => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            _ => Err(format!("unsupported bool binop {:?} in M5 contract", op)),
        },
        (
            M5Sym::Float {
                term: l,
                is_f32: lf,
            },
            M5Sym::Float {
                term: r,
                is_f32: rf,
            },
        ) => {
            b.uses_fp = true;
            let (lt, rt, is_f32) = if lf == rf {
                (l, r, lf)
            } else if lf {
                (l, format!("((_ to_fp 8 24) RNE {})", r), true)
            } else {
                (format!("((_ to_fp 8 24) RNE {})", l), r, true)
            };
            match op {
                BinOp::Add => Ok(M5Sym::Float {
                    term: format!("(fp.add RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Sub => Ok(M5Sym::Float {
                    term: format!("(fp.sub RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Mul => Ok(M5Sym::Float {
                    term: format!("(fp.mul RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Div => Ok(M5Sym::Float {
                    term: format!("(fp.div RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Eq => Ok(M5Sym::Bool(format!("(fp.eq {} {})", lt, rt))),
                BinOp::Ne => Ok(M5Sym::Bool(format!("(not (fp.eq {} {}))", lt, rt))),
                BinOp::Lt => Ok(M5Sym::Bool(format!("(fp.lt {} {})", lt, rt))),
                BinOp::Le => Ok(M5Sym::Bool(format!("(fp.leq {} {})", lt, rt))),
                BinOp::Gt => Ok(M5Sym::Bool(format!("(fp.gt {} {})", lt, rt))),
                BinOp::Ge => Ok(M5Sym::Bool(format!("(fp.geq {} {})", lt, rt))),
                _ => Err(format!("unsupported float binop {:?} in M5 contract", op)),
            }
        }
        (a, c) => Err(format!(
            "mismatched contract binop operands {:?} vs {:?}",
            a.shape(),
            c.shape()
        )),
    }
}

pub(super) fn assume_record_invariants(
    val: &M5Sym,
    ctx: &M5Ctx<'_>,
    b: &mut M5SmtBuilder,
) -> Result<(), String> {
    if let M5Sym::Record { name, fields } = val {
        for fv in fields.values() {
            assume_record_invariants(fv, ctx, b)?;
        }
        if let Some(rdecl) = ctx.records.get(name) {
            for f in &rdecl.fields {
                if let Some(fv) = fields.get(&f.name) {
                    if rdecl.type_params.is_empty()
                        && let Ok((_, fpreds)) = resolve_m5_type(&f.ty, ctx, 0)
                    {
                        for fp in &fpreds {
                            let pred = encode_m5_contract(fp, &BTreeMap::new(), None, Some(fv), ctx, b)?;
                            b.assert_formula(pred.as_bool()?.to_string());
                        }
                    }
                    if let Some(fp) = &f.predicate {
                        let pred = encode_m5_contract(fp, fields, None, Some(fv), ctx, b)?;
                        b.assert_formula(pred.as_bool()?.to_string());
                    }
                }
            }
            for wc in &rdecl.where_clauses {
                let pred = encode_m5_contract(wc, fields, None, Some(val), ctx, b)?;
                b.assert_formula(pred.as_bool()?.to_string());
            }
        }
    }
    Ok(())
}

pub(super) fn collect_record_obligations(
    rc: &str,
    val: &M5Sym,
    ctx: &M5Ctx<'_>,
    b: &mut M5SmtBuilder,
    obligations: &mut Vec<(String, String)>,
) -> Result<(), String> {
    if let M5Sym::Record { name, fields } = val {
        if let Some(rdecl) = ctx.records.get(name) {
            for f in &rdecl.fields {
                if let Some(fv) = fields.get(&f.name) {
                    if rdecl.type_params.is_empty()
                        && let Ok((_, fpreds)) = resolve_m5_type(&f.ty, ctx, 0)
                    {
                        for fp in &fpreds {
                            let pred = encode_m5_contract(fp, &BTreeMap::new(), None, Some(fv), ctx, b)?;
                            obligations.push((
                                format!("record `{}.{}` field type refinement", name, f.name),
                                implies_cond(rc, pred.as_bool()?),
                            ));
                        }
                    }
                    if let Some(fp) = &f.predicate {
                        let pred = encode_m5_contract(fp, fields, None, Some(fv), ctx, b)?;
                        obligations.push((
                            format!("record `{}.{}` field invariant", name, f.name),
                            implies_cond(rc, pred.as_bool()?),
                        ));
                    }
                }
            }
            for wc in &rdecl.where_clauses {
                let pred = encode_m5_contract(wc, fields, None, Some(val), ctx, b)?;
                obligations.push((
                    format!("record `{}` where invariant", name),
                    implies_cond(rc, pred.as_bool()?),
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn clean_m5_model(raw: BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (k, v) in raw {
        if let Some(pname) = k.strip_prefix("__m5_p_") {
            out.insert(
                pname
                    .replace("__fld__", ".")
                    .replace("__len", ".len")
                    .replace("__tag", ".tag"),
                v,
            );
        }
    }
    out
}

