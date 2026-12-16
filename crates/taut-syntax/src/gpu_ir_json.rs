//! Zero-Dependency `@gpu.kernel` AST -> Pure-Taut `packages/taut-gpu/codegen` JSON (`ir_version = 1`) Extractor.
//!
//! Converts declarative `@gpu.kernel` functions in a Taut `Program` directly into the flat
//! JSON IR consumed by `packages/taut-gpu/codegen/main.taut` (`--ir <kernel.json> --target <msl|cuda|hip|wgsl|glsl|all>`).

use crate::ast::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

fn is_gpu_kernel_attrs(attrs: &[Attr]) -> bool {
    attrs
        .iter()
        .any(|a| matches!(a.name.as_str(), "gpu.kernel" | "kernel"))
}

fn extract_wg_dims(attrs: &[Attr]) -> (i64, i64, i64) {
    let (mut gx, mut gy, mut gz) = (64i64, 1i64, 1i64);
    for a in attrs {
        if !matches!(a.name.as_str(), "gpu.kernel" | "kernel") {
            continue;
        }
        for arg in &a.args {
            match (arg.key.as_deref(), &arg.value.kind) {
                (Some("group_x"), ExprKind::Int(n)) => gx = (*n).max(1),
                (Some("group_y"), ExprKind::Int(n)) => gy = (*n).max(1),
                (Some("group_z"), ExprKind::Int(n)) => gz = (*n).max(1),
                (Some("workgroup_size"), ExprKind::Tuple(elems)) if elems.len() == 3 => {
                    if let ExprKind::Int(x) = &elems[0].kind { gx = (*x).max(1); }
                    if let ExprKind::Int(y) = &elems[1].kind { gy = (*y).max(1); }
                    if let ExprKind::Int(z) = &elems[2].kind { gz = (*z).max(1); }
                }
                _ => {}
            }
        }
    }
    (gx, gy, gz)
}

fn push_jstr(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn scalar_from_ty(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if name == "List" && args.len() == 1 {
                return scalar_from_ty(&args[0]);
            }
            match name.as_str() {
                "Float16" => "Float16",
                "BFloat16" => "BFloat16",
                "Float32" | "Float" | "Float64" => "Float32",
                "Int32" | "Int" | "Int64" => "Int32",
                "UInt32" | "UInt64" | "USize" => "UInt32",
                "Bool" => "Bool",
                _ => "Float32",
            }
        }
        _ => "Float32",
    }
}

fn is_buf_ty(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named { name, .. } if name == "List" || name == "Bytes")
}

fn map_gpu_builtin(name: &str) -> Option<&'static str> {
    match name {
        "gpu_global_id_x" => Some("gid_x"),
        "gpu_global_id_y" => Some("gid_y"),
        "gpu_global_id_z" => Some("gid_z"),
        "gpu_local_id_x" => Some("lid_x"),
        "gpu_local_id_y" => Some("lid_y"),
        "gpu_local_id_z" => Some("lid_z"),
        "gpu_group_id_x" => Some("group_x"),
        "gpu_group_id_y" => Some("group_y"),
        "gpu_group_id_z" => Some("group_z"),
        "gpu_workgroup_size_x" => Some("wg_x"),
        "gpu_workgroup_size_y" => Some("wg_y"),
        "gpu_workgroup_size_z" => Some("wg_z"),
        "gpu_lane_id" | "gpu_simd_lane_id" => Some("simd_lane_id"),
        _ => None,
    }
}

fn map_gpu_math(name: &str) -> Option<&'static str> {
    match name {
        "gpu_rsqrt" => Some("rsqrt"),
        "gpu_sqrt" => Some("sqrt"),
        "gpu_exp" => Some("exp"),
        "gpu_log" => Some("log"),
        "gpu_abs" => Some("abs"),
        "gpu_max" => Some("max"),
        "gpu_min" => Some("min"),
        "gpu_tanh" => Some("tanh"),
        "gpu_sin" => Some("sin"),
        "gpu_cos" => Some("cos"),
        _ => None,
    }
}

fn binop_str(op: BinOp) -> Option<&'static str> {
    match op {
        BinOp::Add => Some("+"),
        BinOp::Sub => Some("-"),
        BinOp::Mul => Some("*"),
        BinOp::Div => Some("/"),
        BinOp::Mod => Some("%"),
        BinOp::Lt => Some("<"),
        BinOp::Le => Some("<="),
        BinOp::Gt => Some(">"),
        BinOp::Ge => Some(">="),
        BinOp::Eq => Some("=="),
        BinOp::Ne => Some("!="),
        BinOp::And => Some("&&"),
        BinOp::Or => Some("||"),
        _ => None,
    }
}

fn emit_expr_json(
    out: &mut String,
    e: &Expr,
    shared_names: &BTreeSet<String>,
) -> Result<(), String> {
    match &e.kind {
        ExprKind::Int(n) => {
            let _ = write!(out, "{{\"kind\":\"lit_int\",\"val\":{},\"scalar\":\"Int32\"}}", n);
            Ok(())
        }
        ExprKind::Float(f) => {
            let s = if f.fract() == 0.0 && f.is_finite() {
                format!("{:.1}", f)
            } else {
                format!("{}", f)
            };
            out.push_str("{\"kind\":\"lit_float\",\"val\":");
            push_jstr(out, &s);
            out.push_str(",\"scalar\":\"Float32\"}");
            Ok(())
        }
        ExprKind::Bool(b) => {
            let _ = write!(
                out,
                "{{\"kind\":\"lit_bool\",\"val\":{}}}",
                if *b { "true" } else { "false" }
            );
            Ok(())
        }
        ExprKind::Ident(name) => {
            out.push_str("{\"kind\":\"var\",\"name\":");
            push_jstr(out, name);
            out.push('}');
            Ok(())
        }
        ExprKind::Field { target, field } => {
            // Flatten `p.field` struct param reads to scalar var `p_field` for flat kernel IR.
            if let ExprKind::Ident(base) = &target.kind {
                let flat = format!("{}_{}", base, field);
                out.push_str("{\"kind\":\"var\",\"name\":");
                push_jstr(out, &flat);
                out.push('}');
                Ok(())
            } else {
                Err("unsupported nested field access in pure GPU kernel IR".into())
            }
        }
        ExprKind::Unary { op: UnOp::Neg, expr } => {
            out.push_str("{\"kind\":\"neg\",\"expr\":");
            emit_expr_json(out, expr, shared_names)?;
            out.push('}');
            Ok(())
        }
        ExprKind::Cast { expr, ty, .. } => {
            let sc = scalar_from_ty(ty);
            let _ = write!(out, "{{\"kind\":\"cast\",\"to\":\"{}\",\"expr\":", sc);
            emit_expr_json(out, expr, shared_names)?;
            out.push('}');
            Ok(())
        }
        ExprKind::Binary { op, left, right } => {
            let sym = binop_str(*op)
                .ok_or_else(|| format!("unsupported GPU binary operator `{:?}`", op))?;
            let _ = write!(out, "{{\"kind\":\"binop\",\"op\":\"{}\",\"lhs\":", sym);
            emit_expr_json(out, left, shared_names)?;
            out.push_str(",\"rhs\":");
            emit_expr_json(out, right, shared_names)?;
            out.push('}');
            Ok(())
        }
        ExprKind::Index { target, index } => {
            let ExprKind::Ident(bname) = &target.kind else {
                return Err("GPU index target must be a buffer or shared array identifier".into());
            };
            if shared_names.contains(bname) {
                out.push_str("{\"kind\":\"shared_load\",\"shared\":");
                push_jstr(out, bname);
                out.push_str(",\"index\":");
                emit_expr_json(out, index, shared_names)?;
                out.push('}');
            } else {
                out.push_str("{\"kind\":\"buf_load\",\"buf\":");
                push_jstr(out, bname);
                out.push_str(",\"index\":");
                emit_expr_json(out, index, shared_names)?;
                out.push('}');
            }
            Ok(())
        }
        ExprKind::Call { callee, args } => {
            let ExprKind::Ident(cname) = &callee.kind else {
                return Err("GPU kernel call callee must be a known builtin".into());
            };
            if let Some(bi) = map_gpu_builtin(cname) {
                let _ = write!(out, "{{\"kind\":\"builtin\",\"name\":\"{}\"}}", bi);
                return Ok(());
            }
            if cname == "gpu_simd_sum" && args.len() == 1 {
                out.push_str("{\"kind\":\"simd_sum\",\"expr\":");
                emit_expr_json(out, &args[0].value, shared_names)?;
                out.push('}');
                return Ok(());
            }
            if let Some(mfn) = map_gpu_math(cname)
                && !args.is_empty()
                && args.len() <= 2
            {
                let _ = write!(out, "{{\"kind\":\"math\",\"fn\":\"{}\",\"arg\":", mfn);
                emit_expr_json(out, &args[0].value, shared_names)?;
                if args.len() == 2 {
                    out.push_str(",\"arg2\":");
                    emit_expr_json(out, &args[1].value, shared_names)?;
                }
                out.push('}');
                return Ok(());
            }
            Err(format!("unsupported GPU kernel call `{}` in pure GPU IR", cname))
        }
        ExprKind::If { cond, then_block, else_branch: Some(eb) } => {
            let Some(tv) = &then_block.tail else {
                return Err("GPU select expression requires tail expression".into());
            };
            let ev = match &eb.kind {
                ExprKind::Block(b) => b
                    .tail
                    .as_deref()
                    .ok_or_else(|| "GPU select else requires tail expression".to_string())?,
                _ => eb.as_ref(),
            };
            out.push_str("{\"kind\":\"select\",\"cond\":");
            emit_expr_json(out, cond, shared_names)?;
            out.push_str(",\"then_val\":");
            emit_expr_json(out, tv, shared_names)?;
            out.push_str(",\"else_val\":");
            emit_expr_json(out, ev, shared_names)?;
            out.push('}');
            Ok(())
        }
        _ => Err("unsupported expression in pure GPU kernel IR".into()),
    }
}

fn collect_shared_in_block(blk: &Block, shared: &mut Vec<(String, &'static str, i64)>) {
    for s in &blk.stmts {
        if let Stmt::Let { name, value, .. } = s
            && let ExprKind::Call { callee, args } = &value.kind
            && let ExprKind::Ident(cname) = &callee.kind
            && args.len() == 1
            && let ExprKind::Int(cnt) = &args[0].value.kind
        {
            let sc = match cname.as_str() {
                "gpu_shared_f32" => Some("Float32"),
                "gpu_shared_f16" => Some("Float16"),
                "gpu_shared_i32" => Some("Int32"),
                "gpu_shared_u32" => Some("UInt32"),
                _ => None,
            };
            if let Some(sc) = sc {
                shared.push((name.clone(), sc, (*cnt).max(1)));
            }
        }
    }
}

fn emit_block_stmts_json(
    out: &mut String,
    blk: &Block,
    shared_names: &BTreeSet<String>,
) -> Result<(), String> {
    out.push('[');
    let mut first = true;
    let mut emit_stmt = |out: &mut String, s: &Stmt| -> Result<(), String> {
        match s {
            Stmt::Let { name, ty, value, is_mut, .. } => {
                if let ExprKind::Call { callee, .. } = &value.kind
                    && let ExprKind::Ident(c) = &callee.kind
                    && c.starts_with("gpu_shared_")
                {
                    return Ok(());
                }
                if !first {
                    out.push(',');
                }
                first = false;
                let sc = ty.as_ref().map(scalar_from_ty).unwrap_or_else(|| match &value.kind {
                    ExprKind::Int(_) => "Int32",
                    ExprKind::Bool(_) => "Bool",
                    ExprKind::Cast { ty, .. } => scalar_from_ty(ty),
                    ExprKind::Call { callee, .. } => match &callee.kind {
                        ExprKind::Ident(c) if map_gpu_builtin(c).is_some() => "UInt32",
                        _ => "Float32",
                    },
                    _ => "Float32",
                });
                out.push_str("{\"kind\":\"let\",\"name\":");
                push_jstr(out, name);
                let _ = write!(
                    out,
                    ",\"scalar\":\"{}\",\"mut\":{},\"val\":",
                    sc,
                    if *is_mut { "true" } else { "false" }
                );
                emit_expr_json(out, value, shared_names)?;
                out.push('}');
                Ok(())
            }
            Stmt::Assign { target, value, .. } => {
                if !first {
                    out.push(',');
                }
                first = false;
                match &target.kind {
                    ExprKind::Ident(nm) => {
                        out.push_str("{\"kind\":\"assign\",\"name\":");
                        push_jstr(out, nm);
                        out.push_str(",\"val\":");
                        emit_expr_json(out, value, shared_names)?;
                        out.push('}');
                        Ok(())
                    }
                    ExprKind::Index { target: arr, index } => {
                        let ExprKind::Ident(bname) = &arr.kind else {
                            return Err("GPU store target must be identifier".into());
                        };
                        if shared_names.contains(bname) {
                            out.push_str("{\"kind\":\"shared_store\",\"shared\":");
                            push_jstr(out, bname);
                        } else {
                            out.push_str("{\"kind\":\"buf_store\",\"buf\":");
                            push_jstr(out, bname);
                        }
                        out.push_str(",\"index\":");
                        emit_expr_json(out, index, shared_names)?;
                        out.push_str(",\"val\":");
                        emit_expr_json(out, value, shared_names)?;
                        out.push('}');
                        Ok(())
                    }
                    _ => Err("unsupported GPU assign target".into()),
                }
            }
            Stmt::Expr { expr, .. } => {
                if let ExprKind::Call { callee, .. } = &expr.kind
                    && let ExprKind::Ident(c) = &callee.kind
                    && c == "gpu_barrier"
                {
                    if !first {
                        out.push(',');
                    }
                    first = false;
                    out.push_str("{\"kind\":\"barrier\"}");
                    return Ok(());
                }
                if let ExprKind::If { cond, then_block, else_branch } = &expr.kind {
                    if !first {
                        out.push(',');
                    }
                    first = false;
                    out.push_str("{\"kind\":\"if\",\"cond\":");
                    emit_expr_json(out, cond, shared_names)?;
                    out.push_str(",\"then\":");
                    emit_block_stmts_json(out, then_block, shared_names)?;
                    if let Some(eb) = else_branch {
                        if let ExprKind::Block(b) = &eb.kind {
                            out.push_str(",\"else\":");
                            emit_block_stmts_json(out, b, shared_names)?;
                        }
                    }
                    out.push('}');
                    return Ok(());
                }
                Ok(())
            }
            Stmt::For { binding, iter, body, .. } => {
                let ForBinding::Ident(var) = binding else {
                    return Err("GPU `for` loop requires single identifier binding".into());
                };
                let ExprKind::Range { start, end } = &iter.kind else {
                    return Err("GPU `for` loop requires range `start..end`".into());
                };
                if !first {
                    out.push(',');
                }
                first = false;
                out.push_str("{\"kind\":\"for\",\"var\":");
                push_jstr(out, var);
                out.push_str(",\"start\":");
                emit_expr_json(out, start, shared_names)?;
                out.push_str(",\"end\":");
                emit_expr_json(out, end, shared_names)?;
                out.push_str(",\"body\":");
                emit_block_stmts_json(out, body, shared_names)?;
                out.push('}');
                Ok(())
            }
            Stmt::Return { .. } => {
                if !first {
                    out.push(',');
                }
                first = false;
                out.push_str("{\"kind\":\"return\"}");
                Ok(())
            }
            _ => Ok(()),
        }
    };
    for s in &blk.stmts {
        emit_stmt(out, s)?;
    }
    out.push(']');
    Ok(())
}

/// Extracts all `@gpu.kernel` functions in `program` into Pure-Taut `packages/taut-gpu/codegen`
/// JSON IR (`ir_version = 1`).
pub fn export_gpu_kernels_to_ir_json(program: &Program, mod_name: &str) -> Result<String, String> {
    let mut struct_fields: BTreeMap<String, Vec<(String, TypeExpr)>> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            let fs: Vec<(String, TypeExpr)> = r
                .fields
                .iter()
                .filter(|f| !f.is_ghost)
                .map(|f| (f.name.clone(), f.ty.clone()))
                .collect();
            struct_fields.insert(r.name.clone(), fs);
        }
    }

    let mut out = String::with_capacity(2048);
    out.push_str("{\"ir_version\":1,\"module\":");
    push_jstr(&mut out, mod_name);
    out.push_str(",\"kernels\":[");

    let mut count = 0usize;
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if !is_gpu_kernel_attrs(&f.attrs) || f.is_ghost || !f.type_params.is_empty() {
            continue;
        }
        if count > 0 {
            out.push(',');
        }
        count += 1;
        let (wg_x, wg_y, wg_z) = extract_wg_dims(&f.attrs);
        out.push_str("{\"name\":");
        push_jstr(&mut out, &f.name);
        let _ = write!(out, ",\"wg_x\":{},\"wg_y\":{},\"wg_z\":{},\"params\":[", wg_x, wg_y, wg_z);
        let mut binding = 0usize;
        let mut first_p = true;
        for p in &f.params {
            if !is_buf_ty(&p.ty)
                && let TypeExpr::Named { name, args, .. } = &p.ty
                && args.is_empty()
                && let Some(rfs) = struct_fields.get(name)
            {
                for (fname, fty) in rfs {
                    if !first_p {
                        out.push(',');
                    }
                    first_p = false;
                    let flat = format!("{}_{}", p.name, fname);
                    out.push_str("{\"name\":");
                    push_jstr(&mut out, &flat);
                    let _ = write!(
                        out,
                        ",\"binding\":{},\"scalar\":\"{}\",\"is_buffer\":false,\"read_only\":true,\"addr_space\":\"constant\"}}",
                        binding,
                        scalar_from_ty(fty)
                    );
                    binding += 1;
                }
                continue;
            }
            if !first_p {
                out.push(',');
            }
            first_p = false;
            let is_buf = is_buf_ty(&p.ty);
            let ro = !p.is_inout;
            out.push_str("{\"name\":");
            push_jstr(&mut out, &p.name);
            let _ = write!(
                out,
                ",\"binding\":{},\"scalar\":\"{}\",\"is_buffer\":{},\"read_only\":{},\"addr_space\":\"{}\"}}",
                binding,
                scalar_from_ty(&p.ty),
                if is_buf { "true" } else { "false" },
                if ro { "true" } else { "false" },
                if is_buf { "device" } else { "constant" }
            );
            binding += 1;
        }
        let mut shared = Vec::new();
        collect_shared_in_block(&f.body, &mut shared);
        let shared_names: BTreeSet<String> = shared.iter().map(|(n, _, _)| n.clone()).collect();
        out.push_str("],\"shared\":[");
        for (si, (sname, sc, cnt)) in shared.iter().enumerate() {
            if si > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_jstr(&mut out, sname);
            let _ = write!(out, ",\"scalar\":\"{}\",\"elem_count\":{}}}", sc, cnt);
        }
        out.push_str("],\"body\":");
        emit_block_stmts_json(&mut out, &f.body, &shared_names)?;
        out.push('}');
    }
    out.push_str("]}");
    if count == 0 {
        return Err("no `@gpu.kernel` functions found for pure GPU codegen".into());
    }
    Ok(out)
}
