//! Zero-Dependency Canonical GPU Program Bundle JSON (`bundle_version = 2`) Serializer.
//!
//! Exports pure AST and precomputed `GpuProgramAnalysis` data from a Taut `Program` into
//! structured JSON consumed by the Pure-Taut GPU compiler (`packages/taut-gpu/{shader,tile,graph}/`).
//! Contains ZERO shader syntax or backend codegen strings (`D-75` Stage 1 Wave 1D).

use taut_syntax::ast::*;
use taut_syntax::gpu_ir::{self, GpuProgramAnalysis};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

fn push_jstr(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn collect_type_aliases(program: &Program) -> BTreeMap<String, TypeExpr> {
    let mut aliases = BTreeMap::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            aliases.insert(ta.name.clone(), ta.base.clone());
        }
    }
    aliases
}

fn resolve_type_alias<'a>(
    ty: &'a TypeExpr,
    aliases: &'a BTreeMap<String, TypeExpr>,
) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        if let TypeExpr::Named { name, args, .. } = cur {
            if args.is_empty() {
                if let Some(next) = aliases.get(name) {
                    cur = next;
                    continue;
                }
            }
        }
        break;
    }
    cur
}

fn is_buffer_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    matches!(
        resolve_type_alias(ty, aliases),
        TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
    )
}

fn canonical_type_str(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> String {
    match resolve_type_alias(ty, aliases) {
        TypeExpr::Named { name, args, .. } => {
            if name == "List" && args.len() == 1 {
                format!("List[{}]", canonical_type_str(&args[0], aliases))
            } else if name == "SimdVec" && args.len() == 2 {
                let elem = canonical_type_str(&args[0], aliases);
                let lanes = args[1].display_name();
                format!("SimdVec[{elem},{lanes}]")
            } else {
                name.clone()
            }
        }
        TypeExpr::Array { elem, len, .. } => {
            format!("Array[{},{}]", canonical_type_str(elem, aliases), len)
        }
        _ => "Float32".to_string(),
    }
}

fn canonical_elem_type_str(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> String {
    match resolve_type_alias(ty, aliases) {
        TypeExpr::Named { name, args, .. } => {
            if name == "List" && args.len() == 1 {
                canonical_elem_type_str(&args[0], aliases)
            } else if name == "SimdVec" && args.len() == 2 {
                let elem = canonical_elem_type_str(&args[0], aliases);
                let lanes = args[1].display_name();
                format!("SimdVec[{elem},{lanes}]")
            } else {
                name.clone()
            }
        }
        TypeExpr::Array { elem, len, .. } => {
            format!("Array[{},{}]", canonical_elem_type_str(elem, aliases), len)
        }
        _ => "Float32".to_string(),
    }
}

fn subword_buf_info(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> (u8, bool) {
    match resolve_type_alias(ty, aliases) {
        TypeExpr::Named { name, args, .. } => {
            if name == "Bytes" {
                return (1, false);
            }
            if name == "List" && args.len() == 1 {
                if let TypeExpr::Named { name: elem, .. } = resolve_type_alias(&args[0], aliases) {
                    return match elem.as_str() {
                        "UInt8" => (1, false),
                        "Int8" => (1, true),
                        "UInt16" => (2, false),
                        "Int16" => (2, true),
                        _ => (0, false),
                    };
                }
            }
            (0, false)
        }
        _ => (0, false),
    }
}

fn is_bf16_buf(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    match resolve_type_alias(ty, aliases) {
        TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
            matches!(
                resolve_type_alias(&args[0], aliases),
                TypeExpr::Named { name: en, args: ea, .. } if en == "BFloat16" && ea.is_empty()
            )
        }
        _ => false,
    }
}

fn bounded_workgroup(f: &FnDecl) -> Option<[i64; 3]> {
    if let Some(attr) = gpu_ir::bounded_attribute(f) {
        if let Ok((_, group)) = gpu_ir::wgsl_geometry(attr) {
            return Some(group);
        }
    }
    for attr in &f.attrs {
        if attr.name != "gpu.kernel" {
            continue;
        }
        for arg in &attr.args {
            if arg.key.as_deref() == Some("workgroup_size") {
                match &arg.value.kind {
                    ExprKind::Int(x) if *x > 0 => return Some([*x, 1, 1]),
                    ExprKind::Tuple(elems) if !elems.is_empty() && elems.len() <= 3 => {
                        let mut dims = [1i64; 3];
                        let mut ok = true;
                        for (i, e) in elems.iter().enumerate() {
                            if let ExprKind::Int(v) = e.kind {
                                if v > 0 {
                                    dims[i] = v;
                                } else {
                                    ok = false;
                                }
                            } else {
                                ok = false;
                            }
                        }
                        if ok {
                            return Some(dims);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    None
}

fn has_simdgroup_mma_attr(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| {
        a.name == "gpu.kernel"
            && a.args.iter().any(|arg| {
                arg.key.as_deref() == Some("simdgroup_mma")
                    || arg.key.as_deref() == Some("mma")
                    || matches!(
                        &arg.value.kind,
                        ExprKind::Str(s) | ExprKind::Ident(s) if s == "simdgroup_mma" || s == "mma"
                    )
            })
    })
}

fn binop_sym(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        _ => "+",
    }
}

fn assign_op_sym(op: AssignOp) -> &'static str {
    match op {
        AssignOp::Set => "=",
        AssignOp::AddSet => "+=",
        AssignOp::SubSet => "-=",
        AssignOp::MulSet => "*=",
        AssignOp::DivSet => "/=",
        AssignOp::BitAndSet => "&=",
        AssignOp::BitOrSet => "|=",
        AssignOp::BitXorSet => "^=",
        AssignOp::ShlSet => "<<=",
        AssignOp::ShrSet => ">>=",
    }
}

fn unop_sym(op: UnOp) -> &'static str {
    match op {
        UnOp::Neg => "-",
        UnOp::Not => "!",
        UnOp::BitNot => "~",
    }
}

fn write_pattern_json(out: &mut String, pat: &Pattern) {
    match pat {
        Pattern::Wildcard(_) => out.push_str("{\"k\":\"wild\"}"),
        Pattern::Ident(name, _) => {
            out.push_str("{\"k\":\"ident\",\"n\":");
            push_jstr(out, name);
            out.push('}');
        }
        Pattern::Int(v, _) => {
            let _ = write!(out, "{{\"k\":\"int\",\"v\":{}}}", v);
        }
        Pattern::Bool(b, _) => {
            let _ = write!(out, "{{\"k\":\"bool\",\"v\":{}}}", if *b { "true" } else { "false" });
        }
        Pattern::Range { start, end, inclusive, .. } => {
            let _ = write!(
                out,
                "{{\"k\":\"range\",\"s\":{},\"e\":{},\"inc\":{}}}",
                start,
                end,
                if *inclusive { "true" } else { "false" }
            );
        }
        Pattern::Bind { name, pat: inner, .. } => {
            out.push_str("{\"k\":\"bind\",\"n\":");
            push_jstr(out, name);
            out.push_str(",\"p\":");
            write_pattern_json(out, inner);
            out.push('}');
        }
        Pattern::Tuple(ps, _) => {
            out.push_str("{\"k\":\"tuple\",\"ps\":[");
            for (i, p) in ps.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_pattern_json(out, p);
            }
            out.push_str("]}");
        }
        _ => out.push_str("{\"k\":\"wild\"}"),
    }
}

fn write_expr_json(out: &mut String, expr: &Expr, aliases: &BTreeMap<String, TypeExpr>) {
    match &expr.kind {
        ExprKind::Int(n) => {
            let _ = write!(out, "{{\"k\":\"int\",\"v\":{}}}", n);
        }
        ExprKind::Float(f) => {
            let s = format!("{}", f);
            let with_dot = if s.contains('.') || s.contains('e') || s.contains('E') {
                s
            } else {
                format!("{}.0", s)
            };
            out.push_str("{\"k\":\"float\",\"v\":");
            push_jstr(out, &with_dot);
            out.push('}');
        }
        ExprKind::Bool(b) => {
            let _ = write!(out, "{{\"k\":\"bool\",\"v\":{}}}", if *b { "true" } else { "false" });
        }
        ExprKind::Ident(s) => {
            out.push_str("{\"k\":\"ident\",\"n\":");
            push_jstr(out, s);
            out.push('}');
        }
        ExprKind::Field { target, field } => {
            out.push_str("{\"k\":\"field\",\"t\":");
            write_expr_json(out, target, aliases);
            out.push_str(",\"f\":");
            push_jstr(out, field);
            out.push('}');
        }
        ExprKind::Index { target, index } => {
            out.push_str("{\"k\":\"index\",\"t\":");
            write_expr_json(out, target, aliases);
            out.push_str(",\"i\":");
            write_expr_json(out, index, aliases);
            out.push('}');
        }
        ExprKind::Cast { expr: inner, ty, .. } => {
            out.push_str("{\"k\":\"cast\",\"ty\":");
            push_jstr(out, &canonical_elem_type_str(ty, aliases));
            out.push_str(",\"e\":");
            write_expr_json(out, inner, aliases);
            out.push('}');
        }
        ExprKind::Unary { op, expr: inner } => {
            out.push_str("{\"k\":\"un\",\"op\":");
            push_jstr(out, unop_sym(*op));
            out.push_str(",\"e\":");
            write_expr_json(out, inner, aliases);
            out.push('}');
        }
        ExprKind::Binary { op, left, right } => {
            out.push_str("{\"k\":\"bin\",\"op\":");
            push_jstr(out, binop_sym(*op));
            out.push_str(",\"l\":");
            write_expr_json(out, left, aliases);
            out.push_str(",\"r\":");
            write_expr_json(out, right, aliases);
            out.push('}');
        }
        ExprKind::If { cond, then_block, else_branch } => {
            out.push_str("{\"k\":\"if\",\"c\":");
            write_expr_json(out, cond, aliases);
            out.push_str(",\"t\":");
            write_block_json(out, then_block, aliases);
            if let Some(eb) = else_branch {
                out.push_str(",\"e\":");
                write_expr_json(out, eb, aliases);
            }
            out.push('}');
        }
        ExprKind::Match { scrutinee, arms } => {
            out.push_str("{\"k\":\"match\",\"s\":");
            write_expr_json(out, scrutinee, aliases);
            out.push_str(",\"arms\":[");
            for (i, arm) in arms.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str("{\"ps\":[");
                for (pi, p) in arm.patterns.iter().enumerate() {
                    if pi > 0 {
                        out.push(',');
                    }
                    write_pattern_json(out, p);
                }
                out.push(']');
                if let Some(g) = &arm.guard {
                    out.push_str(",\"g\":");
                    write_expr_json(out, g, aliases);
                }
                out.push_str(",\"b\":");
                write_expr_json(out, &arm.body, aliases);
                out.push('}');
            }
            out.push_str("]}");
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            out.push_str("{\"k\":\"block\",\"b\":");
            write_block_json(out, b, aliases);
            out.push('}');
        }
        ExprKind::Call { callee, args } => {
            out.push_str("{\"k\":\"call\",\"c\":");
            write_expr_json(out, callee, aliases);
            out.push_str(",\"a\":[");
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_json(out, &a.value, aliases);
            }
            out.push_str("]}");
        }
        ExprKind::Tuple(es) => {
            out.push_str("{\"k\":\"tuple\",\"es\":[");
            for (i, e) in es.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_json(out, e, aliases);
            }
            out.push_str("]}");
        }
        ExprKind::List(es) => {
            out.push_str("{\"k\":\"list\",\"es\":[");
            for (i, e) in es.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_json(out, e, aliases);
            }
            out.push_str("]}");
        }
        ExprKind::ArrayRepeat { value, len } => {
            out.push_str("{\"k\":\"arr_rep\",\"v\":");
            write_expr_json(out, value, aliases);
            let _ = write!(out, ",\"len\":{}}}", len);
        }
        ExprKind::Range { start, end } => {
            out.push_str("{\"k\":\"range\",\"s\":");
            write_expr_json(out, start, aliases);
            out.push_str(",\"e\":");
            write_expr_json(out, end, aliases);
            out.push('}');
        }
        _ => out.push_str("{\"k\":\"int\",\"v\":0}"),
    }
}

fn write_stmt_json(out: &mut String, stmt: &Stmt, aliases: &BTreeMap<String, TypeExpr>) {
    match stmt {
        Stmt::Let { name, ty, value, is_mut, .. } => {
            out.push_str("{\"k\":\"let\",\"n\":");
            push_jstr(out, name);
            let _ = write!(out, ",\"m\":{}", if *is_mut { "true" } else { "false" });
            if let Some(t) = ty {
                out.push_str(",\"ty\":");
                push_jstr(out, &canonical_elem_type_str(t, aliases));
                if let TypeExpr::Array { elem, .. } = resolve_type_alias(t, aliases) {
                    out.push_str(",\"arr_elem\":");
                    push_jstr(out, &canonical_elem_type_str(elem, aliases));
                }
            }
            out.push_str(",\"v\":");
            write_expr_json(out, value, aliases);
            out.push('}');
        }
        Stmt::Assign { target, op, value, .. } => {
            out.push_str("{\"k\":\"assign\",\"op\":");
            push_jstr(out, assign_op_sym(*op));
            out.push_str(",\"t\":");
            write_expr_json(out, target, aliases);
            out.push_str(",\"v\":");
            write_expr_json(out, value, aliases);
            out.push('}');
        }
        Stmt::While { cond, body, .. } => {
            out.push_str("{\"k\":\"while\",\"c\":");
            write_expr_json(out, cond, aliases);
            out.push_str(",\"b\":");
            write_block_json(out, body, aliases);
            out.push('}');
        }
        Stmt::For { binding, iter, step, body, .. } => {
            if let (ForBinding::Ident(vname), ExprKind::Range { start, end }) =
                (binding, &iter.kind)
            {
                out.push_str("{\"k\":\"for\",\"v\":");
                push_jstr(out, vname);
                out.push_str(",\"s\":");
                write_expr_json(out, start, aliases);
                out.push_str(",\"e\":");
                write_expr_json(out, end, aliases);
                if let Some(st) = step {
                    out.push_str(",\"st\":");
                    write_expr_json(out, st, aliases);
                }
                out.push_str(",\"b\":");
                write_block_json(out, body, aliases);
                out.push('}');
            } else {
                out.push_str("{\"k\":\"nop\"}");
            }
        }
        Stmt::Expr { expr, .. } => {
            out.push_str("{\"k\":\"expr\",\"e\":");
            write_expr_json(out, expr, aliases);
            out.push('}');
        }
        Stmt::Return { value, .. } => {
            out.push_str("{\"k\":\"ret\"");
            if let Some(v) = value {
                out.push_str(",\"v\":");
                write_expr_json(out, v, aliases);
            }
            out.push('}');
        }
        Stmt::Break { .. } => out.push_str("{\"k\":\"break\"}"),
        Stmt::Continue { .. } => out.push_str("{\"k\":\"cont\"}"),
        _ => out.push_str("{\"k\":\"nop\"}"),
    }
}

fn write_block_json(out: &mut String, blk: &Block, aliases: &BTreeMap<String, TypeExpr>) {
    out.push_str("{\"s\":[");
    for (i, s) in blk.stmts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_stmt_json(out, s, aliases);
    }
    out.push(']');
    if let Some(tail) = &blk.tail {
        out.push_str(",\"t\":");
        write_expr_json(out, tail, aliases);
    }
    out.push('}');
}

fn parse_const_dim_ty(ty: &TypeExpr) -> Option<usize> {
    if let TypeExpr::Named { name, args, .. } = ty {
        if args.is_empty() {
            if let Ok(v) = name.parse::<usize>() {
                if v > 0 {
                    return Some(v);
                }
            }
        }
    }
    None
}

fn parse_tensor_dtype_tag(ty: &TypeExpr) -> Option<&'static str> {
    if let TypeExpr::Named { name, .. } = ty {
        match name.as_str() {
            "Float32" | "F32" => Some("f32"),
            "Float16" | "F16" => Some("f16"),
            "BFloat16" | "BF16" => Some("bf16"),
            "FP8" | "Float8" | "F8E4M3" | "Float8E4M3" => Some("f8"),
            "Int8" | "I8" | "Q8_0" => Some("i8"),
            "Int4" | "I4" | "Q4_0" => Some("i4"),
            _ => None,
        }
    } else {
        None
    }
}

fn extract_matrix_shape(ty: &TypeExpr) -> Option<(usize, usize, &'static str)> {
    let TypeExpr::Named { name, args, .. } = ty else {
        return None;
    };
    if name != "Matrix" || args.len() < 2 {
        return None;
    }
    let rows = parse_const_dim_ty(&args[0])?;
    let cols = parse_const_dim_ty(&args[1])?;
    let mut dtype = "f32";
    for arg in &args[2..] {
        if let Some((kn, val_ty)) = arg.as_named_arg() {
            if kn == "DType" {
                dtype = parse_tensor_dtype_tag(val_ty)?;
            }
        } else {
            dtype = parse_tensor_dtype_tag(arg)?;
        }
    }
    Some((rows, cols, dtype))
}

fn arg_ident(args: &[CallArg], idx: usize) -> Option<String> {
    match &args.get(idx)?.value.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        _ => None,
    }
}

fn arg_int(args: &[CallArg], idx: usize) -> Option<i64> {
    match &args.get(idx)?.value.kind {
        ExprKind::Int(n) => Some(*n),
        _ => None,
    }
}

struct ExtractedGraphNode {
    op: &'static str,
    out_var: String,
    inputs: Vec<String>,
    axis: i64,
    slice_start: i64,
    slice_end: i64,
    causal: bool,
}

fn extract_tensor_graphs_json(out: &mut String, program: &Program) {
    out.push('[');
    let mut first_g = true;
    'functions: for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if !gpu_ir::has_gpu_graph_attr(&f.attrs) {
            continue;
        }
        let mut params: Vec<(String, usize, usize, &'static str)> = Vec::new();
        let mut known_vars: BTreeSet<String> = BTreeSet::new();
        let mut all_matrix = !f.params.is_empty();
        for p in &f.params {
            if let Some((r, c, dt)) = extract_matrix_shape(&p.ty) {
                params.push((p.name.clone(), r, c, dt));
                known_vars.insert(p.name.clone());
            } else {
                all_matrix = false;
                break;
            }
        }
        if !all_matrix {
            continue;
        }
        let named = taut_syntax::graph_calls::named_graph_calls(f, |_| true);
        let f = named.as_ref().unwrap_or(f);
        let mut nodes: Vec<ExtractedGraphNode> = Vec::new();

        let parse_op = |expr: &Expr, out_var: String, known: &mut BTreeSet<String>| -> Option<ExtractedGraphNode> {
            let ExprKind::Call { callee, args } = &expr.kind else { return None };
            let ExprKind::Ident(cname) = &callee.kind else { return None };
            let (op, inputs, axis, s_start, s_end, causal) = match cname.as_str() {
                "tg_rmsnorm" | "rmsnorm" if args.len() >= 2 => {
                    (
                        "rmsnorm",
                        vec![arg_ident(args, 0)?, arg_ident(args, 1)?],
                        1,
                        0,
                        0,
                        true,
                    )
                }
                "tg_layernorm" | "layernorm" if args.len() >= 2 => {
                    (
                        "layernorm",
                        vec![arg_ident(args, 0)?, arg_ident(args, 1)?],
                        1,
                        0,
                        0,
                        true,
                    )
                }
                "tg_matmul" | "matmul" | "tg_qmatmul" | "qmatmul" if args.len() >= 2 => {
                    (
                        "matmul",
                        vec![arg_ident(args, 0)?, arg_ident(args, 1)?],
                        1,
                        0,
                        0,
                        true,
                    )
                }
                "tg_rope" | "rope" if !args.is_empty() => {
                    ("rope", vec![arg_ident(args, 0)?], 1, 0, 0, true)
                }
                "tg_gqa_attention" | "gqa_attention" if args.len() >= 3 => {
                    (
                        "gqa_attention",
                        vec![arg_ident(args, 0)?, arg_ident(args, 1)?, arg_ident(args, 2)?],
                        1,
                        0,
                        0,
                        true,
                    )
                }
                "tg_swiglu" | "swiglu" if args.len() >= 2 => {
                    ("swiglu", vec![arg_ident(args, 0)?, arg_ident(args, 1)?], 1, 0, 0, true)
                }
                "tg_softmax" | "softmax" if !args.is_empty() => {
                    ("softmax", vec![arg_ident(args, 0)?], 1, 0, 0, true)
                }
                "tg_add" | "add" if args.len() >= 2 => {
                    ("add", vec![arg_ident(args, 0)?, arg_ident(args, 1)?], 1, 0, 0, true)
                }
                "tg_sub" | "sub" if args.len() >= 2 => {
                    ("sub", vec![arg_ident(args, 0)?, arg_ident(args, 1)?], 1, 0, 0, true)
                }
                "tg_mul" | "mul" if args.len() >= 2 => {
                    ("mul", vec![arg_ident(args, 0)?, arg_ident(args, 1)?], 1, 0, 0, true)
                }
                "tg_silu" | "silu" if !args.is_empty() => {
                    ("silu", vec![arg_ident(args, 0)?], 1, 0, 0, true)
                }
                "tg_relu" | "relu" if !args.is_empty() => {
                    ("relu", vec![arg_ident(args, 0)?], 1, 0, 0, true)
                }
                "tg_reduce_sum" | "reduce_sum" if !args.is_empty() => {
                    ("reduce_sum", vec![arg_ident(args, 0)?], arg_int(args, 1).unwrap_or(1), 0, 0, true)
                }
                "tg_reduce_max" | "reduce_max" if !args.is_empty() => {
                    ("reduce_max", vec![arg_ident(args, 0)?], arg_int(args, 1).unwrap_or(1), 0, 0, true)
                }
                "tg_transpose" | "transpose" if !args.is_empty() => {
                    ("transpose", vec![arg_ident(args, 0)?], 1, 0, 0, true)
                }
                "tg_concat" | "concat" if args.len() >= 2 => {
                    (
                        "concat",
                        vec![arg_ident(args, 0)?, arg_ident(args, 1)?],
                        arg_int(args, 2).unwrap_or(1),
                        0,
                        0,
                        true,
                    )
                }
                "tg_slice" | "slice" if args.len() >= 4 => {
                    (
                        "slice",
                        vec![arg_ident(args, 0)?],
                        arg_int(args, 1).unwrap_or(1),
                        arg_int(args, 2).unwrap_or(0),
                        arg_int(args, 3).unwrap_or(1),
                        true,
                    )
                }
                _ => return None,
            };
            if !inputs.iter().all(|v| known.contains(v)) {
                return None;
            }
            known.insert(out_var.clone());
            Some(ExtractedGraphNode {
                op,
                out_var,
                inputs,
                axis,
                slice_start: s_start,
                slice_end: s_end,
                causal,
            })
        };

        for stmt in &f.body.stmts {
            if let Stmt::Let { name, value, .. } = stmt {
                if let Some(nd) = parse_op(value, name.clone(), &mut known_vars) {
                    nodes.push(nd);
                }
            }
        }
        let mut ret_var = nodes.last().map(|n| n.out_var.clone()).unwrap_or_default();
        if let Some(tail) = &f.body.tail {
            match &tail.kind {
                ExprKind::Ident(s) => ret_var = s.clone(),
                ExprKind::Call { .. } => {
                    let out_name = "__tg_out".to_string();
                    if let Some(nd) = parse_op(tail, out_name.clone(), &mut known_vars) {
                        nodes.push(nd);
                        ret_var = out_name;
                    } else {
                        continue 'functions;
                    }
                }
                _ => {}
            }
        }
        if nodes.is_empty() || !known_vars.contains(&ret_var) {
            continue;
        }
        if !first_g {
            out.push(',');
        }
        first_g = false;
        out.push_str("{\"graph_version\":1,\"name\":");
        push_jstr(out, &f.name);
        out.push_str(",\"return\":");
        push_jstr(out, &ret_var);
        out.push_str(",\"params\":[");
        for (i, (pn, r, c, dt)) in params.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_jstr(out, pn);
            let _ = write!(out, ",\"rows\":{},\"cols\":{},\"dtype\":\"{}\"}}", r, c, dt);
        }
        out.push_str("],\"nodes\":[");
        for (i, nd) in nodes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"op\":");
            push_jstr(out, nd.op);
            out.push_str(",\"out\":");
            push_jstr(out, &nd.out_var);
            out.push_str(",\"inputs\":[");
            for (ii, iv) in nd.inputs.iter().enumerate() {
                if ii > 0 {
                    out.push(',');
                }
                push_jstr(out, iv);
            }
            let _ = write!(
                out,
                "],\"axis\":{},\"slice_start\":{},\"slice_end\":{},\"causal\":{}}}",
                nd.axis,
                nd.slice_start,
                nd.slice_end,
                if nd.causal { "true" } else { "false" }
            );
        }
        out.push_str("]}");
    }
    out.push(']');
}

fn write_dispatch_contracts_json(
    out: &mut String,
    program: &Program,
    verified: &GpuProgramAnalysis,
) {
    let mut keys: BTreeMap<String, String> = BTreeMap::new();
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if gpu_ir::bounded_attribute(f).is_none() {
            continue;
        }
        let val = match verified.kernel_dispatch_contracts.get(&f.name) {
            Some(Ok(c)) => {
                let mut s = String::new();
                let _ = write!(
                    s,
                    "{{\"grid\":[{},{},{}],\"group\":[{},{},{}],\"bindings\":[",
                    c.grid[0], c.grid[1], c.grid[2], c.group[0], c.group[1], c.group[2]
                );
                for (i, b) in c.bindings.iter().enumerate() {
                    if i > 0 {
                        s.push(',');
                    }
                    let _ = write!(
                        s,
                        "{{\"bytes\":{},\"storage\":{},\"writable\":{}}}",
                        b.bytes,
                        if b.storage { "true" } else { "false" },
                        if b.writable { "true" } else { "false" }
                    );
                }
                s.push_str("]}");
                s
            }
            Some(Err(reason)) => {
                let mut s = String::from("{\"error\":");
                push_jstr(&mut s, reason);
                s.push('}');
                s
            }
            None => "{\"error\":\"kernel lacks its bounded write proof\"}".to_string(),
        };
        keys.insert(f.name.clone(), val);
    }
    let existing: BTreeSet<String> = keys.keys().cloned().collect();
    for plan in &verified.gpu_graphs {
        for fusion in &plan.fusions {
            if fusion
                .chain_kernels
                .iter()
                .chain([&fusion.first_kernel, &fusion.second_kernel])
                .any(|name| existing.contains(name))
            {
                keys.insert(
                    fusion.fused_name.clone(),
                    "{\"error\":\"fused entry needs a separate bounded proof\"}".to_string(),
                );
            }
        }
    }
    out.push('{');
    for (i, (k, v)) in keys.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_jstr(out, k);
        out.push(':');
        out.push_str(v);
    }
    out.push('}');
}

fn write_ast_graphs_json(out: &mut String, verified: &GpuProgramAnalysis) {
    out.push('[');
    for (gi, plan) in verified.gpu_graphs.iter().enumerate() {
        if gi > 0 {
            out.push(',');
        }
        out.push_str("{\"fn_name\":");
        push_jstr(out, &plan.fn_name);
        let _ = write!(
            out,
            ",\"barriers\":{},\"vram_slots_used\":{},\"nodes\":[",
            plan.barriers, plan.vram_slots_used
        );
        for (ni, n) in plan.nodes.iter().enumerate() {
            if ni > 0 {
                out.push(',');
            }
            out.push_str("{\"kernel_name\":");
            push_jstr(out, &n.kernel_name);
            let _ = write!(
                out,
                ",\"barrier_before\":{},\"fused\":{}",
                if n.barrier_before { "true" } else { "false" },
                if n.fused_into.is_some() { "true" } else { "false" }
            );
            if let Some(slot) = n.vram_slot {
                let _ = write!(out, ",\"vram_slot\":{}", slot);
            }
            out.push('}');
        }
        out.push_str("],\"fusions\":[");
        for (fi, fu) in plan.fusions.iter().enumerate() {
            if fi > 0 {
                out.push(',');
            }
            out.push_str("{\"fused_name\":");
            push_jstr(out, &fu.fused_name);
            out.push_str(",\"first_kernel\":");
            push_jstr(out, &fu.first_kernel);
            out.push_str(",\"second_kernel\":");
            push_jstr(out, &fu.second_kernel);
            out.push_str(",\"eliminated_buffer\":");
            push_jstr(out, &fu.eliminated_buffer);
            out.push_str(",\"chain_kernels\":[");
            for (ci, ck) in fu.chain_kernels.iter().enumerate() {
                if ci > 0 {
                    out.push(',');
                }
                push_jstr(out, ck);
            }
            out.push_str("],\"eliminated_buffers\":[");
            for (ei, eb) in fu.eliminated_buffers.iter().enumerate() {
                if ei > 0 {
                    out.push(',');
                }
                push_jstr(out, eb);
            }
            out.push_str("]}");
        }
        out.push_str("]}");
    }
    out.push(']');
}

/// Serializes the entire GPU program surface (`@gpu.struct`, `@gpu.kernel`, `@gpu.graph` AST &
/// tensor graphs, and dispatch contracts) into canonical `bundle_version = 2` JSON for Pure-Taut
/// `packages/taut-gpu/{shader,tile,graph}/`.
pub fn export_gpu_bundle_json(
    program: &Program,
    verified: &GpuProgramAnalysis,
    mod_name: &str,
    is_wgsl: bool,
) -> String {
    let inlined = gpu_ir::inline_gpu_device_calls(program);
    let prepared = gpu_ir::fold_gpu_target_capabilities(&inlined, !is_wgsl, !is_wgsl, is_wgsl);
    let aliases = collect_type_aliases(&prepared);

    let mut out = String::with_capacity(4096);
    out.push_str("{\"bundle_version\":2,\"module\":");
    push_jstr(&mut out, mod_name);

    // 1. `@gpu.struct` records
    out.push_str(",\"structs\":[");
    let mut first_st = true;
    for item in &prepared.items {
        if let Item::Record(r) = item {
            if taut_syntax::has_gpu_struct(&r.attrs) {
                if !first_st {
                    out.push(',');
                }
                first_st = false;
                out.push_str("{\"name\":");
                push_jstr(&mut out, &r.name);
                out.push_str(",\"fields\":[");
                for (fi, f) in r.fields.iter().enumerate() {
                    if fi > 0 {
                        out.push(',');
                    }
                    let fty = canonical_elem_type_str(&f.ty, &aliases);
                    out.push_str("{\"name\":");
                    push_jstr(&mut out, &f.name);
                    out.push_str(",\"ty\":");
                    push_jstr(&mut out, &fty);
                    out.push('}');
                }
                out.push_str("]}");
            }
        }
    }
    out.push(']');

    // 2. `@gpu.kernel` functions
    out.push_str(",\"kernels\":[");
    let mut first_k = true;
    for item in &prepared.items {
        if let Item::Fn(f) = item {
            if !gpu_ir::has_kernel_attr(&f.attrs) {
                continue;
            }
            if !first_k {
                out.push(',');
            }
            first_k = false;
            out.push_str("{\"name\":");
            push_jstr(&mut out, &f.name);
            if let Some([gx, gy, gz]) = bounded_workgroup(f) {
                let _ = write!(out, ",\"wg\":[{},{},{}]", gx, gy, gz);
            }
            if let Some(attr) = gpu_ir::bounded_attribute(f) {
                if let Ok(([bx, by, bz], _)) = gpu_ir::wgsl_geometry(attr) {
                    let _ = write!(out, ",\"bounded_grid\":[{},{},{}]", bx, by, bz);
                }
                out.push_str(",\"is_bounded\":true");
            } else {
                out.push_str(",\"is_bounded\":false");
            }
            let _ = write!(
                out,
                ",\"simdgroup_mma\":{}",
                if has_simdgroup_mma_attr(f) { "true" } else { "false" }
            );
            out.push_str(",\"params\":[");
            for (pi, p) in f.params.iter().enumerate() {
                if pi > 0 {
                    out.push(',');
                }
                let is_buf = is_buffer_ty(&p.ty, &aliases);
                let full_ty = canonical_type_str(&p.ty, &aliases);
                let elem_ty = canonical_elem_type_str(&p.ty, &aliases);
                let (sw_bytes, sw_signed) = subword_buf_info(&p.ty, &aliases);
                let bf16_b = is_bf16_buf(&p.ty, &aliases);
                out.push_str("{\"name\":");
                push_jstr(&mut out, &p.name);
                out.push_str(",\"ty\":");
                push_jstr(&mut out, &full_ty);
                out.push_str(",\"elem_ty\":");
                push_jstr(&mut out, &elem_ty);
                let _ = write!(
                    out,
                    ",\"is_inout\":{},\"is_buf\":{},\"sw_bytes\":{},\"sw_signed\":{},\"bf16_buf\":{}}}",
                    if p.is_inout { "true" } else { "false" },
                    if is_buf { "true" } else { "false" },
                    sw_bytes,
                    if sw_signed { "true" } else { "false" },
                    if bf16_b { "true" } else { "false" }
                );
            }
            out.push_str("],\"body\":");
            write_block_json(&mut out, &f.body, &aliases);
            out.push('}');
        }
    }
    out.push(']');

    // 3. AST-level `@gpu.graph` fusion plans
    out.push_str(",\"ast_graphs\":");
    write_ast_graphs_json(&mut out, verified);

    // 4. Verified bounded dispatch contracts
    out.push_str(",\"dispatch_contracts\":");
    write_dispatch_contracts_json(&mut out, &prepared, verified);

    // 5. Declarative `Matrix[R, C, DType]` `@gpu.graph` tensor dataflow graphs
    out.push_str(",\"tensor_graphs\":");
    extract_tensor_graphs_json(&mut out, &prepared);

    out.push('}');
    out
}
