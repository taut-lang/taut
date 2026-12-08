use super::emit_ctx::ShaderEmitCtx;
use super::*;

/// Extracts the inner elementwise computation statements & stored RHS expression targeting `out_buf`
/// from a `@gpu.kernel("elementwise")` function body (unwrapping its outer `if i < n { ... }` guard).
fn extract_elementwise_stage<'a>(
    blk: &'a Block,
    out_buf: &str,
) -> (Vec<&'a Stmt>, Option<&'a Expr>, Option<String>) {
    let mut idx_var = None;
    let mut inner_blk = blk;
    for s in &blk.stmts {
        if let Stmt::Let { name, value, .. } = s {
            if matches!(&value.kind, ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::Ident(f) if f == "gpu_global_id_x"))
            {
                idx_var = Some(name.clone());
            }
        }
        if let Stmt::Expr { expr, .. } = s {
            if let ExprKind::If { then_block, else_branch: None, .. } = &expr.kind {
                inner_blk = then_block;
            }
        }
    }
    if let Some(tail) = &blk.tail {
        if let ExprKind::If { then_block, else_branch: None, .. } = &tail.kind {
            inner_blk = then_block;
        }
    }
    let mut pre_stmts = Vec::new();
    let mut out_rhs = None;
    for s in &inner_blk.stmts {
        if let Stmt::Assign { target, op: AssignOp::Set, value, .. } = s {
            if let ExprKind::Index { target: arr, .. } = &target.kind {
                if matches!(&arr.kind, ExprKind::Ident(nm) if nm == out_buf) {
                    out_rhs = Some(value);
                    continue;
                }
            }
        }
        pre_stmts.push(s);
    }
    (pre_stmts, out_rhs, idx_var)
}

// Generated buffers and workgroup arrays share the module namespace with entry
// points and structures. A separator alone cannot distinguish all source names.
pub(super) fn wgsl_global_name(used: &mut BTreeSet<String>, owner: &str, field: &str) -> String {
    let base = format!("{owner}__{field}");
    let base = if base.starts_with("__") { format!("tn{base}") } else { base };
    let mut candidate = base.clone();
    let mut suffix = 0usize;
    while !used.insert(candidate.clone()) {
        suffix += 1;
        candidate = format!("{base}_{suffix}");
    }
    candidate
}

fn fusion_temp_prefix(params: &[(String, TypeExpr, bool)]) -> String {
    let mut prefix = String::from("tn_fused_tmp");
    while params.iter().any(|(name, _, _)| name.starts_with(&prefix)) {
        prefix.push('_');
    }
    prefix
}

/// Emits a REAL AST-fused producer-consumer compute kernel in MSL or WGSL (zero stub comments,
/// zero intermediate VRAM traffic: producer output stays in a GPU register `tn_fused_tmp`).
pub(super) fn emit_ast_fused_kernel(
    plan_fn: &str,
    fused_name: &str,
    eliminated_buf: &str,
    k1: &FnDecl,
    k2: &FnDecl,
    target: ShaderTarget,
    wgsl_group: usize,
    wgsl_globals: &mut BTreeSet<String>,
    out: &mut String,
) {
    let k1_out = k1
        .params
        .iter()
        .find(|p| p.is_inout && is_buffer_param(&p.ty))
        .map(|p| p.name.clone())
        .unwrap_or_else(|| "out".into());
    let k2_in = k2
        .params
        .iter()
        .find(|p| !p.is_inout && is_buffer_param(&p.ty))
        .map(|p| p.name.clone())
        .unwrap_or_else(|| "x".into());
    let k2_out = k2
        .params
        .iter()
        .find(|p| p.is_inout && is_buffer_param(&p.ty))
        .map(|p| p.name.clone())
        .unwrap_or_else(|| "out".into());

    let k1_read_bufs: Vec<_> = k1
        .params
        .iter()
        .filter(|p| !p.is_inout && is_buffer_param(&p.ty))
        .collect();
    let k2_extra_read_bufs: Vec<_> = k2
        .params
        .iter()
        .filter(|p| !p.is_inout && is_buffer_param(&p.ty) && p.name != k2_in)
        .collect();

    // Build unified fused parameter list: all k1 inputs + extra k2 inputs + k2 output + `total: u32`
    let mut fused_params: Vec<(String, TypeExpr, bool)> = Vec::new();
    let mut k1_subst = BTreeMap::new();
    let mut k2_subst = BTreeMap::new();
    let mut used_names = std::collections::BTreeSet::new();

    for p in &k1_read_bufs {
        let mut nm = p.name.clone();
        while !used_names.insert(nm.clone()) {
            nm = format!("p1_{}", nm);
        }
        k1_subst.insert(p.name.clone(), nm.clone());
        fused_params.push((nm, p.ty.clone(), false));
    }
    for p in &k2_extra_read_bufs {
        let mut nm = p.name.clone();
        while !used_names.insert(nm.clone()) {
            nm = format!("p2_{}", nm);
        }
        k2_subst.insert(p.name.clone(), nm.clone());
        fused_params.push((nm, p.ty.clone(), false));
    }
    let out_nm = if used_names.insert("out".into()) {
        "out".to_string()
    } else {
        "fused_out".to_string()
    };
    k2_subst.insert(k2_out.clone(), out_nm.clone());
    let out_ty = k2
        .params
        .iter()
        .find(|p| p.name == k2_out)
        .map(|p| p.ty.clone())
        .unwrap_or_else(|| TypeExpr::Named {
            name: "List".into(),
            version: None,
            args: vec![TypeExpr::Named {
                name: "Float32".into(),
                version: None,
                args: vec![],
                span: k2.span,
            }],
            span: k2.span,
        });
    fused_params.push((out_nm.clone(), out_ty, true));

    let total_nm = "total".to_string();
    fused_params.push((
        total_nm.clone(),
        TypeExpr::Named {
            name: "UInt32".into(),
            version: None,
            args: vec![],
            span: k2.span,
        },
        false,
    ));

    let (k1_pre, k1_rhs, k1_idx) = extract_elementwise_stage(&k1.body, &k1_out);
    let (k2_pre, k2_rhs, k2_idx) = extract_elementwise_stage(&k2.body, &k2_out);
    if let Some(iv) = k1_idx {
        k1_subst.insert(iv, "idx".into());
    }
    if let Some(iv) = k2_idx {
        k2_subst.insert(iv, "idx".into());
    }

    let fused_tmp = fusion_temp_prefix(&fused_params);
    let mut k2_buf_reads = BTreeMap::new();
    k2_buf_reads.insert(k2_in.clone(), fused_tmp.clone());

    out.push_str(&format!(
        "// Auto-fused (AST inlined) by @gpu.graph `{}`: `{}` + `{}` (eliminates transient VRAM buffer `{}`)\n",
        plan_fn, k1.name, k2.name, eliminated_buf
    ));

    match target {
        ShaderTarget::Msl => {
            out.push_str(&format!("kernel void {}(\n", fused_name));
            let mut pstrs = Vec::new();
            for (idx, (nm, ty, is_io)) in fused_params.iter().enumerate() {
                let bt = map_type_name(ty, target);
                if is_buffer_param(ty) {
                    let qual = if *is_io { "device" } else { "device const" };
                    pstrs.push(format!("    {} {}* {} [[buffer({})]]", qual, bt, nm, idx));
                } else {
                    pstrs.push(format!("    constant {}& {} [[buffer({})]]", bt, nm, idx));
                }
            }
            pstrs.push("    uint3 gid [[thread_position_in_grid]]".into());
            out.push_str(&pstrs.join(",\n"));
            out.push_str("\n) {\n    const int idx = (int)(gid.x);\n    if (idx < (int)(total)) {\n");
            let empty = BTreeMap::new();
            let empty_fields = BTreeMap::new();
            let mut ctx1 = ShaderEmitCtx::new(target, &k1_subst, &empty, &empty_fields, &k1.params);
            ctx1.visible_names.insert("idx".into());
            ctx1.visible_names.insert(fused_tmp.clone());
            for s in k1_pre {
                ctx1.emit_stmt(s, 8, out);
            }
            let prod_expr = k1_rhs
                .map(|e| ctx1.emit_expr(e, 8, Some("float"), out))
                .unwrap_or_else(|| "0.0f".into());
            out.push_str(&format!("        const float {fused_tmp} = {};\n", prod_expr));
            let mut ctx2 = ShaderEmitCtx::new(target, &k2_subst, &k2_buf_reads, &empty_fields, &k2.params);
            ctx2.visible_names.extend(ctx1.visible_names);
            ctx2.next_tmp = ctx1.next_tmp;
            ctx2.next_shadow = ctx1.next_shadow;
            for s in k2_pre {
                ctx2.emit_stmt(s, 8, out);
            }
            let cons_expr = k2_rhs
                .map(|e| ctx2.emit_expr(e, 8, Some("float"), out))
                .unwrap_or_else(|| fused_tmp.clone());
            out.push_str(&format!("        {}[idx] = {};\n    }}\n}}\n\n", out_nm, cons_expr));
        }
        ShaderTarget::Wgsl => {
            let mut wgsl_k1_subst = k1_subst.clone();
            let mut wgsl_k2_subst = k2_subst.clone();
            let mut wgsl_out_nm = out_nm.clone();
            let mut wgsl_total_nm = total_nm.clone();
            for (idx, (nm, ty, is_io)) in fused_params.iter().enumerate() {
                let gnm = wgsl_global_name(wgsl_globals, fused_name, nm);
                let bt = map_type_name(ty, target);
                for v in wgsl_k1_subst.values_mut() {
                    if v == nm {
                        *v = gnm.clone();
                    }
                }
                for v in wgsl_k2_subst.values_mut() {
                    if v == nm {
                        *v = gnm.clone();
                    }
                }
                if nm == &out_nm {
                    wgsl_out_nm = gnm.clone();
                }
                if nm == &total_nm {
                    wgsl_total_nm = gnm.clone();
                }
                if is_buffer_param(ty) {
                    let acc = if *is_io { "read_write" } else { "read" };
                    out.push_str(&format!(
                        "@group({}) @binding({}) var<storage, {}> {}: array<{}>;\n",
                        wgsl_group, idx, acc, gnm, bt
                    ));
                } else {
                    out.push_str(&format!(
                        "@group({}) @binding({}) var<uniform> {}: {};\n",
                        wgsl_group, idx, gnm, bt
                    ));
                }
            }
            out.push_str(&format!(
                "@compute @workgroup_size(64, 1, 1)\nfn {}(@builtin(global_invocation_id) gid: vec3<u32>) {{\n    let idx = i32(gid.x);\n    if (idx < i32({})) {{\n",
                fused_name, wgsl_total_nm
            ));
            let empty = BTreeMap::new();
            let empty_fields = BTreeMap::new();
            let mut ctx1 = ShaderEmitCtx::new(target, &wgsl_k1_subst, &empty, &empty_fields, &k1.params);
            ctx1.visible_names.insert("idx".into());
            ctx1.visible_names.insert(fused_tmp.clone());
            for s in k1_pre {
                ctx1.emit_stmt(s, 8, out);
            }
            let prod_expr = k1_rhs
                .map(|e| ctx1.emit_expr(e, 8, Some("f32"), out))
                .unwrap_or_else(|| "0.0".into());
            out.push_str(&format!("        let {fused_tmp}: f32 = {};\n", prod_expr));
            let mut ctx2 = ShaderEmitCtx::new(target, &wgsl_k2_subst, &k2_buf_reads, &empty_fields, &k2.params);
            ctx2.visible_names.extend(ctx1.visible_names);
            ctx2.next_tmp = ctx1.next_tmp;
            ctx2.next_shadow = ctx1.next_shadow;
            for s in k2_pre {
                ctx2.emit_stmt(s, 8, out);
            }
            let cons_expr = k2_rhs
                .map(|e| ctx2.emit_expr(e, 8, Some("f32"), out))
                .unwrap_or_else(|| fused_tmp.clone());
            out.push_str(&format!("        {}[idx] = {};\n    }}\n}}\n\n", wgsl_out_nm, cons_expr));
        }
    }
}

/// Emits a general N-stage (`k0 -> k1 -> ... -> km`, N >= 3) AST-inlined fused compute kernel
/// in MSL or WGSL, keeping every intermediate value in a GPU register (`tn_fused_tmp_0`, `tn_fused_tmp_1`, ...).
pub(super) fn emit_ast_fused_chain(
    plan_fn: &str,
    fused_name: &str,
    eliminated_bufs: &[String],
    stages: &[&FnDecl],
    target: ShaderTarget,
    wgsl_group: usize,
    wgsl_globals: &mut BTreeSet<String>,
    out: &mut String,
) {
    let mut fused_params: Vec<(String, TypeExpr, bool)> = Vec::new();
    let mut stage_substs: Vec<BTreeMap<String, String>> = Vec::new();
    let mut stage_in_bufs: Vec<String> = Vec::new();
    let mut stage_out_bufs: Vec<String> = Vec::new();
    let mut used_names = std::collections::BTreeSet::new();

    for (si, k) in stages.iter().enumerate() {
        let mut ksub = BTreeMap::new();
        let k_out = k
            .params
            .iter()
            .find(|p| p.is_inout && is_buffer_param(&p.ty))
            .map(|p| p.name.clone())
            .unwrap_or_else(|| "out".into());
        let k_in = k
            .params
            .iter()
            .find(|p| !p.is_inout && is_buffer_param(&p.ty))
            .map(|p| p.name.clone())
            .unwrap_or_else(|| "x".into());
        for p in &k.params {
            if !is_buffer_param(&p.ty) || p.is_inout {
                continue;
            }
            if si > 0 && p.name == k_in {
                continue;
            }
            let mut nm = p.name.clone();
            while !used_names.insert(nm.clone()) {
                nm = format!("p{}_{}", si, nm);
            }
            ksub.insert(p.name.clone(), nm.clone());
            fused_params.push((nm, p.ty.clone(), false));
        }
        stage_substs.push(ksub);
        stage_in_bufs.push(k_in);
        stage_out_bufs.push(k_out);
    }

    let last = *stages.last().unwrap();
    let last_out_name = stage_out_bufs.last().unwrap();
    let out_nm = if used_names.insert("out".into()) {
        "out".to_string()
    } else {
        "fused_out".to_string()
    };
    let out_ty = last
        .params
        .iter()
        .find(|p| &p.name == last_out_name)
        .map(|p| p.ty.clone())
        .unwrap_or_else(|| TypeExpr::Named {
            name: "List".into(),
            version: None,
            args: vec![TypeExpr::Named { name: "Float32".into(), version: None, args: vec![], span: last.span }],
            span: last.span,
        });
    fused_params.push((out_nm.clone(), out_ty, true));
    let total_nm = "total".to_string();
    fused_params.push((
        total_nm.clone(),
        TypeExpr::Named { name: "UInt32".into(), version: None, args: vec![], span: last.span },
        false,
    ));

    let fused_tmp = fusion_temp_prefix(&fused_params);
    let names_joined: Vec<&str> = stages.iter().map(|s| s.name.as_str()).collect();
    out.push_str(&format!(
        "// Auto-fused {}-stage chain by @gpu.graph `{}`: `{}` (eliminates VRAM buffers: {})\n",
        stages.len(),
        plan_fn,
        names_joined.join(" -> "),
        eliminated_bufs.join(", ")
    ));

    match target {
        ShaderTarget::Msl => {
            out.push_str(&format!("kernel void {}(\n", fused_name));
            let mut pstrs = Vec::new();
            for (idx, (nm, ty, is_io)) in fused_params.iter().enumerate() {
                let bt = map_type_name(ty, target);
                if is_buffer_param(ty) {
                    let qual = if *is_io { "device" } else { "device const" };
                    pstrs.push(format!("    {} {}* {} [[buffer({})]]", qual, bt, nm, idx));
                } else {
                    pstrs.push(format!("    constant {}& {} [[buffer({})]]", bt, nm, idx));
                }
            }
            pstrs.push("    uint3 gid [[thread_position_in_grid]]".into());
            out.push_str(&pstrs.join(",\n"));
            out.push_str("\n) {\n    const int idx = (int)(gid.x);\n    if (idx < (int)(total)) {\n");
            let empty_fields = BTreeMap::new();
            let mut chain_visible: BTreeSet<String> = (0..stages.len() - 1)
                .map(|i| format!("{fused_tmp}_{}", i)).collect();
            chain_visible.insert("idx".into());
            let mut chain_next_tmp = 0usize;
            let mut chain_next_shadow = 0usize;
            for (si, k) in stages.iter().enumerate() {
                let (pre, rhs, iv) = extract_elementwise_stage(&k.body, &stage_out_bufs[si]);
                let mut sub = stage_substs[si].clone();
                if let Some(ivn) = iv {
                    sub.insert(ivn, "idx".into());
                }
                let mut reads = BTreeMap::new();
                if si > 0 {
                    reads.insert(stage_in_bufs[si].clone(), format!("{fused_tmp}_{}", si - 1));
                }
                let mut ctx = ShaderEmitCtx::new(target, &sub, &reads, &empty_fields, &k.params);
                ctx.visible_names.extend(chain_visible.iter().cloned());
                ctx.next_tmp = chain_next_tmp;
                ctx.next_shadow = chain_next_shadow;
                for s in pre {
                    ctx.emit_stmt(s, 8, out);
                }
                let expr_s = rhs
                    .map(|e| ctx.emit_expr(e, 8, Some("float"), out))
                    .unwrap_or_else(|| "0.0f".into());
                chain_visible.extend(ctx.visible_names);
                chain_next_tmp = ctx.next_tmp;
                chain_next_shadow = ctx.next_shadow;
                if si + 1 < stages.len() {
                    let tmp_nm = format!("{fused_tmp}_{}", si);
                    chain_visible.insert(tmp_nm.clone());
                    out.push_str(&format!("        const float {} = {};\n", tmp_nm, expr_s));
                } else {
                    out.push_str(&format!("        {}[idx] = {};\n", out_nm, expr_s));
                }
            }
            out.push_str("    }\n}\n\n");
        }
        ShaderTarget::Wgsl => {
            let mut wgsl_substs = stage_substs.clone();
            let mut wgsl_out_nm = out_nm.clone();
            let mut wgsl_total_nm = total_nm.clone();
            for (idx, (nm, ty, is_io)) in fused_params.iter().enumerate() {
                let gnm = wgsl_global_name(wgsl_globals, fused_name, nm);
                let bt = map_type_name(ty, target);
                for s in &mut wgsl_substs {
                    for v in s.values_mut() {
                        if v == nm {
                            *v = gnm.clone();
                        }
                    }
                }
                if nm == &out_nm {
                    wgsl_out_nm = gnm.clone();
                }
                if nm == &total_nm {
                    wgsl_total_nm = gnm.clone();
                }
                if is_buffer_param(ty) {
                    let acc = if *is_io { "read_write" } else { "read" };
                    out.push_str(&format!(
                        "@group({}) @binding({}) var<storage, {}> {}: array<{}>;\n",
                        wgsl_group, idx, acc, gnm, bt
                    ));
                } else {
                    out.push_str(&format!(
                        "@group({}) @binding({}) var<uniform> {}: {};\n",
                        wgsl_group, idx, gnm, bt
                    ));
                }
            }
            out.push_str(&format!(
                "@compute @workgroup_size(64, 1, 1)\nfn {}(@builtin(global_invocation_id) gid: vec3<u32>) {{\n    let idx = i32(gid.x);\n    if (idx < i32({})) {{\n",
                fused_name, wgsl_total_nm
            ));
            let empty_fields = BTreeMap::new();
            let mut chain_visible: BTreeSet<String> = (0..stages.len() - 1)
                .map(|i| format!("{fused_tmp}_{}", i)).collect();
            chain_visible.insert("idx".into());
            let mut chain_next_tmp = 0usize;
            let mut chain_next_shadow = 0usize;
            for (si, k) in stages.iter().enumerate() {
                let (pre, rhs, iv) = extract_elementwise_stage(&k.body, &stage_out_bufs[si]);
                let mut sub = wgsl_substs[si].clone();
                if let Some(ivn) = iv {
                    sub.insert(ivn, "idx".into());
                }
                let mut reads = BTreeMap::new();
                if si > 0 {
                    reads.insert(stage_in_bufs[si].clone(), format!("{fused_tmp}_{}", si - 1));
                }
                let mut ctx = ShaderEmitCtx::new(target, &sub, &reads, &empty_fields, &k.params);
                ctx.visible_names.extend(chain_visible.iter().cloned());
                ctx.next_tmp = chain_next_tmp;
                ctx.next_shadow = chain_next_shadow;
                for s in pre {
                    ctx.emit_stmt(s, 8, out);
                }
                let expr_s = rhs
                    .map(|e| ctx.emit_expr(e, 8, Some("f32"), out))
                    .unwrap_or_else(|| "0.0".into());
                chain_visible.extend(ctx.visible_names);
                chain_next_tmp = ctx.next_tmp;
                chain_next_shadow = ctx.next_shadow;
                if si + 1 < stages.len() {
                    let tmp_nm = format!("{fused_tmp}_{}", si);
                    chain_visible.insert(tmp_nm.clone());
                    out.push_str(&format!("        let {}: f32 = {};\n", tmp_nm, expr_s));
                } else {
                    out.push_str(&format!("        {}[idx] = {};\n", wgsl_out_nm, expr_s));
                }
            }
            out.push_str("    }\n}\n\n");
        }
    }
}

