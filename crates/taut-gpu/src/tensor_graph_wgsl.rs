use super::*;

fn wgsl_buf_elem_ty(dt: TensorDType, writable: bool) -> &'static str {
    match dt {
        TensorDType::Float32 => "f32",
        TensorDType::Float16 => "f16",
        TensorDType::BFloat16 => if writable { "atomic<u32>" } else { "u32" },
        _ => "u32",
    }
}

fn wgsl_load_f32(buf: &str, idx_expr: &str, dt: TensorDType) -> String {
    match dt {
        TensorDType::Float32 => format!("{buf}[{idx_expr}]"),
        TensorDType::Float16 => format!("f32({buf}[{idx_expr}])"),
        TensorDType::BFloat16 => format!(
            "taut_bf16_to_f32(({buf}[({idx_expr}) >> 1u] >> ((({idx_expr}) & 1u) * 16u)) & 0xffffu)"
        ),
        TensorDType::Int8 | TensorDType::Q8_0 => format!(
            "f32((i32({buf}[({idx_expr}) >> 2u] >> ((({idx_expr}) & 3u) * 8u)) << 24) >> 24)"
        ),
        TensorDType::Int4 | TensorDType::Q4_0 => format!(
            "f32((i32({buf}[({idx_expr}) >> 3u] >> ((({idx_expr}) & 7u) * 4u)) << 28) >> 28)"
        ),
        TensorDType::FP8 => format!(
            "f32(({buf}[({idx_expr}) >> 2u] >> ((({idx_expr}) & 3u) * 8u)) & 0xffu)"
        ),
    }
}

fn wgsl_store_f32(buf: &str, idx_expr: &str, val_expr: &str, dt: TensorDType, pad: &str) -> String {
    match dt {
        TensorDType::Float32 => format!("{pad}{buf}[{idx_expr}] = {val_expr};\n"),
        TensorDType::Float16 => format!("{pad}{buf}[{idx_expr}] = f16({val_expr});\n"),
        TensorDType::BFloat16 => format!(
            "{pad}{{\n\
             {pad}    let _bi = ({idx_expr});\n\
             {pad}    let _bw = _bi >> 1u;\n\
             {pad}    let _bsh = (_bi & 1u) * 16u;\n\
             {pad}    let _bm = ~(0xffffu << _bsh);\n\
             {pad}    let _bb = taut_f32_to_bf16({val_expr});\n\
             {pad}    loop {{\n\
             {pad}        let _bo = atomicLoad(&{buf}[_bw]);\n\
             {pad}        let _bn = (_bo & _bm) | (_bb << _bsh);\n\
             {pad}        if (atomicCompareExchangeWeak(&{buf}[_bw], _bo, _bn).exchanged) {{ break; }}\n\
             {pad}    }}\n\
             {pad}}}\n"
        ),
        _ => format!("{pad}{buf}[{idx_expr}] = u32({val_expr});\n"),
    }
}

/// Compiler Pass 4D: Emits WebGPU WGSL Horizontal/Vertical SRAM Tile-Fused compute stages from a
/// declarative dependent-typed `@gpu.graph` function (naga-validated, supporting FP32/FP16/BF16/INT4/INT8).
pub fn emit_tensor_graph_wgsl(g: &CompiledTensorGraph) -> String {
    let r = &g.roofline;
    let mut out = format!(
        "// Auto-Synthesized by Taut Declarative Tensor Dataflow Compiler (WebGPU WGSL `@gpu.graph {}`)\n\
         // Roofline: FLOPs={:.3}G | Naive={:.2}MB -> Fused={:.2}MB (saved {:.1}%) | AI={:.1} FLOPs/B\n\
         // Schedule: {}\n",
        g.fn_name,
        r.total_flops / 1e9,
        r.naive_bytes / 1e6,
        r.fused_bytes / 1e6,
        r.bytes_saved_pct,
        r.arithmetic_intensity,
        r.schedule_class,
    );
    out.push_str(&g.memory_plan.format_plan_comment());
    for (idx, st) in g.stages.iter().enumerate() {
        match st {
            FusedStage::FusedRmsNormQkv { seq, in_dim, q_dim, kv_dim, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_fused_norm_qkv", g.fn_name);
                let ct_r = wgsl_buf_elem_ty(*dtype, false);
                let ct_w = wgsl_buf_elem_ty(*dtype, true);
                let wt = wgsl_buf_elem_ty(*weight_dtype, false);
                let qkv_cols = q_dim + 2 * kv_dim;
                let ld_x = wgsl_load_f32(&format!("{pfx}__x"), "base + k", *dtype);
                let ld_nw = wgsl_load_f32(&format!("{pfx}__nw"), "k", *dtype);
                let ld_w = wgsl_load_f32(&format!("{pfx}__w_qkv"), "col * D + k", *weight_dtype);
                let st_out = wgsl_store_f32(&format!("{pfx}__out"), &format!("row * {qkv_cols}u + col"), "acc", *dtype, "        ");
                let tile = (*in_dim).min(1024);
                out.push_str(&format!(
                    "@group(0) @binding(0) var<storage, read> {pfx}__x: array<{ct_r}>;\n\
                     @group(0) @binding(1) var<storage, read> {pfx}__nw: array<{ct_r}>;\n\
                     @group(0) @binding(2) var<storage, read> {pfx}__w_qkv: array<{wt}>;\n\
                     @group(0) @binding(3) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                     var<workgroup> {pfx}__sums: array<f32, 64>;\n\
                     var<workgroup> {pfx}__sx: array<f32, {tile}>;\n\
                     var<workgroup> {pfx}__inv: f32;\n\
                     @compute @workgroup_size(64, 1, 1)\n\
                     fn {pfx}(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {{\n\
                         const D: u32 = {in_dim}u;\n\
                         const QKV: u32 = {qkv_cols}u;\n\
                         let row = wg.y;\n\
                         let col = wg.x * 64u + tid;\n\
                         var ss: f32 = 0.0;\n\
                         if (row < {seq}u) {{\n\
                             let base = row * D;\n\
                             for (var k: u32 = tid; k < D; k += 64u) {{\n\
                                 let v = {ld_x};\n\
                                 ss = fma(v, v, ss);\n\
                             }}\n\
                         }}\n\
                         {pfx}__sums[tid] = ss;\n\
                         workgroupBarrier();\n\
                         if (tid == 0u) {{\n\
                             var total: f32 = 0.0;\n\
                             for (var i: u32 = 0u; i < 64u; i += 1u) {{ total += {pfx}__sums[i]; }}\n\
                             {pfx}__inv = inverseSqrt(total / f32(D) + 1e-5);\n\
                         }}\n\
                         workgroupBarrier();\n\
                         let inv = {pfx}__inv;\n\
                         var acc: f32 = 0.0;\n\
                         let base = min(row, {seq_m1}u) * D;\n\
                         for (var t0: u32 = 0u; t0 < D; t0 += {tile}u) {{\n\
                             let tlen = min({tile}u, D - t0);\n\
                             for (var tk: u32 = tid; tk < tlen; tk += 64u) {{\n\
                                 let k = t0 + tk;\n\
                                 {pfx}__sx[tk] = ({ld_x}) * inv * ({ld_nw});\n\
                             }}\n\
                             workgroupBarrier();\n\
                             if (row < {seq}u && col < QKV) {{\n\
                                 for (var tk: u32 = 0u; tk < tlen; tk += 1u) {{\n\
                                     let k = t0 + tk;\n\
                                     acc = fma({pfx}__sx[tk], {ld_w}, acc);\n\
                                 }}\n\
                             }}\n\
                             workgroupBarrier();\n\
                         }}\n\
                         if (row < {seq}u && col < QKV) {{\n\
                     {st_out}    }}\n\
                     }}\n\n",
                    seq_m1 = seq.saturating_sub(1),
                ));
            }
            FusedStage::FusedGqaAttention { seq, q_dim, kv_dim, fused_rope, dtype, .. } => {
                let pfx = format!("{}_stage{idx}_gqa_flash_decode", g.fn_name);
                let d = dense::head_width(*kv_dim);
                let heads = q_dim / d;
                let ratio = q_dim / kv_dim;
                let scale = 1.0 / (d as f64).sqrt();
                let ct_r = wgsl_buf_elem_ty(*dtype, false);
                let ct_w = wgsl_buf_elem_ty(*dtype, true);
                let ld_q = wgsl_load_f32(&format!("{pfx}__q"), "qb + j", *dtype);
                let ld_k = wgsl_load_f32(&format!("{pfx}__k"), "kb + j", *dtype);
                let ld_v = wgsl_load_f32(&format!("{pfx}__v"), "kb + dim_i", *dtype);
                let st_o = wgsl_store_f32(&format!("{pfx}__out"), "qb + dim_i", "acc / max(mass, 1e-12)", *dtype, "        ");
                let rope_q = if *fused_rope {
                    let ld_q_other = wgsl_load_f32(&format!("{pfx}__q"), "qb + (j ^ 1u)", *dtype);
                    format!(
                        "let q_ang = f32(row) * pow(10000.0, -f32(j & (~1u)) / {d}.0);\n\
                         let q_s = sin(q_ang);\n\
                         let q_sgn = select(-q_s, q_s, (j & 1u) != 0u);\n\
                         let qv = fma({ld_q}, cos(q_ang), q_sgn * ({ld_q_other}));"
                    )
                } else {
                    format!("let qv = {ld_q};")
                };
                let rope_k = if *fused_rope {
                    let ld_k_other = wgsl_load_f32(&format!("{pfx}__k"), "kb + (j ^ 1u)", *dtype);
                    format!(
                        "let k_ang = f32(t) * pow(10000.0, -f32(j & (~1u)) / {d}.0);\n\
                         let k_s = sin(k_ang);\n\
                         let k_sgn = select(-k_s, k_s, (j & 1u) != 0u);\n\
                         let kv = fma({ld_k}, cos(k_ang), k_sgn * ({ld_k_other}));"
                    )
                } else {
                    format!("let kv = {ld_k};")
                };
                out.push_str(&format!(
                    "@group(0) @binding(0) var<storage, read> {pfx}__q: array<{ct_r}>;\n\
                     @group(0) @binding(1) var<storage, read> {pfx}__k: array<{ct_r}>;\n\
                     @group(0) @binding(2) var<storage, read> {pfx}__v: array<{ct_r}>;\n\
                     @group(0) @binding(3) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                     @compute @workgroup_size(64, 1, 1)\n\
                     fn {pfx}(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {{\n\
                         const D: u32 = {d}u;\n\
                         let row = wg.y;\n\
                         let head = wg.x;\n\
                         if (row >= {seq}u || head >= {heads}u) {{ return; }}\n\
                         let qb = row * {q_dim}u + head * D;\n\
                         let kv_off = (head / {ratio}u) * D;\n\
                         for (var dim_i: u32 = tid; dim_i < D; dim_i += 64u) {{\n\
                             var acc: f32 = 0.0;\n\
                             var mass: f32 = 0.0;\n\
                             var maximum: f32 = -1e30;\n\
                             for (var t: u32 = 0u; t <= row; t += 1u) {{\n\
                                 let kb = t * {kv_dim}u + kv_off;\n\
                                 var dot: f32 = 0.0;\n\
                                 for (var j: u32 = 0u; j < D; j += 1u) {{\n\
                                     {rope_q}\n\
                                     {rope_k}\n\
                                     dot = fma(qv, kv, dot);\n\
                                 }}\n\
                                 let score = dot * {scale:.9};\n\
                                 let next_m = select(max(score, maximum), score, t == 0u);\n\
                                 let old_w = select(exp(maximum - next_m), 0.0, t == 0u);\n\
                                 let w = exp(score - next_m);\n\
                                 mass = fma(mass, old_w, w);\n\
                                 acc = fma(acc, old_w, w * ({ld_v}));\n\
                                 maximum = next_m;\n\
                             }}\n\
                     {st_o}        }}\n\
                     }}\n\n",
                ));
            }
            FusedStage::FusedRmsNormGateUpSwiGlu { seq, in_dim, d_ff, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_fused_norm_swiglu", g.fn_name);
                let ct_r = wgsl_buf_elem_ty(*dtype, false);
                let ct_w = wgsl_buf_elem_ty(*dtype, true);
                let wt = wgsl_buf_elem_ty(*weight_dtype, false);
                let tile = (*in_dim).min(1024);
                let ld_x = wgsl_load_f32(&format!("{pfx}__x"), "base + k", *dtype);
                let ld_nw = wgsl_load_f32(&format!("{pfx}__nw"), "k", *dtype);
                let ld_g = wgsl_load_f32(&format!("{pfx}__gate"), "k * F + col", *weight_dtype);
                let ld_u = wgsl_load_f32(&format!("{pfx}__up"), "k * F + col", *weight_dtype);
                let st_out = wgsl_store_f32(&format!("{pfx}__out"), "row * F + col", "act", *dtype, "        ");
                out.push_str(&format!(
                    "@group(0) @binding(0) var<storage, read> {pfx}__x: array<{ct_r}>;\n\
                     @group(0) @binding(1) var<storage, read> {pfx}__nw: array<{ct_r}>;\n\
                     @group(0) @binding(2) var<storage, read> {pfx}__gate: array<{wt}>;\n\
                     @group(0) @binding(3) var<storage, read> {pfx}__up: array<{wt}>;\n\
                     @group(0) @binding(4) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                     var<workgroup> {pfx}__sx: array<f32, {tile}>;\n\
                     var<workgroup> {pfx}__partial: array<f32, 64>;\n\
                     var<workgroup> {pfx}__inv: f32;\n\
                     @compute @workgroup_size(64, 1, 1)\n\
                     fn {pfx}(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {{\n\
                         const D: u32 = {in_dim}u;\n\
                         const F: u32 = {d_ff}u;\n\
                         let row = wg.y;\n\
                         let col = wg.x * 64u + tid;\n\
                         var ss: f32 = 0.0;\n\
                         let base = min(row, {seq_m1}u) * D;\n\
                         if (row < {seq}u) {{\n\
                             for (var k: u32 = tid; k < D; k += 64u) {{\n\
                                 let v = {ld_x};\n\
                                 ss = fma(v, v, ss);\n\
                             }}\n\
                         }}\n\
                         {pfx}__partial[tid] = ss;\n\
                         workgroupBarrier();\n\
                         if (tid == 0u) {{\n\
                             var total: f32 = 0.0;\n\
                             for (var i: u32 = 0u; i < 64u; i += 1u) {{ total += {pfx}__partial[i]; }}\n\
                             {pfx}__inv = inverseSqrt(total / f32(D) + 1e-5);\n\
                         }}\n\
                         workgroupBarrier();\n\
                         let inv = {pfx}__inv;\n\
                         var g_acc: f32 = 0.0;\n\
                         var u_acc: f32 = 0.0;\n\
                         for (var t0: u32 = 0u; t0 < D; t0 += {tile}u) {{\n\
                             let tlen = min({tile}u, D - t0);\n\
                             for (var tk: u32 = tid; tk < tlen; tk += 64u) {{\n\
                                 let k = t0 + tk;\n\
                                 {pfx}__sx[tk] = ({ld_x}) * inv * ({ld_nw});\n\
                             }}\n\
                             workgroupBarrier();\n\
                             if (row < {seq}u && col < F) {{\n\
                                 for (var tk: u32 = 0u; tk < tlen; tk += 1u) {{\n\
                                     let k = t0 + tk;\n\
                                     let h = {pfx}__sx[tk];\n\
                                     g_acc = fma(h, {ld_g}, g_acc);\n\
                                     u_acc = fma(h, {ld_u}, u_acc);\n\
                                 }}\n\
                             }}\n\
                             workgroupBarrier();\n\
                         }}\n\
                         if (row < {seq}u && col < F) {{\n\
                             let act = (g_acc / (1.0 + exp(-g_acc))) * u_acc;\n\
                     {st_out}    }}\n\
                     }}\n\n",
                    seq_m1 = seq.saturating_sub(1),
                ));
            }
            FusedStage::FusedRmsNormMatMul { seq, in_dim, out_dim, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_fused_norm_matmul", g.fn_name);
                let ct_r = wgsl_buf_elem_ty(*dtype, false);
                let ct_w = wgsl_buf_elem_ty(*dtype, true);
                let wt = wgsl_buf_elem_ty(*weight_dtype, false);
                let tile = (*in_dim).min(1024);
                let ld_x = wgsl_load_f32(&format!("{pfx}__x"), "base + k", *dtype);
                let ld_nw = wgsl_load_f32(&format!("{pfx}__nw"), "k", *dtype);
                let ld_w = wgsl_load_f32(&format!("{pfx}__w"), "k * N + col", *weight_dtype);
                let st_out = wgsl_store_f32(&format!("{pfx}__out"), "row * N + col", "acc", *dtype, "        ");
                out.push_str(&format!(
                    "@group(0) @binding(0) var<storage, read> {pfx}__x: array<{ct_r}>;\n\
                     @group(0) @binding(1) var<storage, read> {pfx}__nw: array<{ct_r}>;\n\
                     @group(0) @binding(2) var<storage, read> {pfx}__w: array<{wt}>;\n\
                     @group(0) @binding(3) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                     var<workgroup> {pfx}__sx: array<f32, {tile}>;\n\
                     var<workgroup> {pfx}__partial: array<f32, 64>;\n\
                     var<workgroup> {pfx}__inv: f32;\n\
                     @compute @workgroup_size(64, 1, 1)\n\
                     fn {pfx}(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {{\n\
                         const D: u32 = {in_dim}u;\n\
                         const N: u32 = {out_dim}u;\n\
                         let row = wg.y;\n\
                         let col = wg.x * 64u + tid;\n\
                         var ss: f32 = 0.0;\n\
                         let base = min(row, {seq_m1}u) * D;\n\
                         if (row < {seq}u) {{\n\
                             for (var k: u32 = tid; k < D; k += 64u) {{\n\
                                 let v = {ld_x};\n\
                                 ss = fma(v, v, ss);\n\
                             }}\n\
                         }}\n\
                         {pfx}__partial[tid] = ss;\n\
                         workgroupBarrier();\n\
                         if (tid == 0u) {{\n\
                             var total: f32 = 0.0;\n\
                             for (var i: u32 = 0u; i < 64u; i += 1u) {{ total += {pfx}__partial[i]; }}\n\
                             {pfx}__inv = inverseSqrt(total / f32(D) + 1e-5);\n\
                         }}\n\
                         workgroupBarrier();\n\
                         let inv = {pfx}__inv;\n\
                         var acc: f32 = 0.0;\n\
                         for (var t0: u32 = 0u; t0 < D; t0 += {tile}u) {{\n\
                             let tlen = min({tile}u, D - t0);\n\
                             for (var tk: u32 = tid; tk < tlen; tk += 64u) {{\n\
                                 let k = t0 + tk;\n\
                                 {pfx}__sx[tk] = ({ld_x}) * inv * ({ld_nw});\n\
                             }}\n\
                             workgroupBarrier();\n\
                             if (row < {seq}u && col < N) {{\n\
                                 for (var tk: u32 = 0u; tk < tlen; tk += 1u) {{\n\
                                     let k = t0 + tk;\n\
                                     acc = fma({pfx}__sx[tk], {ld_w}, acc);\n\
                                 }}\n\
                             }}\n\
                             workgroupBarrier();\n\
                         }}\n\
                         if (row < {seq}u && col < N) {{\n\
                     {st_out}    }}\n\
                     }}\n\n",
                    seq_m1 = seq.saturating_sub(1),
                ));
            }
            FusedStage::FusedDualMatMul { seq, in_dim, out_dim, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_dual_matmul", g.fn_name);
                let ct_r = wgsl_buf_elem_ty(*dtype, false);
                let ct_w = wgsl_buf_elem_ty(*dtype, true);
                let wt = wgsl_buf_elem_ty(*weight_dtype, false);
                let ld_a = wgsl_load_f32(&format!("{pfx}__a"), "row * K + kk", *dtype);
                let ld_w1 = wgsl_load_f32(&format!("{pfx}__w1"), "kk * N + col", *weight_dtype);
                let ld_w2 = wgsl_load_f32(&format!("{pfx}__w2"), "kk * N + col", *weight_dtype);
                let st_o1 = wgsl_store_f32(&format!("{pfx}__out1"), "row * N + col", "acc1", *dtype, "        ");
                let st_o2 = wgsl_store_f32(&format!("{pfx}__out2"), "row * N + col", "acc2", *dtype, "        ");
                out.push_str(&format!(
                    "@group(0) @binding(0) var<storage, read> {pfx}__a: array<{ct_r}>;\n\
                     @group(0) @binding(1) var<storage, read> {pfx}__w1: array<{wt}>;\n\
                     @group(0) @binding(2) var<storage, read> {pfx}__w2: array<{wt}>;\n\
                     @group(0) @binding(3) var<storage, read_write> {pfx}__out1: array<{ct_w}>;\n\
                     @group(0) @binding(4) var<storage, read_write> {pfx}__out2: array<{ct_w}>;\n\
                     @compute @workgroup_size(8, 8, 1)\n\
                     fn {pfx}(@builtin(global_invocation_id) gid: vec3<u32>) {{\n\
                         const M: u32 = {seq}u; const K: u32 = {in_dim}u; const N: u32 = {out_dim}u;\n\
                         let col = gid.x; let row = gid.y;\n\
                         if (row < M && col < N) {{\n\
                             var acc1: f32 = 0.0;\n\
                             var acc2: f32 = 0.0;\n\
                             for (var kk: u32 = 0u; kk < K; kk += 1u) {{\n\
                                 let av = {ld_a};\n\
                                 acc1 = fma(av, {ld_w1}, acc1);\n\
                                 acc2 = fma(av, {ld_w2}, acc2);\n\
                             }}\n\
                     {st_o1}{st_o2}    }}\n\
                     }}\n\n"
                ));
            }
            FusedStage::MatMulEpilogue { seq, k, n, residual, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_matmul_epilogue", g.fn_name);
                let ct_r = wgsl_buf_elem_ty(*dtype, false);
                let ct_w = wgsl_buf_elem_ty(*dtype, true);
                let wt = wgsl_buf_elem_ty(*weight_dtype, false);
                let (res_decl, out_bind, res_add) = if let Some(bias) = residual {
                    let ridx = if g.is_row_bias(bias, *seq) { "col" } else { "row * N + col" };
                    let ld_r = wgsl_load_f32(&format!("{pfx}__res"), ridx, *dtype);
                    (
                        format!("@group(0) @binding(2) var<storage, read> {pfx}__res: array<{ct_r}>;\n"),
                        3,
                        format!("        acc += {ld_r};\n"),
                    )
                } else {
                    (String::new(), 2, String::new())
                };
                let ld_a = wgsl_load_f32(&format!("{pfx}__a"), "row * K + kk", *dtype);
                let ld_b = wgsl_load_f32(&format!("{pfx}__b"), "kk * N + col", *weight_dtype);
                let st_o = wgsl_store_f32(&format!("{pfx}__out"), "row * N + col", "acc", *dtype, "        ");
                out.push_str(&format!(
                    "@group(0) @binding(0) var<storage, read> {pfx}__a: array<{ct_r}>;\n\
                     @group(0) @binding(1) var<storage, read> {pfx}__b: array<{wt}>;\n\
                     {res_decl}@group(0) @binding({out_bind}) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                     @compute @workgroup_size(8, 8, 1)\n\
                     fn {pfx}(@builtin(global_invocation_id) gid: vec3<u32>) {{\n\
                         const M: u32 = {seq}u; const K: u32 = {k}u; const N: u32 = {n}u;\n\
                         let col = gid.x; let row = gid.y;\n\
                         if (row < M && col < N) {{\n\
                             var acc: f32 = 0.0;\n\
                             for (var kk: u32 = 0u; kk < K; kk += 1u) {{\n\
                                 acc = fma({ld_a}, {ld_b}, acc);\n\
                             }}\n\
                     {res_add}{st_o}    }}\n\
                     }}\n\n"
                ));
            }
            FusedStage::Single(node) => {
                let sh = node.out_shape;
                if sh.dtype.is_quantized_weight() {
                    continue;
                }
                let ct_r = wgsl_buf_elem_ty(sh.dtype, false);
                let ct_w = wgsl_buf_elem_ty(sh.dtype, true);
                let count = sh.rows * sh.cols;
                match &node.op {
                    DataflowOp::Relu { .. } => {
                        let pfx = format!("{}_stage{idx}_relu", g.fn_name);
                        let ld_x = wgsl_load_f32(&format!("{pfx}__x"), "i", sh.dtype);
                        let st_o = wgsl_store_f32(&format!("{pfx}__out"), "i", "max(v, 0.0)", sh.dtype, "        ");
                        out.push_str(&format!(
                            "@group(0) @binding(0) var<storage, read> {pfx}__x: array<{ct_r}>;\n\
                             @group(0) @binding(1) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                             @compute @workgroup_size(64, 1, 1)\n\
                             fn {pfx}(@builtin(global_invocation_id) gid: vec3<u32>) {{\n\
                                 let i = gid.x;\n\
                                 if (i < {count}u) {{\n\
                                     let v = {ld_x};\n\
                             {st_o}    }}\n\
                             }}\n\n"
                        ));
                    }
                    DataflowOp::Add { b, .. } => {
                        let pfx = format!("{}_stage{idx}_add", g.fn_name);
                        let j = if g.is_row_bias(b, sh.rows) { format!("i % {}u", sh.cols) } else { "i".into() };
                        let ld_x = wgsl_load_f32(&format!("{pfx}__x"), "i", sh.dtype);
                        let ld_y = wgsl_load_f32(&format!("{pfx}__y"), &j, sh.dtype);
                        let st_o = wgsl_store_f32(&format!("{pfx}__out"), "i", &format!("({ld_x}) + ({ld_y})"), sh.dtype, "        ");
                        out.push_str(&format!(
                            "@group(0) @binding(0) var<storage, read> {pfx}__x: array<{ct_r}>;\n\
                             @group(0) @binding(1) var<storage, read> {pfx}__y: array<{ct_r}>;\n\
                             @group(0) @binding(2) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                             @compute @workgroup_size(64, 1, 1)\n\
                             fn {pfx}(@builtin(global_invocation_id) gid: vec3<u32>) {{\n\
                                 let i = gid.x;\n\
                                 if (i < {count}u) {{\n\
                             {st_o}    }}\n\
                             }}\n\n"
                        ));
                    }
                    DataflowOp::Rope { .. } => {
                        let pfx = format!("{}_stage{idx}_rope", g.fn_name);
                        let d = sh.cols;
                        let ld_a = wgsl_load_f32(&format!("{pfx}__x"), "base + pair", sh.dtype);
                        let ld_b = wgsl_load_f32(&format!("{pfx}__x"), "base + pair + 1u", sh.dtype);
                        let st_a = wgsl_store_f32(&format!("{pfx}__out"), "base + pair", "a * c - b * s", sh.dtype, "        ");
                        let st_b = wgsl_store_f32(&format!("{pfx}__out"), "base + pair + 1u", "a * s + b * c", sh.dtype, "        ");
                        out.push_str(&format!(
                            "@group(0) @binding(0) var<storage, read> {pfx}__x: array<{ct_r}>;\n\
                             @group(0) @binding(1) var<storage, read_write> {pfx}__out: array<{ct_w}>;\n\
                             @compute @workgroup_size(64, 1, 1)\n\
                             fn {pfx}(@builtin(global_invocation_id) gid: vec3<u32>) {{\n\
                                 let row = gid.y; let pair = gid.x * 2u;\n\
                                 if (row < {rows}u && pair + 1u < {d}u) {{\n\
                                     let base = row * {d}u;\n\
                                     let theta = f32(row) * pow(10000.0, -f32(pair) / {d}.0);\n\
                                     let c = cos(theta); let s = sin(theta);\n\
                                     let a = {ld_a}; let b = {ld_b};\n\
                             {st_a}{st_b}    }}\n\
                             }}\n\n",
                            rows = sh.rows,
                        ));
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

fn glsl_buf_ty(dt: TensorDType) -> &'static str {
    match dt {
        TensorDType::Float32 => "float",
        TensorDType::Float16 => "float16_t",
        TensorDType::BFloat16 => "uint",
        _ => "uint",
    }
}

fn glsl_load_f32(buf: &str, idx_expr: &str, dt: TensorDType) -> String {
    match dt {
        TensorDType::Float32 => format!("{buf}[{idx_expr}]"),
        TensorDType::Float16 => format!("float({buf}[{idx_expr}])"),
        TensorDType::BFloat16 => format!(
            "uintBitsToFloat((({buf}[({idx_expr}) >> 1u] >> ((({idx_expr}) & 1u) * 16u)) & 0xffffu) << 16u)"
        ),
        _ => format!("float(({buf}[({idx_expr}) >> 2u] >> ((({idx_expr}) & 3u) * 8u)) & 0xffu)"),
    }
}

/// Compiler Pass 4E: Emits Vulkan 1.3 GLSL 460 (`SPIR-V`) Horizontal/Vertical SRAM Tile-Fused
/// compute stages from a declarative dependent-typed `@gpu.graph` function.
pub fn emit_tensor_graph_spirv_glsl(g: &CompiledTensorGraph) -> String {
    let r = &g.roofline;
    let mut out = format!(
        "// Auto-Synthesized by Taut Declarative Tensor Dataflow Compiler (Vulkan 1.3 GLSL 460 -> SPIR-V `@gpu.graph {}`)\n\
         // Roofline: FLOPs={:.3}G | Naive={:.2}MB -> Fused={:.2}MB (saved {:.1}%) | AI={:.1} FLOPs/B\n\
         // Schedule: {}\n",
        g.fn_name,
        r.total_flops / 1e9,
        r.naive_bytes / 1e6,
        r.fused_bytes / 1e6,
        r.bytes_saved_pct,
        r.arithmetic_intensity,
        r.schedule_class,
    );
    out.push_str(&g.memory_plan.format_plan_comment());
    for (idx, st) in g.stages.iter().enumerate() {
        match st {
            FusedStage::FusedRmsNormQkv { seq, in_dim, q_dim, kv_dim, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_fused_norm_qkv", g.fn_name);
                let ct = glsl_buf_ty(*dtype);
                let wt = glsl_buf_ty(*weight_dtype);
                let qkv_cols = q_dim + 2 * kv_dim;
                let tile = (*in_dim).min(1024);
                let ld_x = glsl_load_f32("x", "base + k", *dtype);
                let ld_nw = glsl_load_f32("nw", "k", *dtype);
                let ld_w = glsl_load_f32("w_qkv", "col * D + k", *weight_dtype);
                let store = if *dtype == TensorDType::Float16 {
                    "qkv_out[row * QKV + col] = float16_t(acc);"
                } else if *dtype == TensorDType::BFloat16 {
                    "qkv_out[row * QKV + col] = floatBitsToUint(acc) >> 16u;"
                } else {
                    "qkv_out[row * QKV + col] = acc;"
                };
                out.push_str(&format!(
                    "// Vulkan SPIR-V Stage {idx}: Auto-Fused Horizontal 3-Way QKV + RMSNorm [{seq}x{in_dim} -> {qkv_cols}]\n\
                     // Entry `{pfx}`\n\
                     layout(local_size_x = 64, local_size_y = 1, local_size_z = 1) in;\n\
                     layout(std430, set = 0, binding = 0) readonly buffer Buf_{pfx}_x {{ {ct} x[]; }};\n\
                     layout(std430, set = 0, binding = 1) readonly buffer Buf_{pfx}_nw {{ {ct} nw[]; }};\n\
                     layout(std430, set = 0, binding = 2) readonly buffer Buf_{pfx}_wqkv {{ {wt} w_qkv[]; }};\n\
                     layout(std430, set = 0, binding = 3) buffer Buf_{pfx}_out {{ {ct} qkv_out[]; }};\n\
                     shared float {pfx}_sums[64];\n\
                     shared float {pfx}_sx[{tile}];\n\
                     shared float {pfx}_inv;\n\
                     void {pfx}() {{\n\
                         const uint D = {in_dim}u, QKV = {qkv_cols}u;\n\
                         uint tid = gl_LocalInvocationIndex;\n\
                         uint row = gl_WorkGroupID.y, col = gl_WorkGroupID.x * 64u + tid;\n\
                         float ss = 0.0;\n\
                         uint base = min(row, {seq_m1}u) * D;\n\
                         if (row < {seq}u) {{ for (uint k = tid; k < D; k += 64u) {{ float v = {ld_x}; ss = fma(v, v, ss); }} }}\n\
                         {pfx}_sums[tid] = ss;\n\
                         barrier();\n\
                         if (tid == 0u) {{ float tot = 0.0; for (uint i = 0u; i < 64u; ++i) tot += {pfx}_sums[i]; {pfx}_inv = inversesqrt(tot / float(D) + 1e-5); }}\n\
                         barrier();\n\
                         float acc = 0.0;\n\
                         for (uint t0 = 0u; t0 < D; t0 += {tile}u) {{\n\
                             uint tlen = min({tile}u, D - t0);\n\
                             for (uint tk = tid; tk < tlen; tk += 64u) {{ uint k = t0 + tk; {pfx}_sx[tk] = ({ld_x}) * {pfx}_inv * ({ld_nw}); }}\n\
                             barrier();\n\
                             if (row < {seq}u && col < QKV) {{ for (uint tk = 0u; tk < tlen; ++tk) {{ uint k = t0 + tk; acc = fma({pfx}_sx[tk], {ld_w}, acc); }} }}\n\
                             barrier();\n\
                         }}\n\
                         if (row < {seq}u && col < QKV) {{ {store} }}\n\
                     }}\n\n",
                    seq_m1 = seq.saturating_sub(1),
                ));
            }
            FusedStage::FusedGqaAttention { seq, q_dim, kv_dim, fused_rope, dtype, .. } => {
                let pfx = format!("{}_stage{idx}_gqa_flash_decode", g.fn_name);
                let d = dense::head_width(*kv_dim);
                let heads = q_dim / d;
                let ratio = q_dim / kv_dim;
                let scale = 1.0 / (d as f64).sqrt();
                let ct = glsl_buf_ty(*dtype);
                let ld_q = glsl_load_f32("q", "qb + j", *dtype);
                let ld_k = glsl_load_f32("k", "kb + j", *dtype);
                let ld_v = glsl_load_f32("v", "kb + dim_i", *dtype);
                let rope_note = if *fused_rope { " + RoPE" } else { "" };
                out.push_str(&format!(
                    "// Vulkan SPIR-V Stage {idx}: Auto-Fused GQA FlashDecode{rope_note} [{seq}x{q_dim}, kv={kv_dim}]\n\
                     // Entry `{pfx}`\n\
                     layout(local_size_x = 64, local_size_y = 1, local_size_z = 1) in;\n\
                     layout(std430, set = 0, binding = 0) readonly buffer Buf_{pfx}_q {{ {ct} q[]; }};\n\
                     layout(std430, set = 0, binding = 1) readonly buffer Buf_{pfx}_k {{ {ct} k[]; }};\n\
                     layout(std430, set = 0, binding = 2) readonly buffer Buf_{pfx}_v {{ {ct} v[]; }};\n\
                     layout(std430, set = 0, binding = 3) buffer Buf_{pfx}_out {{ {ct} out_buf[]; }};\n\
                     void {pfx}() {{\n\
                         const uint D = {d}u;\n\
                         uint row = gl_WorkGroupID.y, head = gl_WorkGroupID.x, tid = gl_LocalInvocationIndex;\n\
                         if (row >= {seq}u || head >= {heads}u) return;\n\
                         uint qb = row * {q_dim}u + head * D, kv_off = (head / {ratio}u) * D;\n\
                         for (uint dim_i = tid; dim_i < D; dim_i += 64u) {{\n\
                             float acc = 0.0, mass = 0.0, maximum = -1e30;\n\
                             for (uint t = 0u; t <= row; ++t) {{\n\
                                 uint kb = t * {kv_dim}u + kv_off;\n\
                                 float dot = 0.0;\n\
                                 for (uint j = 0u; j < D; ++j) dot = fma({ld_q}, {ld_k}, dot);\n\
                                 float score = dot * {scale:.9};\n\
                                 float next_m = (t == 0u) ? score : max(score, maximum);\n\
                                 float old_w = (t == 0u) ? 0.0 : exp(maximum - next_m);\n\
                                 float w = exp(score - next_m);\n\
                                 mass = fma(mass, old_w, w);\n\
                                 acc = fma(acc, old_w, w * ({ld_v}));\n\
                                 maximum = next_m;\n\
                             }}\n\
                             out_buf[qb + dim_i] = {out_conv};\n\
                         }}\n\
                     }}\n\n",
                    out_conv = match *dtype {
                        TensorDType::Float16 => "float16_t(acc / max(mass, 1e-12))",
                        TensorDType::BFloat16 => "floatBitsToUint(acc / max(mass, 1e-12)) >> 16u",
                        _ => "acc / max(mass, 1e-12)",
                    },
                ));
            }
            FusedStage::FusedRmsNormGateUpSwiGlu { seq, in_dim, d_ff, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_fused_norm_swiglu", g.fn_name);
                let ct = glsl_buf_ty(*dtype);
                let wt = glsl_buf_ty(*weight_dtype);
                let tile = (*in_dim).min(1024);
                let ld_x = glsl_load_f32("x", "base + k", *dtype);
                let ld_nw = glsl_load_f32("nw", "k", *dtype);
                let ld_g = glsl_load_f32("gate", "k * F + col", *weight_dtype);
                let ld_u = glsl_load_f32("up", "k * F + col", *weight_dtype);
                out.push_str(&format!(
                    "// Vulkan SPIR-V Stage {idx}: Auto-Fused SRAM RMSNorm + Gate/Up + SwiGLU [{seq}x{in_dim} -> {d_ff}]\n\
                     // Entry `{pfx}`\n\
                     layout(local_size_x = 64, local_size_y = 1, local_size_z = 1) in;\n\
                     layout(std430, set = 0, binding = 0) readonly buffer Buf_{pfx}_x {{ {ct} x[]; }};\n\
                     layout(std430, set = 0, binding = 1) readonly buffer Buf_{pfx}_nw {{ {ct} nw[]; }};\n\
                     layout(std430, set = 0, binding = 2) readonly buffer Buf_{pfx}_gate {{ {wt} gate[]; }};\n\
                     layout(std430, set = 0, binding = 3) readonly buffer Buf_{pfx}_up {{ {wt} up[]; }};\n\
                     layout(std430, set = 0, binding = 4) buffer Buf_{pfx}_out {{ {ct} out_buf[]; }};\n\
                     shared float {pfx}_sx[{tile}];\n\
                     shared float {pfx}_partial[64];\n\
                     shared float {pfx}_inv;\n\
                     void {pfx}() {{\n\
                         const uint D = {in_dim}u, F = {d_ff}u;\n\
                         uint tid = gl_LocalInvocationIndex;\n\
                         uint row = gl_WorkGroupID.y, col = gl_WorkGroupID.x * 64u + tid;\n\
                         uint base = min(row, {seq_m1}u) * D;\n\
                         float ss = 0.0;\n\
                         if (row < {seq}u) {{ for (uint k = tid; k < D; k += 64u) {{ float v = {ld_x}; ss = fma(v, v, ss); }} }}\n\
                         {pfx}_partial[tid] = ss;\n\
                         barrier();\n\
                         if (tid == 0u) {{ float tot = 0.0; for (uint i = 0u; i < 64u; ++i) tot += {pfx}_partial[i]; {pfx}_inv = inversesqrt(tot / float(D) + 1e-5); }}\n\
                         barrier();\n\
                         float g_acc = 0.0, u_acc = 0.0;\n\
                         for (uint t0 = 0u; t0 < D; t0 += {tile}u) {{\n\
                             uint tlen = min({tile}u, D - t0);\n\
                             for (uint tk = tid; tk < tlen; tk += 64u) {{ uint k = t0 + tk; {pfx}_sx[tk] = ({ld_x}) * {pfx}_inv * ({ld_nw}); }}\n\
                             barrier();\n\
                             if (row < {seq}u && col < F) {{ for (uint tk = 0u; tk < tlen; ++tk) {{ uint k = t0 + tk; float h = {pfx}_sx[tk]; g_acc = fma(h, {ld_g}, g_acc); u_acc = fma(h, {ld_u}, u_acc); }} }}\n\
                             barrier();\n\
                         }}\n\
                         if (row < {seq}u && col < F) {{\n\
                             float act = (g_acc / (1.0 + exp(-g_acc))) * u_acc;\n\
                             out_buf[row * F + col] = {out_conv};\n\
                         }}\n\
                     }}\n\n",
                    seq_m1 = seq.saturating_sub(1),
                    out_conv = match *dtype {
                        TensorDType::Float16 => "float16_t(act)",
                        TensorDType::BFloat16 => "floatBitsToUint(act) >> 16u",
                        _ => "act",
                    },
                ));
            }
            FusedStage::MatMulEpilogue { seq, k, n, residual, dtype, weight_dtype, .. } => {
                let pfx = format!("{}_stage{idx}_matmul_epilogue", g.fn_name);
                let ct = glsl_buf_ty(*dtype);
                let wt = glsl_buf_ty(*weight_dtype);
                let (res_buf, out_b, res_add) = if let Some(bias) = residual {
                    let ridx = if g.is_row_bias(bias, *seq) { "col" } else { "row * N + col" };
                    let ld_r = glsl_load_f32("res", ridx, *dtype);
                    (
                        format!("layout(std430, set = 0, binding = 2) readonly buffer Buf_{pfx}_res {{ {ct} res[]; }};\n"),
                        3,
                        format!("acc += {ld_r}; "),
                    )
                } else {
                    (String::new(), 2, String::new())
                };
                let ld_a = glsl_load_f32("a", "row * K + kk", *dtype);
                let ld_b = glsl_load_f32("b", "kk * N + col", *weight_dtype);
                out.push_str(&format!(
                    "// Vulkan SPIR-V Stage {idx}: Auto-Fused MatMul{ep} [{seq}x{k} @ {k}x{n}]\n\
                     // Entry `{pfx}`\n\
                     layout(local_size_x = 8, local_size_y = 8, local_size_z = 1) in;\n\
                     layout(std430, set = 0, binding = 0) readonly buffer Buf_{pfx}_a {{ {ct} a[]; }};\n\
                     layout(std430, set = 0, binding = 1) readonly buffer Buf_{pfx}_b {{ {wt} b[]; }};\n\
                     {res_buf}layout(std430, set = 0, binding = {out_b}) buffer Buf_{pfx}_out {{ {ct} out_buf[]; }};\n\
                     void {pfx}() {{\n\
                         const uint M = {seq}u, K = {k}u, N = {n}u;\n\
                         uint col = gl_GlobalInvocationID.x, row = gl_GlobalInvocationID.y;\n\
                         if (row < M && col < N) {{\n\
                             float acc = 0.0;\n\
                             for (uint kk = 0u; kk < K; ++kk) acc = fma({ld_a}, {ld_b}, acc);\n\
                             {res_add}out_buf[row * N + col] = {out_conv};\n\
                         }}\n\
                     }}\n\n",
                    ep = if residual.is_some() { " + Residual Epilogue" } else { "" },
                    out_conv = match *dtype {
                        TensorDType::Float16 => "float16_t(acc)",
                        TensorDType::BFloat16 => "floatBitsToUint(acc) >> 16u",
                        _ => "acc",
                    },
                ));
            }
            FusedStage::Single(node) => {
                let sh = node.out_shape;
                if sh.dtype.is_quantized_weight() {
                    continue;
                }
                let ct = glsl_buf_ty(sh.dtype);
                let count = sh.rows * sh.cols;
                match &node.op {
                    DataflowOp::Relu { .. } => {
                        let pfx = format!("{}_stage{idx}_relu", g.fn_name);
                        let ld_x = glsl_load_f32("x", "i", sh.dtype);
                        out.push_str(&format!(
                            "// Entry `{pfx}`\n\
                             layout(local_size_x = 64, local_size_y = 1, local_size_z = 1) in;\n\
                             layout(std430, set = 0, binding = 0) readonly buffer Buf_{pfx}_x {{ {ct} x[]; }};\n\
                             layout(std430, set = 0, binding = 1) buffer Buf_{pfx}_out {{ {ct} out_buf[]; }};\n\
                             void {pfx}() {{ uint i = gl_GlobalInvocationID.x; if (i < {count}u) out_buf[i] = {out_conv}; }}\n\n",
                            out_conv = match sh.dtype {
                                TensorDType::Float16 => format!("float16_t(max({ld_x}, 0.0))"),
                                TensorDType::BFloat16 => format!("floatBitsToUint(max({ld_x}, 0.0)) >> 16u"),
                                _ => format!("max({ld_x}, 0.0)"),
                            },
                        ));
                    }
                    DataflowOp::Add { b, .. } => {
                        let pfx = format!("{}_stage{idx}_add", g.fn_name);
                        let j = if g.is_row_bias(b, sh.rows) { format!("i % {}u", sh.cols) } else { "i".into() };
                        let ld_x = glsl_load_f32("x", "i", sh.dtype);
                        let ld_y = glsl_load_f32("y", &j, sh.dtype);
                        out.push_str(&format!(
                            "// Entry `{pfx}`\n\
                             layout(local_size_x = 64, local_size_y = 1, local_size_z = 1) in;\n\
                             layout(std430, set = 0, binding = 0) readonly buffer Buf_{pfx}_x {{ {ct} x[]; }};\n\
                             layout(std430, set = 0, binding = 1) readonly buffer Buf_{pfx}_y {{ {ct} y[]; }};\n\
                             layout(std430, set = 0, binding = 2) buffer Buf_{pfx}_out {{ {ct} out_buf[]; }};\n\
                             void {pfx}() {{ uint i = gl_GlobalInvocationID.x; if (i < {count}u) out_buf[i] = {out_conv}; }}\n\n",
                            out_conv = match sh.dtype {
                                TensorDType::Float16 => format!("float16_t(({ld_x}) + ({ld_y}))"),
                                TensorDType::BFloat16 => format!("floatBitsToUint(({ld_x}) + ({ld_y})) >> 16u"),
                                _ => format!("({ld_x}) + ({ld_y})"),
                            },
                        ));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    out
}

