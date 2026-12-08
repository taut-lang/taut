use super::*;

pub(super) fn push_epilogue_arg_names(ep: &[EpilogueOp], args: &mut Vec<String>) {
    for e in ep {
        match e {
            EpilogueOp::AddTensor { src, .. }
            | EpilogueOp::SubTensor { src }
            | EpilogueOp::MulTensor { src }
            | EpilogueOp::SiluBwd { saved_x: src }
            | EpilogueOp::GeluBwd { saved_x: src }
            | EpilogueOp::ReluBwd { saved_x: src } => args.push(src.clone()),
            _ => {}
        }
    }
}

pub(super) fn build_contraction_args(
    a: &str,
    b: &str,
    dual_b: Option<&str>,
    ep: &[EpilogueOp],
    out: &str,
    extra_opt: Option<&str>,
) -> Vec<String> {
    let mut args = vec![a.to_string(), b.to_string()];
    if let Some(db) = dual_b { args.push(db.to_string()); }
    if let Some(ex) = extra_opt { args.push(ex.to_string()); }
    push_epilogue_arg_names(ep, &mut args);
    args.push(out.to_string());
    args
}

pub(super) fn build_contraction_args_gemv(
    a: &str,
    b: &str,
    nw: Option<&str>,
    dual_b: Option<&str>,
    ep: &[EpilogueOp],
    out: &str,
) -> Vec<String> {
    let mut args = vec![a.to_string(), b.to_string()];
    if let Some(w) = nw { args.push(w.to_string()); }
    if let Some(db) = dual_b { args.push(db.to_string()); }
    push_epilogue_arg_names(ep, &mut args);
    args.push(out.to_string());
    args
}

pub(super) fn emit_epilogue_params_and_code(
    ep: &[EpilogueOp],
    mt: &str,
    start_buf_idx: usize,
    row_expr: &str,
    col_expr: &str,
    n_cols: usize,
    val_var: &str,
) -> (String, String, usize) {
    let mut params = String::new();
    let mut code = String::new();
    let mut bi = start_buf_idx;
    for (ei, e) in ep.iter().enumerate() {
        match e {
            EpilogueOp::AddTensor { broadcast_row, .. } => {
                params.push_str(&format!(", device const {mt}* ep_{ei} [[buffer({bi})]]"));
                if *broadcast_row {
                    code.push_str(&format!("{val_var} += (float)ep_{ei}[{col_expr}]; "));
                } else {
                    code.push_str(&format!("{val_var} += (float)ep_{ei}[({row_expr}) * {n_cols}u + ({col_expr})]; "));
                }
                bi += 1;
            }
            EpilogueOp::SubTensor { .. } => {
                params.push_str(&format!(", device const {mt}* ep_{ei} [[buffer({bi})]]"));
                code.push_str(&format!("{val_var} -= (float)ep_{ei}[({row_expr}) * {n_cols}u + ({col_expr})]; "));
                bi += 1;
            }
            EpilogueOp::MulTensor { .. } => {
                params.push_str(&format!(", device const {mt}* ep_{ei} [[buffer({bi})]]"));
                code.push_str(&format!("{val_var} *= (float)ep_{ei}[({row_expr}) * {n_cols}u + ({col_expr})]; "));
                bi += 1;
            }
            EpilogueOp::Silu => {
                code.push_str(&format!("{val_var} = {val_var} / (1.0f + exp(-{val_var})); "));
            }
            EpilogueOp::Gelu => {
                code.push_str(&format!(
                    "{{ float _g = {val_var}; {val_var} = 0.5f * _g * (1.0f + tanh(0.7978845608f * (_g + 0.044715f * _g * _g * _g))); }} "
                ));
            }
            EpilogueOp::Relu => {
                code.push_str(&format!("{val_var} = max({val_var}, 0.0f); "));
            }
            EpilogueOp::SiluBwd { .. } => {
                params.push_str(&format!(", device const {mt}* ep_{ei} [[buffer({bi})]]"));
                code.push_str(&format!(
                    "{{ float _x = (float)ep_{ei}[({row_expr}) * {n_cols}u + ({col_expr})]; float _s = 1.0f / (1.0f + exp(-_x)); {val_var} *= _s * (1.0f + _x * (1.0f - _s)); }} "
                ));
                bi += 1;
            }
            EpilogueOp::GeluBwd { .. } => {
                params.push_str(&format!(", device const {mt}* ep_{ei} [[buffer({bi})]]"));
                code.push_str(&format!(
                    "{{ float _x = (float)ep_{ei}[({row_expr}) * {n_cols}u + ({col_expr})]; float _k = 0.7978845608f * (_x + 0.044715f * _x * _x * _x); float _t = tanh(_k); float _dk = 0.7978845608f * (1.0f + 0.134145f * _x * _x); {val_var} *= 0.5f * (1.0f + _t) + 0.5f * _x * (1.0f - _t * _t) * _dk; }} "
                ));
                bi += 1;
            }
            EpilogueOp::ReluBwd { .. } => {
                params.push_str(&format!(", device const {mt}* ep_{ei} [[buffer({bi})]]"));
                code.push_str(&format!(
                    "{{ float _x = (float)ep_{ei}[({row_expr}) * {n_cols}u + ({col_expr})]; {val_var} = (_x > 0.0f) ? {val_var} : 0.0f; }} "
                ));
                bi += 1;
            }
            EpilogueOp::Scale(s) => {
                code.push_str(&format!("{val_var} *= as_type<float>(0x{:08x}u); ", s.to_bits()));
            }
        }
    }
    (params, code, bi)
}

/// 1. Baseline naive scalar MatMul (`tile_mma = false`) — exact reference baseline!
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_contraction_scalar(
    msl: &mut String,
    kname: &str,
    m: usize,
    k: usize,
    n: usize,
    trans_a: bool,
    trans_b: bool,
    act_dt: IrDType,
    _w_dt: IrDType,
    w_layout: LayoutTag,
    has_dual: bool,
    dual_swiglu: bool,
    ep: &[EpilogueOp],
) {
    let mt = act_dt.msl_ty();
    let mut bi = 2usize;
    let dual_param = if has_dual {
        let s = format!(", device const {mt}* b2 [[buffer({bi})]]");
        bi += 1;
        s
    } else {
        String::new()
    };
    let (ep_params, ep_code, out_bi) = emit_epilogue_params_and_code(ep, mt, bi, "row", "col", n, "acc");
    let load_a = if trans_a {
        format!("(float)a[kk * {m}u + row]")
    } else {
        format!("(float)a[row * {k}u + kk]")
    };
    let b_nk = trans_b ^ (w_layout == LayoutTag::ColMajorNK);
    let load_b = if b_nk {
        format!("(float)b[col * {k}u + kk]")
    } else {
        format!("(float)b[kk * {n}u + col]")
    };
    let dual_acc_decl = if has_dual { "float acc2 = 0.0f;\n" } else { "" };
    let dual_fma = if has_dual {
        let lb2 = if b_nk {
            format!("(float)b2[col * {k}u + kk]")
        } else {
            format!("(float)b2[kk * {n}u + col]")
        };
        format!("acc2 = fma(av, {lb2}, acc2); ")
    } else {
        String::new()
    };
    let dual_fin = if has_dual && dual_swiglu {
        "acc = (acc / (1.0f + exp(-acc))) * acc2; "
    } else {
        ""
    };
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]]{dual_param}{ep_params},\n\
         \tdevice {mt}* out [[buffer({out_bi})]],\n\
         \tuint2 gid [[thread_position_in_grid]]\n\
         ) {{\n\
         \tuint row = gid.y, col = gid.x;\n\
         \tif (row >= {m}u || col >= {n}u) return;\n\
         \tfloat acc = 0.0f; {dual_acc_decl}\
         \tfor (uint kk = 0; kk < {k}u; kk++) {{\n\
         \t\tfloat av = {load_a};\n\
         \t\tacc = fma(av, {load_b}, acc); {dual_fma}\n\
         \t}}\n\
         \t{dual_fin}{ep_code}\n\
         \tout[row * {n}u + col] = ({mt})acc;\n\
         }}\n\n"
    ));
}

/// 2. Compute-Bound Hardware AMX `simdgroup_half8x8` Tiled MMA GEMM (`BM=32/64, BN=32/64, BK=32`)!
/// Supports: NN/NT/TN/TT, 128-bit `uint4` Coalesced Loads + Hardware `transpose_matrix=true` (`layout_prop`),
/// Register-Prefetched Software Pipeline (`warp_spec`), 8-SG Zero-Spill Register Allocation, Split-K (`stream_k`),
/// Dual SwiGLU, and Arbitrary In-Register Epilogue!
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_amx_gemm(
    msl: &mut String,
    kname: &str,
    m: usize,
    k: usize,
    n: usize,
    trans_a: bool,
    trans_b: bool,
    act_dt: IrDType,
    w_layout: LayoutTag,
    has_dual: bool,
    dual_swiglu: bool,
    ep: &[EpilogueOp],
    sc: TileSchedule,
) {
    let mt = act_dt.msl_ty();
    let out_mt = if sc.split_k > 1 { "float" } else { mt };
    let bm = sc.bm;
    let bn = sc.bn;
    let bk = sc.bk;
    let n_sgs = sc.num_sgs; // 4 (2x2) or 8 (4x2 or 2x4)
    let threads = n_sgs * 32;
    let (sg_rows, sg_cols, sg_r_expr, sg_c_expr) = if n_sgs == 8 && bn > bm {
        (2usize, 4usize, "(sg >> 2)", "(sg & 3u)")
    } else if n_sgs == 8 {
        (4usize, 2usize, "(sg >> 1)", "(sg & 1u)")
    } else {
        (2usize, 2usize, "(sg >> 1)", "(sg & 1u)")
    };
    let sg_m = bm / sg_rows;
    let sg_n = bn / sg_cols;
    let tm = (sg_m / 8).max(1);
    let tn = (sg_n / 8).max(1);

    let pad = sc.swizzle_pad;
    // Exact XOR law for shared weights (Forward `trans_b=false` + Backward `trans_b=true` on same repacked buffer!):
    // If B was physically repacked to `ColMajorNK` (`[C, R]`), then Backward `B^T` (`trans_b=true`) reads it row-major!
    let b_is_nk = trans_b ^ (w_layout == LayoutTag::ColMajorNK);
    // When A is transposed (`A^T @ B`, i.e. ALL weight-gradient MatMuls `dW = A^T @ dOut` in Reverse-Mode AD!),
    // store `sA` as `[BK][BM + pad]` for ZERO-SCATTER 128-bit `uint4` coalesced loads + hardware `transpose=true`!
    let sa_transposed_smem = trans_a;
    // When B is NK (`[N, K]`), store `sB` as `[BN][BK + pad]` for ZERO-SCATTER 128-bit `uint4` copy
    // + zero-cost hardware `simdgroup_load(..., transpose_matrix = true)`!
    let sb_transposed_smem = b_is_nk;
    let sa_stride = if sa_transposed_smem { bm + pad } else { bk + pad };
    let sa_rows = if sa_transposed_smem { bk } else { bm };
    let sb_stride = if sb_transposed_smem { bk + pad } else { bn + pad };
    let sb_rows = if sb_transposed_smem { bn } else { bk };

    let mut bi = 2usize;
    let dual_param = if has_dual {
        let s = format!(", device const {mt}* b2 [[buffer({bi})]]");
        bi += 1;
        s
    } else {
        String::new()
    };
    let (ep_params, ep_code, out_bi) = emit_epilogue_params_and_code(ep, mt, bi, "gr", "gc", n, "val");

    let fast_a_u4 = !sa_transposed_smem && act_dt == IrDType::F16 && k % 8 == 0 && bk % 8 == 0 && sa_stride % 8 == 0 && m % bm == 0;
    let fast_a_t_u4 = sa_transposed_smem && act_dt == IrDType::F16 && m % 8 == 0 && bm % 8 == 0 && sa_stride % 8 == 0 && k % bk == 0;
    let fast_b_nk_u4 = sb_transposed_smem && act_dt == IrDType::F16 && k % 8 == 0 && bk % 8 == 0 && sb_stride % 8 == 0 && n % bn == 0;
    let fast_b_rm_u4 = !sb_transposed_smem && act_dt == IrDType::F16 && n % 8 == 0 && bn % 8 == 0 && sb_stride % 8 == 0 && k % bk == 0;

    let emit_load_a = |buf_expr: &str, k_expr: &str| -> String {
        if fast_a_u4 {
            let n_u4 = (bm * bk) / 8;
            let k8 = bk / 8;
            format!(
                "for (uint idx = lid; idx < {n_u4}u; idx += {threads}u) {{\n\
                 \tuint r = idx / {k8}u, c8 = (idx % {k8}u) * 8u;\n\
                 \t*(threadgroup uint4*)(&sA[{buf_expr}][r * {sa_stride}u + c8]) = *(device const uint4*)(&a[(m0 + r) * {k}u + ({k_expr}) + c8]);\n\
                 }}\n"
            )
        } else if fast_a_t_u4 {
            // ZERO-SCATTER 128-bit `uint4` contiguous copy from A[K, M] into sA[BK][BM + pad] for `A^T @ B`!
            let n_u4 = (bk * bm) / 8;
            let m8 = bm / 8;
            format!(
                "for (uint idx = lid; idx < {n_u4}u; idx += {threads}u) {{\n\
                 \tuint ck = idx / {m8}u, cm8 = (idx % {m8}u) * 8u;\n\
                 \t*(threadgroup uint4*)(&sA[{buf_expr}][ck * {sa_stride}u + cm8]) = *(device const uint4*)(&a[(({k_expr}) + ck) * {m}u + m0 + cm8]);\n\
                 }}\n"
            )
        } else if sa_transposed_smem && act_dt == IrDType::F16 && m % 4 == 0 && bm % 4 == 0 {
            let n_vec = (bk * bm) / 4;
            let m4 = bm / 4;
            format!(
                "for (uint idx = lid; idx < {n_vec}u; idx += {threads}u) {{\n\
                 \tuint ck = idx / {m4}u, cm4 = (idx % {m4}u) * 4u;\n\
                 \tuint gk = ({k_expr}) + ck, gr = m0 + cm4;\n\
                 \t*(threadgroup half4*)(&sA[{buf_expr}][ck * {sa_stride}u + cm4]) = (gk < {k}u && gr + 3u < {m}u) ? *(device const half4*)(&a[gk * {m}u + gr]) : half4(0.0h);\n\
                 }}\n"
            )
        } else if !sa_transposed_smem && act_dt == IrDType::F16 && k % 4 == 0 && bk % 4 == 0 {
            let n_vec = (bm * bk) / 4;
            let k4 = bk / 4;
            format!(
                "for (uint idx = lid; idx < {n_vec}u; idx += {threads}u) {{\n\
                 \tuint r = idx / {k4}u, c4 = (idx % {k4}u) * 4u;\n\
                 \tuint gr = m0 + r, gk = ({k_expr}) + c4;\n\
                 \t*(threadgroup half4*)(&sA[{buf_expr}][r * {sa_stride}u + c4]) = (gr < {m}u && gk + 3u < {k}u) ? *(device const half4*)(&a[gr * {k}u + gk]) : half4(0.0h);\n\
                 }}\n"
            )
        } else if sa_transposed_smem {
            let n_el = bk * bm;
            format!(
                "for (uint idx = lid; idx < {n_el}u; idx += {threads}u) {{\n\
                 \tuint ck = idx / {bm}u, cm = idx % {bm}u;\n\
                 \tuint gk = ({k_expr}) + ck, gr = m0 + cm;\n\
                 \tsA[{buf_expr}][ck * {sa_stride}u + cm] = (gk < {k}u && gr < {m}u) ? (half)a[gk * {m}u + gr] : half(0.0h);\n\
                 }}\n"
            )
        } else {
            let n_el = bm * bk;
            format!(
                "for (uint idx = lid; idx < {n_el}u; idx += {threads}u) {{\n\
                 \tuint r = idx / {bk}u, c = idx % {bk}u;\n\
                 \tuint gr = m0 + r, gk = ({k_expr}) + c;\n\
                 \tsA[{buf_expr}][r * {sa_stride}u + c] = (gr < {m}u && gk < {k}u) ? (half)a[gr * {k}u + gk] : half(0.0h);\n\
                 }}\n"
            )
        }
    };

    let emit_load_b = |b_ptr: &str, sb_arr: &str, buf_expr: &str, k_expr: &str| -> String {
        if fast_b_nk_u4 {
            // ZERO-SCATTER 128-bit `uint4` contiguous copy from B_NK[N, K] into sB[BN][BK + pad]!
            let n_u4 = (bn * bk) / 8;
            let k8 = bk / 8;
            format!(
                "for (uint idx = lid; idx < {n_u4}u; idx += {threads}u) {{\n\
                 \tuint cn = idx / {k8}u, ck8 = (idx % {k8}u) * 8u;\n\
                 \t*(threadgroup uint4*)(&{sb_arr}[{buf_expr}][cn * {sb_stride}u + ck8]) = *(device const uint4*)(&{b_ptr}[(n0 + cn) * {k}u + ({k_expr}) + ck8]);\n\
                 }}\n"
            )
        } else if sb_transposed_smem && act_dt == IrDType::F16 && k % 4 == 0 && bk % 4 == 0 {
            let n_vec = (bn * bk) / 4;
            let k4 = bk / 4;
            format!(
                "for (uint idx = lid; idx < {n_vec}u; idx += {threads}u) {{\n\
                 \tuint cn = idx / {k4}u, ck4 = (idx % {k4}u) * 4u;\n\
                 \tuint gn = n0 + cn, gk = ({k_expr}) + ck4;\n\
                 \t*(threadgroup half4*)(&{sb_arr}[{buf_expr}][cn * {sb_stride}u + ck4]) = (gn < {n}u && gk + 3u < {k}u) ? *(device const half4*)(&{b_ptr}[gn * {k}u + gk]) : half4(0.0h);\n\
                 }}\n"
            )
        } else if fast_b_rm_u4 {
            let n_u4 = (bk * bn) / 8;
            let n8 = bn / 8;
            format!(
                "for (uint idx = lid; idx < {n_u4}u; idx += {threads}u) {{\n\
                 \tuint ck = idx / {n8}u, cn8 = (idx % {n8}u) * 8u;\n\
                 \t*(threadgroup uint4*)(&{sb_arr}[{buf_expr}][ck * {sb_stride}u + cn8]) = *(device const uint4*)(&{b_ptr}[(({k_expr}) + ck) * {n}u + n0 + cn8]);\n\
                 }}\n"
            )
        } else if !sb_transposed_smem && act_dt == IrDType::F16 && n % 4 == 0 && bn % 4 == 0 {
            let n_vec = (bk * bn) / 4;
            let n4 = bn / 4;
            format!(
                "for (uint idx = lid; idx < {n_vec}u; idx += {threads}u) {{\n\
                 \tuint ck = idx / {n4}u, cn4 = (idx % {n4}u) * 4u;\n\
                 \tuint gk = ({k_expr}) + ck, gn = n0 + cn4;\n\
                 \t*(threadgroup half4*)(&{sb_arr}[{buf_expr}][ck * {sb_stride}u + cn4]) = (gk < {k}u && gn + 3u < {n}u) ? *(device const half4*)(&{b_ptr}[gk * {n}u + gn]) : half4(0.0h);\n\
                 }}\n"
            )
        } else {
            let n_el = bk * bn;
            if sb_transposed_smem {
                format!(
                    "for (uint idx = lid; idx < {n_el}u; idx += {threads}u) {{\n\
                     \tuint cn = idx / {bk}u, ck = idx % {bk}u;\n\
                     \tuint gn = n0 + cn, gk = ({k_expr}) + ck;\n\
                     \t{sb_arr}[{buf_expr}][cn * {sb_stride}u + ck] = (gn < {n}u && gk < {k}u) ? (half){b_ptr}[gn * {k}u + gk] : half(0.0h);\n\
                     }}\n"
                )
            } else {
                format!(
                    "for (uint idx = lid; idx < {n_el}u; idx += {threads}u) {{\n\
                     \tuint ck = idx / {bn}u, cn = idx % {bn}u;\n\
                     \tuint gk = ({k_expr}) + ck, gn = n0 + cn;\n\
                     \t{sb_arr}[{buf_expr}][ck * {sb_stride}u + cn] = (gk < {k}u && gn < {n}u) ? (half){b_ptr}[gk * {n}u + gn] : half(0.0h);\n\
                     }}\n"
                )
            }
        }
    };

    let nbufs = if sc.double_buf && !has_dual { 2usize } else { 1usize };
    let sa_elems = sa_rows * sa_stride;
    let sb_elems = sb_rows * sb_stride;
    let sb2_decl = if has_dual {
        format!("\tthreadgroup half sB2[1][{sb_elems}];\n")
    } else {
        String::new()
    };
    let acc2_decl = if has_dual {
        format!(
            "\tsimdgroup_float8x8 mc2[{tm}][{tn}];\n\
             \t#pragma unroll\n\
             \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c++) mc2[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n"
        )
    } else {
        String::new()
    };

    let load_ma_expr = |buf_expr: &str| -> String {
        if sa_transposed_smem {
            format!("simdgroup_load(ma[r], &sA[{buf_expr}][kk * {sa_stride}u + sg_r + r * 8u], {sa_stride}ul, ulong2(0, 0), true);")
        } else {
            format!("simdgroup_load(ma[r], &sA[{buf_expr}][(sg_r + r * 8u) * {sa_stride}u + kk], {sa_stride}ul);")
        }
    };
    let load_mb_expr = |sb_arr: &str, buf_expr: &str| -> String {
        if sb_transposed_smem {
            format!("simdgroup_load(mb[c], &{sb_arr}[{buf_expr}][(sg_c + c * 8u) * {sb_stride}u + kk], {sb_stride}ul, ulong2(0, 0), true);")
        } else {
            format!("simdgroup_load(mb[c], &{sb_arr}[{buf_expr}][kk * {sb_stride}u + sg_c + c * 8u], {sb_stride}ul);")
        }
    };

    let mma_inner = |buf_expr: &str| -> String {
        let lma = load_ma_expr(buf_expr);
        let lmb = load_mb_expr("sB", buf_expr);
        let mut s = format!(
            "#pragma unroll\n\
             for (uint kk = 0; kk < {bk}u; kk += 8u) {{\n\
             \tsimdgroup_half8x8 ma[{tm}], mb[{tn}];\n\
             \t#pragma unroll\n\
             \tfor (uint r = 0; r < {tm}u; r++) {lma}\n\
             \t#pragma unroll\n\
             \tfor (uint c = 0; c < {tn}u; c++) {lmb}\n\
             \t#pragma unroll\n\
             \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c++) simdgroup_multiply_accumulate(mc[r][c], ma[r], mb[c], mc[r][c]);\n"
        );
        if has_dual {
            let lmb2 = load_mb_expr("sB2", "0").replace("mb[c]", "mb2[c]");
            s.push_str(&format!(
                "\tsimdgroup_half8x8 mb2[{tn}];\n\
                 \t#pragma unroll\n\
                 \tfor (uint c = 0; c < {tn}u; c++) {lmb2}\n\
                 \t#pragma unroll\n\
                 \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c++) simdgroup_multiply_accumulate(mc2[r][c], ma[r], mb2[c], mc2[r][c]);\n"
            ));
        }
        s.push_str("}\n");
        s
    };

    // Split-K range calculation
    let k_per_split = ((k + sc.split_k - 1) / sc.split_k + bk - 1) / bk * bk;
    let k_loop_code = if nbufs == 2 {
        // Producer/Consumer Ping-Pong Double-Buffered Pipeline (`warp_spec = true`) — ONLY 1 barrier per K-tile!
        format!(
            "\tuint k_start = tgid.z * {k_per_split}u;\n\
             \tuint k_end = min(k_start + {k_per_split}u, {k}u);\n\
             \tif (k_start < k_end) {{\n\
             \t\t{la0}{lb0}\t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\tuint buf = 0u;\n\
             \t\tfor (uint kt = k_start; kt < k_end; kt += {bk}u) {{\n\
             \t\t\tuint next_kt = kt + {bk}u;\n\
             \t\t\tuint nbuf = buf ^ 1u;\n\
             \t\t\tif (next_kt < k_end) {{\n\
             \t\t\t\t{la_next}{lb_next}\t\t\t}}\n\
             \t\t\t{mma_cur}\n\
             \t\t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t\tbuf = nbuf;\n\
             \t\t}}\n\
             \t}}\n",
            la0 = emit_load_a("0", "k_start"),
            lb0 = emit_load_b("b", "sB", "0", "k_start"),
            la_next = emit_load_a("nbuf", "next_kt"),
            lb_next = emit_load_b("b", "sB", "nbuf", "next_kt"),
            mma_cur = mma_inner("buf"),
        )
    } else {
        let lb2 = if has_dual {
            emit_load_b("b2", "sB2", "0", "kt")
        } else {
            String::new()
        };
        format!(
            "\tuint k_start = tgid.z * {k_per_split}u;\n\
             \tuint k_end = min(k_start + {k_per_split}u, {k}u);\n\
             \tfor (uint kt = k_start; kt < k_end; kt += {bk}u) {{\n\
             \t\t{la}{lb}{lb2}\t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t{mma}\n\
             \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t}}\n",
            la = emit_load_a("0", "kt"),
            lb = emit_load_b("b", "sB", "0", "kt"),
            mma = mma_inner("0"),
        )
    };

    // Always accumulate in FP32 (`simdgroup_float8x8`) for exact numerical accuracy even at K=8192+!
    // When `tn % 2 == 0`, store 2 adjacent 8x8 tiles (8x16 = 128 floats) into sC[sg] and write ONE coalesced
    // 64-bit `half4` per lane -> 2x fewer barriers + 4x wider global stores!
    let fast_vec_store = !has_dual && ep.is_empty() && sc.split_k == 1 && act_dt == IrDType::F16 && tn >= 2 && tn % 2 == 0 && m % bm == 0 && n % bn == 0 && n % 4 == 0;
    let out_off_expr = if sc.split_k > 1 {
        format!("tgid.z * ({m}u * {n}u) + gr * {n}u + gc")
    } else {
        format!("gr * {n}u + gc")
    };
    let sc_decls = if fast_vec_store {
        format!("\tthreadgroup float sC[{n_sgs}][128];\n")
    } else if has_dual && dual_swiglu {
        format!("\tthreadgroup float sC[{n_sgs}][64];\n\tthreadgroup float sC2[{n_sgs}][64];\n")
    } else {
        format!("\tthreadgroup float sC[{n_sgs}][64];\n")
    };
    let dual_store_stage = if has_dual && dual_swiglu {
        "\tsimdgroup_store(mc2[r][c], &sC2[sg][0], 8ul);\n\
         \tsimdgroup_barrier(mem_flags::mem_threadgroup);\n"
    } else {
        ""
    };
    let dual_combine_expr = if has_dual && dual_swiglu {
        "float uval = sC2[sg][e]; val = (val / (1.0f + exp(-val))) * uval; "
    } else {
        ""
    };

    let acc_ty = "simdgroup_float8x8";
    let acc_zero = "make_filled_simdgroup_matrix<float, 8, 8>(0.0f)";
    let store_code = if fast_vec_store {
        format!(
            "\tuint er = lane >> 2, ec4 = (lane & 3u) * 4u;\n\
             \t#pragma unroll\n\
             \tfor (uint r = 0; r < {tm}u; r++) {{\n\
             \t\t#pragma unroll\n\
             \t\tfor (uint c = 0; c < {tn}u; c += 2u) {{\n\
             \t\t\tsimdgroup_store(mc[r][c], &sC[sg][0], 16ul);\n\
             \t\t\tsimdgroup_store(mc[r][c + 1u], &sC[sg][8], 16ul);\n\
             \t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t\tuint gr = m0 + sg_r + r * 8u + er;\n\
             \t\t\tuint gc = n0 + sg_c + c * 8u + ec4;\n\
             \t\t\tfloat4 v4 = *(threadgroup const float4*)(&sC[sg][er * 16u + ec4]);\n\
             \t\t\t*(device half4*)(&out[gr * {n}u + gc]) = half4(v4);\n\
             \t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t}}\n\
             \t}}\n"
        )
    } else {
        format!(
            "\tfor (uint r = 0; r < {tm}u; r++) {{\n\
             \t\tfor (uint c = 0; c < {tn}u; c++) {{\n\
             \t\t\tsimdgroup_store(mc[r][c], &sC[sg][0], 8ul);\n\
             {dual_store_stage}\t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t\tfor (uint e = lane; e < 64u; e += 32u) {{\n\
             \t\t\t\tuint gr = m0 + sg_r + r * 8u + (e >> 3);\n\
             \t\t\t\tuint gc = n0 + sg_c + c * 8u + (e & 7u);\n\
             \t\t\t\tif (gr < {m}u && gc < {n}u) {{\n\
             \t\t\t\t\tfloat val = sC[sg][e]; {dual_combine_expr}{ep_code}\n\
             \t\t\t\t\tout[{out_off_expr}] = ({out_mt})val;\n\
             \t\t\t\t}}\n\
             \t\t\t}}\n\
             \t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t}}\n\
             \t}}\n"
        )
    };

    let tiles_m_grid = (m + bm - 1) / bm;
    let tiles_n_grid = (n + bn - 1) / bn;
    let group_m = 8usize.min(tiles_m_grid);
    let tile_coord_code = if sc.tile_swizzle && tiles_m_grid >= 8 && tiles_n_grid >= 8 {
        // Facility #1: 2D Serpentine L2/SLC Tile Swizzling (`GROUP_M = 8` + alternating N-sweep!)
        // Keeps concurrently executing TGs on shared A/B tiles AND reuses hot SLC `B` tiles across M-group boundaries!
        format!(
            "\tuint _pid = tgid.y * {tiles_n_grid}u + tgid.x;\n\
             \tuint _grp_sz = {group_m}u * {tiles_n_grid}u;\n\
             \tuint _gid = _pid / _grp_sz;\n\
             \tuint _first_m = _gid * {group_m}u;\n\
             \tuint _gm = min({tiles_m_grid}u - _first_m, {group_m}u);\n\
             \tuint _rem = _pid % _grp_sz;\n\
             \tuint _nt_raw = _rem / _gm;\n\
             \tuint _nt = ((_gid & 1u) != 0u) ? ({tiles_n_grid}u - 1u - _nt_raw) : _nt_raw;\n\
             \tuint m0 = (_first_m + (_rem % _gm)) * {bm}u, n0 = _nt * {bn}u;\n"
        )
    } else {
        format!("\tuint m0 = tgid.y * {bm}u, n0 = tgid.x * {bn}u;\n")
    };

    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]]{dual_param}{ep_params},\n\
         \tdevice {out_mt}* out [[buffer({out_bi})]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tthreadgroup half sA[{nbufs}][{sa_elems}];\n\
         \tthreadgroup half sB[{nbufs}][{sb_elems}];\n\
         {sb2_decl}{sc_decls}{tile_coord_code}\
         \tuint sg_r = {sg_r_expr} * {sg_m}u, sg_c = {sg_c_expr} * {sg_n}u;\n\
         \t{acc_ty} mc[{tm}][{tn}];\n\
         \t#pragma unroll\n\
         \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c++) mc[r][c] = {acc_zero};\n\
         {acc2_decl}{k_loop_code}{store_code}}}\n\n"
    ));
}

/// 3. Memory-Bound 128-bit Coalesced SIMD-Group GEMV (`M <= 8`) with optional:
///    - Inline Threadgroup SRAM Prologue `RMSNorm`/`LayerNorm` (`general_fusion`)
///    - Coalesced `W_NK[N, K]` `half4` loads (`layout_prop`)
///    - Stage 3 OCP `MXFP4` E2M1+E8M0 4-bit block-32 hardware register unpack (`mxfp4_quant`)
///    - Dual Horizontal `SwiGLU` + Arbitrary Register Epilogue + Split-K (`stream_k`)!
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_gemv_vectorized(
    msl: &mut String,
    kname: &str,
    m: usize,
    k: usize,
    n: usize,
    act_dt: IrDType,
    _w_dt: IrDType,
    w_layout: LayoutTag,
    prologue: Option<&PrologueNorm>,
    has_dual: bool,
    dual_swiglu: bool,
    ep: &[EpilogueOp],
    sc: TileSchedule,
) {
    let mt = act_dt.msl_ty();
    let out_mt = if sc.split_k > 1 { "float" } else { mt };
    let w_mt = if w_layout.is_mxfp4() { "uchar" } else { mt };
    let mut bi = 2usize;
    let nw_param = if prologue.is_some() {
        let s = format!(", device const {mt}* nw [[buffer({bi})]]");
        bi += 1;
        s
    } else {
        String::new()
    };
    let dual_param = if has_dual {
        let s = format!(", device const {w_mt}* b2 [[buffer({bi})]]");
        bi += 1;
        s
    } else {
        String::new()
    };
    let rps = if !has_dual
        && (w_layout == LayoutTag::MXFP4Super16NK
            || (w_layout == LayoutTag::ColMajorNK && act_dt == IrDType::F16 && k % 8 == 0))
    {
        sc.rows_per_sg.max(1).min(4)
    } else {
        1usize
    };
    let (ep_params, ep_code, out_bi) = emit_epilogue_params_and_code(ep, mt, bi, "row", "col", n, "acc");

    let n_sgs = sc.num_sgs;
    let threads = n_sgs * 32;
    let sx_is_half = k > 4096;
    let sx_ty = if sx_is_half { "half" } else { "float" };
    let prologue_code = if let Some(p) = prologue {
        let is_ln = p.kind == ReduceOp::LayerNorm;
        format!(
            "\tthreadgroup {sx_ty} sx[{k}];\n\
             \tthreadgroup float s_red[16];\n\
             \tfloat lsum = 0.0f, lsq = 0.0f;\n\
             \tfor (uint kk = lid; kk < {k}u; kk += {threads}u) {{\n\
             \t\tfloat v = (float)a[row * {k}u + kk]; sx[kk] = ({sx_ty})v; lsum += v; lsq = fma(v, v, lsq);\n\
             \t}}\n\
             \tlsum = simd_sum(lsum); lsq = simd_sum(lsq);\n\
             \tif (lane == 0u) {{ s_red[sg] = lsq; s_red[8u + sg] = lsum; }}\n\
             \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \tfloat tsq = 0.0f, tsum = 0.0f;\n\
             \tfor (uint s = 0; s < {n_sgs}u; s++) {{ tsq += s_red[s]; tsum += s_red[8u + s]; }}\n\
             \tfloat mean = {mean_expr};\n\
             \tfloat inv = rsqrt(max(tsq / (float){k}u - mean * mean, 0.0f) + 1e-5f);\n\
             \tfor (uint kk = lid; kk < {k}u; kk += {threads}u) sx[kk] = ({sx_ty})(((float)sx[kk] - mean) * inv * (float)nw[kk]);\n\
             \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n",
            mean_expr = if is_ln { format!("tsum / (float){k}u") } else { "0.0f".to_string() },
        )
    } else {
        String::new()
    };

    let out_idx_expr = if sc.split_k > 1 {
        format!("tgid.z * ({m}u * {n}u) + row * {n}u + col")
    } else {
        format!("row * {n}u + col")
    };
    let dual_fin = if has_dual && dual_swiglu {
        "acc = (acc / (1.0f + exp(-acc))) * acc2; "
    } else {
        ""
    };

    let load_x4 = |off: &str| -> String {
        if prologue.is_some() {
            if sx_is_half {
                format!("float4(*(threadgroup const half4*)(&sx[{off}]))")
            } else {
                format!("*(threadgroup const float4*)(&sx[{off}])")
            }
        } else {
            format!("float4(*(device const half4*)(&a[row * {k}u + ({off})]))")
        }
    };

    // Fast path: Multi-Row Shared-Activation GEMV (`rps = 2 or 4` output rows per SIMD-group)!
    // Amortizes activation loads by `rps`x AND keeps `rps` independent DRAM streams in flight per lane!
    if rps >= 2 && w_layout == LayoutTag::MXFP4Super16NK {
        let n_blk = k / 32;
        let n_sb = k / 512;
        let blk_per_split = (n_blk + sc.split_k - 1) / sc.split_k;
        let mut pref = String::new();
        for r in 0..rps {
            pref.push_str(&format!(
                "\t\tulong off{r} = ((ulong)min(col_base + {r}u, {n_m1}u) * {n_sb}ul + (ulong)sb) * 272ul;\n\
                 \t\tuint4 q{r} = *(const device uint4*)(b + off{r} + (ulong)bi * 16ul);\n\
                 \t\tfloat sc{r} = as_type<float>(((uint)b[off{r} + 256ul + (ulong)bi]) << 23) * 16384.0f;\n\
                 \t\tfloat4 dv{r} = float4(0.0f);\n",
                n_m1 = n - 1,
            ));
        }
        let mut words_body = String::new();
        for (wi, comp) in ["x", "y", "z", "w"].iter().enumerate() {
            let boff = wi * 8;
            words_body.push_str(&format!(
                "\t\t{{ float4 xv0 = {lx0}; float4 xv1 = {lx1};\n",
                lx0 = load_x4(&format!("base_k + {boff}u")),
                lx1 = load_x4(&format!("base_k + {}u", boff + 4)),
            ));
            for r in 0..rps {
                words_body.push_str(&format!(
                    "\t\t\tdv{r} = fma(xv0, float4(mxfp4_e2m1_x4(q{r}.{comp})), dv{r});\n\
                     \t\t\tdv{r} = fma(xv1, float4(mxfp4_e2m1_x4(q{r}.{comp} >> 16)), dv{r});\n"
                ));
            }
            words_body.push_str("\t\t}\n");
        }
        let mut acc_init = String::new();
        let mut acc_fma = String::new();
        let mut acc_fin = String::new();
        for r in 0..rps {
            acc_init.push_str(&format!("\tfloat acc{r} = 0.0f;\n"));
            acc_fma.push_str(&format!("\t\tacc{r} = fma((dv{r}.x + dv{r}.y) + (dv{r}.z + dv{r}.w), sc{r}, acc{r});\n"));
            acc_fin.push_str(&format!(
                "\tacc{r} = simd_sum(acc{r});\n\
                 \tif (lane == 0u) {{\n\
                 \t\tuint col = col_base + {r}u;\n\
                 \t\tif (col < {n}u) {{ float acc = acc{r}; {ep_code} out[{out_idx_expr}] = ({out_mt})acc; }}\n\
                 \t}}\n"
            ));
        }
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice const {mt}* a [[buffer(0)]], device const uchar* b [[buffer(1)]]{nw_param}{ep_params},\n\
             \tdevice {out_mt}* out [[buffer({out_bi})]],\n\
             \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
             \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
             ) {{\n\
             \tuint row = tgid.y, col_base = (tgid.x * {n_sgs}u + sg) * {rps}u;\n\
             {prologue_code}\
             \tif (row >= {m}u || col_base >= {n}u) return;\n\
             {acc_init}\
             \tuint b_start = tgid.z * {blk_per_split}u;\n\
             \tuint b_end = min(b_start + {blk_per_split}u, {n_blk}u);\n\
             \tfor (uint blk = b_start + lane; blk < b_end; blk += 32u) {{\n\
             \t\tuint sb = blk >> 4, bi = blk & 15u;\n\
             \t\tuint base_k = blk * 32u;\n\
             {pref}{words_body}{acc_fma}\t}}\n\
             {acc_fin}}}\n\n"
        ));
        return;
    }

    if rps >= 2 && w_layout == LayoutTag::ColMajorNK && act_dt == IrDType::F16 && k % 8 == 0 {
        let k8 = k / 8;
        let k8_per_split = (k8 + sc.split_k - 1) / sc.split_k;
        let load_x8 = if prologue.is_some() {
            if sx_is_half {
                "float4 x0 = float4(*(threadgroup const half4*)(&sx[kk8 * 8u])); float4 x1 = float4(*(threadgroup const half4*)(&sx[kk8 * 8u + 4u]));"
            } else {
                "float4 x0 = *(threadgroup const float4*)(&sx[kk8 * 8u]); float4 x1 = *(threadgroup const float4*)(&sx[kk8 * 8u + 4u]);"
            }
        } else {
            "float4 x0 = float4(*(device const half4*)(&a[row * K + kk8 * 8u])); float4 x1 = float4(*(device const half4*)(&a[row * K + kk8 * 8u + 4u]));"
        };
        let mut acc_init = String::new();
        let mut dots = String::new();
        let mut acc_fin = String::new();
        for r in 0..rps {
            acc_init.push_str(&format!("\tfloat acc{r} = 0.0f; uint c{r} = min(col_base + {r}u, {n_m1}u);\n", n_m1 = n - 1));
            dots.push_str(&format!(
                "\t\tfloat4 w{r}_0 = float4(*(device const half4*)(&b[c{r} * K + kk8 * 8u]));\n\
                 \t\tfloat4 w{r}_1 = float4(*(device const half4*)(&b[c{r} * K + kk8 * 8u + 4u]));\n\
                 \t\tacc{r} += dot(x0, w{r}_0) + dot(x1, w{r}_1);\n"
            ));
            acc_fin.push_str(&format!(
                "\tacc{r} = simd_sum(acc{r});\n\
                 \tif (lane == 0u) {{\n\
                 \t\tuint col = col_base + {r}u;\n\
                 \t\tif (col < {n}u) {{ float acc = acc{r}; {ep_code} out[{out_idx_expr}] = ({out_mt})acc; }}\n\
                 \t}}\n"
            ));
        }
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]]{nw_param}{ep_params},\n\
             \tdevice {out_mt}* out [[buffer({out_bi})]],\n\
             \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
             \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
             ) {{\n\
             \tconst uint K = {k}u;\n\
             \tuint row = tgid.y, col_base = (tgid.x * {n_sgs}u + sg) * {rps}u;\n\
             {prologue_code}\
             \tif (row >= {m}u || col_base >= {n}u) return;\n\
             {acc_init}\
             \tuint s0 = tgid.z * {k8_per_split}u, s1 = min(s0 + {k8_per_split}u, {k8}u);\n\
             \tfor (uint kk8 = s0 + lane; kk8 < s1; kk8 += 32u) {{\n\
             \t\t{load_x8}\n\
             {dots}\t}}\n\
             {acc_fin}}}\n\n"
        ));
        return;
    }

    let dot_body = if w_layout == LayoutTag::MXFP4Super16NK {
        let n_blk = k / 32;
        let n_sb = k / 512;
        let blk_per_split = (n_blk + sc.split_k - 1) / sc.split_k;
        let emit_u32_dot = |pk_expr: &str, base_expr: &str, acc_v: &str| -> String {
            format!(
                "{{ uint pk = {pk_expr}; uint b0 = {base_expr};\n\
                 \tfloat4 xv0 = {lx0}; float4 xv1 = {lx1};\n\
                 \t{acc_v} += dot(xv0, float4(mxfp4_e2m1_x4(pk)));\n\
                 \t{acc_v} += dot(xv1, float4(mxfp4_e2m1_x4(pk >> 16))); }}\n",
                lx0 = load_x4("b0"),
                lx1 = load_x4("b0 + 4u"),
            )
        };
        let dual_mxfp4 = if has_dual {
            format!(
                "\t\tuint4 q2 = *(const device uint4*)(b2 + sb_off + (ulong)bi * 16ul);\n\
                 \t\tfloat s2 = as_type<float>(((uint)b2[sb_off + 256ul + (ulong)bi]) << 23) * 16384.0f;\n\
                 \t\tfloat d2 = 0.0f;\n\
                 \t\t{d20}{d21}{d22}{d23}\
                 \t\tacc2 = fma(d2, s2, acc2);\n",
                d20 = emit_u32_dot("q2.x", "base_k", "d2"),
                d21 = emit_u32_dot("q2.y", "base_k + 8u", "d2"),
                d22 = emit_u32_dot("q2.z", "base_k + 16u", "d2"),
                d23 = emit_u32_dot("q2.w", "base_k + 24u", "d2"),
            )
        } else {
            String::new()
        };
        format!(
            "\tuint b_start = tgid.z * {blk_per_split}u;\n\
             \tuint b_end = min(b_start + {blk_per_split}u, {n_blk}u);\n\
             \tfor (uint blk = b_start + lane; blk < b_end; blk += 32u) {{\n\
             \t\tuint sb = blk >> 4, bi = blk & 15u;\n\
             \t\tulong sb_off = ((ulong)col * {n_sb}ul + (ulong)sb) * 272ul;\n\
             \t\tuint4 q = *(const device uint4*)(b + sb_off + (ulong)bi * 16ul);\n\
             \t\tfloat sc = as_type<float>(((uint)b[sb_off + 256ul + (ulong)bi]) << 23) * 16384.0f;\n\
             \t\tuint base_k = blk * 32u;\n\
             \t\tfloat d1 = 0.0f;\n\
             \t\t{d10}{d11}{d12}{d13}\
             \t\tacc = fma(d1, sc, acc);\n\
             {dual_mxfp4}\t}}\n",
            d10 = emit_u32_dot("q.x", "base_k", "d1"),
            d11 = emit_u32_dot("q.y", "base_k + 8u", "d1"),
            d12 = emit_u32_dot("q.z", "base_k + 16u", "d1"),
            d13 = emit_u32_dot("q.w", "base_k + 24u", "d1"),
        )
    } else if w_layout == LayoutTag::MXFP4Block32NK {
        // Stage 3: OCP MXFP4 (32 E2M1 nibbles packed in 16-byte aligned uint4 + E8M0 shared exponent byte)!
        // Uses zero-branch IEEE-754 `half4` bit-synthesis `mxfp4_e2m1_x4` (exact 2^-14 scale folded into E8M0 * 16384.0f!)
        // + 128-bit `half4` vectorized activation loads!
        let n_blk = k / 32;
        let nib_bytes = n * n_blk * 16;
        let blk_per_split = (n_blk + sc.split_k - 1) / sc.split_k;
        let emit_u32_dot = |pk_expr: &str, base_expr: &str, acc_v: &str| -> String {
            format!(
                "{{ uint pk = {pk_expr}; uint b0 = {base_expr};\n\
                 \tfloat4 xv0 = {lx0}; float4 xv1 = {lx1};\n\
                 \t{acc_v} += dot(xv0, float4(mxfp4_e2m1_x4(pk)));\n\
                 \t{acc_v} += dot(xv1, float4(mxfp4_e2m1_x4(pk >> 16))); }}\n",
                lx0 = load_x4("b0"),
                lx1 = load_x4("b0 + 4u"),
            )
        };
        let dual_mxfp4 = if has_dual {
            format!(
                "\t\tconst device uint4* nib2 = (const device uint4*)b2;\n\
                 \t\tconst device uchar* sc2 = b2 + {nib_bytes}ul;\n\
                 \t\tuint4 q2 = nib2[col * {n_blk}u + blk];\n\
                 \t\tfloat s2 = as_type<float>(((uint)sc2[col * {n_blk}u + blk]) << 23) * 16384.0f;\n\
                 \t\tfloat d2 = 0.0f;\n\
                 \t\t{d20}{d21}{d22}{d23}\
                 \t\tacc2 = fma(d2, s2, acc2);\n",
                d20 = emit_u32_dot("q2.x", "base_k", "d2"),
                d21 = emit_u32_dot("q2.y", "base_k + 8u", "d2"),
                d22 = emit_u32_dot("q2.z", "base_k + 16u", "d2"),
                d23 = emit_u32_dot("q2.w", "base_k + 24u", "d2"),
            )
        } else {
            String::new()
        };
        format!(
            "\tconst device uint4* nib1 = (const device uint4*)b;\n\
             \tconst device uchar* sc1 = b + {nib_bytes}ul;\n\
             \tuint b_start = tgid.z * {blk_per_split}u;\n\
             \tuint b_end = min(b_start + {blk_per_split}u, {n_blk}u);\n\
             \tfor (uint blk = b_start + lane; blk < b_end; blk += 32u) {{\n\
             \t\tuint4 q = nib1[col * {n_blk}u + blk];\n\
             \t\tfloat sc = as_type<float>(((uint)sc1[col * {n_blk}u + blk]) << 23) * 16384.0f;\n\
             \t\tuint base_k = blk * 32u;\n\
             \t\tfloat d1 = 0.0f;\n\
             \t\t{d10}{d11}{d12}{d13}\
             \t\tacc = fma(d1, sc, acc);\n\
             {dual_mxfp4}\t}}\n",
            d10 = emit_u32_dot("q.x", "base_k", "d1"),
            d11 = emit_u32_dot("q.y", "base_k + 8u", "d1"),
            d12 = emit_u32_dot("q.z", "base_k + 16u", "d1"),
            d13 = emit_u32_dot("q.w", "base_k + 24u", "d1"),
        )
    } else if w_layout == LayoutTag::ColMajorNK && act_dt == IrDType::F16 && k % 8 == 0 {
        // 128-bit coalesced `half4 x 2` (8 halfs/lane = 256 halfs/simdgroup) on transposed W_NK[N, K]!
        let k8 = k / 8;
        let k8_per_split = (k8 + sc.split_k - 1) / sc.split_k;
        let load_x8 = if prologue.is_some() {
            if sx_is_half {
                "float4 x0 = float4(*(threadgroup const half4*)(&sx[kk8 * 8u])); float4 x1 = float4(*(threadgroup const half4*)(&sx[kk8 * 8u + 4u]));"
            } else {
                "float4 x0 = *(threadgroup const float4*)(&sx[kk8 * 8u]); float4 x1 = *(threadgroup const float4*)(&sx[kk8 * 8u + 4u]);"
            }
        } else {
            "float4 x0 = float4(*(device const half4*)(&a[row * K + kk8 * 8u])); float4 x1 = float4(*(device const half4*)(&a[row * K + kk8 * 8u + 4u]));"
        };
        let dual_vec = if has_dual {
            "float4 u0 = float4(*(device const half4*)(&b2[col * K + kk8 * 8u])); float4 u1 = float4(*(device const half4*)(&b2[col * K + kk8 * 8u + 4u])); acc2 += dot(x0, u0) + dot(x1, u1);"
        } else {
            ""
        };
        format!(
            "\tconst uint K = {k}u;\n\
             \tuint s0 = tgid.z * {k8_per_split}u, s1 = min(s0 + {k8_per_split}u, {k8}u);\n\
             \tfor (uint kk8 = s0 + lane; kk8 < s1; kk8 += 32u) {{\n\
             \t\t{load_x8}\n\
             \t\tfloat4 w0 = float4(*(device const half4*)(&b[col * K + kk8 * 8u]));\n\
             \t\tfloat4 w1 = float4(*(device const half4*)(&b[col * K + kk8 * 8u + 4u]));\n\
             \t\tacc += dot(x0, w0) + dot(x1, w1);\n\
             \t\t{dual_vec}\n\
             \t}}\n"
        )
    } else {
        // Un-transposed row-major W[K, N] (shows real coalescing penalty when `layout_prop = false`!)
        let k_per_split = (k + sc.split_k - 1) / sc.split_k;
        let load_x = if prologue.is_some() { "sx[kk]" } else { "(float)a[row * K + kk]" };
        let dual_sc = if has_dual { "acc2 = fma(xv, (float)b2[kk * N + col], acc2);" } else { "" };
        format!(
            "\tconst uint K = {k}u, N = {n}u;\n\
             \tuint s0 = tgid.z * {k_per_split}u, s1 = min(s0 + {k_per_split}u, K);\n\
             \tfor (uint kk = s0 + lane; kk < s1; kk += 32u) {{\n\
             \t\tfloat xv = {load_x};\n\
             \t\tacc = fma(xv, (float)b[kk * N + col], acc); {dual_sc}\n\
             \t}}\n"
        )
    };

    let acc2_decl = if has_dual { "float acc2 = 0.0f;" } else { "" };
    let acc2_sum = if has_dual { "acc2 = simd_sum(acc2);" } else { "" };

    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {w_mt}* b [[buffer(1)]]{nw_param}{dual_param}{ep_params},\n\
         \tdevice {out_mt}* out [[buffer({out_bi})]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tuint row = tgid.y, col = tgid.x * {n_sgs}u + sg;\n\
         {prologue_code}\
         \tif (row >= {m}u || col >= {n}u) return;\n\
         \tfloat acc = 0.0f; {acc2_decl}\n\
         {dot_body}\
         \tacc = simd_sum(acc); {acc2_sum}\n\
         \tif (lane == 0u) {{\n\
         \t\t{dual_fin}{ep_code}\n\
         \t\tout[{out_idx_expr}] = ({out_mt})acc;\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// Deterministic two-pass Split-K / Stream-K reduction + fused arbitrary epilogue!
pub(super) fn emit_msl_splitk_reduce(
    msl: &mut String,
    kname: &str,
    m: usize,
    n: usize,
    split_k: usize,
    act_dt: IrDType,
    ep: &[EpilogueOp],
) {
    let mt = act_dt.msl_ty();
    let total = m * n;
    let (ep_params, ep_code, out_bi) = emit_epilogue_params_and_code(ep, mt, 1, "row", "col", n, "acc");
    let coord_decl = if ep.is_empty() {
        String::new()
    } else {
        format!("\tuint row = gid / {n}u, col = gid % {n}u;\n")
    };
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const float* partials [[buffer(0)]]{ep_params}, device {mt}* out [[buffer({out_bi})]],\n\
         \tuint gid [[thread_position_in_grid]]\n\
         ) {{\n\
         \tif (gid >= {total}u) return;\n\
         \tfloat acc = 0.0f;\n\
         \tfor (uint s = 0; s < {split_k}u; s++) acc += partials[s * {total}u + gid];\n\
         {coord_decl}\t{ep_code}\n\
         \tout[gid] = ({mt})acc;\n\
         }}\n\n"
    ));
}

/// 4. General Single-Pass SIMD Row Reduction (`RmsNorm`, `LayerNorm`, `Softmax`, `Sum`, `Max`) + Epilogue!
pub(super) fn emit_msl_row_reduce(
    msl: &mut String,
    kname: &str,
    op: ReduceOp,
    rows: usize,
    cols: usize,
    dt: IrDType,
    ep: &[EpilogueOp],
    vectorized: bool,
) {
    let mt = dt.msl_ty();
    let has_w = matches!(op, ReduceOp::RmsNorm | ReduceOp::LayerNorm);
    let mut bi = 1usize;
    let w_param = if has_w {
        let s = format!(", device const {mt}* w [[buffer({bi})]]");
        bi += 1;
        s
    } else {
        String::new()
    };
    let (ep_params, ep_code, out_bi) = emit_epilogue_params_and_code(ep, mt, bi, "row", "c", cols, "val");
    let tx = if vectorized { 128usize } else { 64usize };
    let n_sg = tx / 32;

    match op {
        ReduceOp::RmsNorm | ReduceOp::LayerNorm => {
            let is_ln = op == ReduceOp::LayerNorm;
            if !is_ln && vectorized && dt == IrDType::F32 && cols % 4 == 0 && ep.is_empty() {
                let vec_cols = cols / 4;
                msl.push_str(&format!(
                    "kernel void {kname}(\n\
                     \tdevice const float* x [[buffer(0)]], device const float* w [[buffer(1)]], device float* out [[buffer(2)]],\n\
                     \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
                     \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
                     ) {{\n\
                     \tif (row >= {rows}u) return;\n\
                     \tthreadgroup float s_sq[8];\n\
                     \tdevice const float4* xv = (device const float4*)(x + (ulong)row * {cols}u);\n\
                     \tdevice const float4* wv = (device const float4*)w;\n\
                     \tdevice float4* ov = (device float4*)(out + (ulong)row * {cols}u);\n\
                     \tfloat4 acc4 = float4(0.0f);\n\
                     \tfor (uint c = lid; c < {vec_cols}u; c += {tx}u) {{ float4 v = xv[c]; acc4 = fma(v, v, acc4); }}\n\
                     \tfloat lsq = simd_sum((acc4.x + acc4.y) + (acc4.z + acc4.w));\n\
                     \tif (lane == 0u) s_sq[sg] = lsq;\n\
                     \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
                     \tfloat tsq = 0.0f;\n\
                     \tfor (uint s = 0; s < {n_sg}u; s++) tsq += s_sq[s];\n\
                     \tfloat inv = rsqrt(tsq / (float){cols}u + 1e-5f);\n\
                     \tfor (uint c = lid; c < {vec_cols}u; c += {tx}u) {{\n\
                     \t\tov[c] = (xv[c] * inv) * wv[c];\n\
                     \t}}\n\
                     }}\n\n"
                ));
            } else {
                msl.push_str(&format!(
                    "kernel void {kname}(\n\
                     \tdevice const {mt}* x [[buffer(0)]]{w_param}{ep_params}, device {mt}* out [[buffer({out_bi})]],\n\
                     \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
                     \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
                     ) {{\n\
                     \tif (row >= {rows}u) return;\n\
                     \tthreadgroup float s_sq[8]; threadgroup float s_sm[8];\n\
                     \tfloat lsq = 0.0f, lsm = 0.0f;\n\
                     \tfor (uint c = lid; c < {cols}u; c += {tx}u) {{ float v = (float)x[row * {cols}u + c]; lsm += v; lsq = fma(v, v, lsq); }}\n\
                     \tlsq = simd_sum(lsq); lsm = simd_sum(lsm);\n\
                     \tif (lane == 0u) {{ s_sq[sg] = lsq; s_sm[sg] = lsm; }}\n\
                     \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
                     \tfloat tsq = 0.0f, tsm = 0.0f;\n\
                     \tfor (uint s = 0; s < {n_sg}u; s++) {{ tsq += s_sq[s]; tsm += s_sm[s]; }}\n\
                     \tfloat mean = {mean_expr};\n\
                     \tfloat inv = rsqrt(max(tsq / (float){cols}u - mean * mean, 0.0f) + 1e-5f);\n\
                     \tfor (uint c = lid; c < {cols}u; c += {tx}u) {{\n\
                     \t\tfloat val = ((float)x[row * {cols}u + c] - mean) * inv * (float)w[c];\n\
                     \t\t{ep_code}\n\
                     \t\tout[row * {cols}u + c] = ({mt})val;\n\
                     \t}}\n\
                     }}\n\n",
                    mean_expr = if is_ln { format!("tsm / (float){cols}u") } else { "0.0f".to_string() },
                ));
            }
        }
        ReduceOp::Softmax => {
            msl.push_str(&format!(
                "kernel void {kname}(\n\
                 \tdevice const {mt}* x [[buffer(0)]]{ep_params}, device {mt}* out [[buffer({out_bi})]],\n\
                 \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
                 \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
                 ) {{\n\
                 \tif (row >= {rows}u) return;\n\
                 \tthreadgroup float s_m[8]; threadgroup float s_l[8];\n\
                 \tfloat lm = -1e30f;\n\
                 \tfor (uint c = lid; c < {cols}u; c += {tx}u) lm = max(lm, (float)x[row * {cols}u + c]);\n\
                 \tlm = simd_max(lm);\n\
                 \tif (lane == 0u) s_m[sg] = lm;\n\
                 \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
                 \tfloat gm = -1e30f; for (uint s = 0; s < {n_sg}u; s++) gm = max(gm, s_m[s]);\n\
                 \tfloat ll = 0.0f;\n\
                 \tfor (uint c = lid; c < {cols}u; c += {tx}u) ll += exp((float)x[row * {cols}u + c] - gm);\n\
                 \tll = simd_sum(ll);\n\
                 \tif (lane == 0u) s_l[sg] = ll;\n\
                 \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
                 \tfloat gl = 0.0f; for (uint s = 0; s < {n_sg}u; s++) gl += s_l[s];\n\
                 \tfloat inv = 1.0f / max(gl, 1e-12f);\n\
                 \tfor (uint c = lid; c < {cols}u; c += {tx}u) {{\n\
                 \t\tfloat val = exp((float)x[row * {cols}u + c] - gm) * inv;\n\
                 \t\t{ep_code}\n\
                 \t\tout[row * {cols}u + c] = ({mt})val;\n\
                 \t}}\n\
                 }}\n\n"
            ));
        }
        ReduceOp::Sum | ReduceOp::Max => {
            msl.push_str(&format!(
                "kernel void {kname}(device const {mt}* x [[buffer(0)]], device {mt}* out [[buffer(1)]], uint row [[threadgroup_position_in_grid]]) {{\n\
                 \tif (row >= {rows}u) return;\n\
                 \tfloat acc = 0.0f; for (uint c = 0; c < {cols}u; c++) acc += (float)x[row * {cols}u + c];\n\
                 \tout[row] = ({mt})acc;\n\
                 }}\n\n"
            ));
        }
    }
}

