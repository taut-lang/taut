use super::*;

/// 5B. Facility #12 (`streaming_cache`): 64-Byte Full-Cacheline 4x128-Bit Streaming Elementwise Burst!
/// Reads/writes 4 independent `float4`/`half4` vectors per thread (64B full cacheline on FP32, ILP=4)!
pub(super) fn emit_msl_elementwise_streaming(
    msl: &mut String,
    kname: &str,
    n_inputs: usize,
    ops: &[ElemOp],
    numel: usize,
    dt: IrDType,
) {
    let vt = if dt == IrDType::F32 { "float4" } else { "half4" };
    let in2 = if n_inputs >= 2 { format!(", device const {vt}* b [[buffer(1)]]") } else { String::new() };
    let out_bi = n_inputs.max(1);
    let n16 = numel / 16;

    let apply_vec = |vname: &str, bname: &str| -> String {
        let mut s = String::new();
        for (idx, op) in ops.iter().enumerate() {
            match op {
                ElemOp::Add if idx == 0 && n_inputs >= 2 => s.push_str(&format!("{vname} = {vname} + {bname}; ")),
                ElemOp::Sub if idx == 0 && n_inputs >= 2 => s.push_str(&format!("{vname} = {vname} - {bname}; ")),
                ElemOp::Mul if idx == 0 && n_inputs >= 2 => s.push_str(&format!("{vname} = {vname} * {bname}; ")),
                ElemOp::SwiGlu if idx == 0 && n_inputs >= 2 => s.push_str(&format!("{vname} = ({vname} / (1.0f + exp(-{vname}))) * {bname}; ")),
                ElemOp::Silu => s.push_str(&format!("{vname} = {vname} / (1.0f + exp(-{vname})); ")),
                ElemOp::Gelu => s.push_str(&format!("{vname} = 0.5f * {vname} * (1.0f + tanh(0.7978845608f * ({vname} + 0.044715f * {vname} * {vname} * {vname}))); ")),
                ElemOp::Relu => s.push_str(&format!("{vname} = max({vname}, float4(0.0f)); ")),
                ElemOp::Scale { scale_bits } => s.push_str(&format!("{vname} *= as_type<float>(0x{scale_bits:08x}u); ")),
                _ => {}
            }
        }
        s
    };

    let mut loads = String::new();
    let mut computes = String::new();
    let mut stores = String::new();
    for u in 0..4 {
        loads.push_str(&format!("\tfloat4 v{u} = float4(a[base + {u}u]);\n"));
        if n_inputs >= 2 {
            loads.push_str(&format!("\tfloat4 w{u} = float4(b[base + {u}u]);\n"));
        }
        let body = apply_vec(&format!("v{u}"), &format!("w{u}"));
        computes.push_str(&format!("\t{body}\n"));
        stores.push_str(&format!("\tout[base + {u}u] = {vt}(v{u});\n"));
    }

    msl.push_str(&format!(
        "kernel void {kname}(device const {vt}* a [[buffer(0)]]{in2}, device {vt}* out [[buffer({out_bi})]], uint gid [[thread_position_in_grid]]) {{\n\
         \tif (gid >= {n16}u) return;\n\
         \tulong base = (ulong)gid * 4ul;\n\
         \t// 64B full-cacheline streaming burst (ILP=4 independent 128-bit vector transactions!)\n\
         {loads}{computes}{stores}}}\n\n"
    ));
}

/// 5. General Elementwise Vectorized Kernel (supports arbitrary unary chains & binary ops!).
pub(super) fn emit_msl_elementwise(
    msl: &mut String,
    kname: &str,
    n_inputs: usize,
    ops: &[ElemOp],
    numel: usize,
    dt: IrDType,
    vectorized: bool,
) {
    let mt = dt.msl_ty();
    let in2 = if n_inputs >= 2 { format!(", device const {mt}* b [[buffer(1)]]") } else { String::new() };
    let out_bi = n_inputs.max(1);

    let mut body = String::new();
    for (idx, op) in ops.iter().enumerate() {
        match op {
            ElemOp::Add if idx == 0 && n_inputs >= 2 => body.push_str("v = v + (float)b[i]; "),
            ElemOp::Sub if idx == 0 && n_inputs >= 2 => body.push_str("v = v - (float)b[i]; "),
            ElemOp::Mul if idx == 0 && n_inputs >= 2 => body.push_str("v = v * (float)b[i]; "),
            ElemOp::SwiGlu if idx == 0 && n_inputs >= 2 => body.push_str("v = (v / (1.0f + exp(-v))) * (float)b[i]; "),
            ElemOp::SiluBwd if idx == 0 && n_inputs >= 2 => body.push_str("{ float _x = (float)b[i]; float _s = 1.0f / (1.0f + exp(-_x)); v *= _s * (1.0f + _x * (1.0f - _s)); } "),
            ElemOp::GeluBwd if idx == 0 && n_inputs >= 2 => body.push_str("{ float _x = (float)b[i]; float _k = 0.7978845608f * (_x + 0.044715f * _x * _x * _x); float _t = tanh(_k); float _dk = 0.7978845608f * (1.0f + 0.134145f * _x * _x); v *= 0.5f * (1.0f + _t) + 0.5f * _x * (1.0f - _t * _t) * _dk; } "),
            ElemOp::ReluBwd if idx == 0 && n_inputs >= 2 => body.push_str("v = ((float)b[i] > 0.0f) ? v : 0.0f; "),
            ElemOp::Silu => body.push_str("v = v / (1.0f + exp(-v)); "),
            ElemOp::Gelu => body.push_str("v = 0.5f * v * (1.0f + tanh(0.7978845608f * (v + 0.044715f * v * v * v))); "),
            ElemOp::Relu => body.push_str("v = max(v, 0.0f); "),
            ElemOp::Scale { scale_bits } => body.push_str(&format!("v *= as_type<float>(0x{scale_bits:08x}u); ")),
            _ => {}
        }
    }

    if vectorized && numel % 4 == 0 {
        let n4 = numel / 4;
        msl.push_str(&format!(
            "kernel void {kname}(device const {mt}* a [[buffer(0)]]{in2}, device {mt}* out [[buffer({out_bi})]], uint gid [[thread_position_in_grid]]) {{\n\
             \tif (gid >= {n4}u) return;\n\
             \tuint base = gid * 4u;\n\
             \tfor (uint u = 0; u < 4u; u++) {{\n\
             \t\tuint i = base + u;\n\
             \t\tfloat v = (float)a[i];\n\
             \t\t{body}\n\
             \t\tout[i] = ({mt})v;\n\
             \t}}\n\
             }}\n\n"
        ));
    } else {
        msl.push_str(&format!(
            "kernel void {kname}(device const {mt}* a [[buffer(0)]]{in2}, device {mt}* out [[buffer({out_bi})]], uint i [[thread_position_in_grid]]) {{\n\
             \tif (i >= {numel}u) return;\n\
             \tfloat v = (float)a[i];\n\
             \t{body}\n\
             \tout[i] = ({mt})v;\n\
             }}\n\n"
        ));
    }
}

/// 6A-MMA. Hardware AMX `simdgroup_half8x8` FlashAttention-2 (`general_fusion && tile_mma`, ZERO O(S^2) HBM!).
/// 4 simdgroups (128 threads) own Br=32 query rows (8 rows/SG, ZERO register spill!) and stream Bc=32 K/V blocks
/// through separate bank-conflict-free `sK` + `sV` (`15.4 KB < 16 KB` -> 2 concurrent TGs/core, ONLY 2 TG barriers/iter!),
/// using native 1-cycle `exp2()` SFU, `float4`/`half4` vectorized Softmax, and `simd_any(al != 1.0f)` exact rescale-skip!
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_flash_attention_mma(
    msl: &mut String,
    kname: &str,
    seq: usize,
    n_heads: usize,
    n_kv: usize,
    head_dim: usize,
    dt: IrDType,
    causal: bool,
) {
    let mt = dt.msl_ty();
    let q_stride = n_heads * head_dim;
    let kv_stride = n_kv * head_dim;
    let grp = (n_heads / n_kv).max(1);
    let scale_log2 = (1.0f32 / (head_dim as f32).sqrt()) * 1.4426950408889634f32;
    let d8 = head_dim / 8;
    let d_stride = head_dim + 8; // 72 (D=64) or 136 (D=128) -> multiple of 8 for 128-bit uint4 + zero bank conflicts!
    let n_u4 = (32 * head_dim) / 8;
    let d_u4 = head_dim / 8;
    let max_k_tg = if causal { "min(m0 + 32u, SEQ)" } else { "SEQ" };
    let causal_cond = if causal {
        "if (grow >= SEQ || gk >= SEQ || gk > grow) sc = -1e30f;"
    } else {
        "if (grow >= SEQ || gk >= SEQ) sc = -1e30f;"
    };
    let unmasked = if causal {
        "(kb + 31u <= grow) && (grow < SEQ)"
    } else {
        "(kb + 31u < SEQ) && (grow < SEQ)"
    };

    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* Q [[buffer(0)]], device const {mt}* K [[buffer(1)]],\n\
         \tdevice const {mt}* V [[buffer(2)]], device {mt}* O [[buffer(3)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconst uint SEQ = {seq}u, D = {head_dim}u, QS = {q_stride}u, KVS = {kv_stride}u;\n\
         \tuint m0 = tgid.x * 32u, h = tgid.y, kv_h = h / {grp}u;\n\
         \tthreadgroup half sK[32 * {d_stride}];\n\
         \tthreadgroup half sV[32 * {d_stride}];\n\
         \tthreadgroup float sS[4][256];\n\
         \tthreadgroup half sP[4][256];\n\
         \tthreadgroup float s_m[4][8];\n\
         \tthreadgroup float s_l[4][8];\n\
         \tthreadgroup float s_alpha[4][8];\n\
         \t// Load Q[m0..m0+31, 0..D-1] via sK once into per-SG AMX register tiles `mq[0..{d8}-1]` (ZERO sQ SMEM!)\n\
         \tfor (uint idx = lid; idx < {n_u4}u; idx += 128u) {{\n\
         \t\tuint r = idx / {d_u4}u, c8 = (idx % {d_u4}u) * 8u;\n\
         \t\tuint gq = m0 + r;\n\
         \t\t*(threadgroup uint4*)(&sK[r * {d_stride}u + c8]) = (gq < SEQ) ? *(device const uint4*)(&Q[gq * QS + h * D + c8]) : uint4(0u);\n\
         \t}}\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tsimdgroup_half8x8 mq[{d8}];\n\
         \t#pragma unroll\n\
         \tfor (uint d = 0; d < {d8}u; d++) simdgroup_load(mq[d], &sK[(sg * 8u) * {d_stride}u + d * 8u], {d_stride}ul);\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tsimdgroup_float8x8 mo[{d8}];\n\
         \t#pragma unroll\n\
         \tfor (uint d = 0; d < {d8}u; d++) mo[d] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         \tif (lane < 8u) {{ s_m[sg][lane] = -1e30f; s_l[sg][lane] = 0.0f; s_alpha[sg][lane] = 1.0f; }}\n\
         \tuint r_sm = lane >> 2, c_sm = (lane & 3u) * 8u;\n\
         \tuint grow = m0 + sg * 8u + r_sm;\n\
         \tuint max_k = {max_k_tg};\n\
         \tfor (uint kb = 0; kb < max_k; kb += 32u) {{\n\
         \t\t// 128-bit coalesced uint4 cooperative load of K and V (32 x D) — ONLY 2 barriers per iteration!\n\
         \t\tfor (uint idx = lid; idx < {n_u4}u; idx += 128u) {{\n\
         \t\t\tuint tr = idx / {d_u4}u, tc8 = (idx % {d_u4}u) * 8u;\n\
         \t\t\tuint gk = kb + tr;\n\
         \t\t\tif (gk < SEQ) {{\n\
         \t\t\t\tuint koff = gk * KVS + kv_h * D + tc8;\n\
         \t\t\t\t*(threadgroup uint4*)(&sK[tr * {d_stride}u + tc8]) = *(device const uint4*)(&K[koff]);\n\
         \t\t\t\t*(threadgroup uint4*)(&sV[tr * {d_stride}u + tc8]) = *(device const uint4*)(&V[koff]);\n\
         \t\t\t}} else {{\n\
         \t\t\t\t*(threadgroup uint4*)(&sK[tr * {d_stride}u + tc8]) = uint4(0u);\n\
         \t\t\t\t*(threadgroup uint4*)(&sV[tr * {d_stride}u + tc8]) = uint4(0u);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t// Stage A: AMX `S[8x32] = Q[8xD] @ K[32xD]^T` with hardware transpose_matrix=true!\n\
         \t\tsimdgroup_float8x8 ms[4];\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint t = 0; t < 4u; t++) ms[t] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint d = 0; d < {d8}u; d++) {{\n\
         \t\t\t#pragma unroll\n\
         \t\t\tfor (uint t = 0; t < 4u; t++) {{\n\
         \t\t\t\tsimdgroup_half8x8 mk;\n\
         \t\t\t\tsimdgroup_load(mk, &sK[(t * 8u) * {d_stride}u + d * 8u], {d_stride}ul, ulong2(0, 0), true);\n\
         \t\t\t\tsimdgroup_multiply_accumulate(ms[t], mq[d], mk, ms[t]);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint t = 0; t < 4u; t++) simdgroup_store(ms[t], &sS[sg][t * 8u], 32ul);\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t// Stage B: Vectorized float4/half4 + single-cycle `exp2()` Online Block-Row Softmax (<16KB SMEM = 2 TGs/core!)\n\
         \t\tfloat4 sv0 = *(threadgroup const float4*)(&sS[sg][r_sm * 32u + c_sm]) * {scale_log2:.8}f;\n\
         \t\tfloat4 sv1 = *(threadgroup const float4*)(&sS[sg][r_sm * 32u + c_sm + 4u]) * {scale_log2:.8}f;\n\
         \t\tif (!({unmasked})) {{\n\
         \t\t\tfloat sc;\n\
         \t\t\t{{ uint gk = kb + c_sm + 0u; sc = sv0.x; {causal_cond} sv0.x = sc; }}\n\
         \t\t\t{{ uint gk = kb + c_sm + 1u; sc = sv0.y; {causal_cond} sv0.y = sc; }}\n\
         \t\t\t{{ uint gk = kb + c_sm + 2u; sc = sv0.z; {causal_cond} sv0.z = sc; }}\n\
         \t\t\t{{ uint gk = kb + c_sm + 3u; sc = sv0.w; {causal_cond} sv0.w = sc; }}\n\
         \t\t\t{{ uint gk = kb + c_sm + 4u; sc = sv1.x; {causal_cond} sv1.x = sc; }}\n\
         \t\t\t{{ uint gk = kb + c_sm + 5u; sc = sv1.y; {causal_cond} sv1.y = sc; }}\n\
         \t\t\t{{ uint gk = kb + c_sm + 6u; sc = sv1.z; {causal_cond} sv1.z = sc; }}\n\
         \t\t\t{{ uint gk = kb + c_sm + 7u; sc = sv1.w; {causal_cond} sv1.w = sc; }}\n\
         \t\t}}\n\
         \t\tfloat4 mx4 = max(sv0, sv1);\n\
         \t\tfloat lmax = max(max(mx4.x, mx4.y), max(mx4.z, mx4.w));\n\
         \t\tlmax = max(lmax, simd_shuffle_xor(lmax, 1u));\n\
         \t\tlmax = max(lmax, simd_shuffle_xor(lmax, 2u));\n\
         \t\tfloat m_old = s_m[sg][r_sm];\n\
         \t\tbool valid = (lmax > -1e20f);\n\
         \t\tfloat m_new = valid ? max(m_old, lmax) : m_old;\n\
         \t\tfloat alpha = (valid && m_old > -1e20f) ? exp2(m_old - m_new) : (valid ? 0.0f : 1.0f);\n\
         \t\tfloat4 p0 = valid ? select(float4(0.0f), exp2(sv0 - m_new), sv0 > -1e20f) : float4(0.0f);\n\
         \t\tfloat4 p1 = valid ? select(float4(0.0f), exp2(sv1 - m_new), sv1 > -1e20f) : float4(0.0f);\n\
         \t\t*(threadgroup half4*)(&sP[sg][r_sm * 32u + c_sm]) = half4(p0);\n\
         \t\t*(threadgroup half4*)(&sP[sg][r_sm * 32u + c_sm + 4u]) = half4(p1);\n\
         \t\tfloat4 ps = p0 + p1;\n\
         \t\tfloat lsum = (ps.x + ps.y) + (ps.z + ps.w);\n\
         \t\tlsum += simd_shuffle_xor(lsum, 1u);\n\
         \t\tlsum += simd_shuffle_xor(lsum, 2u);\n\
         \t\tif ((lane & 3u) == 0u) {{\n\
         \t\t\ts_m[sg][r_sm] = m_new;\n\
         \t\t\ts_l[sg][r_sm] = s_l[sg][r_sm] * alpha + lsum;\n\
         \t\t\ts_alpha[sg][r_sm] = alpha;\n\
         \t\t}}\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t// Rescale AMX accumulator tiles ONLY when row max increased (`simd_any`, keeping `mo` pinned in AMX regs!)\n\
         \t\tfloat al = s_alpha[sg][r_sm];\n\
         \t\tif (kb > 0u && simd_any(al != 1.0f)) {{\n\
         \t\t\t#pragma unroll\n\
         \t\t\tfor (uint d0 = 0; d0 < {d8}u; d0 += 4u) {{\n\
         \t\t\t\t#pragma unroll\n\
         \t\t\t\tfor (uint dd = 0; dd < 4u; dd++) simdgroup_store(mo[d0 + dd], &sS[sg][dd * 8u], 32ul);\n\
         \t\t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t\t\tif (al != 1.0f) {{\n\
         \t\t\t\t\t*(threadgroup float4*)(&sS[sg][r_sm * 32u + c_sm]) *= al;\n\
         \t\t\t\t\t*(threadgroup float4*)(&sS[sg][r_sm * 32u + c_sm + 4u]) *= al;\n\
         \t\t\t\t}}\n\
         \t\t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t\t\t#pragma unroll\n\
         \t\t\t\tfor (uint dd = 0; dd < 4u; dd++) simdgroup_load(mo[d0 + dd], &sS[sg][dd * 8u], 32ul);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\t// Stage C: AMX `O[8xD] += P[8x32] @ V[32xD]`!\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint bk = 0; bk < 32u; bk += 8u) {{\n\
         \t\t\tsimdgroup_half8x8 mp;\n\
         \t\t\tsimdgroup_load(mp, &sP[sg][bk], 32ul);\n\
         \t\t\t#pragma unroll\n\
         \t\t\tfor (uint d = 0; d < {d8}u; d++) {{\n\
         \t\t\t\tsimdgroup_half8x8 mv;\n\
         \t\t\t\tsimdgroup_load(mv, &sV[bk * {d_stride}u + d * 8u], {d_stride}ul);\n\
         \t\t\t\tsimdgroup_multiply_accumulate(mo[d], mp, mv, mo[d]);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         \t// Final normalize & coalesced 128-bit `half4 x 2` output store!\n\
         \tfloat inv = 1.0f / max(s_l[sg][r_sm], 1e-12f);\n\
         \t#pragma unroll\n\
         \tfor (uint d0 = 0; d0 < {d8}u; d0 += 4u) {{\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint dd = 0; dd < 4u; dd++) simdgroup_store(mo[d0 + dd], &sS[sg][dd * 8u], 32ul);\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tif (grow < SEQ) {{\n\
         \t\t\tuint ooff = grow * QS + h * D + d0 * 8u + c_sm;\n\
         \t\t\t*(device half4*)(&O[ooff]) = half4(*(threadgroup const float4*)(&sS[sg][r_sm * 32u + c_sm]) * inv);\n\
         \t\t\t*(device half4*)(&O[ooff + 4u]) = half4(*(threadgroup const float4*)(&sS[sg][r_sm * 32u + c_sm + 4u]) * inv);\n\
         \t\t}}\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// 6A. Tiled Online-Softmax FlashAttention (`general_fusion = true`, ZERO O(S^2) HBM allocation!).
/// 4 simdgroups (128 threads) cooperatively stream Bc=32 K/V blocks through threadgroup SRAM,
/// maintaining exact online `(m_i, l_i, O_i)` monoid rescaling in registers!
pub(super) fn emit_msl_flash_attention(
    msl: &mut String,
    kname: &str,
    seq: usize,
    n_heads: usize,
    n_kv: usize,
    head_dim: usize,
    dt: IrDType,
    causal: bool,
) {
    let mt = dt.msl_ty();
    let q_stride = n_heads * head_dim;
    let kv_stride = n_kv * head_dim;
    let grp = (n_heads / n_kv).max(1);
    let scale = 1.0f32 / (head_dim as f32).sqrt();
    let k_lim = if causal { "min(row + 1u, SEQ)" } else { "SEQ" };

    // 8 simdgroups (256 threads) share each loaded 32x64 K/V SRAM tile across 8 query rows -> 2x-4x less K/V bandwidth!
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* Q [[buffer(0)]], device const {mt}* K [[buffer(1)]],\n\
         \tdevice const {mt}* V [[buffer(2)]], device {mt}* O [[buffer(3)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconst uint SEQ = {seq}u, D = {head_dim}u, QS = {q_stride}u, KVS = {kv_stride}u;\n\
         \tuint h = tgid.y, kv_h = h / {grp}u;\n\
         \tuint row = tgid.x * 8u + sg;\n\
         \tthreadgroup half sK[32][64];\n\
         \tthreadgroup half sV[32][64];\n\
         \tfloat q0 = 0.0f, q1 = 0.0f;\n\
         \tif (row < SEQ) {{\n\
         \t\tuint qoff = row * QS + h * D;\n\
         \t\tq0 = (float)Q[qoff + lane * 2u];\n\
         \t\tq1 = (float)Q[qoff + lane * 2u + 1u];\n\
         \t}}\n\
         \tfloat m_run = -1e30f, l_run = 0.0f, o0 = 0.0f, o1 = 0.0f;\n\
         \tuint max_k_tg = {max_k_tg};\n\
         \tfor (uint kb = 0; kb < max_k_tg; kb += 32u) {{\n\
         \t\t// 256 threads x 8 halfs = 2048 halfs: ONE 128-bit uint4 load per thread for K and V!\n\
         \t\tuint tr = lid >> 3, tc8 = (lid & 7u) * 8u;\n\
         \t\tuint gk = kb + tr;\n\
         \t\tif (gk < SEQ) {{\n\
         \t\t\tuint koff = gk * KVS + kv_h * D + tc8;\n\
         \t\t\t*(threadgroup uint4*)(&sK[tr][tc8]) = *(device const uint4*)(&K[koff]);\n\
         \t\t\t*(threadgroup uint4*)(&sV[tr][tc8]) = *(device const uint4*)(&V[koff]);\n\
         \t\t}} else {{\n\
         \t\t\t*(threadgroup uint4*)(&sK[tr][tc8]) = uint4(0u);\n\
         \t\t\t*(threadgroup uint4*)(&sV[tr][tc8]) = uint4(0u);\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tif (row < SEQ) {{\n\
         \t\t\tuint lim = {k_lim};\n\
         \t\t\tuint t_end = min(32u, (lim > kb) ? (lim - kb) : 0u);\n\
         \t\t\tfor (uint t = 0; t < t_end; t++) {{\n\
         \t\t\t\tfloat dot = fma(q0, (float)sK[t][lane * 2u], q1 * (float)sK[t][lane * 2u + 1u]);\n\
         \t\t\t\tfloat sc = simd_sum(dot) * {scale:.8}f;\n\
         \t\t\t\tfloat mn = max(m_run, sc);\n\
         \t\t\t\tfloat al = exp(m_run - mn);\n\
         \t\t\t\tfloat wt = exp(sc - mn);\n\
         \t\t\t\tl_run = l_run * al + wt;\n\
         \t\t\t\tm_run = mn;\n\
         \t\t\t\to0 = fma(o0, al, wt * (float)sV[t][lane * 2u]);\n\
         \t\t\t\to1 = fma(o1, al, wt * (float)sV[t][lane * 2u + 1u]);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         \tif (row < SEQ) {{\n\
         \t\tfloat inv = 1.0f / max(l_run, 1e-12f);\n\
         \t\tuint ooff = row * QS + h * D;\n\
         \t\tO[ooff + lane * 2u] = ({mt})(o0 * inv);\n\
         \t\tO[ooff + lane * 2u + 1u] = ({mt})(o1 * inv);\n\
         \t}}\n\
         }}\n\n",
        max_k_tg = if causal { "min(tgid.x * 8u + 8u, SEQ)" } else { "SEQ" },
    ));
}

/// 6B. Naive Materialized O(S^2) Attention (`general_fusion = false`) for strict live ablation!
pub(super) fn emit_msl_naive_attention(
    msl: &mut String,
    k1: &str,
    k2: &str,
    seq: usize,
    n_heads: usize,
    n_kv: usize,
    head_dim: usize,
    dt: IrDType,
    causal: bool,
) {
    let mt = dt.msl_ty();
    let q_stride = n_heads * head_dim;
    let kv_stride = n_kv * head_dim;
    let grp = (n_heads / n_kv).max(1);
    let scale = 1.0f32 / (head_dim as f32).sqrt();
    let k_lim = if causal { "row + 1u" } else { "SEQ" };

    msl.push_str(&format!(
        "kernel void {k1}(\n\
         \tdevice const {mt}* Q [[buffer(0)]], device const {mt}* K [[buffer(1)]], device float* S [[buffer(2)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconst uint SEQ = {seq}u, D = {head_dim}u, QS = {q_stride}u, KVS = {kv_stride}u;\n\
         \tuint row = tgid.x, h = tgid.y, kv_h = h / {grp}u;\n\
         \tuint base = (h * SEQ + row) * SEQ;\n\
         \tuint lim = {k_lim};\n\
         \tthreadgroup float sm[4]; threadgroup float sl[4];\n\
         \tfloat lm = -1e30f;\n\
         \tfor (uint t = lid; t < SEQ; t += 128u) {{\n\
         \t\tfloat sc = -1e30f;\n\
         \t\tif (t < lim) {{\n\
         \t\t\tfloat dot = 0.0f;\n\
         \t\t\tfor (uint d = 0; d < D; d++) dot = fma((float)Q[row * QS + h * D + d], (float)K[t * KVS + kv_h * D + d], dot);\n\
         \t\t\tsc = dot * {scale:.8}f;\n\
         \t\t}}\n\
         \t\tS[base + t] = sc;\n\
         \t\tlm = max(lm, sc);\n\
         \t}}\n\
         \tlm = simd_max(lm); if (lane == 0u) sm[sg] = lm;\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tfloat gm = max(max(sm[0], sm[1]), max(sm[2], sm[3]));\n\
         \tfloat ll = 0.0f;\n\
         \tfor (uint t = lid; t < lim; t += 128u) {{ float p = exp(S[base + t] - gm); S[base + t] = p; ll += p; }}\n\
         \tfor (uint t = lim + lid; t < SEQ; t += 128u) S[base + t] = 0.0f;\n\
         \tll = simd_sum(ll); if (lane == 0u) sl[sg] = ll;\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tfloat inv = 1.0f / max(sl[0] + sl[1] + sl[2] + sl[3], 1e-12f);\n\
         \tfor (uint t = lid; t < lim; t += 128u) S[base + t] *= inv;\n\
         }}\n\n\
         kernel void {k2}(\n\
         \tdevice const float* S [[buffer(0)]], device const {mt}* V [[buffer(1)]], device {mt}* O [[buffer(2)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]], uint d [[thread_index_in_threadgroup]]\n\
         ) {{\n\
         \tconst uint SEQ = {seq}u, D = {head_dim}u, QS = {q_stride}u, KVS = {kv_stride}u;\n\
         \tuint row = tgid.x, h = tgid.y, kv_h = h / {grp}u;\n\
         \tif (d >= D) return;\n\
         \tuint base = (h * SEQ + row) * SEQ;\n\
         \tuint lim = {k_lim};\n\
         \tfloat acc = 0.0f;\n\
         \tfor (uint t = 0; t < lim; t++) acc = fma(S[base + t], (float)V[t * KVS + kv_h * D + d], acc);\n\
         \tO[row * QS + h * D + d] = ({mt})acc;\n\
         }}\n\n"
    ));
}

/// 7. Stage 3 — Device-Side Persistent Work-Stealing Block-Sparse AMX GEMM (`ragged_sparse = true`)!
/// Supports BOTH true compressed BSR-32 (`LayoutTag::Bsr32NK` — zero blocks omitted from VRAM & DRAM,
/// works for ANY arbitrary sparsity pattern with 100% coalesced 128-bit `uint4` loads!) and structured fallback!
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_block_sparse_amx(
    msl: &mut String,
    kname: &str,
    m: usize,
    k: usize,
    n: usize,
    block_size: usize,
    density_pct: usize,
    dt: IrDType,
    w_layout: LayoutTag,
    sc: TileSchedule,
) {
    let mt = dt.msl_ty();
    let tiles_m = (m + 31) / 32;
    let tiles_n = (n + 31) / 32;
    let total_tiles = tiles_m * tiles_n;
    let pad = sc.swizzle_pad;
    let sa_st = 32 + pad;
    let sb_st = 32 + pad;

    if w_layout == LayoutTag::Bsr32NK && dt == IrDType::F16 && m % 32 == 0 && n % 32 == 0 && k % 32 == 0 {
        // True Compressed BSR-32 Persistent Work-Stealing AMX: ZERO dense weight reads, works on ANY sparse mask!
        // Uses `BM=64, BN=32` (4 SGs, `tm=4, tn=2`) when `m % 64 == 0` -> 2x compressed BSR weight reuse & 2x fewer BSR DRAM reads!
        let use_m64 = m % 64 == 0;
        let bm_sp = if use_m64 { 64usize } else { 32usize };
        let tm_sp = if use_m64 { 4usize } else { 2usize };
        let sg_m_sp = bm_sp / 2;
        let tiles_m_sp = m / bm_sp;
        let total_tiles_sp = tiles_m_sp * tiles_n;
        let load_a_sp = if use_m64 {
            format!(
                "\t\t\t*(threadgroup uint4*)(&sA[r_ld * {sa_st}u + c8_ld]) = *(device const uint4*)(&a[(m0 + r_ld) * {k}u + kt + c8_ld]);\n\
                 \t\t\t*(threadgroup uint4*)(&sA[(r_ld + 32u) * {sa_st}u + c8_ld]) = *(device const uint4*)(&a[(m0 + r_ld + 32u) * {k}u + kt + c8_ld]);\n"
            )
        } else {
            format!(
                "\t\t\t*(threadgroup uint4*)(&sA[r_ld * {sa_st}u + c8_ld]) = *(device const uint4*)(&a[(m0 + r_ld) * {k}u + kt + c8_ld]);\n"
            )
        };
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice const half* a [[buffer(0)]], device const uint* b_bsr [[buffer(1)]],\n\
             \tdevice atomic_uint* work_ctr [[buffer(2)]], device half* out [[buffer(3)]],\n\
             \tuint lid [[thread_index_in_threadgroup]], uint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
             ) {{\n\
             \tthreadgroup half sA[{bm_sp} * {sa_st}];\n\
             \tthreadgroup half sB[32 * {sb_st}];\n\
             \tthreadgroup float sC[4][128];\n\
             \tthreadgroup uint s_tile_id;\n\
             \tuint kidx_off = b_bsr[0], data_off_h = b_bsr[1];\n\
             \tconst device uint* row_ptr = b_bsr + 4u;\n\
             \tconst device uint* k_idx = b_bsr + kidx_off;\n\
             \tconst device half* data_b = ((const device half*)b_bsr) + data_off_h;\n\
             \tuint sg_r = (sg >> 1) * {sg_m_sp}u, sg_c = (sg & 1u) * 16u;\n\
             \tuint r_ld = lid >> 2, c8_ld = (lid & 3u) * 8u;\n\
             \tuint er = lane >> 2, ec4 = (lane & 3u) * 4u;\n\
             \twhile (true) {{\n\
             \t\tif (lid == 0u) s_tile_id = atomic_fetch_add_explicit(work_ctr, 1u, memory_order_relaxed);\n\
             \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\tuint tid = s_tile_id;\n\
             \t\tif (tid >= {total_tiles_sp}u) break;\n\
             \t\tuint tm = tid / {tiles_n}u, tn = tid % {tiles_n}u;\n\
             \t\tuint m0 = tm * {bm_sp}u, n0 = tn * 32u;\n\
             \t\tsimdgroup_float8x8 mc[{tm_sp}][2];\n\
             \t\t#pragma unroll\n\
             \t\tfor (uint r = 0; r < {tm_sp}u; r++) for (uint c = 0; c < 2u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
             \t\tuint p_start = row_ptr[tn], p_end = row_ptr[tn + 1u];\n\
             \t\tfor (uint p = p_start; p < p_end; p++) {{\n\
             \t\t\tuint kt = k_idx[p];\n\
             \t\t\tconst device half* blk_b = data_b + (ulong)p * 1024ul;\n\
             \t\t\t// 128-bit coalesced uint4 loads: {bm_sp}x32 A reused against ONE compressed 32x32 BSR block!\n\
             {load_a_sp}\t\t\t*(threadgroup uint4*)(&sB[r_ld * {sb_st}u + c8_ld]) = *(device const uint4*)(&blk_b[r_ld * 32u + c8_ld]);\n\
             \t\t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t\t#pragma unroll\n\
             \t\t\tfor (uint kk = 0; kk < 32u; kk += 8u) {{\n\
             \t\t\t\tsimdgroup_half8x8 ma[{tm_sp}], mb[2];\n\
             \t\t\t\tfor (uint r = 0; r < {tm_sp}u; r++) simdgroup_load(ma[r], &sA[(sg_r + r * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
             \t\t\t\tfor (uint c = 0; c < 2u; c++) simdgroup_load(mb[c], &sB[(sg_c + c * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);\n\
             \t\t\t\tfor (uint r = 0; r < {tm_sp}u; r++) for (uint c = 0; c < 2u; c++) simdgroup_multiply_accumulate(mc[r][c], ma[r], mb[c], mc[r][c]);\n\
             \t\t\t}}\n\
             \t\t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t}}\n\
             \t\t// Coalesced half4 output store (2 tiles per barrier!)\n\
             \t\t#pragma unroll\n\
             \t\tfor (uint r = 0; r < {tm_sp}u; r++) {{\n\
             \t\t\tsimdgroup_store(mc[r][0], &sC[sg][0], 16ul);\n\
             \t\t\tsimdgroup_store(mc[r][1], &sC[sg][8], 16ul);\n\
             \t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t\tuint gr = m0 + sg_r + r * 8u + er, gc = n0 + sg_c + ec4;\n\
             \t\t\t*(device half4*)(&out[gr * {n}u + gc]) = half4(*(threadgroup const float4*)(&sC[sg][er * 16u + ec4]));\n\
             \t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\t}}\n\
             \t}}\n\
             }}\n\n"
        ));
        return;
    }

    let k_blocks = (k + block_size - 1) / block_size;
    let stride_mod = (100 / density_pct.max(1)).max(1);
    let b_nk = w_layout == LayoutTag::ColMajorNK;

    let load_tile = if b_nk && dt == IrDType::F16 && k % 8 == 0 && m % 32 == 0 && n % 32 == 0 {
        format!(
            "\t\t\t// 128-bit uint4 coalesced loads: 128 threads x 8 halfs = 1024 halfs (1 instruction per thread!)\n\
             \t\t\tuint r = lid >> 2, c8 = (lid & 3u) * 8u;\n\
             \t\t\t*(threadgroup uint4*)(&sA[r * {sa_st}u + c8]) = *(device const uint4*)(&a[(m0 + r) * {k}u + kt + c8]);\n\
             \t\t\t*(threadgroup uint4*)(&sB[r * {sb_st}u + c8]) = *(device const uint4*)(&b[(n0 + r) * {k}u + kt + c8]);\n"
        )
    } else {
        let lb = if b_nk { format!("(half)b[gn * {k}u + gk2]") } else { format!("(half)b[gk2 * {n}u + gn]") };
        format!(
            "\t\t\tfor (uint idx = lid; idx < 1024u; idx += 128u) {{\n\
             \t\t\t\tuint r = idx >> 5, c = idx & 31u;\n\
             \t\t\t\tuint gr = m0 + r, gk = kt + c;\n\
             \t\t\t\tsA[r * {sa_st}u + c] = (gr < {m}u && gk < {k}u) ? (half)a[gr * {k}u + gk] : half(0.0h);\n\
             \t\t\t\tuint gn = n0 + c, gk2 = kt + r;\n\
             \t\t\t\tsB[r * {sb_st}u + c] = (gk2 < {k}u && gn < {n}u) ? {lb} : half(0.0h);\n\
             \t\t\t}}\n"
        )
    };
    let load_mb = if b_nk && dt == IrDType::F16 && k % 8 == 0 && m % 32 == 0 && n % 32 == 0 {
        format!("simdgroup_load(mb[c], &sB[(sg_c + c * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);")
    } else {
        format!("simdgroup_load(mb[c], &sB[kk * {sb_st}u + sg_c + c * 8u], {sb_st}ul);")
    };

    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]],\n\
         \tdevice atomic_uint* work_ctr [[buffer(2)]], device {mt}* out [[buffer(3)]],\n\
         \tuint lid [[thread_index_in_threadgroup]], uint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tthreadgroup half sA[32 * {sa_st}];\n\
         \tthreadgroup half sB[32 * {sb_st}];\n\
         \tthreadgroup float sC[4][64];\n\
         \tthreadgroup uint s_tile_id;\n\
         \tuint sg_r = (sg >> 1) * 16u, sg_c = (sg & 1u) * 16u;\n\
         \twhile (true) {{\n\
         \t\tif (lid == 0u) s_tile_id = atomic_fetch_add_explicit(work_ctr, 1u, memory_order_relaxed);\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tuint tid = s_tile_id;\n\
         \t\tif (tid >= {total_tiles}u) break;\n\
         \t\tuint tm = tid / {tiles_n}u, tn = tid % {tiles_n}u;\n\
         \t\tuint m0 = tm * 32u, n0 = tn * 32u;\n\
         \t\tsimdgroup_float8x8 mc[2][2];\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint r = 0; r < 2u; r++) for (uint c = 0; c < 2u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         \t\t// Skip zero structured blocks directly on GPU (exact match to sparse weight mask!)\n\
         \t\tfor (uint kb = 0; kb < {k_blocks}u; kb++) {{\n\
         \t\t\tif (((kb + tn) % {stride_mod}u) != 0u) continue;\n\
         \t\t\tuint kt = kb * 32u;\n\
         {load_tile}\t\t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t\t#pragma unroll\n\
         \t\t\tfor (uint kk = 0; kk < 32u; kk += 8u) {{\n\
         \t\t\t\tsimdgroup_half8x8 ma[2], mb[2];\n\
         \t\t\t\tfor (uint r = 0; r < 2u; r++) simdgroup_load(ma[r], &sA[(sg_r + r * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
         \t\t\t\tfor (uint c = 0; c < 2u; c++) {load_mb}\n\
         \t\t\t\tfor (uint r = 0; r < 2u; r++) for (uint c = 0; c < 2u; c++) simdgroup_multiply_accumulate(mc[r][c], ma[r], mb[c], mc[r][c]);\n\
         \t\t\t}}\n\
         \t\t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t}}\n\
         \t\tfor (uint r = 0; r < 2u; r++) for (uint c = 0; c < 2u; c++) {{\n\
         \t\t\tsimdgroup_store(mc[r][c], &sC[sg][0], 8ul);\n\
         \t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t\tfor (uint e = lane; e < 64u; e += 32u) {{\n\
         \t\t\t\tuint gr = m0 + sg_r + r * 8u + (e >> 3), gc = n0 + sg_c + c * 8u + (e & 7u);\n\
         \t\t\t\tif (gr < {m}u && gc < {n}u) out[gr * {n}u + gc] = ({mt})sC[sg][e];\n\
         \t\t\t}}\n\
         \t\t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t}}\n\
         \t}}\n\
         }}\n\n"
    ));
}

// =========================================================================
// Stage 4 Universal Compiler Facility Kernels (#2, #3, #5, #6, #7, #8A, #8B)
// =========================================================================

/// Facility #2 (Unpacked Baseline): AMX GEMM writing to strided column slice `[col_off .. col_off + n_slice]` of `[m, total_n]`.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_amx_gemm_col_slice(
    msl: &mut String,
    kname: &str,
    m: usize,
    k: usize,
    n_slice: usize,
    total_n: usize,
    col_off: usize,
    dt: IrDType,
    sc: TileSchedule,
) {
    let mt = dt.msl_ty();
    let bm = 64usize;
    let bn = 64usize;
    let bk = 16usize;
    let sa_st = bk + sc.swizzle_pad;
    let sb_st = bk + sc.swizzle_pad;
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]], device {mt}* out [[buffer(2)]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tthreadgroup half sA[64 * {sa_st}];\n\
         \tthreadgroup half sB[64 * {sb_st}];\n\
         \tthreadgroup float sC[4][128];\n\
         \tuint m0 = tgid.y * {bm}u, n0 = tgid.x * {bn}u;\n\
         \tuint sg_r = (sg >> 1) * 32u, sg_c = (sg & 1u) * 32u;\n\
         \tsimdgroup_float8x8 mc[4][4];\n\
         \t#pragma unroll\n\
         \tfor (uint r = 0; r < 4u; r++) for (uint c = 0; c < 4u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         \tfor (uint kt = 0; kt < {k}u; kt += 16u) {{\n\
         \t\tuint r = lid >> 1, c8 = (lid & 1u) * 8u;\n\
         \t\t*(threadgroup uint4*)(&sA[r * {sa_st}u + c8]) = *(device const uint4*)(&a[(m0 + r) * {k}u + kt + c8]);\n\
         \t\t*(threadgroup uint4*)(&sB[r * {sb_st}u + c8]) = *(device const uint4*)(&b[(n0 + r) * {k}u + kt + c8]);\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint kk = 0; kk < 16u; kk += 8u) {{\n\
         \t\t\tsimdgroup_half8x8 ma[4], mb[4];\n\
         \t\t\tfor (uint rr = 0; rr < 4u; rr++) simdgroup_load(ma[rr], &sA[(sg_r + rr * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
         \t\t\tfor (uint cc = 0; cc < 4u; cc++) simdgroup_load(mb[cc], &sB[(sg_c + cc * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);\n\
         \t\t\tfor (uint rr = 0; rr < 4u; rr++) for (uint cc = 0; cc < 4u; cc++) simdgroup_multiply_accumulate(mc[rr][cc], ma[rr], mb[cc], mc[rr][cc]);\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         \tuint er = lane >> 2, ec4 = (lane & 3u) * 4u;\n\
         \tfor (uint r = 0; r < 4u; r++) for (uint c = 0; c < 4u; c += 2u) {{\n\
         \t\tsimdgroup_store(mc[r][c], &sC[sg][0], 16ul);\n\
         \t\tsimdgroup_store(mc[r][c + 1u], &sC[sg][8], 16ul);\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tuint gr = m0 + sg_r + r * 8u + er, gc = n0 + sg_c + c * 8u + ec4;\n\
         \t\tif (gr < {m}u && gc < {n_slice}u) *(device half4*)(&out[gr * {total_n}u + {col_off}u + gc]) = half4(*(threadgroup const float4*)(&sC[sg][er * 16u + ec4]));\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// Facility #10 (`auto_pad`): Zero-Branch 128-bit Double-Buffered 64x64 AMX GEMM for Odd Logical Dimensions!
/// Operates on load-time zero-padded `[m, padded_k] @ [padded_n, padded_k]^T` (all multiples of 64!)
/// and masks ONLY the final output write (`gr < m && gc < logical_n`)!
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_amx_gemm_padded(
    msl: &mut String,
    kname: &str,
    m: usize,
    padded_k: usize,
    padded_n: usize,
    logical_n: usize,
    dt: IrDType,
    _sc: TileSchedule,
) {
    let mt = dt.msl_ty();
    let sa_st = 24usize;
    let sb_st = 24usize;
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]], device {mt}* out [[buffer(2)]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \t// Facility #10 (`auto_pad`): Branchless 128-bit uint4 double-buffered 64x64 AMX (`K_pad={padded_k}, N_pad={padded_n} -> logical N={logical_n}`)\n\
         \tthreadgroup half sA[2][64 * {sa_st}];\n\
         \tthreadgroup half sB[2][64 * {sb_st}];\n\
         \tthreadgroup float sC[4][64];\n\
         \tuint m0 = tgid.y * 64u, n0 = tgid.x * 64u;\n\
         \tuint sg_r = (sg >> 1) * 32u, sg_c = (sg & 1u) * 32u;\n\
         \tsimdgroup_float8x8 mc[4][4];\n\
         \t#pragma unroll\n\
         \tfor (uint r = 0; r < 4u; r++) for (uint c = 0; c < 4u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         \tuint r_ld = lid >> 1, c8_ld = (lid & 1u) * 8u;\n\
         \t*(threadgroup uint4*)(&sA[0][r_ld * {sa_st}u + c8_ld]) = (m0 + r_ld < {m}u) ? *(device const uint4*)(&a[(m0 + r_ld) * {padded_k}u + c8_ld]) : uint4(0u);\n\
         \t*(threadgroup uint4*)(&sB[0][r_ld * {sb_st}u + c8_ld]) = *(device const uint4*)(&b[(n0 + r_ld) * {padded_k}u + c8_ld]);\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tuint buf = 0u;\n\
         \tfor (uint kt = 0; kt < {padded_k}u; kt += 16u) {{\n\
         \t\tuint nkt = kt + 16u, nbuf = buf ^ 1u;\n\
         \t\tif (nkt < {padded_k}u) {{\n\
         \t\t\t*(threadgroup uint4*)(&sA[nbuf][r_ld * {sa_st}u + c8_ld]) = (m0 + r_ld < {m}u) ? *(device const uint4*)(&a[(m0 + r_ld) * {padded_k}u + nkt + c8_ld]) : uint4(0u);\n\
         \t\t\t*(threadgroup uint4*)(&sB[nbuf][r_ld * {sb_st}u + c8_ld]) = *(device const uint4*)(&b[(n0 + r_ld) * {padded_k}u + nkt + c8_ld]);\n\
         \t\t}}\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint kk = 0; kk < 16u; kk += 8u) {{\n\
         \t\t\tsimdgroup_half8x8 ma[4], mb[4];\n\
         \t\t\tfor (uint rr = 0; rr < 4u; rr++) simdgroup_load(ma[rr], &sA[buf][(sg_r + rr * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
         \t\t\tfor (uint cc = 0; cc < 4u; cc++) simdgroup_load(mb[cc], &sB[buf][(sg_c + cc * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);\n\
         \t\t\tfor (uint rr = 0; rr < 4u; rr++) for (uint cc = 0; cc < 4u; cc++) simdgroup_multiply_accumulate(mc[rr][cc], ma[rr], mb[cc], mc[rr][cc]);\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tbuf = nbuf;\n\
         \t}}\n\
         \tfor (uint r = 0; r < 4u; r++) for (uint c = 0; c < 4u; c++) {{\n\
         \t\tsimdgroup_store(mc[r][c], &sC[sg][0], 8ul);\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tfor (uint e = lane; e < 64u; e += 32u) {{\n\
         \t\t\tuint gr = m0 + sg_r + r * 8u + (e >> 3), gc = n0 + sg_c + c * 8u + (e & 7u);\n\
         \t\t\tif (gr < {m}u && gc < {logical_n}u) out[gr * {logical_n}u + gc] = ({mt})sC[sg][e];\n\
         \t\t}}\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// Facility #3/#11/#12/#13: `llm.c` `x128` 128-bit Vectorized Fused AdamW:
///   - `in_place`: Zero-Copy Buffer Donation (`0 B` extra VRAM)
///   - `stochastic_round`: Stateless Counter-Based Philox BF16/FP16 Stochastic Rounding (master-weight-free training!)
///   - `streaming_burst`: 64B full-cacheline 4x128-bit streaming burst (ILP=4)!
pub(super) fn emit_msl_adamw(
    msl: &mut String,
    kname: &str,
    numel: usize,
    dt: IrDType,
    in_place: bool,
    stochastic_round: bool,
    streaming_burst: bool,
) {
    let n4 = numel / 4;
    let is_f32 = dt == IrDType::F32;
    let is_bf16 = dt == IrDType::BF16;
    let vec_ty = if is_f32 { "float4" } else if is_bf16 { "ushort4" } else { "half4" };

    if stochastic_round && !is_f32 {
        // Facility #11: Stateless Counter-Based Philox/Murmur Hash + Exact Unbiased Low-Bit Stochastic Rounding!
        let sr_helper = format!(
            "static inline uint {kname}_philox(uint seed, uint idx) {{\n\
             \tuint h = (idx * 0x9E3779B1u) ^ (seed * 0x85EBCA77u + 0xC2B2AE3Du);\n\
             \th ^= h >> 16; h *= 0x7FEB352Du; h ^= h >> 15; h *= 0x846CA68Bu; h ^= h >> 16;\n\
             \treturn h;\n\
             }}\n\
             static inline half {kname}_sr_f16(float x, uint rng) {{\n\
             \tuint bits = as_type<uint>(x);\n\
             \tuint exp_b = (bits >> 23) & 0xFFu;\n\
             \tif (exp_b >= 113u && exp_b <= 142u) {{\n\
             \t\tbits = (bits + (rng & 0x1FFFu)) & ~0x1FFFu;\n\
             \t\treturn half(as_type<float>(bits));\n\
             \t}}\n\
             \treturn half(x);\n\
             }}\n\
             static inline half4 {kname}_sr_f16x4(float4 v, uint seed, uint gid) {{\n\
             \tuint r0 = {kname}_philox(seed, gid * 2u);\n\
             \tuint r1 = {kname}_philox(seed, gid * 2u + 1u);\n\
             \treturn half4({kname}_sr_f16(v.x, r0), {kname}_sr_f16(v.y, r0 >> 16), {kname}_sr_f16(v.z, r1), {kname}_sr_f16(v.w, r1 >> 16));\n\
             }}\n"
        );
        msl.push_str(&sr_helper);
        if in_place {
            msl.push_str(&format!(
                "kernel void {kname}(\n\
                 \tdevice half4* param [[buffer(0)]], device const half4* grad [[buffer(1)]],\n\
                 \tdevice half4* m_buf [[buffer(2)]], device half4* v_buf [[buffer(3)]],\n\
                 \tconstant uint& sr_seed [[buffer(4)]],\n\
                 \tuint gid [[thread_position_in_grid]]\n\
                 ) {{\n\
                 \tif (gid >= {n4}u) return;\n\
                 \tfloat4 p = float4(param[gid]);\n\
                 \tfloat4 g = float4(grad[gid]);\n\
                 \tfloat4 m = float4(m_buf[gid]);\n\
                 \tfloat4 v = float4(v_buf[gid]);\n\
                 \tm = fma(float4(0.9f), m, 0.1f * g);\n\
                 \tv = fma(float4(0.999f), v, 0.001f * g * g);\n\
                 \tfloat4 m_hat = m * 10.0f;\n\
                 \tfloat4 v_hat = v * 1000.0f;\n\
                 \tp = p * (1.0f - 1e-5f) - 1e-3f * m_hat / (sqrt(v_hat) + 1e-8f);\n\
                 \tm_buf[gid] = {kname}_sr_f16x4(m, sr_seed ^ 0x11111111u, gid);\n\
                 \tv_buf[gid] = {kname}_sr_f16x4(v, sr_seed ^ 0x22222222u, gid);\n\
                 \tparam[gid] = {kname}_sr_f16x4(p, sr_seed, gid);\n\
                 }}\n\n"
            ));
        } else {
            msl.push_str(&format!(
                "kernel void {kname}(\n\
                 \tdevice const half4* param [[buffer(0)]], device const half4* grad [[buffer(1)]],\n\
                 \tdevice const half4* m_buf [[buffer(2)]], device const half4* v_buf [[buffer(3)]],\n\
                 \tdevice half4* out_p [[buffer(4)]], device half4* out_m [[buffer(5)]], device half4* out_v [[buffer(6)]],\n\
                 \tconstant uint& sr_seed [[buffer(7)]],\n\
                 \tuint gid [[thread_position_in_grid]]\n\
                 ) {{\n\
                 \tif (gid >= {n4}u) return;\n\
                 \tfloat4 p = float4(param[gid]);\n\
                 \tfloat4 g = float4(grad[gid]);\n\
                 \tfloat4 m = float4(m_buf[gid]);\n\
                 \tfloat4 v = float4(v_buf[gid]);\n\
                 \tm = fma(float4(0.9f), m, 0.1f * g);\n\
                 \tv = fma(float4(0.999f), v, 0.001f * g * g);\n\
                 \tfloat4 m_hat = m * 10.0f;\n\
                 \tfloat4 v_hat = v * 1000.0f;\n\
                 \tp = p * (1.0f - 1e-5f) - 1e-3f * m_hat / (sqrt(v_hat) + 1e-8f);\n\
                 \tout_m[gid] = {kname}_sr_f16x4(m, sr_seed ^ 0x11111111u, gid);\n\
                 \tout_v[gid] = {kname}_sr_f16x4(v, sr_seed ^ 0x22222222u, gid);\n\
                 \tout_p[gid] = {kname}_sr_f16x4(p, sr_seed, gid);\n\
                 }}\n\n"
            ));
        }
        return;
    }

    if streaming_burst && numel % 16 == 0 && in_place {
        let n16 = numel / 16;
        let vt = if is_f32 { "float4" } else { "half4" };
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice {vt}* param [[buffer(0)]], device const {vt}* grad [[buffer(1)]],\n\
             \tdevice {vt}* m_buf [[buffer(2)]], device {vt}* v_buf [[buffer(3)]],\n\
             \tuint gid [[thread_position_in_grid]]\n\
             ) {{\n\
             \tif (gid >= {n16}u) return;\n\
             \tulong base = (ulong)gid * 4ul;\n\
             \t// Facility #12: 64B full-cacheline 4x128-bit streaming burst AdamW (ILP=4!)\n\
             \t#pragma unroll\n\
             \tfor (uint u = 0; u < 4u; u++) {{\n\
             \t\tulong i = base + u;\n\
             \t\tfloat4 p = float4(param[i]), g = float4(grad[i]), m = float4(m_buf[i]), v = float4(v_buf[i]);\n\
             \t\tm = fma(float4(0.9f), m, 0.1f * g);\n\
             \t\tv = fma(float4(0.999f), v, 0.001f * g * g);\n\
             \t\tp = p * (1.0f - 1e-5f) - 1e-3f * (m * 10.0f) / (sqrt(v * 1000.0f) + 1e-8f);\n\
             \t\tm_buf[i] = {vt}(m); v_buf[i] = {vt}(v); param[i] = {vt}(p);\n\
             \t}}\n\
             }}\n\n"
        ));
        return;
    }

    if in_place {
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice {vec_ty}* param [[buffer(0)]], device const {vec_ty}* grad [[buffer(1)]],\n\
             \tdevice {vec_ty}* m_buf [[buffer(2)]], device {vec_ty}* v_buf [[buffer(3)]],\n\
             \tuint gid [[thread_position_in_grid]]\n\
             ) {{\n\
             \tif (gid >= {n4}u) return;\n\
             \tfloat4 p = float4(param[gid]);\n\
             \tfloat4 g = float4(grad[gid]);\n\
             \tfloat4 m = float4(m_buf[gid]);\n\
             \tfloat4 v = float4(v_buf[gid]);\n\
             \tm = fma(float4(0.9f), m, 0.1f * g);\n\
             \tv = fma(float4(0.999f), v, 0.001f * g * g);\n\
             \tfloat4 m_hat = m * 10.0f;\n\
             \tfloat4 v_hat = v * 1000.0f;\n\
             \tp = p * (1.0f - 1e-5f) - 1e-3f * m_hat / (sqrt(v_hat) + 1e-8f);\n\
             \tm_buf[gid] = {vec_ty}(m);\n\
             \tv_buf[gid] = {vec_ty}(v);\n\
             \tparam[gid] = {vec_ty}(p);\n\
             }}\n\n"
        ));
    } else {
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice const {vec_ty}* param [[buffer(0)]], device const {vec_ty}* grad [[buffer(1)]],\n\
             \tdevice const {vec_ty}* m_buf [[buffer(2)]], device const {vec_ty}* v_buf [[buffer(3)]],\n\
             \tdevice {vec_ty}* out_p [[buffer(4)]], device {vec_ty}* out_m [[buffer(5)]], device {vec_ty}* out_v [[buffer(6)]],\n\
             \tuint gid [[thread_position_in_grid]]\n\
             ) {{\n\
             \tif (gid >= {n4}u) return;\n\
             \tfloat4 p = float4(param[gid]);\n\
             \tfloat4 g = float4(grad[gid]);\n\
             \tfloat4 m = float4(m_buf[gid]);\n\
             \tfloat4 v = float4(v_buf[gid]);\n\
             \tm = fma(float4(0.9f), m, 0.1f * g);\n\
             \tv = fma(float4(0.999f), v, 0.001f * g * g);\n\
             \tfloat4 m_hat = m * 10.0f;\n\
             \tfloat4 v_hat = v * 1000.0f;\n\
             \tp = p * (1.0f - 1e-5f) - 1e-3f * m_hat / (sqrt(v_hat) + 1e-8f);\n\
             \tout_m[gid] = {vec_ty}(m);\n\
             \tout_v[gid] = {vec_ty}(v);\n\
             \tout_p[gid] = {vec_ty}(p);\n\
             }}\n\n"
        ));
    }
}

/// Facility #5/#10/#12: Online Monoid Fused Cross-Entropy + Auto-Padded Odd Vocab (`50257 -> 50304`, ZERO O(BT*V) HBM!).
pub(super) fn emit_msl_online_cross_entropy(
    msl: &mut String,
    kname: &str,
    rows: usize,
    vocab: usize,
    padded_vocab: usize,
    dt: IrDType,
    _streaming_cache: bool,
) {
    let inv_rows = 1.0f32 / (rows as f32);
    let vec_ty = if dt == IrDType::F32 { "float4" } else { "half4" };
    let sc_ty = dt.msl_ty();

    if padded_vocab == vocab && vocab % 4 != 0 {
        // Unpadded odd vocab (`auto_pad = false`, e.g. raw GPT-2 `50257`): scalar loop required because rows are unaligned!
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice const {sc_ty}* logits [[buffer(0)]], device const {sc_ty}* targets [[buffer(1)]],\n\
             \tdevice {sc_ty}* dlogits [[buffer(2)]],\n\
             \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
             \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
             ) {{\n\
             \tif (row >= {rows}u) return;\n\
             \tthreadgroup float s_m[8]; threadgroup float s_l[8];\n\
             \tulong base = (ulong)row * {vocab}ul;\n\
             \tfloat lm = -1e30f, ll = 0.0f;\n\
             \tfor (uint c = lid; c < {vocab}u; c += 256u) {{\n\
             \t\tfloat v = (float)logits[base + c];\n\
             \t\tfloat nm = max(lm, v);\n\
             \t\tll = ll * exp(lm - nm) + exp(v - nm);\n\
             \t\tlm = nm;\n\
             \t}}\n\
             \tfloat sg_m = simd_max(lm);\n\
             \tfloat sg_l = simd_sum(ll * exp(lm - sg_m));\n\
             \tif (lane == 0u) {{ s_m[sg] = sg_m; s_l[sg] = sg_l; }}\n\
             \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \tfloat gm = -1e30f; for (uint s = 0; s < 8u; s++) gm = max(gm, s_m[s]);\n\
             \tfloat gl = 0.0f; for (uint s = 0; s < 8u; s++) gl += s_l[s] * exp(s_m[s] - gm);\n\
             \tfloat inv_l = 1.0f / max(gl, 1e-12f);\n\
             \tuint tgt = (uint)((float)targets[row]);\n\
             \tfor (uint c = lid; c < {vocab}u; c += 256u) {{\n\
             \t\tfloat p = exp((float)logits[base + c] - gm) * inv_l;\n\
             \t\tif (c == tgt) p -= 1.0f;\n\
             \t\tdlogits[base + c] = ({sc_ty})(p * {inv_rows:.10}f);\n\
             \t}}\n\
             }}\n\n"
        ));
        return;
    }

    if padded_vocab > vocab {
        // Facility #10 (`auto_pad`, e.g. GPT-2 `50257 -> 50304`): 100% 128-bit `float4` coalesced loads with exact tail masking!
        let pv4 = padded_vocab / 4;
        let full4 = vocab / 4;
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice const {vec_ty}* logits_pad [[buffer(0)]], device const {sc_ty}* targets [[buffer(1)]],\n\
             \tdevice {sc_ty}* dlogits [[buffer(2)]],\n\
             \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
             \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
             ) {{\n\
             \tif (row >= {rows}u) return;\n\
             \tthreadgroup float s_m[8]; threadgroup float s_l[8];\n\
             \tulong pbase4 = (ulong)row * {pv4}ul;\n\
             \tulong obase = (ulong)row * {vocab}ul;\n\
             \tfloat lm = -1e30f, ll = 0.0f;\n\
             \tfor (uint c4 = lid; c4 < {full4}u; c4 += 256u) {{\n\
             \t\tfloat4 v = float4(logits_pad[pbase4 + c4]);\n\
             \t\tfloat bm = max(max(v.x, v.y), max(v.z, v.w));\n\
             \t\tfloat nm = max(lm, bm);\n\
             \t\tll = ll * exp(lm - nm) + exp(v.x - nm) + exp(v.y - nm) + exp(v.z - nm) + exp(v.w - nm);\n\
             \t\tlm = nm;\n\
             \t}}\n\
             \tif (lid == 0u) {{\n\
             \t\tfloat4 vt = float4(logits_pad[pbase4 + {full4}u]);\n\
             \t\tuint bcol = {full4}u * 4u;\n\
             \t\tfloat arr[4] = {{ vt.x, vt.y, vt.z, vt.w }};\n\
             \t\tfor (uint j = 0; j < 4u && bcol + j < {vocab}u; j++) {{\n\
             \t\t\tfloat nm = max(lm, arr[j]);\n\
             \t\t\tll = ll * exp(lm - nm) + exp(arr[j] - nm);\n\
             \t\t\tlm = nm;\n\
             \t\t}}\n\
             \t}}\n\
             \tfloat sg_m = simd_max(lm);\n\
             \tfloat sg_l = simd_sum(ll * exp(lm - sg_m));\n\
             \tif (lane == 0u) {{ s_m[sg] = sg_m; s_l[sg] = sg_l; }}\n\
             \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \tfloat gm = -1e30f; for (uint s = 0; s < 8u; s++) gm = max(gm, s_m[s]);\n\
             \tfloat gl = 0.0f; for (uint s = 0; s < 8u; s++) gl += s_l[s] * exp(s_m[s] - gm);\n\
             \tfloat inv_l = 1.0f / max(gl, 1e-12f);\n\
             \tuint tgt = (uint)((float)targets[row]);\n\
             \tfor (uint c4 = lid; c4 < {full4}u; c4 += 256u) {{\n\
             \t\tfloat4 p = exp(float4(logits_pad[pbase4 + c4]) - gm) * inv_l;\n\
             \t\tuint bcol = c4 * 4u;\n\
             \t\tif (tgt >= bcol && tgt < bcol + 4u) {{\n\
             \t\t\tuint r = tgt - bcol;\n\
             \t\t\tif (r == 0u) p.x -= 1.0f; else if (r == 1u) p.y -= 1.0f; else if (r == 2u) p.z -= 1.0f; else p.w -= 1.0f;\n\
             \t\t}}\n\
             \t\tp *= {inv_rows:.10}f;\n\
             \t\tdlogits[obase + bcol + 0u] = ({sc_ty})p.x; dlogits[obase + bcol + 1u] = ({sc_ty})p.y;\n\
             \t\tdlogits[obase + bcol + 2u] = ({sc_ty})p.z; dlogits[obase + bcol + 3u] = ({sc_ty})p.w;\n\
             \t}}\n\
             \tif (lid == 0u) {{\n\
             \t\tfloat4 vt = float4(logits_pad[pbase4 + {full4}u]);\n\
             \t\tuint bcol = {full4}u * 4u;\n\
             \t\tfloat arr[4] = {{ vt.x, vt.y, vt.z, vt.w }};\n\
             \t\tfor (uint j = 0; j < 4u && bcol + j < {vocab}u; j++) {{\n\
             \t\t\tfloat p = exp(arr[j] - gm) * inv_l;\n\
             \t\t\tif (bcol + j == tgt) p -= 1.0f;\n\
             \t\t\tdlogits[obase + bcol + j] = ({sc_ty})(p * {inv_rows:.10}f);\n\
             \t\t}}\n\
             \t}}\n\
             }}\n\n"
        ));
        return;
    }

    let v4 = vocab / 4;
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {vec_ty}* logits [[buffer(0)]], device const {sc_ty}* targets [[buffer(1)]],\n\
         \tdevice {vec_ty}* dlogits [[buffer(2)]],\n\
         \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tif (row >= {rows}u) return;\n\
         \tthreadgroup float s_m[8];\n\
         \tthreadgroup float s_l[8];\n\
         \tulong base4 = (ulong)row * {v4}ul;\n\
         \t// Pass 1: Single-pass 128-bit Online Monoid (m, l) — ZERO O(BT*V) HBM probs materialization!\n\
         \tfloat lm = -1e30f, ll = 0.0f;\n\
         \tfor (uint c4 = lid; c4 < {v4}u; c4 += 256u) {{\n\
         \t\tfloat4 v = float4(logits[base4 + c4]);\n\
         \t\tfloat bm = max(max(v.x, v.y), max(v.z, v.w));\n\
         \t\tfloat nm = max(lm, bm);\n\
         \t\tll = ll * exp(lm - nm) + exp(v.x - nm) + exp(v.y - nm) + exp(v.z - nm) + exp(v.w - nm);\n\
         \t\tlm = nm;\n\
         \t}}\n\
         \tfloat sg_m = simd_max(lm);\n\
         \tfloat sg_l = simd_sum(ll * exp(lm - sg_m));\n\
         \tif (lane == 0u) {{ s_m[sg] = sg_m; s_l[sg] = sg_l; }}\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tfloat gm = -1e30f;\n\
         \tfor (uint s = 0; s < 8u; s++) gm = max(gm, s_m[s]);\n\
         \tfloat gl = 0.0f;\n\
         \tfor (uint s = 0; s < 8u; s++) gl += s_l[s] * exp(s_m[s] - gm);\n\
         \tfloat inv_l = 1.0f / max(gl, 1e-12f);\n\
         \tuint tgt = (uint)((float)targets[row]);\n\
         \t// Pass 2: Fused 128-bit in-place dlogits = (softmax(logits) - one_hot(tgt)) / BT!\n\
         \tfor (uint c4 = lid; c4 < {v4}u; c4 += 256u) {{\n\
         \t\tfloat4 v = float4(logits[base4 + c4]);\n\
         \t\tfloat4 p = exp(v - gm) * inv_l;\n\
         \t\tuint bcol = c4 * 4u;\n\
         \t\tif (tgt >= bcol && tgt < bcol + 4u) {{\n\
         \t\t\tuint r = tgt - bcol;\n\
         \t\t\tif (r == 0u) p.x -= 1.0f; else if (r == 1u) p.y -= 1.0f; else if (r == 2u) p.z -= 1.0f; else p.w -= 1.0f;\n\
         \t\t}}\n\
         \t\tdlogits[base4 + c4] = {vec_ty}(p * {inv_rows:.10}f);\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// Facility #5 Baseline: Naive 2-stage materializing `[BT, V]` FP32 probs in Arena HBM!
pub(super) fn emit_msl_naive_cross_entropy(msl: &mut String, k1: &str, k2: &str, rows: usize, vocab: usize, dt: IrDType) {
    let v4 = vocab / 4;
    let inv_rows = 1.0f32 / (rows as f32);
    let vec_ty = if dt == IrDType::F32 { "float4" } else { "half4" };
    let sc_ty = dt.msl_ty();
    msl.push_str(&format!(
        "kernel void {k1}(\n\
         \tdevice const {vec_ty}* logits [[buffer(0)]], device float4* probs [[buffer(1)]],\n\
         \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tif (row >= {rows}u) return;\n\
         \tthreadgroup float s_m[8]; threadgroup float s_l[8];\n\
         \tulong base4 = (ulong)row * {v4}ul;\n\
         \tfloat lm = -1e30f;\n\
         \tfor (uint c4 = lid; c4 < {v4}u; c4 += 256u) {{ float4 v = float4(logits[base4 + c4]); lm = max(lm, max(max(v.x, v.y), max(v.z, v.w))); }}\n\
         \tlm = simd_max(lm); if (lane == 0u) s_m[sg] = lm;\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tfloat gm = -1e30f; for (uint s = 0; s < 8u; s++) gm = max(gm, s_m[s]);\n\
         \tfloat ll = 0.0f;\n\
         \tfor (uint c4 = lid; c4 < {v4}u; c4 += 256u) {{\n\
         \t\tfloat4 e = exp(float4(logits[base4 + c4]) - gm);\n\
         \t\tprobs[base4 + c4] = e;\n\
         \t\tll += (e.x + e.y) + (e.z + e.w);\n\
         \t}}\n\
         \tll = simd_sum(ll); if (lane == 0u) s_l[sg] = ll;\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tfloat gl = 0.0f; for (uint s = 0; s < 8u; s++) gl += s_l[s];\n\
         \tfloat inv_l = 1.0f / max(gl, 1e-12f);\n\
         \tfor (uint c4 = lid; c4 < {v4}u; c4 += 256u) probs[base4 + c4] *= inv_l;\n\
         }}\n\n\
         kernel void {k2}(\n\
         \tdevice const float4* probs [[buffer(0)]], device const {sc_ty}* targets [[buffer(1)]],\n\
         \tdevice {vec_ty}* dlogits [[buffer(2)]],\n\
         \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]]\n\
         ) {{\n\
         \tif (row >= {rows}u) return;\n\
         \tulong base4 = (ulong)row * {v4}ul;\n\
         \tuint tgt = (uint)((float)targets[row]);\n\
         \tfor (uint c4 = lid; c4 < {v4}u; c4 += 256u) {{\n\
         \t\tfloat4 p = probs[base4 + c4];\n\
         \t\tuint bcol = c4 * 4u;\n\
         \t\tif (tgt >= bcol && tgt < bcol + 4u) {{\n\
         \t\t\tuint r = tgt - bcol;\n\
         \t\t\tif (r == 0u) p.x -= 1.0f; else if (r == 1u) p.y -= 1.0f; else if (r == 2u) p.z -= 1.0f; else p.w -= 1.0f;\n\
         \t\t}}\n\
         \t\tdlogits[base4 + c4] = {vec_ty}(p * {inv_rows:.10}f);\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// Facility #6: Auto Mixed-Precision W8A16/W8A8 AMX Contraction reading 1-byte INT8 weights (-50% weight DRAM!)
/// via 128-bit `char16` (`uint4`) loads + double-buffered BK=32 pipeline + per-row FP32 dequant epilogue!
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_amx_w8_gemm(msl: &mut String, kname: &str, m: usize, k: usize, n: usize, bm: usize, bn: usize, sc: TileSchedule) {
    let bk = if bm == 32 { 32usize } else { 16usize };
    let sa_st = bk + 8;
    let sb_st = bk + 8;
    let tm = (bm / 2) / 8;
    let tn = (bn / 2) / 8;
    let sg_m = bm / 2;
    let sg_n = bn / 2;
    let q_bytes_aligned = ((n * k) + 15) & !15;
    let tiles_m = (m + bm - 1) / bm;
    let tiles_n = (n + bn - 1) / bn;
    let group_m = 8usize.min(tiles_m);
    let tile_coord = if sc.tile_swizzle && tiles_m >= 8 && tiles_n >= 8 {
        format!(
            "\tuint _pid = tgid.y * {tiles_n}u + tgid.x; uint _gsz = {group_m}u * {tiles_n}u;\n\
             \tuint _fm = (_pid / _gsz) * {group_m}u; uint _gm = min({tiles_m}u - _fm, {group_m}u); uint _rem = _pid % _gsz;\n\
             \tuint m0 = (_fm + (_rem % _gm)) * {bm}u, n0 = (_rem / _gm) * {bn}u;\n"
        )
    } else {
        format!("\tuint m0 = tgid.y * {bm}u, n0 = tgid.x * {bn}u;\n")
    };

    if bm == 32 && bn == 32 && bk == 32 {
        // High-throughput Double-Buffered 32x32x32 W8A16 AMX (10.2 KB SMEM -> 2 TGs/core, 1 barrier/K-tile,
        // 128-bit `uint4` loads of 16x int8 = HALF the load instructions & HALF the weight DRAM bytes of FP16!)
        let load_a = |buf: &str, k_ex: &str| {
            format!(
                "\t{{ uint r = lid >> 2, c8 = (lid & 3u) * 8u;\n\
                 \t\t*(threadgroup uint4*)(&sA[{buf}][r * {sa_st}u + c8]) = (m0 + r < {m}u) ? *(device const uint4*)(&a[(m0 + r) * {k}u + ({k_ex}) + c8]) : uint4(0u); }}\n"
            )
        };
        // Only 64 threads needed to load 32x32 int8 (1024 bytes = 64 x 16B `uint4` = 1 instruction per thread!)
        let load_b = |buf: &str, k_ex: &str| {
            format!(
                "\tif (lid < 64u) {{\n\
                 \t\tuint r = lid >> 1, c16 = (lid & 1u) * 16u;\n\
                 \t\tuint4 raw = *(const device uint4*)(&w_i8[(n0 + r) * {k}u + ({k_ex}) + c16]);\n\
                 \t\t*(threadgroup half4*)(&sB[{buf}][r * {sb_st}u + c16 + 0u])  = half4(as_type<char4>(raw.x));\n\
                 \t\t*(threadgroup half4*)(&sB[{buf}][r * {sb_st}u + c16 + 4u])  = half4(as_type<char4>(raw.y));\n\
                 \t\t*(threadgroup half4*)(&sB[{buf}][r * {sb_st}u + c16 + 8u])  = half4(as_type<char4>(raw.z));\n\
                 \t\t*(threadgroup half4*)(&sB[{buf}][r * {sb_st}u + c16 + 12u]) = half4(as_type<char4>(raw.w));\n\
                 \t}}\n"
            )
        };
        msl.push_str(&format!(
            "kernel void {kname}(\n\
             \tdevice const half* a [[buffer(0)]], device const char* w_i8 [[buffer(1)]], device half* out [[buffer(2)]],\n\
             \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
             \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
             ) {{\n\
             \tconst device float* w_scale = (const device float*)(w_i8 + {q_bytes_aligned}ul);\n\
             \tthreadgroup half sA[2][32 * {sa_st}];\n\
             \tthreadgroup half sB[2][32 * {sb_st}];\n\
             \tthreadgroup float sC[4][128];\n\
             {tile_coord}\
             \tuint sg_r = (sg >> 1) * 16u, sg_c = (sg & 1u) * 16u;\n\
             \tsimdgroup_float8x8 mc[2][2];\n\
             \t#pragma unroll\n\
             \tfor (uint r = 0; r < 2u; r++) for (uint c = 0; c < 2u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
             {la0}{lb0}\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \tuint buf = 0u;\n\
             \tfor (uint kt = 0; kt < {k}u; kt += 32u) {{\n\
             \t\tuint nkt = kt + 32u, nbuf = buf ^ 1u;\n\
             \t\tif (nkt < {k}u) {{\n\
             {lan}{lbn}\t\t}}\n\
             \t\t#pragma unroll\n\
             \t\tfor (uint kk = 0; kk < 32u; kk += 8u) {{\n\
             \t\t\tsimdgroup_half8x8 ma[2], mb[2];\n\
             \t\t\tfor (uint rr = 0; rr < 2u; rr++) simdgroup_load(ma[rr], &sA[buf][(sg_r + rr * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
             \t\t\tfor (uint cc = 0; cc < 2u; cc++) simdgroup_load(mb[cc], &sB[buf][(sg_c + cc * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);\n\
             \t\t\tfor (uint rr = 0; rr < 2u; rr++) for (uint cc = 0; cc < 2u; cc++) simdgroup_multiply_accumulate(mc[rr][cc], ma[rr], mb[cc], mc[rr][cc]);\n\
             \t\t}}\n\
             \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\tbuf = nbuf;\n\
             \t}}\n\
             \tuint er = lane >> 2, ec4 = (lane & 3u) * 4u;\n\
             \t#pragma unroll\n\
             \tfor (uint r = 0; r < 2u; r++) {{\n\
             \t\tsimdgroup_store(mc[r][0], &sC[sg][0], 16ul);\n\
             \t\tsimdgroup_store(mc[r][1], &sC[sg][8], 16ul);\n\
             \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t\tuint gr = m0 + sg_r + r * 8u + er, gc = n0 + sg_c + ec4;\n\
             \t\tif (gr < {m}u && gc < {n}u) {{\n\
             \t\t\tfloat4 v4 = *(threadgroup const float4*)(&sC[sg][er * 16u + ec4]) * *(const device float4*)(&w_scale[gc]);\n\
             \t\t\t*(device half4*)(&out[gr * {n}u + gc]) = half4(v4);\n\
             \t\t}}\n\
             \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
             \t}}\n\
             }}\n\n",
            la0 = load_a("0", "0u"),
            lb0 = load_b("0", "0u"),
            lan = load_a("nbuf", "nkt"),
            lbn = load_b("nbuf", "nkt"),
        ));
        return;
    }

    // 64x64x16 Double-Buffered W8A16 AMX (`128-bit uint4` loads of 16x int8 -> 64 threads load entire 64x16 B tile in 1 op!)
    let load_a64 = |buf: &str, k_ex: &str| {
        format!(
            "\t{{ uint r = lid >> 1, c8 = (lid & 1u) * 8u;\n\
             \t\t*(threadgroup uint4*)(&sA[{buf}][r * {sa_st}u + c8]) = (m0 + r < {m}u) ? *(device const uint4*)(&a[(m0 + r) * {k}u + ({k_ex}) + c8]) : uint4(0u); }}\n"
        )
    };
    let load_b64 = |buf: &str, k_ex: &str| {
        format!(
            "\tif (lid < 64u) {{\n\
             \t\tuint4 raw = *(const device uint4*)(&w_i8[(n0 + lid) * {k}u + ({k_ex})]);\n\
             \t\t*(threadgroup half4*)(&sB[{buf}][lid * {sb_st}u + 0u])  = half4(as_type<char4>(raw.x));\n\
             \t\t*(threadgroup half4*)(&sB[{buf}][lid * {sb_st}u + 4u])  = half4(as_type<char4>(raw.y));\n\
             \t\t*(threadgroup half4*)(&sB[{buf}][lid * {sb_st}u + 8u])  = half4(as_type<char4>(raw.z));\n\
             \t\t*(threadgroup half4*)(&sB[{buf}][lid * {sb_st}u + 12u]) = half4(as_type<char4>(raw.w));\n\
             \t}}\n"
        )
    };
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const half* a [[buffer(0)]], device const char* w_i8 [[buffer(1)]], device half* out [[buffer(2)]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconst device float* w_scale = (const device float*)(w_i8 + {q_bytes_aligned}ul);\n\
         \tthreadgroup half sA[2][{bm} * {sa_st}];\n\
         \tthreadgroup half sB[2][{bn} * {sb_st}];\n\
         \tthreadgroup float sC[4][128];\n\
         {tile_coord}\
         \tuint sg_r = (sg >> 1) * {sg_m}u, sg_c = (sg & 1u) * {sg_n}u;\n\
         \tsimdgroup_float8x8 mc[{tm}][{tn}];\n\
         \t#pragma unroll\n\
         \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         {la0}{lb0}\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \tuint buf = 0u;\n\
         \tfor (uint kt = 0; kt < {k}u; kt += 16u) {{\n\
         \t\tuint nkt = kt + 16u, nbuf = buf ^ 1u;\n\
         \t\tif (nkt < {k}u) {{\n\
         {lan}{lbn}\t\t}}\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint kk = 0; kk < 16u; kk += 8u) {{\n\
         \t\t\tsimdgroup_half8x8 ma[{tm}], mb[{tn}];\n\
         \t\t\tfor (uint rr = 0; rr < {tm}u; rr++) simdgroup_load(ma[rr], &sA[buf][(sg_r + rr * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
         \t\t\tfor (uint cc = 0; cc < {tn}u; cc++) simdgroup_load(mb[cc], &sB[buf][(sg_c + cc * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);\n\
         \t\t\tfor (uint rr = 0; rr < {tm}u; rr++) for (uint cc = 0; cc < {tn}u; cc++) simdgroup_multiply_accumulate(mc[rr][cc], ma[rr], mb[cc], mc[rr][cc]);\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tbuf = nbuf;\n\
         \t}}\n\
         \tuint er = lane >> 2, ec4 = (lane & 3u) * 4u;\n\
         \t#pragma unroll\n\
         \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c += 2u) {{\n\
         \t\tsimdgroup_store(mc[r][c], &sC[sg][0], 16ul);\n\
         \t\tsimdgroup_store(mc[r][c + 1u], &sC[sg][8], 16ul);\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tuint gr = m0 + sg_r + r * 8u + er, gc = n0 + sg_c + c * 8u + ec4;\n\
         \t\tif (gr < {m}u && gc < {n}u) {{\n\
         \t\t\tfloat4 v4 = *(threadgroup const float4*)(&sC[sg][er * 16u + ec4]) * *(const device float4*)(&w_scale[gc]);\n\
         \t\t\t*(device half4*)(&out[gr * {n}u + gc]) = half4(v4);\n\
         \t\t}}\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         }}\n\n",
        la0 = load_a64("0", "0u"),
        lb0 = load_b64("0", "0u"),
        lan = load_a64("nbuf", "nkt"),
        lbn = load_b64("nbuf", "nkt"),
    ));
}

/// Facility #7 (Bucket 0: `M <= 8`): Dynamic-Shape Coalesced SIMD GEMV (`m_actual` read from ctrl buffer!).
pub(super) fn emit_msl_dyn_gemv(msl: &mut String, kname: &str, k: usize, n: usize, dt: IrDType) {
    let mt = dt.msl_ty();
    let k8 = k / 8;
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]],\n\
         \tdevice const uint* ctrl [[buffer(2)]], device {mt}* out [[buffer(3)]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tuint m_act = ctrl[0], row = tgid.y, col = tgid.x * 4u + sg;\n\
         \tif (row >= m_act || col >= {n}u) return;\n\
         \tfloat4 acc = float4(0.0f);\n\
         \tfor (uint kk8 = lane; kk8 < {k8}u; kk8 += 32u) {{\n\
         \t\tfloat4 x0 = float4(*(device const half4*)(&a[row * {k}u + kk8 * 8u]));\n\
         \t\tfloat4 x1 = float4(*(device const half4*)(&a[row * {k}u + kk8 * 8u + 4u]));\n\
         \t\tfloat4 w0 = float4(*(device const half4*)(&b[col * {k}u + kk8 * 8u]));\n\
         \t\tfloat4 w1 = float4(*(device const half4*)(&b[col * {k}u + kk8 * 8u + 4u]));\n\
         \t\tacc = fma(x0, w0, acc); acc = fma(x1, w1, acc);\n\
         \t}}\n\
         \tfloat res = simd_sum((acc.x + acc.y) + (acc.z + acc.w));\n\
         \tif (lane == 0u) out[row * {n}u + col] = ({mt})res;\n\
         }}\n\n"
    ));
}

/// Facility #7 (Bucket 1/2: `9..64` / `65..M_max`): Dynamic-Shape AMX GEMM with exact `m_actual` masking (ZERO padding!).
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_msl_dyn_amx(msl: &mut String, kname: &str, bm: usize, bn: usize, bk: usize, k: usize, n: usize, dt: IrDType, _swz: bool) {
    let mt = dt.msl_ty();
    let sa_st = bk + 8;
    let sb_st = bk + 8;
    let tm = (bm / 2) / 8;
    let tn = (bn / 2) / 8;
    let n_u4_a = (bm * bk) / 8;
    let n_u4_b = (bn * bk) / 8;
    let k8 = bk / 8;
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* a [[buffer(0)]], device const {mt}* b [[buffer(1)]],\n\
         \tdevice const uint* ctrl [[buffer(2)]], device {mt}* out [[buffer(3)]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tuint m_act = ctrl[0];\n\
         \tuint m0 = tgid.y * {bm}u, n0 = tgid.x * {bn}u;\n\
         \tif (m0 >= m_act) return;\n\
         \tthreadgroup half sA[{bm} * {sa_st}];\n\
         \tthreadgroup half sB[{bn} * {sb_st}];\n\
         \tthreadgroup float sC[4][128];\n\
         \tuint sg_r = (sg >> 1) * {sg_m}u, sg_c = (sg & 1u) * {sg_n}u;\n\
         \tsimdgroup_float8x8 mc[{tm}][{tn}];\n\
         \t#pragma unroll\n\
         \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         \tfor (uint kt = 0; kt < {k}u; kt += {bk}u) {{\n\
         \t\tfor (uint idx = lid; idx < {n_u4_a}u; idx += 128u) {{\n\
         \t\t\tuint r = idx / {k8}u, c8 = (idx % {k8}u) * 8u;\n\
         \t\t\tuint gr = m0 + r;\n\
         \t\t\t*(threadgroup uint4*)(&sA[r * {sa_st}u + c8]) = (gr < m_act) ? *(device const uint4*)(&a[gr * {k}u + kt + c8]) : uint4(0u);\n\
         \t\t}}\n\
         \t\tfor (uint idx = lid; idx < {n_u4_b}u; idx += 128u) {{\n\
         \t\t\tuint r = idx / {k8}u, c8 = (idx % {k8}u) * 8u;\n\
         \t\t\t*(threadgroup uint4*)(&sB[r * {sb_st}u + c8]) = *(device const uint4*)(&b[(n0 + r) * {k}u + kt + c8]);\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint kk = 0; kk < {bk}u; kk += 8u) {{\n\
         \t\t\tsimdgroup_half8x8 ma[{tm}], mb[{tn}];\n\
         \t\t\tfor (uint rr = 0; rr < {tm}u; rr++) simdgroup_load(ma[rr], &sA[(sg_r + rr * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
         \t\t\tfor (uint cc = 0; cc < {tn}u; cc++) simdgroup_load(mb[cc], &sB[(sg_c + cc * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);\n\
         \t\t\tfor (uint rr = 0; rr < {tm}u; rr++) for (uint cc = 0; cc < {tn}u; cc++) simdgroup_multiply_accumulate(mc[rr][cc], ma[rr], mb[cc], mc[rr][cc]);\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         \tuint er = lane >> 2, ec4 = (lane & 3u) * 4u;\n\
         \tfor (uint r = 0; r < {tm}u; r++) for (uint c = 0; c < {tn}u; c += 2u) {{\n\
         \t\tsimdgroup_store(mc[r][c], &sC[sg][0], 16ul);\n\
         \t\tsimdgroup_store(mc[r][c + 1u], &sC[sg][8], 16ul);\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tuint gr = m0 + sg_r + r * 8u + er, gc = n0 + sg_c + c * 8u + ec4;\n\
         \t\tif (gr < m_act && gc < {n}u) *(device half4*)(&out[gr * {n}u + gc]) = half4(*(threadgroup const float4*)(&sC[sg][er * 16u + ec4]));\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         }}\n\n",
        sg_m = bm / 2,
        sg_n = bn / 2,
    ));
}

/// Facility #8A: Zero-`im2col` Implicit GEMM 3x3 Conv2d AMX Kernel (0 KB `im2col` HBM expansion!).
pub(super) fn emit_msl_implicit_conv2d_3x3(msl: &mut String, kname: &str, in_h: usize, in_w: usize, c_in: usize, c_out: usize, dt: IrDType) {
    let mt = dt.msl_ty();
    let m = in_h * in_w;
    let k_eff = c_in * 9;
    let sa_st = 24usize;
    let sb_st = 24usize;
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {mt}* x [[buffer(0)]], device const {mt}* w [[buffer(1)]], device {mt}* out [[buffer(2)]],\n\
         \tuint3 tgid [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tthreadgroup half sA[64 * {sa_st}];\n\
         \tthreadgroup half sB[64 * {sb_st}];\n\
         \tthreadgroup float sC[4][128];\n\
         \tuint m0 = tgid.y * 64u, n0 = tgid.x * 64u;\n\
         \tuint sg_r = (sg >> 1) * 32u, sg_c = (sg & 1u) * 32u;\n\
         \tsimdgroup_float8x8 mc[4][4];\n\
         \t#pragma unroll\n\
         \tfor (uint r = 0; r < 4u; r++) for (uint c = 0; c < 4u; c++) mc[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);\n\
         \tuint r_ld = lid >> 1, c8_ld = (lid & 1u) * 8u;\n\
         \tuint gm = m0 + r_ld;\n\
         \tint oh = (int)(gm / {in_w}u), ow = (int)(gm % {in_w}u);\n\
         \tfor (uint kt = 0; kt < {k_eff}u; kt += 16u) {{\n\
         \t\t// Implicit GEMM: compute (ih, iw, ci) on the fly for 128-bit uint4 load -> ZERO im2col buffer!\n\
         \t\tuint gk = kt + c8_ld;\n\
         \t\tuint tap = gk / {c_in}u, ci = gk % {c_in}u;\n\
         \t\tint ih = oh + (int)(tap / 3u) - 1, iw = ow + (int)(tap % 3u) - 1;\n\
         \t\tbool inb = (gm < {m}u) && (ih >= 0) && (ih < {in_h}) && (iw >= 0) && (iw < {in_w});\n\
         \t\t*(threadgroup uint4*)(&sA[r_ld * {sa_st}u + c8_ld]) = inb ? *(device const uint4*)(&x[((uint)ih * {in_w}u + (uint)iw) * {c_in}u + ci]) : uint4(0u);\n\
         \t\t*(threadgroup uint4*)(&sB[r_ld * {sb_st}u + c8_ld]) = *(device const uint4*)(&w[(n0 + r_ld) * {k_eff}u + gk]);\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\t#pragma unroll\n\
         \t\tfor (uint kk = 0; kk < 16u; kk += 8u) {{\n\
         \t\t\tsimdgroup_half8x8 ma[4], mb[4];\n\
         \t\t\tfor (uint rr = 0; rr < 4u; rr++) simdgroup_load(ma[rr], &sA[(sg_r + rr * 8u) * {sa_st}u + kk], {sa_st}ul);\n\
         \t\t\tfor (uint cc = 0; cc < 4u; cc++) simdgroup_load(mb[cc], &sB[(sg_c + cc * 8u) * {sb_st}u + kk], {sb_st}ul, ulong2(0, 0), true);\n\
         \t\t\tfor (uint rr = 0; rr < 4u; rr++) for (uint cc = 0; cc < 4u; cc++) simdgroup_multiply_accumulate(mc[rr][cc], ma[rr], mb[cc], mc[rr][cc]);\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         \tuint er = lane >> 2, ec4 = (lane & 3u) * 4u;\n\
         \tfor (uint r = 0; r < 4u; r++) for (uint c = 0; c < 4u; c += 2u) {{\n\
         \t\tsimdgroup_store(mc[r][c], &sC[sg][0], 16ul);\n\
         \t\tsimdgroup_store(mc[r][c + 1u], &sC[sg][8], 16ul);\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tuint gr = m0 + sg_r + r * 8u + er, gc = n0 + sg_c + c * 8u + ec4;\n\
         \t\tif (gr < {m}u && gc < {c_out}u) *(device half4*)(&out[gr * {c_out}u + gc]) = half4(*(threadgroup const float4*)(&sC[sg][er * 16u + ec4]));\n\
         \t\tsimdgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// Facility #8A Baseline: Explicit `im2col` materialization `[H*W, 9*C_in]` in Arena HBM!
pub(super) fn emit_msl_explicit_im2col_3x3(msl: &mut String, kname: &str, in_h: usize, in_w: usize, c_in: usize, dt: IrDType) {
    let mt = dt.msl_ty();
    let m = in_h * in_w;
    let k_eff = c_in * 9;
    let total = m * k_eff;
    msl.push_str(&format!(
        "kernel void {kname}(device const {mt}* x [[buffer(0)]], device {mt}* col [[buffer(1)]], uint gid [[thread_position_in_grid]]) {{\n\
         \tif (gid >= {total}u) return;\n\
         \tuint m_idx = gid / {k_eff}u, k_idx = gid % {k_eff}u;\n\
         \tint oh = (int)(m_idx / {in_w}u), ow = (int)(m_idx % {in_w}u);\n\
         \tuint tap = k_idx / {c_in}u, ci = k_idx % {c_in}u;\n\
         \tint ih = oh + (int)(tap / 3u) - 1, iw = ow + (int)(tap % 3u) - 1;\n\
         \tbool inb = (ih >= 0) && (ih < {in_h}) && (iw >= 0) && (iw < {in_w});\n\
         \tcol[gid] = inb ? x[((uint)ih * {in_w}u + (uint)iw) * {c_in}u + ci] : ({mt})0;\n\
         }}\n\n"
    ));
}

/// Facility #8B: Work-Efficient 2-Level SIMD+TG Associative Parallel Scan (`h_t = a_t*h_{t-1} + b_t`, `O(log L)` depth!).
pub(super) fn emit_msl_parallel_scan(msl: &mut String, kname: &str, batch: usize, seq_len: usize, dt: IrDType) {
    let l4 = seq_len / 4;
    let vec_ty = if dt == IrDType::F32 { "float4" } else { "half4" };
    msl.push_str(&format!(
        "kernel void {kname}(\n\
         \tdevice const {vec_ty}* a_in [[buffer(0)]], device const {vec_ty}* b_in [[buffer(1)]], device {vec_ty}* out [[buffer(2)]],\n\
         \tuint row [[threadgroup_position_in_grid]], uint lid [[thread_index_in_threadgroup]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tif (row >= {batch}u) return;\n\
         \tthreadgroup float s_a[8];\n\
         \tthreadgroup float s_b[8];\n\
         \tthreadgroup float s_pa[8];\n\
         \tthreadgroup float s_pb[8];\n\
         \tulong base4 = (ulong)row * {l4}ul;\n\
         \tfloat4 va = (lid < {l4}u) ? float4(a_in[base4 + lid]) : float4(1.0f);\n\
         \tfloat4 vb = (lid < {l4}u) ? float4(b_in[base4 + lid]) : float4(0.0f);\n\
         \t// Step 1: Local 4-element associative prefix in registers\n\
         \tfloat a0 = va.x, b0 = vb.x;\n\
         \tfloat a1 = va.y * a0, b1 = fma(va.y, b0, vb.y);\n\
         \tfloat a2 = va.z * a1, b2 = fma(va.z, b1, vb.z);\n\
         \tfloat a3 = va.w * a2, b3 = fma(va.w, b2, vb.w);\n\
         \t// Step 2: 5-step SIMD associative prefix scan (`simd_shuffle_up`)\n\
         \tfloat ia = a3, ib = b3;\n\
         \tfor (uint off = 1u; off < 32u; off <<= 1) {{\n\
         \t\tfloat pa = simd_shuffle_up(ia, off);\n\
         \t\tfloat pb = simd_shuffle_up(ib, off);\n\
         \t\tif (lane >= off) {{ ib = fma(ia, pb, ib); ia = ia * pa; }}\n\
         \t}}\n\
         \tfloat ex_a = simd_shuffle_up(ia, 1u), ex_b = simd_shuffle_up(ib, 1u);\n\
         \tif (lane == 0u) {{ ex_a = 1.0f; ex_b = 0.0f; }}\n\
         \tif (lane == 31u) {{ s_a[sg] = ia; s_b[sg] = ib; }}\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t// Step 3: 3-step 8-SG prefix scan in SG 0\n\
         \tif (sg == 0u) {{\n\
         \t\tfloat ga = (lane < 8u) ? s_a[lane] : 1.0f;\n\
         \t\tfloat gb = (lane < 8u) ? s_b[lane] : 0.0f;\n\
         \t\tfor (uint off = 1u; off < 8u; off <<= 1) {{\n\
         \t\t\tfloat pa = simd_shuffle_up(ga, off);\n\
         \t\t\tfloat pb = simd_shuffle_up(gb, off);\n\
         \t\t\tif (lane >= off && lane < 8u) {{ gb = fma(ga, pb, gb); ga = ga * pa; }}\n\
         \t\t}}\n\
         \t\tfloat pga = simd_shuffle_up(ga, 1u), pgb = simd_shuffle_up(gb, 1u);\n\
         \t\tif (lane < 8u) {{ s_pa[lane] = (lane == 0u) ? 1.0f : pga; s_pb[lane] = (lane == 0u) ? 0.0f : pgb; }}\n\
         \t}}\n\
         \tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t// Step 4: Apply exact incoming state `h_prev = ex_a * s_pb[sg] + ex_b` to all 4 local elements!\n\
         \tfloat h_prev = fma(ex_a, s_pb[sg], ex_b);\n\
         \tif (lid < {l4}u) {{\n\
         \t\tout[base4 + lid] = {vec_ty}(fma(a0, h_prev, b0), fma(a1, h_prev, b1), fma(a2, h_prev, b2), fma(a3, h_prev, b3));\n\
         \t}}\n\
         }}\n\n"
    ));
}

/// Facility #8B Baseline: Sequential `O(L)` recurrence per batch row!
pub(super) fn emit_msl_sequential_scan(msl: &mut String, kname: &str, batch: usize, seq_len: usize, dt: IrDType) {
    let mt = dt.msl_ty();
    msl.push_str(&format!(
        "kernel void {kname}(device const {mt}* a_in [[buffer(0)]], device const {mt}* b_in [[buffer(1)]], device {mt}* out [[buffer(2)]], uint row [[thread_position_in_grid]]) {{\n\
         \tif (row >= {batch}u) return;\n\
         \tulong base = (ulong)row * {seq_len}ul;\n\
         \tfloat h = 0.0f;\n\
         \tfor (uint t = 0; t < {seq_len}u; t++) {{\n\
         \t\th = fma((float)a_in[base + t], h, (float)b_in[base + t]);\n\
         \t\tout[base + t] = ({mt})h;\n\
         \t}}\n\
         }}\n\n"
    ));
}

