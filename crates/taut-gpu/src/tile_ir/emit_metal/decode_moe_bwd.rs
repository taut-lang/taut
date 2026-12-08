// =================================================================================================
// Phase C2: Standalone LLM Inference & Training Tile-IR Metal Emitters
//   1. Grouped-Query Attention (GQA) KV-Cache FlashDecoding (`tile_gqa_decode_generated.h`)
//   2. Fused SwiGLU + Sparse MoE Top-K Expert MLP (`tile_moe_swiglu_generated.h`)
//   3. FlashAttention-2 Backward (`dQ`, `dK`, `dV`) (`tile_flash_attn_bwd_generated.h`)
// =================================================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TileGqaDecodeConfig {
    pub head_dim: u32,
    pub num_sgs: u32,
    pub num_splits: u32,
}

impl TileGqaDecodeConfig {
    pub fn apple_silicon_default(head_dim: u32) -> Self {
        Self {
            head_dim: if head_dim <= 64 { 64 } else { 128 },
            num_sgs: 4,
            num_splits: 16,
        }
    }

    pub fn normalized(self) -> Self {
        Self {
            head_dim: if self.head_dim <= 64 { 64 } else { 128 },
            num_sgs: self.num_sgs.clamp(2, 8),
            num_splits: self.num_splits.clamp(1, 32),
        }
    }

    pub fn threads_per_tg(self) -> u32 {
        self.normalized().num_sgs * 32
    }

    pub fn smem_bytes(self) -> u32 {
        let n = self.normalized();
        // Up to 4 shared GQA heads per TG: s_m[4][num_sgs] + s_l[4][num_sgs] + s_acc[4][num_sgs * head_dim]
        4 * (n.num_sgs * 2 + n.num_sgs * n.head_dim) * 4
    }
}

fn emit_tile_gqa_decode_kernel_body(suffix: &str, cfg: TileGqaDecodeConfig) -> String {
    let n = cfg.normalized();
    let d = n.head_dim;
    let nsgs = n.num_sgs;
    let vec_h = if d == 128 { "half4" } else { "half2" };
    let vec_f = if d == 128 { "float4" } else { "float2" };
    format!(
        "kernel void taut_tile_gqa_decode_split_f16_{suffix}(\n\
         \tdevice const {vec_h}* Q [[buffer(0)]],\n\
         \tdevice const {vec_h}* K [[buffer(1)]],\n\
         \tdevice const {vec_h}* V [[buffer(2)]],\n\
         \tdevice float* part_m [[buffer(3)]],\n\
         \tdevice float* part_l [[buffer(4)]],\n\
         \tdevice {vec_f}* part_acc [[buffer(5)]],\n\
         \tconstant GqaDecodeArgs& args [[buffer(6)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]],\n\
         \tuint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconstexpr uint NUM_SGS = {nsgs}u;\n\
         \tconstexpr float LOG2E = 1.4426950408889634f;\n\
         \tconst uint split_id = tgid.x;\n\
         \tconst uint kv_head = tgid.y;\n\
         \tif (split_id >= args.num_splits || kv_head >= args.num_kv_heads) return;\n\
         \tconst uint gqa_ratio = max(1u, args.num_q_heads / max(1u, args.num_kv_heads));\n\
         \tconst uint q_base = kv_head * gqa_ratio;\n\
         \tconst uint chunk = (args.kv_len + args.num_splits - 1u) / args.num_splits;\n\
         \tconst uint t_start = split_id * chunk;\n\
         \tconst uint t_end = min(args.kv_len, t_start + chunk);\n\
         \tconst ulong kv_base = (ulong)kv_head * (ulong)args.kv_len * 32ul;\n\
         \tthreadgroup float s_m[4u * NUM_SGS];\n\
         \tthreadgroup float s_l[4u * NUM_SGS];\n\
         \tthreadgroup {vec_f} s_acc[4u * NUM_SGS * 32u];\n\
         \tfor (uint g0 = 0u; g0 < gqa_ratio; g0 += 4u) {{\n\
         \t\tconst uint g_cnt = min(4u, gqa_ratio - g0);\n\
         \t\tconst uint qh0 = q_base + g0;\n\
         \t\tconst uint qh1 = qh0 + 1u;\n\
         \t\tconst uint qh2 = qh0 + 2u;\n\
         \t\tconst uint qh3 = qh0 + 3u;\n\
         \t\tconst {vec_f} q0 = (qh0 < args.num_q_heads) ? {vec_f}(Q[(ulong)qh0 * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \t\tconst {vec_f} q1 = (g_cnt > 1u && qh1 < args.num_q_heads) ? {vec_f}(Q[(ulong)qh1 * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \t\tconst {vec_f} q2 = (g_cnt > 2u && qh2 < args.num_q_heads) ? {vec_f}(Q[(ulong)qh2 * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \t\tconst {vec_f} q3 = (g_cnt > 3u && qh3 < args.num_q_heads) ? {vec_f}(Q[(ulong)qh3 * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \t\t{vec_f} a0 = {vec_f}(0.0f), a1 = {vec_f}(0.0f), a2 = {vec_f}(0.0f), a3 = {vec_f}(0.0f);\n\
         \t\tfloat m0 = -INFINITY, m1 = -INFINITY, m2 = -INFINITY, m3 = -INFINITY;\n\
         \t\tfloat l0 = 0.0f, l1 = 0.0f, l2 = 0.0f, l3 = 0.0f;\n\
         \t\tfor (uint t = t_start + sg; t < t_end; t += NUM_SGS) {{\n\
         \t\t\tulong off = kv_base + (ulong)t * 32ul + (ulong)lane;\n\
         \t\t\t{vec_f} k_vec = {vec_f}(K[off]);\n\
         \t\t\t{vec_f} v_vec = {vec_f}(V[off]);\n\
         \t\t\t{{ float sc = simd_sum(dot(q0, k_vec)) * args.scale; float nm = max(m0, sc); float al = (l0 == 0.0f) ? 0.0f : fast::exp2((m0 - nm) * LOG2E); float p = fast::exp2((sc - nm) * LOG2E); a0 = fma(v_vec, {vec_f}(p), a0 * al); l0 = fma(l0, al, p); m0 = nm; }}\n\
         \t\t\tif (g_cnt > 1u) {{ float sc = simd_sum(dot(q1, k_vec)) * args.scale; float nm = max(m1, sc); float al = (l1 == 0.0f) ? 0.0f : fast::exp2((m1 - nm) * LOG2E); float p = fast::exp2((sc - nm) * LOG2E); a1 = fma(v_vec, {vec_f}(p), a1 * al); l1 = fma(l1, al, p); m1 = nm; }}\n\
         \t\t\tif (g_cnt > 2u) {{ float sc = simd_sum(dot(q2, k_vec)) * args.scale; float nm = max(m2, sc); float al = (l2 == 0.0f) ? 0.0f : fast::exp2((m2 - nm) * LOG2E); float p = fast::exp2((sc - nm) * LOG2E); a2 = fma(v_vec, {vec_f}(p), a2 * al); l2 = fma(l2, al, p); m2 = nm; }}\n\
         \t\t\tif (g_cnt > 3u) {{ float sc = simd_sum(dot(q3, k_vec)) * args.scale; float nm = max(m3, sc); float al = (l3 == 0.0f) ? 0.0f : fast::exp2((m3 - nm) * LOG2E); float p = fast::exp2((sc - nm) * LOG2E); a3 = fma(v_vec, {vec_f}(p), a3 * al); l3 = fma(l3, al, p); m3 = nm; }}\n\
         \t\t}}\n\
         \t\tif (lane == 0u) {{\n\
         \t\t\ts_m[0u * NUM_SGS + sg] = m0; s_l[0u * NUM_SGS + sg] = l0;\n\
         \t\t\tif (g_cnt > 1u) {{ s_m[1u * NUM_SGS + sg] = m1; s_l[1u * NUM_SGS + sg] = l1; }}\n\
         \t\t\tif (g_cnt > 2u) {{ s_m[2u * NUM_SGS + sg] = m2; s_l[2u * NUM_SGS + sg] = l2; }}\n\
         \t\t\tif (g_cnt > 3u) {{ s_m[3u * NUM_SGS + sg] = m3; s_l[3u * NUM_SGS + sg] = l3; }}\n\
         \t\t}}\n\
         \t\ts_acc[(0u * NUM_SGS + sg) * 32u + lane] = a0;\n\
         \t\tif (g_cnt > 1u) s_acc[(1u * NUM_SGS + sg) * 32u + lane] = a1;\n\
         \t\tif (g_cnt > 2u) s_acc[(2u * NUM_SGS + sg) * 32u + lane] = a2;\n\
         \t\tif (g_cnt > 3u) s_acc[(3u * NUM_SGS + sg) * 32u + lane] = a3;\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tif (sg < g_cnt) {{\n\
         \t\t\tconst uint g = sg;\n\
         \t\t\tconst uint qh = q_base + g0 + g;\n\
         \t\t\tif (qh < args.num_q_heads) {{\n\
         \t\t\t\tfloat m_g = -INFINITY;\n\
         \t\t\t\tfor (uint s = 0u; s < NUM_SGS; ++s) {{\n\
         \t\t\t\t\tif (s_l[g * NUM_SGS + s] > 0.0f) m_g = max(m_g, s_m[g * NUM_SGS + s]);\n\
         \t\t\t\t}}\n\
         \t\t\t\tfloat l_g = 0.0f;\n\
         \t\t\t\t{vec_f} out_v = {vec_f}(0.0f);\n\
         \t\t\t\tfor (uint s = 0u; s < NUM_SGS; ++s) {{\n\
         \t\t\t\t\tfloat sl = s_l[g * NUM_SGS + s];\n\
         \t\t\t\t\tif (sl > 0.0f) {{\n\
         \t\t\t\t\t\tfloat w = fast::exp2((s_m[g * NUM_SGS + s] - m_g) * LOG2E);\n\
         \t\t\t\t\t\tl_g += sl * w;\n\
         \t\t\t\t\t\tout_v = fma(s_acc[(g * NUM_SGS + s) * 32u + lane], {vec_f}(w), out_v);\n\
         \t\t\t\t\t}}\n\
         \t\t\t\t}}\n\
         \t\t\t\tulong pslot = (ulong)qh * (ulong)args.num_splits + (ulong)split_id;\n\
         \t\t\t\tif (lane == 0u) {{\n\
         \t\t\t\t\tpart_m[pslot] = m_g;\n\
         \t\t\t\t\tpart_l[pslot] = l_g;\n\
         \t\t\t\t}}\n\
         \t\t\t\tpart_acc[pslot * 32ul + (ulong)lane] = out_v;\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         }}\n\
         kernel void taut_tile_gqa_decode_reduce_f16_{suffix}(\n\
         \tdevice const float* part_m [[buffer(0)]],\n\
         \tdevice const float* part_l [[buffer(1)]],\n\
         \tdevice const {vec_f}* part_acc [[buffer(2)]],\n\
         \tdevice {vec_h}* Out [[buffer(3)]],\n\
         \tconstant GqaDecodeArgs& args [[buffer(4)]],\n\
         \tuint q_head [[threadgroup_position_in_grid]],\n\
         \tuint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tif (q_head >= args.num_q_heads) return;\n\
         \tconstexpr float LOG2E = 1.4426950408889634f;\n\
         \tconst ulong base = (ulong)q_head * (ulong)args.num_splits;\n\
         \tfloat m_glob = -INFINITY;\n\
         \tfor (uint s = 0u; s < args.num_splits; ++s) {{\n\
         \t\tif (part_l[base + s] > 0.0f) m_glob = max(m_glob, part_m[base + s]);\n\
         \t}}\n\
         \tfloat l_glob = 0.0f;\n\
         \t{vec_f} out_v = {vec_f}(0.0f);\n\
         \tfor (uint s = 0u; s < args.num_splits; ++s) {{\n\
         \t\tfloat pl = part_l[base + s];\n\
         \t\tif (pl > 0.0f) {{\n\
         \t\t\tfloat w = fast::exp2((part_m[base + s] - m_glob) * LOG2E);\n\
         \t\t\tl_glob += pl * w;\n\
         \t\t\tout_v = fma(part_acc[(base + s) * 32ul + (ulong)lane], {vec_f}(w), out_v);\n\
         \t\t}}\n\
         \t}}\n\
         \tfloat inv_l = (l_glob > 0.0f) ? (1.0f / l_glob) : 0.0f;\n\
         \tOut[(ulong)q_head * 32ul + (ulong)lane] = {vec_h}(out_v * inv_l);\n\
         }}\n"
    )
}

pub fn emit_tile_gqa_decode_objc_header(
    cfg_d64: TileGqaDecodeConfig,
    cfg_d128: TileGqaDecodeConfig,
) -> String {
    let c64 = cfg_d64.normalized();
    let c128 = cfg_d128.normalized();
    let msl = format!(
        "// Auto-generated by Taut Tile-IR (`taut_gpu::tile_ir::emit_metal::emit_tile_gqa_decode_objc_header`)\n\
         #include <metal_stdlib>\n\
         using namespace metal;\n\
         struct GqaDecodeArgs {{ uint num_q_heads; uint num_kv_heads; uint kv_len; uint head_dim; uint num_splits; float scale; }};\n\
         {}\n\
         {}",
        emit_tile_gqa_decode_kernel_body("d64", c64),
        emit_tile_gqa_decode_kernel_body("d128", c128),
    );
    let mut escaped = String::new();
    for line in msl.lines() {
        let esc = line
            .replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\t', "\\t");
        escaped.push_str(&format!("    \"{}\\n\"\n", esc));
    }
    format!(
        "// DO NOT EDIT — Auto-generated verbatim by `taut_gpu::tile_ir::emit_metal::emit_tile_gqa_decode_objc_header`.\n\
         // Checked byte-for-byte by `cargo test -p taut-gpu tile_ir_generated_metal_gqa_decode_header_is_byte_exact`.\n\
         #ifndef TAUT_TILE_GQA_DECODE_GENERATED_H\n\
         #define TAUT_TILE_GQA_DECODE_GENERATED_H\n\
         static const uint32_t kTautTileGqaDecodeD64ThreadsPerTg = {}u;\n\
         static const uint32_t kTautTileGqaDecodeD64NumSplits = {}u;\n\
         static const uint32_t kTautTileGqaDecodeD64SmemBytes = {}u;\n\
         static const uint32_t kTautTileGqaDecodeD128ThreadsPerTg = {}u;\n\
         static const uint32_t kTautTileGqaDecodeD128NumSplits = {}u;\n\
         static const uint32_t kTautTileGqaDecodeD128SmemBytes = {}u;\n\
         static NSString* const kTautTileGqaDecodeMsl = @(\n\
         {escaped});\n\
         #endif\n",
        c64.threads_per_tg(),
        c64.num_splits,
        c64.smem_bytes(),
        c128.threads_per_tg(),
        c128.num_splits,
        c128.smem_bytes(),
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TileMoeSwigluConfig {
    pub rows_per_tg: u32,
}

impl TileMoeSwigluConfig {
    pub fn apple_silicon_default() -> Self {
        Self { rows_per_tg: 4 }
    }

    pub fn normalized(self) -> Self {
        Self {
            rows_per_tg: self.rows_per_tg.clamp(1, 8),
        }
    }

    pub fn threads_per_tg(self) -> u32 {
        self.normalized().rows_per_tg * 32
    }
}

pub fn emit_tile_moe_swiglu_objc_header(cfg: TileMoeSwigluConfig) -> String {
    let n = cfg.normalized();
    let rptg = n.rows_per_tg;
    let msl = format!(
        "// Auto-generated by Taut Tile-IR (`taut_gpu::tile_ir::emit_metal::emit_tile_moe_swiglu_objc_header`)\n\
         #include <metal_stdlib>\n\
         using namespace metal;\n\
         struct MoeSwigluArgs {{ uint hidden_dim; uint inter_dim; uint top_k; uint num_experts; }};\n\
         kernel void taut_tile_moe_swiglu_f16(\n\
         \tdevice const half4* x [[buffer(0)]],\n\
         \tdevice const half4* w_gate [[buffer(1)]],\n\
         \tdevice const half4* w_up [[buffer(2)]],\n\
         \tdevice const uint* expert_ids [[buffer(3)]],\n\
         \tdevice const float* expert_weights [[buffer(4)]],\n\
         \tdevice half* out [[buffer(5)]],\n\
         \tconstant MoeSwigluArgs& args [[buffer(6)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]],\n\
         \tuint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconst uint row = tgid.x * {rptg}u + sg;\n\
         \tconst uint slot = tgid.y;\n\
         \tif (row >= args.inter_dim || slot >= args.top_k) return;\n\
         \tconst uint eid = expert_ids[slot];\n\
         \tif (eid >= args.num_experts) return;\n\
         \tconst float route_w = expert_weights[slot];\n\
         \tconst uint k4_len = args.hidden_dim >> 2;\n\
         \tconst ulong row_base = ((ulong)eid * (ulong)args.inter_dim + (ulong)row) * (ulong)k4_len;\n\
         \tfloat acc_g = 0.0f;\n\
         \tfloat acc_u = 0.0f;\n\
         \tuint k4 = lane;\n\
         \tfor (; k4 + 32u < k4_len; k4 += 64u) {{\n\
         \t\tfloat4 x0 = float4(x[k4]);\n\
         \t\tfloat4 x1 = float4(x[k4 + 32u]);\n\
         \t\tacc_g += dot(x0, float4(w_gate[row_base + k4])) + dot(x1, float4(w_gate[row_base + k4 + 32u]));\n\
         \t\tacc_u += dot(x0, float4(w_up[row_base + k4])) + dot(x1, float4(w_up[row_base + k4 + 32u]));\n\
         \t}}\n\
         \tfor (; k4 < k4_len; k4 += 32u) {{\n\
         \t\tfloat4 xv = float4(x[k4]);\n\
         \t\tacc_g += dot(xv, float4(w_gate[row_base + k4]));\n\
         \t\tacc_u += dot(xv, float4(w_up[row_base + k4]));\n\
         \t}}\n\
         \tfloat g = simd_sum(acc_g);\n\
         \tfloat u = simd_sum(acc_u);\n\
         \tif (lane == 0u) {{\n\
         \t\tfloat silu_g = g / (1.0f + fast::exp(-g));\n\
         \t\tout[(ulong)slot * (ulong)args.inter_dim + (ulong)row] = half(silu_g * u * route_w);\n\
         \t}}\n\
         }}\n"
    );
    let mut escaped = String::new();
    for line in msl.lines() {
        let esc = line
            .replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\t', "\\t");
        escaped.push_str(&format!("    \"{}\\n\"\n", esc));
    }
    format!(
        "// DO NOT EDIT — Auto-generated verbatim by `taut_gpu::tile_ir::emit_metal::emit_tile_moe_swiglu_objc_header`.\n\
         // Checked byte-for-byte by `cargo test -p taut-gpu tile_ir_generated_metal_moe_swiglu_header_is_byte_exact`.\n\
         #ifndef TAUT_TILE_MOE_SWIGLU_GENERATED_H\n\
         #define TAUT_TILE_MOE_SWIGLU_GENERATED_H\n\
         static const uint32_t kTautTileMoeSwigluRowsPerTg = {}u;\n\
         static const uint32_t kTautTileMoeSwigluThreadsPerTg = {}u;\n\
         static NSString* const kTautTileMoeSwigluMsl = @(\n\
         {escaped});\n\
         #endif\n",
        rptg,
        n.threads_per_tg(),
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TileFlashAttnBwdConfig {
    pub head_dim: u32,
    pub rows_per_tg: u32,
    pub block_tile: u32,
}

impl TileFlashAttnBwdConfig {
    pub fn apple_silicon_default(head_dim: u32) -> Self {
        Self {
            head_dim: if head_dim <= 64 { 64 } else { 128 },
            rows_per_tg: 4,
            block_tile: 16,
        }
    }

    pub fn normalized(self) -> Self {
        Self {
            head_dim: if self.head_dim <= 64 { 64 } else { 128 },
            rows_per_tg: self.rows_per_tg.clamp(2, 8),
            block_tile: self.block_tile.clamp(8, 32),
        }
    }

    pub fn threads_per_tg(self) -> u32 {
        self.normalized().rows_per_tg * 32
    }

    pub fn smem_bytes(self) -> u32 {
        let n = self.normalized();
        // sA[block_tile][head_dim] + sB[block_tile][head_dim] in half + sL[block_tile] + sD[block_tile] in float
        n.block_tile * n.head_dim * 2 * 2 + n.block_tile * 8
    }
}

fn emit_tile_flash_attn_bwd_kernels_for_dim(cfg: TileFlashAttnBwdConfig) -> String {
    let n = cfg.normalized();
    let d = n.head_dim;
    let rptg = n.rows_per_tg;
    let bt = n.block_tile;
    let vec_h = if d == 128 { "half4" } else { "half2" };
    let vec_f = if d == 128 { "float4" } else { "float2" };
    let suffix = if d == 128 { "d128" } else { "d64" };
    format!(
        "kernel void taut_tile_flash_attn_bwd_prep_f16_{suffix}(\n\
         \tdevice const {vec_h}* O [[buffer(0)]],\n\
         \tdevice const {vec_h}* dO [[buffer(1)]],\n\
         \tdevice float* D_out [[buffer(2)]],\n\
         \tconstant FlashAttnBwdArgs& args [[buffer(3)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]],\n\
         \tuint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconst uint row = tgid.x * {rptg}u + sg;\n\
         \tconst uint head = tgid.y;\n\
         \tif (head >= args.num_heads || row >= args.seq_len) return;\n\
         \tulong idx = ((ulong)head * (ulong)args.seq_len + (ulong)row) * 32ul + (ulong)lane;\n\
         \tfloat d_val = simd_sum(dot({vec_f}(dO[idx]), {vec_f}(O[idx])));\n\
         \tif (lane == 0u) {{\n\
         \t\tD_out[(ulong)head * (ulong)args.seq_len + (ulong)row] = d_val;\n\
         \t}}\n\
         }}\n\
         kernel void taut_tile_flash_attn_bwd_dq_f16_{suffix}(\n\
         \tdevice const {vec_h}* Q [[buffer(0)]],\n\
         \tdevice const {vec_h}* K [[buffer(1)]],\n\
         \tdevice const {vec_h}* V [[buffer(2)]],\n\
         \tdevice const {vec_h}* dO [[buffer(3)]],\n\
         \tdevice const float* L [[buffer(4)]],\n\
         \tdevice const float* D_buf [[buffer(5)]],\n\
         \tdevice {vec_h}* dQ [[buffer(6)]],\n\
         \tconstant FlashAttnBwdArgs& args [[buffer(7)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]],\n\
         \tuint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconstexpr uint RPTG = {rptg}u;\n\
         \tconstexpr uint BT = {bt}u;\n\
         \tconstexpr float LOG2E = 1.4426950408889634f;\n\
         \tconst uint head = tgid.y;\n\
         \tif (head >= args.num_heads) return;\n\
         \tconst uint qi = tgid.x * RPTG + sg;\n\
         \tconst bool active = qi < args.seq_len;\n\
         \tconst ulong h_row_base = (ulong)head * (ulong)args.seq_len;\n\
         \tconst {vec_f} q_reg = active ? {vec_f}(Q[(h_row_base + (ulong)qi) * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \tconst {vec_f} do_reg = active ? {vec_f}(dO[(h_row_base + (ulong)qi) * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \tconst float l_i = active ? L[h_row_base + (ulong)qi] : 0.0f;\n\
         \tconst float d_i = active ? D_buf[h_row_base + (ulong)qi] : 0.0f;\n\
         \t{vec_f} dq_acc = {vec_f}(0.0f);\n\
         \tthreadgroup {vec_h} sK[BT * 32u];\n\
         \tthreadgroup {vec_h} sV[BT * 32u];\n\
         \tconst uint max_qi = min(args.seq_len, tgid.x * RPTG + RPTG);\n\
         \tconst uint j_limit = (args.causal != 0u) ? max_qi : args.seq_len;\n\
         \tfor (uint j0 = 0u; j0 < j_limit; j0 += BT) {{\n\
         \t\tfor (uint r = sg; r < BT; r += RPTG) {{\n\
         \t\t\tuint kj = j0 + r;\n\
         \t\t\tif (kj < args.seq_len) {{\n\
         \t\t\t\tulong kidx = (h_row_base + (ulong)kj) * 32ul + (ulong)lane;\n\
         \t\t\t\tsK[r * 32u + lane] = K[kidx];\n\
         \t\t\t\tsV[r * 32u + lane] = V[kidx];\n\
         \t\t\t}} else {{\n\
         \t\t\t\tsK[r * 32u + lane] = {vec_h}(0.0h);\n\
         \t\t\t\tsV[r * 32u + lane] = {vec_h}(0.0h);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tif (active) {{\n\
         \t\t\tconst uint j_end = min(BT, args.seq_len - j0);\n\
         \t\t\tfor (uint jj = 0u; jj < j_end; ++jj) {{\n\
         \t\t\t\tuint kj = j0 + jj;\n\
         \t\t\t\tif (args.causal != 0u && kj > qi) break;\n\
         \t\t\t\t{vec_f} k_vec = {vec_f}(sK[jj * 32u + lane]);\n\
         \t\t\t\t{vec_f} v_vec = {vec_f}(sV[jj * 32u + lane]);\n\
         \t\t\t\tfloat s = simd_sum(dot(q_reg, k_vec)) * args.scale;\n\
         \t\t\t\tfloat p = fast::exp2((s - l_i) * LOG2E);\n\
         \t\t\t\tfloat dp = simd_sum(dot(do_reg, v_vec));\n\
         \t\t\t\tfloat ds = p * (dp - d_i) * args.scale;\n\
         \t\t\t\tdq_acc = fma(k_vec, {vec_f}(ds), dq_acc);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         \tif (active) {{\n\
         \t\tdQ[(h_row_base + (ulong)qi) * 32ul + (ulong)lane] = {vec_h}(dq_acc);\n\
         \t}}\n\
         }}\n\
         kernel void taut_tile_flash_attn_bwd_dkv_f16_{suffix}(\n\
         \tdevice const {vec_h}* Q [[buffer(0)]],\n\
         \tdevice const {vec_h}* K [[buffer(1)]],\n\
         \tdevice const {vec_h}* V [[buffer(2)]],\n\
         \tdevice const {vec_h}* dO [[buffer(3)]],\n\
         \tdevice const float* L [[buffer(4)]],\n\
         \tdevice const float* D_buf [[buffer(5)]],\n\
         \tdevice {vec_h}* dK [[buffer(6)]],\n\
         \tdevice {vec_h}* dV [[buffer(7)]],\n\
         \tconstant FlashAttnBwdArgs& args [[buffer(8)]],\n\
         \tuint2 tgid [[threadgroup_position_in_grid]],\n\
         \tuint sg [[simdgroup_index_in_threadgroup]],\n\
         \tuint lane [[thread_index_in_simdgroup]]\n\
         ) {{\n\
         \tconstexpr uint RPTG = {rptg}u;\n\
         \tconstexpr uint BT = {bt}u;\n\
         \tconstexpr float LOG2E = 1.4426950408889634f;\n\
         \tconst uint head = tgid.y;\n\
         \tif (head >= args.num_heads) return;\n\
         \tconst uint kj = tgid.x * RPTG + sg;\n\
         \tconst bool active = kj < args.seq_len;\n\
         \tconst ulong h_row_base = (ulong)head * (ulong)args.seq_len;\n\
         \tconst {vec_f} k_reg = active ? {vec_f}(K[(h_row_base + (ulong)kj) * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \tconst {vec_f} v_reg = active ? {vec_f}(V[(h_row_base + (ulong)kj) * 32ul + (ulong)lane]) : {vec_f}(0.0f);\n\
         \t{vec_f} dk_acc = {vec_f}(0.0f);\n\
         \t{vec_f} dv_acc = {vec_f}(0.0f);\n\
         \tthreadgroup {vec_h} sQ[BT * 32u];\n\
         \tthreadgroup {vec_h} sdO[BT * 32u];\n\
         \tthreadgroup float sL[BT];\n\
         \tthreadgroup float sD[BT];\n\
         \tconst uint i_start = (args.causal != 0u) ? ((tgid.x * RPTG) / BT) * BT : 0u;\n\
         \tfor (uint i0 = i_start; i0 < args.seq_len; i0 += BT) {{\n\
         \t\tfor (uint r = sg; r < BT; r += RPTG) {{\n\
         \t\t\tuint qi = i0 + r;\n\
         \t\t\tif (qi < args.seq_len) {{\n\
         \t\t\t\tulong qidx = (h_row_base + (ulong)qi) * 32ul + (ulong)lane;\n\
         \t\t\t\tsQ[r * 32u + lane] = Q[qidx];\n\
         \t\t\t\tsdO[r * 32u + lane] = dO[qidx];\n\
         \t\t\t\tif (lane == 0u) {{\n\
         \t\t\t\t\tsL[r] = L[h_row_base + (ulong)qi];\n\
         \t\t\t\t\tsD[r] = D_buf[h_row_base + (ulong)qi];\n\
         \t\t\t\t}}\n\
         \t\t\t}} else {{\n\
         \t\t\t\tsQ[r * 32u + lane] = {vec_h}(0.0h);\n\
         \t\t\t\tsdO[r * 32u + lane] = {vec_h}(0.0h);\n\
         \t\t\t\tif (lane == 0u) {{ sL[r] = 0.0f; sD[r] = 0.0f; }}\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t\tif (active) {{\n\
         \t\t\tconst uint i_end = min(BT, args.seq_len - i0);\n\
         \t\t\tfor (uint ii = 0u; ii < i_end; ++ii) {{\n\
         \t\t\t\tuint qi = i0 + ii;\n\
         \t\t\t\tif (args.causal != 0u && qi < kj) continue;\n\
         \t\t\t\t{vec_f} q_vec = {vec_f}(sQ[ii * 32u + lane]);\n\
         \t\t\t\t{vec_f} do_vec = {vec_f}(sdO[ii * 32u + lane]);\n\
         \t\t\t\tfloat s = simd_sum(dot(q_vec, k_reg)) * args.scale;\n\
         \t\t\t\tfloat p = fast::exp2((s - sL[ii]) * LOG2E);\n\
         \t\t\t\tfloat dp = simd_sum(dot(do_vec, v_reg));\n\
         \t\t\t\tfloat ds = p * (dp - sD[ii]) * args.scale;\n\
         \t\t\t\tdv_acc = fma(do_vec, {vec_f}(p), dv_acc);\n\
         \t\t\t\tdk_acc = fma(q_vec, {vec_f}(ds), dk_acc);\n\
         \t\t\t}}\n\
         \t\t}}\n\
         \t\tthreadgroup_barrier(mem_flags::mem_threadgroup);\n\
         \t}}\n\
         \tif (active) {{\n\
         \t\tulong out_idx = (h_row_base + (ulong)kj) * 32ul + (ulong)lane;\n\
         \t\tdK[out_idx] = {vec_h}(dk_acc);\n\
         \t\tdV[out_idx] = {vec_h}(dv_acc);\n\
         \t}}\n\
         }}\n"
    )
}

pub fn emit_tile_flash_attn_bwd_objc_header(
    cfg_d64: TileFlashAttnBwdConfig,
    cfg_d128: TileFlashAttnBwdConfig,
) -> String {
    let c64 = cfg_d64.normalized();
    let c128 = cfg_d128.normalized();
    let msl = format!(
        "// Auto-generated by Taut Tile-IR (`taut_gpu::tile_ir::emit_metal::emit_tile_flash_attn_bwd_objc_header`)\n\
         #include <metal_stdlib>\n\
         using namespace metal;\n\
         struct FlashAttnBwdArgs {{ uint num_heads; uint seq_len; uint head_dim; float scale; uint causal; }};\n\
         {}\n\
         {}",
        emit_tile_flash_attn_bwd_kernels_for_dim(c64),
        emit_tile_flash_attn_bwd_kernels_for_dim(c128),
    );
    let mut escaped = String::new();
    for line in msl.lines() {
        let esc = line
            .replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\t', "\\t");
        escaped.push_str(&format!("    \"{}\\n\"\n", esc));
    }
    format!(
        "// DO NOT EDIT — Auto-generated verbatim by `taut_gpu::tile_ir::emit_metal::emit_tile_flash_attn_bwd_objc_header`.\n\
         // Checked byte-for-byte by `cargo test -p taut-gpu tile_ir_generated_metal_flash_attn_bwd_header_is_byte_exact`.\n\
         #ifndef TAUT_TILE_FLASH_ATTN_BWD_GENERATED_H\n\
         #define TAUT_TILE_FLASH_ATTN_BWD_GENERATED_H\n\
         static const uint32_t kTautTileFlashAttnBwdD64RowsPerTg = {}u;\n\
         static const uint32_t kTautTileFlashAttnBwdD64ThreadsPerTg = {}u;\n\
         static const uint32_t kTautTileFlashAttnBwdD64SmemBytes = {}u;\n\
         static const uint32_t kTautTileFlashAttnBwdD128RowsPerTg = {}u;\n\
         static const uint32_t kTautTileFlashAttnBwdD128ThreadsPerTg = {}u;\n\
         static const uint32_t kTautTileFlashAttnBwdD128SmemBytes = {}u;\n\
         static NSString* const kTautTileFlashAttnBwdMsl = @(\n\
         {escaped});\n\
         #endif\n",
        c64.rows_per_tg,
        c64.threads_per_tg(),
        c64.smem_bytes(),
        c128.rows_per_tg,
        c128.threads_per_tg(),
        c128.smem_bytes(),
    )
}

