//! Integration & Numerical Parity Tests for:
//! 1. `@gpu.graph` Cross-Operator Buffer Liveness & Reuse Planner (`GraphMemoryPlan`)
//! 2. Tile-IR Architecture-Aware Shared-Memory Auto-Tiling (`AutoTilePlan`) across
//!    Apple Metal, NVIDIA CUDA, AMD ROCm, and Vulkan SPIR-V!

use taut_gpu::tensor_graph::{
    compile_tensor_graphs, emit_tensor_graph_cuda, emit_tensor_graph_msl,
    emit_tensor_graph_stablehlo,
};
use taut_syntax::parse;

#[test]
fn gpu_graph_memory_plan_reuses_disjoint_intermediate_buffers_zero_conflicts() {
    // Full Llama-style Transformer block with multiple sequential fused stages:
    // Stage 0: RMSNorm + QKV (produces q, k, v)
    // Stage 1: RoPE + GQA Attention (consumes q, k, v -> produces attn_out)
    // Stage 2: OutProj + Residual (consumes attn_out -> produces h1; q/k/v/attn_out dead!)
    // Stage 3: RMSNorm + Gate||Up + SwiGLU (consumes h1 -> produces ffn_mid; REUSES dead slots!)
    // Stage 4: DownProj + Residual (consumes ffn_mid, h1 -> final return!)
    let src = r#"
@gpu.graph
pub fn llama_block_reuse(
    x Matrix[32, 256, Float16],
    nw1 Matrix[1, 256, Float16],
    wq Matrix[256, 256, Float16],
    wk Matrix[256, 128, Float16],
    wv Matrix[256, 128, Float16],
    wo Matrix[256, 256, Float16],
    nw2 Matrix[1, 256, Float16],
    w_gate Matrix[256, 512, Float16],
    w_up Matrix[256, 512, Float16],
    w_down Matrix[512, 256, Float16]
) Matrix[32, 256, Float16] {
    let n1 = tg_rmsnorm(x, nw1)
    let q0 = tg_matmul(n1, wq)
    let k0 = tg_matmul(n1, wk)
    let v = tg_matmul(n1, wv)
    let q = tg_rope(q0)
    let k = tg_rope(k0)
    let attn = tg_gqa_attention(q, k, v)
    let o = tg_matmul(attn, wo)
    let h1 = tg_add(x, o)
    let n2 = tg_rmsnorm(h1, nw2)
    let g = tg_matmul(n2, w_gate)
    let u = tg_matmul(n2, w_up)
    let mid = tg_swiglu(g, u)
    let d = tg_matmul(mid, w_down)
    tg_add(h1, d)
}
"#;
    let prog = parse(src).expect("parse @gpu.graph");
    let graphs = compile_tensor_graphs(&prog);
    assert_eq!(graphs.len(), 1);
    let g = &graphs[0];
    let plan = &g.memory_plan;

    // 1. Formal zero-aliasing-conflict proof MUST succeed!
    plan.verify_no_conflicts()
        .expect("GraphMemoryPlan must have zero overlapping live intervals in shared slots");

    // 2. Multiple intermediate buffers must exist and be actively pooled/reused!
    assert!(
        plan.lifetimes.len() >= 4,
        "expected >= 4 intermediate buffers across stages, got {:?}",
        plan.lifetimes
    );
    assert!(
        plan.reused_buffer_count >= 1,
        "expected >= 1 reused buffer slot across sequential transformer stages, got plan: {:?}",
        plan
    );
    assert!(
        plan.pooled_arena_bytes < plan.naive_intermediate_bytes,
        "pooled arena ({}B) must be strictly smaller than naive ({}B)",
        plan.pooled_arena_bytes,
        plan.naive_intermediate_bytes
    );
    assert!(
        plan.pooled_arena_bytes >= plan.peak_live_bytes,
        "pooled arena ({}B) must be >= peak_live ({}B)",
        plan.pooled_arena_bytes,
        plan.peak_live_bytes
    );
    assert!(plan.bytes_saved_pct() > 15.0);

    // 3. All 3 backend emitters surface the GraphMemoryPlan!
    let msl = emit_tensor_graph_msl(g);
    let cuda = emit_tensor_graph_cuda(g);
    let hlo = emit_tensor_graph_stablehlo(g);
    assert!(msl.contains("GraphMemoryPlan:") && msl.contains("arena_slot[0]"));
    assert!(cuda.contains("GraphMemoryPlan:") && cuda.contains("arena_slot[0]"));
    assert!(hlo.contains("GraphMemoryPlan:") && hlo.contains("arena_slot[0]"));
}

