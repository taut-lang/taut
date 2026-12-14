use super::*;

fn validate_wgsl(source: &str) {
    let module = naga::front::wgsl::parse_str(source)
        .unwrap_or_else(|err| panic!("{}", err.emit_to_string(source)));
    naga::valid::Validator::new(naga::valid::ValidationFlags::all(), naga::valid::Capabilities::all())
        .validate(&module).unwrap_or_else(|err| panic!("{}", err.emit_to_string(source)));
}

#[test]
fn validates_wgsl_block_temps_range_snapshots_and_tuple_match() {
    let source = r#"
import taut_nn.gpu
@gpu.kernel
pub fn load(x__y UInt32, inout sink List[Float32]) { sink[gpu_global_id_x()] = x__y as Float32 }
@gpu.kernel
pub fn load__x(y UInt32, inout sink List[Float32]) { sink[gpu_global_id_x()] = y as Float32 }
@gpu.kernel
pub fn load__x__y() {}
@gpu.kernel
pub fn bound(inout out List[Float32]) {
var start = 0
let tn_blk_0 = 7
let x = { let y = tn_blk_0; y + 1 }
for j in start..{ start = gpu_local_id_x() as Int; 4 } {
    discard gpu_barrier()
}
out[gpu_global_id_x()] = x as Float32
}
@gpu.kernel
pub fn pairs(inout out List[Float32]) {
let x = gpu_local_id_x() as Int
let v = match (x, (true, 3)) {
    (0, (true, n)) if n == 3 => n
    _ => 5
}
out[gpu_global_id_x()] = v as Float32
}
"#;
    let program = taut_syntax::parse(source).unwrap();
    let rep = taut_verify::check_program(&program);
    assert!(rep.ok, "{:?}", rep.diagnostics);
    let wgsl = emit_wgsl(&program, &rep.mir.gpu_analysis()).unwrap();
    validate_wgsl(&wgsl);
    let msl = emit_msl(&program, &rep.mir.gpu_analysis());
    assert!(msl.find(" = start;").unwrap() < msl.find("start = ((int)").unwrap());
    assert!(msl.contains(" == 0)") && msl.contains(" == true)"));
}

#[test]
fn compiles_single_source_kernel_and_gpu_graph_to_msl_and_wgsl() {
    let src = r#"
import taut_nn.gpu
@gpu.struct("std430")
pub record MatMulDims {
m UInt32
n UInt32
k UInt32
_pad UInt32
}

@gpu.kernel
pub fn matmul_kernel(
a List[Float32],
b List[Float32],
inout c List[Float32],
dims MatMulDims,
) {
let row = gpu_global_id_y()
let col = gpu_global_id_x()
if row < (dims.m as Int) && col < (dims.n as Int) {
    var acc Float32 = 0.0 as Float32
    var p = 0
    while p < (dims.k as Int) {
        acc = acc + a[row * (dims.k as Int) + p] * b[p * (dims.n as Int) + col]
        p += 1
    }
    c[row * (dims.n as Int) + col] = acc
}
}

@gpu.kernel
pub fn tiled_shared_matmul(
a List[Float32],
b List[Float32],
inout c List[Float32],
dims MatMulDims,
) {
var tile_a = gpu_shared_f32(16)
var tile_b = gpu_shared_f32(16)
let lx = gpu_local_id_x()
let ly = gpu_local_id_y()
let row = gpu_group_id_y() * 4 + ly
let col = gpu_group_id_x() * 4 + lx
tile_a[ly * 4 + lx] = a[row * (dims.k as Int) + lx]
tile_b[ly * 4 + lx] = b[ly * (dims.n as Int) + col]
discard gpu_barrier()
var acc Float32 = 0.0 as Float32
var p = 0
while p < 4 {
    acc = acc + tile_a[ly * 4 + p] * tile_b[p * 4 + lx]
    p += 1
}
c[row * (dims.n as Int) + col] = acc
}

@gpu.kernel("elementwise")
pub fn scale_bias(x List[Float32], bias List[Float32], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    out[i] = x[i] * (2.0 as Float32) + bias[i]
}
}

@gpu.kernel("elementwise")
pub fn relu_act(x List[Float32], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    let v = x[i]
    out[i] = if v > (0.0 as Float32) { v } else { 0.0 as Float32 }
}
}

@gpu.graph
pub fn mlp_layer(a List[Float32], b List[Float32], bias List[Float32], dims MatMulDims, n UInt32) List[Float32] {
var mm List[Float32] = list_filled(16, 0.0 as Float32)
var biased List[Float32] = list_filled(16, 0.0 as Float32)
var act List[Float32] = list_filled(16, 0.0 as Float32)
matmul_kernel(a, b, mm, dims)
scale_bias(mm, bias, biased, n)
relu_act(biased, act, n)
act
}
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    assert_eq!(rep.mir.gpu_graphs.len(), 1);
    let plan = &rep.mir.gpu_analysis().gpu_graphs[0];
    assert_eq!(plan.nodes.len(), 3);
    assert_eq!(plan.fusions.len(), 1);
    assert_eq!(plan.fusions[0].fused_name, "scale_bias__fused__relu_act");

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(msl.contains("threadgroup float tile_a[16];"), "missing MSL shared memory:\n{}", msl);
    assert!(msl.contains("threadgroup_barrier(mem_flags::mem_threadgroup);"), "missing MSL barrier:\n{}", msl);
    assert!(msl.contains("kernel void scale_bias__fused__relu_act("));
    // Real AST fusion must inline `* 2.0f + bias[idx]` rather than hardcoded `a[idx] + b[idx]`!
    assert!(msl.contains("2.0f") && msl.contains("const float tn_fused_tmp ="), "expected AST-inlined MSL fusion:\n{}", msl);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).unwrap();
    validate_wgsl(&wgsl);
    assert!(wgsl.contains("var<workgroup> tiled_shared_matmul__tile_a: array<f32, 16>;"), "missing WGSL workgroup:\n{}", wgsl);
    assert!(wgsl.contains("workgroupBarrier();"), "missing WGSL barrier:\n{}", wgsl);
    assert!(wgsl.contains("fn scale_bias__fused__relu_act("));
    assert!(wgsl.contains("let tn_fused_tmp: f32 =") && wgsl.contains("select("), "expected real AST-inlined WGSL fusion:\n{}", wgsl);

    let webgpu = emit_webgpu_host_mjs(&prog, &rep.mir.gpu_analysis()).unwrap();
    assert!(webgpu.contains("export async function createTautWebGpu"));
    assert!(webgpu.contains("graph_mlp_layer:") && webgpu.contains("scale_bias__fused__relu_act"));

    // Negative control 1: Divergent `gpu_barrier()` inside thread-dependent branch -> E0842!
    let bad_barrier = r#"
import taut_nn.gpu
@gpu.kernel
pub fn bad_div_barrier(inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    discard gpu_barrier()
    out[i] = 1.0 as Float32
}
}
"#;
    let rep_div = taut_verify::check_program(&taut_syntax::parse(bad_barrier).unwrap());
    assert!(
        !rep_div.ok && rep_div.diagnostics.iter().any(|d| d.code == "E0842"),
        "expected E0842 divergent barrier error, got: {:?}",
        rep_div.diagnostics
    );

    // Negative control 2: Data race writing thread-invariant index `out[0]` -> E0843!
    let bad_race = r#"
import taut_nn.gpu
@gpu.kernel
pub fn bad_race_write(x List[Float32], inout out List[Float32]) {
let i = gpu_global_id_x()
out[0] = x[i]
}
"#;
    let rep_race = taut_verify::check_program(&taut_syntax::parse(bad_race).unwrap());
    assert!(
        !rep_race.ok && rep_race.diagnostics.iter().any(|d| d.code == "E0843"),
        "expected E0843 GPU data race error, got: {:?}",
        rep_race.diagnostics
    );

    // Zero-glue `gpu_embedded_msl()` / `gpu_embedded_wgsl()` compile-time shader inlining
    let emb_src = format!(
        "{}\npub fn get_msl() Text {{ gpu_embedded_msl() }}\npub fn get_wgsl() Text {{ gpu_embedded_wgsl() }}\n",
        src
    );
    let mut emb_prog = taut_syntax::parse(&emb_src).unwrap();
    { let ga = taut_verify::check_program(&emb_prog).mir.gpu_analysis(); inline_embedded_gpu_shaders_with_analysis(&mut emb_prog, &ga) }.unwrap();
    let has_inlined_msl = emb_prog.items.iter().any(|it| match it {
        Item::Fn(f) if f.name == "get_msl" => matches!(
            f.body.tail.as_deref().map(|e| &e.kind),
            Some(ExprKind::Str(s)) if s.contains("scale_bias__fused__relu_act")
        ),
        _ => false,
    });
    assert!(has_inlined_msl, "expected gpu_embedded_msl() to inline AST-fused MSL");

    // FP16 (`Float16` -> Metal `half` / WGSL `enable f16;` + `f16`) & BF16 (`BFloat16` -> Metal `bfloat`) shader emission
    let fp16_src = r#"
import taut_nn.gpu
@gpu.kernel(workgroup_size = (8, 8, 1))
pub fn fp16_mixed_dot(a List[Float16], b List[BFloat16], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    out[i] = (a[i] as Float32) + (b[i] as Float32)
}
}
"#;
    let fp16_prog = taut_syntax::parse(fp16_src).unwrap();
    let fp16_rep = taut_verify::check_program(&fp16_prog);
    assert!(fp16_rep.ok, "fp16 kernel verify failed: {:?}", fp16_rep.diagnostics);
    let fp16_msl = emit_msl(&fp16_prog, &fp16_rep.mir.gpu_analysis());
    assert!(
        fp16_msl.contains("device const half* a") && fp16_msl.contains("device const bfloat* b"),
        "expected native Metal half & bfloat buffers:\n{}",
        fp16_msl
    );
    let fp16_wgsl = emit_wgsl(&fp16_prog, &fp16_rep.mir.gpu_analysis()).expect("mixed f16+bf16 wgsl");
    validate_wgsl(&fp16_wgsl);
    assert!(
        fp16_wgsl.contains("enable f16;")
            && fp16_wgsl.contains("taut_bf16_to_f32(")
            && fp16_wgsl.contains("var<storage, read> fp16_mixed_dot__b: array<u32>;"),
        "expected exact 2-byte packed BF16 + f16 in WGSL:\n{}",
        fp16_wgsl
    );
    let fp16_mjs = emit_webgpu_host_mjs(&fp16_prog, &fp16_rep.mir.gpu_analysis()).expect("mixed f16+bf16 mjs");
    assert!(fp16_mjs.contains("taut_bf16_to_f32") && fp16_mjs.contains("shader-f16"));

    for source in [
        "import taut_nn.gpu\ntype Weight = BFloat16\n@gpu.kernel\npub fn copy(inout out List[Weight]) { let i = gpu_global_id_x(); out[i] = i as BFloat16 }",
        "import taut_nn.gpu\n@gpu.struct\npub record Pair { a BFloat16, b BFloat16 }\n@gpu.kernel\npub fn read(xs List[Pair], inout out List[Float32]) { let i = gpu_global_id_x(); out[i] = (xs[i].a as Float32) + (xs[i].b as Float32) }",
        "import taut_nn.gpu\n@gpu.kernel\npub fn narrow(inout out List[Float32]) { let i = gpu_global_id_x(); out[i] = (i as BFloat16) as Float32 }",
    ] {
        let prog = taut_syntax::parse(source).unwrap();
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let mir = rep.mir.gpu_analysis();
        let wgsl = emit_wgsl(&prog, &mir).expect("2-byte packed BFloat16 WGSL");
        validate_wgsl(&wgsl);
        assert!(wgsl.contains("taut_bf16_to_f32("), "missing bf16 helper:\n{wgsl}");
        let mut embedded = taut_syntax::parse(&format!("{source}\npub fn get_shader() Text {{ gpu_embedded_wgsl() }}")).unwrap();
        let emb_ga = taut_verify::check_program(&embedded).mir.gpu_analysis();
        inline_embedded_gpu_shaders_with_analysis(&mut embedded, &emb_ga).expect("embed bf16 wgsl");
    }
    let half_only = taut_syntax::parse(&fp16_src.replace("BFloat16", "Float16")).unwrap();
    let source = emit_wgsl(&half_only, &taut_verify::check_program(&half_only).mir.gpu_analysis()).unwrap();
    validate_wgsl(&source);
    assert!(source.contains("enable f16;") && source.contains("array<f16>"));

    // J3: `gpu_shared_f16` (`threadgroup half` / `var<workgroup> array<f16>`) + GPU math (`gpu_rsqrt`, `gpu_exp`) + 3-stage `@gpu.graph` fusion!
    let j3_src = r#"
import taut_nn.gpu
@gpu.kernel
pub fn tiled_f16_norm(x List[Float16], inout out List[Float16], n UInt32) {
var tile = gpu_shared_f16(16)
let tid = gpu_global_id_x()
let lx = gpu_local_id_x()
if lx < 16 {
    tile[lx] = x[tid]
}
discard gpu_barrier()
if tid < (n as Int) {
    let v Float32 = (tile[lx] as Float32) * gpu_rsqrt(4.0 as Float32)
    out[tid] = (v / ((1.0 as Float32) + gpu_exp(-v))) as Float16
}
}

@gpu.kernel("elementwise")
pub fn st_scale(x List[Float32], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    out[i] = x[i] * (2.0 as Float32)
}
}

@gpu.kernel("elementwise")
pub fn st_bias(x List[Float32], b List[Float32], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    out[i] = x[i] + b[i]
}
}

@gpu.kernel("elementwise")
pub fn st_silu(x List[Float32], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    let v = x[i]
    out[i] = v / ((1.0 as Float32) + gpu_exp(-v))
}
}

@gpu.graph
pub fn three_stage_chain(x List[Float32], b List[Float32], n UInt32) List[Float32] {
var t1 List[Float32] = list_filled(16, 0.0 as Float32)
var t2 List[Float32] = list_filled(16, 0.0 as Float32)
var out List[Float32] = list_filled(16, 0.0 as Float32)
st_scale(x, t1, n)
st_bias(t1, b, t2, n)
st_silu(t2, out, n)
out
}
"#;
    let j3_prog = taut_syntax::parse(j3_src).unwrap();
    let j3_rep = taut_verify::check_program(&j3_prog);
    assert!(j3_rep.ok, "J3 GPU verify failed: {:?}", j3_rep.diagnostics);
    assert_eq!(j3_rep.mir.gpu_graphs.len(), 1);
    assert_eq!(j3_rep.mir.gpu_graphs[0].fusions.len(), 1);
    assert_eq!(
        j3_rep.mir.gpu_graphs[0].fusions[0].fused_name,
        "st_scale__fused__st_bias__fused__st_silu"
    );
    let j3_msl = emit_msl(&j3_prog, &j3_rep.mir.gpu_analysis());
    assert!(
        j3_msl.contains("threadgroup half tile[16];")
            && j3_msl.contains("rsqrt(")
            && j3_msl.contains("kernel void st_scale__fused__st_bias__fused__st_silu(")
            && j3_msl.contains("tn_fused_tmp_0")
            && j3_msl.contains("tn_fused_tmp_1"),
        "expected J3 MSL shared_f16 + rsqrt + 3-stage fusion:\n{}",
        j3_msl
    );
    let j3_wgsl = emit_wgsl(&j3_prog, &j3_rep.mir.gpu_analysis()).unwrap();
    validate_wgsl(&j3_wgsl);
    assert!(
        j3_wgsl.contains("enable f16;")
            && j3_wgsl.contains("array<f16, 16>")
            && j3_wgsl.contains("inverseSqrt(")
            && j3_wgsl.contains("fn st_scale__fused__st_bias__fused__st_silu("),
        "expected J3 WGSL enable f16 + array<f16, 16> + inverseSqrt + 3-stage fusion:\n{}",
        j3_wgsl
    );
    let j3_glsl = emit_spirv_glsl(&j3_prog, &j3_rep.mir.gpu_analysis());
    assert!(
        j3_glsl.contains("void st_scale__fused__st_bias__fused__st_silu()")
            && j3_glsl.contains("tn_fused_tmp_0")
            && j3_glsl.contains("tn_fused_tmp_1"),
        "expected J3 SPIR-V GLSL 3-stage fusion:\n{}",
        j3_glsl
    );
}

#[test]
fn emits_cuda_spirv_glsl_and_metal_simdgroup_mma_kernels() {
    let src = r#"
import taut_nn.gpu
@gpu.kernel(simdgroup_mma = true)
pub fn mma_tile_f16(x List[Float16], inout out List[Float16], n UInt32) {
var tile = gpu_shared_f16(16)
let tid = gpu_global_id_x()
let lx = gpu_local_id_x()
if lx < 16 {
    tile[lx] = x[tid]
}
discard gpu_barrier()
if tid < (n as Int) {
    let v Float32 = (tile[lx] as Float32) * gpu_rsqrt(4.0 as Float32)
    out[tid] = (v / ((1.0 as Float32) + gpu_exp(-v))) as Float16
}
}
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "MMA kernel verify failed: {:?}", rep.diagnostics);

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(
        msl.contains("#include <metal_simdgroup_matrix>")
            && msl.contains("simdgroup_half8x8")
            && msl.contains("simdgroup_multiply_accumulate"),
        "expected Metal simdgroup_matrix MMA helper in MSL:\n{}",
        msl
    );

    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(
        cuda.contains("#include <cuda_fp16.h>")
            && cuda.contains("#include <mma.h>")
            && cuda.contains("wmma::mma_sync")
            && cuda.contains("extern \"C\" __global__ void mma_tile_f16(")
            && cuda.contains("__shared__ __half tile[16];")
            && cuda.contains("__syncthreads();"),
        "expected NVIDIA CUDA C++/WMMA kernel output:\n{}",
        cuda
    );

    let glsl = emit_spirv_glsl(&prog, &rep.mir.gpu_analysis());
    assert!(
        glsl.contains("#version 460")
            && glsl.contains("GL_EXT_shader_explicit_arithmetic_types_float16")
            && glsl.contains("shared float16_t tile[16];")
            && glsl.contains("barrier();")
            && glsl.contains("inversesqrt("),
        "expected Vulkan 1.3 GLSL/SPIR-V compute kernel output:\n{}",
        glsl
    );

    let mma_src = r#"
import taut_nn.gpu
@gpu.kernel
pub fn k_test_mma(a List[Float32], b List[Float16], inout out List[Float32], n UInt32) {
var sa = gpu_shared_f16(64)
var sb = gpu_shared_f16(64)
var sc = gpu_shared_f32(64)
let tid = gpu_local_id_x()
if tid < 64 {
    sa[tid] = a[tid] as Float16
    sb[tid] = b[tid]
}
discard gpu_barrier()
discard gpu_mma_zero(0)
discard gpu_mma_load_a(0, sa, 0, 8, 0)
discard gpu_mma_load_b(0, b, 0, 8, 1)
discard gpu_mma_mad(0, 0, 0)
discard gpu_mma_store_sh(0, sc, 0, 8)
discard gpu_simd_barrier()
discard gpu_mma_load_c(0, sc, 0, 8)
discard gpu_mma_store_sh(0, sc, 0, 8)
discard gpu_barrier()
let _h = gpu_u16_bits_to_f16(15360)
let gid = gpu_group_id_x() * 64 + tid
if gid < (n as Int) && tid < 64 {
    out[gid] = sc[tid]
}
}
"#;
    let mma_prog = taut_syntax::parse(mma_src).unwrap();
    let mma_rep = taut_verify::check_program(&mma_prog);
    assert!(mma_rep.ok, "MMA intrinsic kernel failed: {:?}", mma_rep.diagnostics);
    let mma_msl = emit_msl(&mma_prog, &mma_rep.mir.gpu_analysis());
    assert!(
        mma_msl.contains("#include <metal_simdgroup_matrix>")
            && mma_msl.contains("simdgroup_float8x8 _tn_mma_c[16];")
            && mma_msl.contains("simdgroup_load(_tn_mma_a[0], &(sa[0]), (ulong)(8), ulong2(0, 0), (0 != 0));")
            && mma_msl.contains("simdgroup_load(_tn_mma_b[0], &(b[0]), (ulong)(8), ulong2(0, 0), (1 != 0));")
            && mma_msl.contains("simdgroup_multiply_accumulate(_tn_mma_c[0], _tn_mma_a[0], _tn_mma_b[0], _tn_mma_c[0]);")
            && mma_msl.contains("simdgroup_store(_tn_mma_c[0], &(sc[0]), (ulong)(8));")
            && mma_msl.contains("simdgroup_barrier(mem_flags::mem_threadgroup);")
            && mma_msl.contains("simdgroup_load(_tn_mma_c[0], &(sc[0]), (ulong)(8));")
            && mma_msl.contains("as_type<half>((ushort)(15360))"),
        "expected hardware MMA intrinsics in MSL:\n{}",
        mma_msl
    );

    let err = emit_stablehlo(&prog, &rep.mir.gpu_analysis()).unwrap_err();
    assert!(err.contains("mma_tile_f16"), "{err}");
}

#[test]
fn preserves_block_expr_statements_shadowing_and_mutations_across_backends() {
    let src = r#"
import taut_nn.gpu
@gpu.kernel
pub fn shadow_block_barrier(inout out List[Float32]) {
let lane = gpu_local_id_x() as Int
let v Int = {
    let lane = 0
    lane
}
if v == 0 {
    discard gpu_barrier()
}
out[gpu_global_id_x()] = (v + lane) as Float32
}

@gpu.kernel
pub fn block_outer_mutation(inout out List[Float32]) {
var x = 0
let v Int = {
    x = 7
    x
}
let y Int = x + {
    x = 1
    x
}
out[gpu_global_id_x()] = (v + y + x) as Float32
}

@gpu.kernel
pub fn control_flow_exprs(flag UInt32, inout out List[Float32]) {
var acc = 0
let chosen Int = if flag == (0 as UInt32) {
    let tmp = 10
    acc = tmp
    tmp
} else if flag == (1 as UInt32) {
    let tmp = 20
    acc = tmp
    tmp
} else {
    30
}
let mval Int = match flag as Int {
    0 => {
        let k = 3
        k
    }
    _ => {
        let k = 4
        k
    }
}
for j in 0..3 {
    acc += j
}
if flag == (0 as UInt32) {
    acc += 1
} else if flag == (1 as UInt32) {
    acc += 2
} else {
    acc += 3
}
let cond_ok = (flag == (0 as UInt32)) && {
    acc += 5
    true
}
if cond_ok {
    acc += 1
}
out[gpu_global_id_x()] = (chosen + mval + acc) as Float32
}
"#;
    let prog = taut_syntax::parse(src).expect("parse shader block expr tests");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    assert!(
        rep.proofs
            .iter()
            .any(|p| p.obligation.contains("shadow_block_barrier") && p.obligation.contains("barrier-uniformity")),
        "expected uniform barrier proof for shadow_block_barrier, got: {:?}",
        rep.proofs
    );

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    // 1. shadow_block_barrier MUST NOT drop `let lane = 0` or bind `v = lane`!
    assert!(
        !msl.contains("const int v = lane;"),
        "MSL dropped inner block shadow and read outer `lane`:\n{}",
        msl
    );
    assert!(
        msl.contains("const int lane__s1 = 0;")
            && msl.contains("tn_blk_0 = lane__s1;")
            && msl.contains("const int v = tn_blk_0;")
            && msl.contains("((float)((v + lane)))"),
        "expected scoped block shadow temp in MSL:\n{}",
        msl
    );
    // 2. block_outer_mutation MUST emit `x = 7;` AND snapshot `x` before `x = 1;`!
    assert!(
        msl.contains("x = 7;")
            && msl.contains("const int tn_lhs_")
            && msl.contains("x = 1;"),
        "expected outer mutation and LHS snapshot in MSL:\n{}",
        msl
    );
    // 3. control_flow_exprs MUST preserve if/else-if/match/for/short-circuit statements!
    assert!(
        msl.contains("const int tmp = 10;")
            && msl.contains("const int tmp = 20;")
            && msl.contains("const int k = 3;")
            && msl.contains("const int k = 4;")
            && msl.contains("} else if (")
            && msl.contains("for (int j = 0;")
            && msl.contains("bool tn_sc_")
            && msl.contains("acc += 5;"),
        "expected all statement-bearing control flow preserved in MSL:\n{}",
        msl
    );

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).unwrap();
    assert!(
        !wgsl.contains("let v: i32 = lane;"),
        "WGSL dropped inner block shadow and read outer `lane`:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("let lane__s1 = 0;")
            && wgsl.contains("tn_blk_0 = lane__s1;")
            && wgsl.contains("let v: i32 = tn_blk_0;")
            && wgsl.contains("f32((v + lane))"),
        "expected scoped block shadow temp in WGSL:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("x = 7;")
            && wgsl.contains("let tn_lhs_")
            && wgsl.contains("x = 1;"),
        "expected outer mutation and LHS snapshot in WGSL:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("let tmp = 10;")
            && wgsl.contains("let tmp = 20;")
            && wgsl.contains("let k = 3;")
            && wgsl.contains("let k = 4;")
            && wgsl.contains("} else if (")
            && wgsl.contains("for (var j: i32 = 0;")
            && wgsl.contains("var tn_sc_")
            && wgsl.contains("acc += 5;"),
        "expected all statement-bearing control flow preserved in WGSL:\n{}",
        wgsl
    );

    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(
        cuda.contains("const int lane__s1 = 0;") && cuda.contains("x = 7;"),
        "expected CUDA backend to preserve block statements:\n{}",
        cuda
    );
    let glsl = emit_spirv_glsl(&prog, &rep.mir.gpu_analysis());
    assert!(
        glsl.contains("const int lane__s1 = 0;") && glsl.contains("x = 7;"),
        "expected SPIR-V GLSL backend to preserve block statements:\n{}",
        glsl
    );
}

#[test]
fn wgsl_supports_subword_unpacking_subgroups_workgroup_size_and_reserved_words() {
    let src = r#"
import taut_nn.gpu
@gpu.kernel(workgroup_size = (128, 1, 1))
pub fn k_subword_subgroup_demo(
w_u8 List[UInt8],
w_u16 List[UInt16],
inout out List[Float32],
n Int,
) {
let row = gpu_group_id_x() * 4 + gpu_simdgroup_id()
let lane = gpu_lane_id()
let patch = (w_u8[lane] as Int) + (w_u16[lane] as Int)
let sum = gpu_simd_sum(patch as Float32)
if row < n && lane == 0 {
    out[row] = sum
}
}
"#;
    let prog = taut_syntax::parse(src).expect("parse wgsl subword/subgroup kernel");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    assert!(
        wgsl.contains("enable subgroups;"),
        "expected `enable subgroups;` in WGSL:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("@workgroup_size(128, 1, 1)"),
        "expected `@workgroup_size(128, 1, 1)` from `@gpu.kernel(workgroup_size = ...)`: \n{}",
        wgsl
    );
    assert!(
        wgsl.contains("@builtin(subgroup_invocation_id)")
            && wgsl.contains("@builtin(subgroup_id)")
            && wgsl.contains("subgroupAdd("),
        "expected hardware subgroup builtins & subgroupAdd in WGSL:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("var<storage, read> k_subword_subgroup_demo__w_u8: array<u32>;")
            && wgsl.contains("var<storage, read> k_subword_subgroup_demo__w_u16: array<u32>;")
            && wgsl.contains("& 0xffu")
            && wgsl.contains("& 0xffffu"),
        "expected automatic UInt8/UInt16 packed array<u32> unpacking in WGSL:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("let patch__s") && !wgsl.contains("let patch ="),
        "expected WGSL reserved word `patch` to be escaped:\n{}",
        wgsl
    );
}

#[test]
fn std_ai_single_source_kernels_emit_valid_msl_cuda_and_wgsl() {
    let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let kpath = repo_root.join("packages/taut-ai/kernels");
    let prog = taut_pkg::load_program_with_imports(&kpath).expect("load packages/taut-ai/kernels");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "packages/taut-ai/kernels verify failed: {:?}", rep.diagnostics);

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(msl.contains("kernel void k_q4_0_gemv(") && msl.contains("kernel void k_moe_topk_router("));
    assert!(msl.contains("kernel void k_q4_0_gemv_qkv(") && msl.contains("kernel void k_q8_0_gemv_qkv("));
    assert!(msl.contains("kernel void k_q4_0_gate_up_swiglu(") && msl.contains("kernel void k_q8_0_gate_up_swiglu("));
    assert!(msl.contains("kernel void k_rope_gqa_decode(") && msl.contains("kernel void k_q4_0_gemm_small_b("));
    assert!(msl.contains("kernel void k_q4_0_gemm_batch_mma(") && msl.contains("kernel void k_q4_1_gemm_batch_mma("));
    assert!(msl.contains("simdgroup_multiply_accumulate"));

    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(cuda.contains("extern \"C\" __global__ void k_q4_0_gemv("));
    assert!(cuda.contains("extern \"C\" __global__ void k_q4_0_gemv_qkv("));
    assert!(cuda.contains("extern \"C\" __global__ void k_q4_0_gate_up_swiglu("));
    assert!(cuda.contains("extern \"C\" __global__ void k_rope_gqa_decode("));
    assert!(cuda.contains("extern \"C\" __global__ void k_q4_0_gemm_small_b("));
    assert!(cuda.contains("extern \"C\" __global__ void k_q8_0_gemm_small_b("));
    assert!(cuda.contains("extern \"C\" __global__ void k_moe_topk_router("));
    assert!(cuda.contains("extern \"C\" __global__ void k_gqa_attn("));
    assert!(cuda.contains("extern \"C\" __global__ void k_rope_kv_write("));
    assert!(cuda.contains("taut_simd_sum(") && cuda.contains("taut_u16_bits_to_f32(") && cuda.contains("taut_dp4a("));
    assert!(cuda.contains("cvt.f32.f16") && cuda.contains("cvt.rn.f16.f32"));
    assert!(
        !cuda.contains("threadgroup_barrier")
            && !cuda.contains("as_type<half>")
            && !cuda.contains("const half ")
            && !cuda.contains("((half)("),
        "leaked Metal token in CUDA output"
    );

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl for packages/taut-ai/kernels.taut");
    assert!(wgsl.contains("enable subgroups;"));
    assert!(wgsl.contains("fn k_q4_0_gemv(") && wgsl.contains("fn k_moe_topk_router("));
    assert!(wgsl.contains("fn k_rope_gqa_decode(") && wgsl.contains("fn k_q4_0_gemm_small_b("));
}

#[test]
fn browser_ai_llm_kernels_emit_naga_validated_zero_extension_wgsl() {
    let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let kpath = repo_root.join("examples/browser_ai/taut_llm_kernels.taut");
    let prog = taut_pkg::load_program_with_imports(&kpath)
        .expect("load examples/browser_ai/taut_llm_kernels.taut");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "taut_llm_kernels.taut verify failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    assert!(
        !wgsl.contains("enable f16;") && !wgsl.contains("enable subgroups;"),
        "browser AI WGSL must require ZERO optional extensions for universal Chrome/Safari/Firefox support"
    );
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga WGSL parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga WGSL validation error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));

    // Single-source capability specialization: the EXACT same `.taut` emits hardware
    // SIMD-group / warp-shuffle reductions on Metal MSL & NVIDIA CUDA!
    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(msl.contains("simd_sum("), "expected hardware simd_sum in Metal MSL output");
    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(cuda.contains("taut_simd_sum("), "expected hardware taut_simd_sum in CUDA output");

    let mjs = emit_webgpu_host_mjs(&prog, &rep.mir.gpu_analysis()).expect("emit webgpu host mjs");
    assert!(mjs.contains("beginBatch") && mjs.contains("k_q4_0_gemv") && mjs.contains("k_gqa_attn"));
}

#[test]
fn typed_suffixes_bidirectional_literals_and_for_range_in_naga_wgsl() {
    let src = r#"
import taut_nn.gpu
@gpu.struct("std430")
pub record SimpleParams {
n Int32
eps Float32
}

@gpu.kernel(workgroup_size = (64, 1, 1))
pub fn k_ergonomic(w List[UInt32], inout out List[Float32], p SimpleParams) {
let i = gpu_global_id_x()
let n = p.n as Int
if i < n {
    var acc Float32 = 0.0
    let dm = w[i]
    let lo = (dm & 0xFFFFu32) as Int
    let hi = ((dm >> 16u32) & 0xFFFFu32) as Int
    for k in 0..=6 step 2 {
        acc = gpu_fma((lo + k) as Float32, 0.25f32, acc)
    }
    let fbits = f32_to_bits(acc)
    let rt = f32_from_bits(fbits)
    let silu = rt / (1.0 + gpu_exp(-rt))
    let safe = if n > 0 { silu + p.eps } else { 0.0 }
    out[i] = safe + (hi as Float32) * 0.5
}
}

pub fn main() Int { 0 }
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    assert!(wgsl.contains("+= 2") && wgsl.contains("bitcast<f32>(") && wgsl.contains("bitcast<u32>("), "wgsl={}", wgsl);
    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(msl.contains("+= 2") && msl.contains("as_type<float>(") && msl.contains("as_type<uint>("), "msl={}", msl);
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga validate error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
}

#[test]
fn gpu_stack_arrays_and_typed_uniform_layouts_in_naga_wgsl_and_msl() {
    let src = r#"
import taut_nn.gpu

@gpu.struct("std430")
pub record GemvParams {
n_rows Int32
k_dim Int32
add_residual Int32
out_offset Int32
}

@gpu.struct("std430")
pub record RopeParams {
pos Int32
head_dim Int32
rope_theta Float32
}

@gpu.device
fn accum_four(inout acc Array[Float32, 4], xs Array[Float32, 4], scale Float32) {
for r in 0..4 {
    acc[r] = gpu_fma(xs[r], scale, acc[r])
}
}

@gpu.kernel(workgroup_size = (64, 1, 1))
pub fn k_stack_arr(x List[Float32], inout out List[Float32], gp GemvParams, rp RopeParams) {
let i = gpu_global_id_x()
if i < (gp.n_rows as Int) {
    var acc = [0.0f32; 4]
    let base = i * 4
    let xs Array[Float32, 4] = [x[base], x[base + 1], x[base + 2], x[base + 3]]
    accum_four(acc, xs, rp.rope_theta)
    var scratch = [0.0f32; 20]
    scratch[0] = acc[0] + acc[1]
    scratch[1] = acc[2] + acc[3]
    out[i + (gp.out_offset as Int)] = scratch[0] + scratch[1]
}
}

pub fn main() Int { 0 }
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    assert!(
        wgsl.contains("var acc: array<f32, 4> = array<f32, 4>("),
        "missing WGSL stack array repeat:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("let xs: array<f32, 4> = array<f32, 4>("),
        "missing WGSL stack array literal:\n{}",
        wgsl
    );
    assert!(
        wgsl.contains("var scratch: array<f32, 20> = array<f32, 20>();"),
        "missing WGSL large zero-init stack array:\n{}",
        wgsl
    );
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga validate error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(
        msl.contains("float acc[4] = {"),
        "missing MSL stack array repeat:\n{}",
        msl
    );
    assert!(
        msl.contains("const float xs[4] = {"),
        "missing MSL stack array literal:\n{}",
        msl
    );
    assert!(
        msl.contains("float scratch[20];"),
        "missing MSL large stack array:\n{}",
        msl
    );

    let mjs = emit_webgpu_host_mjs(&prog, &rep.mir.gpu_analysis()).expect("emit webgpu host mjs");
    assert!(mjs.contains("export const UNIFORM_LAYOUTS ="), "missing UNIFORM_LAYOUTS");
    assert!(mjs.contains("\"GemvParams\"") && mjs.contains("\"out_offset\":{\"offset\":12,\"size\":4,\"kind\":\"i32\"}"), "missing GemvParams layout:\n{}", mjs);
    assert!(mjs.contains("\"RopeParams\"") && mjs.contains("\"rope_theta\":{\"offset\":8,\"size\":4,\"kind\":\"f32\"}"), "missing RopeParams layout:\n{}", mjs);
    assert!(mjs.contains("setStruct(") && mjs.contains("setField("), "missing typed uniform helpers");
}

#[test]
fn gpu_specialize_generic_dtype_kernels_with_comptime_if_in_msl_and_naga_wgsl() {
    let src = r#"
import taut_nn.gpu

@gpu.struct("std430")
pub record ScaleParams {
count Int32
alpha Float32
}

@gpu.kernel(workgroup_size = (64, 1, 1))
@gpu.specialize(k_scale_f32 = Float32, k_scale_f16 = Float16)
pub fn k_scale_impl[T](x List[T], inout out List[T], p ScaleParams) {
let i = gpu_global_id_x()
if i < (p.count as Int) {
    let xv = x[i] as Float32
    let boost = comptime if type_name[T]() == "Float16" { 1.0f32 } else { 2.0f32 }
    out[i] = (xv * p.alpha + boost) as T
}
}

@gpu.kernel(workgroup_size = (64, 1, 1))
@gpu.specialize(k_vec_f32 = Float32, k_vec_i32 = Int32)
pub fn k_copy_impl[T](x List[T], inout out List[T], p ScaleParams) {
let i = gpu_global_id_x()
if i < (p.count as Int) {
    out[i] = x[i]
}
}

pub fn main() Int { 0 }
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(msl.contains("kernel void k_scale_f32(") && msl.contains("device const float* x"), "missing MSL k_scale_f32:\n{}", msl);
    assert!(msl.contains("kernel void k_scale_f16(") && msl.contains("device const half* x") && msl.contains("device half* out"), "missing MSL k_scale_f16:\n{}", msl);
    assert!(msl.contains("kernel void k_vec_f32(") && msl.contains("kernel void k_vec_i32("), "missing MSL k_vec specializations:\n{}", msl);
    assert!(!msl.contains("k_scale_impl"), "generic template should be replaced by specializations:\n{}", msl);

    // Naga-validate portable WGSL (only f32/i32 specializations without f16 extension)
    let wgsl_src = r#"
import taut_nn.gpu

@gpu.struct("std430")
pub record ScaleParams {
count Int32
alpha Float32
}

@gpu.kernel(workgroup_size = (64, 1, 1))
@gpu.specialize(k_vec_f32 = Float32, k_vec_i32 = Int32)
pub fn k_copy_impl[T](x List[T], inout out List[T], p ScaleParams) {
let i = gpu_global_id_x()
if i < (p.count as Int) {
    out[i] = x[i]
}
}

pub fn main() Int { 0 }
"#;
    let wprog = taut_syntax::parse(wgsl_src).unwrap();
    let wrep = taut_verify::check_program(&wprog);
    assert!(wrep.ok, "wgsl verify failed: {:?}", wrep.diagnostics);
    let wgsl = emit_wgsl(&wprog, &wrep.mir.gpu_analysis()).expect("emit wgsl");
    assert!(wgsl.contains("fn k_vec_f32(") && wgsl.contains("fn k_vec_i32("), "missing WGSL specializations:\n{}", wgsl);
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga validate error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
}

#[test]
fn gpu_shared_i32_and_u32_emit_valid_naga_wgsl_msl_cuda() {
    let src = r#"
import taut_nn.gpu

@gpu.kernel(workgroup_size = (64, 1, 1))
pub fn k_idx_reduce(inp List[Int32], inout out List[Int32]) {
var sh_i = gpu_shared_i32(64)
var sh_u = gpu_shared_u32(64)
let wg = gpu_group_id_x()
let tid = gpu_local_id_x()
sh_i[tid] = inp[tid]
sh_u[tid] = (tid as UInt32)
gpu_barrier()
if tid == 0 {
    out[wg] = sh_i[0] + (sh_u[1] as Int32)
}
}

pub fn main() Int { 0 }
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    assert!(wgsl.contains("array<i32, 64>"), "missing WGSL i32 shared:\n{}", wgsl);
    assert!(wgsl.contains("array<u32, 64>"), "missing WGSL u32 shared:\n{}", wgsl);
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga validate error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(msl.contains("threadgroup int sh_i[64];"), "missing MSL int shared:\n{}", msl);
    assert!(msl.contains("threadgroup uint sh_u[64];"), "missing MSL uint shared:\n{}", msl);

    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(cuda.contains("__shared__ int sh_i[64];"), "missing CUDA int shared:\n{}", cuda);
    assert!(cuda.contains("__shared__ unsigned int sh_u[64];"), "missing CUDA uint shared:\n{}", cuda);
}

#[test]
fn round7_p1_bidirectional_f32_literals_in_msl_wgsl_cuda() {
    let src = r#"
import taut_nn.gpu

@gpu.kernel(workgroup_size = (64, 1, 1))
pub fn k_f32_lit_ops(inp List[Float32], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    var acc Float32 = 0.0
    let x = inp[i]
    let inv = 1.0 / (x + 1.0)
    let clipped = if x >= 0.0 { inv } else { -1.0 }
    acc = clipped * 0.5
    out[i] = acc
}
}

pub fn main() Int { 0 }
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga validate error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(msl.contains("0.0f") && msl.contains("1.0f"), "expected MSL f32 literals:\n{}", msl);

    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(cuda.contains("0.0f") && cuda.contains("1.0f"), "expected CUDA f32 literals:\n{}", cuda);
}

#[test]
fn batch_b_gpu_oop_scalar_math_msl_wgsl_cuda() {
    let src = r#"
import taut_nn.gpu

@gpu.kernel(workgroup_size = (64, 1, 1))
pub fn k_oop_math(inp List[Float32], inout out List[Float32], n UInt32) {
let i = gpu_global_id_x()
if i < (n as Int) {
    let x = inp[i]
    let r = x.abs().sqrt().rsqrt()
    let act = x.fma(r, 0.5).tanh()
    let wave = act.sin() + act.cos() + (-act).exp()
    let bits = wave.to_bits()
    out[i] = Float32.from_bits(bits).pow(2.0)
}
}

pub fn main() Int { 0 }
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify GPU OOP math failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga validate error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    assert!(
        wgsl.contains("inverseSqrt(") && wgsl.contains("fma(") && wgsl.contains("tanh(") && wgsl.contains("exp(") && wgsl.contains("pow("),
        "missing OOP math lowering in WGSL:\n{}",
        wgsl
    );

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(
        msl.contains("rsqrt(") && msl.contains("fma(") && msl.contains("tanh(") && msl.contains("exp(") && msl.contains("pow("),
        "missing OOP math lowering in MSL:\n{}",
        msl
    );

    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(
        cuda.contains("fmaf(") && cuda.contains("expf(") && cuda.contains("rsqrtf(") && cuda.contains("__uint_as_float("),
        "missing OOP math lowering in CUDA:\n{}",
        cuda
    );
}

#[test]
fn batch_c_gpu_const_generic_specialize_and_range_bind_patterns() {
    // 1. Const-generic `@gpu.specialize` with type + Int + Bool parameters + dead-branch pruning
    //    and `match` range (`0..=3`, `4..8`) & `@` binding (`k @ 8..=15`) patterns!
    let src = r#"
import taut_nn.gpu

@gpu.struct("std430")
pub record TileParams {
count Int32
scale Float32
}

@gpu.kernel(workgroup_size = (64, 1, 1))
@gpu.specialize(
k_tile_f32_bias = [Float32, 64, true],
k_tile_i32_nobias = [Int32, 32, false],
)
pub fn k_tile_impl[T, const TILE Int, const ADD_BIAS Bool](
inp List[T],
bias List[Float32],
inout out List[Float32],
p TileParams,
) {
let i = gpu_global_id_x()
if i < (p.count as Int) {
    let base = (inp[i] as Float32) * (TILE as Float32)
    let bonus = match i & 15 {
        0..=3 => 1.0f32
        4..8 => 2.0f32
        k @ 8..=15 => (k as Float32)
        _ => 0.0f32
    }
    if ADD_BIAS {
        out[i] = base + bonus + bias[i]
    } else {
        out[i] = base + bonus
    }
}
}

pub fn main() Int { 0 }
"#;
    let prog = taut_syntax::parse(src).expect("parse batch C GPU");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify batch C GPU failed: {:?}", rep.diagnostics);

    let wgsl = emit_wgsl(&prog, &rep.mir.gpu_analysis()).expect("emit wgsl");
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga parse error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .unwrap_or_else(|e| panic!("naga validate error:\n{}\n--- WGSL ---\n{}", e.emit_to_string(&wgsl), wgsl));
    assert!(
        wgsl.contains("fn k_tile_f32_bias(") && wgsl.contains("fn k_tile_i32_nobias("),
        "missing const-specialized WGSL kernels:\n{}",
        wgsl
    );
    // Dead branch pruning: `k_tile_i32_nobias` must NOT reference `bias[`!
    let nobias_start = wgsl.find("fn k_tile_i32_nobias(").unwrap();
    let nobias_body = &wgsl[nobias_start..];
    assert!(
        !nobias_body.contains("bias["),
        "dead branch `if ADD_BIAS` was not pruned in k_tile_i32_nobias:\n{}",
        nobias_body
    );

    let msl = emit_msl(&prog, &rep.mir.gpu_analysis());
    assert!(
        msl.contains("kernel void k_tile_f32_bias(")
            && msl.contains("kernel void k_tile_i32_nobias(")
            && msl.contains("64")
            && msl.contains("32"),
        "missing const-specialized MSL kernels:\n{}",
        msl
    );

    let cuda = emit_cuda(&prog, &rep.mir.gpu_analysis());
    assert!(
        cuda.contains("void k_tile_f32_bias(") && cuda.contains("void k_tile_i32_nobias("),
        "missing const-specialized CUDA kernels:\n{}",
        cuda
    );
}

#[test]
fn wave4_gpu_6backend_full_wgsl_spirv_tensor_graph_bf16_and_subgroups() {
    // 1. Declarative `@gpu.graph` Horizontal/Vertical SRAM Tile Fusion on BOTH WGSL (naga-validated!) & SPIR-V GLSL 460
    let tg_src = r#"
import taut_nn.gpu
@gpu.graph("tensor_dataflow")
pub fn llama3_block_wgsl_spirv(
    x      Matrix[4, 128, BFloat16],
    n1     Matrix[1, 128, BFloat16],
    w_q    Matrix[128, 128, Int4],
    w_k    Matrix[128, 64,  Int4],
    w_v    Matrix[128, 64,  Int4],
    w_o    Matrix[128, 128, Int4],
    n2     Matrix[1, 128, BFloat16],
    w_gate Matrix[128, 256, Int4],
    w_up   Matrix[128, 256, Int4],
    w_down Matrix[256, 128, Int4],
) Matrix[4, 128, BFloat16] {
    let h1   = tg_rmsnorm(x, n1)
    let q    = tg_qmatmul(h1, w_q)
    let k    = tg_qmatmul(h1, w_k)
    let v    = tg_qmatmul(h1, w_v)
    let rq   = tg_rope(q)
    let rk   = tg_rope(k)
    let ctx  = tg_gqa_attention(rq, rk, v)
    let o    = tg_qmatmul(ctx, w_o)
    let res1 = tg_add(x, o)
    let h2   = tg_rmsnorm(res1, n2)
    let g    = tg_qmatmul(h2, w_gate)
    let u    = tg_qmatmul(h2, w_up)
    let a    = tg_swiglu(g, u)
    let d    = tg_qmatmul(a, w_down)
    tg_add(res1, d)
}
"#;
    let tg_prog = taut_syntax::parse(tg_src).unwrap();
    let tg_rep = taut_verify::check_program(&tg_prog);
    let ga = tg_rep.mir.gpu_analysis();

    let wgsl = emit_wgsl(&tg_prog, &ga).expect("WGSL tensor graph SRAM tile fusion");
    validate_wgsl(&wgsl);
    assert!(
        wgsl.contains("fn llama3_block_wgsl_spirv_stage0_fused_norm_qkv(")
            && wgsl.contains("fn llama3_block_wgsl_spirv_stage1_gqa_flash_decode(")
            && wgsl.contains("fn llama3_block_wgsl_spirv_stage2_matmul_epilogue(")
            && wgsl.contains("fn llama3_block_wgsl_spirv_stage3_fused_norm_swiglu(")
            && wgsl.contains("var<workgroup>")
            && wgsl.contains("workgroupBarrier()")
            && wgsl.contains("taut_bf16_to_f32(")
            && wgsl.contains("atomicCompareExchangeWeak("),
        "expected naga-valid WGSL SRAM tile fusion + BF16:\n{}",
        wgsl
    );

    let glsl = emit_spirv_glsl(&tg_prog, &ga);
    assert!(
        glsl.contains("#version 460")
            && glsl.contains("void llama3_block_wgsl_spirv_stage0_fused_norm_qkv()")
            && glsl.contains("void llama3_block_wgsl_spirv_stage1_gqa_flash_decode()")
            && glsl.contains("void llama3_block_wgsl_spirv_stage3_fused_norm_swiglu()")
            && glsl.contains("shared float ")
            && glsl.contains("barrier();"),
        "expected SPIR-V GLSL 460 SRAM tile fusion:\n{}",
        glsl
    );

    // 2. Subgroup reductions (`gpu_simd_sum` + `gpu_simd_max` + `gpu_lane_id`) on WGSL (naga-validated!) & SPIR-V GLSL
    let sg_src = r#"
import taut_nn.gpu
@gpu.kernel(workgroup_size = (64, 1, 1))
pub fn sg_reduce_sum_max(x List[Float32], inout out List[Float32], n UInt32) {
    let i = gpu_global_id_x()
    let lane = gpu_lane_id()
    let v = if i < (n as Int) { x[i] } else { 0.0f32 }
    let s = gpu_simd_sum(v)
    let m = gpu_simd_max(v)
    if i < (n as Int) && lane == 0 {
        out[i] = s + m
    }
}
"#;
    let sg_prog = taut_syntax::parse(sg_src).unwrap();
    let sg_rep = taut_verify::check_program(&sg_prog);
    assert!(sg_rep.ok, "subgroup kernel verify failed: {:?}", sg_rep.diagnostics);
    let sg_wgsl = emit_wgsl(&sg_prog, &sg_rep.mir.gpu_analysis()).expect("WGSL subgroup kernel");
    assert!(
        sg_wgsl.contains("enable subgroups;")
            && sg_wgsl.contains("subgroupAdd(")
            && sg_wgsl.contains("subgroupMax(")
            && sg_wgsl.contains("@builtin(subgroup_invocation_id)"),
        "expected standard WebGPU WGSL subgroup reductions:\n{}",
        sg_wgsl
    );
    let sg_mjs = emit_webgpu_host_mjs(&sg_prog, &sg_rep.mir.gpu_analysis()).expect("WebGPU host mjs");
    assert!(sg_mjs.contains("\"subgroups\""), "expected WebGPU feature request for subgroups");
    // Also verify portable `if gpu_has_subgroups()` shared-memory fallback passes zero-extension naga validation
    let sg_portable_src = r#"
import taut_nn.gpu
@gpu.kernel(workgroup_size = (64, 1, 1))
pub fn sg_portable_reduce(x List[Float32], inout out List[Float32], n UInt32) {
    var sh = gpu_shared_f32(64)
    let i = gpu_global_id_x()
    let lx = gpu_local_id_x()
    let v = if i < (n as Int) { x[i] } else { 0.0f32 }
    if gpu_target_has_subgroups() {
        let s = gpu_simd_sum(v)
        if i < (n as Int) && gpu_lane_id() == 0 { out[i] = s }
    } else {
        sh[lx] = v
        discard gpu_barrier()
        if lx == 0 && i < (n as Int) {
            var acc Float32 = 0.0f32
            for k in 0..64 { acc += sh[k] }
            out[i] = acc
        }
    }
}
"#;
    let sgp_prog = taut_syntax::parse(sg_portable_src).unwrap();
    let sgp_rep = taut_verify::check_program(&sgp_prog);
    assert!(sgp_rep.ok, "portable subgroup kernel verify failed: {:?}", sgp_rep.diagnostics);
    let sgp_wgsl = emit_wgsl(&sgp_prog, &sgp_rep.mir.gpu_analysis()).expect("portable WGSL");
    validate_wgsl(&sgp_wgsl);
    assert!(sgp_wgsl.contains("workgroupBarrier()") && !sgp_wgsl.contains("enable subgroups;"));
    let sg_glsl = emit_spirv_glsl(&sg_prog, &sg_rep.mir.gpu_analysis());
    assert!(
        sg_glsl.contains("#extension GL_KHR_shader_subgroup_arithmetic : enable")
            && sg_glsl.contains("subgroupAdd(")
            && sg_glsl.contains("subgroupMax(")
            && sg_glsl.contains("gl_SubgroupInvocationID"),
        "expected SPIR-V GLSL subgroup reductions:\n{}",
        sg_glsl
    );
}
