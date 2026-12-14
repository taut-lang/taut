# `packages/taut-gpu/codegen/` — Pure-Taut Multi-Backend GPU Shader Compiler

100% Pure-Taut GPU kernel IR, static GPU safety verifier, and 5-backend shader compiler (`D-75` Stage 1, replacing Rust `crates/taut-gpu` shader codegen):

- **Apple Metal (`.metal`)**: `emit_msl.taut` (`device`, `threadgroup`, `constant`, `half`/`bfloat`/`float`, `threadgroup_barrier`, `simd_sum`).
- **NVIDIA CUDA (`.cu`) & AMD ROCm HIP (`.hip`)**: `emit_cuda_hip.taut` (`__global__`, `__shared__`, `__syncthreads()`, `__shfl_down_sync`/`__shfl_down`, `half`/`__nv_bfloat16`/`hip_bfloat16`).
- **WebGPU WGSL (`.wgsl`)**: `emit_wgsl.taut` (`@compute @workgroup_size(...)`, `@group(G) @binding(N)`, `var<workgroup>`, `workgroupBarrier()`).
- **Vulkan GLSL 450 (`.comp`)**: `emit_glsl.taut` (`#version 450`, `std430`, `shared`, `barrier()`, `subgroupAdd`).
- **Flat-Arena GPU Kernel IR & JSON Codec (`ir.taut`, `ir_json.taut`, `ir_json_emit.taut`)**: Nominal `@distinct` arena indices (`KernelIdx`, `BufferIdx`, `VarIdx`, `StmtIdx`, `ExprIdx`, `SharedIdx`, `WorkgroupDim`), `@ffi.repr(UInt8)` tag enums, and fail-closed JSON roundtrip.
- **Static GPU Safety Verifier (`verify.taut`)**: Fail-closed verification of workgroup barrier uniformity (deadlock freedom), shared-memory budget (`<= 32 KiB`), non-zero workgroup dimensions, unique buffer bindings, read-only write protection, and static index bounds.

## Usage

```bash
taut run packages/taut-gpu/codegen/main.taut -- \
  --ir kernels.json --target all --out ./shaders
taut run packages/taut-gpu/codegen/main.taut -- \
  --ir kernels.json --verify-only --json
```
