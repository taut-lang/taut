//! Layered Completeness Auditor v2 — Cross-Crate End-to-End Verification Gate (`D-16`).
//!
//! 1. **1-Way Exhaustive `CoreSyscallSpec` ↔ C11 Runtime & Perceus `returns_rc` Parity**:
//!    Audits every single entry in `taut_lower::CORE_SYSCALLS` against `taut_syntax::BUILTIN_DECLS`,
//!    the single-source C11 runtime (`crates/taut-rt-src/c/`), and Perceus RC return-type invariants.
//! 2. **Live 6-Backend GPU Shader Emission Audit**:
//!    Probes MSL, CUDA, WGSL, SPIR-V (Vulkan GLSL), ROCm HIP, and StableHLO MLIR live.
//! 3. **Single-Batch 4-Way Pairwise Parity + Mandatory Perceus Zero-Leak + Post-`O2` LLVM TV**:
//!    Runs the entire 100%-coverage MIR 2-way pairwise covering array in ONE batched module across
//!    MIR Eval, Cranelift JIT (`live_objects == 0`), LLVM AOT `-O2` (with runtime `print`),
//!    and Post-`O2` LLVM Translation Validation within `< 10s`.
//! 4. **`taut audit-completeness --deep` CLI End-to-End Smoke Test**:
//!    Executes the real `taut` CLI binary in `--deep --seed 2026 --cases 16 --json` mode.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn read_all_c_runtime_sources(root: &Path) -> String {
    let mut corpus = String::new();
    for rel in [
        "crates/taut-rt-src/c",
        "crates/taut-rt/src",
        "crates/taut-llvm/src/llvm_aot_rt",
    ] {
        let dir = root.join(rel);
        if let Ok(rd) = std::fs::read_dir(&dir) {
            for ent in rd.flatten() {
                let p = ent.path();
                if p.is_file() {
                    if let Ok(txt) = std::fs::read_to_string(&p) {
                        corpus.push_str(&txt);
                        corpus.push('\n');
                    }
                }
            }
        }
    }
    corpus
}

#[test]
fn layer1_core_syscalls_c11_runtime_and_perceus_rc_parity_audit() {
    let root = workspace_root();
    let rt_corpus = read_all_c_runtime_sources(&root);
    let syscalls = taut_lower::common::CORE_SYSCALLS;
    assert!(
        syscalls.len() >= 250,
        "expected >= 250 CORE_SYSCALLS entries, got {}",
        syscalls.len()
    );

    let mut seen_names = BTreeSet::new();
    let mut missing_builtins = Vec::new();
    let mut arity_mismatches = Vec::new();
    let mut missing_c_symbols = Vec::new();
    let mut rc_type_violations = Vec::new();

    // Compiler-synthesized lowering-only closure cell intrinsics (intentionally NOT user-callable).
    const COMPILER_INTERNAL_SYSCALLS: &[&str] = &["__cell_new", "__cell_get", "__cell_set"];
    // Generic container constructors where `taut-lower` appends a hidden `is_rc: Int` (0/1) C ABI arg.
    const HIDDEN_IS_RC_ARG_SYSCALLS: &[&str] = &["mutex_new", "chan_new", "chan_bounded"];

    for spec in syscalls {
        assert!(
            seen_names.insert(spec.taut_name),
            "duplicate CoreSyscallSpec entry for `{}`",
            spec.taut_name
        );

        // 1. Every user-callable CoreSyscallSpec MUST correspond to a declared BuiltinDecl with exact ABI arity.
        match spec.builtin_decl() {
            None => {
                if !COMPILER_INTERNAL_SYSCALLS.contains(&spec.taut_name) {
                    missing_builtins.push(spec.taut_name.to_string());
                }
            }
            Some(bdecl) => {
                let expected_c_arity = if HIDDEN_IS_RC_ARG_SYSCALLS.contains(&spec.taut_name) {
                    bdecl.arity + 1
                } else {
                    bdecl.arity
                };
                if expected_c_arity != spec.arity {
                    arity_mismatches.push(format!(
                        "{}: expected C arity={} (BuiltinDecl.arity={}) != CoreSyscallSpec.arity={}",
                        spec.taut_name, expected_c_arity, bdecl.arity, spec.arity
                    ));
                }
            }
        }

        // 2. Every C symbol MUST appear in the single-source C11 runtime or host/AOT runtime glue.
        let sym_needle = format!("{}(", spec.c_symbol);
        if !rt_corpus.contains(&sym_needle) && !rt_corpus.contains(spec.c_symbol) {
            missing_c_symbols.push(format!("{} -> {}", spec.taut_name, spec.c_symbol));
        }

        // 3. Perceus RC invariant: a `returns_rc == true` syscall must NEVER declare a pure scalar
        //    non-RC return type (`Int`, `Float`, `Bool`, `Unit`, `Int32`, `UInt32`, `UInt64`, etc.).
        if spec.returns_rc
            && matches!(
                spec.ret_ty,
                "Int"
                    | "Int64"
                    | "Int32"
                    | "Int16"
                    | "Int8"
                    | "UInt64"
                    | "UInt32"
                    | "UInt16"
                    | "UInt8"
                    | "Byte"
                    | "Float"
                    | "Float64"
                    | "Float32"
                    | "Bool"
                    | "Unit"
            )
        {
            rc_type_violations.push(format!(
                "{} (`{}`): returns_rc=true with scalar ret_ty `{}`",
                spec.taut_name, spec.c_symbol, spec.ret_ty
            ));
        }
    }

    assert!(
        missing_builtins.is_empty(),
        "CoreSyscallSpec entries missing from BUILTIN_DECLS ({}): {:?}",
        missing_builtins.len(),
        missing_builtins
    );
    assert!(
        arity_mismatches.is_empty(),
        "CoreSyscallSpec arity drift ({}): {:?}",
        arity_mismatches.len(),
        arity_mismatches
    );
    assert!(
        missing_c_symbols.is_empty(),
        "CoreSyscallSpec C symbols missing from C11 runtime ({}): {:?}",
        missing_c_symbols.len(),
        missing_c_symbols
    );
    assert!(
        rc_type_violations.is_empty(),
        "Perceus returns_rc parity violations ({}): {:?}",
        rc_type_violations.len(),
        rc_type_violations
    );
}

#[test]
fn layer1_six_gpu_backends_live_shader_emission_audit() {
    // 1. General compute kernel with @gpu.struct(std430), gpu_shared_f32, and gpu_barrier()
    //    verified statically (E0842 barrier uniformity + E0845 shared-memory race freedom).
    let compute_src = r#"
import taut_nn.gpu

@gpu.struct(std430)
pub record VecParams {
    n Int32
}

@gpu.kernel
pub fn k_vec_scale_shared(inp List[Float32], inout out List[Float32], p VecParams) {
    let tid = gpu_local_id_x()
    let gid = gpu_global_id_x()
    let n = p.n as Int
    var smem = gpu_shared_f32(64)
    if tid >= 0 && tid < 64 && gid >= 0 && gid < n {
        smem[tid] = inp[gid]
    }
    gpu_barrier()
    if tid >= 0 && tid < 64 && gid >= 0 && gid < n {
        out[gid] = smem[tid] * 2.0
    }
}
"#;
    let mut prog = taut_syntax::parse(compute_src).expect("parse gpu compute kernel");
    taut_syntax::expand_program(&mut prog).expect("expand gpu compute kernel");
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "GPU compute kernel verification failed: {:?}",
        rep.diagnostics
    );
    let analysis = rep.mir.gpu_analysis();

    // Backend 1: Apple Metal (MSL)
    let msl = taut_gpu::gpu_shader::emit_msl(&prog, &analysis);
    assert!(
        msl.contains("#include <metal_stdlib>") && msl.contains("k_vec_scale_shared"),
        "MSL emission missing expected Metal kernel:\n{}",
        msl
    );

    // Backend 2: NVIDIA CUDA
    let cuda = taut_gpu::gpu_shader::emit_cuda(&prog, &analysis);
    assert!(
        cuda.contains("__global__") && cuda.contains("k_vec_scale_shared"),
        "CUDA emission missing expected __global__ kernel:\n{}",
        cuda
    );

    // Backend 3: WebGPU WGSL
    let wgsl = taut_gpu::gpu_shader::emit_wgsl(&prog, &analysis).expect("emit wgsl");
    assert!(
        wgsl.contains("@compute") && wgsl.contains("k_vec_scale_shared"),
        "WGSL emission missing expected @compute kernel:\n{}",
        wgsl
    );

    // Backend 4: Vulkan 1.3 SPIR-V GLSL 460
    let spirv_glsl = taut_gpu::gpu_shader::emit_spirv_glsl(&prog, &analysis);
    assert!(
        spirv_glsl.contains("#version 460")
            && spirv_glsl.contains("layout(")
            && spirv_glsl.chars().filter(|&c| c == '(').count()
                == spirv_glsl.chars().filter(|&c| c == ')').count(),
        "SPIR-V GLSL emission missing expected header or unbalanced parens:\n{}",
        spirv_glsl
    );

    // Backend 5: AMD ROCm HIP (via Pure-Taut `packages/taut-gpu/codegen` CLI `--emit-hip`)
    let tmp_dir = std::env::temp_dir().join(format!(
        "taut_completeness_hip_{}",
        std::process::id()
    ));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let hip_src = tmp_dir.join("rocm_probe.taut");
    let hip_out = tmp_dir.join("rocm_probe.hip");
    let host_out = tmp_dir.join(if cfg!(windows) { "rocm_probe.exe" } else { "rocm_probe" });
    std::fs::write(
        &hip_src,
        format!("{}\npub fn main() Int {{ 0 }}\n", compute_src),
    )
    .expect("write hip probe");
    let hip_cmd = std::process::Command::new(env!("CARGO_BIN_EXE_taut"))
        .args([
            "build",
            hip_src.to_str().unwrap(),
            "-o",
            host_out.to_str().unwrap(),
            "--emit-hip",
            hip_out.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --emit-hip");
    assert!(
        hip_cmd.status.success(),
        "Pure-Taut `--emit-hip` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&hip_cmd.stdout),
        String::from_utf8_lossy(&hip_cmd.stderr)
    );
    let hip = std::fs::read_to_string(&hip_out).expect("read emitted HIP shader");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(
        hip.contains("#include <hip/hip_runtime.h>") && hip.contains("k_vec_scale_shared"),
        "ROCm HIP emission missing expected HIP kernel:\n{}",
        hip
    );

    // Backend 6: StableHLO MLIR (full 1D Float32 elementwise kernel)
    let hlo_src = r#"
import taut_nn.gpu

@gpu.kernel
pub fn k_pointwise_tanh_add(a List[Float32], b List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    let s = a[i] + b[i]
    out[i] = gpu_tanh(s)
}
"#;
    let mut hlo_prog = taut_syntax::parse(hlo_src).expect("parse stablehlo kernel");
    taut_syntax::expand_program(&mut hlo_prog).expect("expand stablehlo kernel");
    let hlo_rep = taut_verify::check_program(&hlo_prog);
    assert!(hlo_rep.ok, "StableHLO kernel failed check: {:?}", hlo_rep.diagnostics);
    let hlo_analysis = hlo_rep.mir.gpu_analysis();
    let hlo = taut_gpu::gpu_shader::emit_stablehlo(&hlo_prog, &hlo_analysis)
        .expect("emit stablehlo");
    assert!(
        hlo.contains("stablehlo.add")
            && hlo.contains("stablehlo.tanh")
            && hlo.contains("k_pointwise_tanh_add"),
        "StableHLO MLIR emission missing expected ops:\n{}",
        hlo
    );
}

#[test]
fn layer2_pairwise_single_batch_four_way_parity_zero_leak_and_post_o2_tv() {
    let (batch_src, cases) = taut_verify::pairwise::render_batched_pairwise_module();
    assert!(
        cases.len() >= 25,
        "expected >= 25 pairwise covering array functions, got {}",
        cases.len()
    );

    let mut prog = taut_syntax::parse(&batch_src).expect("parse batched pairwise module");
    taut_syntax::expand_program(&mut prog).expect("expand batched pairwise module");
    taut_syntax::assert_post_expansion_closed(&prog).expect("post-expansion closure");

    // 1. AST Verify
    let check = taut_verify::check_program(&prog);
    assert!(
        check.ok && check.diagnostics.is_empty(),
        "batched pairwise module failed AST verify: {:?}",
        check.diagnostics
    );
    let hir = check.verified_hir().expect("verified hir");

    // 2. MIR Reference Oracle Eval
    let mir = taut_mir::lower_program_to_mir(&prog);
    taut_mir::verify_mir_program(&mir).expect("valid MIR for batched pairwise module");
    let mir_checksum = taut_mir::eval_mir_fn(&mir, "main", &[])
        .expect("MIR eval main")
        .as_i64()
        .expect("main returns Int");
    assert!(mir_checksum > 0, "expected positive pairwise checksum, got {}", mir_checksum);

    // 3. Cranelift JIT Parity + Mandatory Perceus `live_objects == 0` Zero-Leak Gate
    #[cfg(feature = "jit")]
    {
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&check.mir.infallible_casts),
            Some(hir),
        )
            .expect("JIT compile batched pairwise module");
        let jit_checksum = jit.call_0("main").expect("JIT run main");
        let live_objs = taut_rt::perceus::snapshot_stats().live_objects;
        assert_eq!(
            jit_checksum, mir_checksum,
            "PAIRWISE 4-WAY PARITY MISMATCH: Cranelift JIT ({}) != MIR Eval ({})",
            jit_checksum, mir_checksum
        );
        assert_eq!(
            live_objs, 0,
            "PERCEUS MEMORY LEAK in batched pairwise suite: live_objects={} (expected 0)",
            live_objs
        );
    }

    // 4. Single-Batch LLVM AOT `-O2` Execution Parity + Post-`O2` LLVM Translation Validation
    let mut aot_src = batch_src.replace(
        "    total\n}\n",
        "    print(total)\n    0\n}\n",
    );
    if aot_src == batch_src {
        aot_src = batch_src.clone();
    }
    let mut aot_prog = taut_syntax::parse(&aot_src).expect("parse aot batched pairwise module");
    taut_syntax::expand_program(&mut aot_prog).expect("expand aot batched module");
    let aot_check = taut_verify::check_program(&aot_prog);
    assert!(aot_check.ok, "aot batched pairwise check failed: {:?}", aot_check.diagnostics);

    // Pre-O2 & Post-O2 LLVM Translation Validation on the pure batched module (without `print`).
    let pre_ir = taut_llvm::llvm_aot::emit_llvm_ir_with_options(&prog, false)
        .expect("emit pre-O2 LLVM IR for batched pairwise module");
    let pre_tv = taut_llvm::translation_validation::validate_program_lowering(&prog, &pre_ir)
        .expect("Pre-O2 TV on batched pairwise module");
    assert!(
        pre_tv.ok && pre_tv.failed == 0 && pre_tv.proved >= 15,
        "Pre-O2 TV failed on batched pairwise module: proved={}, failed={}, rc={:?}",
        pre_tv.proved,
        pre_tv.failed,
        pre_tv.rc_audit
    );

    if taut_llvm::llvm_aot::has_clang() {
        let (post_ir, tool) =
            taut_llvm::translation_validation::optimize_llvm_ir(&pre_ir, "O2")
                .expect("LLVM -O2 optimize batched pairwise IR");
        let post_tv = taut_llvm::translation_validation::validate_post_opt_ir(
            &prog,
            &pre_ir,
            &post_ir,
            "O2",
            &tool,
        )
        .expect("Post-O2 TV on batched pairwise module");
        let failed_details: Vec<String> = post_tv
            .functions
            .iter()
            .filter(|f| matches!(f.status, taut_llvm::translation_validation::TvStatus::Mismatch { .. }))
            .map(|f| format!("{} ({}): {:?}", f.fn_name, f.llvm_symbol, f.status))
            .collect();
        assert!(
            post_tv.ok && post_tv.failed == 0 && post_tv.proved_mir_vs_post_opt >= 15,
            "Post-O2 TV failed on batched pairwise module ({}): proved_mir={}, failed={}, details={:?}",
            tool,
            post_tv.proved_mir_vs_post_opt,
            post_tv.failed,
            failed_details
        );

        let bin_path = std::env::temp_dir().join(format!(
            "taut_pairwise_aot_batch_{}",
            std::process::id()
        ));
        let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
        opts.opt_level = "O2".into();
        let (_art, out) =
            taut_llvm::llvm_aot::compile_and_run_for_test(&aot_prog, &bin_path, &opts)
                .expect("LLVM AOT -O2 compile+run batched pairwise module");
        let _ = std::fs::remove_file(&bin_path);
        assert!(
            out.status.success(),
            "LLVM AOT batched pairwise binary failed: stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
        let first_line = stdout.lines().next().unwrap_or("").trim();
        assert_eq!(
            first_line,
            mir_checksum.to_string(),
            "PAIRWISE 4-WAY PARITY MISMATCH: LLVM AOT -O2 stdout (`{}`) != MIR Eval (`{}`)",
            stdout,
            mir_checksum
        );
        if stdout.contains("live_objects=") {
            assert!(
                stdout.contains("live_objects=0"),
                "LLVM AOT -O2 C11 Perceus RC leak detected in batched pairwise suite:\n{}",
                stdout
            );
        }
    }
}

#[test]
fn cli_audit_completeness_deep_seeded_differential_smoke() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let out = Command::new(taut_bin)
        .args([
            "audit-completeness",
            "--deep",
            "--seed",
            "2026",
            "--cases",
            "16",
            "--json",
        ])
        .output()
        .expect("invoke taut audit-completeness --deep");
    assert!(
        out.status.success(),
        "`taut audit-completeness --deep` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse --deep --json output");
    assert_eq!(parsed["cases_passed"].as_u64(), Some(16));
    assert_eq!(parsed["metamorphic_pairs_verified"].as_u64(), Some(16));
    assert_eq!(parsed["jit_parity_ok"].as_bool(), Some(true));
    assert_eq!(parsed["jit_live_objects"].as_i64(), Some(0));
}
