//! Pure-Taut GPU Shader Codegen Runner (`D-75` Stage 1).
//!
//! Invokes the cached native `packages/taut-gpu/codegen/main.taut` executable to verify and emit
//! Apple Metal MSL, NVIDIA CUDA, AMD ROCm HIP, WebGPU WGSL, and Vulkan GLSL directly from
//! `@gpu.kernel` IR JSON (`ir_version = 1`).

use super::pure_tools::{ensure_pure_tool_bin, make_unique_temp_dir, sanitize_ident};
use std::fs;
use std::process::Command;
use taut_syntax::Program;

/// Emits GPU shader source for `target` (`msl|cuda|hip|wgsl|glsl`) via Pure-Taut
/// `packages/taut-gpu/codegen/main.taut`.
pub(crate) fn emit_gpu_shader_via_pure_tool(
    program: &Program,
    mod_name: &str,
    target: &str,
) -> Result<String, String> {
    let ir_json = taut_syntax::gpu_ir_json::export_gpu_kernels_to_ir_json(program, mod_name)?;
    let bin = ensure_pure_tool_bin("taut-gpu/codegen", "TAUT_GPU_CODEGEN_BIN")?;
    let tmp_dir = make_unique_temp_dir("taut_gpu_codegen")?;
    let ir_path = tmp_dir.join("kernel.json");
    let out_dir = tmp_dir.join("out");
    fs::write(&ir_path, &ir_json)
        .map_err(|e| format!("failed to write `{}`: {e}", ir_path.display()))?;

    let output = Command::new(&bin)
        .args([
            "--ir",
            ir_path.to_str().unwrap_or(""),
            "--target",
            target,
            "--out",
            out_dir.to_str().unwrap_or(""),
        ])
        .output();
    let res = match output {
        Err(e) => Err(format!("failed to invoke Pure-Taut `taut-gpu/codegen`: {e}")),
        Ok(o) if !o.status.success() => Err(format!(
            "Pure-Taut `taut-gpu/codegen` failed (exit {:?}):\n{}{}",
            o.status.code(),
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )),
        Ok(_) => {
            let mod_id = sanitize_ident(mod_name);
            let ext = match target {
                "msl" | "metal" => "metal",
                "cuda" | "cu" => "cu",
                "hip" | "rocm" => "hip",
                "wgsl" | "webgpu" => "wgsl",
                _ => "comp",
            };
            let direct = out_dir.join(format!("{mod_id}.{ext}"));
            if direct.is_file() {
                fs::read_to_string(&direct)
                    .map_err(|e| format!("failed to read `{}`: {e}", direct.display()))
            } else {
                let mut combined = String::new();
                let mut paths: Vec<_> = fs::read_dir(&out_dir)
                    .map_err(|e| format!("failed to read `{}`: {e}", out_dir.display()))?
                    .flatten()
                    .map(|e| e.path())
                    .filter(|p| p.is_file())
                    .collect();
                paths.sort();
                for p in paths {
                    let s = fs::read_to_string(&p)
                        .map_err(|e| format!("failed to read `{}`: {e}", p.display()))?;
                    if !combined.is_empty() {
                        combined.push('\n');
                    }
                    combined.push_str(&s);
                }
                if combined.is_empty() {
                    Err(format!("Pure-Taut `taut-gpu/codegen` produced no output for target `{target}`"))
                } else {
                    Ok(combined)
                }
            }
        }
    };
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}
