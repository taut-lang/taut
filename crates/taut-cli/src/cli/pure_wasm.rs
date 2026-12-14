//! Pure-Taut WebAssembly 1.0 MVP Compiler Bridge (`D-75` Stage 1).
//!
//! Replaces the retired Rust `crates/taut-wasm` and `crates/taut-wasm-client` crates by routing
//! both reactive client-store builds (`emit-client`) and general single-source `taut-mir` builds
//! (`emit-mir`) through the cached native `packages/taut-wasm/main.taut` executable.

use super::pure_tools::{ensure_pure_tool_bin, make_unique_temp_dir};
use std::fs;
use std::process::Command;
use taut_syntax::Program;

/// Compiles a declarative reactive client store to Wasm 1.0 MVP via Pure-Taut `packages/taut-wasm`.
pub(crate) fn compile_wasm_client_via_pure_tool(
    coalesce_ms: u32,
    anti_join: bool,
    debounce_cards_ms: u32,
) -> Result<Vec<u8>, String> {
    let bin = ensure_pure_tool_bin("taut-wasm", "TAUT_WASM_BIN")?;
    let tmp_dir = make_unique_temp_dir("taut_wasm_client")?;
    let out_wasm = tmp_dir.join("client.wasm");

    let mut cmd = Command::new(&bin);
    cmd.args([
        "emit-client",
        "--coalesce-ms",
        &coalesce_ms.to_string(),
        "--debounce-ms",
        &debounce_cards_ms.to_string(),
        "--out",
        out_wasm.to_str().unwrap_or(""),
    ]);
    if !anti_join {
        cmd.arg("--no-anti-join");
    }

    let output = cmd.output();
    let res = match output {
        Err(e) => Err(format!("failed to invoke Pure-Taut `taut-wasm`: {e}")),
        Ok(o) if !o.status.success() => Err(format!(
            "Pure-Taut `taut-wasm emit-client` failed (exit {:?}):\n{}{}",
            o.status.code(),
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )),
        Ok(_) => fs::read(&out_wasm)
            .map_err(|e| format!("failed to read `{}`: {e}", out_wasm.display())),
    };
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}

/// Compiles a verified Taut `Program` through single-source `taut-mir` JSON into a standalone
/// `.wasm` 1.0 MVP binary via Pure-Taut `packages/taut-wasm` (`emit-mir`).
pub(crate) fn compile_program_to_wasm_via_pure_tool(
    program: &Program,
    report: &taut_verify::CheckReport,
) -> Result<Vec<u8>, String> {
    let gpu_analysis = report.mir.gpu_analysis();
    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        program,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
        |p| taut_lower::gpu_bridge::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    let mir_prog =
        taut_mir::lower_program_to_ssa_mir(&prepared.program, &report.mir.to_mir_hints());
    let (mir_json, _lowered) =
        taut_mir::wasm_json::export_mir_program_to_wasm_json(&prepared.program, &mir_prog)?;

    let bin = ensure_pure_tool_bin("taut-wasm", "TAUT_WASM_BIN")?;
    let tmp_dir = make_unique_temp_dir("taut_wasm_mir")?;
    let in_json = tmp_dir.join("mir.json");
    let out_wasm = tmp_dir.join("out.wasm");
    fs::write(&in_json, &mir_json)
        .map_err(|e| format!("failed to write `{}`: {e}", in_json.display()))?;

    let output = Command::new(&bin)
        .args([
            "emit-mir",
            "--in",
            in_json.to_str().unwrap_or(""),
            "--out",
            out_wasm.to_str().unwrap_or(""),
        ])
        .output();
    let res = match output {
        Err(e) => Err(format!("failed to invoke Pure-Taut `taut-wasm`: {e}")),
        Ok(o) if !o.status.success() => Err(format!(
            "Pure-Taut `taut-wasm emit-mir` failed (exit {:?}):\n{}{}",
            o.status.code(),
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )),
        Ok(_) => fs::read(&out_wasm)
            .map_err(|e| format!("failed to read `{}`: {e}", out_wasm.display())),
    };
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}
