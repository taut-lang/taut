//! Shared Pure-Taut `packages/taut-wasm` test runner for `taut-codegen` parity integration tests.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};
use taut_syntax::Program;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WasmMirLoweringStats {
    pub lowered_from_mir: Vec<String>,
    pub fallback_to_ast: Vec<String>,
}

fn ensure_pure_wasm_bin() -> Result<PathBuf, String> {
    static CACHED: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    CACHED
        .get_or_init(|| {
            if let Ok(p) = std::env::var("TAUT_WASM_BIN") {
                let pb = PathBuf::from(p.trim());
                if pb.is_file() {
                    return Ok(pb);
                }
            }
            let pkg_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/taut-wasm");
            let entry = pkg_dir.join("main.taut");
            if !entry.is_file() {
                return Err(format!("missing `{}`", entry.display()));
            }
            let mut files: Vec<(String, PathBuf)> = Vec::new();
            for ent in fs::read_dir(&pkg_dir)
                .map_err(|e| format!("read `{}`: {e}", pkg_dir.display()))?
                .flatten()
            {
                let p = ent.path();
                if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("taut") {
                    let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("").to_string();
                    if !name.ends_with("_test.taut") {
                        files.push((name, p));
                    }
                }
            }
            files.sort_by(|a, b| a.0.cmp(&b.0));
            let mut h1: u64 = 0xcbf29ce484222325;
            let mut h2: u64 = 0x84222325cbf29ce4;
            let mut feed = |bytes: &[u8]| {
                for &b in bytes {
                    h1 ^= b as u64;
                    h1 = h1.wrapping_mul(0x100000001b3);
                    h2 = h2
                        .wrapping_mul(0x9e3779b97f4a7c15)
                        ^ (b as u64).wrapping_add(0x517cc1b727220a95);
                }
            };
            feed(b"taut-pure-tool-v1|");
            feed(env!("CARGO_PKG_VERSION").as_bytes());
            feed(b"|");
            feed(std::env::consts::OS.as_bytes());
            feed(b"|");
            feed(std::env::consts::ARCH.as_bytes());
            feed(b"|");
            for (name, path) in &files {
                feed(name.as_bytes());
                feed(b":");
                feed(&fs::read(path).map_err(|e| format!("read `{}`: {e}", path.display()))?);
                feed(b"\0");
            }
            let digest = format!("{:016x}{:016x}", h1, h2);
            let ext = if cfg!(windows) { ".exe" } else { "" };
            let cache_dir = taut_syntax::cache::cache_root().join("pure_tools");
            let cached_bin = cache_dir.join(format!("taut_wasm_{}{}", &digest[..16], ext));
            if cached_bin.is_file() {
                return Ok(cached_bin);
            }
            fs::create_dir_all(&cache_dir)
                .map_err(|e| format!("create `{}`: {e}", cache_dir.display()))?;
            let prog = taut_pkg::load_package(&entry, taut_pkg::LoadMode::Production)?;
            let rep = taut_verify::check_program(&prog);
            if !rep.ok {
                return Err(format!("packages/taut-wasm verify failed: {:?}", rep.diagnostics));
            }
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let tmp_bin = cache_dir.join(format!(
                "taut_wasm_{}_tmp_{}_{}{}",
                &digest[..16],
                std::process::id(),
                nanos,
                ext
            ));
            let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
            opts.opt_level = "O1".into();
            opts.apply_verified_mir(&rep.mir);
            taut_llvm::llvm_aot::compile_with_options(&prog, &tmp_bin, &opts)?;
            if fs::rename(&tmp_bin, &cached_bin).is_err() && !cached_bin.is_file() {
                let _ = fs::remove_file(&tmp_bin);
                return Err(format!("failed to finalize `{}`", cached_bin.display()));
            }
            Ok(cached_bin)
        })
        .clone()
}

pub fn compile_program_to_wasm_with_mir_stats(
    program: &Program,
) -> Result<(Vec<u8>, WasmMirLoweringStats), String> {
    let rep = taut_verify::check_program(program);
    let gpu_analysis = rep.mir.gpu_analysis();
    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        program,
        Some(&rep.mir.infallible_casts),
        rep.verified_hir(),
        |p| taut_lower::gpu_bridge::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    let mir_prog =
        taut_mir::lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    let (mir_json, lowered) =
        taut_mir::wasm_json::export_mir_program_to_wasm_json(&prepared.program, &mir_prog)?;

    let bin = ensure_pure_wasm_bin()?;
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_dir = std::env::temp_dir().join(format!(
        "taut_test_wasm_{}_{}",
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&tmp_dir).map_err(|e| format!("create tmp dir: {e}"))?;
    let in_json = tmp_dir.join("mir.json");
    let out_wasm = tmp_dir.join("out.wasm");
    fs::write(&in_json, &mir_json).map_err(|e| format!("write mir.json: {e}"))?;
    let out = Command::new(&bin)
        .args([
            "emit-mir",
            "--in",
            in_json.to_str().unwrap_or(""),
            "--out",
            out_wasm.to_str().unwrap_or(""),
        ])
        .output();
    let res = match out {
        Err(e) => Err(format!("spawn taut-wasm: {e}")),
        Ok(o) if !o.status.success() => Err(format!(
            "taut-wasm emit-mir failed:\n{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )),
        Ok(_) => fs::read(&out_wasm).map_err(|e| format!("read out.wasm: {e}")),
    };
    let _ = fs::remove_dir_all(&tmp_dir);
    let bytes = res?;
    Ok((
        bytes,
        WasmMirLoweringStats {
            lowered_from_mir: lowered,
            fallback_to_ast: Vec::new(),
        },
    ))
}

#[allow(dead_code)]
pub fn compile_program_to_wasm(program: &Program) -> Result<Vec<u8>, String> {
    let (bytes, _) = compile_program_to_wasm_with_mir_stats(program)?;
    Ok(bytes)
}
