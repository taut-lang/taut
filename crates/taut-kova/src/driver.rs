//! Kova CLI Toolchain Driver: locates `kova`, invokes `kova compile` / `kova jit`,
//! and links tiny C11 host entry/print shims when producing standalone host executables.

pub use super::driver_bridge::{build_owned_test_harness_with_kova, build_test_harness_with_kova};
pub(crate) use super::driver_bridge::{
    build_c_entry_stub, ensure_kova_taut_http_bridge_obj, ensure_kova_taut_rt_bridge_objs,
};
use super::ffi_bridge::{
    can_use_kbc_mem_in_process, check_static_libkova_abi, find_libkova_path,
    try_build_exe_from_file_in_process, try_compile_file_ex_in_process,
    try_compile_kbc_mem_in_process, try_jit_eval_0_in_process,
};
use super::kbc::encode_kir_text_to_kbc;
use super::lower::{KirEmitOptions, emit_kir_from_mir};
use super::prep::{KovaProgramMeta, current_target_os_tag, extract_program_meta, preprocess_program_for_kova};
use super::split::{KovaPkgMap, extract_kova_pkg_map, for_each_split_kir_unit};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use taut_mir::MirProgram;
use taut_syntax::Program;
use taut_verify::CheckReport;

/// Owned variant of `prepare_ssa_mir_meta_and_pkgs_for_kova` for strict `--backend kova` builds:
/// drops `Program` immediately after interface/closure desugaring and drops `CheckReport`
/// immediately after extracting `MirHints` — BEFORE `lower_program_to_ssa_mir` allocates the
/// full `MirProgram`, cutting peak frontend-to-MIR memory overlap by ~400–500 MB on large apps!
pub fn prepare_owned_ssa_mir_meta_and_pkgs_for_kova(
    mut prog: Program,
    mut report: CheckReport,
    target_spec: Option<&str>,
) -> Result<(MirProgram, KovaProgramMeta, KovaPkgMap), String> {
    // Reclaim bulky verification proof traces, diagnostics, and comptime artifacts BEFORE
    // `prepare_program_for_codegen_with_hir` allocates the lowered AST!
    report.proofs = Vec::new();
    report.diagnostics = Vec::new();
    prog.comptime_artifacts = BTreeMap::new();
    prog.comptime_diagnostics = Vec::new();

    let target_os = current_target_os_tag(target_spec);
    let gpu_analysis = report.mir.gpu_analysis();
    let mut prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        &prog,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
        |p| taut_gpu::gpu_shader::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    drop(gpu_analysis);
    drop(prog);
    let mir_hints = report.mir.to_mir_hints();
    drop(report);
    preprocess_program_for_kova(
        &mut prepared.program,
        &prepared.vtables,
        &prepared.dyn_interfaces,
    );
    prepared.vtables = Vec::new();
    prepared.dyn_interfaces = BTreeMap::new();
    let meta = extract_program_meta(&prepared.program, target_os);
    let pkg_map = extract_kova_pkg_map(&prepared.program);
    prepared.program.source_files = Vec::new();
    prepared.program.file_packages = Vec::new();
    let mir = taut_mir::lower_program_to_ssa_mir(&prepared.program, &mir_hints);
    drop(prepared);
    drop(mir_hints);
    Ok((mir, meta, pkg_map))
}

/// Lower a verified Taut AST `Program` through interface/for-loop/print desugaring + Kova
/// post-verification AST preprocessing (`unsafe`, H10 FFI scopes, closures) into SSA MIR,
/// per-record / `extern "C"` / `@ffi.c_src` metadata, and per-package ownership metadata
/// ready for per-package split Kova KIR emission.
pub fn prepare_ssa_mir_meta_and_pkgs_for_kova(
    prog: &Program,
    report: &CheckReport,
    target_spec: Option<&str>,
) -> Result<(MirProgram, KovaProgramMeta, KovaPkgMap), String> {
    let target_os = current_target_os_tag(target_spec);
    let gpu_analysis = report.mir.gpu_analysis();
    let mut prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        prog,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
        |p| taut_gpu::gpu_shader::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    drop(gpu_analysis);
    preprocess_program_for_kova(
        &mut prepared.program,
        &prepared.vtables,
        &prepared.dyn_interfaces,
    );
    prepared.vtables.clear();
    prepared.dyn_interfaces.clear();
    let meta = extract_program_meta(&prepared.program, target_os);
    let pkg_map = extract_kova_pkg_map(&prepared.program);
    let mir = taut_mir::lower_program_to_ssa_mir(
        &prepared.program,
        &report.mir.to_mir_hints(),
    );
    drop(prepared);
    Ok((mir, meta, pkg_map))
}

/// Lower a verified Taut AST `Program` through interface/for-loop/print desugaring + Kova
/// post-verification AST preprocessing (`unsafe`, H10 FFI scopes, closures) into SSA MIR
/// plus per-record / `extern "C"` / `@ffi.c_src` metadata ready for Kova KIR emission.
pub fn prepare_ssa_mir_and_meta_for_kova(
    prog: &Program,
    report: &CheckReport,
    target_spec: Option<&str>,
) -> Result<(MirProgram, KovaProgramMeta), String> {
    let (mir, meta, _) = prepare_ssa_mir_meta_and_pkgs_for_kova(prog, report, target_spec)?;
    Ok((mir, meta))
}

/// Lower a verified Taut AST `Program` into SSA MIR ready for Kova KIR emission.
pub fn prepare_ssa_mir_for_kova(prog: &Program, report: &CheckReport) -> Result<MirProgram, String> {
    Ok(prepare_ssa_mir_and_meta_for_kova(prog, report, None)?.0)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KovaOutputKind {
    Executable,
    Object,
    StaticLib,
    SharedLib,
}

#[derive(Debug, Clone)]
pub struct KovaTarget {
    pub kova_name: &'static str,
    pub display_name: &'static str,
    pub obj_ext: &'static str,
    pub is_wasm: bool,
    pub supports_direct_exe: bool,
}

#[derive(Debug, Clone)]
pub struct KovaBuildOptions {
    pub module_name: String,
    pub opt_level: String,
    pub checked_overflow: bool,
    pub debug_info: bool,
    pub output_kind: KovaOutputKind,
    pub no_runtime: bool,
    pub target_spec: Option<String>,
    pub emit_kir_path: Option<PathBuf>,
    pub build_cache_dir: Option<PathBuf>,
    pub print_return_value: bool,
    pub force_run_stats_main: bool,
    pub extra_c_sources: Vec<PathBuf>,
    pub link_libs: Vec<String>,
    pub link_dirs: Vec<String>,
    pub shared_soname: Option<String>,
    pub validate_lowering: bool,
    pub meta: Option<KovaProgramMeta>,
    /// Optional per-function package ownership & bucket slugs for multi-package split compilation.
    pub pkg_map: Option<KovaPkgMap>,
}

impl Default for KovaBuildOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            opt_level: "O2".to_string(),
            checked_overflow: true,
            debug_info: false,
            output_kind: KovaOutputKind::Executable,
            no_runtime: false,
            target_spec: None,
            emit_kir_path: None,
            build_cache_dir: None,
            print_return_value: false,
            force_run_stats_main: false,
            extra_c_sources: Vec::new(),
            link_libs: Vec::new(),
            link_dirs: Vec::new(),
            shared_soname: None,
            validate_lowering: false,
            meta: None,
            pkg_map: None,
        }
    }
}

pub(crate) fn host_c_compiler() -> &'static str {
    if cfg!(windows) {
        "clang"
    } else {
        "cc"
    }
}

#[derive(Debug, Clone)]
pub struct KovaBuildArtifact {
    pub output_path: String,
    pub target_name: String,
    pub binary_bytes: u64,
    pub kir_bytes: usize,
    pub emitted_fns: usize,
    pub nsw_ops: usize,
    pub ovf_ops: usize,
    pub tailcalls: usize,
    pub kir_emit_ms: f64,
    pub tv_ms: f64,
    pub tv_proved: usize,
    pub tv_skipped: usize,
    pub kova_compile_ms: f64,
    pub link_ms: f64,
    pub cache_hit: bool,
    pub cache_hits: usize,
    pub cache_total: usize,
}

#[derive(Debug, Clone)]
pub struct KovaRunResult {
    pub exit_code: i32,
    pub stdout: String,
    pub used_map_jit: bool,
    pub kir_emit_ms: f64,
    pub kova_exec_ms: f64,
}

pub fn find_kova_binary() -> Result<PathBuf, String> {
    if let Ok(explicit) = env::var("KOVA_BIN") {
        let p = PathBuf::from(explicit.trim());
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        let exe_name = if cfg!(windows) { "kova.exe" } else { "kova" };
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(exe_name);
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    if let Ok(home) = env::var("HOME") {
        let local = PathBuf::from(home).join(".local/bin/kova");
        if local.is_file() {
            return Ok(local);
        }
    }
    Err(
        "`kova` compiler binary not found (set `KOVA_BIN=/path/to/kova` or install `kova` into `~/.local/bin/kova` / `PATH`)"
            .to_string(),
    )
}

pub fn map_target_to_kova(target_spec: Option<&str>, out_path: &Path) -> Result<KovaTarget, String> {
    let out_ext = out_path.extension().and_then(|s| s.to_str()).unwrap_or("");
    let raw = match target_spec {
        Some(s) => s.to_ascii_lowercase(),
        None if out_ext == "wasm" => "wasm32".to_string(),
        None => {
            if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
                "aarch64".to_string()
            } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
                "aarch64-linux".to_string()
            } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
                "x86_64-linux".to_string()
            } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
                "x86_64-windows".to_string()
            } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
                "aarch64-windows".to_string()
            } else {
                "aarch64".to_string()
            }
        }
    };

    match raw.as_str() {
        "aarch64" | "aarch64-macos" | "macos-arm64" | "darwin-arm64" | "arm64-apple-darwin"
        | "aarch64-apple-darwin" => Ok(KovaTarget {
            kova_name: "aarch64",
            display_name: "aarch64-macos (Mach-O)",
            obj_ext: "o",
            is_wasm: false,
            supports_direct_exe: true,
        }),
        "aarch64-linux" | "linux-arm64" | "linux-aarch64" | "aarch64-unknown-linux-gnu" => {
            Ok(KovaTarget {
                kova_name: "aarch64-linux",
                display_name: "aarch64-linux (ELF64)",
                obj_ext: "o",
                is_wasm: false,
                supports_direct_exe: true,
            })
        }
        "aarch64-freestanding" | "arm64-freestanding" | "aarch64-unknown-none-elf" => {
            Ok(KovaTarget {
                kova_name: "aarch64-linux",
                display_name: "aarch64-freestanding (ELF64)",
                obj_ext: "o",
                is_wasm: false,
                supports_direct_exe: false,
            })
        }
        "x86_64" | "x86_64-linux" | "linux-x86_64" | "linux-x64" | "x86_64-unknown-linux-gnu" => {
            Ok(KovaTarget {
                kova_name: "x86_64-linux",
                display_name: "x86_64-linux (ELF64)",
                obj_ext: "o",
                is_wasm: false,
                supports_direct_exe: true,
            })
        }
        "x86_64-freestanding" | "amd64-freestanding" | "x86_64-unknown-none-elf" => {
            Ok(KovaTarget {
                kova_name: "x86_64-linux",
                display_name: "x86_64-freestanding (ELF64)",
                obj_ext: "o",
                is_wasm: false,
                supports_direct_exe: false,
            })
        }
        "x86_64-windows" | "win64" | "windows-x86_64" | "windows-x64"
        | "x86_64-pc-windows-msvc" => Ok(KovaTarget {
            kova_name: "x86_64-windows",
            display_name: "x86_64-windows (PE-COFF)",
            obj_ext: "obj",
            is_wasm: false,
            supports_direct_exe: true,
        }),
        "aarch64-windows" | "windows-arm64" | "windows-aarch64" | "aarch64-pc-windows-msvc" => {
            Ok(KovaTarget {
                kova_name: "aarch64-windows",
                display_name: "aarch64-windows (PE-COFF)",
                obj_ext: "obj",
                is_wasm: false,
                supports_direct_exe: true,
            })
        }
        "riscv32" | "riscv32im" | "esp32c3" => Ok(KovaTarget {
            kova_name: "riscv32",
            display_name: "riscv32im (ELF32)",
            obj_ext: "o",
            is_wasm: false,
            supports_direct_exe: false,
        }),
        "riscv64" | "riscv64gc" | "riscv64-linux" | "riscv64-unknown-elf"
        | "riscv64-unknown-linux-gnu" => Ok(KovaTarget {
            kova_name: "riscv64",
            display_name: "riscv64gc (ELF64)",
            obj_ext: "o",
            is_wasm: false,
            supports_direct_exe: false,
        }),
        "riscv64-freestanding" | "riscv64-unknown-none-elf" => Ok(KovaTarget {
            kova_name: "riscv64",
            display_name: "riscv64-freestanding (ELF64)",
            obj_ext: "o",
            is_wasm: false,
            supports_direct_exe: false,
        }),
        "xtensa" | "xtensa-esp32" | "esp32s3" => Ok(KovaTarget {
            kova_name: "xtensa",
            display_name: "xtensa-esp32s3 (ELF32)",
            obj_ext: "o",
            is_wasm: false,
            supports_direct_exe: false,
        }),
        "wasm32" | "wasm" | "wasm32-unknown-unknown" => Ok(KovaTarget {
            kova_name: "wasm32",
            display_name: "wasm32 (Ring 2 WebAssembly v1)",
            obj_ext: "wasm",
            is_wasm: true,
            supports_direct_exe: false,
        }),
        other => Err(format!(
            "unsupported `--backend kova` target `{}` (supported: aarch64, aarch64-linux, aarch64-freestanding, x86_64-linux, x86_64-freestanding, x86_64-windows, aarch64-windows, riscv32, riscv64, riscv64-freestanding, xtensa, wasm32)",
            other
        )),
    }
}

pub(crate) fn kova_opt_flag(opt_level: &str) -> Option<&'static str> {
    match opt_level.trim() {
        "O0" | "-O0" => None,
        "O3" | "-O3" => Some("-O3"),
        "Oz" | "-Oz" | "Os" | "-Os" => Some("-Oz"),
        _ => Some("-O2"),
    }
}

pub(crate) fn kova_bin_fingerprint(kova_bin: Option<&Path>) -> String {
    if let Some(p) = kova_bin {
        if let Ok(m) = fs::metadata(p) {
            let len = m.len();
            let mt = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| d.as_secs())
                .unwrap_or(0);
            return format!("{}:{}:{}", p.display(), len, mt);
        }
    }
    "inproc".to_string()
}

pub(crate) fn unique_temp_path(stem: &str, ext: &str) -> PathBuf {
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    env::temp_dir().join(format!(
        "taut_kova_{}_{}_{}.{}",
        stem,
        std::process::id(),
        n,
        ext
    ))
}

pub(crate) fn resolve_kova_inline_leaf_max_insts(opt_level: &str) -> usize {
    if let Ok(raw) = env::var("TAUT_KOVA_INLINE_LEAF_INSTS")
        && let Ok(v) = raw.trim().parse::<usize>()
    {
        return v;
    }
    match opt_level.trim() {
        "O3" | "-O3" => 40,
        "O2" | "-O2" => 16,
        _ => 0,
    }
}

/// Encode owned KIR text to compact binary `.kbc` v1 (or fallback `.kir`), write to disk,
/// and drop both `kir_text` and encoded `.kbc` bytes immediately before returning.
pub(crate) fn write_kir_or_kbc_wire_owned(
    kir_text: String,
    stem: &str,
    existing_kir_path: Option<&Path>,
) -> Result<(PathBuf, bool), String> {
    let enc = encode_kir_text_to_kbc(&kir_text);
    match enc {
        Ok(kbc_bytes) => {
            drop(kir_text);
            let p = unique_temp_path(stem, "kbc");
            fs::write(&p, &kbc_bytes).map_err(|e| format!("failed to write temp KBC: {e}"))?;
            drop(kbc_bytes);
            Ok((p, true))
        }
        Err(_) => {
            if let Some(p) = existing_kir_path {
                drop(kir_text);
                Ok((p.to_path_buf(), false))
            } else {
                let p = unique_temp_path(stem, "kir");
                fs::write(&p, &kir_text).map_err(|e| format!("failed to write temp KIR: {e}"))?;
                drop(kir_text);
                Ok((p, true))
            }
        }
    }
}

/// Compile a `.kbc`/`.kir` wire file via in-process `libkova` (with seamless CLI fallback).
#[allow(clippy::too_many_arguments)]
pub(crate) fn invoke_kova_compile_wire(
    kova_bin: Option<&Path>,
    wire_path: &Path,
    target: &KovaTarget,
    opt_level: &str,
    debug_info: bool,
    kmir_cache_dir: Option<&Path>,
    direct_exe: bool,
    print_return_value: bool,
    compile_dest: &Path,
) -> Result<(), String> {
    let in_process_res = if direct_exe {
        try_build_exe_from_file_in_process(
            kova_bin,
            wire_path,
            target.kova_name,
            opt_level,
            "taut_main",
            print_return_value,
            compile_dest,
        )
    } else {
        try_compile_file_ex_in_process(
            kova_bin,
            wire_path,
            target.kova_name,
            opt_level,
            debug_info,
            kmir_cache_dir,
            compile_dest,
        )
    };

    let run_cli = |bin: &Path, prefix_err: Option<&str>| -> Result<(), String> {
        let mut kova_cmd = Command::new(bin);
        if direct_exe {
            kova_cmd
                .arg("exe")
                .arg(wire_path)
                .arg(target.kova_name)
                .arg(compile_dest);
            if let Some(flag) = kova_opt_flag(opt_level) {
                kova_cmd.arg(flag);
            } else {
                kova_cmd.arg("-O0");
            }
            kova_cmd.args(["--entry", "taut_main"]);
            if print_return_value {
                kova_cmd.arg("--print-ret");
            }
        } else {
            kova_cmd
                .arg("compile")
                .arg(wire_path)
                .arg(target.kova_name)
                .arg(compile_dest);
            if let Some(flag) = kova_opt_flag(opt_level) {
                kova_cmd.arg(flag);
            }
            if debug_info {
                kova_cmd.arg("-g");
            }
            if let Some(cd) = kmir_cache_dir {
                kova_cmd.arg("--cache-dir").arg(cd);
            }
        }
        let kova_out = kova_cmd
            .output()
            .map_err(|e| format!("failed to execute `{}`: {e}", bin.display()))?;
        if kova_out.status.success() {
            Ok(())
        } else if let Some(ffi_err) = prefix_err {
            Err(format!(
                "{}; CLI fallback `kova {}` also failed (exit {:?}):\n{}\n{}",
                ffi_err,
                if direct_exe { "exe" } else { "compile" },
                kova_out.status.code(),
                String::from_utf8_lossy(&kova_out.stdout),
                String::from_utf8_lossy(&kova_out.stderr)
            ))
        } else {
            Err(format!(
                "`kova {}` failed (exit {:?}):\n{}\n{}",
                if direct_exe { "exe" } else { "compile" },
                kova_out.status.code(),
                String::from_utf8_lossy(&kova_out.stdout),
                String::from_utf8_lossy(&kova_out.stderr)
            ))
        }
    };

    match in_process_res {
        Some(Ok(_written_bytes)) => Ok(()),
        Some(Err(ffi_err)) => {
            if let Some(bin) = kova_bin {
                run_cli(bin, Some(&ffi_err))
            } else {
                Err(ffi_err)
            }
        }
        None => {
            let owned_bin;
            let bin = match kova_bin {
                Some(b) => b,
                None => {
                    owned_bin = find_kova_binary()?;
                    owned_bin.as_path()
                }
            };
            run_cli(bin, None)
        }
    }
}

pub fn compile_mir_with_kova(
    mir: &MirProgram,
    out_path: &Path,
    opts: &KovaBuildOptions,
) -> Result<KovaBuildArtifact, String> {
    compile_owned_mir_with_kova(mir.clone(), out_path, opts.clone())
}

/// Owned Kova compilation entrypoint that aggressively drops `MirProgram`, `KovaProgramMeta`,
/// and monolithic KIR text BEFORE invoking `libkova` / `kova`, and performs per-package KIR
/// splitting + sequential content-addressed `.o` caching for multi-package builds.
pub fn compile_owned_mir_with_kova(
    mir: MirProgram,
    out_path: &Path,
    mut opts: KovaBuildOptions,
) -> Result<KovaBuildArtifact, String> {
    let kova_bin = find_kova_binary().ok();
    let target = map_target_to_kova(opts.target_spec.as_deref(), out_path)?;
    let wants_exec = opts.output_kind == KovaOutputKind::Executable && !target.is_wasm;
    let wants_static = opts.output_kind == KovaOutputKind::StaticLib;
    let wants_shared = opts.output_kind == KovaOutputKind::SharedLib;
    if target.is_wasm && (wants_static || wants_shared) {
        return Err(
            "`--backend kova --target wasm32` emits a standalone `.wasm` module; omit `--lib static`/`--lib shared`"
                .to_string(),
        );
    }
    if wants_exec && !target.supports_direct_exe {
        return Err(format!(
            "`--backend kova` target `{}` emits relocatable objects; pass `--lib obj` (or `-o out.{}`)",
            target.display_name, target.obj_ext
        ));
    }

    let has_main = mir.functions.iter().any(|f| f.name == "main");
    if wants_exec && !has_main {
        return Err(
            "`--backend kova` executable build requires a `main` function (use `--lib obj` for libraries)"
                .to_string(),
        );
    }

    let rename_main = (wants_exec || wants_static || wants_shared) && has_main;
    let lib_roots: Option<Vec<String>> = if (wants_static || wants_shared)
        && let Some(meta) = &opts.meta
        && !meta.ffi_exports.is_empty()
    {
        Some(meta.ffi_exports.keys().cloned().collect())
    } else if opts.output_kind == KovaOutputKind::Object && opts.no_runtime {
        let mut explicit_roots: Vec<String> = Vec::new();
        let mut fallback_roots: Vec<String> = Vec::new();
        let std_fns = opts.pkg_map.as_ref().map(|pm| &pm.std_fns);
        for f in &mir.functions {
            let is_exported = f.is_used
                || f.name == "main"
                || opts.meta.as_ref().is_some_and(|m| m.ffi_exports.contains_key(&f.name));
            if is_exported {
                explicit_roots.push(f.name.clone());
            } else if !std_fns.is_some_and(|s| s.contains(&f.name))
                && !(f.name.starts_with("__m__") && (f.name.ends_with("__from_tag") || f.name.ends_with("__name")))
            {
                fallback_roots.push(f.name.clone());
            }
        }
        let roots = if !explicit_roots.is_empty() { explicit_roots } else { fallback_roots };
        if roots.is_empty() { None } else { Some(roots) }
    } else if wants_exec && has_main {
        Some(vec!["main".to_string()])
    } else {
        None
    };

    // Extract tiny link/export metadata and KIR-symbol->package map BEFORE moving `opts.meta` into KIR emission!
    let mut meta_c_sources: Vec<PathBuf> = Vec::new();
    let mut meta_link_libs: Vec<String> = Vec::new();
    let mut meta_link_frameworks: Vec<String> = Vec::new();
    let mut exported_c_symbols: Vec<String> = Vec::new();
    if let Some(meta) = &opts.meta {
        meta_c_sources = meta.c_sources.clone();
        meta_link_libs = meta.link_libs.clone();
        meta_link_frameworks = meta.link_frameworks.clone();
        for sym in meta.ffi_exports.values() {
            if !exported_c_symbols.contains(sym) {
                exported_c_symbols.push(sym.clone());
            }
        }
        exported_c_symbols.sort();
    }
    let pkg_map = opts.pkg_map.take();
    let (mut kir_fn_to_pkg, pkg_buckets) = if let Some(pm) = pkg_map {
        super::split::populate_kir_fn_to_pkg_from_mir(&mir, pm, rename_main, opts.meta.as_ref())
    } else {
        (BTreeMap::new(), BTreeMap::new())
    };

    let emit_opts = KirEmitOptions {
        module_name: opts.module_name.clone(),
        checked_overflow: opts.checked_overflow,
        rename_main_for_c_entry: rename_main,
        root_fns: lib_roots,
        meta: opts.meta.take(),
        max_tailcall_args: super::types::max_tailcall_args_for_kova_target(target.kova_name),
        debug: opts.debug_info,
        target_is_x86_64: target.kova_name.starts_with("x86_64"),
        no_runtime: opts.no_runtime,
    };

    let t_kir = Instant::now();
    let kir = emit_kir_from_mir(&mir, &emit_opts)?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;
    // Free `KovaProgramMeta` immediately after KIR emission.
    drop(emit_opts);

    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("failed to create dir: {e}"))?;
        }
    }

    if let Some(p) = &opts.emit_kir_path {
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        fs::write(p, &kir.kir_text)
            .map_err(|e| format!("failed to write KIR `{}`: {e}", p.display()))?;
    }

    let mut tv_ms = 0.0f64;
    let mut tv_proved = 0usize;
    let mut tv_skipped = 0usize;
    if opts.validate_lowering {
        let t_tv = Instant::now();
        let tv_opts = crate::translation_validation::KirTvOptions { checked_overflow: opts.checked_overflow };
        let tv = crate::translation_validation::validate_mir_vs_kir(&mir, &kir.kir_text, &tv_opts)?;
        tv_ms = t_tv.elapsed().as_secs_f64() * 1000.0;
        tv_proved = tv.proved;
        tv_skipped = tv.skipped;
        if !tv.ok {
            let mut details = String::new();
            for fr in &tv.functions {
                match &fr.status {
                    crate::translation_validation::KirTvStatus::Mismatch { counterexample } =>
                        details.push_str(&format!("\n  - `{}` (@{}): counterexample: {}", fr.fn_name, fr.kir_symbol, counterexample)),
                    crate::translation_validation::KirTvStatus::Unknown { reason } =>
                        details.push_str(&format!("\n  - `{}` (@{}): solver unknown: {}", fr.fn_name, fr.kir_symbol, reason)),
                    _ => {}
                }
            }
            return Err(format!(
                "FAIL-CLOSED: MIR -> Kova KIR translation validation failed ({} mismatch, {} unknown):{}",
                tv.failed, tv.unknown, details
            ));
        }
    }
    // Free entire `MirProgram` immediately after KIR emit + optional translation validation!
    drop(mir);

    // Extract small summary fields from `kir` before moving/dropping `kir.kir_text`.
    let kir_bytes = kir.kir_text.len();
    let emitted_fns_len = kir.emitted_fns.len();
    let nsw_ops = kir.nsw_ops;
    let ovf_ops = kir.ovf_ops;
    let tailcalls = kir.tailcalls;
    let entry_returns_unit = kir.entry_returns_unit;
    let entry_returns_bool = kir.entry_returns_bool;
    let entry_returns_float = kir.entry_returns_float;
    let uses_taut_rt = kir.uses_taut_rt;
    let uses_http = kir.kir_text.contains("taut_sys_http");
    let uses_os = kir.kir_text.contains("@taut_sys_");
    let has_drop_helpers = kir.kir_text.contains("\nfn @__kova_drop_");
    let has_c_sources = !opts.extra_c_sources.is_empty()
        || !opts.link_libs.is_empty()
        || !meta_c_sources.is_empty()
        || !meta_link_libs.is_empty();
    let has_non_kova_extern = kir.extern_fns.iter().any(|s| !s.starts_with("kova_rt_"));
    let needs_rt_link =
        wants_exec && (uses_taut_rt || has_c_sources || has_non_kova_extern || opts.debug_info);
    let direct_exe = wants_exec && !needs_rt_link;

    let distinct_user_pkgs: usize = if kir_fn_to_pkg.is_empty() {
        1
    } else {
        kir.emitted_fns
            .iter()
            .map(|ksym| kir_fn_to_pkg.get(ksym).copied().unwrap_or(0))
            .collect::<BTreeSet<u32>>()
            .len()
    };
    let no_split = env::var("TAUT_KOVA_NO_SPLIT").as_deref() == Ok("1");
    let inline_leaf_max_insts = resolve_kova_inline_leaf_max_insts(&opts.opt_level);
    let can_split = distinct_user_pkgs >= 2
        && !target.is_wasm
        && opts.emit_kir_path.is_none()
        && opts.output_kind != KovaOutputKind::Object
        && !direct_exe
        && !no_split;
    let expected_units = if can_split {
        distinct_user_pkgs + usize::from(has_drop_helpers)
    } else {
        1
    };

    let no_cache = env::var("TAUT_NO_CACHE").as_deref() == Ok("1");
    let sanitize_env = env::var("TAUT_SANITIZE").unwrap_or_default();
    let kova_fp = kova_bin_fingerprint(kova_bin.as_deref());

    // Shared whole-build fastbin cache (`<build_cache_dir>/fastbin_v1_kova_<bucket>__<sha256>.out`).
    // Bypass when `--no-cache`, `--emit-kir`/`--dump-kir`, `--validate-lowering`, or macOS `-g`
    // executable (which emits a companion `.dSYM` bundle alongside `out_path`) is requested.
    let fastbin_cache_path: Option<PathBuf> = if no_cache
        || opts.emit_kir_path.is_some()
        || opts.validate_lowering
        || (opts.debug_info && wants_exec && cfg!(target_os = "macos"))
    {
            None
        } else {
        opts.build_cache_dir.as_ref().and_then(|cdir| {
            let mut h = Sha256::new();
            h.update(b"kova-fastbin-v9\0");
            h.update(kova_fp.as_bytes());
            h.update(b"\0");
            h.update(sanitize_env.as_bytes());
            h.update(b"\0");
            h.update(target.kova_name.as_bytes());
            h.update(b"\0");
            h.update(opts.opt_level.as_bytes());
            h.update(b"\0");
            h.update(opts.shared_soname.as_deref().unwrap_or("").as_bytes());
            h.update([
                opts.debug_info as u8,
                opts.print_return_value as u8,
                opts.force_run_stats_main as u8,
                opts.output_kind as u8,
                opts.no_runtime as u8,
                can_split as u8,
            ]);
            h.update((inline_leaf_max_insts as u64).to_le_bytes());
            h.update(kir.kir_text.as_bytes());
            for p in &meta_c_sources {
                h.update(p.to_string_lossy().as_bytes());
                if let Ok(b) = fs::read(p) {
                    h.update(&b);
                }
            }
            for l in &meta_link_libs {
                h.update(l.as_bytes());
            }
            for f in &meta_link_frameworks {
                h.update(f.as_bytes());
            }
            for p in &opts.extra_c_sources {
                h.update(p.to_string_lossy().as_bytes());
                if let Ok(b) = fs::read(p) {
                    h.update(&b);
                }
            }
            for l in &opts.link_libs {
                h.update(l.as_bytes());
            }
            for d in &opts.link_dirs {
                h.update(d.as_bytes());
            }
            let digest = h.finalize();
            let hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
            let _ = fs::create_dir_all(cdir);
            let bucket: String = opts
                .module_name
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                .collect();
            Some(cdir.join(format!("fastbin_v1_kova_{}__{}.out", bucket, hex)))
        })
    };

    if let Some(cp) = &fastbin_cache_path {
        if cp.is_file() && fs::copy(cp, out_path).is_ok() {
            let meta_path = cp.with_extension("units");
            let cached_total = fs::read_to_string(&meta_path)
                .ok()
                .and_then(|s| s.trim().parse::<usize>().ok())
                .unwrap_or(expected_units);
            drop(kir);
            #[cfg(unix)]
            if wants_exec {
                use std::os::unix::fs::PermissionsExt;
                if let Ok(m) = fs::metadata(out_path) {
                    let mut p = m.permissions();
                    p.set_mode(0o755);
                    let _ = fs::set_permissions(out_path, p);
                }
            }
            let binary_bytes = fs::metadata(out_path).map(|m| m.len()).unwrap_or(0);
            return Ok(KovaBuildArtifact {
                output_path: out_path.display().to_string(),
                target_name: target.display_name.to_string(),
                binary_bytes,
                kir_bytes,
                emitted_fns: emitted_fns_len,
                nsw_ops,
                ovf_ops,
                tailcalls,
                kir_emit_ms,
                tv_ms,
                tv_proved,
                tv_skipped,
                kova_compile_ms: 0.0,
                link_ms: 0.0,
                cache_hit: true,
                cache_hits: cached_total,
                cache_total: cached_total,
            });
        }
    }

    // Move `kir_text` out and drop the rest of `KirModuleOutput`.
    let kir_text = if wants_static {
        super::split::scope_static_lib_internal_symbols(
            &kir.kir_text,
            &opts.module_name,
            &exported_c_symbols,
            !can_split,
            &mut kir_fn_to_pkg,
        )
    } else {
        kir.kir_text
    };
    drop(kir.emitted_fns);
    drop(kir.extern_fns);

    let t_kova = Instant::now();
    let mut compiled_objs: Vec<(PathBuf, bool /* is_temp */)> = Vec::new();
    let mut cache_hits = 0usize;
    let mut cache_total = 1usize;
    let mut is_direct_output = false;

    // Stream multi-package KIR into per-package units ONE unit at a time (never holding all
    // unit KIR text buffers in memory simultaneously!), hashing, resolving `.o` cache hits, and
    // encoding uncached units into compact `.kbc` buffers (ABI 710 zero-temp-file) or temp wire
    // files before dropping `kir_text`!
    let split_outcome = if can_split {
        compile_split_kir_units_to_objs(
            kir_text,
            &opts.module_name,
            &kir_fn_to_pkg,
            &pkg_buckets,
            inline_leaf_max_insts,
            kova_bin.as_deref(),
            &target,
            &opts.opt_level,
            opts.debug_info,
            opts.build_cache_dir.as_deref(),
            no_cache,
            &kova_fp,
            &sanitize_env,
        )?
    } else {
        SplitCompileOutcome::FallbackSingle(kir_text)
    };
    drop(kir_fn_to_pkg);
    drop(pkg_buckets);

    if let SplitCompileOutcome::Compiled {
        objs,
        hits,
        total,
    } = split_outcome
    {
        cache_hits = hits;
        cache_total = total;
        compiled_objs.extend(objs);
    } else if let SplitCompileOutcome::FallbackSingle(kir_text) = split_outcome {
        // Single-unit path (1-package, `--lib obj`, `--target wasm32`, `--emit-kir`, Tier A `direct_exe`, or `TAUT_KOVA_NO_SPLIT=1`).
        let obj_cache_path: Option<PathBuf> = if no_cache || direct_exe {
            None
        } else {
            opts.build_cache_dir.as_ref().map(|cdir| {
                let mut h = Sha256::new();
                h.update(b"kova-obj-v4\0");
                h.update(kova_fp.as_bytes());
                h.update(b"\0");
                h.update(sanitize_env.as_bytes());
                h.update(b"\0");
                h.update(target.kova_name.as_bytes());
                h.update(b"\0");
                h.update(opts.opt_level.as_bytes());
                h.update([opts.debug_info as u8]);
                h.update(kir_text.as_bytes());
                let digest = h.finalize();
                let hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
                let _ = fs::create_dir_all(cdir);
                let bucket: String = opts
                    .module_name
                    .chars()
                    .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                    .collect();
                cdir.join(format!(
                    "obj_v1_kova_{}__{}.{}",
                    bucket, hex, target.obj_ext
                ))
            })
        };

        let tmp_obj = if wants_static || wants_shared || needs_rt_link {
            Some(unique_temp_path(&opts.module_name, target.obj_ext))
        } else {
            is_direct_output = true;
            None
        };
        let compile_dest = tmp_obj.as_deref().unwrap_or(out_path);
        let kmir_cache_dir = opts.build_cache_dir.as_ref().map(|d| d.join("kova_kmir"));

        let obj_cache_hit = obj_cache_path
            .as_ref()
            .is_some_and(|cp| cp.is_file() && fs::copy(cp, compile_dest).is_ok());

        if obj_cache_hit {
            drop(kir_text);
            cache_hits = 1;
        } else {
            // Try ABI 710+ zero-temp-file in-memory `.kbc` compilation first when available,
            // falling back transparently to temp `.kbc`/`.kir` + `kova_compile_file[_ex]` on ABI 700.
            let res = match encode_kir_text_to_kbc(&kir_text) {
                Ok(kbc_bytes) => {
                    drop(kir_text);
                    let mem_res = if !direct_exe {
                        try_compile_kbc_mem_in_process(
                            kova_bin.as_deref(),
                            &kbc_bytes,
                            target.kova_name,
                            &opts.opt_level,
                            opts.debug_info,
                            kmir_cache_dir.as_deref(),
                        )
                    } else {
                        None
                    };
                    match mem_res {
                        Some(Ok(obj_bytes)) => {
                            drop(kbc_bytes);
                            fs::write(compile_dest, &obj_bytes).map_err(|e| {
                                format!(
                                    "failed to write in-memory Kova output `{}`: {e}",
                                    compile_dest.display()
                                )
                            })
                        }
                        Some(Err(err)) => {
                            drop(kbc_bytes);
                            Err(err)
                        }
                        None => {
                            let wire_path = unique_temp_path(&opts.module_name, "kbc");
                            fs::write(&wire_path, &kbc_bytes)
                                .map_err(|e| format!("failed to write temp KBC: {e}"))?;
                            drop(kbc_bytes);
                            let r = invoke_kova_compile_wire(
                                kova_bin.as_deref(),
                                &wire_path,
                                &target,
                                &opts.opt_level,
                                opts.debug_info,
                                kmir_cache_dir.as_deref(),
                                direct_exe,
                                opts.print_return_value,
                                compile_dest,
                            );
                            let _ = fs::remove_file(&wire_path);
                            r
                        }
                    }
                }
                Err(_) => {
                    let (wire_path, remove_wire) = if let Some(p) = opts.emit_kir_path.as_deref() {
                        drop(kir_text);
                        (p.to_path_buf(), false)
                    } else {
                        let p = unique_temp_path(&opts.module_name, "kir");
                        fs::write(&p, &kir_text)
                            .map_err(|e| format!("failed to write temp KIR: {e}"))?;
                        drop(kir_text);
                        (p, true)
                    };
                    let r = invoke_kova_compile_wire(
                        kova_bin.as_deref(),
                        &wire_path,
                        &target,
                        &opts.opt_level,
                        opts.debug_info,
                        kmir_cache_dir.as_deref(),
                        direct_exe,
                        opts.print_return_value,
                        compile_dest,
                    );
                    if remove_wire {
                        let _ = fs::remove_file(&wire_path);
                    }
                    r
                }
            };
            if let Err(err) = res {
                if let Some(p) = &tmp_obj {
                    let _ = fs::remove_file(p);
                }
                return Err(err);
            }
            if let Some(cp) = &obj_cache_path {
                let tmp_cp = unique_temp_path("kova_obj", "tmp");
                if fs::copy(compile_dest, &tmp_cp).is_ok() {
                    let _ = fs::rename(&tmp_cp, cp);
                    let _ = fs::remove_file(&tmp_cp);
                }
            }
        }
        if let Some(obj_p) = tmp_obj {
            compiled_objs.push((obj_p, true));
        }
    }

    let kova_compile_ms = if cache_hits == cache_total {
        0.0
    } else {
        t_kova.elapsed().as_secs_f64() * 1000.0
    };

    let cleanup_compiled_objs = |objs: &[(PathBuf, bool)]| {
        for (p, is_tmp) in objs {
            if *is_tmp {
                let _ = fs::remove_file(p);
            }
        }
    };

    let mut link_ms = 0.0;
    if !compiled_objs.is_empty() {
        let t_link = Instant::now();
        if needs_rt_link {
            let (rt_objs, use_pure_taut_pal) = ensure_kova_taut_rt_bridge_objs()?;
            let http_obj = if uses_http && !use_pure_taut_pal {
                Some(ensure_kova_taut_http_bridge_obj()?)
            } else {
                None
            };
            let cli_mode = uses_os && !opts.force_run_stats_main;
            let entry_c = unique_temp_path(&opts.module_name, "entry.c");
            let ret_stub = build_c_entry_stub(
                entry_returns_unit,
                entry_returns_bool,
                entry_returns_float,
                opts.print_return_value && !cli_mode,
                cli_mode,
            );
            fs::write(&entry_c, ret_stub)
                .map_err(|e| format!("failed to write Kova entry stub: {e}"))?;
            let mut cc_cmd = Command::new(host_c_compiler());
            cc_cmd.arg("-O2");
            if opts.debug_info {
                cc_cmd.arg("-g");
            }
            for (obj_p, _) in &compiled_objs {
                cc_cmd.arg(obj_p);
            }
            for robj in &rt_objs {
                cc_cmd.arg(robj);
            }
            if let Some(hobj) = &http_obj {
                cc_cmd.arg(hobj);
            }
            cc_cmd.arg(&entry_c);
            for csrc in &meta_c_sources {
                cc_cmd.arg(csrc);
            }
            for lib in &meta_link_libs {
                cc_cmd.arg(format!("-l{}", lib));
            }
            if cfg!(target_os = "macos") {
                for fw in &meta_link_frameworks {
                    cc_cmd.arg("-framework").arg(fw);
                }
            }
            for csrc in &opts.extra_c_sources {
                cc_cmd.arg(csrc);
            }
            for dir in &opts.link_dirs {
                cc_cmd.arg(format!("-L{}", dir));
            }
            for lib in &opts.link_libs {
                cc_cmd.arg(format!("-l{}", lib));
            }
            if uses_http && !use_pure_taut_pal && !cfg!(windows) {
                cc_cmd.arg("-lcurl");
            }
            if !cfg!(windows) {
                cc_cmd.arg("-lpthread");
                cc_cmd.arg("-lm");
                if cfg!(target_os = "linux") {
                    cc_cmd.arg("-ldl");
                }
            } else {
                cc_cmd.args(["-lws2_32", "-lbcrypt", "-Wl,/OPT:REF"]);
            }
            if cfg!(target_os = "macos") {
                cc_cmd.arg("-Wl,-dead_strip");
            } else if !cfg!(windows) {
                cc_cmd.arg("-Wl,--gc-sections");
            }
            let status = cc_cmd
                .arg("-o")
                .arg(out_path)
                .output()
                .map_err(|e| format!("failed to invoke `{}` for Kova Perceus runtime link: {e}", host_c_compiler()))?;
            link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
            #[cfg(target_os = "macos")]
            if opts.debug_info && status.status.success() {
                // Generate companion `.dSYM` bundle from temporary `.o` files BEFORE deleting them!
                let _ = Command::new("dsymutil").arg(out_path).output();
            }
            cleanup_compiled_objs(&compiled_objs);
            let _ = fs::remove_file(&entry_c);
            if !status.status.success() {
                return Err(format!(
                    "Kova Perceus runtime link failed:\n{}",
                    String::from_utf8_lossy(&status.stderr)
                ));
            }
        } else if wants_static {
            let mut extra_objs: Vec<PathBuf> = Vec::new();
            let mut all_c_srcs: Vec<&Path> = Vec::new();
            for csrc in &meta_c_sources {
                all_c_srcs.push(csrc.as_path());
            }
            for csrc in &opts.extra_c_sources {
                all_c_srcs.push(csrc.as_path());
            }
            for csrc in all_c_srcs {
                let eo = unique_temp_path(&opts.module_name, "csrc.o");
                let mut ce = Command::new(host_c_compiler());
                ce.arg("-O2").arg("-c");
                if !cfg!(windows) {
                    ce.arg("-fPIC");
                }
                if opts.debug_info {
                    ce.arg("-g");
                }
                let oe = ce
                    .arg(csrc)
                    .arg("-o")
                    .arg(&eo)
                    .output()
                    .map_err(|e| format!("failed to compile `{}` for static lib: {e}", csrc.display()))?;
                if !oe.status.success() {
                    cleanup_compiled_objs(&compiled_objs);
                    for p in &extra_objs {
                        let _ = fs::remove_file(p);
                    }
                    return Err(format!(
                        "compiling `{}` for static lib failed:\n{}",
                        csrc.display(),
                        String::from_utf8_lossy(&oe.stderr)
                    ));
                }
                extra_objs.push(eo);
            }

            let mut owned_rt_objs: Vec<PathBuf> = Vec::new();
            if !opts.no_runtime && uses_taut_rt {
                let (rt_objs, use_pure_taut_pal) = ensure_kova_taut_rt_bridge_objs()?;
                owned_rt_objs.extend(rt_objs);
                if uses_http && !use_pure_taut_pal {
                    owned_rt_objs.push(ensure_kova_taut_http_bridge_obj()?);
                }
            }
            let mut ar_objs: Vec<&Path> = compiled_objs.iter().map(|(p, _)| p.as_path()).collect();
            for ro in &owned_rt_objs {
                ar_objs.push(ro.as_path());
            }
            for eo in &extra_objs {
                ar_objs.push(eo.as_path());
            }
            let target_is_windows = target.kova_name.ends_with("-windows");
            let target_is_host = (cfg!(target_os = "macos") && target.kova_name == "aarch64")
                || (cfg!(target_os = "linux") && target.display_name.contains("(ELF64)") && target.supports_direct_exe)
                || (cfg!(windows) && target_is_windows);
            let ar_res = taut_rt_src::run_static_archiver(
                out_path,
                &ar_objs,
                target_is_host,
                target_is_windows,
            );
            link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
            cleanup_compiled_objs(&compiled_objs);
            for eo in &extra_objs {
                let _ = fs::remove_file(eo);
            }
            ar_res?;
        } else {
            let mut cc = Command::new(host_c_compiler());
            let mut temp_files: Vec<PathBuf> = Vec::new();
            if cfg!(target_os = "macos") {
                cc.arg("-dynamiclib");
                if let Some(soname) = &opts.shared_soname {
                    cc.arg(format!("-Wl,-install_name,{}", soname));
                }
                if opts.no_runtime {
                    cc.arg("-Wl,-undefined,dynamic_lookup");
                }
            } else {
                cc.arg("-shared");
                if !cfg!(windows) {
                    cc.arg("-fPIC");
                    if let Some(soname) = &opts.shared_soname {
                        cc.arg(format!("-Wl,-soname,{}", soname));
                    }
                }
            }
            if !cfg!(windows) {
                cc.arg("-fvisibility=hidden");
            }
            // Enforce D-19 shared-library symbol isolation: when `@ffi.export` symbols are
            // present, export ONLY those exact symbols and hide all internal `taut_*`/`kova_*` symbols.
            if !exported_c_symbols.is_empty() {
                let platform = SharedExportPlatform::host();
                let exp_path = unique_temp_path(&opts.module_name, platform.file_ext());
                if let Some((body, linker_args)) =
                    build_shared_export_spec(platform, &exported_c_symbols, &exp_path)
                {
                    fs::write(&exp_path, &body)
                        .map_err(|e| format!("failed to write Kova export spec: {e}"))?;
                    for arg in linker_args {
                        cc.arg(arg);
                    }
                    temp_files.push(exp_path);
                }
            }
            for (obj_p, _) in &compiled_objs {
                cc.arg(obj_p);
            }
            let mut shared_uses_pure_taut_pal = false;
            if !opts.no_runtime && uses_taut_rt {
                let (rt_objs, use_pure_taut_pal) = ensure_kova_taut_rt_bridge_objs()?;
                shared_uses_pure_taut_pal = use_pure_taut_pal;
                for robj in rt_objs {
                    cc.arg(robj);
                }
                if uses_http && !use_pure_taut_pal {
                    cc.arg(ensure_kova_taut_http_bridge_obj()?);
                }
            }
            for csrc in &meta_c_sources {
                cc.arg(csrc);
            }
            for lib in &meta_link_libs {
                cc.arg(format!("-l{}", lib));
            }
            if cfg!(target_os = "macos") {
                for fw in &meta_link_frameworks {
                    cc.arg("-framework").arg(fw);
                }
            }
            for csrc in &opts.extra_c_sources {
                cc.arg(csrc);
            }
            for dir in &opts.link_dirs {
                cc.arg(format!("-L{}", dir));
            }
            for lib in &opts.link_libs {
                cc.arg(format!("-l{}", lib));
            }
            if !opts.no_runtime && uses_taut_rt {
                if uses_http && !shared_uses_pure_taut_pal && !cfg!(windows) {
                    cc.arg("-lcurl");
                }
                if !cfg!(windows) {
                    cc.arg("-lpthread");
                    cc.arg("-lm");
                    if cfg!(target_os = "linux") {
                        cc.arg("-ldl");
                    }
                } else {
                    cc.args(["-lws2_32", "-lbcrypt"]);
                }
            }
            if cfg!(target_os = "macos") {
                cc.arg("-Wl,-dead_strip");
            } else if !cfg!(windows) {
                cc.arg("-Wl,--gc-sections");
            }
            let status = cc
                .arg("-o")
                .arg(out_path)
                .output()
                .map_err(|e| format!("failed to execute `{}` for shared lib: {e}", host_c_compiler()))?;
            link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
            #[cfg(target_os = "macos")]
            if opts.debug_info && status.status.success() {
                // Generate companion `.dSYM` bundle from temporary `.o` files BEFORE deleting them!
                let _ = Command::new("dsymutil").arg(out_path).output();
            }
            cleanup_compiled_objs(&compiled_objs);
            for tf in &temp_files {
                let _ = fs::remove_file(tf);
            }
            if !status.status.success() {
                return Err(format!(
                    "library packaging failed:\n{}",
                    String::from_utf8_lossy(&status.stderr)
                ));
            }
        }
    }

    if let Some(cp) = &fastbin_cache_path {
        let tmp_cp = unique_temp_path("kova_fb", "tmp");
        if fs::copy(out_path, &tmp_cp).is_ok() {
            let _ = fs::rename(&tmp_cp, cp);
            let _ = fs::remove_file(&tmp_cp);
            let _ = fs::write(cp.with_extension("units"), format!("{}\n", cache_total));
        }
    }

    let binary_bytes = fs::metadata(out_path).map(|m| m.len()).unwrap_or(0);
    Ok(KovaBuildArtifact {
        output_path: out_path.display().to_string(),
        target_name: target.display_name.to_string(),
        binary_bytes,
        kir_bytes,
        emitted_fns: emitted_fns_len,
        nsw_ops,
        ovf_ops,
        tailcalls,
        kir_emit_ms,
        tv_ms,
        tv_proved,
        tv_skipped,
        kova_compile_ms,
        link_ms,
        cache_hit: cache_hits == cache_total && (is_direct_output || cache_total > 1),
        cache_hits,
        cache_total,
    })
}

pub fn run_mir_with_kova(
    mir: &MirProgram,
    module_name: &str,
    checked_overflow: bool,
) -> Result<KovaRunResult, String> {
    run_mir_with_kova_with_meta(mir, module_name, checked_overflow, None)
}

pub fn run_mir_with_kova_with_meta(
    mir: &MirProgram,
    module_name: &str,
    checked_overflow: bool,
    meta: Option<KovaProgramMeta>,
) -> Result<KovaRunResult, String> {
    run_mir_with_kova_with_meta_and_args(mir, module_name, checked_overflow, meta, &[])
}

pub fn run_mir_with_kova_with_meta_and_args(
    mir: &MirProgram,
    module_name: &str,
    checked_overflow: bool,
    meta: Option<KovaProgramMeta>,
    program_args: &[String],
) -> Result<KovaRunResult, String> {
    let kova_bin = find_kova_binary().ok();
    let has_main = mir.functions.iter().any(|f| f.name == "main");
    if !has_main {
        return Err("`taut run --backend kova` requires a `main` function".to_string());
    }

    // First emit pure KIR to check whether we can take the ZERO-linker MAP_JIT fast path!
    let t_kir = Instant::now();
    let host_max_tc = if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        4
    } else if cfg!(target_arch = "x86_64") {
        6
    } else {
        8
    };
    let kir_pure = emit_kir_from_mir(
        mir,
        &KirEmitOptions {
            module_name: module_name.to_string(),
            checked_overflow,
            rename_main_for_c_entry: false,
            root_fns: Some(vec!["main".to_string()]),
            meta: meta.clone(),
            max_tailcall_args: host_max_tc,
            debug: false,
            target_is_x86_64: cfg!(target_arch = "x86_64"),
            no_runtime: false,
        },
    )?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;

    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && program_args.is_empty()
        && !kir_pure.uses_taut_rt
        && kir_pure.extern_fns.is_empty()
        && !kir_pure.has_rodata
        && !kir_pure.entry_returns_float
    {
        let wire_path = match encode_kir_text_to_kbc(&kir_pure.kir_text) {
            Ok(b) => {
                let p = unique_temp_path(module_name, "kbc");
                fs::write(&p, &b).map_err(|e| format!("failed to write temp KBC: {e}"))?;
                p
            }
            Err(_) => {
                let p = unique_temp_path(module_name, "kir");
                fs::write(&p, &kir_pure.kir_text)
                    .map_err(|e| format!("failed to write temp KIR: {e}"))?;
                p
            }
        };
        let t_exec = Instant::now();
        if let Some(res) = try_jit_eval_0_in_process(kova_bin.as_deref(), &wire_path, "main") {
            let kova_exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
            let _ = fs::remove_file(&wire_path);
            let val = res?;
            let formatted = if kir_pure.entry_returns_unit {
                "main() => 0\n".to_string()
            } else {
                format!("main() => {}\n", val)
            };
            return Ok(KovaRunResult {
                exit_code: 0,
                stdout: formatted,
                used_map_jit: true,
                kir_emit_ms,
                kova_exec_ms,
            });
        }
        if let Some(bin) = &kova_bin {
            let out = Command::new(bin)
                .args(["jit", wire_path.to_str().unwrap(), "main"])
                .output()
                .map_err(|e| format!("failed to invoke `{}`: {e}", bin.display()))?;
            let kova_exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
            let _ = fs::remove_file(&wire_path);
            if !out.status.success() {
                return Err(format!(
                    "`kova jit` failed:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            let raw_stdout = String::from_utf8_lossy(&out.stdout).to_string();
            let val_str = raw_stdout
                .split("-> (")
                .nth(1)
                .and_then(|s| s.split(')').next())
                .map(|s| s.trim().to_string())
                .unwrap_or_else(|| "0".to_string());
            let formatted = if kir_pure.entry_returns_unit {
                "main() => 0\n".to_string()
            } else {
                format!("main() => {}\n", val_str)
            };
            return Ok(KovaRunResult {
                exit_code: 0,
                stdout: formatted,
                used_map_jit: true,
                kir_emit_ms,
                kova_exec_ms,
            });
        }
        let _ = fs::remove_file(&wire_path);
    }

    // Fallback when external print calls are present or non-Apple-Silicon host: compile + link + run!
    let tmp_bin = unique_temp_path(module_name, "bin");
    let build_opts = KovaBuildOptions {
        module_name: module_name.to_string(),
        opt_level: "O2".to_string(),
        checked_overflow,
        output_kind: KovaOutputKind::Executable,
        print_return_value: true,
        force_run_stats_main: true,
        meta,
        ..Default::default()
    };
    let art = compile_mir_with_kova(mir, &tmp_bin, &build_opts)?;
    let t_run = Instant::now();
    let run_out = Command::new(&tmp_bin)
        .args(program_args)
        .output()
        .map_err(|e| format!("failed to execute Kova binary: {e}"))?;
    let run_ms = t_run.elapsed().as_secs_f64() * 1000.0;
    let _ = fs::remove_file(&tmp_bin);
    Ok(KovaRunResult {
        exit_code: run_out.status.code().unwrap_or(1),
        stdout: String::from_utf8_lossy(&run_out.stdout).to_string(),
        used_map_jit: false,
        kir_emit_ms: art.kir_emit_ms,
        kova_exec_ms: art.kova_compile_ms + art.link_ms + run_ms,
    })
}

/// Outcome of attempting per-package split KIR compilation.
pub(crate) enum SplitCompileOutcome {
    Compiled {
        objs: Vec<(PathBuf, bool)>,
        hits: usize,
        total: usize,
    },
    /// Monolithic KIR text returned untouched when fewer than 2 split units exist.
    FallbackSingle(String),
}

/// Streams a multi-package KIR module into per-package split units, resolves content-addressed
/// `.o` cache hits, drops the monolithic `kir_text` BEFORE compiling any missing unit, and
/// schedules compilation with memory-aware bounded concurrency (`TAUT_KOVA_JOBS`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_split_kir_units_to_objs(
    kir_text: String,
    module_name: &str,
    kir_fn_to_pkg: &BTreeMap<String, u32>,
    pkg_buckets: &BTreeMap<u32, String>,
    inline_leaf_max_insts: usize,
    kova_bin: Option<&Path>,
    target: &KovaTarget,
    opt_level: &str,
    debug_info: bool,
    build_cache_dir: Option<&Path>,
    no_cache: bool,
    kova_fp: &str,
    sanitize_env: &str,
) -> Result<SplitCompileOutcome, String> {
    struct PendingSplitJob {
        idx: usize,
        bucket: String,
        kir_bytes: usize,
        kbc_bytes: Option<Vec<u8>>,
        wire_path: Option<PathBuf>,
        remove_wire: bool,
        tmp_obj_path: PathBuf,
        cache_path: Option<PathBuf>,
    }
    let has_static_libkova = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && check_static_libkova_abi().is_some_and(|r| r.is_ok());
    let has_inproc_libkova = has_static_libkova || find_libkova_path(kova_bin).is_some();
    let force_subproc = env::var("TAUT_KOVA_SUBPROC").ok().as_deref() == Some("1");
    let use_isolated_subproc = force_subproc || (!has_inproc_libkova && kova_bin.is_some());
    let use_inproc_kbc_mem = !use_isolated_subproc
        && has_inproc_libkova
        && !debug_info
        && can_use_kbc_mem_in_process(kova_bin);

    let pkg_cache_dir = if no_cache {
        None
    } else {
        build_cache_dir.map(|d| {
            let sub = d.join("kova_pkg_v1");
            let _ = fs::create_dir_all(&sub);
            sub
        })
    };
    let opt_tag = opt_level.trim().trim_start_matches('-').to_ascii_lowercase();
    let mut obj_slots: Vec<Option<(PathBuf, bool)>> = Vec::new();
    let mut pending_jobs: Vec<PendingSplitJob> = Vec::new();
    let mut cache_hits = 0usize;

    let streamed_total = for_each_split_kir_unit(
        &kir_text,
        module_name,
        kir_fn_to_pkg,
        pkg_buckets,
        inline_leaf_max_insts,
        |idx, total, unit| {
            if obj_slots.len() < total {
                obj_slots.resize(total, None);
            }
            let unit_cache_path = pkg_cache_dir.as_ref().map(|pcd| {
                let mut h = Sha256::new();
                h.update(b"kova-pkg-obj-v1\0");
                h.update(kova_fp.as_bytes());
                h.update(b"\0");
                h.update(sanitize_env.as_bytes());
                h.update(b"\0");
                h.update(target.kova_name.as_bytes());
                h.update(b"\0");
                h.update(opt_level.as_bytes());
                h.update([debug_info as u8]);
                h.update(unit.kir_text.as_bytes());
                let digest = h.finalize();
                let hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
                pcd.join(format!(
                    "pkg_{}_{}__{}.{}",
                    unit.bucket, opt_tag, hex, target.obj_ext
                ))
            });

            if let Some(cp) = &unit_cache_path
                && cp.is_file()
            {
                taut_syntax::cache::touch_if_stale(cp);
                obj_slots[idx] = Some((cp.clone(), false));
                cache_hits += 1;
                drop(unit);
                return Ok(());
            }

            let unit_tag = unit.unit_tag;
            let kir_len = unit.kir_text.len();
            let (kbc_bytes, wire_path, remove_wire) = if use_inproc_kbc_mem {
                match encode_kir_text_to_kbc(&unit.kir_text) {
                    Ok(kbc) => {
                        drop(unit.kir_text);
                        (Some(kbc), None, false)
                    }
                    Err(_) => {
                        let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
                        (None, Some(wp), rm)
                    }
                }
            } else {
                let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
                (None, Some(wp), rm)
            };
            let tmp_obj_path = if let Some(pcd) = &pkg_cache_dir {
                pcd.join(format!(
                    "tmp_{}_{}_{}.{}",
                    unit_tag,
                    std::process::id(),
                    idx,
                    target.obj_ext
                ))
            } else {
                unique_temp_path(&unit_tag, target.obj_ext)
            };
            pending_jobs.push(PendingSplitJob {
                idx,
                bucket: unit.bucket,
                kir_bytes: kir_len,
                kbc_bytes,
                wire_path,
                remove_wire,
                tmp_obj_path,
                cache_path: unit_cache_path,
            });
            Ok(())
        },
    )?;

    let Some(total_units) = streamed_total else {
        return Ok(SplitCompileOutcome::FallbackSingle(kir_text));
    };
    drop(kir_text);

    let compile_one_job = |mut job: PendingSplitJob| -> Result<(usize, PathBuf, bool), String> {
        let res: Result<(), String> = if use_isolated_subproc {
            let bin_ref = kova_bin
                .ok_or_else(|| "Kova CLI binary unavailable for subprocess build".to_string())?;
            let wp = job
                .wire_path
                .as_deref()
                .ok_or_else(|| format!("split unit `{}` missing wire file", job.bucket))?;
            let mut cmd = Command::new(bin_ref);
            cmd.arg("compile")
                .arg(wp)
                .arg(target.kova_name)
                .arg(&job.tmp_obj_path);
            if let Some(fl) = kova_opt_flag(opt_level) {
                cmd.arg(fl);
            }
            let out = cmd.output();
            if job.remove_wire {
                let _ = fs::remove_file(wp);
            }
            match out {
                Ok(o) if o.status.success() => Ok(()),
                Ok(o) => Err(format!(
                    "`kova compile` exit {:?}:\n{}\n{}",
                    o.status.code(),
                    String::from_utf8_lossy(&o.stdout),
                    String::from_utf8_lossy(&o.stderr)
                )),
                Err(e) => Err(format!("failed to execute `{}`: {e}", bin_ref.display())),
            }
        } else if let Some(kbc) = job.kbc_bytes.take() {
            let mem_res = try_compile_kbc_mem_in_process(
                kova_bin,
                &kbc,
                target.kova_name,
                opt_level,
                debug_info,
                None,
            );
            match mem_res {
                Some(Ok(obj_bytes)) => {
                    drop(kbc);
                    let wr = fs::write(&job.tmp_obj_path, &obj_bytes).map_err(|e| {
                        format!(
                            "failed to write in-memory Kova output `{}`: {e}",
                            job.tmp_obj_path.display()
                        )
                    });
                    drop(obj_bytes);
                    wr
                }
                Some(Err(err)) => {
                    drop(kbc);
                    Err(err)
                }
                None => {
                    let wp = unique_temp_path(&job.bucket, "kbc");
                    fs::write(&wp, &kbc).map_err(|e| format!("failed to write temp KBC: {e}"))?;
                    drop(kbc);
                    let r = invoke_kova_compile_wire(
                        kova_bin,
                        &wp,
                        target,
                        opt_level,
                        debug_info,
                        None,
                        false,
                        false,
                        &job.tmp_obj_path,
                    );
                    let _ = fs::remove_file(&wp);
                    r
                }
            }
        } else {
            let wp = job
                .wire_path
                .as_deref()
                .ok_or_else(|| format!("split unit `{}` missing wire file", job.bucket))?;
            let r = invoke_kova_compile_wire(
                kova_bin,
                wp,
                target,
                opt_level,
                debug_info,
                None,
                false,
                false,
                &job.tmp_obj_path,
            );
            if job.remove_wire {
                let _ = fs::remove_file(wp);
            }
            r
        };

        if let Err(err) = res {
            let _ = fs::remove_file(&job.tmp_obj_path);
            return Err(format!("split unit `{}` failed: {}", job.bucket, err));
        }
        if let Some(cp) = job.cache_path {
            if fs::rename(&job.tmp_obj_path, &cp).is_ok() {
                Ok((job.idx, cp, false))
            } else if fs::copy(&job.tmp_obj_path, &cp).is_ok() {
                let _ = fs::remove_file(&job.tmp_obj_path);
                Ok((job.idx, cp, false))
            } else {
                Ok((job.idx, job.tmp_obj_path, true))
            }
        } else {
            Ok((job.idx, job.tmp_obj_path, true))
        }
    };

    let mut giant_jobs: Vec<PendingSplitJob> = Vec::new();
    let mut normal_jobs: Vec<PendingSplitJob> = Vec::new();
    for job in pending_jobs {
        let kbc_len = job.kbc_bytes.as_ref().map_or(0, Vec::len);
        if is_giant_kova_split_unit(job.kir_bytes, kbc_len) {
            giant_jobs.push(job);
        } else {
            normal_jobs.push(job);
        }
    }

    let mut first_err: Option<String> = None;
    for job in giant_jobs {
        match compile_one_job(job) {
            Ok((idx, p, is_tmp)) => obj_slots[idx] = Some((p, is_tmp)),
            Err(e) => {
                first_err = Some(e);
                break;
            }
        }
    }

    if first_err.is_none() && !normal_jobs.is_empty() {
        let max_workers = resolve_kova_split_workers(
            has_static_libkova,
            use_isolated_subproc,
            normal_jobs.len(),
        );
        if max_workers <= 1 {
            for job in normal_jobs {
                match compile_one_job(job) {
                    Ok((idx, p, is_tmp)) => obj_slots[idx] = Some((p, is_tmp)),
                    Err(e) => {
                        first_err = Some(e);
                        break;
                    }
                }
            }
        } else {
            let queue = std::sync::Mutex::new(normal_jobs);
            let results: std::sync::Mutex<Vec<Result<(usize, PathBuf, bool), String>>> =
                std::sync::Mutex::new(Vec::new());
            std::thread::scope(|s| {
                let q_ref = &queue;
                let res_ref = &results;
                let compile_ref = &compile_one_job;
                for _ in 0..max_workers {
                    s.spawn(move || loop {
                        let next = q_ref.lock().unwrap_or_else(|e| e.into_inner()).pop();
                        let Some(job) = next else {
                            break;
                        };
                        let item = compile_ref(job);
                        res_ref.lock().unwrap_or_else(|e| e.into_inner()).push(item);
                    });
                }
            });
            for item in results.into_inner().unwrap_or_else(|e| e.into_inner()) {
                match item {
                    Ok((idx, p, is_tmp)) => obj_slots[idx] = Some((p, is_tmp)),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    }
                }
            }
        }
    }

    if let Some(err) = first_err {
        for slot in obj_slots.into_iter().flatten() {
            if slot.1 {
                let _ = fs::remove_file(&slot.0);
            }
        }
        return Err(err);
    }

    let objs: Vec<(PathBuf, bool)> = obj_slots.into_iter().flatten().collect();
    Ok(SplitCompileOutcome::Compiled {
        objs,
        hits: cache_hits,
        total: total_units,
    })
}

/// Threshold above which a Kova split unit is scheduled sequentially so two giant compiler
/// heaps never overlap in peak RSS (`1 MiB` KIR text or `256 KiB` encoded KBC).
pub(crate) const GIANT_KOVA_SPLIT_KIR_BYTES: usize = 1_048_576;
pub(crate) const GIANT_KOVA_SPLIT_KBC_BYTES: usize = 262_144;

pub(crate) fn is_giant_kova_split_unit(kir_bytes: usize, kbc_bytes: usize) -> bool {
    kir_bytes >= GIANT_KOVA_SPLIT_KIR_BYTES || kbc_bytes >= GIANT_KOVA_SPLIT_KBC_BYTES
}

pub(crate) fn resolve_kova_split_workers_with_override(
    has_static_libkova: bool,
    use_isolated_subproc: bool,
    num_jobs: usize,
    env_override: Option<usize>,
    available_cpus: usize,
) -> usize {
    if num_jobs <= 1 {
        return num_jobs.max(1);
    }
    // Dynamic `dlopen` `libkova.{dylib,so}` may have been built single-threaded; serialize it.
    if !use_isolated_subproc && !has_static_libkova {
        return 1;
    }
    // Static in-process `libkova` shares one process allocator & atomic RC bus, so sequential
    // compilation is BOTH lower peak RSS and slightly faster by default; isolated subprocesses
    // default to `min(cpus, 2)`. Both respect explicit `TAUT_KOVA_JOBS=N`.
    let default_workers = if use_isolated_subproc {
        available_cpus.clamp(1, 2)
    } else {
        1
    };
    let desired = env_override.filter(|&n| n >= 1).unwrap_or(default_workers);
    desired.min(num_jobs).max(1)
}

fn resolve_kova_split_workers(
    has_static_libkova: bool,
    use_isolated_subproc: bool,
    num_jobs: usize,
) -> usize {
    let env_override = env::var("TAUT_KOVA_JOBS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n >= 1);
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2);
    resolve_kova_split_workers_with_override(
        has_static_libkova,
        use_isolated_subproc,
        num_jobs,
        env_override,
        cpus,
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SharedExportPlatform {
    MacOs,
    UnixElf,
    WindowsMsvc,
}

impl SharedExportPlatform {
    pub(crate) fn host() -> Self {
        if cfg!(target_os = "macos") {
            Self::MacOs
        } else if cfg!(windows) {
            Self::WindowsMsvc
        } else {
            Self::UnixElf
        }
    }

    pub(crate) fn file_ext(self) -> &'static str {
        match self {
            Self::MacOs => "exports.txt",
            Self::UnixElf => "exports.ver",
            Self::WindowsMsvc => "exports.def",
        }
    }
}

/// Build the linker export-control file body and driver arguments for shared-library
/// `@ffi.export` symbol isolation (D-19) across macOS, Unix ELF, and Windows PE-COFF.
pub(crate) fn build_shared_export_spec(
    platform: SharedExportPlatform,
    exported_c_symbols: &[String],
    export_file_path: &Path,
) -> Option<(String, Vec<String>)> {
    if exported_c_symbols.is_empty() {
        return None;
    }
    match platform {
        SharedExportPlatform::MacOs => {
            let mut body = String::new();
            for sym in exported_c_symbols {
                body.push('_');
                body.push_str(sym);
                body.push('\n');
            }
            Some((
                body,
                vec![format!(
                    "-Wl,-exported_symbols_list,{}",
                    export_file_path.display()
                )],
            ))
        }
        SharedExportPlatform::UnixElf => {
            let mut body = String::from("{\n  global:\n");
            for sym in exported_c_symbols {
                body.push_str("    ");
                body.push_str(sym);
                body.push_str(";\n");
            }
            body.push_str("  local:\n    *;\n};\n");
            Some((
                body,
                vec![format!(
                    "-Wl,--version-script,{}",
                    export_file_path.display()
                )],
            ))
        }
        SharedExportPlatform::WindowsMsvc => {
            // Headerless `.def` (omits `LIBRARY` to avoid MSVC LNK4070 when linking
            // non-`.dll` extensions such as Python `.pyd`), forwarded via `-Xlinker`
            // so paths with commas/spaces pass verbatim to `link.exe` / `lld-link`
            // and arbitrary symbol counts avoid Win32 command-line length limits.
            let mut body = String::from("EXPORTS\n");
            for sym in exported_c_symbols {
                body.push_str("    ");
                body.push_str(sym);
                body.push('\n');
            }
            Some((
                body,
                vec![
                    "-Xlinker".to_string(),
                    format!("/DEF:{}", export_file_path.display()),
                ],
            ))
        }
    }
}

#[cfg(test)]
mod split_schedule_tests {
    use super::*;

    #[test]
    fn shared_export_spec_covers_macos_unix_and_windows_pe_coff() {
        let syms = vec!["PyInit_fast_buf".to_string(), "taut_add".to_string()];

        assert!(
            build_shared_export_spec(SharedExportPlatform::WindowsMsvc, &[], Path::new("empty.def"))
                .is_none()
        );
        assert!(
            build_shared_export_spec(SharedExportPlatform::MacOs, &[], Path::new("empty.txt"))
                .is_none()
        );
        assert!(
            build_shared_export_spec(SharedExportPlatform::UnixElf, &[], Path::new("empty.ver"))
                .is_none()
        );

        let mac_path = Path::new("/tmp/mod.exports.txt");
        let (mac_body, mac_args) =
            build_shared_export_spec(SharedExportPlatform::MacOs, &syms, mac_path)
                .expect("macos spec");
        assert_eq!(SharedExportPlatform::MacOs.file_ext(), "exports.txt");
        assert_eq!(mac_body, "_PyInit_fast_buf\n_taut_add\n");
        assert_eq!(mac_args, vec!["-Wl,-exported_symbols_list,/tmp/mod.exports.txt"]);

        let elf_path = Path::new("/tmp/mod.exports.ver");
        let (elf_body, elf_args) =
            build_shared_export_spec(SharedExportPlatform::UnixElf, &syms, elf_path)
                .expect("unix elf spec");
        assert_eq!(SharedExportPlatform::UnixElf.file_ext(), "exports.ver");
        assert_eq!(
            elf_body,
            "{\n  global:\n    PyInit_fast_buf;\n    taut_add;\n  local:\n    *;\n};\n"
        );
        assert_eq!(elf_args, vec!["-Wl,--version-script,/tmp/mod.exports.ver"]);

        let win_path = Path::new(r"C:\Users\runner, admin\AppData\Local\Temp\fast_buf.exports.def");
        let (win_body, win_args) =
            build_shared_export_spec(SharedExportPlatform::WindowsMsvc, &syms, win_path)
                .expect("windows pe-coff spec");
        assert_eq!(SharedExportPlatform::WindowsMsvc.file_ext(), "exports.def");
        assert!(!win_body.contains("LIBRARY"));
        assert_eq!(win_body, "EXPORTS\n    PyInit_fast_buf\n    taut_add\n");
        assert_eq!(
            win_args,
            vec![
                "-Xlinker",
                r"/DEF:C:\Users\runner, admin\AppData\Local\Temp\fast_buf.exports.def",
            ]
        );
    }

    #[cfg(windows)]
    #[test]
    fn windows_shared_pyd_exports_def_symbols_with_clang() {
        use std::ffi::CString;

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn LoadLibraryA(lp_lib_file_name: *const std::ffi::c_char) -> *mut std::ffi::c_void;
            fn GetProcAddress(
                h_module: *mut std::ffi::c_void,
                lp_proc_name: *const std::ffi::c_char,
            ) -> *const std::ffi::c_void;
            fn FreeLibrary(h_module: *mut std::ffi::c_void) -> i32;
        }

        let c_path = unique_temp_path("win_export_test", "c");
        let obj_path = unique_temp_path("win_export_test", "obj");
        let def_path = unique_temp_path("win_export_test", SharedExportPlatform::WindowsMsvc.file_ext());
        let pyd_path = unique_temp_path("win_export_test", "pyd");

        // No `__declspec(dllexport)` — mirrors PE-COFF `.obj` emitted by Kova KIR.
        let c_src = "long long PyInit_fast_buf(void) { return 42; }\n\
                     long long internal_hidden_fn(void) { return 7; }\n";
        fs::write(&c_path, c_src).expect("write test C file");

        let comp = Command::new(host_c_compiler())
            .args(["-c", "-O2"])
            .arg(&c_path)
            .arg("-o")
            .arg(&obj_path)
            .output()
            .expect("compile test C object with clang");
        assert!(
            comp.status.success(),
            "clang -c failed: {}",
            String::from_utf8_lossy(&comp.stderr)
        );

        let syms = vec!["PyInit_fast_buf".to_string()];
        let (def_body, linker_args) =
            build_shared_export_spec(SharedExportPlatform::WindowsMsvc, &syms, &def_path)
                .expect("windows def spec");
        fs::write(&def_path, &def_body).expect("write .def file");

        let mut link_cmd = Command::new(host_c_compiler());
        link_cmd.arg("-shared");
        for arg in &linker_args {
            link_cmd.arg(arg);
        }
        let link = link_cmd
            .arg(&obj_path)
            .arg("-o")
            .arg(&pyd_path)
            .output()
            .expect("link test .pyd with clang");
        assert!(
            link.status.success(),
            "clang -shared failed: {}",
            String::from_utf8_lossy(&link.stderr)
        );

        let pyd_cstr = CString::new(pyd_path.to_str().expect("utf8 pyd path")).expect("cstr");
        let exp_name = CString::new("PyInit_fast_buf").expect("cstr");
        let hid_name = CString::new("internal_hidden_fn").expect("cstr");

        unsafe {
            let hmod = LoadLibraryA(pyd_cstr.as_ptr());
            assert!(!hmod.is_null(), "LoadLibraryA failed for {}", pyd_path.display());
            let exp_ptr = GetProcAddress(hmod, exp_name.as_ptr());
            assert!(
                !exp_ptr.is_null(),
                "GetProcAddress failed to find exported symbol PyInit_fast_buf"
            );
            let f: extern "C" fn() -> i64 =
                std::mem::transmute::<*const std::ffi::c_void, extern "C" fn() -> i64>(exp_ptr);
            assert_eq!(f(), 42);
            let hid_ptr = GetProcAddress(hmod, hid_name.as_ptr());
            assert!(
                hid_ptr.is_null(),
                "internal_hidden_fn must remain hidden from PE-COFF export table"
            );
            assert_ne!(FreeLibrary(hmod), 0);
        }

        let _ = fs::remove_file(&c_path);
        let _ = fs::remove_file(&obj_path);
        let _ = fs::remove_file(&def_path);
        let _ = fs::remove_file(&pyd_path);
        let _ = fs::remove_file(pyd_path.with_extension("lib"));
        let _ = fs::remove_file(pyd_path.with_extension("exp"));
    }

    #[test]
    fn giant_unit_threshold_and_worker_bounds() {
        assert!(!is_giant_kova_split_unit(100_000, 20_000));
        assert!(is_giant_kova_split_unit(GIANT_KOVA_SPLIT_KIR_BYTES, 10_000));
        assert!(is_giant_kova_split_unit(500_000, GIANT_KOVA_SPLIT_KBC_BYTES));

        // Default static libkova runs sequentially (`1` worker) for minimal peak RSS & zero
        // allocator contention; subprocess mode defaults to `2` workers on multi-core hosts.
        assert_eq!(resolve_kova_split_workers_with_override(true, false, 30, None, 16), 1);
        assert_eq!(resolve_kova_split_workers_with_override(false, true, 30, None, 16), 2);
        // Explicit `TAUT_KOVA_JOBS` override is respected for static libkova and subprocesses.
        assert_eq!(resolve_kova_split_workers_with_override(true, false, 30, Some(4), 16), 4);
        assert_eq!(resolve_kova_split_workers_with_override(false, true, 30, Some(3), 16), 3);
        // Dynamic `dlopen` `libkova` is always serialized for thread safety.
        assert_eq!(resolve_kova_split_workers_with_override(false, false, 30, Some(4), 16), 1);
        assert_eq!(resolve_kova_split_workers_with_override(true, false, 1, Some(4), 16), 1);
    }
}


