//! Kova CLI Toolchain Driver: locates `kova`, invokes `kova compile` / `kova jit`,
//! and links tiny C11 host entry/print shims when producing standalone host executables.

use super::ffi_bridge::{
    try_build_exe_from_file_in_process, try_compile_file_ex_in_process, try_jit_eval_0_in_process,
};
use super::kbc::encode_kir_text_to_kbc;
use super::lower::{KirEmitOptions, emit_kir_from_mir};
use super::prep::{KovaProgramMeta, current_target_os_tag, extract_program_meta, preprocess_program_for_kova};
use sha2::{Digest, Sha256};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use taut_mir::MirProgram;
use taut_syntax::Program;
use taut_verify::CheckReport;

/// Lower a verified Taut AST `Program` through interface/for-loop/print desugaring + Kova
/// post-verification AST preprocessing (`unsafe`, H10 FFI scopes, closures) into SSA MIR
/// plus per-record / `extern "C"` / `@ffi.c_src` metadata ready for Kova KIR emission.
pub fn prepare_ssa_mir_and_meta_for_kova(
    prog: &Program,
    report: &CheckReport,
    target_spec: Option<&str>,
) -> Result<(MirProgram, KovaProgramMeta), String> {
    let target_os = current_target_os_tag(target_spec);
    let gpu_analysis = report.mir.gpu_analysis();
    let mut prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        prog,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
        |p| taut_gpu::gpu_shader::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    preprocess_program_for_kova(
        &mut prepared.program,
        &prepared.vtables,
        &prepared.dyn_interfaces,
    );
    let meta = extract_program_meta(&prepared.program, target_os);
    let mir = taut_mir::lower_program_to_ssa_mir(
        &prepared.program,
        &report.mir.to_mir_hints(),
    );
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
}

impl Default for KovaBuildOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            opt_level: "O2".to_string(),
            checked_overflow: true,
            debug_info: false,
            output_kind: KovaOutputKind::Executable,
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
        }
    }
}

fn host_c_compiler() -> &'static str {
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
        "x86_64" | "x86_64-linux" | "linux-x86_64" | "linux-x64" | "x86_64-unknown-linux-gnu" => {
            Ok(KovaTarget {
                kova_name: "x86_64-linux",
                display_name: "x86_64-linux (ELF64)",
                obj_ext: "o",
                is_wasm: false,
                supports_direct_exe: true,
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
            "unsupported `--backend kova` target `{}` (supported: aarch64, aarch64-linux, x86_64-linux, x86_64-windows, riscv32, riscv64, xtensa, wasm32)",
            other
        )),
    }
}

fn kova_opt_flag(opt_level: &str) -> Option<&'static str> {
    match opt_level.trim() {
        "O0" | "-O0" => None,
        "O3" | "-O3" => Some("-O3"),
        "Oz" | "-Oz" | "Os" | "-Os" => Some("-Oz"),
        _ => Some("-O2"),
    }
}

fn kova_bin_fingerprint(kova_bin: Option<&Path>) -> String {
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

fn unique_temp_path(stem: &str, ext: &str) -> PathBuf {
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

pub fn compile_mir_with_kova(
    mir: &MirProgram,
    out_path: &Path,
    opts: &KovaBuildOptions,
) -> Result<KovaBuildArtifact, String> {
    let kova_bin = find_kova_binary().ok();
    let target = map_target_to_kova(opts.target_spec.as_deref(), out_path)?;
    let wants_exec = opts.output_kind == KovaOutputKind::Executable && !target.is_wasm;
    let wants_static = opts.output_kind == KovaOutputKind::StaticLib;
    let wants_shared = opts.output_kind == KovaOutputKind::SharedLib;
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

    let emit_opts = KirEmitOptions {
        module_name: opts.module_name.clone(),
        checked_overflow: opts.checked_overflow,
        rename_main_for_c_entry: wants_exec && has_main,
        root_fns: if wants_exec && has_main {
            Some(vec!["main".to_string()])
        } else {
            None
        },
        meta: opts.meta.clone(),
    };

    let t_kir = Instant::now();
    let kir = emit_kir_from_mir(mir, &emit_opts)?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;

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

    let no_cache = env::var("TAUT_NO_CACHE").as_deref() == Ok("1");
    let sanitize_env = env::var("TAUT_SANITIZE").unwrap_or_default();
    let kova_fp = kova_bin_fingerprint(kova_bin.as_deref());

    // Shared whole-build fastbin cache (`<build_cache_dir>/fastbin_v1_kova_<bucket>__<sha256>.out`)
    let fastbin_cache_path: Option<PathBuf> = if no_cache {
        None
    } else {
        opts.build_cache_dir.as_ref().and_then(|cdir| {
            let mut h = Sha256::new();
            h.update(b"kova-fastbin-v5\0");
            h.update(kova_fp.as_bytes());
            h.update(b"\0");
            h.update(sanitize_env.as_bytes());
            h.update(b"\0");
            h.update(target.kova_name.as_bytes());
            h.update(b"\0");
            h.update(opts.opt_level.as_bytes());
            h.update([
                opts.debug_info as u8,
                opts.print_return_value as u8,
                opts.force_run_stats_main as u8,
                opts.output_kind as u8,
            ]);
            h.update(kir.kir_text.as_bytes());
            if let Some(meta) = &opts.meta {
                for p in &meta.c_sources {
                    h.update(p.to_string_lossy().as_bytes());
                    if let Ok(b) = fs::read(p) {
                        h.update(&b);
                    }
                }
                for l in &meta.link_libs {
                    h.update(l.as_bytes());
                }
                for f in &meta.link_frameworks {
                    h.update(f.as_bytes());
                }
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
    let mut tv_ms = 0.0f64;
    let mut tv_proved = 0usize;
    let mut tv_skipped = 0usize;
    if opts.validate_lowering {
        let t_tv = Instant::now();
        let tv = crate::translation_validation::validate_mir_to_kir(mir, &kir.kir_text)?;
        tv_ms = t_tv.elapsed().as_secs_f64() * 1000.0;
        tv_proved = tv.proved;
        tv_skipped = tv.skipped;
        if !tv.ok {
            let mut details = String::new();
            for fr in &tv.functions {
                if let crate::translation_validation::KirTvStatus::Mismatch { counterexample } =
                    &fr.status
                {
                    details.push_str(&format!(
                        "\n  - `{}` (@{}): counterexample: {}",
                        fr.fn_name, fr.kir_symbol, counterexample
                    ));
                }
            }
            return Err(format!(
                "FAIL-CLOSED: MIR -> Kova KIR translation validation failed ({} mismatch(es)):{}",
                tv.failed, details
            ));
        }
    }

    if let Some(cp) = &fastbin_cache_path {
        if cp.is_file() && fs::copy(cp, out_path).is_ok() {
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
                kir_bytes: kir.kir_text.len(),
                emitted_fns: kir.emitted_fns.len(),
                nsw_ops: kir.nsw_ops,
                ovf_ops: kir.ovf_ops,
                tailcalls: kir.tailcalls,
                kir_emit_ms,
                tv_ms,
                tv_proved,
                tv_skipped,
                kova_compile_ms: 0.0,
                link_ms: 0.0,
                cache_hit: true,
            });
        }
    }

    // Prefer compact binary `.kbc` v1 wire channel (~42% smaller, zero text lexing inside Kova!),
    // with seamless fallback to text `.kir` only if binary encoding is rejected.
    let (wire_path, wire_bytes, remove_wire) = match encode_kir_text_to_kbc(&kir.kir_text) {
        Ok(kbc_bytes) => {
            let p = unique_temp_path(&opts.module_name, "kbc");
            let n = kbc_bytes.len();
            fs::write(&p, &kbc_bytes).map_err(|e| format!("failed to write temp KBC: {e}"))?;
            (p, n, true)
        }
        Err(_) => {
            if let Some(p) = &opts.emit_kir_path {
                (p.clone(), kir.kir_text.len(), false)
            } else {
                let p = unique_temp_path(&opts.module_name, "kir");
                fs::write(&p, &kir.kir_text)
                    .map_err(|e| format!("failed to write temp KIR: {e}"))?;
                (p, kir.kir_text.len(), true)
            }
        }
    };
    let _ = wire_bytes;

    let has_c_sources = !opts.extra_c_sources.is_empty()
        || !opts.link_libs.is_empty()
        || opts
            .meta
            .as_ref()
            .is_some_and(|m| !m.c_sources.is_empty() || !m.link_libs.is_empty());
    let has_non_kova_extern = kir.extern_fns.iter().any(|s| !s.starts_with("kova_rt_"));
    let needs_rt_link = wants_exec && (kir.uses_taut_rt || has_c_sources || has_non_kova_extern);
    let direct_exe = wants_exec && !needs_rt_link;

    // Content-addressed per-module `.o` cache (`obj_v1_kova_<bucket>__<sha256>.<ext>`) so
    // incremental relinks and `--lib obj` rebuilds skip Kova codegen in 0 ms on unchanged KIR!
    let obj_cache_path: Option<PathBuf> = if no_cache || direct_exe {
        None
    } else {
        opts.build_cache_dir.as_ref().map(|cdir| {
            let mut h = Sha256::new();
            h.update(b"kova-obj-v3\0");
            h.update(kova_fp.as_bytes());
            h.update(b"\0");
            h.update(sanitize_env.as_bytes());
            h.update(b"\0");
            h.update(target.kova_name.as_bytes());
            h.update(b"\0");
            h.update(opts.opt_level.as_bytes());
            h.update([opts.debug_info as u8]);
            h.update(kir.kir_text.as_bytes());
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

    // Tier A (`!uses_taut_rt`): Zero-cc / Zero-ld direct executable emission via `libkova` or `kova exe`!
    // Tier B (`uses_taut_rt`):  Emit native `.o` via `libkova` or `kova compile` + link Perceus `taut_rt` bridge!
    let t_kova = Instant::now();
    let tmp_obj = if wants_static || wants_shared || needs_rt_link {
        Some(unique_temp_path(&opts.module_name, target.obj_ext))
    } else {
        None
    };
    let compile_dest = tmp_obj.as_deref().unwrap_or(out_path);
    let kmir_cache_dir = opts.build_cache_dir.as_ref().map(|d| d.join("kova_kmir"));

    let obj_cache_hit = obj_cache_path
        .as_ref()
        .is_some_and(|cp| cp.is_file() && fs::copy(cp, compile_dest).is_ok());

    // `libkova` v1.3.1+ supports all opt levels in-process (`0`=-O0, `2`=-O2, `3`=-Oz, `4`=-O3),
    // giving zero-subprocess builds even at `-O3`!
    let kova_compile_res: Result<(), String> = if obj_cache_hit {
        Ok(())
    } else {
        let in_process_res = if direct_exe {
            try_build_exe_from_file_in_process(
                kova_bin.as_deref(),
                &wire_path,
                target.kova_name,
                &opts.opt_level,
                "taut_main",
                opts.print_return_value,
                out_path,
            )
        } else {
            try_compile_file_ex_in_process(
                kova_bin.as_deref(),
                &wire_path,
                target.kova_name,
                &opts.opt_level,
                opts.debug_info,
                kmir_cache_dir.as_deref(),
                compile_dest,
            )
        };

        match in_process_res {
            Some(Ok(_written_bytes)) => Ok(()),
            Some(Err(ffi_err)) => {
                // If `libkova` rejected an unsupported mode or failed, surface error cleanly unless CLI fallback helps
                if let Some(bin) = &kova_bin {
                    let mut kova_cmd = Command::new(bin);
                    if direct_exe {
                        kova_cmd
                            .arg("exe")
                            .arg(&wire_path)
                            .arg(target.kova_name)
                            .arg(out_path);
                        if let Some(flag) = kova_opt_flag(&opts.opt_level) {
                            kova_cmd.arg(flag);
                        } else {
                            kova_cmd.arg("-O0");
                        }
                        kova_cmd.args(["--entry", "taut_main"]);
                        if opts.print_return_value {
                            kova_cmd.arg("--print-ret");
                        }
                    } else {
                        kova_cmd
                            .arg("compile")
                            .arg(&wire_path)
                            .arg(target.kova_name)
                            .arg(compile_dest);
                        if let Some(flag) = kova_opt_flag(&opts.opt_level) {
                            kova_cmd.arg(flag);
                        }
                    }
                    let kova_out = kova_cmd
                        .output()
                        .map_err(|e| format!("failed to execute `{}`: {e}", bin.display()))?;
                    if kova_out.status.success() {
                        Ok(())
                    } else {
                        Err(format!(
                            "{}; CLI fallback `kova {}` also failed (exit {:?}):\n{}\n{}",
                            ffi_err,
                            if direct_exe { "exe" } else { "compile" },
                            kova_out.status.code(),
                            String::from_utf8_lossy(&kova_out.stdout),
                            String::from_utf8_lossy(&kova_out.stderr)
                        ))
                    }
                } else {
                    Err(ffi_err)
                }
            }
            None => {
                let bin = match &kova_bin {
                    Some(b) => b.clone(),
                    None => find_kova_binary()?,
                };
                let mut kova_cmd = Command::new(&bin);
                if direct_exe {
                    kova_cmd
                        .arg("exe")
                        .arg(&wire_path)
                        .arg(target.kova_name)
                        .arg(out_path);
                    if let Some(flag) = kova_opt_flag(&opts.opt_level) {
                        kova_cmd.arg(flag);
                    } else {
                        kova_cmd.arg("-O0");
                    }
                    kova_cmd.args(["--entry", "taut_main"]);
                    if opts.print_return_value {
                        kova_cmd.arg("--print-ret");
                    }
                } else {
                    kova_cmd
                        .arg("compile")
                        .arg(&wire_path)
                        .arg(target.kova_name)
                        .arg(compile_dest);
                    if let Some(flag) = kova_opt_flag(&opts.opt_level) {
                        kova_cmd.arg(flag);
                    }
                }
                let kova_out = kova_cmd
                    .output()
                    .map_err(|e| format!("failed to execute `{}`: {e}", bin.display()))?;
                if kova_out.status.success() {
                    Ok(())
                } else {
                    Err(format!(
                        "`kova {}` failed (exit {:?}):\n{}\n{}",
                        if direct_exe { "exe" } else { "compile" },
                        kova_out.status.code(),
                        String::from_utf8_lossy(&kova_out.stdout),
                        String::from_utf8_lossy(&kova_out.stderr)
                    ))
                }
            }
        }
    };
    let kova_compile_ms = if obj_cache_hit {
        0.0
    } else {
        t_kova.elapsed().as_secs_f64() * 1000.0
    };
    if remove_wire {
        let _ = fs::remove_file(&wire_path);
    }
    if let Err(err) = kova_compile_res {
        if let Some(p) = &tmp_obj {
            let _ = fs::remove_file(p);
        }
        return Err(err);
    }
    if !obj_cache_hit {
        if let Some(cp) = &obj_cache_path {
            let tmp_cp = unique_temp_path("kova_obj", "tmp");
            if fs::copy(compile_dest, &tmp_cp).is_ok() {
                let _ = fs::rename(&tmp_cp, cp);
                let _ = fs::remove_file(&tmp_cp);
            }
        }
    }

    let is_direct_obj = tmp_obj.is_none();
    let mut link_ms = 0.0;
    if let Some(obj_p) = tmp_obj {
        let t_link = Instant::now();
        if needs_rt_link {
            let rt_objs = ensure_kova_taut_rt_bridge_objs()?;
            let uses_http = kir.kir_text.contains("taut_sys_http");
            let http_obj = if uses_http {
                Some(ensure_kova_taut_http_bridge_obj()?)
            } else {
                None
            };
            let uses_os = kir.kir_text.contains("@taut_sys_");
            let cli_mode = uses_os && !opts.force_run_stats_main;
            let entry_c = unique_temp_path(&opts.module_name, "entry.c");
            let ret_stub = build_c_entry_stub(
                kir.entry_returns_unit,
                kir.entry_returns_bool,
                kir.entry_returns_float,
                opts.print_return_value && !cli_mode,
                cli_mode,
            );
            fs::write(&entry_c, ret_stub)
                .map_err(|e| format!("failed to write Kova entry stub: {e}"))?;
            let mut cc_cmd = Command::new(host_c_compiler());
            cc_cmd.arg("-O2").arg(&obj_p);
            for robj in &rt_objs {
                cc_cmd.arg(robj);
            }
            if let Some(hobj) = &http_obj {
                cc_cmd.arg(hobj);
            }
            cc_cmd.arg(&entry_c);
            if let Some(meta) = &opts.meta {
                for csrc in &meta.c_sources {
                    cc_cmd.arg(csrc);
                }
                for lib in &meta.link_libs {
                    cc_cmd.arg(format!("-l{}", lib));
                }
                if cfg!(target_os = "macos") {
                    for fw in &meta.link_frameworks {
                        cc_cmd.arg("-framework").arg(fw);
                    }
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
            if uses_http && !cfg!(windows) {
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
            let _ = fs::remove_file(&obj_p);
            let _ = fs::remove_file(&entry_c);
            if !status.status.success() {
                return Err(format!(
                    "Kova Perceus runtime link failed:\n{}",
                    String::from_utf8_lossy(&status.stderr)
                ));
            }
        } else {
            if wants_static {
                taut_rt_src::run_static_archiver(
                    out_path,
                    &[obj_p.as_path()],
                    true,
                    cfg!(windows),
                )?;
                link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
                let _ = fs::remove_file(&obj_p);
            } else {
                let mut cc = Command::new(host_c_compiler());
                if cfg!(target_os = "macos") {
                    cc.arg("-dynamiclib");
                    if let Some(soname) = &opts.shared_soname {
                        cc.arg(format!("-Wl,-install_name,{}", soname));
                    }
                } else {
                    cc.arg("-shared");
                    if !cfg!(windows) {
                        if let Some(soname) = &opts.shared_soname {
                            cc.arg(format!("-Wl,-soname,{}", soname));
                        }
                    }
                }
                let status = cc
                    .arg(&obj_p)
                    .arg("-o")
                    .arg(out_path)
                    .output()
                    .map_err(|e| format!("failed to execute `{}` for shared lib: {e}", host_c_compiler()))?;
                link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
                let _ = fs::remove_file(&obj_p);
                if !status.status.success() {
                    return Err(format!(
                        "library packaging failed:\n{}",
                        String::from_utf8_lossy(&status.stderr)
                    ));
                }
            }
        }
    }

    let mut tv_ms = 0.0f64;
    let mut tv_proved = 0usize;
    let mut tv_skipped = 0usize;
    if opts.validate_lowering {
        let t_tv = Instant::now();
        let tv = crate::translation_validation::validate_mir_to_kir(mir, &kir.kir_text)?;
        tv_ms = t_tv.elapsed().as_secs_f64() * 1000.0;
        tv_proved = tv.proved;
        tv_skipped = tv.skipped;
        if !tv.ok {
            let mut details = String::new();
            for fr in &tv.functions {
                if let crate::translation_validation::KirTvStatus::Mismatch { counterexample } =
                    &fr.status
                {
                    details.push_str(&format!(
                        "\n  - `{}` (@{}): counterexample: {}",
                        fr.fn_name, fr.kir_symbol, counterexample
                    ));
                }
            }
            return Err(format!(
                "FAIL-CLOSED: MIR -> Kova KIR translation validation failed ({} mismatch(es)):{}",
                tv.failed, details
            ));
        }
    }

    if let Some(cp) = &fastbin_cache_path {
        let tmp_cp = unique_temp_path("kova_fb", "tmp");
        if fs::copy(out_path, &tmp_cp).is_ok() {
            let _ = fs::rename(&tmp_cp, cp);
            let _ = fs::remove_file(&tmp_cp);
        }
    }

    let binary_bytes = fs::metadata(out_path).map(|m| m.len()).unwrap_or(0);
    Ok(KovaBuildArtifact {
        output_path: out_path.display().to_string(),
        target_name: target.display_name.to_string(),
        binary_bytes,
        kir_bytes: kir.kir_text.len(),
        emitted_fns: kir.emitted_fns.len(),
        nsw_ops: kir.nsw_ops,
        ovf_ops: kir.ovf_ops,
        tailcalls: kir.tailcalls,
        kir_emit_ms,
        tv_ms,
        tv_proved,
        tv_skipped,
        kova_compile_ms,
        link_ms,
        cache_hit: obj_cache_hit && is_direct_obj,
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
    let kova_bin = find_kova_binary().ok();
    let has_main = mir.functions.iter().any(|f| f.name == "main");
    if !has_main {
        return Err("`taut run --backend kova` requires a `main` function".to_string());
    }

    // First emit pure KIR to check whether we can take the ZERO-linker MAP_JIT fast path!
    let t_kir = Instant::now();
    let kir_pure = emit_kir_from_mir(
        mir,
        &KirEmitOptions {
            module_name: module_name.to_string(),
            checked_overflow,
            rename_main_for_c_entry: false,
            root_fns: Some(vec!["main".to_string()]),
            meta: meta.clone(),
        },
    )?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;

    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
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

const KOVA_TAUT_RT_BRIDGE_EXT_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void* kova_taut_alloc_words(int64_t nwords) {
    if (nwords < 1) nwords = 1;
    int64_t* raw = (int64_t*)calloc((size_t)(nwords + 1), sizeof(int64_t));
    if (!raw) return NULL;
    raw[0] = 1; // MVS record uniqueness header: 1 = uniquely owned, 2 = shared/aliased
    return (void*)(raw + 1);
}

void kova_taut_free_words(void* p) {
    if (!p) return;
    int64_t* base = ((int64_t*)p) - 1;
    if (*base == 1) { *base = 0; free(base); }
}

// Genuine TautObj (TAG_CLOSURE = 11) closure helpers so `taut_thread_spawn` / `LinearTaskScope`
// invoke Kova-compiled worker closures natively without ABI mismatch!
void* kova_taut_closure_alloc(int64_t nwords) {
    if (nwords < 1) nwords = 1;
    return (void*)(uintptr_t)taut_rc_alloc(11, nwords);
}

void kova_taut_closure_set(void* clo_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)clo_ptr;
    if (o && idx >= 0 && idx < o->len) o->fields[idx] = val;
}

int64_t kova_taut_closure_get(void* clo_ptr, int64_t idx) {
    TautObj* o = (TautObj*)clo_ptr;
    if (!o || idx < 0 || idx >= o->len) return 0;
    return o->fields[idx];
}

// Channel bridge helpers matching Kova's raw-word record/enum layout (`Option`: None=0, Some=1).
void* kova_taut_chan_bounded(int64_t cap, int64_t _elem_is_rc) {
    (void)_elem_is_rc;
    return (void*)(uintptr_t)taut_chan_bounded(cap, 0);
}

void* kova_taut_chan_new(int64_t _elem_is_rc) {
    (void)_elem_is_rc;
    return (void*)(uintptr_t)taut_chan_new(0);
}

static void* kova_taut_unwrap_taut_option(int64_t raw_opt) {
    int64_t* box = (int64_t*)kova_taut_alloc_words(2);
    if (!box) return NULL;
    if (raw_opt != 0) {
        TautObj* o = (TautObj*)(uintptr_t)raw_opt;
        if (o->tag == 3) {
            box[0] = 1; // Option.Some
            box[1] = o->fields[0];
        } else {
            box[0] = 0; // Option.None
        }
        taut_rc_dec(raw_opt);
    }
    return (void*)box;
}

void* kova_taut_chan_recv(int64_t ch_ptr) {
    return kova_taut_unwrap_taut_option(taut_chan_recv(ch_ptr));
}

void* kova_taut_chan_try_recv(int64_t ch_ptr) {
    return kova_taut_unwrap_taut_option(taut_chan_try_recv(ch_ptr));
}

void* kova_taut_list_new(int64_t cap) {
    (void)cap;
    return (void*)(uintptr_t)taut_rc_alloc(4, 0);
}

void* kova_taut_ensure_unique(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o || o->rc == 4294967297LL || o->rc == 1) return obj_ptr;
    return (void*)(uintptr_t)taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
}

void* kova_taut_flat_i32_list_new(int64_t cap) {
    (void)cap;
    return (void*)(uintptr_t)taut_flat_list_filled(0, 4, NULL);
}

void* kova_taut_flat_i32_filled(int64_t len, int64_t val) {
    int32_t v = (int32_t)val;
    return (void*)(uintptr_t)taut_flat_list_filled(len, 4, &v);
}

void* kova_taut_flat_i32_push(void* obj_ptr, int64_t val) {
    int32_t v = (int32_t)val;
    return (void*)(uintptr_t)taut_flat_list_push((int64_t)(uintptr_t)obj_ptr, 4, &v);
}

void* kova_taut_flat_i32_set(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT I32 STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    ((int32_t*)u->fields)[idx] = (int32_t)val;
    return (void*)u;
}

void* kova_taut_flat_i16_list_new(int64_t cap) {
    (void)cap;
    return (void*)(uintptr_t)taut_flat_list_filled(0, 2, NULL);
}

void* kova_taut_flat_i16_filled(int64_t len, int64_t val) {
    int16_t v = (int16_t)val;
    return (void*)(uintptr_t)taut_flat_list_filled(len, 2, &v);
}

void* kova_taut_flat_i16_push(void* obj_ptr, int64_t val) {
    int16_t v = (int16_t)val;
    return (void*)(uintptr_t)taut_flat_list_push((int64_t)(uintptr_t)obj_ptr, 2, &v);
}

void* kova_taut_flat_i16_set(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT I16 STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    ((int16_t*)u->fields)[idx] = (int16_t)val;
    return (void*)u;
}

void* kova_taut_flat_u8_list_new(int64_t cap) {
    return (void*)(uintptr_t)taut_bytes_new(cap);
}

void* kova_taut_flat_u8_filled(int64_t len, int64_t val) {
    return (void*)(uintptr_t)taut_bytes_filled(len, val & 0xff);
}

void* kova_taut_flat_u8_push(void* obj_ptr, int64_t val) {
    return (void*)(uintptr_t)taut_bytes_push((int64_t)(uintptr_t)obj_ptr, val & 0xff);
}

void* kova_taut_flat_u8_set(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT U8 STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    ((uint8_t*)u->fields)[idx] = (uint8_t)val;
    return (void*)u;
}

void* kova_taut_flat_pod_list_new(int64_t nwords) {
    int64_t eb = (nwords < 1 ? 1 : nwords) * 8;
    return (void*)(uintptr_t)taut_flat_pod_list_filled(0, eb, NULL);
}

void* kova_taut_flat_pod_push(void* obj_ptr, int64_t elem_bytes, const void* val_ptr) {
    return (void*)(uintptr_t)taut_flat_pod_list_push((int64_t)(uintptr_t)obj_ptr, elem_bytes, val_ptr);
}

void* kova_taut_flat_pod_set(void* obj_ptr, int64_t idx, int64_t elem_bytes, const void* val_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA FLAT POD STORE OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    if (val_ptr && elem_bytes > 0) {
        memcpy((uint8_t*)(u->fields + 3) + (size_t)(idx * elem_bytes), val_ptr, (size_t)elem_bytes);
    }
    return (void*)u;
}

void* kova_taut_list_filled_i64(int64_t len, int64_t val) {
    return (void*)(uintptr_t)taut_list_filled(len, val, 0);
}

void* kova_taut_list_filled_ptr(int64_t len, void* val) {
    return (void*)(uintptr_t)taut_list_filled(len, (int64_t)(uintptr_t)val, 0);
}

void* kova_taut_push_i64(void* obj_ptr, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (o && o->tag == 10) {
        return (void*)(uintptr_t)taut_bytes_push((int64_t)(uintptr_t)obj_ptr, val);
    }
    return (void*)(uintptr_t)taut_list_push((int64_t)(uintptr_t)obj_ptr, val);
}

void* kova_taut_push_ptr(void* obj_ptr, void* val) {
    return (void*)(uintptr_t)taut_list_push((int64_t)(uintptr_t)obj_ptr, (int64_t)(uintptr_t)val);
}

void* kova_taut_push_f64(void* obj_ptr, double val) {
    int64_t bits = 0;
    memcpy(&bits, &val, sizeof(bits));
    return (void*)(uintptr_t)taut_list_push((int64_t)(uintptr_t)obj_ptr, bits);
}

int64_t kova_taut_len(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    return o ? o->len : 0;
}

int64_t kova_taut_index_get_i64(void* obj_ptr, int64_t idx) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return 0;
    if (o->tag == 10) return taut_bytes_get((int64_t)(uintptr_t)obj_ptr, idx);
    if (o->tag == 5) return taut_byte_at((int64_t)(uintptr_t)obj_ptr, idx);
    if (idx < 0 || idx >= o->len) {
        fprintf(stderr, "KOVA INDEX OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)o->len);
        exit(1);
    }
    return o->fields[idx];
}

void* kova_taut_index_get_ptr(void* obj_ptr, int64_t idx) {
    return (void*)(uintptr_t)kova_taut_index_get_i64(obj_ptr, idx);
}

double kova_taut_index_get_f64(void* obj_ptr, int64_t idx) {
    int64_t bits = kova_taut_index_get_i64(obj_ptr, idx);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

void* kova_taut_index_set_i64(void* obj_ptr, int64_t idx, int64_t val) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    if (o->tag == 10) return (void*)(uintptr_t)taut_bytes_set((int64_t)(uintptr_t)obj_ptr, idx, val);
    int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
    TautObj* u = (TautObj*)(uintptr_t)uniq;
    if (idx < 0 || idx >= u->len) {
        fprintf(stderr, "KOVA STORE INDEX OUT OF BOUNDS: %lld (len=%lld)\n", (long long)idx, (long long)u->len);
        exit(1);
    }
    u->fields[idx] = val;
    return (void*)u;
}

void* kova_taut_index_set_ptr(void* obj_ptr, int64_t idx, void* val) {
    return kova_taut_index_set_i64(obj_ptr, idx, (int64_t)(uintptr_t)val);
}

void* kova_taut_index_set_f64(void* obj_ptr, int64_t idx, double val) {
    int64_t bits = 0;
    memcpy(&bits, &val, sizeof(bits));
    return kova_taut_index_set_i64(obj_ptr, idx, bits);
}

void* kova_taut_bytes_new(void) {
    return (void*)(uintptr_t)taut_bytes_new(0);
}

void* kova_taut_bytes_filled(int64_t n, int64_t b) {
    return (void*)(uintptr_t)taut_bytes_filled(n, b);
}

void* kova_taut_bytes_append(void* a, void* b) {
    return (void*)(uintptr_t)taut_bytes_append((int64_t)(uintptr_t)a, (int64_t)(uintptr_t)b);
}

void* kova_taut_bytes_push_u32_le(void* b, int64_t v) {
    int64_t h = (int64_t)(uintptr_t)b;
    h = taut_bytes_push(h, v & 0xFF);
    h = taut_bytes_push(h, (v >> 8) & 0xFF);
    h = taut_bytes_push(h, (v >> 16) & 0xFF);
    h = taut_bytes_push(h, (v >> 24) & 0xFF);
    return (void*)(uintptr_t)h;
}

int64_t kova_taut_bytes_read_u32_le(void* b, int64_t off) {
    TautObj* o = (TautObj*)b;
    if (!o || off < 0 || off + 4 > o->len) return 0;
    const uint8_t* p = (const uint8_t*)o->fields + off;
    uint32_t u = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
    return (int64_t)u;
}

void* kova_taut_text_new(const void* data, int64_t len) {
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)data, len);
}

void* kova_taut_text_concat(void* a, void* b) {
    return (void*)(uintptr_t)taut_str_concat((int64_t)(uintptr_t)a, (int64_t)(uintptr_t)b);
}

int64_t kova_taut_ptr_eq(void* a, void* b) {
    if (a == b) return 1;
    uintptr_t ua = (uintptr_t)a;
    uintptr_t ub = (uintptr_t)b;
    if (ua < 0x10000u || ub < 0x10000u || ((ua | ub) & 7u) != 0) return 0;
    TautObj* oa = (TautObj*)a;
    TautObj* ob = (TautObj*)b;
    if (oa->tag == 5 && ob->tag == 5) {
        return taut_text_eq((int64_t)ua, (int64_t)ub);
    }
    return 0;
}

void* kova_taut_text_to_bytes(void* s) {
    TautObj* o = (TautObj*)s;
    if (!o) return (void*)(uintptr_t)taut_bytes_new(0);
    int64_t h = taut_bytes_new(o->len);
    const uint8_t* p = (const uint8_t*)o->fields;
    for (int64_t i = 0; i < o->len; i++) {
        h = taut_bytes_push(h, p[i]);
    }
    return (void*)(uintptr_t)h;
}

void* kova_taut_bytes_to_text(void* b) {
    TautObj* o = (TautObj*)b;
    if (!o) return (void*)(uintptr_t)taut_text_new(0, 0);
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)o->fields, o->len);
}

void* kova_taut_int_to_text(int64_t v) {
    return (void*)(uintptr_t)taut_int_to_text(v);
}

void kova_taut_println_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) printf("%.*s\n", (int)o->len, (const char*)o->fields);
    else printf("\n");
}

void kova_taut_print_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) printf("%.*s", (int)o->len, (const char*)o->fields);
}

void kova_taut_eprintln_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) fprintf(stderr, "%.*s\n", (int)o->len, (const char*)o->fields);
    else fprintf(stderr, "\n");
}

void kova_taut_eprint_text(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) fprintf(stderr, "%.*s", (int)o->len, (const char*)o->fields);
}

void kova_taut_panic(void* s) {
    TautObj* o = (TautObj*)s;
    if (o) fprintf(stderr, "TAUT PANIC: %.*s\n", (int)o->len, (const char*)o->fields);
    else fprintf(stderr, "TAUT PANIC\n");
    fflush(stderr);
    exit(101);
}

void kova_taut_println_i64(int64_t v) { printf("%lld\n", (long long)v); }
void kova_taut_print_i64(int64_t v) { printf("%lld", (long long)v); }
void kova_taut_println_f64(double v) { printf("%.6f\n", v); }
void kova_taut_println_bool(int8_t v) { printf("%s\n", v ? "true" : "false"); }
void kova_taut_print_bool(int8_t v) { printf("%s", v ? "true" : "false"); }

// IEEE-754 Float32 / Float64 bitcast & formatting shims bridging Kova's native C-ABI FP registers
// (`d0`/`xmm0`) to `taut_portable_core.c`'s `int64_t`-bit helpers!
int64_t kova_taut_f32_to_bits(double v) {
    float f = (float)v;
    uint32_t u = 0;
    memcpy(&u, &f, sizeof(u));
    return (int64_t)u;
}

double kova_taut_f32_from_bits(int64_t bits) {
    uint32_t u = (uint32_t)(uint64_t)bits;
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return (double)f;
}

int64_t kova_taut_f64_to_bits(double v) {
    int64_t b = 0;
    memcpy(&b, &v, sizeof(b));
    return b;
}

double kova_taut_f64_from_bits(int64_t bits) {
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

double kova_taut_f32_round(double v) {
    float f = (float)v;
    return (double)f;
}

double kova_taut_u64_to_f32(uint64_t x) {
    float f = (float)x;
    return (double)f;
}

double kova_taut_u64_to_f64(uint64_t x) {
    return (double)x;
}

int64_t kova_taut_f64_to_u64(double x) {
    return (int64_t)(uint64_t)x;
}

void* kova_taut_float_fmt_fixed(double v, int64_t prec) {
    int64_t b = kova_taut_f64_to_bits(v);
    return (void*)(uintptr_t)taut_float_fmt_fixed(b, prec);
}

void* kova_taut_float_to_text(double v) {
    int64_t b = kova_taut_f64_to_bits(v);
    return (void*)(uintptr_t)taut_float_to_text(b);
}

void* kova_taut_f32_to_text(double v) {
    int64_t b = kova_taut_f32_to_bits(v);
    return (void*)(uintptr_t)taut_f32_to_text(b);
}

double kova_taut_parse_float(void* s) {
    int64_t b = taut_parse_float((int64_t)(uintptr_t)s);
    return kova_taut_f64_from_bits(b);
}

double kova_taut_parse_f32(void* s) {
    int64_t b = taut_parse_float((int64_t)(uintptr_t)s);
    double d = kova_taut_f64_from_bits(b);
    return (double)(float)d;
}

void* kova_taut_byte_to_text(int64_t b) {
    uint8_t ch = (uint8_t)(b & 0xFF);
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)&ch, 1);
}

void* kova_taut_text_from_cstr(const void* cstr) {
    if (!cstr) return (void*)(uintptr_t)taut_text_new(0, 0);
    const char* p = (const char*)cstr;
    return (void*)(uintptr_t)taut_text_new((int64_t)(uintptr_t)p, (int64_t)strlen(p));
}

// Unified slice dispatcher (`Text`, `Bytes`, `List`)
void* kova_taut_slice(void* obj_ptr, int64_t start, int64_t end) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    if (o->tag == 5) {
        return (void*)(uintptr_t)taut_str_slice((int64_t)(uintptr_t)obj_ptr, start, end);
    }
    if (o->tag == 10) {
        int64_t s = start < 0 ? 0 : start;
        int64_t e = end > o->len ? o->len : end;
        if (e < s) e = s;
        int64_t n = e - s;
        int64_t nb = taut_bytes_new(n);
        TautObj* dst = (TautObj*)(uintptr_t)nb;
        if (n > 0) {
            memcpy((uint8_t*)dst->fields, ((const uint8_t*)o->fields) + s, (size_t)n);
            dst->len = n;
        }
        return (void*)(uintptr_t)nb;
    }
    return (void*)(uintptr_t)taut_list_slice((int64_t)(uintptr_t)obj_ptr, start, end);
}

// H10 Lexical Scoped FFI zero-copy data pointer views
void* kova_taut_bytes_data_ptr(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    return o ? (void*)o->fields : NULL;
}

void* kova_taut_text_cstr_ptr(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return (void*)"";
    char* buf = (char*)malloc((size_t)o->len + 1);
    if (!buf) return (void*)"";
    if (o->len > 0) memcpy(buf, (const void*)o->fields, (size_t)o->len);
    buf[o->len] = '\0';
    return (void*)buf;
}

void* kova_taut_list_data_ptr(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    return o ? (void*)o->fields : NULL;
}

// Bytes multi-width LE/BE helpers & List pop/clear
void* kova_taut_bytes_push_u16_le(void* b, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_push_u16_le((int64_t)(uintptr_t)b, v);
}
void* kova_taut_bytes_push_u64_le(void* b, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_push_u64_le((int64_t)(uintptr_t)b, v);
}
void* kova_taut_bytes_write_u16_le(void* b, int64_t off, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_write_u16_le((int64_t)(uintptr_t)b, off, v);
}
void* kova_taut_bytes_write_u32_le(void* b, int64_t off, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_write_u32_le((int64_t)(uintptr_t)b, off, v);
}
void* kova_taut_bytes_write_u64_le(void* b, int64_t off, int64_t v) {
    return (void*)(uintptr_t)taut_bytes_write_u64_le((int64_t)(uintptr_t)b, off, v);
}
int64_t kova_taut_bytes_read_u16_le(void* b, int64_t off) {
    return taut_bytes_read_u16_le((int64_t)(uintptr_t)b, off);
}
int64_t kova_taut_bytes_read_u64_le(void* b, int64_t off) {
    return taut_bytes_read_u64_le((int64_t)(uintptr_t)b, off);
}

void* kova_taut_list_pop_shrink(void* obj_ptr) {
    if (!obj_ptr) return NULL;
    TautObj* o = (TautObj*)obj_ptr;
    if (o->tag == 10) {
        int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
        TautObj* hdr = (TautObj*)(uintptr_t)uniq;
        if (hdr->len > 0) hdr->len -= 1;
        return (void*)hdr;
    }
    return (void*)(uintptr_t)taut_list_pop_shrink((int64_t)(uintptr_t)obj_ptr);
}

int64_t kova_taut_list_last_i64(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o || o->len <= 0) return 0;
    return o->fields[o->len - 1];
}

void* kova_taut_list_clear(void* obj_ptr) {
    TautObj* o = (TautObj*)obj_ptr;
    if (!o) return obj_ptr;
    if (o->tag == 10) {
        int64_t uniq = taut_rc_ensure_unique((int64_t)(uintptr_t)obj_ptr);
        TautObj* hdr = (TautObj*)(uintptr_t)uniq;
        hdr->len = 0;
        return (void*)hdr;
    }
    return (void*)(uintptr_t)taut_list_clear((int64_t)(uintptr_t)obj_ptr);
}

// Perceus RC explicit inc/dec bridge hooks
void kova_taut_rc_inc(void* obj_ptr) {
    if (obj_ptr) taut_rc_inc((int64_t)(uintptr_t)obj_ptr);
}

void kova_taut_rc_dec(void* obj_ptr) {
    if (obj_ptr) taut_rc_dec((int64_t)(uintptr_t)obj_ptr);
}

void kova_taut_rc_inc_if_rec_shared(void* rec, void* cow_val) {
    if (!rec || !cow_val) return;
    if ((((int64_t*)rec)[-1] & 1) == 0) taut_rc_inc((int64_t)(uintptr_t)cow_val);
}

void kova_taut_rc_dec_if_rec_unique(void* rec, void* old_p, void* new_p) {
    if (rec && ((((int64_t*)rec)[-1] & 1) == 0)) return;
    if (old_p && old_p != new_p) taut_rc_dec((int64_t)(uintptr_t)old_p);
}

void kova_taut_drop_exclusive_rec_cows(void* old_rec, void* new_rec, int64_t cow_slot_mask) {
    if (!old_rec || old_rec == new_rec) return;
    int64_t* hdr = &((int64_t*)old_rec)[-1];
    if (*hdr != 3) return;
    *hdr = 0;
    uint64_t mask = (uint64_t)cow_slot_mask;
    void** fields = (void**)old_rec;
    for (int slot = 0; mask != 0; slot++, mask >>= 1) {
        if ((mask & 1u) && fields[slot]) {
            taut_rc_dec((int64_t)(uintptr_t)fields[slot]);
        }
    }
}

void kova_taut_drop_parent_rec_cows(void* parent_rec, void* old_rec, void* new_rec, int64_t cow_slot_mask) {
    if (parent_rec && ((((int64_t*)parent_rec)[-1] & 1) == 0)) return;
    kova_taut_drop_exclusive_rec_cows(old_rec, new_rec, cow_slot_mask);
}

void kova_taut_mark_list_records_shared(void* p) {
    if (!p || *(int64_t*)((char*)p + 8) != 4) return;
    int64_t len = *(int64_t*)((char*)p + 16);
    void** data = (void**)((char*)p + 40);
    for (int64_t i = 0; i < len; i++) {
        void* elem = data[i];
        if (elem) ((int64_t*)elem)[-1] = 2;
    }
}

void kova_taut_mark_rec_slot_owned(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    *hdr = (*hdr == 1) ? 3 : 2;
}

void kova_taut_mark_rec_slot_owned_rmw(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    if (*hdr == 1) *hdr = 3;
}

void kova_taut_mark_rec_shared_if_container_shared(void* parent_rec, void* list_obj, void* elem) {
    if (!elem) return;
    int parent_shared = parent_rec && ((((int64_t*)parent_rec)[-1] & 1) == 0);
    int list_shared = list_obj && ((((TautObj*)list_obj)->rc & 0xFFFFFFFFULL) > 1ULL);
    if (parent_shared || list_shared) {
        ((int64_t*)elem)[-1] = 2;
    }
}

void kova_taut_promote_rec_to_local(void* p) {
    if (!p) return;
    int64_t* hdr = &((int64_t*)p)[-1];
    if (*hdr == 3) *hdr = 1;
}

// Dynamic interface boxing (`TAG_DYN = 7`) + saturating arithmetic + raw pointer bridges
void* kova_taut_box_dyn(int64_t data, int64_t vt_id, int64_t data_is_rc) {
    int64_t h = taut_rc_alloc(7, 2);
    TautObj* o = (TautObj*)(uintptr_t)h;
    if (data_is_rc != 0) o->rc_mask = 1ULL;
    o->fields[0] = data;
    o->fields[1] = vt_id;
    return (void*)o;
}
int64_t kova_taut_saturating_add_i64(int64_t a, int64_t b) {
    int64_t r = 0;
    if (__builtin_add_overflow(a, b, &r)) {
        return (b >= 0) ? INT64_MAX : INT64_MIN;
    }
    return r;
}
int64_t kova_taut_saturating_sub_i64(int64_t a, int64_t b) {
    int64_t r = 0;
    if (__builtin_sub_overflow(a, b, &r)) {
        return (b < 0) ? INT64_MAX : INT64_MIN;
    }
    return r;
}
int64_t kova_taut_ptr_read_u8(int64_t addr) {
    if (addr == 0) return 0;
    uint8_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i8(int64_t addr) {
    if (addr == 0) return 0;
    int8_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_u16(int64_t addr) {
    if (addr == 0) return 0;
    uint16_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i16(int64_t addr) {
    if (addr == 0) return 0;
    int16_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_u32(int64_t addr) {
    if (addr == 0) return 0;
    uint32_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i32(int64_t addr) {
    if (addr == 0) return 0;
    int32_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (int64_t)v;
}
int64_t kova_taut_ptr_read_i64(int64_t addr) {
    if (addr == 0) return 0;
    int64_t v = 0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return v;
}
double kova_taut_ptr_read_f32(int64_t addr) {
    if (addr == 0) return 0.0;
    float v = 0.0f;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return (double)v;
}
double kova_taut_ptr_read_f64(int64_t addr) {
    if (addr == 0) return 0.0;
    double v = 0.0;
    memcpy(&v, (const void*)(uintptr_t)addr, sizeof(v));
    return v;
}
void kova_taut_ptr_write_i8(int64_t addr, int64_t v) {
    if (addr == 0) return;
    uint8_t b = (uint8_t)v;
    memcpy((void*)(uintptr_t)addr, &b, sizeof(b));
}
void kova_taut_ptr_write_i16(int64_t addr, int64_t v) {
    if (addr == 0) return;
    uint16_t b = (uint16_t)v;
    memcpy((void*)(uintptr_t)addr, &b, sizeof(b));
}
void kova_taut_ptr_write_i32(int64_t addr, int64_t v) {
    if (addr == 0) return;
    uint32_t b = (uint32_t)v;
    memcpy((void*)(uintptr_t)addr, &b, sizeof(b));
}
void kova_taut_ptr_write_i64(int64_t addr, int64_t v) {
    if (addr == 0) return;
    memcpy((void*)(uintptr_t)addr, &v, sizeof(v));
}
void kova_taut_ptr_write_f32(int64_t addr, double v) {
    if (addr == 0) return;
    float f = (float)v;
    memcpy((void*)(uintptr_t)addr, &f, sizeof(f));
}
void kova_taut_ptr_write_f64(int64_t addr, double v) {
    if (addr == 0) return;
    memcpy((void*)(uintptr_t)addr, &v, sizeof(v));
}
int64_t kova_taut_volatile_read_u8(int64_t addr) { return addr ? (int64_t)(*(const volatile uint8_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i8(int64_t addr) { return addr ? (int64_t)(*(const volatile int8_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_u16(int64_t addr) { return addr ? (int64_t)(*(const volatile uint16_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i16(int64_t addr) { return addr ? (int64_t)(*(const volatile int16_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_u32(int64_t addr) { return addr ? (int64_t)(*(const volatile uint32_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i32(int64_t addr) { return addr ? (int64_t)(*(const volatile int32_t*)(uintptr_t)addr) : 0; }
int64_t kova_taut_volatile_read_i64(int64_t addr) { return addr ? (*(const volatile int64_t*)(uintptr_t)addr) : 0; }
double kova_taut_volatile_read_f32(int64_t addr) { return addr ? (double)(*(const volatile float*)(uintptr_t)addr) : 0.0; }
double kova_taut_volatile_read_f64(int64_t addr) { return addr ? (*(const volatile double*)(uintptr_t)addr) : 0.0; }
void kova_taut_volatile_write_i8(int64_t addr, int64_t v) { if (addr) *(volatile uint8_t*)(uintptr_t)addr = (uint8_t)v; }
void kova_taut_volatile_write_i16(int64_t addr, int64_t v) { if (addr) *(volatile uint16_t*)(uintptr_t)addr = (uint16_t)v; }
void kova_taut_volatile_write_i32(int64_t addr, int64_t v) { if (addr) *(volatile uint32_t*)(uintptr_t)addr = (uint32_t)v; }
void kova_taut_volatile_write_i64(int64_t addr, int64_t v) { if (addr) *(volatile int64_t*)(uintptr_t)addr = v; }
void kova_taut_volatile_write_f32(int64_t addr, double v) { if (addr) *(volatile float*)(uintptr_t)addr = (float)v; }
void kova_taut_volatile_write_f64(int64_t addr, double v) { if (addr) *(volatile double*)(uintptr_t)addr = v; }

// Native C-ABI 2-register pair return (`c_call_ptr_pair`) returning Taut Tuple (Int, Int)
typedef struct { int64_t r0; int64_t r1; } kova_taut_pair_i64_t;
static void* kova_taut_pack_pair_tuple(kova_taut_pair_i64_t p) {
    int64_t* words = (int64_t*)kova_taut_alloc_words(2);
    words[0] = p.r0;
    words[1] = p.r1;
    return (void*)words;
}
void* kova_taut_c_call_ptr_pair_0(int64_t fp) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(void))(uintptr_t)fp)());
}
void* kova_taut_c_call_ptr_pair_1(int64_t fp, int64_t a0) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t))(uintptr_t)fp)(a0));
}
void* kova_taut_c_call_ptr_pair_2(int64_t fp, int64_t a0, int64_t a1) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t))(uintptr_t)fp)(a0, a1));
}
void* kova_taut_c_call_ptr_pair_3(int64_t fp, int64_t a0, int64_t a1, int64_t a2) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2));
}
void* kova_taut_c_call_ptr_pair_4(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3));
}
void* kova_taut_c_call_ptr_pair_5(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4));
}
void* kova_taut_c_call_ptr_pair_6(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5));
}
void* kova_taut_c_call_ptr_pair_7(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5, a6));
}
void* kova_taut_c_call_ptr_pair_8(int64_t fp, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7) {
    return kova_taut_pack_pair_tuple(((kova_taut_pair_i64_t (*)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t))(uintptr_t)fp)(a0, a1, a2, a3, a4, a5, a6, a7));
}

// IEEE-754 Float16 / BFloat16 f64-ABI bridges (wrapping `taut_simd_rt.c` bit-helpers)
int64_t kova_taut_f64_to_f16(double x) {
    int64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return taut_f64_to_f16(bits);
}
int64_t kova_taut_f64_to_bf16(double x) {
    int64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return taut_f64_to_bf16(bits);
}
double kova_taut_f16_to_f64(int64_t h) {
    int64_t bits = taut_f16_to_f64(h);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}
double kova_taut_bf16_to_f64(int64_t h) {
    int64_t bits = taut_bf16_to_f64(h);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}
"#;

fn build_c_entry_stub(
    returns_unit: bool,
    returns_bool: bool,
    returns_float: bool,
    print_ret: bool,
    cli_mode: bool,
) -> String {
    if returns_unit {
        format!(
            "#include <stdio.h>\nextern void taut_main(void);\nint main(void) {{ taut_main(); {} return 0; }}\n",
            if print_ret { "printf(\"main() => 0\\n\");" } else { "" }
        )
    } else if returns_float {
        format!(
            "#include <stdio.h>\nextern double taut_main(void);\nint main(void) {{ double r = taut_main(); {} return 0; }}\n",
            if print_ret { "printf(\"main() => %.6f\\n\", r);" } else { "(void)r;" }
        )
    } else if returns_bool {
        format!(
            "#include <stdio.h>\n#include <stdint.h>\nextern int8_t taut_main(void);\nint main(void) {{ int8_t r = taut_main(); {} return {}; }}\n",
            if print_ret { "printf(\"main() => %s\\n\", r ? \"true\" : \"false\");" } else { "(void)r;" },
            if cli_mode { "(int)r" } else { "0" }
        )
    } else {
        format!(
            "#include <stdio.h>\n#include <stdint.h>\nextern int64_t taut_main(void);\nint main(void) {{ int64_t r = taut_main(); {} return {}; }}\n",
            if print_ret { "printf(\"main() => %lld\\n\", (long long)r);" } else { "(void)r;" },
            if cli_mode { "(int)r" } else { "0" }
        )
    }
}

fn build_c_test_harness(test_syms: &[String]) -> String {
    let mut s = String::from(
        "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n\
         #ifdef _WIN32\n#include <windows.h>\n\
         static int64_t kova_now_us(void){ LARGE_INTEGER f,c; QueryPerformanceFrequency(&f); QueryPerformanceCounter(&c); return (int64_t)(c.QuadPart*1000000LL/f.QuadPart); }\n\
         #else\n#include <time.h>\n\
         static int64_t kova_now_us(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (int64_t)ts.tv_sec*1000000LL + (int64_t)(ts.tv_nsec/1000LL); }\n\
         #endif\n",
    );
    for sym in test_syms {
        s.push_str(&format!("extern void {}(void);\n", sym));
    }
    s.push_str(
        "int main(int argc, char** argv) {\n\
         \x20   int from_idx = 0;\n\
         \x20   if (argc >= 3 && strcmp(argv[1], \"--from\") == 0) from_idx = atoi(argv[2]);\n",
    );
    for (i, sym) in test_syms.iter().enumerate() {
        s.push_str(&format!(
            "    if (from_idx <= {i}) {{\n\
             \x20       int64_t t0 = kova_now_us();\n\
             \x20       {sym}();\n\
             \x20       int64_t dt = kova_now_us() - t0;\n\
             \x20       printf(\"@@TAUT_TEST_OK {i} %lld 0 0\\n\", (long long)dt);\n\
             \x20       fflush(stdout);\n\
             \x20   }}\n"
        ));
    }
    s.push_str("    return 0;\n}\n");
    s
}

/// Compile a native AOT test-runner executable for `test_fns` via statically-linked `libkova`
/// (with full `taut_rt`, SIMD, HTTP, and `@ffi.c_src` support + crash-isolated `--from N` runner).
pub fn build_test_harness_with_kova(
    mir: &MirProgram,
    out_path: &Path,
    test_fns: &[String],
    opts: &KovaBuildOptions,
) -> Result<KovaBuildArtifact, String> {
    let kova_bin = find_kova_binary().ok();
    let target = map_target_to_kova(opts.target_spec.as_deref(), out_path)?;
    let t_kir = Instant::now();
    let kir = emit_kir_from_mir(
        mir,
        &KirEmitOptions {
            module_name: opts.module_name.clone(),
            checked_overflow: opts.checked_overflow,
            rename_main_for_c_entry: true,
            root_fns: Some(test_fns.to_vec()),
            meta: opts.meta.clone(),
        },
    )?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;

    let wire_path = match encode_kir_text_to_kbc(&kir.kir_text) {
        Ok(b) => {
            let p = unique_temp_path(&opts.module_name, "test.kbc");
            fs::write(&p, &b).map_err(|e| format!("failed to write temp test KBC: {e}"))?;
            p
        }
        Err(_) => {
            let p = unique_temp_path(&opts.module_name, "test.kir");
            fs::write(&p, &kir.kir_text)
                .map_err(|e| format!("failed to write temp test KIR: {e}"))?;
            p
        }
    };

    let tmp_obj = unique_temp_path(&opts.module_name, target.obj_ext);
    let t_kova = Instant::now();
    let in_proc = try_compile_file_ex_in_process(
        kova_bin.as_deref(),
        &wire_path,
        target.kova_name,
        &opts.opt_level,
        false,
        None,
        &tmp_obj,
    );
    let comp_res: Result<(), String> = match in_proc {
        Some(Ok(_)) => Ok(()),
        Some(Err(e)) => Err(e),
        None => {
            let bin = match &kova_bin {
                Some(b) => b.clone(),
                None => find_kova_binary()?,
            };
            let mut cmd = Command::new(&bin);
            cmd.arg("compile")
                .arg(&wire_path)
                .arg(target.kova_name)
                .arg(&tmp_obj);
            if let Some(flag) = kova_opt_flag(&opts.opt_level) {
                cmd.arg(flag);
            }
            let out = cmd
                .output()
                .map_err(|e| format!("failed to execute `{}`: {e}", bin.display()))?;
            if out.status.success() {
                Ok(())
            } else {
                Err(format!(
                    "`kova compile` failed:\n{}\n{}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                ))
            }
        }
    };
    let kova_compile_ms = t_kova.elapsed().as_secs_f64() * 1000.0;
    let _ = fs::remove_file(&wire_path);
    if let Err(e) = comp_res {
        let _ = fs::remove_file(&tmp_obj);
        return Err(e);
    }

    let t_link = Instant::now();
    let rt_objs = ensure_kova_taut_rt_bridge_objs()?;
    let uses_http = kir.kir_text.contains("taut_sys_http");
    let http_obj = if uses_http {
        Some(ensure_kova_taut_http_bridge_obj()?)
    } else {
        None
    };
    let test_syms: Vec<String> = test_fns
        .iter()
        .map(|n| super::types::kir_fn_symbol_name(n, false, opts.meta.as_ref()))
        .collect();
    let harness_c = unique_temp_path(&opts.module_name, "test_harness.c");
    fs::write(&harness_c, build_c_test_harness(&test_syms))
        .map_err(|e| format!("failed to write Kova test harness C: {e}"))?;

    let mut cc_cmd = Command::new(host_c_compiler());
    cc_cmd.arg("-O2").arg(&tmp_obj);
    for robj in &rt_objs {
        cc_cmd.arg(robj);
    }
    if let Some(hobj) = &http_obj {
        cc_cmd.arg(hobj);
    }
    cc_cmd.arg(&harness_c);
    if let Some(meta) = &opts.meta {
        for csrc in &meta.c_sources {
            cc_cmd.arg(csrc);
        }
        for lib in &meta.link_libs {
            cc_cmd.arg(format!("-l{}", lib));
        }
        if cfg!(target_os = "macos") {
            for fw in &meta.link_frameworks {
                cc_cmd.arg("-framework").arg(fw);
            }
        }
    }
    if uses_http && !cfg!(windows) {
        cc_cmd.arg("-lcurl");
    }
    if !cfg!(windows) {
        cc_cmd.arg("-lpthread");
        cc_cmd.arg("-lm");
    } else {
        cc_cmd.args(["-lws2_32", "-lbcrypt"]);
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
        .map_err(|e| format!("failed to invoke `{}` for Kova test harness: {e}", host_c_compiler()))?;
    let link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
    let _ = fs::remove_file(&tmp_obj);
    let _ = fs::remove_file(&harness_c);
    if !status.status.success() {
        return Err(format!(
            "Kova test harness link failed:\n{}",
            String::from_utf8_lossy(&status.stderr)
        ));
    }

    let binary_bytes = fs::metadata(out_path).map(|m| m.len()).unwrap_or(0);
    Ok(KovaBuildArtifact {
        output_path: out_path.display().to_string(),
        target_name: target.display_name.to_string(),
        binary_bytes,
        kir_bytes: kir.kir_text.len(),
        emitted_fns: kir.emitted_fns.len(),
        nsw_ops: kir.nsw_ops,
        ovf_ops: kir.ovf_ops,
        tailcalls: kir.tailcalls,
        kir_emit_ms,
        tv_ms: 0.0,
        tv_proved: 0,
        tv_skipped: 0,
        kova_compile_ms,
        link_ms,
        cache_hit: false,
    })
}

fn compile_cached_pure_taut_ir_obj(tag: &str, ir_src: &str) -> Result<Option<PathBuf>, String> {
    let mut h = Sha256::new();
    h.update(b"kova_pure_taut_rt_v1\0");
    h.update(tag.as_bytes());
    h.update(b"\0");
    h.update(ir_src.as_bytes());
    let dig = h.finalize();
    let hex: String = dig[..8].iter().map(|b| format!("{:02x}", b)).collect();
    let cache_obj = env::temp_dir().join(format!("kova_pure_taut_{}_{}.o", tag, hex));
    if cache_obj.is_file() {
        return Ok(Some(cache_obj));
    }
    let tmp_ll = unique_temp_path(&format!("kova_pure_{}", tag), "ll");
    let tmp_o = unique_temp_path(&format!("kova_pure_{}", tag), "o");
    fs::write(&tmp_ll, ir_src)
        .map_err(|e| format!("failed to write Pure-Taut RT IR ({}): {e}", tag))?;
    let mut cmd = Command::new("clang");
    cmd.args(["-O2", "-c", "-Wno-override-module"]);
    if !cfg!(windows) {
        cmd.args(["-fPIC", "-ffunction-sections", "-fdata-sections"]);
    }
    let out = match cmd.arg(&tmp_ll).arg("-o").arg(&tmp_o).output() {
        Ok(o) => o,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let _ = fs::remove_file(&tmp_ll);
            return Ok(None);
        }
        Err(e) => {
            let _ = fs::remove_file(&tmp_ll);
            return Err(format!("failed to invoke `clang` for Pure-Taut RT ({}): {e}", tag));
        }
    };
    let _ = fs::remove_file(&tmp_ll);
    if !out.status.success() {
        let _ = fs::remove_file(&tmp_o);
        return Err(format!(
            "compiling Pure-Taut RT IR ({}) for Kova failed:\n{}",
            tag,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let _ = fs::rename(&tmp_o, &cache_obj);
    if cache_obj.is_file() {
        Ok(Some(cache_obj))
    } else {
        Ok(Some(tmp_o))
    }
}

pub(crate) fn ensure_kova_taut_rt_bridge_objs() -> Result<Vec<PathBuf>, String> {
    let want_pure_taut = env::var("TAUT_RT_LEGACY_C_PAL").as_deref() != Ok("1");
    let mut pure_objs: Vec<PathBuf> = Vec::new();
    let mut use_pure_taut = false;
    if want_pure_taut {
        let pal_pair: (&str, &str) = if cfg!(target_os = "macos") {
            ("pal_darwin", taut_rt_src::RT_PAL_DARWIN_LLVM_IR_SRC)
        } else if cfg!(windows) {
            ("pal_windows", taut_rt_src::RT_PAL_WINDOWS_LLVM_IR_SRC)
        } else {
            ("pal_linux", taut_rt_src::RT_PAL_LINUX_LLVM_IR_SRC)
        };
        if let Some(core_o) =
            compile_cached_pure_taut_ir_obj("core_abi", taut_rt_src::RT_CORE_ABI_LLVM_IR_SRC)?
        {
            if let Some(sync_o) =
                compile_cached_pure_taut_ir_obj("sync_abi", taut_rt_src::RT_SYNC_ABI_LLVM_IR_SRC)?
            {
                if let Some(pal_o) = compile_cached_pure_taut_ir_obj(pal_pair.0, pal_pair.1)? {
                    pure_objs.push(core_o);
                    pure_objs.push(sync_o);
                    pure_objs.push(pal_o);
                    use_pure_taut = true;
                }
            }
        }
    }

    let base_rt = taut_rt_src::taut_aot_runtime_c();
    let sys_core = taut_rt_src::taut_aot_systems_core_c();
    let sync_c = taut_rt_src::SYNC_C_SRC;
    let net_c = taut_rt_src::NET_C_SRC;
    let os_c = taut_rt_src::OS_C_SRC;
    let simd_c = taut_rt_src::SIMD_RT_C_SRC;

    let mut bh = Sha256::new();
    bh.update(b"kova_taut_perceus_bridge_v13\0");
    bh.update(if use_pure_taut { b"pure\0" } else { b"legc\0" });
    bh.update(base_rt.as_bytes());
    bh.update(sys_core.as_bytes());
    bh.update(sync_c.as_bytes());
    bh.update(net_c.as_bytes());
    bh.update(os_c.as_bytes());
    bh.update(simd_c.as_bytes());
    bh.update(KOVA_TAUT_RT_BRIDGE_EXT_C.as_bytes());
    let bdig = bh.finalize();
    let btag: String = bdig[..8].iter().map(|b| format!("{:02x}", b)).collect();
    let cache_obj = env::temp_dir().join(format!("kova_taut_perceus_bridge_v13_{}.o", btag));
    if !cache_obj.is_file() {
        let tmp_c = unique_temp_path("kova_rt_bridge", "c");
        let tmp_o = unique_temp_path("kova_rt_bridge", "o");
        let mut full_c = String::with_capacity(
            base_rt.len()
                + sys_core.len()
                + sync_c.len()
                + net_c.len()
                + os_c.len()
                + simd_c.len()
                + KOVA_TAUT_RT_BRIDGE_EXT_C.len()
                + 512,
        );
        if use_pure_taut {
            full_c.push_str(
                "#define TAUT_RT_PURE_TAUT_CORE 1\n#define TAUT_RT_PURE_TAUT_SYNC 1\n#define TAUT_RT_PURE_TAUT_PAL 1\n",
            );
        }
        full_c.push_str("#define TAUT_THREAD_SAFE 1\n#define TAUT_USE_SYNC 1\n");
        full_c.push_str(base_rt);
        full_c.push_str("\n#undef TAUT_PORTABLE_CORE_INCLUDED\n");
        full_c.push_str(sys_core);
        full_c.push_str(sync_c);
        full_c.push_str(net_c);
        full_c.push_str(os_c);
        full_c.push_str(simd_c);
        full_c.push_str(KOVA_TAUT_RT_BRIDGE_EXT_C);
        fs::write(&tmp_c, full_c).map_err(|e| format!("failed to write Kova RT bridge C: {e}"))?;
        let mut cc_cmd = Command::new(host_c_compiler());
        cc_cmd.args(["-O2", "-c", "-Wno-unused-function", "-Wno-unused-parameter"]);
        if !cfg!(windows) {
            cc_cmd.args(["-fPIC", "-ffunction-sections", "-fdata-sections"]);
        }
        let out = cc_cmd
            .arg(&tmp_c)
            .arg("-o")
            .arg(&tmp_o)
            .output()
            .map_err(|e| format!("failed to compile Kova Perceus RT bridge: {e}"))?;
        let _ = fs::remove_file(&tmp_c);
        if !out.status.success() {
            let _ = fs::remove_file(&tmp_o);
            return Err(format!(
                "compiling Kova Perceus RT bridge failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        let _ = fs::rename(&tmp_o, &cache_obj);
        if !cache_obj.is_file() {
            let mut objs = vec![tmp_o];
            objs.extend(pure_objs);
            return Ok(objs);
        }
    }
    let mut objs = vec![cache_obj];
    objs.extend(pure_objs);
    Ok(objs)
}

fn ensure_kova_taut_http_bridge_obj() -> Result<PathBuf, String> {
    let cache_obj = env::temp_dir().join("kova_taut_http_bridge_v6.o");
    if cache_obj.is_file() {
        return Ok(cache_obj);
    }
    let tmp_c = unique_temp_path("kova_http_bridge", "c");
    let tmp_o = unique_temp_path("kova_http_bridge", "o");
    let mut full_c = String::with_capacity(taut_rt_src::HTTP_C_SRC.len() + 1024);
    full_c.push_str(
        "#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include <string.h>\n\
         typedef struct { int64_t rc; int64_t tag; int64_t len; int64_t cap; uint64_t rc_mask; int64_t fields[]; } TautObj;\n\
         extern int64_t taut_text_new(int64_t ptr, int64_t len);\n\
         extern int64_t taut_bytes_new(int64_t cap);\n\
         extern int64_t taut_bytes_push(int64_t h, int64_t b);\n\
         extern void taut_rc_dec(int64_t h);\n\
         extern void taut_sched_enter_blocking(void);\n\
         extern void taut_sched_exit_blocking(void);\n\
         #define TAUT_ENTER_BLOCKING() taut_sched_enter_blocking()\n\
         #define TAUT_EXIT_BLOCKING() taut_sched_exit_blocking()\n",
    );
    full_c.push_str(taut_rt_src::HTTP_C_SRC);
    fs::write(&tmp_c, full_c).map_err(|e| format!("failed to write Kova HTTP bridge C: {e}"))?;
    let mut cc_cmd = Command::new(host_c_compiler());
    cc_cmd.args(["-O2", "-c", "-Wno-unused-function", "-Wno-unused-parameter"]);
    if !cfg!(windows) {
        cc_cmd.args(["-ffunction-sections", "-fdata-sections"]);
    }
    let out = cc_cmd
        .arg(&tmp_c)
        .arg("-o")
        .arg(&tmp_o)
        .output()
        .map_err(|e| format!("failed to compile Kova HTTP RT bridge: {e}"))?;
    let _ = fs::remove_file(&tmp_c);
    if !out.status.success() {
        let _ = fs::remove_file(&tmp_o);
        return Err(format!(
            "compiling Kova HTTP RT bridge failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let _ = fs::rename(&tmp_o, &cache_obj);
    if cache_obj.is_file() {
        Ok(cache_obj)
    } else {
        Ok(tmp_o)
    }
}
