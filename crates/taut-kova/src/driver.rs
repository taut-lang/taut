//! Kova CLI Toolchain Driver: locates `kova`, invokes `kova compile` / `kova jit`,
//! and links tiny C11 host entry/print shims when producing standalone host executables.

pub use super::driver_bridge::build_test_harness_with_kova;
pub(crate) use super::driver_bridge::{
    build_c_entry_stub, ensure_kova_taut_http_bridge_obj, ensure_kova_taut_rt_bridge_objs,
};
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

pub(crate) fn kova_opt_flag(opt_level: &str) -> Option<&'static str> {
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

