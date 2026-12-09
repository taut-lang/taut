//! Kova CLI Toolchain Driver: locates `kova`, invokes `kova compile` / `kova jit`,
//! and links tiny C11 host entry/print shims when producing standalone host executables.

use super::lower::{KirEmitOptions, emit_kir_from_mir};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use taut_mir::MirProgram;
use taut_syntax::Program;
use taut_verify::CheckReport;

/// Lower a verified Taut AST `Program` through interface/for-loop/print desugaring into SSA MIR
/// ready for Kova KIR emission.
pub fn prepare_ssa_mir_for_kova(prog: &Program, report: &CheckReport) -> Result<MirProgram, String> {
    let gpu_analysis = report.mir.gpu_analysis();
    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        prog,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
        |p| taut_gpu::gpu_shader::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    Ok(taut_mir::lower_program_to_ssa_mir(
        &prepared.program,
        &report.mir.to_mir_hints(),
    ))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KovaOutputKind {
    Executable,
    Object,
}

#[derive(Debug, Clone)]
pub struct KovaTarget {
    pub kova_name: &'static str,
    pub display_name: &'static str,
    pub obj_ext: &'static str,
    pub is_wasm: bool,
    pub is_host_linkable: bool,
}

#[derive(Debug, Clone)]
pub struct KovaBuildOptions {
    pub module_name: String,
    pub opt_level: String,
    pub checked_overflow: bool,
    pub output_kind: KovaOutputKind,
    pub target_spec: Option<String>,
    pub emit_kir_path: Option<PathBuf>,
    pub print_return_value: bool,
}

impl Default for KovaBuildOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            opt_level: "O2".to_string(),
            checked_overflow: true,
            output_kind: KovaOutputKind::Executable,
            target_spec: None,
            emit_kir_path: None,
            print_return_value: false,
        }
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
    pub kova_compile_ms: f64,
    pub link_ms: f64,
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
            is_host_linkable: cfg!(all(target_os = "macos", target_arch = "aarch64")),
        }),
        "aarch64-linux" | "linux-arm64" | "linux-aarch64" | "aarch64-unknown-linux-gnu" => {
            Ok(KovaTarget {
                kova_name: "aarch64-linux",
                display_name: "aarch64-linux (ELF64)",
                obj_ext: "o",
                is_wasm: false,
                is_host_linkable: cfg!(all(target_os = "linux", target_arch = "aarch64")),
            })
        }
        "x86_64" | "x86_64-linux" | "linux-x86_64" | "linux-x64" | "x86_64-unknown-linux-gnu" => {
            Ok(KovaTarget {
                kova_name: "x86_64-linux",
                display_name: "x86_64-linux (ELF64)",
                obj_ext: "o",
                is_wasm: false,
                is_host_linkable: cfg!(all(target_os = "linux", target_arch = "x86_64")),
            })
        }
        "x86_64-windows" | "win64" | "windows-x86_64" | "windows-x64"
        | "x86_64-pc-windows-msvc" => Ok(KovaTarget {
            kova_name: "x86_64-windows",
            display_name: "x86_64-windows (PE-COFF .obj)",
            obj_ext: "obj",
            is_wasm: false,
            is_host_linkable: cfg!(all(target_os = "windows", target_arch = "x86_64")),
        }),
        "riscv32" | "riscv32im" | "esp32c3" => Ok(KovaTarget {
            kova_name: "riscv32",
            display_name: "riscv32im (ELF32)",
            obj_ext: "o",
            is_wasm: false,
            is_host_linkable: false,
        }),
        "xtensa" | "xtensa-esp32" | "esp32s3" => Ok(KovaTarget {
            kova_name: "xtensa",
            display_name: "xtensa-esp32s3 (ELF32)",
            obj_ext: "o",
            is_wasm: false,
            is_host_linkable: false,
        }),
        "wasm32" | "wasm" | "wasm32-unknown-unknown" => Ok(KovaTarget {
            kova_name: "wasm32",
            display_name: "wasm32 (Ring 2 WebAssembly v1)",
            obj_ext: "wasm",
            is_wasm: true,
            is_host_linkable: false,
        }),
        other => Err(format!(
            "unsupported `--backend kova` target `{}` (supported: aarch64, aarch64-linux, x86_64-linux, x86_64-windows, riscv32, xtensa, wasm32)",
            other
        )),
    }
}

fn kova_opt_flag(opt_level: &str) -> Option<&'static str> {
    match opt_level.trim() {
        "O0" | "-O0" => None,
        "Oz" | "-Oz" | "Os" | "-Os" => Some("-Oz"),
        _ => Some("-O2"),
    }
}

fn build_c_entry_shim(entry_returns_unit: bool, entry_returns_bool: bool, print_ret: bool) -> String {
    let mut c = String::from(
        "#include <stdint.h>\n\
         #include <stdio.h>\n\
         #include <stdbool.h>\n\n\
         void kova_rt_println_i64(int64_t v) { printf(\"%lld\\n\", (long long)v); }\n\
         void kova_rt_print_i64(int64_t v) { printf(\"%lld\", (long long)v); }\n\
         void kova_rt_println_bool(bool v) { printf(\"%s\\n\", v ? \"true\" : \"false\"); }\n\
         void kova_rt_print_bool(bool v) { printf(\"%s\", v ? \"true\" : \"false\"); }\n\n",
    );
    if entry_returns_unit {
        c.push_str("extern void taut_main(void);\nint main(void) {\n    taut_main();\n");
        if print_ret {
            c.push_str("    printf(\"main() => 0\\n\");\n");
        }
        c.push_str("    return 0;\n}\n");
    } else if entry_returns_bool {
        c.push_str("extern bool taut_main(void);\nint main(void) {\n    bool r = taut_main();\n");
        if print_ret {
            c.push_str("    printf(\"main() => %d\\n\", r ? 1 : 0);\n    return 0;\n}\n");
        } else {
            c.push_str("    return r ? 0 : 1;\n}\n");
        }
    } else {
        c.push_str("extern int64_t taut_main(void);\nint main(void) {\n    int64_t r = taut_main();\n");
        if print_ret {
            c.push_str("    printf(\"main() => %lld\\n\", (long long)r);\n    return 0;\n}\n");
        } else {
            c.push_str("    return (int)r;\n}\n");
        }
    }
    c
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
    let kova_bin = find_kova_binary()?;
    let target = map_target_to_kova(opts.target_spec.as_deref(), out_path)?;
    let wants_exec = opts.output_kind == KovaOutputKind::Executable && !target.is_wasm;
    if wants_exec && !target.is_host_linkable {
        return Err(format!(
            "`--backend kova` cross-target `{}` emits relocatable object/wasm artifacts; pass `--lib obj` (or `-o out.{}`)",
            target.display_name, target.obj_ext
        ));
    }

    let has_main = mir.functions.iter().any(|f| f.name == "main");
    let emit_opts = KirEmitOptions {
        module_name: opts.module_name.clone(),
        checked_overflow: opts.checked_overflow,
        rename_main_for_c_entry: wants_exec && has_main,
        root_fns: if wants_exec && has_main {
            Some(vec!["main".to_string()])
        } else {
            None
        },
    };

    let t_kir = Instant::now();
    let kir = emit_kir_from_mir(mir, &emit_opts)?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;

    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("failed to create dir: {e}"))?;
        }
    }

    let (kir_path, remove_kir) = match &opts.emit_kir_path {
        Some(p) => {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = fs::create_dir_all(parent);
                }
            }
            fs::write(p, &kir.kir_text).map_err(|e| format!("failed to write KIR `{}`: {e}", p.display()))?;
            (p.clone(), false)
        }
        None => {
            let p = unique_temp_path(&opts.module_name, "kir");
            fs::write(&p, &kir.kir_text).map_err(|e| format!("failed to write temp KIR: {e}"))?;
            (p, true)
        }
    };

    let obj_path = if wants_exec {
        unique_temp_path(&opts.module_name, target.obj_ext)
    } else {
        out_path.to_path_buf()
    };

    let t_kova = Instant::now();
    let mut kova_cmd = Command::new(&kova_bin);
    kova_cmd
        .arg("compile")
        .arg(&kir_path)
        .arg(target.kova_name)
        .arg(&obj_path);
    if let Some(flag) = kova_opt_flag(&opts.opt_level) {
        kova_cmd.arg(flag);
    }
    let kova_out = kova_cmd
        .output()
        .map_err(|e| format!("failed to execute `{}`: {e}", kova_bin.display()))?;
    let kova_compile_ms = t_kova.elapsed().as_secs_f64() * 1000.0;
    if remove_kir {
        let _ = fs::remove_file(&kir_path);
    }
    if !kova_out.status.success() {
        let _ = fs::remove_file(&obj_path);
        return Err(format!(
            "`kova compile` failed (exit {:?}):\n{}\n{}",
            kova_out.status.code(),
            String::from_utf8_lossy(&kova_out.stdout),
            String::from_utf8_lossy(&kova_out.stderr)
        ));
    }

    let mut link_ms = 0.0;
    if wants_exec {
        if !has_main {
            let _ = fs::remove_file(&obj_path);
            return Err("`--backend kova` executable build requires a `main` function (use `--lib obj` for libraries)".to_string());
        }
        let shim_c = unique_temp_path(&opts.module_name, "c");
        fs::write(
            &shim_c,
            build_c_entry_shim(
                kir.entry_returns_unit,
                kir.entry_returns_bool,
                opts.print_return_value,
            ),
        )
        .map_err(|e| format!("failed to write Kova C entry shim: {e}"))?;

        let t_link = Instant::now();
        let cc_bin = if env::var("CC").is_ok() {
            env::var("CC").unwrap()
        } else {
            "cc".to_string()
        };
        let link_out = Command::new(&cc_bin)
            .args(["-O2", "-Wall", "-Werror"])
            .arg(&shim_c)
            .arg(&obj_path)
            .arg("-o")
            .arg(out_path)
            .output()
            .map_err(|e| format!("failed to invoke linker `{cc_bin}`: {e}"))?;
        link_ms = t_link.elapsed().as_secs_f64() * 1000.0;
        let _ = fs::remove_file(&shim_c);
        let _ = fs::remove_file(&obj_path);
        if !link_out.status.success() {
            return Err(format!(
                "linking Kova object with `{cc_bin}` failed:\n{}",
                String::from_utf8_lossy(&link_out.stderr)
            ));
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
        kova_compile_ms,
        link_ms,
    })
}

pub fn run_mir_with_kova(
    mir: &MirProgram,
    module_name: &str,
    checked_overflow: bool,
) -> Result<KovaRunResult, String> {
    let kova_bin = find_kova_binary()?;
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
        },
    )?;
    let kir_emit_ms = t_kir.elapsed().as_secs_f64() * 1000.0;

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) && kir_pure.extern_fns.is_empty() {
        let kir_path = unique_temp_path(module_name, "kir");
        fs::write(&kir_path, &kir_pure.kir_text)
            .map_err(|e| format!("failed to write temp KIR: {e}"))?;
        let t_exec = Instant::now();
        let out = Command::new(&kova_bin)
            .args(["jit", kir_path.to_str().unwrap(), "main"])
            .output()
            .map_err(|e| format!("failed to invoke `{}`: {e}", kova_bin.display()))?;
        let kova_exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
        let _ = fs::remove_file(&kir_path);
        if !out.status.success() {
            return Err(format!(
                "`kova jit` failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        // Parse `JIT @main -> (VAL)  (...)`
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

    // Fallback when external print calls are present or non-Apple-Silicon host: compile + link + run!
    let tmp_bin = unique_temp_path(module_name, "bin");
    let build_opts = KovaBuildOptions {
        module_name: module_name.to_string(),
        opt_level: "O2".to_string(),
        checked_overflow,
        output_kind: KovaOutputKind::Executable,
        target_spec: None,
        emit_kir_path: None,
        print_return_value: true,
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
