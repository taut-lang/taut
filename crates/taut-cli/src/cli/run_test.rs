use super::common::{load_and_parse, verify_program_cached};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "jit")]
use taut_codegen::JitProgram;
use taut_pkg::{discover_test_packages, load_program_for_test};
use taut_syntax::{Item, Program};

static NEXT_COV_TMP_ID: AtomicU64 = AtomicU64::new(0);

fn alloc_cov_tmp_path() -> PathBuf {
    let id = NEXT_COV_TMP_ID.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("taut_cov_counts_{}_{}.txt", std::process::id(), id))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ExecBackend {
    Auto,
    Jit,
    Aot,
    Mir,
    Kova,
}

impl ExecBackend {
    pub(crate) fn parse(s: &str) -> Result<Self, String> {
        match s {
            "auto" => Ok(Self::Auto),
            "jit" => Ok(Self::Jit),
            "aot" => Ok(Self::Aot),
            "mir" => Ok(Self::Mir),
            "kova" => Ok(Self::Kova),
            other => Err(format!(
                "unknown backend `{}` (expected `auto`, `jit`, `aot`, `mir`, or `kova`)",
                other
            )),
        }
    }
}

fn prepare_mir_for_exec(
    prog: &Program,
    report: &taut_verify::CheckReport,
) -> Result<taut_mir::MirProgram, String> {
    let gpu_analysis = report.mir.gpu_analysis();
    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        prog,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
        |p| taut_lower::gpu_bridge::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    Ok(taut_mir::lower_program_to_ssa_mir(
        &prepared.program,
        &report.mir.to_mir_hints(),
    ))
}

fn format_mir_return_value(val: &taut_mir::MirValue) -> String {
    match val {
        taut_mir::MirValue::Int(n) => n.to_string(),
        taut_mir::MirValue::Bool(b) => if *b { "1" } else { "0" }.to_string(),
        taut_mir::MirValue::Float(x) => format!("{}", x),
        taut_mir::MirValue::Text(s) => s.clone(),
        taut_mir::MirValue::Unit => "0".to_string(),
        other => other.format_taut_expr(),
    }
}

fn run_via_mir(prog: &Program, report: &taut_verify::CheckReport) -> ExitCode {
    let mir = match prepare_mir_for_exec(prog, report) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("MIR lowering error: {}", e);
            return ExitCode::from(1);
        }
    };
    // Upfront static eligibility check BEFORE executing a single statement!
    if let Err(reason) = taut_mir::check_mir_exec_eligibility(&mir, "main") {
        eprintln!(
            "error: `--backend=mir` cannot execute this program (rejected upfront before execution): {}",
            reason
        );
        return ExitCode::from(1);
    }
    println!(
        "Verified ({} proofs) & MIR-lowered {} function(s) -> executing main()...",
        report.proofs.len(),
        mir.functions.len()
    );
    let (res, lines) = taut_mir::eval_mir_fn_with_output_or_err(&mir, "main", &[]);
    for line in lines {
        println!("{}", line);
    }
    match res {
        Ok(val) => {
            println!("main() => {}", format_mir_return_value(&val));
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("runtime error: {}", e);
            ExitCode::from(1)
        }
    }
}

fn parse_cli_opt_level(raw: &str, backend: ExecBackend) -> Result<String, String> {
    let norm = raw.trim().trim_start_matches('-');
    if backend == ExecBackend::Kova {
        match norm {
            "O0" => Ok("O0".to_string()),
            "O2" => Ok("O2".to_string()),
            "O3" => Ok("O3".to_string()),
            "Oz" | "Os" => Ok("Oz".to_string()),
            _ => Err(format!(
                "unsupported `--opt` level `{}` for `--backend kova` (supported: `O0`, `O2`, `O3`, `Oz`, `Os`)",
                raw
            )),
        }
    } else {
        match norm {
            "O0" | "O1" | "O2" | "O3" | "Oz" | "Os" => Ok(norm.to_string()),
            _ => Err(format!(
                "unsupported `--opt` level `{}` (supported: `O0`, `O1`, `O2`, `O3`, `Oz`, `Os`)",
                raw
            )),
        }
    }
}

fn kova_opt_level_from_env(override_opt: Option<&str>, default: &str) -> String {
    let raw = override_opt
        .map(str::to_string)
        .or_else(|| std::env::var("TAUT_KOVA_OPT").ok())
        .unwrap_or_else(|| default.to_string());
    let norm = raw.trim().trim_start_matches('-');
    // Exact parity with `taut_kova::driver::kova_opt_flag` & `ffi_bridge::kova_opt_level_to_id`.
    match norm {
        "O0" => "O0".to_string(),
        "O2" => "O2".to_string(),
        "O3" => "O3".to_string(),
        "Oz" | "Os" => "Oz".to_string(),
        _ => default.to_string(),
    }
}

fn run_via_kova(
    prog: &Program,
    report: &taut_verify::CheckReport,
    file: &str,
    program_args: &[String],
    unchecked_overflow: bool,
    opt_override: Option<&str>,
) -> ExitCode {
    let stem = Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("taut_run");
    let checked_overflow = !unchecked_overflow
        && std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1");
    let opt_level = if let Some(raw) = opt_override {
        match parse_cli_opt_level(raw, ExecBackend::Kova) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(2);
            }
        }
    } else {
        kova_opt_level_from_env(None, "O2")
    };
    let cache_dir = taut_syntax::cache::build_cache_dir();
    let base_build_opts = taut_kova::KovaBuildOptions {
        module_name: stem.to_string(),
        opt_level,
        checked_overflow,
        output_kind: taut_kova::KovaOutputKind::Executable,
        print_return_value: true,
        force_run_stats_main: true,
        build_cache_dir: Some(cache_dir),
        ..Default::default()
    };
    let fastbin_entry = taut_kova::resolve_pre_mir_fastbin_entry(
        prog,
        report,
        &base_build_opts,
        Path::new(stem),
    )
    .ok()
    .flatten();
    if let Some(entry) = &fastbin_entry
        && entry.cache_path.is_file()
    {
        taut_syntax::cache::touch_if_stale(&entry.cache_path);
        let t_run = std::time::Instant::now();
        println!(
            "Verified ({} proofs) & Kova-ready (AOT-cached, kir=0.00ms, compile=0.00ms) -> executing main()...",
            report.proofs.len()
        );
        let status = Command::new(&entry.cache_path).args(program_args).status();
        let _ = t_run;
        return match status {
            Ok(st) if st.success() => ExitCode::SUCCESS,
            Ok(st) => {
                eprintln!("runtime error: process exited with status {}", st);
                ExitCode::from(1)
            }
            Err(e) => {
                eprintln!(
                    "runtime error: failed to launch `{}`: {}",
                    entry.cache_path.display(),
                    e
                );
                ExitCode::from(1)
            }
        };
    }

    let (mir, meta) = match taut_kova::prepare_ssa_mir_and_meta_for_kova(prog, report, None) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("Kova MIR lowering error: {}", e);
            return ExitCode::from(1);
        }
    };
    // Pure zero-IO zero-arg scalar programs on Apple Silicon can use zero-linker MAP_JIT;
    // any program with `program_args` or runtime/extern calls compiles & populates the pre-MIR
    // Kova fastbin cache so subsequent `taut run --backend kova` invocations execute in ~6ms!
    let try_cached_aot = !program_args.is_empty()
        || !cfg!(all(target_os = "macos", target_arch = "aarch64"))
        || !prog.items.iter().all(|it| !matches!(it, taut_syntax::Item::ExternFn(_)))
        || fastbin_entry.is_some();
    if try_cached_aot {
        let bin_path = std::env::temp_dir().join(format!(
            "taut_kova_run_{}_{}{}",
            stem,
            std::process::id(),
            if cfg!(target_os = "windows") { ".exe" } else { "" }
        ));
        let mut build_opts = base_build_opts;
        build_opts.meta = Some(meta);
        let art = match taut_kova::compile_mir_with_kova(&mir, &bin_path, &build_opts) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("Kova build error: {}", e);
                return ExitCode::from(1);
            }
        };
        let mut cleanup_tmp = true;
        let run_path = if let Some(entry) = &fastbin_entry {
            taut_kova::store_pre_mir_fastbin(entry, &bin_path, &art);
            if entry.cache_path.is_file() {
                let _ = fs::remove_file(&bin_path);
                cleanup_tmp = false;
                entry.cache_path.clone()
            } else {
                bin_path.clone()
            }
        } else {
            bin_path.clone()
        };
        println!(
            "Verified ({} proofs) & Kova-ready (AOT-link, kir={:.2}ms, compile={:.2}ms) -> executing main()...",
            report.proofs.len(),
            art.kir_emit_ms,
            art.kova_compile_ms + art.link_ms
        );
        let status = Command::new(&run_path).args(program_args).status();
        if cleanup_tmp {
            let _ = fs::remove_file(&bin_path);
        }
        return match status {
            Ok(st) if st.success() => ExitCode::SUCCESS,
            Ok(st) => {
                eprintln!("runtime error: process exited with status {}", st);
                ExitCode::from(1)
            }
            Err(e) => {
                eprintln!("runtime error: failed to launch `{}`: {}", run_path.display(), e);
                ExitCode::from(1)
            }
        };
    }
    match taut_kova::run_mir_with_kova_with_meta_and_args(
        &mir,
        stem,
        checked_overflow,
        Some(meta),
        program_args,
    ) {
        Ok(res) => {
            let mode = if res.used_map_jit { "MAP_JIT" } else { "AOT-link" };
            println!(
                "Verified ({} proofs) & Kova-ready ({}, kir={:.2}ms, exec={:.2}ms) -> executing main()...",
                report.proofs.len(),
                mode,
                res.kir_emit_ms,
                res.kova_exec_ms
            );
            print!("{}", res.stdout);
            if res.exit_code == 0 {
                ExitCode::SUCCESS
            } else {
                eprintln!("runtime error: process exited with code {}", res.exit_code);
                ExitCode::from(1)
            }
        }
        Err(e) => {
            eprintln!("Kova execution error: {}", e);
            ExitCode::from(1)
        }
    }
}

fn program_has_c_src(prog: &Program) -> bool {
    let host_os = if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    };
    prog.items.iter().any(|item| {
        let attrs = match item {
            Item::ExternFn(ef) => Some(&ef.attrs),
            Item::Fn(f) => Some(&f.attrs),
            _ => None,
        };
        attrs.is_some_and(|a| !taut_syntax::layout::extract_c_sources_for_os(a, host_os).is_empty())
    })
}

fn run_via_aot(
    prog: &Program,
    report: &taut_verify::CheckReport,
    program_args: &[String],
    unchecked_overflow: bool,
    opt_override: Option<&str>,
) -> ExitCode {
    if !taut_llvm::llvm_aot::has_clang() {
        eprintln!(
            "error: `--backend=aot` requires `clang` on PATH (install LLVM/clang, or run with `--backend=jit` / `--backend=mir` for pure programs)."
        );
        return ExitCode::from(1);
    }
    let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
    opts.opt_level = opt_override.unwrap_or("O0").into();
    opts.checked_overflow = !unchecked_overflow
        && std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1");
    opts.force_run_stats_main = true;
    opts.build_cache_dir = Some(taut_syntax::cache::build_cache_dir());
    opts.apply_verified_mir(&report.mir);
    let (bin_path, is_temp, art) = match taut_llvm::llvm_aot::compile_cached_exec_path(prog, &opts) {
        Ok(res) => res,
        Err(e) => {
            eprintln!("AOT build error: {}", e);
            return ExitCode::from(1);
        }
    };
    println!(
        "Verified ({} proofs) & AOT-ready (opt={}, cache={}/{}) -> executing main()...",
        report.proofs.len(),
        art.opt_level,
        art.cached_objects,
        art.cached_objects + art.compiled_objects
    );
    let status = Command::new(&bin_path).args(program_args).status();
    if is_temp {
        let _ = fs::remove_file(&bin_path);
    }
    match status {
        Ok(st) if st.success() => ExitCode::SUCCESS,
        Ok(st) => {
            eprintln!("runtime error: process exited with status {}", st);
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("runtime error: failed to launch `{}`: {}", bin_path.display(), e);
            ExitCode::from(1)
        }
    }
}

pub(crate) fn cmd_run(args: &[String]) -> ExitCode {
    const USAGE: &str =
        "usage: taut run [--backend auto|jit|aot|mir|kova] [--opt O0|O2|O3|Oz] <file.taut|pkg_dir> [-- <program-args...>]";
    let mut file_opt: Option<&str> = None;
    let mut backend = ExecBackend::Auto;
    let mut unchecked_overflow = false;
    let mut opt_override: Option<String> = None;
    let mut program_args: &[String] = &[];
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--" => {
                program_args = &args[i + 1..];
                break;
            }
            "--backend" => {
                if i + 1 < args.len() {
                    match ExecBackend::parse(&args[i + 1]) {
                        Ok(b) => backend = b,
                        Err(e) => {
                            eprintln!("error: {}", e);
                            return ExitCode::from(2);
                        }
                    }
                    i += 2;
                } else {
                    eprintln!("error: `--backend` requires a value (`auto`, `jit`, `aot`, `mir`, or `kova`)");
                    return ExitCode::from(2);
                }
            }
            s if s.starts_with("--backend=") => {
                match ExecBackend::parse(&s["--backend=".len()..]) {
                    Ok(b) => backend = b,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }
            "--opt" => {
                if i + 1 < args.len() {
                    opt_override = Some(args[i + 1].clone());
                    i += 2;
                } else {
                    eprintln!("error: `--opt` requires a level (`O0`, `O2`, `O3`, `Oz`, or `Os`)");
                    return ExitCode::from(2);
                }
            }
            s if s.starts_with("--opt=") => {
                opt_override = Some(s["--opt=".len()..].to_string());
                i += 1;
            }
            "--unchecked-overflow" => {
                unchecked_overflow = true;
                i += 1;
            }
            "-h" | "--help" => {
                if file_opt.is_some() {
                    // Per DECISIONS.md (`taut run <file> --help` forwards to user program argv).
                    program_args = &args[i..];
                    break;
                }
                println!("{}", USAGE);
                return ExitCode::SUCCESS;
            }
            other if !other.starts_with('-') && file_opt.is_none() => {
                file_opt = Some(other);
                i += 1;
            }
            other => {
                eprintln!("unknown option `{}` for `taut run`", other);
                eprintln!("{}", USAGE);
                return ExitCode::from(2);
            }
        }
    }
    let opt_override = match opt_override {
        Some(raw) => match parse_cli_opt_level(&raw, backend) {
            Ok(norm) => Some(norm),
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(2);
            }
        },
        None => None,
    };
    let Some(file) = file_opt else {
        eprintln!("{}", USAGE);
        return ExitCode::from(2);
    };
    let prog = match load_and_parse(file) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    // Fail-Closed: verify BEFORE compiling/executing native machine code!
    let (report, _cache_hit) = verify_program_cached(&prog);
    if !report.ok {
        eprintln!("FAIL-CLOSED: verification failed for `{}`; refusing to execute.", file);
        for d in &report.diagnostics {
            eprintln!("  error[{}] line {}: {}", d.code, d.span.line, d.message);
            for n in &d.notes {
                eprintln!("    note: {}", n);
            }
        }
        return ExitCode::from(1);
    }

    match backend {
        ExecBackend::Mir => return run_via_mir(&prog, &report),
        ExecBackend::Aot => {
            return run_via_aot(&prog, &report, program_args, unchecked_overflow, opt_override.as_deref());
        }
        ExecBackend::Kova => {
            return run_via_kova(&prog, &report, file, program_args, unchecked_overflow, opt_override.as_deref());
        }
        ExecBackend::Auto => {
            if program_has_c_src(&prog) {
                eprintln!(
                    "note: `{}` declares `@ffi.c_src(...)` companion C sources; executing via `--backend=aot` to compile & link them.",
                    file
                );
                return run_via_aot(&prog, &report, program_args, unchecked_overflow, opt_override.as_deref());
            }
            // DEF-78: When program CLI args are forwarded (`taut run <file> -- <args...>`), execute
            // as an isolated child process so OS `argv` (`_NSGetArgv`/`/proc/self/cmdline`/`__p___argv`)
            // delivers clean user arguments without `taut`'s own process argv prefix.
            if !program_args.is_empty() {
                if taut_llvm::llvm_aot::has_clang() {
                    return run_via_aot(&prog, &report, program_args, unchecked_overflow, opt_override.as_deref());
                }
                if taut_kova::is_kova_available() {
                    return run_via_kova(&prog, &report, file, program_args, unchecked_overflow, opt_override.as_deref());
                }
            }
            #[cfg(not(feature = "jit"))]
            {
                if let Ok(mir) = prepare_mir_for_exec(&prog, &report) {
                    if taut_mir::check_mir_exec_eligibility(&mir, "main").is_ok() {
                        return run_via_mir(&prog, &report);
                    }
                }
                return run_via_aot(&prog, &report, program_args, unchecked_overflow, opt_override.as_deref());
            }
        }
        ExecBackend::Jit => {
            if program_has_c_src(&prog) {
                eprintln!(
                    "error: `--backend=jit` cannot link companion `@ffi.c_src(...)` C sources in `{}`; re-run with `--backend=aot` (or default `--backend=auto`).",
                    file
                );
                return ExitCode::from(1);
            }
        }
    }

    #[cfg(not(feature = "jit"))]
    {
        let _ = (&prog, &report, unchecked_overflow);
        eprintln!(
            "error: `taut run --backend=jit` requires the Cranelift `jit` feature (rebuild with `--features jit`, or use `--backend=aot` / `--backend=mir`)."
        );
        return ExitCode::from(1);
    }

    #[cfg(feature = "jit")]
    {
        let mut jit_prog = prog.clone();
        let gpu_analysis = report.mir.gpu_analysis();
        if let Err(e) = taut_lower::gpu_bridge::inline_embedded_gpu_shaders_with_analysis(
            &mut jit_prog,
            &gpu_analysis,
        ) {
            eprintln!("gpu shader inline error: {}", e);
            return ExitCode::from(1);
        }
        taut_rt::perceus::reset_stats();
        let checked_overflow = !unchecked_overflow
            && std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1");
        let main_root = [String::from("main")];
        let jit = match JitProgram::compile_with_proofs_and_roots(
            &jit_prog,
            Some(&report.mir.infallible_casts),
            report.verified_hir(),
            Some(&report.mir.proved_no_overflow),
            Some(&report.mir.proved_nonzero_divs),
            checked_overflow,
            Some(&main_root),
        ) {
            Ok(j) => j,
            Err(e) => {
                eprintln!("codegen error: {}", e);
                return ExitCode::from(1);
            }
        };
        println!(
            "Verified ({} proofs) & JIT-compiled {} function(s) (derived parsers: {:?}) -> executing main()...",
            report.proofs.len(),
            jit.compiled_fns.len(),
            jit.derived_parsers
        );
        let mut jit_cstrings: Vec<std::ffi::CString> = Vec::with_capacity(program_args.len() + 1);
        jit_cstrings.push(
            std::ffi::CString::new(file).unwrap_or_else(|_| std::ffi::CString::new("taut").unwrap()),
        );
        for a in program_args {
            jit_cstrings.push(
                std::ffi::CString::new(a.as_str())
                    .unwrap_or_else(|_| std::ffi::CString::new("").unwrap()),
            );
        }
        let mut jit_argv_ptrs: Vec<*mut std::ffi::c_char> = jit_cstrings
            .iter()
            .map(|c| c.as_ptr() as *mut std::ffi::c_char)
            .collect();
        unsafe {
            taut_rt::syscalls::taut_rt_set_args(
                jit_argv_ptrs.len() as std::ffi::c_int,
                jit_argv_ptrs.as_mut_ptr(),
            );
        }
        taut_rt::perceus::set_abort_on_host_error(true);
        let call_res = jit.call_0("main");
        taut_rt::perceus::set_abort_on_host_error(false);
        unsafe {
            taut_rt::syscalls::taut_rt_set_args(0, std::ptr::null_mut());
        }
        match call_res {
            Ok(val) => {
                let st = taut_rt::perceus::snapshot_stats();
                println!("main() => {}", val);
                if st.total_allocs > 0 || st.async_polls > 0 {
                    println!(
                        "Perceus/Async stats: allocs={}, unique_reuse_hits={}, cow_clones={}, live_objects={}, async_polls={}, async_suspends={}",
                        st.total_allocs,
                        st.reuse_hits,
                        st.cow_clones,
                        st.live_objects,
                        st.async_polls,
                        st.async_suspends
                    );
                }
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("runtime error: {}", e);
                ExitCode::from(1)
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_tests_via_kova(
    pkg: &Path,
    prog: Program,
    report: taut_verify::CheckReport,
    selected: &[String],
    check_leaks: bool,
    opt_override: Option<&str>,
    cov_out_file: Option<&Path>,
    total_passed: &mut usize,
    total_failed: &mut usize,
) {
    if !taut_kova::is_kova_available() {
        eprintln!(
            "FAIL `{}`: Kova backend unavailable (no static `libkova.a`, `libkova.dylib`, or `kova` binary found)",
            pkg.display()
        );
        *total_failed += selected.len();
        return;
    }
    let proofs_len = report.proofs.len();
    let (mir, meta, pkg_map) =
        match taut_kova::prepare_owned_ssa_mir_meta_and_pkgs_for_kova(prog, report, None) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("FAIL `{}` Kova MIR lowering error: {}", pkg.display(), e);
                *total_failed += selected.len();
                return;
            }
        };
    let stem = pkg
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("taut_test");
    let checked_overflow = std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1");
    let disk_cache_enabled = std::env::var("TAUT_NO_CACHE").as_deref() != Ok("1")
        && std::env::var("TAUT_NO_DISK_CACHE").as_deref() != Ok("1");
    let kova_opt = if let Some(raw) = opt_override {
        match parse_cli_opt_level(raw, ExecBackend::Kova) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("error: {}", e);
                *total_failed += selected.len();
                return;
            }
        }
    } else {
        kova_opt_level_from_env(None, "O0")
    };
    let opts = taut_kova::KovaBuildOptions {
        module_name: stem.to_string(),
        opt_level: kova_opt.clone(),
        checked_overflow,
        output_kind: taut_kova::KovaOutputKind::Executable,
        meta: Some(meta),
        pkg_map: if pkg_map.fn_packages.is_empty() {
            None
        } else {
            Some(pkg_map)
        },
        build_cache_dir: if disk_cache_enabled && cov_out_file.is_none() {
            Some(taut_syntax::cache::build_cache_dir())
        } else {
            None
        },
        ..Default::default()
    };
    let cov_suffix = if cov_out_file.is_some() { "_cov" } else { "" };
    let bin_path = std::env::temp_dir().join(format!(
        "taut_kova_test_bin_{}{}_{}",
        stem,
        cov_suffix,
        std::process::id()
    ));
    if let Err(e) = taut_kova::build_owned_test_harness_with_kova(mir, &bin_path, selected, opts) {
        eprintln!("FAIL `{}` Kova test build error: {}", pkg.display(), e);
        *total_failed += selected.len();
        return;
    }
    println!(
        "running {} test(s) in `{}` ({} proofs verified, backend=kova, opt={})",
        selected.len(),
        pkg.display(),
        proofs_len,
        kova_opt
    );
    let mut start_idx = 0usize;
    while start_idx < selected.len() {
        let mut cmd = Command::new(&bin_path);
        cmd.args(["--from", &start_idx.to_string()]);
        if let Some(cov_p) = cov_out_file {
            cmd.env("TAUT_COV_OUT", cov_p);
        }
        let out = match cmd.output() {
            Ok(o) => o,
            Err(e) => {
                eprintln!(
                    "  test {} ... FAILED (exec error: {})",
                    selected[start_idx], e
                );
                *total_failed += selected.len() - start_idx;
                break;
            }
        };
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut completed_up_to = start_idx;
        for line in stdout.lines() {
            if let Some(rest) = line.strip_prefix("@@TAUT_TEST_OK ") {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                if parts.len() == 4
                    && let (Ok(idx), Ok(us), Ok(allocs), Ok(live)) = (
                        parts[0].parse::<usize>(),
                        parts[1].parse::<i64>(),
                        parts[2].parse::<i64>(),
                        parts[3].parse::<i64>(),
                    )
                    && idx < selected.len()
                {
                    if check_leaks && live != 0 {
                        eprintln!(
                            "  test {} ... FAILED (Perceus memory leak: live_objects={})",
                            selected[idx], live
                        );
                        *total_failed += 1;
                    } else {
                        println!(
                            "  test {} ... ok ({:.2}ms, allocs={}, live={}, kova)",
                            selected[idx],
                            (us as f64) / 1000.0,
                            allocs,
                            live
                        );
                        *total_passed += 1;
                    }
                    completed_up_to = idx + 1;
                }
            } else {
                println!("{}", line);
            }
        }
        if out.status.success() && completed_up_to >= selected.len() {
            break;
        }
        let fail_idx = completed_up_to.min(selected.len() - 1);
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
        let reason = if stderr.is_empty() {
            format!("exited with status {}", out.status)
        } else {
            stderr.lines().next().unwrap_or("runtime failure").to_string()
        };
        eprintln!("  test {} ... FAILED ({})", selected[fail_idx], reason);
        *total_failed += 1;
        start_idx = fail_idx + 1;
    }
    let _ = fs::remove_file(&bin_path);
}

fn run_tests_via_mir(
    pkg: &Path,
    prog: &Program,
    report: &taut_verify::CheckReport,
    selected: &[String],
    collect_cov: bool,
    total_passed: &mut usize,
    total_failed: &mut usize,
) -> Option<BTreeMap<i64, u64>> {
    let mir = match prepare_mir_for_exec(prog, report) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("FAIL `{}` MIR lowering error: {}", pkg.display(), e);
            *total_failed += selected.len();
            return None;
        }
    };
    if let Err(reason) = taut_mir::check_mir_exec_eligibility_for_entries(&mir, selected) {
        eprintln!(
            "FAIL `{}`: `--backend=mir` cannot run these tests (rejected upfront before execution): {}",
            pkg.display(),
            reason
        );
        *total_failed += selected.len();
        return None;
    }
    if collect_cov {
        taut_mir::reset_cov_counts();
    }
    println!(
        "running {} test(s) in `{}` ({} proofs verified, backend=mir)",
        selected.len(),
        pkg.display(),
        report.proofs.len()
    );
    for name in selected {
        let t0 = std::time::Instant::now();
        match taut_mir::eval_mir_fn_with_output(&mir, name, &[]) {
            Ok((_, lines)) => {
                let elapsed = t0.elapsed();
                for line in lines {
                    println!("{}", line);
                }
                println!(
                    "  test {} ... ok ({:.2}ms, mir)",
                    name,
                    elapsed.as_secs_f64() * 1000.0
                );
                *total_passed += 1;
            }
            Err(e) => {
                eprintln!("  test {} ... FAILED ({})", name, e);
                *total_failed += 1;
            }
        }
    }
    if collect_cov {
        Some(taut_mir::snapshot_cov_counts())
    } else {
        None
    }
}

fn run_tests_via_aot(
    pkg: &Path,
    prog: &Program,
    report: &taut_verify::CheckReport,
    selected: &[String],
    check_leaks: bool,
    cov_out_file: Option<&Path>,
    total_passed: &mut usize,
    total_failed: &mut usize,
) {
    if !taut_llvm::llvm_aot::has_clang() {
        eprintln!(
            "FAIL `{}`: `--backend=aot` requires `clang` on PATH (install LLVM/clang, or run with `--backend=jit` / `--backend=mir` for pure tests).",
            pkg.display()
        );
        *total_failed += selected.len();
        return;
    }
    let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
    opts.opt_level = "O0".into();
    opts.build_cache_dir = if cov_out_file.is_none() {
        Some(taut_syntax::cache::build_cache_dir())
    } else {
        None
    };
    opts.test_harness_fns = selected.to_vec();
    opts.apply_verified_mir(&report.mir);
    let (bin_path, is_temp, _art) = match taut_llvm::llvm_aot::compile_cached_exec_path(prog, &opts) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("FAIL `{}` AOT build error: {}", pkg.display(), e);
            *total_failed += selected.len();
            return;
        }
    };
    println!(
        "running {} test(s) in `{}` ({} proofs verified, backend=aot)",
        selected.len(),
        pkg.display(),
        report.proofs.len()
    );
    let mut start_idx = 0usize;
    while start_idx < selected.len() {
        let mut cmd = Command::new(&bin_path);
        cmd.args(["--from", &start_idx.to_string()]);
        if let Some(cov_p) = cov_out_file {
            cmd.env("TAUT_COV_OUT", cov_p);
        }
        let out = match cmd.output() {
            Ok(o) => o,
            Err(e) => {
                eprintln!("  test {} ... FAILED (exec error: {})", selected[start_idx], e);
                *total_failed += selected.len() - start_idx;
                break;
            }
        };
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut completed_up_to = start_idx;
        for line in stdout.lines() {
            if let Some(rest) = line.strip_prefix("@@TAUT_TEST_OK ") {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                if parts.len() == 4
                    && let (Ok(idx), Ok(us), Ok(allocs), Ok(live)) = (
                        parts[0].parse::<usize>(),
                        parts[1].parse::<i64>(),
                        parts[2].parse::<i64>(),
                        parts[3].parse::<i64>(),
                    )
                    && idx < selected.len()
                {
                    let name = &selected[idx];
                    if check_leaks && live != 0 {
                        eprintln!(
                            "  test {} ... FAILED (Perceus memory leak: live_objects={})",
                            name, live
                        );
                        *total_failed += 1;
                    } else {
                        println!(
                            "  test {} ... ok ({:.2}ms, allocs={}, live=0)",
                            name,
                            (us as f64) / 1000.0,
                            allocs
                        );
                        *total_passed += 1;
                    }
                    completed_up_to = idx + 1;
                }
            } else {
                println!("{}", line);
            }
        }
        if out.status.success() && completed_up_to >= selected.len() {
            break;
        }
        // A test aborted/panicked/assert-failed at `completed_up_to` -> report it and resume with the rest!
        let fail_idx = completed_up_to.min(selected.len() - 1);
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
        let reason = if stderr.is_empty() {
            format!("exited with status {}", out.status)
        } else {
            stderr
                .lines()
                .map(str::trim)
                .find(|l| !l.is_empty() && !l.chars().all(|c| c == '=' || c == '-'))
                .unwrap_or("runtime failure")
                .to_string()
        };
        eprintln!("  test {} ... FAILED ({})", selected[fail_idx], reason);
        if stderr.lines().count() > 1 {
            for line in stderr.lines().take(40) {
                eprintln!("    {}", line);
            }
        }
        *total_failed += 1;
        start_idx = fail_idx + 1;
    }
    if is_temp {
        let _ = fs::remove_file(&bin_path);
    }
}

pub(crate) fn discover_target_packages(
    targets: &[(String, bool)],
    workspace_mode: bool,
    recursive: bool,
) -> Result<Vec<PathBuf>, String> {
    let mut packages: Vec<PathBuf> = Vec::new();
    let mut seen_canon: std::collections::BTreeSet<PathBuf> = std::collections::BTreeSet::new();
    let mut push_unique = |p: PathBuf| {
        let canon = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if seen_canon.insert(canon) {
            packages.push(p);
        }
    };

    for (target_str, target_rec) in targets {
        let root_path = Path::new(target_str);
        if workspace_mode {
            let discovered: Vec<PathBuf> = match taut_pkg::find_enclosing_workspace(root_path)? {
                Some(_) => {
                    let members = taut_pkg::resolve_workspace_member_dirs(root_path)?;
                    let mut expanded = Vec::new();
                    for m in members {
                        match discover_test_packages(&m) {
                            Ok(ps) if !ps.is_empty() => expanded.extend(ps),
                            _ => expanded.push(m),
                        }
                    }
                    expanded
                }
                None => {
                    let ws_root = match taut_pkg::find_enclosing_manifest(root_path) {
                        Ok(Some(m)) => m.root_dir,
                        _ => root_path.to_path_buf(),
                    };
                    discover_test_packages(&ws_root)?
                }
            };
            if discovered.is_empty() {
                return Err(format!("No workspace test packages found under `{}`.", target_str));
            }
            for p in discovered {
                push_unique(p);
            }
        } else if recursive || *target_rec {
            let ps = discover_test_packages(root_path)?;
            if ps.is_empty() {
                return Err(format!("No Taut packages found under `{}`.", target_str));
            }
            for p in ps {
                push_unique(p);
            }
        } else {
            push_unique(root_path.to_path_buf());
        }
    }
    Ok(packages)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn execute_package_tests(
    pkg: &Path,
    prog: Program,
    report: &taut_verify::CheckReport,
    selected: &[String],
    backend: ExecBackend,
    check_leaks: bool,
    checked_overflow: bool,
    collect_cov: bool,
    total_passed: &mut usize,
    total_failed: &mut usize,
) -> Option<BTreeMap<i64, u64>> {
    execute_package_tests_with_opt(
        pkg,
        prog,
        report,
        selected,
        backend,
        check_leaks,
        checked_overflow,
        collect_cov,
        None,
        total_passed,
        total_failed,
    )
}

#[allow(clippy::too_many_arguments)]
fn execute_package_tests_with_opt(
    pkg: &Path,
    prog: Program,
    report: &taut_verify::CheckReport,
    selected: &[String],
    backend: ExecBackend,
    check_leaks: bool,
    checked_overflow: bool,
    collect_cov: bool,
    opt_override: Option<&str>,
    total_passed: &mut usize,
    total_failed: &mut usize,
) -> Option<BTreeMap<i64, u64>> {
    let run_aot_cov = |p: &Program, total_p: &mut usize, total_f: &mut usize| -> Option<BTreeMap<i64, u64>> {
        if collect_cov {
            let cov_p = alloc_cov_tmp_path();
            let _ = fs::remove_file(&cov_p);
            run_tests_via_aot(pkg, p, report, selected, check_leaks, Some(&cov_p), total_p, total_f);
            let counts = super::coverage::report::parse_cov_counts_file(&cov_p);
            let _ = fs::remove_file(&cov_p);
            Some(counts)
        } else {
            run_tests_via_aot(pkg, p, report, selected, check_leaks, None, total_p, total_f);
            None
        }
    };
    let run_kova_cov = |p: Program, total_p: &mut usize, total_f: &mut usize| -> Option<BTreeMap<i64, u64>> {
        if collect_cov {
            let cov_p = alloc_cov_tmp_path();
            let _ = fs::remove_file(&cov_p);
            run_tests_via_kova(pkg, p, report.clone(), selected, check_leaks, opt_override, Some(&cov_p), total_p, total_f);
            let counts = super::coverage::report::parse_cov_counts_file(&cov_p);
            let _ = fs::remove_file(&cov_p);
            Some(counts)
        } else {
            run_tests_via_kova(pkg, p, report.clone(), selected, check_leaks, opt_override, None, total_p, total_f);
            None
        }
    };

    match backend {
        ExecBackend::Mir => {
            return run_tests_via_mir(pkg, &prog, report, selected, collect_cov, total_passed, total_failed);
        }
        ExecBackend::Kova => {
            return run_kova_cov(prog, total_passed, total_failed);
        }
        ExecBackend::Aot => {
            return run_aot_cov(&prog, total_passed, total_failed);
        }
        ExecBackend::Auto => {
            if program_has_c_src(&prog) {
                eprintln!(
                    "note: `{}` declares `@ffi.c_src(...)` companion C sources; running tests via `--backend=aot` to compile & link them.",
                    pkg.display()
                );
                return run_aot_cov(&prog, total_passed, total_failed);
            }
            #[cfg(not(feature = "jit"))]
            {
                let mir_ok = prepare_mir_for_exec(&prog, report)
                    .ok()
                    .is_some_and(|m| {
                        taut_mir::check_mir_exec_eligibility_for_entries(&m, selected).is_ok()
                    });
                if mir_ok {
                    return run_tests_via_mir(pkg, &prog, report, selected, collect_cov, total_passed, total_failed);
                } else {
                    return run_aot_cov(&prog, total_passed, total_failed);
                }
            }
        }
        ExecBackend::Jit => {
            if program_has_c_src(&prog) {
                eprintln!(
                    "FAIL `{}`: `--backend=jit` cannot link companion `@ffi.c_src(...)` C sources; re-run with `--backend=aot` (or default `--backend=auto`).",
                    pkg.display()
                );
                *total_failed += selected.len();
                return None;
            }
        }
    }

    #[cfg(not(feature = "jit"))]
    {
        let _ = (&prog, report, check_leaks, checked_overflow, total_passed);
        eprintln!(
            "FAIL `{}`: `taut test --backend=jit` requires the `jit` feature (rebuild with `--features jit`, or use `--backend=aot` / `--backend=mir`)",
            pkg.display()
        );
        *total_failed += selected.len();
        None
    }

    #[cfg(feature = "jit")]
    {
        let mut jit_prog = prog;
        let gpu_analysis = report.mir.gpu_analysis();
        if let Err(e) = taut_lower::gpu_bridge::inline_embedded_gpu_shaders_with_analysis(
            &mut jit_prog,
            &gpu_analysis,
        ) {
            eprintln!("FAIL `{}` gpu shader inline error: {}", pkg.display(), e);
            *total_failed += selected.len();
            return None;
        }
        let jit = match JitProgram::compile_with_proofs_and_roots(
            &jit_prog,
            Some(&report.mir.infallible_casts),
            report.verified_hir(),
            Some(&report.mir.proved_no_overflow),
            Some(&report.mir.proved_nonzero_divs),
            checked_overflow,
            Some(selected),
        ) {
            Ok(j) => j,
            Err(e) => {
                eprintln!("FAIL `{}` codegen error: {}", pkg.display(), e);
                *total_failed += selected.len();
                return None;
            }
        };

        if collect_cov {
            taut_rt::cov::reset();
        }
        println!(
            "running {} test(s) in `{}` ({} proofs verified)",
            selected.len(),
            pkg.display(),
            report.proofs.len()
        );
        for name in selected {
            let t0 = std::time::Instant::now();
            taut_rt::perceus::reset_stats();
            match jit.call_0(name) {
                Ok(_) => {
                    let elapsed = t0.elapsed();
                    let st = taut_rt::perceus::snapshot_stats();
                    if check_leaks && st.live_objects != 0 {
                        eprintln!(
                            "  test {} ... FAILED (Perceus memory leak: live_objects={})",
                            name, st.live_objects
                        );
                        *total_failed += 1;
                    } else {
                        println!(
                            "  test {} ... ok ({:.2}ms, allocs={}, live=0)",
                            name,
                            elapsed.as_secs_f64() * 1000.0,
                            st.total_allocs
                        );
                        *total_passed += 1;
                    }
                }
                Err(e) => {
                    eprintln!("  test {} ... FAILED ({})", name, e);
                    *total_failed += 1;
                }
            }
        }
        if collect_cov {
            Some(taut_rt::cov::snapshot())
        } else {
            None
        }
    }
}

pub(crate) fn cmd_test(args: &[String]) -> ExitCode {
    let mut targets: Vec<(String, bool)> = Vec::new();
    let mut filter = String::new();
    let mut exact = false;
    let mut recursive = false;
    let mut workspace_mode = false;
    let mut check_leaks = std::env::var("TAUT_CHECK_LEAKS").as_deref() != Ok("0");
    let mut opt_override: Option<String> = None;
    let mut backend = ExecBackend::Auto;
    let mut coverage_enabled = false;
    let mut coverage_format = "summary".to_string();
    let mut coverage_out: Option<PathBuf> = None;
    let mut lcov_out: Option<PathBuf> = None;
    let mut min_line: Option<f64> = None;
    let mut min_branch: Option<f64> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-r" | "--recursive" => {
                recursive = true;
                i += 1;
            }
            "--workspace" => {
                workspace_mode = true;
                i += 1;
            }
            "--backend" => {
                if i + 1 < args.len() {
                    match ExecBackend::parse(&args[i + 1]) {
                        Ok(b) => backend = b,
                        Err(e) => {
                            eprintln!("error: {}", e);
                            return ExitCode::from(2);
                        }
                    }
                    i += 2;
                } else {
                    eprintln!("error: `--backend` requires a value (`auto`, `jit`, `aot`, `mir`, or `kova`)");
                    return ExitCode::from(2);
                }
            }
            s if s.starts_with("--backend=") => {
                match ExecBackend::parse(&s["--backend=".len()..]) {
                    Ok(b) => backend = b,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }
            "--filter" | "-f" => {
                if i + 1 < args.len() {
                    filter = args[i + 1].clone();
                    i += 2;
                } else {
                    eprintln!("error: `--filter` requires a pattern argument");
                    return ExitCode::from(2);
                }
            }
            "--exact" => {
                exact = true;
                i += 1;
            }
            "--no-leak-check" => {
                check_leaks = false;
                i += 1;
            }
            "--opt" => {
                if i + 1 < args.len() {
                    opt_override = Some(args[i + 1].clone());
                    i += 2;
                } else {
                    eprintln!("error: `--opt` requires a level (`O0`, `O2`, `O3`, `Oz`, or `Os`)");
                    return ExitCode::from(2);
                }
            }
            s if s.starts_with("--opt=") => {
                opt_override = Some(s["--opt=".len()..].to_string());
                i += 1;
            }
            "--unchecked-overflow" => {
                i += 1;
            }
            "--coverage" => {
                coverage_enabled = true;
                i += 1;
            }
            "--coverage-format" if i + 1 < args.len() => {
                coverage_enabled = true;
                let fmt = args[i + 1].clone();
                if !matches!(fmt.as_str(), "summary" | "json" | "lcov" | "html") {
                    eprintln!(
                        "error: invalid `--coverage-format` `{}` (expected summary|json|lcov|html)",
                        fmt
                    );
                    return ExitCode::from(2);
                }
                coverage_format = fmt;
                i += 2;
            }
            "--coverage-out" if i + 1 < args.len() => {
                coverage_enabled = true;
                coverage_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--lcov-out" if i + 1 < args.len() => {
                coverage_enabled = true;
                lcov_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--min-line" if i + 1 < args.len() => {
                coverage_enabled = true;
                match args[i + 1].parse::<f64>() {
                    Ok(v) if (0.0..=100.0).contains(&v) => min_line = Some(v),
                    _ => {
                        eprintln!("error: `--min-line` expects a percentage in 0..=100");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--min-branch" if i + 1 < args.len() => {
                coverage_enabled = true;
                match args[i + 1].parse::<f64>() {
                    Ok(v) if (0.0..=100.0).contains(&v) => min_branch = Some(v),
                    _ => {
                        eprintln!("error: `--min-branch` expects a percentage in 0..=100");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            s if s.starts_with("--filter=") => {
                filter = s["--filter=".len()..].to_string();
                i += 1;
            }
            "./..." => {
                targets.push((".".into(), true));
                i += 1;
            }
            other if !other.starts_with('-') => {
                if let Some(prefix) = other.strip_suffix("/...") {
                    targets.push((
                        if prefix.is_empty() { ".".into() } else { prefix.into() },
                        true,
                    ));
                } else {
                    targets.push((other.to_string(), false));
                }
                i += 1;
            }
            other => {
                eprintln!("unknown option `{}` for `taut test`", other);
                eprintln!("usage: taut test [file.taut|pkg_dir]... [--backend auto|jit|aot|mir|kova] [--workspace] [--filter <substr>] [--exact] [-r|--recursive] [--coverage] [--coverage-format summary|json|lcov|html] [--coverage-out <path>] [--lcov-out <path>] [--min-line <pct>] [--min-branch <pct>]");
                return ExitCode::from(2);
            }
        }
    }

    let opt_override = match opt_override {
        Some(raw) => match parse_cli_opt_level(&raw, backend) {
            Ok(norm) => Some(norm),
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    if targets.is_empty() {
        targets.push((".".to_string(), recursive));
    }

    let packages = match discover_target_packages(&targets, workspace_mode, recursive) {
        Ok(ps) => ps,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let checked_overflow = !args.iter().any(|a| a == "--unchecked-overflow")
        && std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1");
    let mut total_passed = 0usize;
    let mut total_failed = 0usize;
    let mut total_filtered = 0usize;
    let mut cov_report = super::coverage::report::DynamicCoverageReport::default();
    let inst_opts = taut_lower::coverage::InstrumentOptions::default();

    for pkg in &packages {
        let prog = match load_program_for_test(pkg) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("FAIL `{}`: {}", pkg.display(), e);
                total_failed += 1;
                continue;
            }
        };
        let (report, _cache_hit) = verify_program_cached(&prog);
        if !report.ok {
            eprintln!("FAIL-CLOSED: verification failed for `{}`.", pkg.display());
            for d in &report.diagnostics {
                let fname = prog
                    .source_files
                    .get(d.span.file_id as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("<input>");
                eprintln!(
                    "  error[{}] {}:{}:{}: {}",
                    d.code, fname, d.span.line, d.span.col, d.message
                );
            }
            total_failed += 1;
            continue;
        }

        let all_tests: Vec<String> = prog
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Fn(f) if f.is_test => Some(f.name.clone()),
                _ => None,
            })
            .collect();
        if all_tests.is_empty() {
            if coverage_enabled {
                let (_, site_map) = taut_lower::coverage::instrument_program_for_coverage(&prog, &inst_opts);
                cov_report.merge_package_counts(&site_map, &BTreeMap::new());
            } else if !recursive && !workspace_mode && packages.len() == 1 {
                println!("No `test fn` items found in `{}`.", pkg.display());
            }
            continue;
        }

        let selected: Vec<String> = all_tests
            .iter()
            .filter(|n| {
                if filter.is_empty() {
                    true
                } else if exact {
                    n.as_str() == filter.as_str()
                } else {
                    n.contains(&filter)
                }
            })
            .cloned()
            .collect();
        total_filtered += all_tests.len() - selected.len();
        if selected.is_empty() {
            continue;
        }

        if coverage_enabled {
            let (inst_prog, site_map) =
                taut_lower::coverage::instrument_program_for_coverage(&prog, &inst_opts);
            let counts = execute_package_tests_with_opt(
                pkg,
                inst_prog,
                &report,
                &selected,
                backend,
                check_leaks,
                checked_overflow,
                true,
                opt_override.as_deref(),
                &mut total_passed,
                &mut total_failed,
            )
            .unwrap_or_default();
            cov_report.merge_package_counts(&site_map, &counts);
        } else {
            let _ = execute_package_tests_with_opt(
                pkg,
                prog,
                &report,
                &selected,
                backend,
                check_leaks,
                checked_overflow,
                false,
                opt_override.as_deref(),
                &mut total_passed,
                &mut total_failed,
            );
        }
    }

    println!(
        "\ntest result: {}. {} passed; {} failed; {} filtered out",
        if total_failed == 0 { "ok" } else { "FAILED" },
        total_passed,
        total_failed,
        total_filtered
    );

    let mut cov_gate_failed = false;
    if coverage_enabled {
        let target_label = targets
            .first()
            .map(|(t, _)| t.as_str())
            .unwrap_or("taut");
        let rendered = match coverage_format.as_str() {
            "json" => serde_json::to_string_pretty(&cov_report.to_json_value())
                .unwrap_or_else(|_| "{}".to_string()),
            "lcov" => cov_report.render_lcov(target_label),
            "html" => super::coverage::formatters::render_dynamic_only_html(target_label, &cov_report),
            _ => cov_report.render_summary(),
        };
        if let Some(ref p) = coverage_out {
            if let Some(parent) = p.parent()
                && !parent.as_os_str().is_empty()
            {
                let _ = fs::create_dir_all(parent);
            }
            if let Err(e) = fs::write(p, &rendered) {
                eprintln!("error: failed to write coverage output `{}`: {}", p.display(), e);
                return ExitCode::from(1);
            }
        } else {
            println!("\n{}", rendered);
        }
        if let Some(ref lp) = lcov_out {
            if let Some(parent) = lp.parent()
                && !parent.as_os_str().is_empty()
            {
                let _ = fs::create_dir_all(parent);
            }
            if let Err(e) = fs::write(lp, cov_report.render_lcov(target_label)) {
                eprintln!("error: failed to write LCOV output `{}`: {}", lp.display(), e);
                return ExitCode::from(1);
            }
        }
        let violations = cov_report.evaluate_gates(min_line, min_branch);
        if !violations.is_empty() {
            for v in &violations {
                eprintln!("error: {}", v);
            }
            cov_gate_failed = true;
        }
    }

    if total_failed == 0 && !cov_gate_failed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

pub(crate) fn cmd_bench(args: &[String]) -> ExitCode {
    let mut file_opt: Option<&str> = None;
    let mut iters = 5usize;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--iters" if i + 1 < args.len() => {
                iters = args[i + 1].parse().unwrap_or(5).max(1);
                i += 2;
            }
            s if !s.starts_with('-') && file_opt.is_none() => {
                file_opt = Some(s);
                i += 1;
            }
            _ => i += 1,
        }
    }
    let Some(file) = file_opt else {
        eprintln!("usage: taut bench <file.taut> [--iters <N>]");
        return ExitCode::from(2);
    };
    let prog = match load_and_parse(file) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let (report, _cache_hit) = verify_program_cached(&prog);
    if !report.ok {
        eprintln!("FAIL-CLOSED: verification failed for `{}`", file);
        return ExitCode::from(1);
    }
    let bin = std::env::temp_dir().join(format!("taut_bench_{}", std::process::id()));
    let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
    opts.apply_verified_mir(&report.mir);
    let ssa_mir = taut_mir::lower_program_to_ssa_mir(&prog, &report.mir.to_mir_hints());
    opts.apply_ssa_mir(&ssa_mir);
    let art = match taut_llvm::llvm_aot::compile_with_options(&prog, &bin, &opts) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("benchmark build failed: {}", e);
            return ExitCode::from(1);
        }
    };
    // 1 warmup + `iters` measured runs
    let _ = std::process::Command::new(&bin).output();
    let mut samples_ms = Vec::with_capacity(iters);
    for _ in 0..iters {
        let t0 = std::time::Instant::now();
        let out = std::process::Command::new(&bin).output();
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        match out {
            Ok(o) if o.status.success() => samples_ms.push(ms),
            Ok(o) => {
                eprintln!(
                    "benchmark exited with {:?}: {}",
                    o.status,
                    String::from_utf8_lossy(&o.stderr)
                );
                let _ = fs::remove_file(&bin);
                return ExitCode::from(1);
            }
            Err(e) => {
                eprintln!("benchmark failed to execute: {}", e);
                let _ = fs::remove_file(&bin);
                return ExitCode::from(1);
            }
        }
    }
    let _ = fs::remove_file(&bin);
    samples_ms.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let median = samples_ms[samples_ms.len() / 2];
    let min_ms = samples_ms[0];
    let max_ms = *samples_ms.last().unwrap();
    println!(
        "BENCH `{}` ({} iters, LLVM -O3, {:.1} KB, {} proofs): median={:.2}ms min={:.2}ms max={:.2}ms",
        file,
        iters,
        art.binary_bytes as f64 / 1024.0,
        report.proofs.len(),
        median,
        min_ms,
        max_ms
    );
    ExitCode::SUCCESS
}
