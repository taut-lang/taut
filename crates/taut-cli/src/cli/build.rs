use super::common::{emit_comptime_artifacts_to_dir, load_and_parse, verify_program_cached};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

pub(crate) fn cmd_build_wasm(args: &[String]) -> ExitCode {
    taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str("wasm32")));
    let code = cmd_build_wasm_inner(args);
    taut_syntax::set_active_target_cfg(None);
    code
}

fn cmd_build_wasm_inner(args: &[String]) -> ExitCode {
    let Some(file) = args.iter().find(|a| !a.starts_with('-')) else {
        eprintln!("usage: taut build-wasm <app.taut> [-o <out.wasm>]");
        return ExitCode::from(2);
    };
    let out_path = args
        .windows(2)
        .find(|w| w[0] == "-o")
        .map(|w| w[1].as_str())
        .unwrap_or("target/taut_client_store.wasm");

    let prog = match load_and_parse(file) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let emit_ts = args
        .windows(2)
        .find(|w| w[0] == "--emit-ts")
        .map(|w| PathBuf::from(&w[1]));
    let (report, _cache_hit) = verify_program_cached(&prog);
    if !report.ok {
        eprintln!("FAIL-CLOSED: verification failed for `{}`.", file);
        return ExitCode::from(1);
    }
    if let Some(ts_path) = &emit_ts {
        let mod_stem = Path::new(file)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("taut_mod");
        let mod_id = super::pure_tools::sanitize_ident(mod_stem);
        let ts = match super::pure_tools::run_polyglot_file(
            &prog,
            mod_stem,
            "ts",
            true,
            &[],
            &format!("{mod_id}.d.ts"),
        ) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        };
        if let Some(parent) = ts_path.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        if let Err(e) = fs::write(ts_path, ts) {
            eprintln!("failed to write `{}`: {}", ts_path.display(), e);
            return ExitCode::from(1);
        }
        println!("Emitted TypeScript Wasm bindings -> `{}`", ts_path.display());
    }
    let Some(manifest) = report.manifest.clone() else {
        // General-purpose Taut -> standalone `.wasm` compilation via Pure-Taut `packages/taut-wasm`!
        let bytes = match super::pure_wasm::compile_program_to_wasm_via_pure_tool(&prog, &report) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("general wasm32 compilation failed: {}", e);
                return ExitCode::from(1);
            }
        };
        if let Some(parent) = Path::new(out_path).parent() {
            let _ = fs::create_dir_all(parent);
        }
        if let Err(e) = fs::write(out_path, &bytes) {
            eprintln!("failed to write `{}`: {}", out_path, e);
            return ExitCode::from(1);
        }
        println!(
            "Compiled general Wasm32 `{}` -> `{}` ({} bytes, {} proofs verified)",
            file,
            out_path,
            bytes.len(),
            report.proofs.len()
        );
        return ExitCode::SUCCESS;
    };

    let coalesce_ms = manifest
        .subscribers
        .iter()
        .find(|s| s.kind == "client")
        .and_then(|s| s.coalesce_ms)
        .unwrap_or(33) as u32;
    let debounce_cards_ms = manifest
        .subscribers
        .iter()
        .find(|s| s.kind == "client")
        .and_then(|s| s.debounce_cards_ms)
        .unwrap_or(100) as u32;
    let anti_join = manifest.views.iter().any(|v| v.uses_anti_join_overlay);

    let bytes = match super::pure_wasm::compile_wasm_client_via_pure_tool(
        coalesce_ms,
        anti_join,
        debounce_cards_ms,
    ) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("wasm client store compilation failed: {}", e);
            return ExitCode::from(1);
        }
    };
    if let Some(parent) = Path::new(out_path).parent() {
        let _ = fs::create_dir_all(parent);
    }
    if let Err(e) = fs::write(out_path, &bytes) {
        eprintln!("failed to write `{}`: {}", out_path, e);
        return ExitCode::from(1);
    }
    println!(
        "Compiled `{}` -> `{}` ({} bytes, coalesce={}ms, debounce_cards={}ms, anti_join={})",
        file,
        out_path,
        bytes.len(),
        coalesce_ms,
        debounce_cards_ms,
        anti_join
    );
    ExitCode::SUCCESS
}

pub(crate) fn cmd_targets(_args: &[String]) -> ExitCode {
    let list = taut_llvm::targets::list_builtin_targets();
    println!("Taut Declarative Cross-Compilation Targets ({} built-in; custom `.json` with `inherits` & raw LLVM triples also supported):", list.len());
    println!(
        "  {:<22} {:<10} {:<30} {:<12} {}",
        "TARGET", "CATEGORY", "LLVM TRIPLE", "RUNTIME", "DESCRIPTION"
    );
    println!("  {}", "-".repeat(104));
    for t in list {
        println!(
            "  {:<22} {:<10} {:<30} {:<12} {}",
            t.name,
            t.category,
            t.llvm_target,
            if t.freestanding { "freestanding" } else { "hosted" },
            t.description
        );
    }
    println!("\nUsage examples:");
    println!("  taut build app.taut --target linux-x86_64 --lib obj -o app_linux_x64.o");
    println!("  taut build examples/showcase/taut_llm_server.taut --target linux-x86_64-cuda -o taut_llm_server_cuda");
    println!("  taut build fw.taut  --target esp32c3 --lib static -o libfw_esp32c3.a");
    println!("  taut build fw.taut  --target rp2040 --lib static -o libfw_rp2040.a");
    println!("  taut build mod.taut --target targets/custom_board.json --lib obj -o mod.o");
    ExitCode::SUCCESS
}

fn to_pascal_case(s: &str) -> String {
    let mut out = String::new();
    let mut upper = true;
    for c in s.chars() {
        if c.is_ascii_alphanumeric() {
            if upper {
                out.push(c.to_ascii_uppercase());
                upper = false;
            } else {
                out.push(c);
            }
        } else {
            upper = true;
        }
    }
    if out.is_empty() { "TautLib".into() } else { out }
}

struct PythonBuildConfig {
    includes: Vec<String>,
    gil_disabled: bool,
    ext_suffix: String,
}

fn detect_python_config(explicit_py: Option<&str>) -> PythonBuildConfig {
    let env_py = env::var("TAUT_PYTHON").ok().filter(|s| !s.trim().is_empty());
    let chosen_py = explicit_py.map(|s| s.to_string()).or(env_py);
    let query_py = |exe: &str| -> Option<PythonBuildConfig> {
        let out = std::process::Command::new(exe)
            .args([
                "-c",
                "import sysconfig; print(sysconfig.get_path('include') or ''); print(sysconfig.get_config_var('Py_GIL_DISABLED') or 0); print(sysconfig.get_config_var('EXT_SUFFIX') or '.so')",
            ])
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        let s = String::from_utf8_lossy(&out.stdout);
        let mut lines = s.lines();
        let inc = lines.next().unwrap_or("").trim().to_string();
        let gil_dis = lines.next().unwrap_or("0").trim() == "1";
        let ext_suf = lines.next().unwrap_or(".so").trim().to_string();
        if inc.is_empty() {
            return None;
        }
        Some(PythonBuildConfig {
            includes: vec![format!("-I{}", inc)],
            gil_disabled: gil_dis,
            ext_suffix: if ext_suf.is_empty() { ".so".into() } else { ext_suf },
        })
    };

    if let Some(ref py) = chosen_py {
        if let Some(cfg) = query_py(py) {
            return cfg;
        }
    }
    if let Some(cfg) = query_py("python3") {
        return cfg;
    }
    for tool in ["python3-config", "/opt/homebrew/bin/python3-config"] {
        if let Ok(out) = std::process::Command::new(tool).arg("--includes").output() {
            if out.status.success() {
                let s = String::from_utf8_lossy(&out.stdout);
                let flags: Vec<String> = s.split_whitespace().map(|x| x.to_string()).collect();
                if !flags.is_empty() {
                    return PythonBuildConfig {
                        includes: flags,
                        gil_disabled: false,
                        ext_suffix: ".so".into(),
                    };
                }
            }
        }
    }
    PythonBuildConfig {
        includes: Vec::new(),
        gil_disabled: false,
        ext_suffix: ".so".into(),
    }
}

fn detect_jdk_include_dirs() -> Vec<PathBuf> {
    let mut homes: Vec<PathBuf> = Vec::new();
    if let Ok(jh) = std::env::var("JAVA_HOME") {
        homes.push(PathBuf::from(jh));
    }
    if let Ok(out) = std::process::Command::new("/usr/libexec/java_home").output() {
        if out.status.success() {
            let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
            if !s.is_empty() {
                homes.push(PathBuf::from(s));
            }
        }
    }
    for cand in [
        "/opt/homebrew/opt/openjdk/libexec/openjdk.jdk/Contents/Home",
        "/usr/local/opt/openjdk/libexec/openjdk.jdk/Contents/Home",
        "/usr/lib/jvm/default-java",
    ] {
        homes.push(PathBuf::from(cand));
    }
    for home in homes {
        let inc = home.join("include");
        if inc.join("jni.h").exists() {
            let mut dirs = vec![inc.clone()];
            for sub in ["darwin", "linux", "win32"] {
                let sd = inc.join(sub);
                if sd.exists() {
                    dirs.push(sd);
                }
            }
            return dirs;
        }
    }
    Vec::new()
}

fn run_polyglot_export(
    prog: &taut_syntax::Program,
    file: &str,
    export_spec: &str,
    export_dir: &Path,
    base_opts: &taut_llvm::llvm_aot::BuildOptions,
) -> Result<(), String> {
    fs::create_dir_all(export_dir).map_err(|e| e.to_string())?;
    let mod_stem = Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("taut_mod");
    let mod_name: String = mod_stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    let class_name = to_pascal_case(&mod_name);

    let wants: Vec<String> = export_spec
        .split(',')
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let want_all = wants.iter().any(|w| w == "all");
    let has = |k: &str| want_all || wants.iter().any(|w| w == k);

    // 1. Always build core verified static library `lib<mod>.a` + C ABI header `<mod>.h`
    let static_lib_path = export_dir.join(format!("lib{}.a", mod_name));
    let header_path = export_dir.join(format!("{}.h", mod_name));
    let mut lib_opts = base_opts.clone();
    lib_opts.output_kind = taut_llvm::llvm_aot::OutputKind::StaticLib;
    lib_opts.emit_header_path = Some(header_path.clone());
    let art = taut_llvm::llvm_aot::compile_with_options(prog, &static_lib_path, &lib_opts)?;
    let abi_path = export_dir.join(format!("{}.abi.json", mod_name));
    fs::write(
        &abi_path,
        super::pure_tools::emit_abi_json_from_program(prog, &mod_name, false),
    )
    .map_err(|e| e.to_string())?;
    println!(
        "  [core]   `{}` ({} bytes) + `{}` + `{}`",
        static_lib_path.display(),
        art.binary_bytes,
        header_path.display(),
        abi_path.display()
    );

    let is_macos = cfg!(target_os = "macos");
    let mod_id = super::pure_tools::sanitize_ident(&mod_name);
    let opt_flag = match base_opts.opt_level.as_str() {
        "O0" | "-O0" => "-O0",
        "O1" | "-O1" => "-O1",
        "O2" | "-O2" => "-O2",
        _ => "-O3",
    };

    // 2. Python 3 Native C-API Extension (`.so` + `.pyi`, PEP 703 Free-Threaded No-GIL ready!)
    if has("python") || has("py") {
        let py_files = super::pure_tools::run_polyglot_emit(prog, &mod_name, "python", false, &[])?;
        let py_c = export_dir.join(format!("{}_pyext.c", mod_name));
        let py_i = export_dir.join(format!("{}.pyi", mod_name));
        let py_so = export_dir.join(format!("{}.so", mod_name));
        let get_py = |k: &str| -> Result<&str, String> {
            py_files
                .get(k)
                .map(|s| s.as_str())
                .ok_or_else(|| format!("Pure-Taut `taut-polyglot` python target missing `{k}`"))
        };
        fs::write(&py_c, get_py(&format!("{mod_id}_pyext.c"))?).map_err(|e| e.to_string())?;
        fs::write(&py_i, get_py(&format!("{mod_id}.pyi"))?).map_err(|e| e.to_string())?;
        let py_proj = export_dir.join("pyproject.toml");
        fs::write(&py_proj, get_py("pyproject.toml")?).map_err(|e| e.to_string())?;
        let py_setup = export_dir.join("setup.py");
        fs::write(&py_setup, get_py("setup.py")?).map_err(|e| e.to_string())?;
        let py_manifest = export_dir.join("MANIFEST.in");
        fs::write(&py_manifest, get_py("MANIFEST.in")?).map_err(|e| e.to_string())?;
        let py_cfg = detect_python_config(None);
        if !py_cfg.includes.is_empty() {
            let mut cmd = std::process::Command::new("clang");
            cmd.args([opt_flag, "-shared", "-fPIC"]);
            if py_cfg.gil_disabled {
                cmd.arg("-DPy_GIL_DISABLED=1");
            }
            for inc in &py_cfg.includes {
                cmd.arg(inc);
            }
            if is_macos {
                cmd.args(["-undefined", "dynamic_lookup"]);
            }
            cmd.args([
                py_c.to_str().unwrap(),
                static_lib_path.to_str().unwrap(),
                "-o",
                py_so.to_str().unwrap(),
            ]);
            if !is_macos {
                cmd.arg("-lpthread");
            }
            let out = cmd.output().map_err(|e| format!("clang python ext failed: {}", e))?;
            if !out.status.success() {
                return Err(format!(
                    "Python native extension build failed:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            let sz = fs::metadata(&py_so).map(|m| m.len()).unwrap_or(0);
            if py_cfg.ext_suffix != ".so" {
                let abi_so = export_dir.join(format!("{}{}", mod_name, py_cfg.ext_suffix));
                let _ = fs::copy(&py_so, &abi_so);
            }
            let gil_tag = if py_cfg.gil_disabled { " [PEP 703 No-GIL]" } else { "" };
            println!(
                "  [python] `{}` ({} bytes native C-API `.so`{}) + `{}` + PEP 517 wheel (`pyproject.toml`, `setup.py`)",
                py_so.display(),
                sz,
                gil_tag,
                py_i.display()
            );
        } else {
            println!(
                "  [python] emitted `{}` + `{}` + PEP 517 wheel (`pyproject.toml`, `setup.py`) (install python3 headers to compile `.so`)",
                py_c.display(),
                py_i.display()
            );
        }
    }

    // 3. Node.js Zero-`node-gyp` N-API v8 Native Addon (`.node` + `.d.ts`)
    if has("node") || has("nodejs") || has("napi") {
        let napi_files = super::pure_tools::run_polyglot_emit(prog, &mod_name, "napi", false, &[])?;
        let napi_c = export_dir.join(format!("{}_napi.c", mod_name));
        let napi_dts = export_dir.join(format!("{}.d.ts", mod_name));
        let napi_node = export_dir.join(format!("{}.node", mod_name));
        let napi_c_src = napi_files
            .get(&format!("{mod_id}_napi.c"))
            .ok_or_else(|| "Pure-Taut `taut-polyglot` napi target missing `_napi.c`".to_string())?;
        let napi_dts_src = napi_files
            .get(&format!("{mod_id}_napi.d.ts"))
            .ok_or_else(|| "Pure-Taut `taut-polyglot` napi target missing `_napi.d.ts`".to_string())?;
        fs::write(&napi_c, napi_c_src).map_err(|e| e.to_string())?;
        fs::write(&napi_dts, napi_dts_src).map_err(|e| e.to_string())?;
        let mut cmd = std::process::Command::new("clang");
        cmd.args([opt_flag, "-shared", "-fPIC"]);
        if is_macos {
            cmd.args(["-undefined", "dynamic_lookup"]);
        }
        cmd.args([
            napi_c.to_str().unwrap(),
            static_lib_path.to_str().unwrap(),
            "-o",
            napi_node.to_str().unwrap(),
        ]);
        let out = cmd.output().map_err(|e| format!("clang N-API addon failed: {}", e))?;
        if !out.status.success() {
            return Err(format!(
                "Node.js N-API addon build failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        let sz = fs::metadata(&napi_node).map(|m| m.len()).unwrap_or(0);
        println!(
            "  [node]   `{}` ({} bytes zero-node-gyp N-API `.node`) + `{}`",
            napi_node.display(),
            sz,
            napi_dts.display()
        );
    }

    // 4. Swift 6 (macOS / iOS) Native Wrapper + `module.modulemap`
    if has("swift") {
        let hdr_name = format!("{}.h", mod_name);
        let sw_files = super::pure_tools::run_polyglot_emit(
            prog,
            &mod_name,
            "swift",
            false,
            &[("--header", &hdr_name)],
        )?;
        let sw_path = export_dir.join(format!("{}.swift", class_name));
        let mm_path = export_dir.join("module.modulemap");
        let sw_src = sw_files
            .get("Bindings.swift")
            .ok_or_else(|| "Pure-Taut `taut-polyglot` swift target missing `Bindings.swift`".to_string())?;
        let mm_src = sw_files
            .get("module.modulemap")
            .ok_or_else(|| "Pure-Taut `taut-polyglot` swift target missing `module.modulemap`".to_string())?;
        fs::write(&sw_path, sw_src).map_err(|e| e.to_string())?;
        fs::write(&mm_path, mm_src).map_err(|e| e.to_string())?;
        println!("  [swift]  `{}` + `{}`", sw_path.display(), mm_path.display());
    }

    // 5. Java & Kotlin / Android JNI Shared Library + Java/Kotlin Bindings
    if has("java") || has("kotlin") || has("android") || has("jni") {
        let jni_lib_stem = format!("{}_jni", mod_name);
        let jni_c = export_dir.join(format!("{}.c", jni_lib_stem));
        let java_src = export_dir.join(format!("{}.java", class_name));
        let kt_src = export_dir.join(format!("{}.kt", class_name));
        let jni_files = super::pure_tools::run_polyglot_emit(
            prog,
            &mod_name,
            "jni",
            false,
            &[("--java-class", &class_name), ("--lib-name", &jni_lib_stem)],
        )?;
        let jni_c_src = jni_files
            .get(&format!("{mod_id}_jni.c"))
            .ok_or_else(|| "Pure-Taut `taut-polyglot` jni target missing `_jni.c`".to_string())?;
        let java_src_txt = jni_files
            .get(&format!("{class_name}.java"))
            .ok_or_else(|| format!("Pure-Taut `taut-polyglot` jni target missing `{class_name}.java`"))?;
        let kt_src_txt = super::pure_tools::run_polyglot_file(
            prog,
            &mod_name,
            "kotlin",
            true,
            &[("--kotlin-pkg", "com.taut.generated"), ("--java-class", &class_name)],
            &format!("{class_name}.kt"),
        )?;
        fs::write(&jni_c, jni_c_src).map_err(|e| e.to_string())?;
        fs::write(&java_src, java_src_txt).map_err(|e| e.to_string())?;
        fs::write(&kt_src, kt_src_txt).map_err(|e| e.to_string())?;

        let jdk_incs = detect_jdk_include_dirs();
        if !jdk_incs.is_empty() {
            let dylib_ext = if is_macos { "dylib" } else { "so" };
            let jni_lib = export_dir.join(format!("lib{}.{}", jni_lib_stem, dylib_ext));
            let mut cmd = std::process::Command::new("clang");
            cmd.args([opt_flag, "-shared", "-fPIC"]);
            for d in &jdk_incs {
                cmd.arg(format!("-I{}", d.display()));
            }
            cmd.args([
                jni_c.to_str().unwrap(),
                static_lib_path.to_str().unwrap(),
                "-o",
                jni_lib.to_str().unwrap(),
            ]);
            let out = cmd.output().map_err(|e| format!("clang JNI build failed: {}", e))?;
            if !out.status.success() {
                return Err(format!(
                    "Java/Kotlin JNI library build failed:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            let sz = fs::metadata(&jni_lib).map(|m| m.len()).unwrap_or(0);
            println!(
                "  [jni]    `{}` ({} bytes) + `{}` + `{}`",
                jni_lib.display(),
                sz,
                java_src.display(),
                kt_src.display()
            );
        } else {
            println!(
                "  [jni]    emitted `{}` + `{}` + `{}` (set JAVA_HOME to compile JNI library)",
                jni_c.display(),
                java_src.display(),
                kt_src.display()
            );
        }
    }

    // 6. C++17 RAII Header
    if has("cpp") || has("c++") || has("cxx") {
        let hpp = export_dir.join(format!("{}.hpp", mod_name));
        let src = super::pure_tools::run_polyglot_file(
            prog,
            &mod_name,
            "cpp",
            false,
            &[("--cpp-ns", &mod_name)],
            &format!("{mod_id}.hpp"),
        )?;
        fs::write(&hpp, src).map_err(|e| e.to_string())?;
        println!("  [cpp]    `{}`", hpp.display());
    }

    // 7. Safe Rust Wrapper
    if has("rust") || has("rs") {
        let rs = export_dir.join(format!("{}.rs", mod_name));
        let src = super::pure_tools::run_polyglot_file(
            prog,
            &mod_name,
            "rust",
            false,
            &[("--lib-name", &mod_name)],
            &format!("{mod_id}.rs"),
        )?;
        fs::write(&rs, src).map_err(|e| e.to_string())?;
        println!("  [rust]   `{}`", rs.display());
    }

    // 8. Zig Wrapper
    if has("zig") {
        let zg = export_dir.join(format!("{}.zig", mod_name));
        let src = super::pure_tools::run_polyglot_file(
            prog,
            &mod_name,
            "zig",
            false,
            &[],
            &format!("{mod_id}.zig"),
        )?;
        fs::write(&zg, src).map_err(|e| e.to_string())?;
        println!("  [zig]    `{}`", zg.display());
    }

    // 9. Go cgo Bindings
    if has("go") || has("golang") {
        let go_f = export_dir.join(format!("{}.go", mod_name));
        let hdr_name = format!("{}.h", mod_name);
        let src = super::pure_tools::run_polyglot_file(
            prog,
            &mod_name,
            "go",
            false,
            &[
                ("--go-pkg", &mod_name),
                ("--header", &hdr_name),
                ("--lib-name", &mod_name),
            ],
            &format!("{mod_id}.go"),
        )?;
        fs::write(&go_f, src).map_err(|e| e.to_string())?;
        println!("  [go]     `{}`", go_f.display());
    }

    Ok(())
}

fn finalize_build_receipt(
    receipt: &taut_verify::VerificationReceipt,
    receipt_out: Option<&Path>,
    strict_coverage: bool,
    require_endpoint: Option<taut_verify::ProofEndpoint>,
) -> ExitCode {
    if let Some(rec_path) = receipt_out {
        if let Some(parent) = rec_path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = fs::create_dir_all(parent);
        }
        let tmp_path = rec_path.with_extension("receipt.tmp");
        let json = serde_json::to_string_pretty(receipt).unwrap_or_default();
        if let Err(e) = fs::write(&tmp_path, &json).and_then(|_| fs::rename(&tmp_path, rec_path)) {
            eprintln!(
                "error: failed to write verification receipt `{}`: {}",
                rec_path.display(),
                e
            );
            return ExitCode::from(1);
        }
    }
    if strict_coverage || require_endpoint.is_some() {
        let violations = taut_verify::evaluate_receipt_gates(
            receipt,
            &taut_verify::ReceiptGateOptions {
                require_covered: strict_coverage,
                require_endpoint,
                approved_axioms: None,
            },
        );
        if !violations.is_empty() {
            for v in &violations {
                eprintln!("error: {}", v);
            }
            return ExitCode::from(1);
        }
    }
    ExitCode::SUCCESS
}

pub(crate) fn cmd_build_aot(args: &[String]) -> ExitCode {
    let mut file_arg: Option<String> = None;
    let mut out_bin = "target/taut_out".to_string();
    let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
    let mut emit_mir: Option<PathBuf> = None;
    let mut emit_kir: Option<PathBuf> = None;
    let mut emit_artifacts: Option<PathBuf> = None;
    let mut backend_spec = env::var("TAUT_BACKEND")
        .unwrap_or_else(|_| "auto".to_string())
        .to_ascii_lowercase();
    let mut emit_msl: Option<PathBuf> = None;
    let mut emit_wgsl: Option<PathBuf> = None;
    let mut emit_webgpu: Option<PathBuf> = None;
    let mut emit_cuda: Option<PathBuf> = None;
    let mut emit_hip: Option<PathBuf> = None;
    let mut emit_spirv_glsl: Option<PathBuf> = None;
    let mut emit_stablehlo: Option<PathBuf> = None;
    let mut emit_mlir: Option<PathBuf> = None;
    let mut emit_ts: Option<PathBuf> = None;
    let mut emit_mjs: Option<PathBuf> = None;
    let mut emit_swift: Option<PathBuf> = None;
    let mut emit_kotlin: Option<PathBuf> = None;
    let mut emit_go: Option<PathBuf> = None;
    let mut emit_python: Option<PathBuf> = None;
    let mut emit_napi: Option<PathBuf> = None;
    let mut emit_cpp: Option<PathBuf> = None;
    let mut emit_jni: Option<PathBuf> = None;
    let mut emit_java: Option<PathBuf> = None;
    let mut emit_rust: Option<PathBuf> = None;
    let mut emit_zig: Option<PathBuf> = None;
    let mut emit_abi_json: Option<PathBuf> = None;
    let mut emit_modulemap: Option<PathBuf> = None;
    let mut export_langs: Option<String> = None;
    let mut export_dir: Option<PathBuf> = None;
    let mut report_size = false;
    let mut profile_compile = false;
    let mut no_cache_flag = false;
    let mut save_temps_flag = false;
    let mut target_spec: Option<String> = None;
    let mut receipt_out: Option<PathBuf> = None;
    let mut strict_coverage = false;
    let mut require_endpoint: Option<taut_verify::ProofEndpoint> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-o" if i + 1 < args.len() => {
                out_bin = args[i + 1].clone();
                i += 2;
            }
            "--emit-llvm" | "--emit-ir" if i + 1 < args.len() => {
                opts.emit_ll_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-mir" if i + 1 < args.len() => {
                emit_mir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-kir" | "--dump-kir" if i + 1 < args.len() => {
                emit_kir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-artifacts" if i + 1 < args.len() => {
                emit_artifacts = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            s if s.starts_with("--emit-artifacts=") => {
                emit_artifacts = Some(PathBuf::from(&s["--emit-artifacts=".len()..]));
                i += 1;
            }
            "--no-cache" => {
                no_cache_flag = true;
                i += 1;
            }
            "--save-temps" => {
                save_temps_flag = true;
                i += 1;
            }
            "--backend" if i + 1 < args.len() => {
                backend_spec = args[i + 1].to_ascii_lowercase();
                i += 2;
            }
            s if s.starts_with("--backend=") => {
                backend_spec = s["--backend=".len()..].to_ascii_lowercase();
                i += 1;
            }
            "--emit-msl" if i + 1 < args.len() => {
                emit_msl = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-wgsl" if i + 1 < args.len() => {
                emit_wgsl = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-webgpu" if i + 1 < args.len() => {
                emit_webgpu = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-cuda" if i + 1 < args.len() => {
                emit_cuda = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-hip" if i + 1 < args.len() => {
                emit_hip = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-spirv-glsl" if i + 1 < args.len() => {
                emit_spirv_glsl = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-stablehlo" if i + 1 < args.len() => {
                emit_stablehlo = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-mlir" if i + 1 < args.len() => {
                emit_mlir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--gpu-opt" if i + 1 < args.len() => {
                // Safety: single-threaded CLI option setup before compilation
                unsafe { env::set_var("TAUT_GPU_OPT", &args[i + 1]); }
                i += 2;
            }
            "--emit-header" if i + 1 < args.len() => {
                opts.emit_header_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--validate-lowering" => {
                opts.validate_lowering = true;
                i += 1;
            }
            "--receipt-out" if i + 1 < args.len() => {
                receipt_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--strict-coverage" => {
                strict_coverage = true;
                i += 1;
            }
            "--require-endpoint" if i + 1 < args.len() => {
                let Some(ep) = taut_verify::ProofEndpoint::parse(&args[i + 1]) else {
                    eprintln!(
                        "error: invalid `--require-endpoint` `{}` (expected hir|mir|kir|object|linked_image|process)",
                        args[i + 1]
                    );
                    return ExitCode::from(2);
                };
                require_endpoint = Some(ep);
                i += 2;
            }
            s if s.starts_with("--require-endpoint=") => {
                let raw = &s["--require-endpoint=".len()..];
                let Some(ep) = taut_verify::ProofEndpoint::parse(raw) else {
                    eprintln!(
                        "error: invalid `--require-endpoint` `{}` (expected hir|mir|kir|object|linked_image|process)",
                        raw
                    );
                    return ExitCode::from(2);
                };
                require_endpoint = Some(ep);
                i += 1;
            }
            "--emit-abi-json" if i + 1 < args.len() => {
                emit_abi_json = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-ts" if i + 1 < args.len() => {
                emit_ts = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-mjs" if i + 1 < args.len() => {
                emit_mjs = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-swift" if i + 1 < args.len() => {
                emit_swift = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-kotlin" if i + 1 < args.len() => {
                emit_kotlin = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-go" if i + 1 < args.len() => {
                emit_go = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-python" if i + 1 < args.len() => {
                emit_python = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-napi" if i + 1 < args.len() => {
                emit_napi = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-cpp" if i + 1 < args.len() => {
                emit_cpp = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-jni" if i + 1 < args.len() => {
                emit_jni = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-java" if i + 1 < args.len() => {
                emit_java = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-rust" if i + 1 < args.len() => {
                emit_rust = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-zig" if i + 1 < args.len() => {
                emit_zig = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-modulemap" if i + 1 < args.len() => {
                emit_modulemap = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--export" if i + 1 < args.len() => {
                export_langs = Some(args[i + 1].clone());
                i += 2;
            }
            "--export-dir" if i + 1 < args.len() => {
                export_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--python" if i + 1 < args.len() => {
                // Safety: single-threaded CLI option setup before compilation
                unsafe { env::set_var("TAUT_PYTHON", &args[i + 1]); }
                i += 2;
            }
            "--opt" if i + 1 < args.len() => {
                opts.opt_level = args[i + 1].clone();
                i += 2;
            }
            "--lib" if i + 1 < args.len() => {
                opts.output_kind = match args[i + 1].as_str() {
                    "static" => taut_llvm::llvm_aot::OutputKind::StaticLib,
                    "shared" | "dylib" | "so" => taut_llvm::llvm_aot::OutputKind::SharedLib,
                    "obj" | "object" => taut_llvm::llvm_aot::OutputKind::Object,
                    other => {
                        eprintln!("unknown --lib kind `{}` (expected `static`, `shared`, or `obj`)", other);
                        return ExitCode::from(2);
                    }
                };
                i += 2;
            }
            "-g" | "--debug" => {
                opts.debug_info = true;
                i += 1;
            }
            "--size" => {
                opts.optimize_size = true;
                opts.opt_level = "Oz".into();
                i += 1;
            }
            "--strip" => {
                opts.strip_symbols = true;
                i += 1;
            }
            "--no-runtime" => {
                opts.no_runtime = true;
                i += 1;
            }
            "--soname" | "--install-name" if i + 1 < args.len() => {
                opts.shared_soname = Some(args[i + 1].clone());
                i += 2;
            }
            s if s.starts_with("--soname=") => {
                opts.shared_soname = Some(s["--soname=".len()..].to_string());
                i += 1;
            }
            s if s.starts_with("--install-name=") => {
                opts.shared_soname = Some(s["--install-name=".len()..].to_string());
                i += 1;
            }
            "--report-size" => {
                report_size = true;
                i += 1;
            }
            "--profile-compile" => {
                profile_compile = true;
                i += 1;
            }
            "--checked-overflow" => {
                opts.checked_overflow = true;
                i += 1;
            }
            "--unchecked-overflow" => {
                opts.checked_overflow = false;
                i += 1;
            }
            "--target" if i + 1 < args.len() => {
                target_spec = Some(args[i + 1].clone());
                i += 2;
            }
            "--sysroot" if i + 1 < args.len() => {
                opts.sysroot = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--linker" if i + 1 < args.len() => {
                opts.linker = Some(args[i + 1].clone());
                i += 2;
            }
            "--pgo-gen" if i + 1 < args.len() => {
                opts.pgo_gen = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--pgo-use" if i + 1 < args.len() => {
                opts.pgo_use = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "-l" if i + 1 < args.len() => {
                opts.link_libs.push(args[i + 1].clone());
                i += 2;
            }
            "-L" if i + 1 < args.len() => {
                opts.link_dirs.push(args[i + 1].clone());
                i += 2;
            }
            "--c-src" if i + 1 < args.len() => {
                opts.extra_c_sources.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            s if s.starts_with("-l") && s.len() > 2 => {
                opts.link_libs.push(s[2..].to_string());
                i += 1;
            }
            s if s.starts_with("-L") && s.len() > 2 => {
                opts.link_dirs.push(s[2..].to_string());
                i += 1;
            }
            s if !s.starts_with('-') && file_arg.is_none() => {
                file_arg = Some(s.to_string());
                i += 1;
            }
            other => {
                eprintln!("unknown build argument `{}`", other);
                return ExitCode::from(2);
            }
        }
    }
    let Some(file) = file_arg else {
        eprintln!(
            "usage: taut build <file.taut> [-o <out>] [--opt O3] [--target <name|triple|json>] [--lib static|shared|obj] [--export python|node|swift|java|kotlin|cpp|rust|zig|go|all] [--export-dir <dir>] [-g]"
        );
        return ExitCode::from(2);
    };

    if backend_spec != "auto" && backend_spec != "llvm" && backend_spec != "kova" {
        eprintln!(
            "unknown `--backend` `{}` (expected `auto`, `kova`, or `llvm`)",
            backend_spec
        );
        return ExitCode::from(2);
    }

    if let Some(ref ts) = target_spec {
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(ts)));
    }
    let kova_target_supported = taut_kova::map_target_to_kova(
        target_spec.as_deref(),
        Path::new(&out_bin),
    )
    .is_ok();
    let has_llvm_exclusive_flags = opts.emit_ll_path.is_some()
        || opts.emit_header_path.is_some()
        || emit_abi_json.is_some()
        || emit_ts.is_some()
        || emit_mjs.is_some()
        || emit_swift.is_some()
        || emit_kotlin.is_some()
        || emit_go.is_some()
        || emit_python.is_some()
        || emit_napi.is_some()
        || emit_cpp.is_some()
        || emit_jni.is_some()
        || emit_java.is_some()
        || emit_rust.is_some()
        || emit_zig.is_some()
        || emit_modulemap.is_some()
        || export_langs.is_some()
        || emit_msl.is_some()
        || emit_wgsl.is_some()
        || emit_webgpu.is_some()
        || emit_cuda.is_some()
        || emit_hip.is_some()
        || emit_spirv_glsl.is_some()
        || emit_stablehlo.is_some()
        || emit_mlir.is_some()
        || opts.pgo_gen.is_some()
        || opts.pgo_use.is_some()
        || opts.no_runtime
        || opts.strip_symbols
        || opts.sysroot.is_some()
        || opts.linker.is_some()
        || opts.validate_lowering
        || std::env::var("TAUT_SANITIZE").is_ok_and(|s| !s.trim().is_empty())
        || std::env::var("TAUT_RT_LEGACY_C_PAL").as_deref() == Ok("1")
        || matches!(
            opts.output_kind,
            taut_llvm::llvm_aot::OutputKind::StaticLib | taut_llvm::llvm_aot::OutputKind::SharedLib
        );
    let try_kova_first = backend_spec == "kova"
        || (backend_spec == "auto"
            && taut_kova::is_kova_available()
            && !has_llvm_exclusive_flags
            && kova_target_supported);

    if !try_kova_first || backend_spec == "auto" {
        if let Some(tspec) = &target_spec {
            match taut_llvm::targets::resolve_target(tspec) {
                Ok(rt) => {
                    taut_syntax::set_active_target_cfg(Some(
                        taut_syntax::TargetCfg::from_target_str(&rt.llvm_target),
                    ));
                    opts.target_triple = Some(rt.llvm_target.clone());
                    opts.resolved_target = Some(rt);
                }
                Err(e) if !try_kova_first => {
                    taut_syntax::set_active_target_cfg(None);
                    eprintln!("error: {}", e);
                    return ExitCode::from(2);
                }
                Err(_) => {}
            }
        }
    }
    if opts.output_kind == taut_llvm::llvm_aot::OutputKind::Executable
        && Path::new(&out_bin)
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e == "o" || e == "obj")
    {
        opts.output_kind = taut_llvm::llvm_aot::OutputKind::Object;
    }

    let t_total = std::time::Instant::now();
    let t_load = std::time::Instant::now();
    let prog = match load_and_parse(&file) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let load_parse_ms = t_load.elapsed().as_secs_f64() * 1000.0;
    let t_verify = std::time::Instant::now();
    let (report, verify_cache_hit) = verify_program_cached(&prog);
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;
    if !report.ok {
        eprintln!("FAIL-CLOSED: verification failed for `{}`; refusing AOT build.", file);
        for d in &report.diagnostics {
            eprintln!("  error[{}] line {}: {}", d.code, d.span.line, d.message);
            for n in &d.notes {
                eprintln!("    note: {}", n);
            }
        }
        return ExitCode::from(1);
    }
    if let Some(ref art_dir) = emit_artifacts {
        match emit_comptime_artifacts_to_dir(&prog.comptime_artifacts, art_dir) {
            Ok(n) => println!(
                "Emitted {} comptime artifact(s) -> `{}`",
                n,
                art_dir.display()
            ),
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    }

    let mod_stem = Path::new(&file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("taut_mod")
        .to_string();
    let mod_id = super::pure_tools::sanitize_ident(&mod_stem);
    let class_name = to_pascal_case(&mod_stem);

    let emit_single = |target: &str, include_pub: bool, extra: &[(&str, &str)], fname: &str| -> Result<String, ExitCode> {
        super::pure_tools::run_polyglot_file(&prog, &mod_stem, target, include_pub, extra, fname)
            .map_err(|e| {
                eprintln!("error: {}", e);
                ExitCode::from(1)
            })
    };

    if let Some(p) = &emit_ts {
        let Ok(src) = emit_single("ts", true, &[], &format!("{mod_id}.d.ts")) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted TypeScript bindings -> `{}`", p.display());
    }
    if let Some(p) = &emit_mjs {
        let Ok(src) = emit_single("wasm-mjs", true, &[], &format!("{mod_id}.mjs")) else {
            return ExitCode::from(1);
        };
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        let _ = fs::write(p, src);
        println!("Emitted Wasm32 ESM Auto-Bridge -> `{}`", p.display());
    }
    if let Some(p) = &emit_swift {
        let Ok(src) = emit_single("swift", false, &[], "Bindings.swift") else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted Swift 6 Native Bridge -> `{}`", p.display());
    }
    if let Some(p) = &emit_modulemap {
        let hdr = opts
            .emit_header_path
            .as_ref()
            .and_then(|h| h.file_name())
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_else(|| format!("{}.h", mod_stem));
        let Ok(src) = emit_single("swift", false, &[("--header", &hdr)], "module.modulemap") else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted Swift module.modulemap -> `{}`", p.display());
    }
    if let Some(p) = &emit_kotlin {
        let Ok(src) = emit_single(
            "kotlin",
            true,
            &[("--kotlin-pkg", "com.taut.generated"), ("--java-class", &class_name)],
            &format!("{class_name}.kt"),
        ) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted Kotlin bindings -> `{}`", p.display());
    }
    if let Some(p) = &emit_java {
        let jni_lib = format!("{}_jni", mod_stem);
        let Ok(src) = emit_single(
            "jni",
            false,
            &[("--java-class", &class_name), ("--lib-name", &jni_lib)],
            &format!("{class_name}.java"),
        ) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted Java JNI class -> `{}`", p.display());
    }
    if let Some(p) = &emit_jni {
        let Ok(src) = emit_single("jni", false, &[("--java-class", &class_name)], &format!("{mod_id}_jni.c")) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted JNI C glue -> `{}`", p.display());
    }
    if let Some(p) = &emit_cpp {
        let Ok(src) = emit_single("cpp", false, &[("--cpp-ns", &mod_stem)], &format!("{mod_id}.hpp")) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted C++17 RAII header -> `{}`", p.display());
    }
    if let Some(p) = &emit_rust {
        let Ok(src) = emit_single("rust", false, &[("--lib-name", &mod_stem)], &format!("{mod_id}.rs")) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted Safe Rust bindings -> `{}`", p.display());
    }
    if let Some(p) = &emit_zig {
        let Ok(src) = emit_single("zig", false, &[], &format!("{mod_id}.zig")) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted Zig FFI bindings -> `{}`", p.display());
    }
    if let Some(p) = &emit_abi_json {
        let _ = fs::write(
            p,
            super::pure_tools::emit_abi_json_from_program(&prog, &mod_stem, false),
        );
        println!("Emitted ABI JSON manifest -> `{}`", p.display());
    }
    if let Some(dir) = &emit_python {
        let py_files = match super::pure_tools::run_polyglot_emit(&prog, &mod_stem, "python", false, &[]) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        };
        let _ = fs::create_dir_all(dir);
        let c_p = dir.join(format!("{}_pyext.c", mod_stem));
        let i_p = dir.join(format!("{}.pyi", mod_stem));
        if let Some(s) = py_files.get(&format!("{mod_id}_pyext.c")) {
            let _ = fs::write(&c_p, s);
        }
        if let Some(s) = py_files.get(&format!("{mod_id}.pyi")) {
            let _ = fs::write(&i_p, s);
        }
        println!("Emitted Python C-API extension -> `{}` + `{}`", c_p.display(), i_p.display());
    }
    if let Some(dir) = &emit_napi {
        let napi_files = match super::pure_tools::run_polyglot_emit(&prog, &mod_stem, "napi", false, &[]) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        };
        let _ = fs::create_dir_all(dir);
        let c_p = dir.join(format!("{}_napi.c", mod_stem));
        let d_p = dir.join(format!("{}.d.ts", mod_stem));
        if let Some(s) = napi_files.get(&format!("{mod_id}_napi.c")) {
            let _ = fs::write(&c_p, s);
        }
        if let Some(s) = napi_files.get(&format!("{mod_id}_napi.d.ts")) {
            let _ = fs::write(&d_p, s);
        }
        println!("Emitted Node-API v8 addon -> `{}` + `{}`", c_p.display(), d_p.display());
    }
    if let Some(p) = &emit_go {
        let hdr = opts
            .emit_header_path
            .as_ref()
            .and_then(|h| h.file_name())
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_else(|| "taut.h".into());
        let lib_stem = Path::new(&out_bin)
            .file_stem()
            .map(|s| s.to_string_lossy().trim_start_matches("lib").to_string())
            .unwrap_or_else(|| "taut".into());
        let Ok(src) = emit_single(
            "go",
            false,
            &[("--go-pkg", "main"), ("--header", &hdr), ("--lib-name", &lib_stem)],
            &format!("{mod_id}.go"),
        ) else {
            return ExitCode::from(1);
        };
        let _ = fs::write(p, src);
        println!("Emitted Go cgo bindings -> `{}`", p.display());
    }
    // Defer `opts.apply_verified_mir(&report.mir)` until after `try_kova_first` (unless `--export-langs`
    // is requested) so `--backend kova` never pays a redundant `VerifiedMir` clone in RAM.
    if export_langs.is_some() {
        opts.apply_verified_mir(&report.mir);
    }
    // Defer SSA MIR lowering into `ir_module` on `fastbin_cache=MISS` unless explicitly needed up front
    // (`--emit-mir` or `--export-langs`), avoiding wasted lowering on warm whole-build cache hits
    // and preventing duplicate lowering on cold builds.
    let mut mir_lower_ms = 0.0_f64;
    let eager_ssa_mir = if emit_mir.is_some() || export_langs.is_some() {
        let t_mir = std::time::Instant::now();
        let m = taut_mir::lower_program_to_ssa_mir(&prog, &report.mir.to_mir_hints());
        mir_lower_ms = t_mir.elapsed().as_secs_f64() * 1000.0;
        opts.apply_ssa_mir(&m);
        Some(m)
    } else {
        None
    };

    if let Some(exp_spec) = &export_langs {
        let out_dir = export_dir
            .clone()
            .unwrap_or_else(|| PathBuf::from(format!("target/export_{}", mod_stem)));
        println!(
            "Polyglot Export `{}` ({} proofs verified) -> `{}`:",
            file,
            report.proofs.len(),
            out_dir.display()
        );
        return match run_polyglot_export(&prog, &file, exp_spec, &out_dir, &opts) {
            Ok(()) => {
                println!("Polyglot Export Complete (all targets share deterministic Perceus RC, live_objects == 0).");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("Polyglot export failed: {}", e);
                ExitCode::from(1)
            }
        };
    }
    if let Some(p) = &emit_mir {
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        let ssa_mir_ref = eager_ssa_mir.as_ref().expect("eager_ssa_mir computed for --emit-mir");
        let _ = fs::write(p, taut_mir::format_mir(ssa_mir_ref));
        println!("Emitted Taut SSA/CFG MIR -> `{}`", p.display());
    }
    let mut build_receipt_ctx = if receipt_out.is_some() || strict_coverage || require_endpoint.is_some() {
        let base_receipt = taut_verify::build_verification_receipt(
            &prog,
            &report,
            &taut_verify::ReceiptBuildOptions {
                target: file.clone(),
                compiler_version: env!("CARGO_PKG_VERSION").to_string(),
                disk_cache_hit: verify_cache_hit,
                ..Default::default()
            },
        );
        let (tv_user_fns, tv_non_scalar_fns) = taut_verify::collect_tv_fn_metadata(&prog, false);
        Some((base_receipt, tv_user_fns, tv_non_scalar_fns))
    } else {
        None
    };
    if try_kova_first {
        let strict_kova = backend_spec == "kova";
        let proofs_len = report.proofs.len();
        let validate_lowering = opts.validate_lowering;
        let kova_out_kind = match opts.output_kind {
            taut_llvm::llvm_aot::OutputKind::Object => taut_kova::KovaOutputKind::Object,
            taut_llvm::llvm_aot::OutputKind::StaticLib => taut_kova::KovaOutputKind::StaticLib,
            taut_llvm::llvm_aot::OutputKind::SharedLib => taut_kova::KovaOutputKind::SharedLib,
            taut_llvm::llvm_aot::OutputKind::Executable => taut_kova::KovaOutputKind::Executable,
        };
        let disk_cache_enabled = !no_cache_flag
            && !save_temps_flag
            && env::var("TAUT_NO_CACHE").as_deref() != Ok("1")
            && env::var("TAUT_NO_DISK_CACHE").as_deref() != Ok("1");
        let base_kova_opts = taut_kova::KovaBuildOptions {
            module_name: mod_stem.clone(),
            opt_level: opts.opt_level.clone(),
            checked_overflow: opts.checked_overflow,
            debug_info: opts.debug_info,
            output_kind: kova_out_kind,
            no_runtime: opts.no_runtime,
            target_spec: target_spec.clone(),
            emit_kir_path: emit_kir.clone(),
            build_cache_dir: if disk_cache_enabled {
                Some(taut_syntax::cache::build_cache_dir())
            } else {
                None
            },
            print_return_value: true,
            force_run_stats_main: false,
            extra_c_sources: opts.extra_c_sources.clone(),
            link_libs: opts.link_libs.clone(),
            link_dirs: opts.link_dirs.clone(),
            shared_soname: opts.shared_soname.clone(),
            validate_lowering,
            meta: None,
            pkg_map: None,
        };
        let emit_kova_success = |art: taut_kova::KovaBuildArtifact,
                                 kmir_ms: f64,
                                 receipt_ctx: Option<(
                                     taut_verify::VerificationReceipt,
                                     Vec<String>,
                                     Vec<String>,
                                 )>|
         -> ExitCode {
            if let Some(kp) = &emit_kir {
                println!(
                    "Emitted Kova KIR v0.1 ({} bytes) -> `{}`",
                    art.kir_bytes,
                    kp.display()
                );
            }
            let cache_tag = format!("cache={}/{} obj", art.cache_hits, art.cache_total);
            println!(
                "Kova Built `{}` -> `{}` ({} bytes, target={}, {}, {} fn(s), {} bytes KIR, {} proofs verified, {} .nsw / {} .ovf ops, {} tailcalls)",
                file,
                art.output_path,
                art.binary_bytes,
                art.target_name,
                cache_tag,
                art.emitted_fns,
                art.kir_bytes,
                proofs_len,
                art.nsw_ops,
                art.ovf_ops,
                art.tailcalls
            );
            if profile_compile {
                let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
                println!("=== Compile Profile (`{}` via Kova) ===", file);
                println!("  load + parse + expand : {:>8.2} ms", load_parse_ms);
                println!(
                    "  verify (L0 + L1)      : {:>8.2} ms  (cache={}, {} proofs)",
                    verify_ms,
                    if verify_cache_hit { "HIT" } else { "MISS" },
                    proofs_len
                );
                println!(
                    "  SSA MIR lower         : {:>8.2} ms  (fastbin_cache={})",
                    kmir_ms,
                    if art.cache_hit { "HIT" } else { "MISS" }
                );
                println!("  KIR emit              : {:>8.2} ms", art.kir_emit_ms);
                if validate_lowering || art.tv_ms > 0.0 {
                    println!(
                        "  KIR translation valid.: {:>8.2} ms  (recognized={}, proved={}, skipped={} [not_emitted={}, non_scalar={}, unsupported_ir={}], failed=0)",
                        art.tv_ms,
                        art.tv_recognized,
                        art.tv_proved,
                        art.tv_skipped,
                        art.tv_skip_breakdown.not_emitted,
                        art.tv_skip_breakdown.non_scalar_sig,
                        art.tv_skip_breakdown.unsupported_ir,
                    );
                }
                println!(
                    "  kova compile          : {:>8.2} ms  (obj_cache={}/{})",
                    art.kova_compile_ms, art.cache_hits, art.cache_total
                );
                if art.link_ms > 0.0 {
                    println!("  cc link (shim)        : {:>8.2} ms", art.link_ms);
                }
                println!("  total                 : {:>8.2} ms", total_ms);
            }
            let exit_code = if let Some((mut receipt, tv_user_fns, tv_non_scalar_fns)) = receipt_ctx
            {
                if validate_lowering {
                    let tv_entry = taut_verify::build_kova_tv_coverage(
                        art.tv_recognized,
                        art.tv_proved,
                        art.tv_skipped,
                        art.tv_skip_breakdown.not_emitted,
                        art.tv_skip_breakdown.non_scalar_sig,
                        art.tv_skip_breakdown.unsupported_ir,
                        &tv_user_fns,
                        &tv_non_scalar_fns,
                        &mod_stem,
                        Path::new(&art.output_path),
                    );
                    receipt.obligation_classes.translation_validation = art.tv_proved;
                    receipt.append_layer_coverage(tv_entry);
                }
                finalize_build_receipt(
                    &receipt,
                    receipt_out.as_deref(),
                    strict_coverage,
                    require_endpoint,
                )
            } else {
                ExitCode::SUCCESS
            };
            taut_syntax::cache::maybe_spawn_async_gc(&taut_syntax::cache::cache_root());
            exit_code
        };

        // Whole-program pre-MIR Kova `fastbin_cache` lookup BEFORE SSA MIR lowering / KIR emit!
        let pre_fastbin_entry = if opts.emit_ll_path.is_none() && emit_kir.is_none() && !save_temps_flag && !no_cache_flag {
            taut_kova::resolve_pre_mir_fastbin_entry(
                &prog,
                &report,
                &base_kova_opts,
                Path::new(&out_bin),
            )
            .ok()
            .flatten()
        } else {
            None
        };
        if let Some(entry) = &pre_fastbin_entry
            && let Some(hit_art) = taut_kova::try_hit_pre_mir_fastbin(entry, Path::new(&out_bin))
        {
            return emit_kova_success(hit_art, 0.0, build_receipt_ctx.take());
        }

        if strict_kova {
            // Strict `--backend kova` cannot fall back to LLVM: drop eager MIR, LLVM BuildOptions,
            // and bulky proof/diagnostic traces right now, and pass OWNED `prog` + `report` so
            // frontend structures are freed BEFORE SSA MIR lowering and Kova codegen begin!
            drop(eager_ssa_mir);
            drop(opts);
            let mut prog = prog;
            let mut report = report;
            report.proofs = Vec::new();
            report.diagnostics = Vec::new();
            prog.comptime_artifacts = std::collections::BTreeMap::new();
            prog.comptime_diagnostics = Vec::new();
            let t_kmir = std::time::Instant::now();
            let kova_prep = taut_kova::prepare_owned_ssa_mir_meta_and_pkgs_for_kova(
                prog,
                report,
                target_spec.as_deref(),
            );
            let kmir_ms = t_kmir.elapsed().as_secs_f64() * 1000.0;
            let kova_build_res = match kova_prep {
                Ok((kova_mir, kova_meta, kova_pkg_map)) => {
                    let mut kova_opts = base_kova_opts;
                    kova_opts.meta = Some(kova_meta);
                    kova_opts.pkg_map = Some(kova_pkg_map);
                    taut_kova::compile_owned_mir_with_kova(kova_mir, Path::new(&out_bin), kova_opts)
                }
                Err(e) => Err(format!("Kova MIR lowering error: {}", e)),
            };
            return match kova_build_res {
                Ok(art) => {
                    if let Some(entry) = &pre_fastbin_entry {
                        taut_kova::store_pre_mir_fastbin(entry, Path::new(&out_bin), &art);
                    }
                    emit_kova_success(art, kmir_ms, build_receipt_ctx.take())
                }
                Err(e) => {
                    eprintln!("Kova build failed: {}", e);
                    ExitCode::from(1)
                }
            };
        }
        let t_kmir = std::time::Instant::now();
        let kova_prep = taut_kova::prepare_ssa_mir_meta_and_pkgs_for_kova(
            &prog,
            &report,
            target_spec.as_deref(),
        );
        let kmir_ms = t_kmir.elapsed().as_secs_f64() * 1000.0;
        let kova_build_res = match kova_prep {
            Ok((kova_mir, kova_meta, kova_pkg_map)) => {
                let mut kova_opts = base_kova_opts;
                kova_opts.meta = Some(kova_meta);
                kova_opts.pkg_map = Some(kova_pkg_map);
                taut_kova::compile_owned_mir_with_kova(kova_mir, Path::new(&out_bin), kova_opts)
            }
            Err(e) => Err(format!("Kova MIR lowering error: {}", e)),
        };
        match kova_build_res {
            Ok(art) => {
                if let Some(entry) = &pre_fastbin_entry {
                    taut_kova::store_pre_mir_fastbin(entry, Path::new(&out_bin), &art);
                }
                return emit_kova_success(art, kmir_ms, build_receipt_ctx.take());
            }
            Err(e) => {
                if !taut_llvm::llvm_aot::has_clang() {
                    eprintln!("Kova build failed: {}", e);
                    return ExitCode::from(1);
                }
                if env::var("TAUT_VERBOSE_BACKEND").as_deref() == Ok("1") {
                    eprintln!("note: Kova backend skipped ({}); falling back to LLVM AOT.", e);
                }
            }
        }
    }
    if opts.verified_mir.is_none() {
        opts.apply_verified_mir(&report.mir);
    }
    if let Some(p) = &emit_kir {
        let (kova_mir, kova_meta) =
            match taut_kova::prepare_ssa_mir_and_meta_for_kova(&prog, &report, target_spec.as_deref()) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("KIR lowering error: {}", e);
                    return ExitCode::from(1);
                }
            };
        let max_tc = target_spec
            .as_deref()
            .map(taut_kova::max_tailcall_args_for_kova_target)
            .unwrap_or_else(|| {
                if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
                    4
                } else if cfg!(target_arch = "x86_64") {
                    6
                } else {
                    8
                }
            });
        let target_is_x86_64 = target_spec
            .as_deref()
            .map(|t| {
                let low = t.to_ascii_lowercase();
                low.contains("x86_64") || low.contains("amd64") || low.contains("x64")
            })
            .unwrap_or(cfg!(target_arch = "x86_64"));
        let target_is_wasm32 = target_spec
            .as_deref()
            .is_some_and(|t| t.to_ascii_lowercase().contains("wasm"));
        let kir = match taut_kova::emit_kir_from_mir(
            &kova_mir,
            &taut_kova::KirEmitOptions {
                module_name: mod_stem.clone(),
                checked_overflow: opts.checked_overflow,
                rename_main_for_c_entry: false,
                root_fns: None,
                meta: Some(kova_meta),
                max_tailcall_args: max_tc,
                debug: opts.debug_info,
                target_is_x86_64,
                target_is_wasm32,
                no_runtime: opts.no_runtime,
                lib_export_mode: false,
            },
        ) {
            Ok(k) => k,
            Err(e) => {
                eprintln!("KIR emission error: {}", e);
                return ExitCode::from(1);
            }
        };
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        if let Err(e) = fs::write(p, &kir.kir_text) {
            eprintln!("failed to write KIR `{}`: {}", p.display(), e);
            return ExitCode::from(1);
        }
        println!(
            "Emitted Kova KIR v0.1 ({} bytes, {} fn(s), {} .nsw / {} .ovf ops) -> `{}`",
            kir.kir_text.len(),
            kir.emitted_fns.len(),
            kir.nsw_ops,
            kir.ovf_ops,
            p.display()
        );
    }
    let needs_gpu_export = [&emit_msl, &emit_cuda, &emit_hip, &emit_stablehlo, &emit_wgsl, &emit_webgpu, &emit_spirv_glsl, &emit_mlir]
        .iter()
        .any(|p| p.is_some());
    let gpu_analysis = if needs_gpu_export {
        let ga = report.mir.gpu_analysis();
        if let Err(error) = taut_syntax::gpu_ir::validate_graph_export_precision(&ga) {
            eprintln!("{error}");
            return ExitCode::from(1);
        }
        Some(ga)
    } else {
        None
    };
    let gpu_mod_stem = Path::new(&file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("taut_gpu");
    let emit_gpu_flag = |out_opt: &Option<PathBuf>, kind: &str, label: &str| -> Result<(), ExitCode> {
        if let Some(p) = out_opt {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = fs::create_dir_all(parent);
                }
            }
            let emitted = match taut_lower::gpu_bridge::emit_gpu_artifact(
                &prog,
                gpu_analysis.as_ref().unwrap(),
                gpu_mod_stem,
                kind,
                None,
            ) {
                Ok(source) => source,
                Err(error) => {
                    eprintln!("{error}");
                    return Err(ExitCode::from(1));
                }
            };
            if let Err(error) = fs::write(p, &emitted) {
                eprintln!("{}: {error}", p.display());
                return Err(ExitCode::from(1));
            }
            println!("Emitted {label} ({} bytes) -> `{}`", emitted.len(), p.display());
        }
        Ok(())
    };
    for (flag, kind, label) in [
        (&emit_msl, "msl", "Apple Metal MSL"),
        (&emit_wgsl, "wgsl", "WebGPU WGSL"),
        (&emit_cuda, "cuda", "NVIDIA CUDA C++/PTX"),
        (&emit_hip, "hip", "AMD ROCm HIP"),
        (&emit_spirv_glsl, "spirv-glsl", "Vulkan 1.3 GLSL/SPIR-V"),
        (&emit_stablehlo, "stablehlo", "Google TPU / XLA StableHLO MLIR"),
        (&emit_mlir, "mlir", "Pluggable Linalg+GPU MLIR"),
        (&emit_webgpu, "webgpu", "Browser WebGPU ESM Host"),
    ] {
        if let Err(code) = emit_gpu_flag(flag, kind, label) {
            return code;
        }
    }
    if opts.resolved_target.as_ref().is_some_and(|t| t.is_wasm())
        && matches!(opts.output_kind, taut_llvm::llvm_aot::OutputKind::Executable)
    {
        let wasm_label = if opts.resolved_target.as_ref().is_some_and(|t| t.is_wasm64()) {
            "Wasm64"
        } else {
            "Wasm32"
        };
        if taut_llvm::wasm_llvm::has_llvm_wasm32_toolchain() {
            return match taut_llvm::wasm_llvm::compile_program_to_wasm32_llvm(
                &prog,
                Path::new(&out_bin),
                &opts,
            ) {
                Ok(art) => {
                    println!(
                        "{} (Full LLVM + Perceus) Built `{}` -> `{}` ({} bytes, {} proofs verified)",
                        wasm_label,
                        file,
                        art.output_path,
                        art.binary_bytes,
                        report.proofs.len()
                    );
                    if profile_compile {
                        let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
                        println!("=== Compile Profile (`{}`) ===", file);
                        println!("  load + parse + expand : {:>8.2} ms", load_parse_ms);
                        println!("  verify (L0 + L1)      : {:>8.2} ms  (cache={}, {} proofs)", verify_ms, if verify_cache_hit { "HIT" } else { "MISS" }, report.proofs.len());
                        println!("  SSA MIR lower         : {:>8.2} ms", mir_lower_ms);
                        println!("  LLVM IR emit          : {:>8.2} ms", art.ir_emit_ms);
                        println!("  clang + link (wasm)   : {:>8.2} ms", art.clang_link_ms);
                        println!("  total                 : {:>8.2} ms", total_ms);
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("{} LLVM build failed: {}", wasm_label, e);
                    ExitCode::from(1)
                }
            };
        }
        return match super::pure_wasm::compile_program_to_wasm_via_pure_tool(&prog, &report) {
            Ok(bytes) => {
                if let Some(parent) = Path::new(&out_bin).parent() {
                    let _ = fs::create_dir_all(parent);
                }
                if let Err(e) = fs::write(&out_bin, &bytes) {
                    eprintln!("failed to write `{}`: {}", out_bin, e);
                    return ExitCode::from(1);
                }
                println!("Wasm32 Built `{}` -> `{}` ({} bytes, {} proofs verified)", file, out_bin, bytes.len(), report.proofs.len());
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("Wasm32 build failed: {}", e);
                ExitCode::from(1)
            }
        };
    }

    if opts.build_cache_dir.is_none() {
        opts.build_cache_dir = Some(taut_syntax::cache::build_cache_dir());
    }

    // Extract display/profile metadata and drop `report` + `eager_ssa_mir` BEFORE entering LLVM AOT;
    // `compile_owned_with_options` then drops `prog` and heavy frontend maps inside `opts` right
    // after LLVM IR emission and BEFORE spawning bounded `clang` compilation workers.
    let proofs_len = report.proofs.len();
    let safe_indices_len = report.mir.proved_safe_indices.len();
    let no_overflow_len = report.mir.proved_no_overflow.len();
    let source_files_len = prog.source_files.len().saturating_sub(1);
    let items_len = prog.items.len();
    let kind_str = match opts.output_kind {
        taut_llvm::llvm_aot::OutputKind::Executable => "native binary",
        taut_llvm::llvm_aot::OutputKind::StaticLib => "static library",
        taut_llvm::llvm_aot::OutputKind::SharedLib => "shared library",
        taut_llvm::llvm_aot::OutputKind::Object => "relocatable object",
    };
    let target_info = opts
        .resolved_target
        .as_ref()
        .map(|rt| {
            format!(
                ", target={}{}",
                rt.llvm_target,
                if rt.freestanding { " [freestanding]" } else { "" }
            )
        })
        .unwrap_or_default();
    let debug_info = opts.debug_info;
    let optimize_size = opts.optimize_size;
    let strip_symbols = opts.strip_symbols;
    let validate_lowering = opts.validate_lowering;
    let bdir_for_size = opts
        .build_cache_dir
        .clone()
        .unwrap_or_else(taut_llvm::llvm_aot::default_build_cache_dir);
    drop(report);
    drop(eager_ssa_mir);

    match taut_llvm::llvm_aot::compile_owned_with_options(prog, Path::new(&out_bin), opts) {
        Ok(art) => {
            println!(
                "LLVM AOT Built `{}` -> `{}` ({} bytes {}, {} bytes LLVM IR, opt={}, debug={}{}, cache={}/{} obj, {} proofs verified, {} bounds checks eliminated, {} overflow-free ops)",
                file,
                art.output_path,
                art.binary_bytes,
                kind_str,
                art.llvm_ir_bytes,
                art.opt_level,
                debug_info,
                target_info,
                art.cached_objects,
                art.cached_objects + art.compiled_objects,
                proofs_len,
                safe_indices_len,
                no_overflow_len
            );
            if report_size {
                let vdir = taut_syntax::cache::verify_cache_dir();
                let (c_files, c_bytes) = taut_llvm::llvm_aot::cache_dir_stats(&bdir_for_size);
                let (v_files, v_bytes) = taut_llvm::llvm_aot::cache_dir_stats(&vdir);
                println!(
                    "Artifact Size Report:\n  output binary : {:>10} bytes ({:.1} KiB)  [opt={}, strip={}]\n  LLVM IR total : {:>10} bytes ({:.1} KiB)\n  obj cache     : {:>10} bytes ({:.1} KiB, {} files) in `{}`\n  verify cache  : {:>10} bytes ({:.1} KiB, {} files) in `{}`",
                    art.binary_bytes,
                    art.binary_bytes as f64 / 1024.0,
                    art.opt_level,
                    strip_symbols || (optimize_size && !debug_info),
                    art.llvm_ir_bytes,
                    art.llvm_ir_bytes as f64 / 1024.0,
                    c_bytes,
                    c_bytes as f64 / 1024.0,
                    c_files,
                    bdir_for_size.display(),
                    v_bytes,
                    v_bytes as f64 / 1024.0,
                    v_files,
                    vdir.display()
                );
            }
            if profile_compile {
                let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
                println!("=== Compile Profile (`{}`) ===", file);
                println!("  load + parse + expand : {:>8.2} ms  ({} file(s), {} item(s))", load_parse_ms, source_files_len, items_len);
                println!(
                    "  verify (L0 + L1)      : {:>8.2} ms  (cache={}, {} proofs)",
                    verify_ms,
                    if verify_cache_hit { "HIT" } else { "MISS" },
                    proofs_len
                );
                println!("  SSA MIR lower         : {:>8.2} ms", mir_lower_ms);
                println!(
                    "  LLVM IR emit          : {:>8.2} ms  (fastbin_cache={})",
                    art.ir_emit_ms,
                    if art.whole_build_cache_hit { "HIT" } else { "MISS" }
                );
                if validate_lowering || art.tv_ms > 0.0 {
                    println!("  translation valid.    : {:>8.2} ms", art.tv_ms);
                }
                println!(
                    "  clang + link          : {:>8.2} ms  (obj_cache={}/{})",
                    art.clang_link_ms,
                    art.cached_objects,
                    art.cached_objects + art.compiled_objects
                );
                println!("  total                 : {:>8.2} ms", total_ms);
            }
            let exit_code = if let Some((mut receipt, tv_user_fns, tv_non_scalar_fns)) =
                build_receipt_ctx.take()
            {
                if validate_lowering {
                    let mut tv_entry = taut_verify::build_kova_tv_coverage(
                        tv_user_fns.len(),
                        tv_user_fns.len().saturating_sub(tv_non_scalar_fns.len()),
                        tv_non_scalar_fns.len(),
                        0,
                        tv_non_scalar_fns.len(),
                        0,
                        &tv_user_fns,
                        &tv_non_scalar_fns,
                        &mod_stem,
                        Path::new(&art.output_path),
                    );
                    tv_entry.layer = "llvm_mir_ir_tv".into();
                    tv_entry.endpoint = taut_verify::ProofEndpoint::Mir;
                    for sk in &mut tv_entry.skipped {
                        sk.property = "mir_llvm_ir_equiv".into();
                    }
                    tv_entry.verdict = tv_entry.expected_verdict();
                    receipt.append_layer_coverage(tv_entry);
                }
                finalize_build_receipt(
                    &receipt,
                    receipt_out.as_deref(),
                    strict_coverage,
                    require_endpoint,
                )
            } else {
                ExitCode::SUCCESS
            };
            // Detached zero-latency post-build async GC (throttled by cooldown stamp).
            taut_syntax::cache::maybe_spawn_async_gc(&taut_syntax::cache::cache_root());
            exit_code
        }
        Err(e) => {
            eprintln!("LLVM AOT build failed: {}", e);
            ExitCode::from(1)
        }
    }
}

