//! Thin Pure-Taut GPU Compiler Bridge (`D-75` Stage 1 Wave 1D).
//!
//! Replaces the retired `crates/taut-gpu` Rust crate by serializing pure AST + analysis data
//! via `taut_syntax::gpu_bundle_json` and invoking the cached Pure-Taut native compiler
//! (`packages/taut-gpu/graph/main.taut`, built on demand into `cache_root()/pure_tools/`).
//! Contains ZERO Rust shader emission and ZERO `taut-verify` dependency.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};
use taut_syntax::gpu_ir::{
    GpuProgramAnalysis, replace_embedded_gpu_calls, scan_embedded_gpu_calls,
    validate_graph_export_precision,
};
use taut_syntax::Program;

pub type PureToolBuilderFn = fn(&str, &str) -> Result<PathBuf, String>;

static PURE_TOOL_BUILDER: OnceLock<PureToolBuilderFn> = OnceLock::new();

/// Registers the in-process CLI builder (`pure_tools::ensure_pure_tool_bin`) so `taut` CLI
/// builds the Pure-Taut GPU compiler without recursively spawning itself.
pub fn register_pure_tool_builder(builder: PureToolBuilderFn) {
    let _ = PURE_TOOL_BUILDER.set(builder);
}

fn sanitize_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len().max(1));
    if s.as_bytes().first().is_some_and(|b| b.is_ascii_digit()) {
        out.push('_');
    }
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "taut_gpu".into()
    } else {
        out
    }
}

fn make_unique_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = env::temp_dir().join(format!("{}_{}_{}", prefix, std::process::id(), nanos));
    fs::create_dir_all(&dir)
        .map_err(|e| format!("failed to create temp dir `{}`: {}", dir.display(), e))?;
    Ok(dir)
}

pub const PURE_TOOL_SKIP_DIRS: &[&str] = &["target", ".lake", ".git", ".taut-cache", "build"];

fn collect_taut_sources_recursive(
    root: &Path,
    dir: &Path,
    prefix: &str,
    files: &mut Vec<(String, PathBuf)>,
    strict: bool,
) -> Result<(), String> {
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) if !strict => return Ok(()),
        Err(e) => return Err(format!("failed to read `{}`: {}", dir.display(), e)),
    };
    let mut subdirs: Vec<PathBuf> = Vec::new();
    for entry in entries.flatten() {
        let p = entry.path();
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_dir() {
            let dname = entry.file_name();
            let dname_str = dname.to_string_lossy();
            if !PURE_TOOL_SKIP_DIRS.contains(&dname_str.as_ref()) {
                subdirs.push(p);
            }
        } else if ft.is_file() && p.extension().and_then(|s| s.to_str()) == Some("taut") {
            let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if !fname.ends_with("_test.taut") {
                let rel = p
                    .strip_prefix(root)
                    .unwrap_or(&p)
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy())
                    .collect::<Vec<_>>()
                    .join("/");
                let key = if prefix.is_empty() {
                    rel
                } else {
                    format!("{prefix}/{rel}")
                };
                files.push((key, p));
            }
        }
    }
    subdirs.sort();
    for sd in subdirs {
        collect_taut_sources_recursive(root, &sd, prefix, files, strict)?;
    }
    Ok(())
}

/// Fingerprint of the running `taut` executable (canonical path, byte len, mtime secs/nanos)
/// so rebuilding `taut` within the same `CARGO_PKG_VERSION` always invalidates cached tools (`DEF-147`).
pub fn current_exe_identity() -> String {
    if let Ok(exe) = env::current_exe() {
        let canon = exe.canonicalize().unwrap_or(exe);
        if let Ok(meta) = fs::metadata(&canon) {
            let len = meta.len();
            let (secs, nanos) = meta
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map(|d| (d.as_secs(), d.subsec_nanos()))
                .unwrap_or((0, 0));
            return format!("{}:{}:{}:{}", canon.display(), len, secs, nanos);
        }
        return canon.display().to_string();
    }
    String::new()
}

/// Deterministic 128-bit content hash over all non-test `.taut` sources recursively under `pkg_dir`
/// (plus sibling `tile/` and `shader/` directories for `packages/taut-gpu/graph`) plus compiler
/// version, explicit running-executable identity, and host OS/arch (`DEF-147`).
pub fn hash_gpu_tool_sources_with_exe_id(pkg_dir: &Path, exe_id: &str) -> Result<String, String> {
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    collect_taut_sources_recursive(pkg_dir, pkg_dir, "", &mut files, true)?;
    if pkg_dir.file_name().and_then(|s| s.to_str()) == Some("graph")
        && let Some(parent) = pkg_dir.parent()
    {
        let tile_dir = parent.join("tile");
        let shader_dir = parent.join("shader");
        collect_taut_sources_recursive(&tile_dir, &tile_dir, "tile", &mut files, false)?;
        collect_taut_sources_recursive(&shader_dir, &shader_dir, "shader", &mut files, false)?;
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
    feed(b"taut-pure-tool-v2|");
    feed(env!("CARGO_PKG_VERSION").as_bytes());
    feed(b"|");
    feed(exe_id.as_bytes());
    feed(b"|");
    feed(env::consts::OS.as_bytes());
    feed(b"|");
    feed(env::consts::ARCH.as_bytes());
    feed(b"|");
    for (name, path) in &files {
        feed(name.as_bytes());
        feed(b":");
        let data = fs::read(path)
            .map_err(|e| format!("failed to read `{}`: {}", path.display(), e))?;
        feed(&data);
        feed(b"\0");
    }
    Ok(format!("{:016x}{:016x}", h1, h2))
}

/// Deterministic 128-bit content hash over all non-test `.taut` sources recursively under `pkg_dir`
/// (plus sibling `tile/` and `shader/` directories for `packages/taut-gpu/graph`).
pub fn hash_gpu_tool_sources(pkg_dir: &Path) -> Result<String, String> {
    hash_gpu_tool_sources_with_exe_id(pkg_dir, &current_exe_identity())
}

fn find_gpu_graph_entry() -> Result<PathBuf, String> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(pdir) = env::var("TAUT_PACKAGES_DIR") {
        let trimmed = pdir.trim();
        if !trimmed.is_empty() {
            candidates.push(PathBuf::from(trimmed).join("taut-gpu/graph/main.taut"));
        }
    }
    for env_key in ["TAUT_STD_DIR", "TAUT_STD"] {
        if let Ok(sdir) = env::var(env_key) {
            let trimmed = sdir.trim();
            if !trimmed.is_empty()
                && let Some(parent) = PathBuf::from(trimmed).parent()
            {
                candidates.push(parent.join("packages/taut-gpu/graph/main.taut"));
            }
        }
    }
    if let Ok(cwd) = env::current_dir() {
        let mut cur: Option<&Path> = Some(cwd.as_path());
        for _ in 0..8 {
            if let Some(dir) = cur {
                candidates.push(dir.join("packages/taut-gpu/graph/main.taut"));
                cur = dir.parent();
            } else {
                break;
            }
        }
    }
    if let Ok(exe) = env::current_exe() {
        let mut cur = exe.parent();
        for _ in 0..8 {
            if let Some(dir) = cur {
                candidates.push(dir.join("packages/taut-gpu/graph/main.taut"));
                candidates.push(dir.join("share/taut/packages/taut-gpu/graph/main.taut"));
                cur = dir.parent();
            } else {
                break;
            }
        }
    }
    candidates.push(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/taut-gpu/graph/main.taut"),
    );
    for c in candidates {
        if c.is_file() {
            return Ok(c.canonicalize().unwrap_or(c));
        }
    }
    Err("unable to locate Pure-Taut GPU compiler `packages/taut-gpu/graph/main.taut`".into())
}

fn find_taut_compiler_exe() -> PathBuf {
    if let Ok(v) = env::var("TAUT_BIN") {
        let p = PathBuf::from(v.trim());
        if p.is_file() {
            return p;
        }
    }
    let ext = if cfg!(windows) { ".exe" } else { "" };
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for rel in [
        format!("target/release/taut{ext}"),
        format!("target/debug/taut{ext}"),
    ] {
        let p = root.join(rel);
        if p.is_file() {
            return p;
        }
    }
    if let Ok(home) = env::var("HOME") {
        let local = PathBuf::from(home).join(format!(".local/bin/taut{ext}"));
        if local.is_file() {
            return local;
        }
    }
    PathBuf::from(format!("taut{ext}"))
}

fn ensure_gpu_tool_bin() -> Result<PathBuf, String> {
    if let Ok(override_path) = env::var("TAUT_GPU_GRAPH_BIN") {
        let p = PathBuf::from(override_path.trim());
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Some(builder) = PURE_TOOL_BUILDER.get() {
        return builder("taut-gpu/graph", "TAUT_GPU_GRAPH_BIN");
    }
    let entry = find_gpu_graph_entry()?;
    let pkg_dir = entry
        .parent()
        .ok_or_else(|| format!("invalid GPU tool entry `{}`", entry.display()))?;
    let digest = hash_gpu_tool_sources(pkg_dir)?;
    let safe_pkg = sanitize_ident("taut-gpu/graph");
    let ext = if cfg!(windows) { ".exe" } else { "" };
    let cache_dir = taut_syntax::cache::cache_root().join("pure_tools");
    let cached_bin = cache_dir.join(format!("{}_{}{}", safe_pkg, &digest[..16], ext));
    if cached_bin.is_file() {
        return Ok(cached_bin);
    }
    fs::create_dir_all(&cache_dir)
        .map_err(|e| format!("failed to create `{}`: {}", cache_dir.display(), e))?;
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_bin = cache_dir.join(format!(
        "{}_{}_tmp_{}_{}{}",
        safe_pkg,
        &digest[..16],
        std::process::id(),
        nanos,
        ext
    ));
    let taut_bin = find_taut_compiler_exe();
    let out = Command::new(&taut_bin)
        .args([
            "build",
            entry.to_str().unwrap_or(""),
            "--opt",
            "O1",
            "-o",
            tmp_bin.to_str().unwrap_or(""),
        ])
        .output()
        .map_err(|e| format!("failed to invoke `{}` to build Pure-Taut GPU tool: {e}", taut_bin.display()))?;
    if !out.status.success() {
        let _ = fs::remove_file(&tmp_bin);
        return Err(format!(
            "failed to build Pure-Taut GPU compiler `packages/taut-gpu/graph/main.taut`:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    if let Err(rename_err) = fs::rename(&tmp_bin, &cached_bin) {
        if cached_bin.is_file() {
            let _ = fs::remove_file(&tmp_bin);
        } else {
            let _ = fs::remove_file(&tmp_bin);
            return Err(format!(
                "failed to finalize Pure-Taut GPU tool `{}`: {}",
                cached_bin.display(),
                rename_err
            ));
        }
    }
    Ok(cached_bin)
}

fn invoke_gpu_bundle_tool(
    bundle_path: &Path,
    emit_kind: &str,
    opt_spec: Option<&str>,
    out_path: &Path,
) -> Result<String, String> {
    let bin = ensure_gpu_tool_bin()?;
    let mut cmd = Command::new(&bin);
    cmd.args([
        "--bundle",
        bundle_path.to_str().unwrap_or(""),
        "--emit",
        emit_kind,
        "--out",
        out_path.to_str().unwrap_or(""),
    ]);
    if let Some(spec) = opt_spec {
        cmd.args(["--opt", spec]);
    }
    let output = cmd
        .output()
        .map_err(|e| format!("failed to invoke Pure-Taut GPU compiler `{}`: {e}", bin.display()))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let combined = if !stderr.trim().is_empty() {
            stderr.trim()
        } else {
            stdout.trim()
        };
        let cleaned = combined.strip_prefix("error: ").unwrap_or(combined);
        return Err(cleaned.to_string());
    }
    fs::read_to_string(out_path)
        .map_err(|e| format!("failed to read emitted GPU artifact `{}`: {e}", out_path.display()))
}

/// Emits a GPU shader/graph artifact (`msl|wgsl|webgpu|cuda|hip|spirv-glsl|stablehlo|mlir|plan|msl-opt|cuda-opt|stablehlo-opt|plan-opt`)
/// via the cached Pure-Taut GPU compiler (`packages/taut-gpu/{shader,tile,graph}/`).
pub fn emit_gpu_artifact(
    program: &Program,
    analysis: &GpuProgramAnalysis,
    mod_name: &str,
    emit_kind: &str,
    opt_spec: Option<&str>,
) -> Result<String, String> {
    validate_graph_export_precision(analysis)?;
    let is_wgsl = matches!(emit_kind, "wgsl" | "webgpu" | "mjs");
    let bundle_json = taut_syntax::gpu_bundle_json::export_gpu_bundle_json(
        program, analysis, mod_name, is_wgsl,
    );
    let tmp_dir = make_unique_temp_dir("taut_gpu_emit")?;
    let bundle_path = tmp_dir.join("bundle.json");
    let out_path = tmp_dir.join("artifact.out");
    let write_res = fs::write(&bundle_path, &bundle_json)
        .map_err(|e| format!("failed to write `{}`: {e}", bundle_path.display()));
    let res = match write_res {
        Ok(()) => invoke_gpu_bundle_tool(&bundle_path, emit_kind, opt_spec, &out_path),
        Err(e) => Err(e),
    };
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}

/// Replaces compile-time `gpu_embedded_{msl,wgsl,cuda,stablehlo,plan}()` and
/// `gpu_embedded_{msl,plan,cuda,stablehlo}_opt("...")` calls with string literals synthesized
/// by the Pure-Taut GPU compiler (`packages/taut-gpu/{shader,tile,graph}/`).
/// Zero overhead fast-path when the program contains no `gpu_embedded_*` calls.
pub fn inline_embedded_gpu_shaders_with_analysis(
    prog: &mut Program,
    analysis: &GpuProgramAnalysis,
) -> Result<(), String> {
    let needs = scan_embedded_gpu_calls(prog);
    if needs.is_empty() {
        return Ok(());
    }
    validate_graph_export_precision(analysis)?;

    let tmp_dir = make_unique_temp_dir("taut_gpu_inline")?;
    let need_non_wgsl =
        needs.basic[0] || needs.basic[2] || needs.basic[3] || needs.basic[4] || !needs.opt_specs.is_empty();
    let non_wgsl_path = tmp_dir.join("bundle_native.json");
    let wgsl_path = tmp_dir.join("bundle_wgsl.json");

    let run = (|| -> Result<(), String> {
        if need_non_wgsl {
            let j = taut_syntax::gpu_bundle_json::export_gpu_bundle_json(
                prog, analysis, "taut_gpu", false,
            );
            fs::write(&non_wgsl_path, j)
                .map_err(|e| format!("failed to write `{}`: {e}", non_wgsl_path.display()))?;
        }
        if needs.basic[1] {
            let j = taut_syntax::gpu_bundle_json::export_gpu_bundle_json(
                prog, analysis, "taut_gpu", true,
            );
            fs::write(&wgsl_path, j)
                .map_err(|e| format!("failed to write `{}`: {e}", wgsl_path.display()))?;
        }

        let msl_src = if needs.basic[0] {
            Some(invoke_gpu_bundle_tool(&non_wgsl_path, "msl", None, &tmp_dir.join("out.metal"))?)
        } else {
            None
        };
        let wgsl_src = if needs.basic[1] {
            Some(invoke_gpu_bundle_tool(&wgsl_path, "wgsl", None, &tmp_dir.join("out.wgsl"))?)
        } else {
            None
        };
        let cuda_src = if needs.basic[2] {
            Some(invoke_gpu_bundle_tool(&non_wgsl_path, "cuda", None, &tmp_dir.join("out.cu"))?)
        } else {
            None
        };
        let shlo_src = if needs.basic[3] {
            Some(invoke_gpu_bundle_tool(&non_wgsl_path, "stablehlo", None, &tmp_dir.join("out.mlir"))?)
        } else {
            None
        };
        let plan_src = if needs.basic[4] {
            let env_opt = env::var("TAUT_GPU_OPT").ok();
            Some(invoke_gpu_bundle_tool(
                &non_wgsl_path,
                "plan",
                env_opt.as_deref(),
                &tmp_dir.join("out.plan"),
            )?)
        } else {
            None
        };

        let mut opt_cache: BTreeMap<(u8, String), String> = BTreeMap::new();
        for (idx, (kind, spec)) in needs.opt_specs.iter().enumerate() {
            let emit_kind = match *kind {
                0 => "msl-opt",
                1 => "plan-opt",
                2 => "cuda-opt",
                3 => "stablehlo-opt",
                _ => continue,
            };
            let out_file = tmp_dir.join(format!("opt_{idx}.out"));
            let val = invoke_gpu_bundle_tool(&non_wgsl_path, emit_kind, Some(spec), &out_file)?;
            opt_cache.insert((*kind, spec.clone()), val);
        }

        let srcs: [Option<&str>; 5] = [
            msl_src.as_deref(),
            wgsl_src.as_deref(),
            cuda_src.as_deref(),
            shlo_src.as_deref(),
            plan_src.as_deref(),
        ];
        replace_embedded_gpu_calls(prog, &srcs, &opt_cache);
        Ok(())
    })();

    let _ = fs::remove_dir_all(&tmp_dir);
    run
}
