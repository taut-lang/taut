//! `taut api` (Go-style frozen stdlib contract spec + Pure-Taut Liskov checker) and
//! `taut toolchain` (bundled `~/.taut/toolchains/` manager & startup re-exec dispatcher) (`D-70`).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use taut_pkg::toolchain::{
    ToolchainDispatch, ToolchainMode, TautVersion, discover_api_dir,
    find_installed_toolchain_in, list_installed_toolchains, resolve_toolchain_dispatch,
    toolchains_root,
};

// =========================================================================
// Startup `TAUT_TOOLCHAIN` Re-Exec Dispatch
// =========================================================================

/// Inspects `TAUT_TOOLCHAIN` (`local` | `auto` | `tautX.Y.Z`) and enclosing `taut.toml`
/// before subcommand execution. Returns `Some(ExitCode)` if execution was handed off to
/// a bundled toolchain under `~/.taut/toolchains/taut-<ver>/` or if configuration is invalid.
pub(crate) fn maybe_reexec_toolchain(args: &[String]) -> Option<ExitCode> {
    if env::var("TAUT_TOOLCHAIN_REEXEC").as_deref() == Ok("1") {
        return None;
    }
    let subcmd = args.get(1).map(String::as_str).unwrap_or("");
    if matches!(
        subcmd,
        "" | "toolchain" | "version" | "-V" | "--version" | "help" | "-h" | "--help"
    ) {
        return None;
    }
    let mode = match ToolchainMode::from_env() {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {}", e);
            return Some(ExitCode::from(2));
        }
    };
    if mode == ToolchainMode::Local {
        return None;
    }

    let probe_path = infer_target_path_from_args(&args[2..])
        .unwrap_or_else(|| env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
    let manifest = match taut_pkg::find_enclosing_manifest_unchecked(&probe_path) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {}", e);
            return Some(ExitCode::from(1));
        }
    };
    let tc_root = toolchains_root();
    let dispatch = match resolve_toolchain_dispatch(
        manifest.as_ref(),
        env!("CARGO_PKG_VERSION"),
        &mode,
        tc_root.as_deref(),
    ) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error: {}", e);
            return Some(ExitCode::from(1));
        }
    };

    match dispatch {
        ToolchainDispatch::UseCurrent => None,
        ToolchainDispatch::SwitchTo(tc) => {
            let mut cmd = Command::new(&tc.bin_path);
            cmd.args(&args[1..]);
            cmd.env("TAUT_TOOLCHAIN_REEXEC", "1");
            if let Some(ref std_dir) = tc.std_dir {
                cmd.env("TAUT_STD_DIR", std_dir);
            }
            if env::var_os("TAUT_API_DIR").is_none()
                && let Some(ref api_dir) = tc.api_dir
            {
                cmd.env("TAUT_API_DIR", api_dir);
            }
            match cmd.status() {
                Ok(st) => {
                    let code = st.code().unwrap_or(1);
                    Some(ExitCode::from((code.clamp(0, 255)) as u8))
                }
                Err(e) => {
                    eprintln!(
                        "error: failed to execute bundled toolchain `{}` (`{}`): {}",
                        tc.version.toolchain_tag(),
                        tc.bin_path.display(),
                        e
                    );
                    Some(ExitCode::from(127))
                }
            }
        }
    }
}

fn infer_target_path_from_args(sub_args: &[String]) -> Option<PathBuf> {
    let mut skip_next = false;
    for a in sub_args {
        if skip_next {
            skip_next = false;
            continue;
        }
        if a == "--" {
            break;
        }
        if a.starts_with('-') {
            if matches!(
                a.as_str(),
                "-o" | "--backend"
                    | "--opt"
                    | "--lib"
                    | "--target"
                    | "--sysroot"
                    | "--linker"
                    | "--format"
                    | "--filter"
                    | "--std-dir"
                    | "--api-dir"
                    | "--out"
                    | "--pkg"
                    | "--emit-proofs"
                    | "--export-lean4"
                    | "--receipt-out"
                    | "--emit-meta"
                    | "--prewarm-std-cache"
                    | "--lcov-out"
                    | "--sarif-out"
                    | "--md-out"
                    | "--html-out"
                    | "--json-out"
                    | "--badge-out"
                    | "--diff-base"
            ) {
                skip_next = true;
            }
            continue;
        }
        let p = PathBuf::from(a);
        if p.exists() {
            return Some(p);
        }
    }
    None
}

// =========================================================================
// `taut api` Subcommand -> Pure-Taut `packages/taut-pkg/api/` (`D-70` / `D-75`)
// =========================================================================

pub(crate) fn cmd_api(args: &[String]) -> ExitCode {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!(
            "usage: taut api <dump|generate|check|diff|next|--self-test> [OPTIONS]\n  \
             taut api dump     [--std-dir <path>] [--out <path>] [--pkg <prefix>]\n  \
             taut api check    [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--require-next] [--json]\n  \
             taut api diff     [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--json]\n  \
             taut api next     [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--tag <id>]"
        );
        return ExitCode::from(2);
    };
    match sub {
        "dump" | "generate" => run_pure_api_tool("generate", &args[1..], false),
        "check" => run_pure_api_tool("check", &args[1..], true),
        "diff" => run_pure_api_tool("diff", &args[1..], true),
        "next" => run_pure_api_tool("next", &args[1..], true),
        "--self-test" | "self-test" => run_pure_api_self_test(),
        "-h" | "--help" | "help" => {
            println!(
                "usage: taut api <dump|generate|check|diff|next|--self-test> [OPTIONS]\n  \
                 taut api dump     [--std-dir <path>] [--out <path>] [--pkg <prefix>]\n  \
                 taut api check    [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--require-next] [--json]\n  \
                 taut api diff     [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--json]\n  \
                 taut api next     [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--tag <id>]"
            );
            ExitCode::SUCCESS
        }
        other => {
            eprintln!(
                "error: unknown `taut api` subcommand `{}` (expected `dump`, `generate`, `check`, `diff`, `next`, or `--self-test`)",
                other
            );
            ExitCode::from(2)
        }
    }
}

fn resolve_std_dir_arg(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.is_dir() {
            return Ok(p.to_path_buf());
        }
        return Err(format!(
            "specified `--std-dir` `{}` does not exist",
            p.display()
        ));
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    taut_pkg::discover_std_root(&cwd).ok_or_else(|| {
        "could not locate `std/` directory (pass `--std-dir <path>` or set `TAUT_STD_DIR`)"
            .to_string()
    })
}

fn resolve_api_dir_arg(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.is_dir() {
            return Ok(p.to_path_buf());
        }
        return Err(format!(
            "specified `--api-dir` `{}` does not exist",
            p.display()
        ));
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    discover_api_dir(&cwd).ok_or_else(|| {
        "could not locate `api/` directory (pass `--api-dir <path>` or set `TAUT_API_DIR`)"
            .to_string()
    })
}

fn run_pure_api_self_test() -> ExitCode {
    let bin = match super::pure_tools::ensure_pure_tool_bin("taut-pkg/api", "TAUT_API_BIN") {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    match Command::new(&bin).arg("--self-test").status() {
        Ok(st) => ExitCode::from(st.code().unwrap_or(1).clamp(0, 255) as u8),
        Err(e) => {
            eprintln!("error: failed to execute Pure-Taut `taut-pkg/api`: {}", e);
            ExitCode::from(1)
        }
    }
}

fn run_pure_api_tool(subcmd: &str, args: &[String], needs_api_dir: bool) -> ExitCode {
    let mut std_dir_opt: Option<PathBuf> = None;
    let mut api_dir_opt: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut pkg_filter: Option<String> = None;
    let mut tag_opt: Option<String> = None;
    let mut require_next = false;
    let mut as_json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--std-dir" | "--std" if i + 1 < args.len() => {
                std_dir_opt = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--api-dir" if i + 1 < args.len() => {
                api_dir_opt = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--out" | "-o" if i + 1 < args.len() => {
                out_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--pkg" if i + 1 < args.len() => {
                pkg_filter = Some(args[i + 1].clone());
                i += 2;
            }
            "--tag" if i + 1 < args.len() => {
                tag_opt = Some(args[i + 1].clone());
                i += 2;
            }
            "--require-next" => {
                require_next = true;
                i += 1;
            }
            "--json" => {
                as_json = true;
                i += 1;
            }
            "--no-smt" => {
                // Pure-Taut Liskov arithmetic solver runs deterministically in-process without Z3.
                i += 1;
            }
            other => {
                eprintln!(
                    "error: unknown option `{}` for `taut api {}` (run `taut api --help`)",
                    other, subcmd
                );
                return ExitCode::from(2);
            }
        }
    }

    let std_dir = match resolve_std_dir_arg(std_dir_opt.as_deref()) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let api_dir = if needs_api_dir {
        match resolve_api_dir_arg(api_dir_opt.as_deref()) {
            Ok(p) => Some(p),
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    if let Some(ref out) = out_path
        && let Some(parent) = out.parent()
        && !parent.as_os_str().is_empty()
        && let Err(e) = fs::create_dir_all(parent)
    {
        eprintln!(
            "error: failed to create parent directory `{}`: {}",
            parent.display(),
            e
        );
        return ExitCode::from(1);
    }

    let bin = match super::pure_tools::ensure_pure_tool_bin("taut-pkg/api", "TAUT_API_BIN") {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let mut cmd = Command::new(&bin);
    cmd.arg(subcmd)
        .arg("--std")
        .arg(std_dir.to_string_lossy().as_ref());
    if let Some(ref ad) = api_dir {
        cmd.arg("--api-dir").arg(ad.to_string_lossy().as_ref());
    }
    if let Some(ref out) = out_path {
        cmd.arg("--out").arg(out.to_string_lossy().as_ref());
    }
    if let Some(ref pf) = pkg_filter {
        cmd.arg("--pkg").arg(pf);
    }
    if let Some(ref tag) = tag_opt {
        cmd.arg("--tag").arg(tag);
    }
    if require_next {
        cmd.arg("--require-next");
    }
    if as_json {
        cmd.arg("--json");
    }

    match cmd.status() {
        Ok(st) => ExitCode::from(st.code().unwrap_or(1).clamp(0, 255) as u8),
        Err(e) => {
            eprintln!("error: failed to execute Pure-Taut `taut-pkg/api`: {}", e);
            ExitCode::from(1)
        }
    }
}

// =========================================================================
// `taut toolchain` Subcommand (`list` | `current` | `path [<ver>]`)
// =========================================================================

pub(crate) fn cmd_toolchain(args: &[String]) -> ExitCode {
    let sub = args.first().map(String::as_str).unwrap_or("current");
    match sub {
        "list" => cmd_toolchain_list(&args[1..]),
        "current" => cmd_toolchain_current(&args[1..]),
        "path" => cmd_toolchain_path(&args[1..]),
        other => {
            eprintln!(
                "error: unknown `taut toolchain` subcommand `{}` (expected `list`, `current`, or `path [<ver>]`)",
                other
            );
            ExitCode::from(2)
        }
    }
}

fn cmd_toolchain_list(args: &[String]) -> ExitCode {
    let as_json = args.iter().any(|a| a == "--json");
    let root = toolchains_root();
    let installed = list_installed_toolchains();
    let active_ver = env!("CARGO_PKG_VERSION");

    if as_json {
        let items: Vec<serde_json::Value> = installed
            .iter()
            .map(|t| {
                serde_json::json!({
                    "version": t.version.full_string(),
                    "tag": t.version.toolchain_tag(),
                    "dir_name": t.dir_name,
                    "bin": t.bin_path.display().to_string(),
                    "std_dir": t.std_dir.as_ref().map(|p| p.display().to_string()),
                    "api_dir": t.api_dir.as_ref().map(|p| p.display().to_string()),
                })
            })
            .collect();
        let payload = serde_json::json!({
            "active_version": active_ver,
            "toolchains_root": root.as_ref().map(|p| p.display().to_string()),
            "installed": items,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string())
        );
        return ExitCode::SUCCESS;
    }

    println!(
        "active: taut {} ({})",
        active_ver,
        env::current_exe()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|_| "<unknown>".to_string())
    );
    if let Some(ref r) = root {
        println!("toolchains root: {}", r.display());
    }
    if installed.is_empty() {
        println!("installed bundled toolchains: (none)");
        return ExitCode::SUCCESS;
    }
    println!("installed bundled toolchains ({}):", installed.len());
    for t in &installed {
        let std_label = t
            .std_dir
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "(no bundled std)".to_string());
        println!(
            "  {}  bin={}  std={}",
            t.version.toolchain_tag(),
            t.bin_path.display(),
            std_label
        );
    }
    ExitCode::SUCCESS
}

fn cmd_toolchain_current(args: &[String]) -> ExitCode {
    let as_json = args.iter().any(|a| a == "--json");
    let active_ver = env!("CARGO_PKG_VERSION");
    let exe = env::current_exe()
        .map(|p| p.display().to_string())
        .unwrap_or_else(|_| "<unknown>".to_string());
    let mode = ToolchainMode::from_env()
        .map(|m| m.as_display())
        .unwrap_or_else(|e| format!("invalid ({})", e));
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let std_dir = taut_pkg::discover_std_root(&cwd);
    let api_dir = discover_api_dir(&cwd);
    let tc_root = toolchains_root();
    let manifest = taut_pkg::find_enclosing_manifest_unchecked(&cwd)
        .ok()
        .flatten();

    if as_json {
        let payload = serde_json::json!({
            "version": active_ver,
            "exe": exe,
            "mode": mode,
            "std_dir": std_dir.as_ref().map(|p| p.display().to_string()),
            "api_dir": api_dir.as_ref().map(|p| p.display().to_string()),
            "toolchains_root": tc_root.as_ref().map(|p| p.display().to_string()),
            "manifest": manifest.as_ref().map(|m| serde_json::json!({
                "root": m.root_dir.display().to_string(),
                "taut": m.taut,
                "toolchain": m.toolchain,
                "compat": m.compat,
            })),
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string())
        );
        return ExitCode::SUCCESS;
    }

    println!("taut {}", active_ver);
    println!("  exe:             {}", exe);
    println!("  TAUT_TOOLCHAIN:  {}", mode);
    println!(
        "  std_dir:         {}",
        std_dir
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "(not found)".to_string())
    );
    println!(
        "  api_dir:         {}",
        api_dir
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "(not found)".to_string())
    );
    println!(
        "  toolchains_root: {}",
        tc_root
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "(unset)".to_string())
    );
    if let Some(m) = manifest {
        println!("  manifest:        {}/taut.toml", m.root_dir.display());
        if let Some(ref t) = m.taut {
            println!("    taut:          {}", t);
        }
        if let Some(ref tc) = m.toolchain {
            println!("    toolchain:     {}", tc);
        }
        if !m.compat.is_empty() {
            let pairs: Vec<String> = m
                .compat
                .iter()
                .map(|(k, v)| format!("{}={}", k, v))
                .collect();
            println!("    [compat]:      {}", pairs.join(", "));
        }
    }
    ExitCode::SUCCESS
}

fn cmd_toolchain_path(args: &[String]) -> ExitCode {
    if let Some(ver_arg) = args.first() {
        let Some(ver) = TautVersion::parse(ver_arg) else {
            eprintln!(
                "error: invalid toolchain version `{}` (expected e.g. `0.7.2` or `taut0.7.2`)",
                ver_arg
            );
            return ExitCode::from(2);
        };
        let Some(root) = toolchains_root() else {
            eprintln!("error: could not determine `~/.taut/toolchains` directory");
            return ExitCode::from(1);
        };
        if let Some(tc) = find_installed_toolchain_in(&root, ver, false) {
            println!("{}", tc.bin_path.display());
            return ExitCode::SUCCESS;
        }
        eprintln!(
            "error: toolchain `{}` is not installed under `{}`",
            ver.toolchain_tag(),
            root.display()
        );
        return ExitCode::from(1);
    }

    match env::current_exe() {
        Ok(p) => {
            println!("{}", p.display());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: could not resolve current executable path: {}", e);
            ExitCode::from(1)
        }
    }
}
