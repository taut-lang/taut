//! `taut api` (Go-style frozen stdlib contract spec + Liskov Z3 checker) and
//! `taut toolchain` (bundled `~/.taut/toolchains/` manager & startup re-exec dispatcher) (`D-70`).

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use taut_pkg::api_spec::{extract_std_api_spec, load_api_dir};
use taut_pkg::api_spec_check::{
    ApiCheckReport, ContractEntailmentQuery, EntailmentVerdict, check_api_compat,
    collect_free_contract_syms,
};
use taut_pkg::toolchain::{
    ToolchainDispatch, ToolchainMode, TautVersion, discover_api_dir,
    find_installed_toolchain_in, list_installed_toolchains, resolve_toolchain_dispatch,
    toolchains_root,
};
use taut_syntax::ast::{Expr, Item};
use taut_syntax::parser::parse_with_file_id;
use taut_verify::smt::{SmtOutcome, SmtQuery};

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
// `taut api` Subcommand (`dump` | `check`)
// =========================================================================

pub(crate) fn cmd_api(args: &[String]) -> ExitCode {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!(
            "usage: taut api <dump|check> [OPTIONS]\n  \
             taut api dump [--std-dir <path>] [--out <path>] [--pkg <prefix>]\n  \
             taut api check [--api-dir <path>] [--std-dir <path>] [--require-next] [--json]"
        );
        return ExitCode::from(2);
    };
    match sub {
        "dump" => cmd_api_dump(&args[1..]),
        "check" => cmd_api_check(&args[1..]),
        other => {
            eprintln!(
                "error: unknown `taut api` subcommand `{}` (expected `dump` or `check`)",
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

fn cmd_api_dump(args: &[String]) -> ExitCode {
    let mut std_dir_opt: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut pkg_filter: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--std-dir" if i + 1 < args.len() => {
                std_dir_opt = Some(PathBuf::from(&args[i + 1]));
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
            other => {
                eprintln!(
                    "error: unknown option `{}` for `taut api dump` (run `taut api --help`)",
                    other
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
    let spec = match extract_std_api_spec(&std_dir, pkg_filter.as_deref()) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let mut content = String::new();
    content.push_str("# Taut Standard Library Canonical API & Contract Spec (D-70)\n");
    content.push_str("# Generated deterministically by `taut api dump` from parsed AST.\n");
    content.push_str("# Do NOT edit manually; add staged changes under `api/next/<id>.txt`.\n");
    content.push_str(&spec.render());

    if let Some(out) = out_path {
        if let Some(parent) = out.parent()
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
        if let Err(e) = fs::write(&out, &content) {
            eprintln!("error: failed to write `{}`: {}", out.display(), e);
            return ExitCode::from(1);
        }
        eprintln!(
            "wrote {} canonical API symbols to `{}`",
            spec.entries.len(),
            out.display()
        );
    } else {
        print!("{}", content);
    }
    ExitCode::SUCCESS
}

fn cmd_api_check(args: &[String]) -> ExitCode {
    let mut api_dir_opt: Option<PathBuf> = None;
    let mut std_dir_opt: Option<PathBuf> = None;
    let mut pkg_filter: Option<String> = None;
    let mut require_next = false;
    let mut as_json = false;
    let mut no_smt = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--api-dir" if i + 1 < args.len() => {
                api_dir_opt = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--std-dir" if i + 1 < args.len() => {
                std_dir_opt = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--pkg" if i + 1 < args.len() => {
                pkg_filter = Some(args[i + 1].clone());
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
                no_smt = true;
                i += 1;
            }
            other => {
                eprintln!(
                    "error: unknown option `{}` for `taut api check` (run `taut api --help`)",
                    other
                );
                return ExitCode::from(2);
            }
        }
    }

    let api_dir = match resolve_api_dir_arg(api_dir_opt.as_deref()) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let std_dir = match resolve_std_dir_arg(std_dir_opt.as_deref()) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let baseline = match load_api_dir(&api_dir) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: failed to load API baseline `{}`: {}", api_dir.display(), e);
            return ExitCode::from(1);
        }
    };
    let live = match extract_std_api_spec(&std_dir, pkg_filter.as_deref()) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to extract live `std/` API from `{}`: {}", std_dir.display(), e);
            return ExitCode::from(1);
        }
    };

    let report = if no_smt {
        check_api_compat(&baseline, &live, require_next, None)
    } else {
        check_api_compat(&baseline, &live, require_next, Some(&smt_entailment_oracle))
    };

    if as_json {
        print_api_check_json(&report, &api_dir, &std_dir, require_next);
    } else {
        print_api_check_text(&report, &api_dir, &std_dir, require_next);
    }

    if report.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_api_check_text(
    report: &ApiCheckReport,
    api_dir: &Path,
    std_dir: &Path,
    require_next: bool,
) {
    if report.ok {
        println!(
            "PASS `taut api check`: {} baseline symbols verified against {} live symbols \
             (exceptions: {}, new: {}, liskov-smt: {}, require-next: {})",
            report.baseline_symbols,
            report.live_symbols,
            report.exceptions_applied,
            report.new_symbols.len(),
            report.liskov_smt_checks,
            require_next
        );
        return;
    }
    eprintln!(
        "FAIL `taut api check`: {} compatibility violation(s) (api={}, std={})",
        report.violations.len(),
        api_dir.display(),
        std_dir.display()
    );
    for (idx, v) in report.violations.iter().enumerate() {
        eprintln!(
            "  [{}/{}] [{}] {}: {}",
            idx + 1,
            report.violations.len(),
            v.kind.as_str(),
            v.pkg,
            v.message
        );
        if let Some(ref b) = v.baseline_line {
            eprintln!("      baseline: {}", b);
        }
        if let Some(ref l) = v.live_line {
            eprintln!("      live:     {}", l);
        }
    }
}

fn print_api_check_json(
    report: &ApiCheckReport,
    api_dir: &Path,
    std_dir: &Path,
    require_next: bool,
) {
    let violations: Vec<serde_json::Value> = report
        .violations
        .iter()
        .map(|v| {
            serde_json::json!({
                "kind": v.kind.as_str(),
                "pkg": v.pkg,
                "symbol": v.symbol,
                "message": v.message,
                "baseline_line": v.baseline_line,
                "live_line": v.live_line,
            })
        })
        .collect();
    let payload = serde_json::json!({
        "ok": report.ok,
        "api_dir": api_dir.display().to_string(),
        "std_dir": std_dir.display().to_string(),
        "require_next": require_next,
        "baseline_symbols": report.baseline_symbols,
        "live_symbols": report.live_symbols,
        "exceptions_applied": report.exceptions_applied,
        "new_symbols": report.new_symbols,
        "liskov_smt_checks": report.liskov_smt_checks,
        "violations": violations,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string())
    );
}

// =========================================================================
// Live Z3 SMT Oracle for Liskov Contract Entailment (`D-70`)
// =========================================================================

fn parse_contract_expr(src: &str) -> Result<Expr, String> {
    let wrapped = format!("fn __taut_api_liskov() Bool {{ {} }}", src);
    let prog = parse_with_file_id(&wrapped, 1)
        .map_err(|e| format!("failed to parse contract expr `{}`: {}", src, e))?;
    let Some(Item::Fn(f)) = prog.items.first() else {
        return Err(format!("internal: missing fn wrapper for `{}`", src));
    };
    f.body
        .tail
        .as_deref()
        .cloned()
        .ok_or_else(|| format!("empty contract expr `{}`", src))
}

fn declare_typed_smt_var(q: &mut SmtQuery, name: &str, ty_str: &str) {
    let base = ty_str
        .trim()
        .trim_start_matches("inout ")
        .split(['[', ' '])
        .next()
        .unwrap_or("Int");
    let leaf = base.rsplit('.').next().unwrap_or(base);
    match leaf {
        "Bool" => q.declare_bool(name),
        "Float64" | "Float" => q.declare_f64(name),
        "Float32" => q.declare_f32(name),
        "UInt8" | "Byte" => {
            q.declare_int(name);
            let _ = add_raw_int_range(q, name, Some(0), Some(255));
        }
        "UInt16" => {
            q.declare_int(name);
            let _ = add_raw_int_range(q, name, Some(0), Some(65_535));
        }
        "UInt32" => {
            q.declare_int(name);
            let _ = add_raw_int_range(q, name, Some(0), Some(4_294_967_295));
        }
        "UInt64" | "USize" => {
            q.declare_int(name);
            q.mark_uint64_var(name);
            let _ = add_raw_int_range(q, name, Some(0), None);
        }
        "Int8" => {
            q.declare_int(name);
            let _ = add_raw_int_range(q, name, Some(-128), Some(127));
        }
        "Int16" => {
            q.declare_int(name);
            let _ = add_raw_int_range(q, name, Some(-32_768), Some(32_767));
        }
        "Int32" => {
            q.declare_int(name);
            let _ = add_raw_int_range(q, name, Some(-2_147_483_648), Some(2_147_483_647));
        }
        _ => {
            q.declare_int(name);
        }
    }
}

fn add_raw_int_range(
    q: &mut SmtQuery,
    name: &str,
    lo: Option<i64>,
    hi: Option<i64>,
) -> Result<(), String> {
    let empty = BTreeMap::new();
    if let Some(l) = lo
        && let Ok(e) = parse_contract_expr(&format!("{} >= {}", name, l))
    {
        q.add_premise_expr(&e, &empty)?;
    }
    if let Some(h) = hi
        && let Ok(e) = parse_contract_expr(&format!("{} <= {}", name, h))
    {
        q.add_premise_expr(&e, &empty)?;
    }
    Ok(())
}

/// Live Z3 SMT entailment oracle used by `taut api check` for semantic Liskov verification:
/// checks `assumptions |= goal` (fail-closed on `Refuted` or `Unknown`).
pub(crate) fn smt_entailment_oracle(q: &ContractEntailmentQuery) -> EntailmentVerdict {
    let mut parsed_assumptions = Vec::with_capacity(q.assumptions.len());
    for a in &q.assumptions {
        match parse_contract_expr(a) {
            Ok(e) => parsed_assumptions.push(e),
            Err(err) => return EntailmentVerdict::Unknown(err),
        }
    }
    let parsed_goal = match parse_contract_expr(&q.goal) {
        Ok(e) => e,
        Err(err) => return EntailmentVerdict::Unknown(err),
    };

    let mut smt = SmtQuery::new(BTreeMap::new());
    let mut declared: BTreeSet<String> = BTreeSet::new();
    for (name, ty) in &q.params {
        declare_typed_smt_var(&mut smt, name, ty);
        declared.insert(name.clone());
    }
    if let Some(ref rt) = q.ret_ty {
        declare_typed_smt_var(&mut smt, "result", rt);
        declared.insert("result".to_string());
    }

    // Declare any free field paths (e.g. `self.len`) or auxiliary symbols referenced in clauses.
    let mut bool_syms = BTreeSet::new();
    let mut int_syms = BTreeSet::new();
    let empty_bound = BTreeSet::new();
    for a in &parsed_assumptions {
        collect_free_contract_syms(a, true, &empty_bound, &mut bool_syms, &mut int_syms);
    }
    collect_free_contract_syms(
        &parsed_goal,
        true,
        &empty_bound,
        &mut bool_syms,
        &mut int_syms,
    );
    for s in &int_syms {
        if !declared.contains(s) {
            smt.declare_int(s);
            declared.insert(s.clone());
        }
    }
    for s in &bool_syms {
        if !declared.contains(s) {
            smt.declare_bool(s);
            declared.insert(s.clone());
        }
    }

    let empty_subst = BTreeMap::new();
    for a in &parsed_assumptions {
        if let Err(err) = smt.add_premise_expr(a, &empty_subst) {
            return EntailmentVerdict::Unknown(err);
        }
    }
    if let Err(err) = smt.set_goal_expr(&parsed_goal, &empty_subst) {
        return EntailmentVerdict::Unknown(err);
    }

    match smt.solve() {
        SmtOutcome::Proved => EntailmentVerdict::Proved,
        SmtOutcome::Counterexample(model) => {
            if model.is_empty() {
                EntailmentVerdict::Refuted("counterexample found".to_string())
            } else {
                let parts: Vec<String> = model
                    .iter()
                    .map(|(k, v)| format!("{}={}", k, v))
                    .collect();
                EntailmentVerdict::Refuted(parts.join(", "))
            }
        }
        SmtOutcome::Unknown(msg) => EntailmentVerdict::Unknown(msg),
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
