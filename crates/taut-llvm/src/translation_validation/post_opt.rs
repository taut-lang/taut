//! Post-Optimization (`-O2` / `-O3`) LLVM IR Translation Validation.
//!
//! Closes the optimization-pass soundness gap between unoptimized Taut-emitted LLVM IR
//! and the optimized LLVM IR produced by LLVM's middle-end pipeline (`opt -passes='default<O2>'`
//! or `clang -x ir -O2 -S -emit-llvm`):
//!
//! 1. Optimizes a validation copy of the module with LLVM's real `-O2`/`-O3` pipeline
//!    (promoting `@taut_fn_*` internal linkage only in the scratch validation IR so every
//!    user function survives optimization and is verified).
//! 2. Parses the optimized SSA LLVM IR (handling LLVM 18–22 `-O2` patterns: `select`,
//!    `phi`, `range(...)` return attrs, `; preds = ...` labels, `tail call`, `zext nneg`,
//!    `trunc nuw/nsw`, `icmp samesign`, `freeze`, `or disjoint`, `udiv`/`urem`, and
//!    `@llvm.{smax,smin,umax,umin,abs,fshl,fshr}` intrinsics).
//! 3. Proves bit-exact `QF_BV` (`2^(64*k)`) equivalence for BOTH:
//!    - `taut-mir` <-> Post-Optimization LLVM IR
//!    - Pre-Optimization LLVM IR <-> Post-Optimization LLVM IR
//! 4. Fails closed if ANY function yields a `sat` counterexample.

use super::llvm_eval::{encode_llvm_fn_full, parse_all_llvm_fns};
use super::loop_cutpoint::try_validate_unbounded_loop_cutpoint;
use super::mir_eval::{TvMirCtx, encode_mir_fn};
use super::rc_audit::audit_llvm_ir_rc_balance;
use super::*;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TV_OPT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PostOptTvReport {
    pub ok: bool,
    pub opt_level: String,
    pub optimizer_tool: String,
    pub proved_mir_vs_post_opt: usize,
    pub proved_pre_vs_post_opt: usize,
    pub skipped: usize,
    pub failed: usize,
    pub functions: Vec<TvFnResult>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rc_audit: Option<RcBalanceReport>,
}

fn normalize_opt_level(opt_level: &str) -> &'static str {
    match opt_level.trim().trim_start_matches('-') {
        "O1" => "O1",
        "O2" => "O2",
        "O3" => "O3",
        "Os" => "Os",
        "Oz" => "Oz",
        _ => "O2",
    }
}

fn find_executable_in_path(names: &[&str], extra_paths: &[&str]) -> Option<PathBuf> {
    if let Some(paths) = std::env::var_os("PATH") {
        for name in names {
            let exe = if cfg!(windows) && !name.ends_with(".exe") {
                format!("{}.exe", name)
            } else {
                (*name).to_string()
            };
            for dir in std::env::split_paths(&paths) {
                let cand = dir.join(&exe);
                if cand.is_file() {
                    return Some(cand);
                }
            }
        }
    }
    for p in extra_paths {
        let cand = PathBuf::from(p);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Promotes `define internal ... @taut_fn_` / `define hidden ... @taut_fn_` to external
/// linkage ONLY inside the scratch IR copy sent to LLVM's optimizer for validation so
/// LLVM optimizes every function body instead of dead-stripping uncalled helpers.
fn promote_taut_fns_for_opt_validation(llvm_ir: &str) -> String {
    let mut out = String::with_capacity(llvm_ir.len());
    for line in llvm_ir.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("define ") && trimmed.contains("@taut_fn_") {
            if let Some(rest) = trimmed.strip_prefix("define internal ") {
                out.push_str("define ");
                out.push_str(rest);
                out.push('\n');
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("define hidden ") {
                out.push_str("define ");
                out.push_str(rest);
                out.push('\n');
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("define private ") {
                out.push_str("define ");
                out.push_str(rest);
                out.push('\n');
                continue;
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// Runs LLVM's middle-end optimization pipeline (`opt -S -passes='default<O2>'`, falling back
/// cleanly to `clang -x ir -O2 -S -emit-llvm`) on `llvm_ir` and returns `(post_opt_ir, tool_name)`.
pub fn optimize_llvm_ir(llvm_ir: &str, opt_level: &str) -> Result<(String, String), String> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (llvm_ir, opt_level);
        return Err("post-opt LLVM optimization is unavailable on wasm32 host".into());
    }

    #[cfg(not(target_arch = "wasm32"))]
    {
        let lvl = normalize_opt_level(opt_level);
        let promoted = promote_taut_fns_for_opt_validation(llvm_ir);
        let pid = std::process::id();
        let seq = TV_OPT_TMP_SEQ.fetch_add(1, Ordering::SeqCst);
        let tmp_in = std::env::temp_dir().join(format!("taut_tv_in_{}_{}.ll", pid, seq));
        let tmp_out = std::env::temp_dir().join(format!("taut_tv_out_{}_{}.ll", pid, seq));
        fs::write(&tmp_in, &promoted).map_err(|e| format!("failed to write temp IR: {}", e))?;

        let opt_bin = find_executable_in_path(
            &["opt", "opt-22", "opt-21", "opt-20", "opt-19", "opt-18"],
            &[
                "/opt/homebrew/bin/opt",
                "/opt/homebrew/opt/llvm@22/bin/opt",
                "/opt/homebrew/opt/llvm/bin/opt",
                "/usr/local/opt/llvm/bin/opt",
                "/usr/lib/llvm-22/bin/opt",
                "/usr/lib/llvm-21/bin/opt",
                "/usr/lib/llvm-20/bin/opt",
                "/usr/lib/llvm-19/bin/opt",
                "/usr/lib/llvm-18/bin/opt",
            ],
        );

        let res = if let Some(opt_path) = opt_bin {
            let pass_arg = format!("-passes=default<{}>", lvl);
            let output = Command::new(&opt_path)
                .arg("-S")
                .arg(&pass_arg)
                .arg("-o")
                .arg(&tmp_out)
                .arg(&tmp_in)
                .output();
            match output {
                Ok(out) if out.status.success() => fs::read_to_string(&tmp_out)
                    .map(|ir| (ir, format!("opt ({})", pass_arg)))
                    .map_err(|e| format!("failed to read opt output IR: {}", e)),
                Ok(out) => Err(format!(
                    "LLVM `opt {}` failed: {}",
                    pass_arg,
                    String::from_utf8_lossy(&out.stderr).trim()
                )),
                Err(e) => Err(format!("failed to invoke LLVM `opt`: {}", e)),
            }
        } else if let Some(clang_path) = find_executable_in_path(
            &["clang", "clang-22", "clang-21", "clang-20", "clang-19", "clang-18"],
            &[
                "/opt/homebrew/bin/clang",
                "/opt/homebrew/opt/llvm@22/bin/clang",
                "/opt/homebrew/opt/llvm/bin/clang",
            ],
        ) {
            let opt_flag = format!("-{}", lvl);
            let output = Command::new(&clang_path)
                .args(["-x", "ir", &opt_flag, "-S", "-emit-llvm", "-Wno-override-module", "-o"])
                .arg(&tmp_out)
                .arg(&tmp_in)
                .output();
            match output {
                Ok(out) if out.status.success() => fs::read_to_string(&tmp_out)
                    .map(|ir| (ir, format!("clang ({})", opt_flag)))
                    .map_err(|e| format!("failed to read clang optimized IR: {}", e)),
                Ok(out) => Err(format!(
                    "LLVM `clang -x ir {} -S -emit-llvm` failed: {}",
                    opt_flag,
                    String::from_utf8_lossy(&out.stderr).trim()
                )),
                Err(e) => Err(format!("failed to invoke `clang` for post-opt TV: {}", e)),
            }
        } else {
            Err("neither LLVM `opt` nor `clang` was found in PATH for post-opt TV".into())
        };

        let _ = fs::remove_file(&tmp_in);
        let _ = fs::remove_file(&tmp_out);
        res
    }
}

/// Validates semantic `QF_BV` equivalence between `program` (`taut-mir`), `pre_opt_ir`,
/// and an already-optimized `post_opt_ir` string. Used both by `validate_program_post_opt_lowering`
/// and by fault-injection tests that tamper with optimized LLVM IR.
pub fn validate_post_opt_ir(
    program: &Program,
    pre_opt_ir: &str,
    post_opt_ir: &str,
    opt_level: &str,
    optimizer_tool: &str,
) -> Result<PostOptTvReport, String> {
    let mir_prog: MirProgram = taut_mir::lower_program_to_mir(program);
    let mir_ctx = TvMirCtx {
        fns: mir_prog
            .functions
            .iter()
            .map(|f| (f.name.clone(), f))
            .collect(),
    };
    let pre_llvm_fns = parse_all_llvm_fns(pre_opt_ir);
    let post_llvm_fns = parse_all_llvm_fns(post_opt_ir);
    let fn_requires_map = extract_fn_requires_map(program);

    let mut results = Vec::new();
    let mut proved_mir_vs_post_opt = 0usize;
    let mut proved_pre_vs_post_opt = 0usize;
    let mut skipped = 0usize;
    let mut failed = 0usize;

    for mfn in &mir_prog.functions {
        if mfn.name.starts_with("__") {
            continue;
        }
        let llvm_sym = sanitize_llvm_fn_sym(&mfn.name);
        if !post_llvm_fns.contains_key(&llvm_sym) {
            skipped += 1;
            results.push(TvFnResult {
                fn_name: mfn.name.clone(),
                llvm_symbol: llvm_sym,
                status: TvStatus::SkippedUnsupported {
                    reason: "function symbol eliminated or inlined by optimizer".into(),
                },
            });
            continue;
        }

        // Only trust verified source `FnDecl.requires` if the function had internal/private/hidden
        // linkage in `pre_opt_ir` (never for externally exported `--lib` or `@ffi.export` symbols!).
        let fn_reqs: &[BvExpr] = if pre_llvm_fns.get(&llvm_sym).is_some_and(|f| f.is_external_linkage) {
            &[]
        } else {
            fn_requires_map
                .get(&mfn.name)
                .map(Vec::as_slice)
                .unwrap_or(&[])
        };

        let post_res = encode_llvm_fn_full(&post_llvm_fns, &llvm_sym);
        let status = match post_res {
            Err(post_reason) => {
                if let Some(loop_status) = try_validate_unbounded_loop_cutpoint(
                    mfn,
                    &mir_ctx,
                    &post_llvm_fns,
                    &llvm_sym,
                    fn_reqs,
                )? {
                    if matches!(loop_status, TvStatus::ProvedEquivalent) {
                        proved_mir_vs_post_opt += 1;
                    }
                    loop_status
                } else {
                    TvStatus::SkippedUnsupported {
                        reason: format!("post-opt IR outside bounded TV subset: {}", post_reason),
                    }
                }
            }
            Ok((post_bv, post_trap, post_assume_checks)) => {
                let mut mismatch: Option<String> = None;
                let mut proved_any = false;
                let mut skip_reasons = Vec::new();

                // 1. Direct MIR <-> Post-Optimization LLVM IR check (traps + return values + @llvm.assume!)
                match encode_mir_fn(mfn, &mir_ctx) {
                    Ok((mir_bv, mir_trap)) => {
                        match check_bv64_equivalence_full(
                            &mfn.params,
                            &mir_bv,
                            &mir_trap,
                            &post_bv,
                            &post_trap,
                            fn_reqs,
                            &post_assume_checks,
                        )? {
                            TvStatus::ProvedEquivalent => {
                                proved_mir_vs_post_opt += 1;
                                proved_any = true;
                            }
                            TvStatus::Mismatch { counterexample } => {
                                mismatch = Some(format!("MIR != Post-{}: {}", opt_level, counterexample));
                            }
                            TvStatus::SkippedUnsupported { reason } => {
                                skip_reasons.push(reason);
                            }
                        }
                    }
                    Err(r) => skip_reasons.push(format!("MIR: {}", r)),
                }

                // 2. Pre-Optimization LLVM IR <-> Post-Optimization LLVM IR check
                if mismatch.is_none() {
                    match encode_llvm_fn_full(&pre_llvm_fns, &llvm_sym) {
                        Ok((pre_bv, pre_trap, _pre_assume_checks)) => {
                            match check_bv64_equivalence_full(
                                &mfn.params,
                                &pre_bv,
                                &pre_trap,
                                &post_bv,
                                &post_trap,
                                fn_reqs,
                                &post_assume_checks,
                            )? {
                                TvStatus::ProvedEquivalent => {
                                    proved_pre_vs_post_opt += 1;
                                    proved_any = true;
                                }
                                TvStatus::Mismatch { counterexample } => {
                                    mismatch = Some(format!(
                                        "Pre-Opt LLVM IR != Post-{}: {}",
                                        opt_level, counterexample
                                    ));
                                }
                                TvStatus::SkippedUnsupported { reason } => {
                                    skip_reasons.push(reason);
                                }
                            }
                        }
                        Err(r) => skip_reasons.push(format!("Pre-Opt: {}", r)),
                    }
                }

                if let Some(ce) = mismatch {
                    TvStatus::Mismatch { counterexample: ce }
                } else if proved_any {
                    TvStatus::ProvedEquivalent
                } else {
                    TvStatus::SkippedUnsupported {
                        reason: skip_reasons.join("; "),
                    }
                }
            }
        };

        match &status {
            TvStatus::ProvedEquivalent => {}
            TvStatus::SkippedUnsupported { .. } => skipped += 1,
            TvStatus::Mismatch { .. } => failed += 1,
        }
        results.push(TvFnResult {
            fn_name: mfn.name.clone(),
            llvm_symbol: llvm_sym,
            status,
        });
    }

    let rc_audit = audit_llvm_ir_rc_balance(post_opt_ir);
    let ok = failed == 0;

    Ok(PostOptTvReport {
        ok,
        opt_level: normalize_opt_level(opt_level).to_string(),
        optimizer_tool: optimizer_tool.to_string(),
        proved_mir_vs_post_opt,
        proved_pre_vs_post_opt,
        skipped,
        failed,
        functions: results,
        rc_audit: Some(rc_audit),
    })
}

/// Runs LLVM's middle-end optimizer (`opt` / `clang -x ir -O2`) on `pre_opt_ir` and
/// validates `QF_BV` semantic equivalence of the resulting Post-Optimization IR against
/// BOTH `taut-mir` AND `pre_opt_ir`.
pub fn validate_program_post_opt_lowering(
    program: &Program,
    pre_opt_ir: &str,
    opt_level: &str,
) -> Result<PostOptTvReport, String> {
    let (post_opt_ir, tool) = optimize_llvm_ir(pre_opt_ir, opt_level)?;
    validate_post_opt_ir(program, pre_opt_ir, &post_opt_ir, opt_level, &tool)
}
