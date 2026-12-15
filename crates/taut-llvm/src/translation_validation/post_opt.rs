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

/// Keeps `define internal` / `define private` `@taut_fn_*` functions alive across LLVM's
/// middle-end optimizer (`GlobalDCE`) using `@llvm.used` WITHOUT ever promoting their linkage
/// to external — preserving exact local linkage in BOTH pre-opt and post-opt IR!
fn preserve_internal_taut_fns_for_opt_validation(llvm_ir: &str) -> String {
    let mut local_syms: Vec<String> = Vec::new();
    for line in llvm_ir.lines() {
        let t = line.trim_start();
        if (t.starts_with("define internal ") || t.starts_with("define private "))
            && let Some(at_pos) = t
                .find("@taut_fn_")
                .or_else(|| t.find("@taut_fn."))
                .or_else(|| t.find("@\"taut_fn"))
            && let Some(lp_rel) = t[at_pos..].find('(')
        {
            let sym_tok = t[at_pos..at_pos + lp_rel].trim().to_string();
            if !sym_tok.is_empty() && !local_syms.contains(&sym_tok) {
                local_syms.push(sym_tok);
            }
        }
    }
    if local_syms.is_empty() {
        return llvm_ir.to_string();
    }
    // If `@llvm.used` already exists, merge `local_syms` into it; otherwise append a new `@llvm.used`.
    let mut merged_existing = false;
    let mut out = String::with_capacity(llvm_ir.len() + local_syms.len() * 32 + 96);
    for line in llvm_ir.lines() {
        let trimmed = line.trim_start();
        if !merged_existing
            && trimmed.starts_with("@llvm.used = appending global [")
            && let Some(lb) = trimmed.find("] [")
            && let Some(rb) = trimmed[lb + 3..].find(']')
        {
            let existing_inner = trimmed[lb + 3..lb + 3 + rb].trim();
            let mut entries: Vec<String> = if existing_inner.is_empty() {
                Vec::new()
            } else {
                existing_inner
                    .split(',')
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect()
            };
            for sym in &local_syms {
                let entry = format!("ptr {}", sym);
                if !entries.contains(&entry) {
                    entries.push(entry);
                }
            }
            out.push_str(&format!(
                "@llvm.used = appending global [{} x ptr] [{}], section \"llvm.metadata\"\n",
                entries.len(),
                entries.join(", ")
            ));
            merged_existing = true;
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    if !merged_existing {
        let entries: Vec<String> = local_syms.iter().map(|s| format!("ptr {}", s)).collect();
        out.push_str(&format!(
            "\n@llvm.used = appending global [{} x ptr] [{}], section \"llvm.metadata\"\n",
            entries.len(),
            entries.join(", ")
        ));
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
        let kept_ir = preserve_internal_taut_fns_for_opt_validation(llvm_ir);
        let pid = std::process::id();
        let seq = TV_OPT_TMP_SEQ.fetch_add(1, Ordering::SeqCst);
        let tmp_in = std::env::temp_dir().join(format!("taut_tv_in_{}_{}.ll", pid, seq));
        let tmp_out = std::env::temp_dir().join(format!("taut_tv_out_{}_{}.ll", pid, seq));
        fs::write(&tmp_in, &kept_ir).map_err(|e| format!("failed to write temp IR: {}", e))?;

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
/// and an already-optimized `post_opt_ir` string using `BuildOptions::default().checked_overflow`.
pub fn validate_post_opt_ir(
    program: &Program,
    pre_opt_ir: &str,
    post_opt_ir: &str,
    opt_level: &str,
    optimizer_tool: &str,
) -> Result<PostOptTvReport, String> {
    validate_post_opt_ir_with_opts(
        program,
        pre_opt_ir,
        post_opt_ir,
        opt_level,
        optimizer_tool,
        crate::llvm_aot::BuildOptions::default().checked_overflow,
    )
}

/// Validates semantic `QF_BV` equivalence between `program` (`taut-mir`), `pre_opt_ir`,
/// and `post_opt_ir` with explicit `checked_overflow` matching the compiler build options.
pub fn validate_post_opt_ir_with_opts(
    program: &Program,
    pre_opt_ir: &str,
    post_opt_ir: &str,
    opt_level: &str,
    optimizer_tool: &str,
    checked_overflow: bool,
) -> Result<PostOptTvReport, String> {
    validate_post_opt_ir_with_hints(
        program,
        pre_opt_ir,
        post_opt_ir,
        opt_level,
        optimizer_tool,
        checked_overflow,
        &taut_mir::MirProofHints::default(),
    )
}

/// Validates semantic `QF_BV` equivalence between `program` (`taut-mir`), `pre_opt_ir`,
/// and `post_opt_ir` with explicit `checked_overflow` and verified `MirProofHints`.
pub fn validate_post_opt_ir_with_hints(
    program: &Program,
    pre_opt_ir: &str,
    post_opt_ir: &str,
    opt_level: &str,
    optimizer_tool: &str,
    checked_overflow: bool,
    hints: &taut_mir::MirProofHints,
) -> Result<PostOptTvReport, String> {
    let mir_prog: MirProgram = taut_mir::lower_program_to_mir_with_hints(program, hints);
    let mir_ctx = TvMirCtx {
        fns: mir_prog
            .functions
            .iter()
            .map(|f| (f.name.clone(), f))
            .collect(),
        checked_overflow,
    };
    let pre_llvm_fns = parse_all_llvm_fns(pre_opt_ir);
    let post_llvm_fns = parse_all_llvm_fns(post_opt_ir);
    let (has_roots, reachable_fns, pre_ir_refs) =
        compute_live_pruning_sets(program, &mir_prog, pre_opt_ir);
    let post_ir_refs = collect_ir_taut_fn_refs(post_opt_ir);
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
        let llvm_sym = {
            let s = resolve_llvm_fn_sym(&mfn.name, &pre_llvm_fns);
            if pre_llvm_fns.contains_key(&s) || post_llvm_fns.contains_key(&s) {
                s
            } else {
                resolve_llvm_fn_sym(&mfn.name, &post_llvm_fns)
            }
        };
        let pre_exists = pre_llvm_fns.contains_key(&llvm_sym);
        let pre_local = pre_llvm_fns
            .get(&llvm_sym)
            .is_some_and(|f| f.is_local_linkage);
        if !post_llvm_fns.contains_key(&llvm_sym) {
            // Never ignore a hard TV error in pre-opt even if the optimizer later eliminated it.
            if pre_exists
                && let Err(pre_r) = encode_llvm_fn_full(&pre_llvm_fns, &llvm_sym)
                && is_hard_tv_error(&pre_r)
            {
                failed += 1;
                results.push(TvFnResult {
                    fn_name: mfn.name.clone(),
                    llvm_symbol: llvm_sym,
                    status: TvStatus::Mismatch {
                        counterexample: format!("Pre-Opt hard error: {}", pre_r),
                    },
                });
                continue;
            }
            // ONLY allow skipping a missing post-opt definition when elimination is positively
            // justified:
            //   1. Provably dead/unreachable before IR emission (`!pre_exists && !reachable && unreferenced`), OR
            //   2. Strictly local non-escaping (`internal`/`private`, zero aliases/address-takes) in
            //      `pre_opt_ir` AND zero remaining references in `post_opt_ir` (inlined / DCE'd).
            // Missing an external/live/still-referenced function MUST fail closed as `Mismatch`!
            let justified_dead_prune = !pre_exists
                && has_roots
                && !reachable_fns.contains(&mfn.name)
                && !pre_ir_refs.contains(&llvm_sym)
                && !post_ir_refs.contains(&llvm_sym);
            let justified_opt_inline =
                pre_exists && pre_local && !post_ir_refs.contains(&llvm_sym);
            if justified_dead_prune || justified_opt_inline {
                skipped += 1;
                results.push(TvFnResult {
                    fn_name: mfn.name.clone(),
                    llvm_symbol: llvm_sym,
                    status: TvStatus::SkippedUnsupported {
                        reason: if justified_dead_prune {
                            "provably unreachable dead function pruned before IR emission".into()
                        } else {
                            "local non-escaping function inlined or dead-eliminated by optimizer"
                                .into()
                        },
                    },
                });
            } else {
                failed += 1;
                results.push(TvFnResult {
                    fn_name: mfn.name.clone(),
                    llvm_symbol: llvm_sym.clone(),
                    status: TvStatus::Mismatch {
                        counterexample: format!(
                            "live/non-local function `{}` (`@{}`) missing from post-{} LLVM IR without justified elimination",
                            mfn.name, llvm_sym, opt_level
                        ),
                    },
                });
            }
            continue;
        }

        // Require positively established local linkage (`internal` or `private` — NEVER `hidden`
        // or external!) in BOTH pre-opt and post-opt modules before trusting caller `FnDecl.requires`.
        let post_local = post_llvm_fns
            .get(&llvm_sym)
            .is_some_and(|f| f.is_local_linkage);
        let fn_reqs: &[BvExpr] = if pre_local && post_local {
            fn_requires_map
                .get(&mfn.name)
                .map(Vec::as_slice)
                .unwrap_or(&[])
        } else {
            &[]
        };

        let post_res = encode_llvm_fn_full(&post_llvm_fns, &llvm_sym);
        let status = match post_res {
            Err(post_reason) => {
                if is_hard_tv_error(&post_reason) {
                    TvStatus::Mismatch {
                        counterexample: post_reason,
                    }
                } else {
                    let pre_res = encode_llvm_fn_full(&pre_llvm_fns, &llvm_sym);
                    if let Err(ref pre_r) = pre_res
                        && is_hard_tv_error(pre_r)
                    {
                        TvStatus::Mismatch {
                            counterexample: format!("Pre-Opt hard error: {}", pre_r),
                        }
                    } else if let Some(loop_status) = try_validate_unbounded_loop_cutpoint(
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
                    } else if encode_mir_fn(mfn, &mir_ctx).is_ok() || pre_res.is_ok() {
                        // Fail closed: function was eligible in bounded MIR and/or Pre-Opt LLVM IR,
                        // so failing to validate the surviving Post-Opt definition MUST NOT skip!
                        TvStatus::Mismatch {
                            counterexample: format!(
                                "eligible survivor `{}` failed post-{} LLVM IR TV: {}",
                                mfn.name, opt_level, post_reason
                            ),
                        }
                    } else {
                        TvStatus::SkippedUnsupported {
                            reason: format!(
                                "post-opt IR outside bounded TV subset: {}",
                                post_reason
                            ),
                        }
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
                        )
                        .map_err(|e| format!("post-opt MIR vs {} TV `{}`: {}", opt_level, mfn.name, e))? {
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
                        Ok((pre_bv, pre_trap, pre_assume_checks)) => {
                            let mut combined_assumes = pre_assume_checks;
                            for c in &post_assume_checks {
                                if !combined_assumes.contains(c) {
                                    combined_assumes.push(c.clone());
                                }
                            }
                            match check_bv64_equivalence_full(
                                &mfn.params,
                                &pre_bv,
                                &pre_trap,
                                &post_bv,
                                &post_trap,
                                fn_reqs,
                                &combined_assumes,
                            )
                            .map_err(|e| format!("post-opt Pre vs {} TV `{}`: {}", opt_level, mfn.name, e))? {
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
                        Err(r) if is_hard_tv_error(&r) => {
                            mismatch = Some(format!("Pre-Opt hard error: {}", r));
                        }
                        Err(r) => skip_reasons.push(format!("Pre-Opt: {}", r)),
                    }
                }

                if let Some(ce) = mismatch {
                    TvStatus::Mismatch { counterexample: ce }
                } else if proved_any {
                    TvStatus::ProvedEquivalent
                } else if let Some(cf_status) =
                    super::loop_cutpoint_mir::try_validate_closed_form_loop_equivalence(
                        mfn,
                        &mir_ctx,
                        &post_bv,
                        &post_trap,
                        &post_assume_checks,
                        fn_reqs,
                    )?
                {
                    if matches!(cf_status, TvStatus::ProvedEquivalent) {
                        proved_mir_vs_post_opt += 1;
                    }
                    cf_status
                } else {
                    // Fail closed: Post-Opt LLVM IR encoded cleanly into the bounded TV subset
                    // (e.g. a bogus `ret i64 99` replacement for an unbounded loop or effectful fn),
                    // yet equivalence could NOT be proved against either MIR or Pre-Opt IR!
                    TvStatus::Mismatch {
                        counterexample: format!(
                            "post-{} LLVM IR for `{}` encoded in bounded TV subset, but equivalence could not be proved against MIR or Pre-Opt IR ({})",
                            opt_level,
                            mfn.name,
                            skip_reasons.join("; ")
                        ),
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
    validate_program_post_opt_lowering_with_opts(
        program,
        pre_opt_ir,
        opt_level,
        crate::llvm_aot::BuildOptions::default().checked_overflow,
    )
}

/// Runs LLVM's middle-end optimizer and validates Post-Optimization IR equivalence with
/// explicit `checked_overflow` matching the compiler's `BuildOptions`.
pub fn validate_program_post_opt_lowering_with_opts(
    program: &Program,
    pre_opt_ir: &str,
    opt_level: &str,
    checked_overflow: bool,
) -> Result<PostOptTvReport, String> {
    validate_program_post_opt_lowering_with_hints(
        program,
        pre_opt_ir,
        opt_level,
        checked_overflow,
        &taut_mir::MirProofHints::default(),
    )
}

/// Runs LLVM's middle-end optimizer and validates Post-Optimization IR equivalence with
/// explicit `checked_overflow` and verified `MirProofHints` matching codegen.
pub fn validate_program_post_opt_lowering_with_hints(
    program: &Program,
    pre_opt_ir: &str,
    opt_level: &str,
    checked_overflow: bool,
    hints: &taut_mir::MirProofHints,
) -> Result<PostOptTvReport, String> {
    let (post_opt_ir, tool) = optimize_llvm_ir(pre_opt_ir, opt_level)?;
    validate_post_opt_ir_with_hints(
        program,
        pre_opt_ir,
        &post_opt_ir,
        opt_level,
        &tool,
        checked_overflow,
        hints,
    )
}
