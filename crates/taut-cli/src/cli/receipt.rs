use std::fs;
use std::path::Path;
use std::process::ExitCode;
use taut_verify::{
    AxiomPolicyStatus, ProofEndpoint, ReceiptGateOptions, ReceiptVerdict, VerificationReceipt,
    diff_receipts, evaluate_receipt_gates, verify_receipt_integrity,
};

fn load_and_verify_receipt(path: &str) -> Result<VerificationReceipt, String> {
    let raw = fs::read_to_string(Path::new(path))
        .map_err(|e| format!("failed to read receipt `{}`: {}", path, e))?;
    let receipt: VerificationReceipt = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid receipt JSON `{}`: {}", path, e))?;
    verify_receipt_integrity(&receipt)
        .map_err(|e| format!("receipt `{}` failed integrity check: {}", path, e))?;
    Ok(receipt)
}

pub(crate) fn cmd_receipt(args: &[String]) -> ExitCode {
    let Some(sub) = args.first().map(|s| s.as_str()) else {
        eprintln!(
            "usage:\n  taut receipt inspect <receipt.json> [--verify] [--json]\n  taut receipt verify <receipt.json> [--require-covered] [--require-endpoint <hir|mir|kir|object|linked_image|process>] [--approved-axioms <a,b,c>] [--json]\n  taut receipt diff <old.json> <new.json> [--json] [--fail-on-spec-or-assumption-change]"
        );
        return ExitCode::from(2);
    };
    match sub {
        "inspect" => cmd_receipt_inspect(&args[1..]),
        "verify" => cmd_receipt_verify(&args[1..]),
        "diff" => cmd_receipt_diff(&args[1..]),
        other => {
            eprintln!(
                "unknown `taut receipt` subcommand `{}` (expected `inspect`, `verify`, or `diff`)",
                other
            );
            ExitCode::from(2)
        }
    }
}

fn print_layer_coverage_lines(receipt: &VerificationReceipt) {
    if receipt.layer_coverage.is_empty() {
        return;
    }
    println!(
        "  layer_coverage: {} layer(s), safety_lowering_endpoint={}, functional_spec_endpoint={}, highest_covered_endpoint={}",
        receipt.layer_coverage.len(),
        receipt
            .safety_lowering_endpoint()
            .map_or("none", ProofEndpoint::as_str),
        receipt
            .functional_spec_endpoint()
            .map_or("none", ProofEndpoint::as_str),
        receipt
            .achieved_endpoint()
            .map_or("none", ProofEndpoint::as_str),
    );
    if !receipt.unspec_pub_fns.is_empty() {
        println!(
            "  unspec_pub_fns ({}): [{}]",
            receipt.unspec_pub_fns.len(),
            receipt.unspec_pub_fns.join(", ")
        );
    }
    for lc in &receipt.layer_coverage {
        println!(
            "    - [{}] verdict={:?} endpoint={} expected={} generated={} verified={} budget_exhausted={} skipped={}",
            lc.layer,
            lc.verdict,
            lc.endpoint.as_str(),
            lc.expected_obligations,
            lc.generated_obligations,
            lc.verified_obligations,
            lc.budget_exhausted,
            lc.skipped.len(),
        );
        if !lc.unspec_pub_fns.is_empty() {
            println!("        unspec_pub_fns: [{}]", lc.unspec_pub_fns.join(", "));
        }
        for sk in &lc.skipped {
            println!("        skip: {} ({}) -> {}", sk.fn_name, sk.property, sk.reason);
        }
        if !lc.transitive_axioms.is_empty() || lc.axiom_policy_status != AxiomPolicyStatus::Unchecked {
            println!(
                "        axioms ({:?}): [{}]",
                lc.axiom_policy_status,
                lc.transitive_axioms.join(", ")
            );
        }
        if let Some(ref lm) = lc.lean_metrics {
            println!(
                "        lean_metrics: tactic_proved={} open_goals={} replayed_roots={}/{} policy={:?}",
                lm.source_tactic_auto_proved,
                lm.source_tactic_open_goals,
                lm.proof_term_replayed_roots,
                lm.proof_term_total_roots,
                lm.axiom_policy_compliance,
            );
        }
    }
}

fn parse_csv_axioms(raw: &str) -> Vec<String> {
    raw.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect()
}

fn cmd_receipt_verify(args: &[String]) -> ExitCode {
    let mut as_json = false;
    let mut gate = ReceiptGateOptions::default();
    let mut path: Option<&str> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                as_json = true;
                i += 1;
            }
            "--require-covered" => {
                gate.require_covered = true;
                i += 1;
            }
            "--require-endpoint" if i + 1 < args.len() => {
                let Some(ep) = ProofEndpoint::parse(&args[i + 1]) else {
                    eprintln!(
                        "invalid `--require-endpoint` `{}` (expected hir|mir|kir|object|linked_image|process)",
                        args[i + 1]
                    );
                    return ExitCode::from(2);
                };
                gate.require_endpoint = Some(ep);
                i += 2;
            }
            s if s.starts_with("--require-endpoint=") => {
                let raw = &s["--require-endpoint=".len()..];
                let Some(ep) = ProofEndpoint::parse(raw) else {
                    eprintln!(
                        "invalid `--require-endpoint` `{}` (expected hir|mir|kir|object|linked_image|process)",
                        raw
                    );
                    return ExitCode::from(2);
                };
                gate.require_endpoint = Some(ep);
                i += 1;
            }
            "--approved-axioms" if i + 1 < args.len() => {
                gate.approved_axioms = Some(parse_csv_axioms(&args[i + 1]));
                i += 2;
            }
            s if s.starts_with("--approved-axioms=") => {
                gate.approved_axioms = Some(parse_csv_axioms(&s["--approved-axioms=".len()..]));
                i += 1;
            }
            s if !s.starts_with('-') && path.is_none() => {
                path = Some(s);
                i += 1;
            }
            other => {
                eprintln!("unknown option `{}` for `taut receipt verify`", other);
                return ExitCode::from(2);
            }
        }
    }
    let Some(p) = path else {
        eprintln!(
            "usage: taut receipt verify <receipt.json> [--require-covered] [--require-endpoint <hir|mir|kir|object|linked_image|process>] [--approved-axioms <a,b,c>] [--json]"
        );
        return ExitCode::from(2);
    };
    let receipt = match load_and_verify_receipt(p) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("FAIL  {}", e);
            return ExitCode::from(1);
        }
    };
    let violations = evaluate_receipt_gates(&receipt, &gate);
    if as_json {
        println!("{}", serde_json::to_string_pretty(&receipt).unwrap());
    } else {
        println!(
            "RECEIPT VERIFIED  target={}  verdict={:?}  schema={}  sha256={}",
            receipt.target,
            receipt.verdict,
            receipt.format,
            &receipt.receipt_sha256[..16.min(receipt.receipt_sha256.len())]
        );
        print_layer_coverage_lines(&receipt);
        if let Some(ref opt) = receipt.optimality {
            println!(
                "  optimality (v{}, read_only={}): optimal_within={}, proven_improvement={}, bounded_gap={}, locally_irreducible={}, unknown={}",
                opt.schema_version,
                opt.read_only_audit,
                opt.state_counts.optimal_within,
                opt.state_counts.proven_improvement,
                opt.state_counts.bounded_gap,
                opt.state_counts.locally_irreducible,
                opt.state_counts.unknown
            );
        }
    }
    for v in &violations {
        eprintln!("FAIL  {}", v);
    }
    if receipt.verdict == ReceiptVerdict::Failed
        || receipt.verdict == ReceiptVerdict::Tainted
        || !violations.is_empty()
    {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn cmd_receipt_inspect(args: &[String]) -> ExitCode {
    let as_json = args.iter().any(|a| a == "--json");
    let mut path: Option<&str> = None;
    for a in args {
        match a.as_str() {
            "--json" | "--verify" => {}
            s if !s.starts_with('-') && path.is_none() => path = Some(s),
            other => {
                eprintln!("unknown option `{}` for `taut receipt inspect`", other);
                return ExitCode::from(2);
            }
        }
    }
    let Some(p) = path else {
        eprintln!("usage: taut receipt inspect <receipt.json> [--verify] [--json]");
        return ExitCode::from(2);
    };
    let receipt = match load_and_verify_receipt(p) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("FAIL  {}", e);
            return ExitCode::from(1);
        }
    };
    if as_json {
        println!("{}", serde_json::to_string_pretty(&receipt).unwrap());
    } else {
        println!(
            "RECEIPT OK  target={}  verdict={:?}  schema={}  sha256={}",
            receipt.target,
            receipt.verdict,
            receipt.format,
            &receipt.receipt_sha256[..16.min(receipt.receipt_sha256.len())]
        );
        println!(
            "  proofs: {} L0-fast, {} L1-Z3, {} Lean4-certified, {} dep-kernel certs ({} theorem(s)) (total {}, diagnostics={}, cache_hit={})",
            receipt.proof_summary.l0_fast,
            receipt.proof_summary.l1_smt,
            receipt.proof_summary.lean4_certified,
            receipt.proof_summary.dep_kernel_certs,
            receipt.proof_summary.dep_kernel_theorems,
            receipt.proof_summary.total_proofs,
            receipt.proof_summary.diagnostics_count,
            receipt.proof_summary.disk_cache_hit,
        );
        if let Some(ref pa) = receipt.paranoid_audit {
            println!(
                "  paranoid_audit: {} ({}/{} kernel cert(s), {}/{} dep cert(s) [{} theorem(s)])",
                if pa.ok { "PASS" } else { "FAIL" },
                pa.kernel_verified,
                pa.kernel_total,
                pa.dep_verified,
                pa.dep_total,
                pa.dep_theorems,
            );
        }
        println!(
            "  obligations (5-class): safety={}, functional_contract={}, state_transition={}, domain_theorem={}, translation_validation={}",
            receipt.obligation_classes.safety,
            receipt.obligation_classes.functional_contract,
            receipt.obligation_classes.state_transition,
            receipt.obligation_classes.domain_theorem,
            receipt.obligation_classes.translation_validation,
        );
        println!(
            "  coverage (honest): postcondition_proved={}, precondition_only={}, safety_only={}, domain_theorem_pinned={}, lean4_certified_contracts={}, unverified={}",
            receipt.function_coverage.postcondition_proved,
            receipt.function_coverage.precondition_only,
            receipt.function_coverage.safety_only,
            receipt.function_coverage.domain_theorem_pinned,
            receipt.function_coverage.lean4_certified_contracts,
            receipt.function_coverage.unverified,
        );
        println!(
            "  lean4 states: verified={}, pending={}, not_generated={}, unsupported={}, external_assumptions={}",
            receipt.lean4_receipt_states.verified,
            receipt.lean4_receipt_states.pending,
            receipt.lean4_receipt_states.not_generated,
            receipt.lean4_receipt_states.unsupported,
            receipt.lean4_receipt_states.external_assumptions,
        );
        println!(
            "  spec_surface: {} item(s) (sha256={})",
            receipt.spec_surface.len(),
            &receipt.spec_surface_sha256[..16.min(receipt.spec_surface_sha256.len())]
        );
        println!(
            "  assumptions:  {} entry(s) (sha256={})",
            receipt.assumptions.len(),
            &receipt.assumptions_sha256[..16.min(receipt.assumptions_sha256.len())]
        );
        for a in &receipt.assumptions {
            let scope = if a.transitive { "transitive" } else { "direct" };
            println!("    - [{} / {}] {} -> {}: {}", a.kind, scope, a.symbol, a.target_symbol, a.detail);
        }
        if !receipt.taint_reasons.is_empty() {
            println!("  taint_reasons: {}", receipt.taint_reasons.join(", "));
        }
        print_layer_coverage_lines(&receipt);
        if let Some(ref opt) = receipt.optimality {
            println!(
                "  optimality (v{}, read_only={}): optimal_within={}, proven_improvement={}, bounded_gap={}, locally_irreducible={}, unknown={} ({} obligation(s))",
                opt.schema_version,
                opt.read_only_audit,
                opt.state_counts.optimal_within,
                opt.state_counts.proven_improvement,
                opt.state_counts.bounded_gap,
                opt.state_counts.locally_irreducible,
                opt.state_counts.unknown,
                opt.obligations.len(),
            );
        }
    }
    if receipt.verdict == ReceiptVerdict::Failed || receipt.verdict == ReceiptVerdict::Tainted {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn cmd_receipt_diff(args: &[String]) -> ExitCode {
    let as_json = args.iter().any(|a| a == "--json");
    let fail_on_change = args
        .iter()
        .any(|a| a == "--fail-on-spec-or-assumption-change");
    let mut paths: Vec<&str> = Vec::new();
    for a in args {
        match a.as_str() {
            "--json" | "--fail-on-spec-or-assumption-change" => {}
            s if !s.starts_with('-') => paths.push(s),
            other => {
                eprintln!("unknown option `{}` for `taut receipt diff`", other);
                return ExitCode::from(2);
            }
        }
    }
    if paths.len() != 2 {
        eprintln!("usage: taut receipt diff <old.json> <new.json> [--json] [--fail-on-spec-or-assumption-change]");
        return ExitCode::from(2);
    }
    let old = match load_and_verify_receipt(paths[0]) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("FAIL  {}", e);
            return ExitCode::from(1);
        }
    };
    let new = match load_and_verify_receipt(paths[1]) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("FAIL  {}", e);
            return ExitCode::from(1);
        }
    };
    let diff = diff_receipts(&old, &new);
    if as_json {
        println!("{}", serde_json::to_string_pretty(&diff).unwrap());
    } else if !diff.review_required {
        println!(
            "[BOUNDED-REVIEW-CLEAN] verdict={:?} -> {:?}, {} spec item(s) unchanged, 0 indirect spec-cone changes, 0 assumption changes",
            diff.old_verdict, diff.new_verdict, diff.unchanged_specs_count
        );
    } else {
        println!(
            "[REVIEW REQUIRED] verdict={:?} -> {:?} ({} unchanged spec item(s))",
            diff.old_verdict, diff.new_verdict, diff.unchanged_specs_count
        );
        for s in &diff.added_specs {
            println!("  + added spec: {}", s);
        }
        for s in &diff.removed_specs {
            println!("  - removed spec: {}", s);
        }
        for s in &diff.direct_spec_changes {
            println!("  ~ DIRECT SPEC CHANGE: {}", s);
        }
        for ic in &diff.indirect_spec_changes {
            println!(
                "  ! INDIRECT SPEC CHANGE: {} ({}) — signature/contracts unchanged, transitive spec cone changed (deps: {})",
                ic.symbol,
                ic.kind,
                ic.new_deps.join(", ")
            );
        }
        for a in &diff.added_assumptions {
            println!(
                "  + NEW ASSUMPTION [{}]: {} -> {} ({})",
                a.kind, a.symbol, a.target_symbol, a.detail
            );
        }
        for a in &diff.removed_assumptions {
            println!(
                "  - removed assumption [{}]: {} -> {}",
                a.kind, a.symbol, a.target_symbol
            );
        }
        for t in &diff.added_taints {
            println!("  ! NEW TAINT: {}", t);
        }
    }
    if fail_on_change && diff.review_required {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
