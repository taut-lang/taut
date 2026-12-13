use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn python_bin() -> &'static str {
    if cfg!(windows) {
        "python"
    } else {
        "python3"
    }
}

fn taut_bin_path() -> String {
    std::env::var("TAUT_EVAL_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_taut").to_string())
}

#[test]
fn smt_seed_env_controls_emitted_smt2_header() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let pid = std::process::id();
    let dir1 = std::env::temp_dir().join(format!("taut_seed_test_7919_{}", pid));
    let dir2 = std::env::temp_dir().join(format!("taut_seed_test_99991_{}", pid));
    let _ = fs::remove_dir_all(&dir1);
    let _ = fs::remove_dir_all(&dir2);

    for (seed, dir) in [("7919", &dir1), ("99991", &dir2)] {
        let out = Command::new(taut_bin)
            .current_dir(&root)
            .env("TAUT_NO_DISK_CACHE", "1")
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_SMT_SEED", seed)
            .args([
                "check",
                "--strict-overflow",
                "--emit-proofs",
                dir.to_str().unwrap(),
                "benchmarks/verification/verifythis/vt01_binary_search_safe.taut",
            ])
            .output()
            .expect("run taut check --emit-proofs");
        assert!(
            out.status.success(),
            "taut check failed for TAUT_SMT_SEED={}:\nstdout={}\nstderr={}",
            seed,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let smt_files: Vec<PathBuf> = fs::read_dir(dir)
            .expect("read proofs dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("smt2"))
            .collect();
        assert!(
            !smt_files.is_empty(),
            "expected at least one emitted .smt2 file in {:?}",
            dir
        );
        let needle = format!("(set-option :smt.random_seed {})", seed);
        for smt_path in &smt_files {
            let text = fs::read_to_string(smt_path).expect("read smt2");
            assert!(
                text.contains(&needle),
                "expected `{}` in {:?}, got:\n{}",
                needle,
                smt_path,
                &text[..text.len().min(400)]
            );
        }
    }

    let _ = fs::remove_dir_all(&dir1);
    let _ = fs::remove_dir_all(&dir2);
}

#[test]
fn formal_eval_svcomp_scoreboard_passes_with_zero_wrong_true() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args([
            "scripts/eval_formal_benchmarks.py",
            "--taut-bin",
            taut_bin,
            "--check",
        ])
        .output()
        .expect("run eval_formal_benchmarks.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "eval_formal_benchmarks.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("253/253 (100.0%)"),
        "expected 253/253 score, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("WrongTrue=0 WrongFalse=0"),
        "expected WrongTrue=0 WrongFalse=0, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("Kernel=103/103"),
        "expected Kernel=103/103, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("MIR=103/103"),
        "expected MIR=103/103, got:\n{}",
        stdout
    );
}

#[test]
fn differential_soundness_fuzzer_has_zero_wrong_true() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args([
            "scripts/fuzz_verify_soundness.py",
            "--taut-bin",
            taut_bin,
            "--seed",
            "2026",
            "--cases",
            "24",
        ])
        .output()
        .expect("run fuzz_verify_soundness.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "fuzz_verify_soundness.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("WrongTrue=0"),
        "expected WrongTrue=0, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("faults_killed=8/8"),
        "expected faults_killed=8/8, got:\n{}",
        stdout
    );
}

#[test]
fn mariposa_stability_auditor_has_zero_unstable_tasks() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args([
            "scripts/audit_mariposa_stability.py",
            "--taut-bin",
            taut_bin,
            "--seeds",
            "42,101,2026",
        ])
        .output()
        .expect("run audit_mariposa_stability.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "audit_mariposa_stability.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("STABLE_PASS=103/103 (100.0%)"),
        "expected STABLE_PASS=103/103, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("UNSTABLE=0"),
        "expected UNSTABLE=0, got:\n{}",
        stdout
    );
}

#[test]
fn deep_5way_compiler_fuzzer_zero_divergences_and_zero_leaks() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args([
            "scripts/fuzz_deep_compiler_5way.py",
            "--taut-bin",
            taut_bin,
            "--seed",
            "202604",
            "--cases",
            "16",
            "--skip-aot",
        ])
        .output()
        .expect("run fuzz_deep_compiler_5way.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "fuzz_deep_compiler_5way.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("WrongTrue=0 AstMirDiv=0 BackendMismatch=0 RcLeaks=0"),
        "expected clean 5-way deep fuzz summary, got:\n{}",
        stdout
    );
}

#[test]
fn alethe_wave4_dual_kernel_zero_solver_audit_passes() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args([
            "scripts/audit_alethe_coverage.py",
            "--taut-bin",
            taut_bin,
        ])
        .output()
        .expect("run audit_alethe_coverage.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "audit_alethe_coverage.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("Alethe Wave-4 Dual-Kernel Audit PASS"),
        "expected Alethe Wave-4 PASS, got:\n{}",
        stdout
    );
}

#[test]
fn random_recursive_ast_5way_fuzzer_zero_divergences_and_zero_leaks() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args([
            "scripts/fuzz_random_ast_5way.py",
            "--taut-bin",
            taut_bin,
            "--seed",
            "202631",
            "--cases",
            "16",
            "--skip-aot",
        ])
        .output()
        .expect("run fuzz_random_ast_5way.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "fuzz_random_ast_5way.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("WrongTrue=0 AstMirDiv=0 BackendMismatch=0 RcLeaks=0"),
        "expected clean random recursive-AST 5-way fuzz summary, got:\n{}",
        stdout
    );
}

#[test]
fn verified_rt_core_bootstrap_zero_drift_diff_and_lto_inlining_passes() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args([
            "scripts/audit_rt_core_bootstrap.py",
            "--taut-bin",
            taut_bin,
        ])
        .output()
        .expect("run audit_rt_core_bootstrap.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "audit_rt_core_bootstrap.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("RT-Core Bootstrap Audit PASS: 36/36 verified kernels"),
        "expected RT-Core Bootstrap Audit PASS (36/36), got:\n{}",
        stdout
    );
}

#[test]
fn pure_taut_pal_zero_drift_cross_arch_concurrency_and_perf_parity() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args(["scripts/audit_rt_pal.py", "--taut-bin", taut_bin])
        .output()
        .expect("run audit_rt_pal.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "audit_rt_pal.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("Pure-Taut PAL Audit PASS: 3 OS x 130 exports + 256 Core ABI + 68 Sync ABI"),
        "expected Pure-Taut PAL Audit PASS (3 OS x 130 + 256 Core ABI + 68 Sync ABI exports), got:\n{}",
        stdout
    );
}

#[test]
fn lean4_core_taut_mechanized_soundness_audit_passes() {
    let taut_bin = taut_bin_path();
    let taut_bin = taut_bin.as_str();
    let root = repo_root();
    let out = Command::new(python_bin())
        .current_dir(&root)
        .args(["scripts/audit_lean4_soundness.py", "--taut-bin", taut_bin])
        .output()
        .expect("run audit_lean4_soundness.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "audit_lean4_soundness.py failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("Lean 4 Core Taut Soundness Audit PASS"),
        "expected Lean 4 Core Taut Soundness Audit PASS, got:\n{}",
        stdout
    );
}
