//! D-73 Regression Gate: Every production `std/` package MUST verify cleanly under
//! `--strict-overflow` with ZERO `E0412` overflow diagnostics and ZERO errors.
//!
//! This ensures whole-program formal verification receipts for user applications importing
//! `std.*` never downgrade `strict_overflow_enabled` due to unresolved overflow obligations
//! inside the standard library.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use taut_verify::check_program_strict_overflow;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn collect_std_package_dirs(root: &Path, out: &mut BTreeSet<PathBuf>) {
    let entries = std::fs::read_dir(root).expect("read std directory");
    let mut has_prod_taut = false;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_std_package_dirs(&path, out);
        } else if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
            if name.ends_with(".taut") && !name.ends_with("_test.taut") {
                has_prod_taut = true;
            }
        }
    }
    if has_prod_taut {
        out.insert(root.to_path_buf());
    }
}

#[test]
fn all_std_packages_pass_strict_overflow_with_zero_e0412() {
    let root = repo_root();
    let std_dir = root.join("std");
    let mut pkg_dirs = BTreeSet::new();
    collect_std_package_dirs(&std_dir, &mut pkg_dirs);
    assert!(
        pkg_dirs.len() >= 45,
        "expected at least 45 std/ package dirs, found {}",
        pkg_dirs.len()
    );

    let mut failures: Vec<String> = Vec::new();
    for dir in &pkg_dirs {
        let rel = dir
            .strip_prefix(&root)
            .unwrap_or(dir)
            .display()
            .to_string();
        let prog = match taut_pkg::load_package(dir, taut_pkg::LoadMode::Production) {
            Ok(p) => p,
            Err(e) => {
                failures.push(format!("{rel}: failed to load package: {e}"));
                continue;
            }
        };
        let report = check_program_strict_overflow(&prog);
        if !report.ok {
            let e0412_count = report
                .diagnostics
                .iter()
                .filter(|d| d.code == "E0412")
                .count();
            let sample: Vec<String> = report
                .diagnostics
                .iter()
                .take(3)
                .map(|d| format!("[{}] {}", d.code, d.message))
                .collect();
            failures.push(format!(
                "{rel}: {} diagnostic(s) (E0412={e0412_count}): {}",
                report.diagnostics.len(),
                sample.join("; ")
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "D-73 strict-overflow gate failed for {} std/ package(s):\n  {}",
        failures.len(),
        failures.join("\n  ")
    );
}
