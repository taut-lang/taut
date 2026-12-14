//! Pure-Taut Package Manager CLI Bridge (`D-75` Stage 1 — `packages/taut-pkg/`).
//!
//! Routes local/workspace `taut pkg {tree, lock, verify, check, info}` commands directly
//! through the cached native Pure-Taut `packages/taut-pkg` tool, replacing redundant
//! Rust dependency-tree formatting and lockfile verification code.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Returns `true` when `dir` (and any transitive local path dependencies) can be
/// handled 100% by Pure-Taut `packages/taut-pkg` (no remote git/registry deps or `[patch]`).
pub(crate) fn can_use_pure_pkg_lock_verify(dir: &Path) -> bool {
    if let Ok(Some(ws)) = taut_pkg::find_enclosing_workspace(dir) {
        if !ws.patches.is_empty() {
            return false;
        }
    }
    let mut visited: BTreeSet<PathBuf> = BTreeSet::new();
    let mut stack: Vec<PathBuf> = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let canon = std::fs::canonicalize(&cur).unwrap_or(cur);
        if !visited.insert(canon.clone()) {
            continue;
        }
        let Ok(Some(m)) = taut_pkg::TautManifest::load_from_dir(&canon) else {
            return false;
        };
        if !m.patches.is_empty() {
            return false;
        }
        for spec in m.dependencies.values() {
            if spec.git.is_some() || spec.registry.is_some() {
                return false;
            }
            if spec.path.is_empty() {
                return false;
            }
            let dep_dir = canon.join(&spec.path);
            if !dep_dir.join("taut.toml").is_file() {
                return false;
            }
            stack.push(dep_dir);
        }
    }
    true
}

fn run_pure_pkg_cmd(subcmd: &str, dir: &Path) -> Result<String, String> {
    let bin = super::pure_tools::ensure_pure_tool_bin("taut-pkg", "TAUT_PKG_BIN")?;
    let dir_str = dir.to_string_lossy().to_string();
    let output = Command::new(&bin)
        .args([subcmd, "--dir", &dir_str])
        .output()
        .map_err(|e| format!("failed to invoke Pure-Taut `taut-pkg`: {}", e))?;
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    if !output.status.success() {
        let msg = if !stderr.trim().is_empty() {
            stderr.trim().to_string()
        } else if !stdout.trim().is_empty() {
            stdout.trim().to_string()
        } else {
            format!(
                "Pure-Taut `taut-pkg {}` failed (exit {:?})",
                subcmd,
                output.status.code()
            )
        };
        return Err(msg);
    }
    Ok(stdout)
}

pub(crate) fn run_pkg_tree(dir: &Path) -> Result<String, String> {
    run_pure_pkg_cmd("tree", dir)
}

pub(crate) fn run_pkg_lock(dir: &Path) -> Result<String, String> {
    run_pure_pkg_cmd("lock", dir)
}

pub(crate) fn run_pkg_verify_lock(dir: &Path) -> Result<String, String> {
    run_pure_pkg_cmd("verify-lock", dir)
}
