//! Git diff patch slicing (`--diff-base <git-ref>`) for PR-scoped coverage & blind-spot gates.

use super::report::{DynamicCoverageReport, paths_match, pct, round1};
use super::risk_matrix::{QuadrantEntry, RiskQuadrant, UnifiedCoverageReport};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Clone, Default)]
pub struct PatchDiffMap {
    pub diff_base: String,
    pub repo_root: PathBuf,
    /// Repo-relative normalized path -> set of 1-based added/modified line numbers in working tree.
    pub changed_lines_by_file: BTreeMap<String, BTreeSet<usize>>,
}

#[derive(Debug, Clone)]
pub struct PatchLineRisk {
    pub file: String,
    pub line: usize,
    pub dynamic_hits: Option<u64>,
    pub formal_badges: Vec<String>,
    pub quadrant: RiskQuadrant,
}

#[derive(Debug, Clone)]
pub struct PatchCoverageSummary {
    pub diff_base: String,
    pub changed_files: usize,
    pub changed_lines_total: usize,
    pub changed_exec_lines_found: usize,
    pub changed_exec_lines_hit: usize,
    pub patch_line_pct: f64,
    pub changed_branches_found: usize,
    pub changed_branches_hit: usize,
    pub patch_branch_pct: f64,
    pub patch_unknown_count: usize,
    pub patch_blind_spots: Vec<QuadrantEntry>,
    pub patch_line_risks: Vec<PatchLineRisk>,
}

impl PatchDiffMap {
    /// Runs `git diff -U0 <diff_base>` (plus untracked/working tree changes relative to `<diff_base>`)
    /// inside the git repo enclosing `target_dir` and extracts exact 1-based added/modified lines.
    pub fn from_git_diff(target_path: &Path, diff_base: &str) -> Result<Self, String> {
        let base_dir = if target_path.is_dir() {
            target_path.to_path_buf()
        } else {
            target_path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .map(|p| p.to_path_buf())
                .unwrap_or_else(|| PathBuf::from("."))
        };
        let top_out = Command::new("git")
            .current_dir(&base_dir)
            .args(["rev-parse", "--show-toplevel"])
            .output()
            .map_err(|e| format!("failed to run `git rev-parse --show-toplevel`: {}", e))?;
        if !top_out.status.success() {
            return Err(format!(
                "`--diff-base {}` requires a git repository (git rev-parse failed: {})",
                diff_base,
                String::from_utf8_lossy(&top_out.stderr).trim()
            ));
        }
        let repo_root = PathBuf::from(String::from_utf8_lossy(&top_out.stdout).trim());

        let diff_out = Command::new("git")
            .current_dir(&repo_root)
            .args(["diff", "--no-color", "-U0", diff_base, "--"])
            .output()
            .map_err(|e| format!("failed to run `git diff -U0 {}`: {}", diff_base, e))?;
        if !diff_out.status.success() {
            return Err(format!(
                "`git diff -U0 {}` failed: {}",
                diff_base,
                String::from_utf8_lossy(&diff_out.stderr).trim()
            ));
        }
        let diff_text = String::from_utf8_lossy(&diff_out.stdout);
        let changed_lines_by_file = parse_unified_diff_u0(&diff_text);
        Ok(Self {
            diff_base: diff_base.to_string(),
            repo_root,
            changed_lines_by_file,
        })
    }
}

/// Parses `git diff -U0` output into `{ repo_rel_path -> { 1-based changed line numbers } }`.
pub fn parse_unified_diff_u0(diff_text: &str) -> BTreeMap<String, BTreeSet<usize>> {
    let mut out: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut current_file: Option<String> = None;

    for line in diff_text.lines() {
        if let Some(rest) = line.strip_prefix("+++ b/") {
            current_file = Some(rest.trim().replace('\\', "/"));
        } else if line.starts_with("+++ /dev/null") {
            current_file = None;
        } else if line.starts_with("@@ ")
            && let Some(ref fname) = current_file
            && let Some(plus_part) = line.split(" +").nth(1)
        {
            let range_str = plus_part.split_whitespace().next().unwrap_or("");
            let (start, count) = if let Some((s, c)) = range_str.split_once(',') {
                (
                    s.parse::<usize>().unwrap_or(0),
                    c.parse::<usize>().unwrap_or(0),
                )
            } else {
                (range_str.parse::<usize>().unwrap_or(0), 1)
            };
            if start > 0 && count > 0 {
                let set = out.entry(fname.clone()).or_default();
                for ln in start..(start + count) {
                    set.insert(ln);
                }
            }
        }
    }
    out
}

impl PatchCoverageSummary {
    pub fn compute(
        diff: &PatchDiffMap,
        dynamic: &DynamicCoverageReport,
        unified: &UnifiedCoverageReport,
    ) -> Self {
        let mut changed_files = 0usize;
        let mut changed_lines_total = 0usize;
        let mut exec_found = 0usize;
        let mut exec_hit = 0usize;
        let mut br_found = 0usize;
        let mut br_hit = 0usize;
        let mut patch_unknown_count = 0usize;
        let mut patch_line_risks = Vec::new();
        let mut touched_fns: BTreeSet<(String, String)> = BTreeSet::new();

        for (rel_path, lines) in &diff.changed_lines_by_file {
            if !rel_path.ends_with(".taut") && !rel_path.ends_with(".taut.md") {
                continue;
            }
            changed_files += 1;
            changed_lines_total += lines.len();

            let full_str = diff.repo_root.join(rel_path).to_string_lossy().to_string();
            let dyn_fc = dynamic
                .files
                .values()
                .find(|fc| paths_match(&fc.file_path, rel_path) || paths_match(&fc.file_path, &full_str));
            let formal_badges_map = unified
                .formal
                .file_line_badges
                .iter()
                .find(|(fp, _)| paths_match(fp, rel_path) || paths_match(fp, &full_str))
                .map(|(_, m)| m);

            if let Some(fc) = dyn_fc {
                for &ln in lines {
                    if let Some(&hits) = fc.lines.get(&ln) {
                        exec_found += 1;
                        if hits > 0 {
                            exec_hit += 1;
                        }
                    }
                }
                for b in &fc.branches {
                    if lines.contains(&b.line) {
                        br_found += 1;
                        if b.hits > 0 {
                            br_hit += 1;
                        }
                    }
                }
            }

            for &ln in lines {
                let dyn_hits = dyn_fc.and_then(|fc| fc.lines.get(&ln).copied());
                let badges = formal_badges_map
                    .and_then(|m| m.get(&ln))
                    .cloned()
                    .unwrap_or_default();
                if badges.iter().any(|b| b == "Unknown") {
                    patch_unknown_count += 1;
                }
                // Find enclosing function entry if any.
                let enclosing = unified.entries.iter().find(|e| {
                    (paths_match(&e.file, rel_path) || paths_match(&e.file, &full_str))
                        && ln >= e.start_line
                        && ln <= e.end_line
                });
                if let Some(e) = enclosing {
                    touched_fns.insert((e.file.clone(), e.symbol.clone()));
                }
                let has_unsafe_or_unk =
                    badges.iter().any(|b| b == "Unsafe" || b == "Unknown");
                let quadrant = match dyn_hits {
                    Some(0) => {
                        if has_unsafe_or_unk {
                            RiskQuadrant::BlindSpot
                        } else if enclosing
                            .is_some_and(|e| e.quadrant == RiskQuadrant::SpecProved)
                        {
                            RiskQuadrant::SpecProved
                        } else {
                            RiskQuadrant::BlindSpot
                        }
                    }
                    Some(_) => {
                        if has_unsafe_or_unk {
                            RiskQuadrant::TestedOnly
                        } else if let Some(e) = enclosing {
                            e.quadrant
                        } else {
                            RiskQuadrant::VerifiedAndTested
                        }
                    }
                    None => enclosing
                        .map(|e| e.quadrant)
                        .unwrap_or(RiskQuadrant::VerifiedAndTested),
                };
                if dyn_hits.is_some() || !badges.is_empty() {
                    patch_line_risks.push(PatchLineRisk {
                        file: rel_path.clone(),
                        line: ln,
                        dynamic_hits: dyn_hits,
                        formal_badges: badges,
                        quadrant,
                    });
                }
            }
        }

        let patch_blind_spots: Vec<QuadrantEntry> = unified
            .entries
            .iter()
            .filter(|e| {
                e.quadrant == RiskQuadrant::BlindSpot
                    && touched_fns.contains(&(e.file.clone(), e.symbol.clone()))
            })
            .cloned()
            .collect();

        Self {
            diff_base: diff.diff_base.clone(),
            changed_files,
            changed_lines_total,
            changed_exec_lines_found: exec_found,
            changed_exec_lines_hit: exec_hit,
            patch_line_pct: pct(exec_hit, exec_found),
            changed_branches_found: br_found,
            changed_branches_hit: br_hit,
            patch_branch_pct: pct(br_hit, br_found),
            patch_unknown_count,
            patch_blind_spots,
            patch_line_risks,
        }
    }

    pub fn to_json_value(&self) -> serde_json::Value {
        let spots: Vec<serde_json::Value> = self
            .patch_blind_spots
            .iter()
            .map(|e| {
                serde_json::json!({
                    "symbol": e.symbol,
                    "file": e.file,
                    "start_line": e.start_line,
                    "end_line": e.end_line,
                    "reason": e.reason,
                })
            })
            .collect();
        let line_risks: Vec<serde_json::Value> = self
            .patch_line_risks
            .iter()
            .map(|r| {
                serde_json::json!({
                    "file": r.file,
                    "line": r.line,
                    "dynamic_hits": r.dynamic_hits,
                    "formal_badges": r.formal_badges,
                    "quadrant": r.quadrant.as_str(),
                })
            })
            .collect();
        serde_json::json!({
            "diff_base": self.diff_base,
            "changed_files": self.changed_files,
            "changed_lines_total": self.changed_lines_total,
            "changed_exec_lines_found": self.changed_exec_lines_found,
            "changed_exec_lines_hit": self.changed_exec_lines_hit,
            "patch_line_pct": round1(self.patch_line_pct),
            "changed_branches_found": self.changed_branches_found,
            "changed_branches_hit": self.changed_branches_hit,
            "patch_branch_pct": round1(self.patch_branch_pct),
            "patch_unknown_count": self.patch_unknown_count,
            "patch_blind_spots": spots,
            "patch_line_risks": line_risks,
        })
    }
}
