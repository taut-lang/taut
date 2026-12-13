//! Pure dynamic test coverage aggregation & LCOV/JSON/Summary emitters (Layer A).
//!
//! LCOV outputs strictly contain dynamic test execution data ONLY (zero formal-proof pollution)
//! so Codecov / genhtml / Coveralls consume standard unmodified LCOV records.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use taut_lower::coverage::{CoverageSiteKind, CoverageSiteMap};

#[derive(Debug, Clone)]
pub struct FnCovRow {
    pub fn_name: String,
    pub start_line: usize,
    pub end_line: usize,
    pub is_pub: bool,
    pub hits: u64,
}

#[derive(Debug, Clone)]
pub struct BranchCovRow {
    pub line: usize,
    pub block: u32,
    pub arm: u32,
    pub label: String,
    pub fn_name: String,
    pub hits: u64,
}

#[derive(Debug, Clone, Default)]
pub struct FileCoverage {
    pub file_path: String,
    pub functions: Vec<FnCovRow>,
    /// Executable line -> hit count (max across probes on the same line).
    pub lines: BTreeMap<usize, u64>,
    pub branches: Vec<BranchCovRow>,
    pub fn_found: usize,
    pub fn_hit: usize,
    pub lines_found: usize,
    pub lines_hit: usize,
    pub branches_found: usize,
    pub branches_hit: usize,
}

impl FileCoverage {
    pub fn recompute_totals(&mut self) {
        self.functions
            .sort_by(|a, b| a.start_line.cmp(&b.start_line).then_with(|| a.fn_name.cmp(&b.fn_name)));
        self.branches
            .sort_by(|a, b| a.line.cmp(&b.line).then_with(|| a.block.cmp(&b.block)).then_with(|| a.arm.cmp(&b.arm)));
        self.fn_found = self.functions.len();
        self.fn_hit = self.functions.iter().filter(|f| f.hits > 0).count();
        self.lines_found = self.lines.len();
        self.lines_hit = self.lines.values().filter(|&&c| c > 0).count();
        self.branches_found = self.branches.len();
        self.branches_hit = self.branches.iter().filter(|b| b.hits > 0).count();
    }
}

#[derive(Debug, Clone, Default)]
pub struct DynamicCoverageReport {
    pub files: BTreeMap<String, FileCoverage>,
    pub fn_found: usize,
    pub fn_hit: usize,
    pub lines_found: usize,
    pub lines_hit: usize,
    pub branches_found: usize,
    pub branches_hit: usize,
}

impl DynamicCoverageReport {
    pub fn merge_package_counts(
        &mut self,
        site_map: &CoverageSiteMap,
        raw_counts: &BTreeMap<i64, u64>,
    ) {
        // Track per-file next branch block offset so multi-package merges stay collision-free.
        let mut block_offsets: BTreeMap<String, u32> = BTreeMap::new();
        for (path, fc) in &self.files {
            let next_b = fc
                .branches
                .iter()
                .map(|b| b.block + 1)
                .max()
                .unwrap_or(0);
            block_offsets.insert(path.clone(), next_b);
        }

        for f in &site_map.functions {
            let hits = raw_counts.get(&f.entry_site_id).copied().unwrap_or(0);
            let fc = self
                .files
                .entry(f.file_path.clone())
                .or_insert_with(|| FileCoverage {
                    file_path: f.file_path.clone(),
                    ..Default::default()
                });
            if let Some(existing) = fc
                .functions
                .iter_mut()
                .find(|ef| ef.fn_name == f.fn_name && ef.start_line == f.start_line)
            {
                existing.hits = existing.hits.saturating_add(hits);
            } else {
                fc.functions.push(FnCovRow {
                    fn_name: f.fn_name.clone(),
                    start_line: f.start_line,
                    end_line: f.end_line,
                    is_pub: f.is_pub,
                    hits,
                });
            }
        }

        // First collapse per-line hits within this package (max across probes on the same line),
        // then add into self.files so repeated test packages accumulate accurately.
        let mut pkg_lines: BTreeMap<(String, usize), u64> = BTreeMap::new();
        for s in &site_map.sites {
            let hits = raw_counts.get(&s.site_id).copied().unwrap_or(0);
            match &s.kind {
                CoverageSiteKind::Line => {
                    let entry = pkg_lines
                        .entry((s.file_path.clone(), s.line))
                        .or_insert(0);
                    *entry = (*entry).max(hits);
                }
                CoverageSiteKind::Branch { block, arm, label } => {
                    let off = *block_offsets.get(&s.file_path).unwrap_or(&0);
                    let fc = self
                        .files
                        .entry(s.file_path.clone())
                        .or_insert_with(|| FileCoverage {
                            file_path: s.file_path.clone(),
                            ..Default::default()
                        });
                    if let Some(existing) = fc.branches.iter_mut().find(|eb| {
                        eb.line == s.line
                            && eb.arm == *arm
                            && eb.label == *label
                            && eb.fn_name == s.fn_name
                    }) {
                        existing.hits = existing.hits.saturating_add(hits);
                    } else {
                        fc.branches.push(BranchCovRow {
                            line: s.line,
                            block: block.saturating_add(off),
                            arm: *arm,
                            label: (*label).to_string(),
                            fn_name: s.fn_name.clone(),
                            hits,
                        });
                    }
                }
                CoverageSiteKind::Function => {}
            }
        }

        for ((path, line), hits) in pkg_lines {
            let fc = self
                .files
                .entry(path.clone())
                .or_insert_with(|| FileCoverage {
                    file_path: path,
                    ..Default::default()
                });
            let entry = fc.lines.entry(line).or_insert(0);
            *entry = entry.saturating_add(hits);
        }

        self.recompute_totals();
    }

    pub fn recompute_totals(&mut self) {
        self.fn_found = 0;
        self.fn_hit = 0;
        self.lines_found = 0;
        self.lines_hit = 0;
        self.branches_found = 0;
        self.branches_hit = 0;
        for fc in self.files.values_mut() {
            fc.recompute_totals();
            self.fn_found += fc.fn_found;
            self.fn_hit += fc.fn_hit;
            self.lines_found += fc.lines_found;
            self.lines_hit += fc.lines_hit;
            self.branches_found += fc.branches_found;
            self.branches_hit += fc.branches_hit;
        }
    }

    pub fn line_pct(&self) -> f64 {
        pct(self.lines_hit, self.lines_found)
    }

    pub fn branch_pct(&self) -> f64 {
        pct(self.branches_hit, self.branches_found)
    }

    pub fn fn_pct(&self) -> f64 {
        pct(self.fn_hit, self.fn_found)
    }

    pub fn fn_hits(&self, file_path: &str, fn_name: &str) -> u64 {
        if let Some(fc) = self.files.get(file_path)
            && let Some(f) = fc.functions.iter().find(|r| r.fn_name == fn_name)
        {
            return f.hits;
        }
        // Fallback by canonicalized / suffix-matched path in case one side used relative path.
        for fc in self.files.values() {
            if paths_match(&fc.file_path, file_path)
                && let Some(f) = fc.functions.iter().find(|r| r.fn_name == fn_name)
            {
                return f.hits;
            }
        }
        0
    }

    /// Emits strictly standard Codecov-compatible LCOV containing pure dynamic test execution data ONLY.
    pub fn render_lcov(&self, test_name: &str) -> String {
        let mut out = String::new();
        for fc in self.files.values() {
            out.push_str(&format!("TN:{}\n", test_name));
            out.push_str(&format!("SF:{}\n", fc.file_path));
            for f in &fc.functions {
                out.push_str(&format!("FN:{},{}\n", f.start_line, f.fn_name));
            }
            for f in &fc.functions {
                out.push_str(&format!("FNDA:{},{}\n", f.hits, f.fn_name));
            }
            out.push_str(&format!("FNF:{}\n", fc.fn_found));
            out.push_str(&format!("FNH:{}\n", fc.fn_hit));
            for b in &fc.branches {
                // Standard LCOV BRDA:<line>,<block>,<branch>,<taken|->
                let taken = if b.hits > 0 {
                    b.hits.to_string()
                } else {
                    "0".to_string()
                };
                out.push_str(&format!("BRDA:{},{},{},{}\n", b.line, b.block, b.arm, taken));
            }
            out.push_str(&format!("BRF:{}\n", fc.branches_found));
            out.push_str(&format!("BRH:{}\n", fc.branches_hit));
            for (&line, &hits) in &fc.lines {
                out.push_str(&format!("DA:{},{}\n", line, hits));
            }
            out.push_str(&format!("LF:{}\n", fc.lines_found));
            out.push_str(&format!("LH:{}\n", fc.lines_hit));
            out.push_str("end_of_record\n");
        }
        out
    }

    pub fn render_summary(&self) -> String {
        let mut out = String::new();
        out.push_str("Dynamic Test Coverage Summary (pure dynamic execution data)\n");
        out.push_str(&format!(
            "  {:<42} {:>14} {:>14} {:>14}\n",
            "File", "Lines", "Branches", "Functions"
        ));
        for fc in self.files.values() {
            let short = short_display_path(&fc.file_path);
            out.push_str(&format!(
                "  {:<42} {:>5}/{:<5} {:>4.0}% {:>4}/{:<4} {:>4.0}% {:>4}/{:<4} {:>4.0}%\n",
                short,
                fc.lines_hit,
                fc.lines_found,
                pct(fc.lines_hit, fc.lines_found),
                fc.branches_hit,
                fc.branches_found,
                pct(fc.branches_hit, fc.branches_found),
                fc.fn_hit,
                fc.fn_found,
                pct(fc.fn_hit, fc.fn_found),
            ));
        }
        out.push_str(&format!(
            "  {:<42} {:>5}/{:<5} {:>4.1}% {:>4}/{:<4} {:>4.1}% {:>4}/{:<4} {:>4.1}%\n",
            "TOTAL",
            self.lines_hit,
            self.lines_found,
            self.line_pct(),
            self.branches_hit,
            self.branches_found,
            self.branch_pct(),
            self.fn_hit,
            self.fn_found,
            self.fn_pct(),
        ));
        out
    }

    pub fn to_json_value(&self) -> serde_json::Value {
        let files_json: Vec<serde_json::Value> = self
            .files
            .values()
            .map(|fc| {
                let fns: Vec<serde_json::Value> = fc
                    .functions
                    .iter()
                    .map(|f| {
                        serde_json::json!({
                            "name": f.fn_name,
                            "start_line": f.start_line,
                            "end_line": f.end_line,
                            "is_pub": f.is_pub,
                            "hits": f.hits,
                        })
                    })
                    .collect();
                let branches: Vec<serde_json::Value> = fc
                    .branches
                    .iter()
                    .map(|b| {
                        serde_json::json!({
                            "line": b.line,
                            "block": b.block,
                            "arm": b.arm,
                            "label": b.label,
                            "fn_name": b.fn_name,
                            "hits": b.hits,
                        })
                    })
                    .collect();
                serde_json::json!({
                    "file": fc.file_path,
                    "lines_found": fc.lines_found,
                    "lines_hit": fc.lines_hit,
                    "line_pct": round1(pct(fc.lines_hit, fc.lines_found)),
                    "branches_found": fc.branches_found,
                    "branches_hit": fc.branches_hit,
                    "branch_pct": round1(pct(fc.branches_hit, fc.branches_found)),
                    "functions_found": fc.fn_found,
                    "functions_hit": fc.fn_hit,
                    "function_pct": round1(pct(fc.fn_hit, fc.fn_found)),
                    "lines": fc.lines,
                    "functions": fns,
                    "branches": branches,
                })
            })
            .collect();
        serde_json::json!({
            "format": "taut-dynamic-coverage-v1",
            "pure_dynamic_only": true,
            "lines_found": self.lines_found,
            "lines_hit": self.lines_hit,
            "line_pct": round1(self.line_pct()),
            "branches_found": self.branches_found,
            "branches_hit": self.branches_hit,
            "branch_pct": round1(self.branch_pct()),
            "functions_found": self.fn_found,
            "functions_hit": self.fn_hit,
            "function_pct": round1(self.fn_pct()),
            "files": files_json,
        })
    }

    pub fn evaluate_gates(
        &self,
        min_line: Option<f64>,
        min_branch: Option<f64>,
    ) -> Vec<String> {
        let mut violations = Vec::new();
        if let Some(req) = min_line
            && self.line_pct() + 1e-9 < req
        {
            violations.push(format!(
                "dynamic coverage gate failed: line coverage {:.1}% ({}/{}) is below --min-line {:.1}%",
                self.line_pct(),
                self.lines_hit,
                self.lines_found,
                req
            ));
        }
        if let Some(req) = min_branch
            && self.branch_pct() + 1e-9 < req
        {
            violations.push(format!(
                "dynamic coverage gate failed: branch coverage {:.1}% ({}/{}) is below --min-branch {:.1}%",
                self.branch_pct(),
                self.branches_hit,
                self.branches_found,
                req
            ));
        }
        violations
    }
}

/// Parses raw `<site_id> <count>\n` lines flushed by `taut_cov.c` into summed hit counts.
pub fn parse_cov_counts_file(path: &Path) -> BTreeMap<i64, u64> {
    let mut out = BTreeMap::new();
    let Ok(text) = fs::read_to_string(path) else {
        return out;
    };
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        if let (Some(a), Some(b)) = (parts.next(), parts.next())
            && let (Ok(sid), Ok(cnt)) = (a.parse::<i64>(), b.parse::<u64>())
        {
            *out.entry(sid).or_insert(0) += cnt;
        }
    }
    out
}

pub fn pct(hit: usize, found: usize) -> f64 {
    if found == 0 {
        100.0
    } else {
        (hit as f64) * 100.0 / (found as f64)
    }
}

pub fn round1(v: f64) -> f64 {
    (v * 10.0).round() / 10.0
}

pub fn short_display_path(p: &str) -> String {
    let norm = p.replace('\\', "/");
    if norm.len() <= 42 {
        norm
    } else {
        format!("...{}", &norm[norm.len() - 39..])
    }
}

pub fn paths_match(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    let na = a.replace('\\', "/");
    let nb = b.replace('\\', "/");
    if na == nb {
        return true;
    }
    if let (Ok(ca), Ok(cb)) = (fs::canonicalize(a), fs::canonicalize(b))
        && ca == cb
    {
        return true;
    }
    na.ends_with(&format!("/{}", nb)) || nb.ends_with(&format!("/{}", na))
}
