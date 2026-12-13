//! CI output formatters for Layer A + Layer B + Layer C:
//! - Valid SARIF v2.1.0 (`--sarif-out`) for GitHub Code Scanning / PR inline annotations
//! - Compact GitHub Actions Markdown (`--md-out`) with 4-quadrant table + patch delta + P0 blind spots
//! - Self-contained zero-CDN Dual-Gutter HTML (`--html-out`: left = dynamic hit count, right = formal badge)
//! - Shields.io Endpoint JSON (`--badge-out`) for separate `Formal Safety` badge
//! - Unified JSON (`--json-out`) strictly preserving `D-53` non-conflation

use super::report::{DynamicCoverageReport, paths_match, pct, round1};
use super::risk_matrix::{RiskQuadrant, UnifiedCoverageReport};
use std::collections::BTreeMap;
use std::fs;
use taut_verify::SAFETY_CATEGORIES;

/// Renders valid SARIF v2.1.0 flagging P0 blind spots, untested `unsafe`/FFI, and `unknown` obligations.
pub fn render_sarif(report: &UnifiedCoverageReport) -> String {
    let mut results: Vec<serde_json::Value> = Vec::new();

    for entry in &report.entries {
        if entry.quadrant == RiskQuadrant::BlindSpot {
            let level = if entry.has_unsafe || entry.has_extern_call || entry.unknown_count > 0 {
                "error"
            } else {
                "warning"
            };
            results.push(serde_json::json!({
                "ruleId": "TAUT-COV-001",
                "level": level,
                "message": {
                    "text": format!(
                        "P0 Blind Spot in `{}`: {}",
                        entry.symbol, entry.reason
                    )
                },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": normalize_sarif_uri(&entry.file) },
                        "region": {
                            "startLine": entry.start_line.max(1),
                            "endLine": entry.end_line.max(entry.start_line.max(1)),
                            "startColumn": 1
                        }
                    }
                }]
            }));
        }
        if entry.unknown_count > 0 {
            results.push(serde_json::json!({
                "ruleId": "TAUT-COV-003",
                "level": "error",
                "message": {
                    "text": format!(
                        "Function `{}` has {} `unknown` formal verification obligation(s)",
                        entry.symbol, entry.unknown_count
                    )
                },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": normalize_sarif_uri(&entry.file) },
                        "region": {
                            "startLine": entry.start_line.max(1),
                            "startColumn": 1
                        }
                    }
                }]
            }));
        }
    }

    for site in &report.untested_unsafe_sites {
        results.push(serde_json::json!({
            "ruleId": "TAUT-COV-002",
            "level": "error",
            "message": {
                "text": format!(
                    "Untested trust boundary (`{}`) in `{}`: {}",
                    site.kind, site.symbol, site.detail
                )
            },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": normalize_sarif_uri(&site.file) },
                    "region": {
                        "startLine": site.line.max(1),
                        "startColumn": site.col.max(1)
                    }
                }
            }]
        }));
    }

    let sarif = serde_json::json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "taut-coverage",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/taut-lang/taut",
                    "rules": [
                        {
                            "id": "TAUT-COV-001",
                            "name": "P0BlindSpot",
                            "shortDescription": { "text": "P0 Blind Spot: untested and unproved function" },
                            "defaultConfiguration": { "level": "warning" }
                        },
                        {
                            "id": "TAUT-COV-002",
                            "name": "UntestedUnsafeBoundary",
                            "shortDescription": { "text": "Untested `unsafe` or `extern` FFI trust boundary" },
                            "defaultConfiguration": { "level": "error" }
                        },
                        {
                            "id": "TAUT-COV-003",
                            "name": "UnknownFormalObligation",
                            "shortDescription": { "text": "Undetermined (`unknown`) formal verification obligation" },
                            "defaultConfiguration": { "level": "error" }
                        }
                    ]
                }
            },
            "results": results
        }]
    });
    serde_json::to_string_pretty(&sarif).unwrap_or_else(|_| "{}".to_string())
}

/// Renders compact GitHub Actions `$GITHUB_STEP_SUMMARY` / sticky PR comment Markdown.
pub fn render_markdown(report: &UnifiedCoverageReport) -> String {
    let mut out = String::new();
    out.push_str(&format!("## Taut Coverage & Formal Safety (`{}`)\n\n", report.target));

    out.push_str("### Dynamic Test Coverage (Pure Execution Data)\n\n");
    out.push_str("| Metric | Covered | Total | Rate |\n|---|---:|---:|---:|\n");
    out.push_str(&format!(
        "| Lines | {} | {} | **{:.1}%** |\n| Branches | {} | {} | **{:.1}%** |\n| Functions | {} | {} | **{:.1}%** |\n",
        report.dynamic.lines_hit,
        report.dynamic.lines_found,
        report.dynamic.line_pct(),
        report.dynamic.branches_hit,
        report.dynamic.branches_found,
        report.dynamic.branch_pct(),
        report.dynamic.fn_hit,
        report.dynamic.fn_found,
        report.dynamic.fn_pct(),
    ));

    if let Some(ref p) = report.patch {
        out.push_str(&format!(
            "\n### Patch Diff Delta (`--diff-base {}`)\n\n",
            p.diff_base
        ));
        out.push_str("| Patch Metric | Value |\n|---|---:|\n");
        out.push_str(&format!(
            "| Changed Taut files | {} |\n| Patch line coverage | **{:.1}%** ({}/{}) |\n| Patch branch coverage | **{:.1}%** ({}/{}) |\n| Patch `unknown` obligations | {} |\n| Patch P0 blind spots | {} |\n",
            p.changed_files,
            p.patch_line_pct,
            p.changed_exec_lines_hit,
            p.changed_exec_lines_found,
            p.patch_branch_pct,
            p.changed_branches_hit,
            p.changed_branches_found,
            p.patch_unknown_count,
            p.patch_blind_spots.len(),
        ));
    }

    out.push_str("\n### 4-Quadrant Risk Matrix\n\n");
    out.push_str("| Quadrant | Meaning | Functions |\n|---|---|---:|\n");
    out.push_str(&format!(
        "| 🔴 `blind_spot` (P0) | Untested & not spec-proved (or untested `unsafe`/FFI / `unknown`) | **{}** |\n\
         | 🟡 `tested_only` | Executed by tests, lacks functional spec or crosses `unsafe`/`unknown` | {} |\n\
         | 🟢 `verified_and_tested` | Safety/spec proved AND executed by tests | {} |\n\
         | 🔵 `spec_proved` | Proved by functional spec or Lean 4 (no dynamic test hit yet) | {} |\n",
        report.counts.blind_spot,
        report.counts.tested_only,
        report.counts.verified_and_tested,
        report.counts.spec_proved,
    ));

    out.push_str("\n### Orthogonal Formal Verification Coverage (`D-53` Strict Per-Layer)\n\n");
    out.push_str("| Category | L0Fast | L1-SMT (Z3) | Lean 4 | Unknown | Runtime Checked |\n");
    out.push_str("|---|---:|---:|---:|---:|---:|\n");
    for &cat in SAFETY_CATEGORIES {
        let c = report
            .formal
            .safety_by_category
            .get(cat)
            .cloned()
            .unwrap_or_default();
        out.push_str(&format!(
            "| `{}` | {} | {} | {} | {} | {} |\n",
            cat, c.proved_l0_fast, c.proved_l1_smt, c.proved_lean4, c.unknown, c.runtime_checked
        ));
    }

    let blind_spots: Vec<_> = report
        .entries
        .iter()
        .filter(|e| e.quadrant == RiskQuadrant::BlindSpot)
        .collect();
    if !blind_spots.is_empty() {
        out.push_str("\n### P0 Blind Spots\n\n");
        out.push_str("| Function | Location | Reason |\n|---|---|---|\n");
        for b in blind_spots.iter().take(25) {
            out.push_str(&format!(
                "| `{}` | `{}:{}` | {} |\n",
                b.symbol, b.file, b.start_line, b.reason
            ));
        }
    }

    if !report.untested_unsafe_sites.is_empty() {
        out.push_str("\n### Untested `unsafe` / FFI Trust Boundaries\n\n");
        out.push_str("| Kind | Location | Symbol | Detail |\n|---|---|---|---|\n");
        for s in &report.untested_unsafe_sites {
            out.push_str(&format!(
                "| `{}` | `{}:{}` | `{}` | {} |\n",
                s.kind, s.file, s.line, s.symbol, s.detail
            ));
        }
    }

    out
}

/// Renders Shields.io Endpoint JSON for a separate `Formal Safety` badge (strictly `D-53` non-conflating).
pub fn render_shields_badge(report: &UnifiedCoverageReport) -> String {
    let mut l0 = 0usize;
    let mut l1 = 0usize;
    let mut lean = 0usize;
    for c in report.formal.safety_by_category.values() {
        l0 += c.proved_l0_fast;
        l1 += c.proved_l1_smt;
        lean += c.proved_lean4;
    }
    let unk = report.formal.total_unknown;
    let untested_unsafe = report.untested_unsafe_sites.len();
    let (message, color) = if unk > 0 {
        (
            format!("{} unknown · L0:{} Z3:{} Lean:{}", unk, l0, l1, lean),
            "red",
        )
    } else if untested_unsafe > 0 {
        (
            format!("{} untested unsafe · L0:{} Z3:{} Lean:{}", untested_unsafe, l0, l1, lean),
            "orange",
        )
    } else {
        (
            format!("0 unknown · L0:{} Z3:{} Lean:{}", l0, l1, lean),
            "brightgreen",
        )
    };
    let badge = serde_json::json!({
        "schemaVersion": 1,
        "label": "Formal Safety",
        "message": message,
        "color": color,
    });
    serde_json::to_string_pretty(&badge).unwrap_or_else(|_| "{}".to_string())
}

/// Renders a unified JSON report preserving strict `D-53` separation.
pub fn render_unified_json(report: &UnifiedCoverageReport, gate_violations: &[String]) -> String {
    let entries_json: Vec<serde_json::Value> = report
        .entries
        .iter()
        .map(|e| {
            serde_json::json!({
                "symbol": e.symbol,
                "module": e.module,
                "file": e.file,
                "start_line": e.start_line,
                "end_line": e.end_line,
                "is_pub": e.is_pub,
                "dynamic_hits": e.dynamic_hits,
                "spec_class": e.spec_class.as_str(),
                "has_unsafe": e.has_unsafe,
                "has_extern_call": e.has_extern_call,
                "has_lean4_proof": e.has_lean4_proof,
                "unknown_count": e.unknown_count,
                "runtime_checked_count": e.runtime_checked_count,
                "quadrant": e.quadrant.as_str(),
                "reason": e.reason,
            })
        })
        .collect();
    let payload = serde_json::json!({
        "schema_version": 1,
        "format": "taut-coverage-v1",
        "d53_non_conflating": true,
        "target": report.target,
        "dynamic": report.dynamic.to_json_value(),
        "formal": report.formal,
        "risk_matrix": {
            "counts": {
                "blind_spot": report.counts.blind_spot,
                "tested_only": report.counts.tested_only,
                "verified_and_tested": report.counts.verified_and_tested,
                "spec_proved": report.counts.spec_proved,
            },
            "untested_unsafe_sites": report.untested_unsafe_sites,
            "functions": entries_json,
        },
        "patch": report.patch.as_ref().map(|p| p.to_json_value()),
        "gates": {
            "passed": gate_violations.is_empty(),
            "violations": gate_violations,
        }
    });
    serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string())
}

/// Renders a crisp terminal summary for `taut coverage`.
pub fn render_terminal_summary(report: &UnifiedCoverageReport) -> String {
    let mut out = String::new();
    out.push_str(&report.dynamic.render_summary());
    out.push('\n');
    out.push_str(&report.formal.render_summary());
    out.push_str(&format!(
        "\n4-Quadrant Risk Matrix: blind_spot(P0)={}, tested_only={}, verified_and_tested={}, spec_proved={}, untested_unsafe={}\n",
        report.counts.blind_spot,
        report.counts.tested_only,
        report.counts.verified_and_tested,
        report.counts.spec_proved,
        report.untested_unsafe_sites.len(),
    ));
    if let Some(ref p) = report.patch {
        out.push_str(&format!(
            "Patch Diff (`{}`): files={}, lines={}/{} ({:.1}%), branches={}/{} ({:.1}%), unknown={}, patch_blind_spots={}\n",
            p.diff_base,
            p.changed_files,
            p.changed_exec_lines_hit,
            p.changed_exec_lines_found,
            p.patch_line_pct,
            p.changed_branches_hit,
            p.changed_branches_found,
            p.patch_branch_pct,
            p.patch_unknown_count,
            p.patch_blind_spots.len(),
        ));
    }
    out
}

/// Renders a self-contained zero-CDN dual-gutter HTML report for `taut coverage --html-out`
/// (left gutter = dynamic test hit count, right gutter = formal badge `L0`/`Z3`/`Lean`/`Spec`/`Unsafe`/`Unknown`).
pub fn render_dual_gutter_html(report: &UnifiedCoverageReport) -> String {
    render_html_impl(
        &report.target,
        &report.dynamic,
        Some(report),
        &report.formal.file_line_badges,
    )
}

/// Renders a self-contained zero-CDN HTML report for `taut test --coverage --coverage-format html`.
pub fn render_dynamic_only_html(target: &str, dynamic: &DynamicCoverageReport) -> String {
    let empty_badges: BTreeMap<String, BTreeMap<usize, Vec<String>>> = BTreeMap::new();
    render_html_impl(target, dynamic, None, &empty_badges)
}

fn render_html_impl(
    target: &str,
    dynamic: &DynamicCoverageReport,
    unified: Option<&UnifiedCoverageReport>,
    file_line_badges: &BTreeMap<String, BTreeMap<usize, Vec<String>>>,
) -> String {
    let mut h = String::with_capacity(16_384);
    h.push_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    h.push_str(&format!(
        "<title>Taut Coverage Report — {}</title>\n",
        esc_html(target)
    ));
    h.push_str(
        "<style>\
body{font-family:ui-sans-serif,system-ui,-apple-system,sans-serif;margin:0;background:#0f1419;color:#e6edf3;line-height:1.45}\
header{padding:20px 28px;background:#161b22;border-bottom:1px solid #30363d}\
h1{margin:0 0 8px 0;font-size:20px}\
.meta{color:#8b949e;font-size:13px}\
main{padding:20px 28px;max-width:1400px;margin:0 auto}\
.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:12px;margin-bottom:20px}\
.card{background:#161b22;border:1px solid #30363d;border-radius:8px;padding:12px 14px}\
.card .k{font-size:12px;color:#8b949e;text-transform:uppercase;letter-spacing:.04em}\
.card .v{font-size:22px;font-weight:700;margin-top:4px}\
table.summary{width:100%;border-collapse:collapse;margin:12px 0 24px 0;font-size:13px}\
table.summary th,table.summary td{border:1px solid #30363d;padding:6px 10px;text-align:left}\
table.summary th{background:#161b22;color:#8b949e}\
table.summary td.num{text-align:right;font-variant-numeric:tabular-nums}\
details.file{background:#161b22;border:1px solid #30363d;border-radius:8px;margin-bottom:16px;overflow:hidden}\
details.file summary{padding:10px 14px;cursor:pointer;font-weight:600;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:13px;background:#1c2128}\
table.src{width:100%;border-collapse:collapse;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12px}\
table.src td{padding:1px 8px;vertical-align:top;white-space:pre}\
td.gutter-dyn{width:54px;text-align:right;border-right:1px solid #30363d;user-select:none}\
td.gutter-ln{width:44px;text-align:right;color:#6e7681;border-right:1px solid #30363d;user-select:none}\
td.gutter-fv{width:140px;border-right:1px solid #30363d;white-space:nowrap}\
td.code{width:100%;overflow-x:auto}\
tr.hit td.gutter-dyn{background:#122b1e;color:#3fb950;font-weight:600}\
tr.hit td.code{background:#0f2018}\
tr.miss td.gutter-dyn{background:#34171a;color:#f85149;font-weight:600}\
tr.miss td.code{background:#231215}\
.badge{display:inline-block;padding:0 5px;margin-right:3px;border-radius:4px;font-size:10px;font-weight:700}\
.b-L0{background:#1f6feb33;color:#58a6ff;border:1px solid #1f6feb}\
.b-Z3{background:#8957e533;color:#bc8cff;border:1px solid #8957e5}\
.b-Lean{background:#23863633;color:#3fb950;border:1px solid #238636}\
.b-Spec{background:#0969da33;color:#79c0ff;border:1px solid #0969da}\
.b-Unsafe{background:#d2992233;color:#e3b341;border:1px solid #d29922}\
.b-Unknown{background:#da363333;color:#f85149;border:1px solid #da3633}\
</style>\n</head>\n<body>\n",
    );

    h.push_str("<header>\n");
    h.push_str(&format!(
        "<h1>Taut Dual-Gutter Coverage &amp; Formal Verification Report</h1>\n<div class=\"meta\">Target: <code>{}</code> &middot; Self-contained zero-CDN report &middot; D-53 non-conflating per-layer reporting</div>\n",
        esc_html(target)
    ));
    h.push_str("</header>\n<main>\n");

    // Top KPI cards
    h.push_str("<div class=\"cards\">\n");
    h.push_str(&format!(
        "<div class=\"card\"><div class=\"k\">Dynamic Lines</div><div class=\"v\">{:.1}%</div><div class=\"meta\">{}/{}</div></div>\n",
        round1(dynamic.line_pct()), dynamic.lines_hit, dynamic.lines_found
    ));
    h.push_str(&format!(
        "<div class=\"card\"><div class=\"k\">Dynamic Branches</div><div class=\"v\">{:.1}%</div><div class=\"meta\">{}/{}</div></div>\n",
        round1(dynamic.branch_pct()), dynamic.branches_hit, dynamic.branches_found
    ));
    h.push_str(&format!(
        "<div class=\"card\"><div class=\"k\">Dynamic Functions</div><div class=\"v\">{:.1}%</div><div class=\"meta\">{}/{}</div></div>\n",
        round1(dynamic.fn_pct()), dynamic.fn_hit, dynamic.fn_found
    ));
    if let Some(u) = unified {
        h.push_str(&format!(
            "<div class=\"card\"><div class=\"k\">P0 Blind Spots</div><div class=\"v\">{}</div><div class=\"meta\">untested unsafe: {}</div></div>\n",
            u.counts.blind_spot, u.untested_unsafe_sites.len()
        ));
        h.push_str(&format!(
            "<div class=\"card\"><div class=\"k\">Verified &amp; Tested</div><div class=\"v\">{}</div><div class=\"meta\">spec_proved: {} &middot; tested_only: {}</div></div>\n",
            u.counts.verified_and_tested, u.counts.spec_proved, u.counts.tested_only
        ));
    }
    h.push_str("</div>\n");

    if let Some(u) = unified {
        h.push_str("<h2>Orthogonal Formal Safety Obligations (D-53: Layers Never Summed)</h2>\n");
        h.push_str("<table class=\"summary\"><thead><tr><th>Category</th><th>L0Fast</th><th>L1-SMT (Z3)</th><th>Lean 4</th><th>Unknown</th><th>Runtime Checked</th></tr></thead><tbody>\n");
        for &cat in SAFETY_CATEGORIES {
            let c = u
                .formal
                .safety_by_category
                .get(cat)
                .cloned()
                .unwrap_or_default();
            h.push_str(&format!(
                "<tr><td><code>{}</code></td><td class=\"num\">{}</td><td class=\"num\">{}</td><td class=\"num\">{}</td><td class=\"num\">{}</td><td class=\"num\">{}</td></tr>\n",
                cat, c.proved_l0_fast, c.proved_l1_smt, c.proved_lean4, c.unknown, c.runtime_checked
            ));
        }
        h.push_str("</tbody></table>\n");
    }

    h.push_str("<h2>Source Files (Left Gutter = Dynamic Hits | Right Gutter = Formal Badges)</h2>\n");
    for fc in dynamic.files.values() {
        let badges_for_file = file_line_badges
            .iter()
            .find(|(fp, _)| paths_match(fp, &fc.file_path))
            .map(|(_, m)| m);
        h.push_str("<details class=\"file\" open>\n");
        h.push_str(&format!(
            "<summary>{} &mdash; Lines {}/{} ({:.1}%), Branches {}/{} ({:.1}%), Functions {}/{}</summary>\n",
            esc_html(&fc.file_path),
            fc.lines_hit,
            fc.lines_found,
            pct(fc.lines_hit, fc.lines_found),
            fc.branches_hit,
            fc.branches_found,
            pct(fc.branches_hit, fc.branches_found),
            fc.fn_hit,
            fc.fn_found,
        ));
        h.push_str("<table class=\"src\"><tbody>\n");
        let source_text = fs::read_to_string(&fc.file_path).unwrap_or_default();
        if source_text.is_empty() {
            // Synthetic/in-memory fallback: display instrumented line numbers.
            for (&ln, &hits) in &fc.lines {
                let row_cls = if hits > 0 { "hit" } else { "miss" };
                let badges_html = format_badges_html(badges_for_file.and_then(|m| m.get(&ln)));
                h.push_str(&format!(
                    "<tr class=\"{}\"><td class=\"gutter-dyn\">{}x</td><td class=\"gutter-ln\">{}</td><td class=\"gutter-fv\">{}</td><td class=\"code\"></td></tr>\n",
                    row_cls, hits, ln, badges_html
                ));
            }
        } else {
            for (idx, line_str) in source_text.lines().enumerate() {
                let ln = idx + 1;
                let (row_cls, dyn_cell) = match fc.lines.get(&ln) {
                    Some(&hits) if hits > 0 => ("hit", format!("{}x", hits)),
                    Some(_) => ("miss", "0x".to_string()),
                    None => ("", String::new()),
                };
                let badges_html = format_badges_html(badges_for_file.and_then(|m| m.get(&ln)));
                h.push_str(&format!(
                    "<tr class=\"{}\"><td class=\"gutter-dyn\">{}</td><td class=\"gutter-ln\">{}</td><td class=\"gutter-fv\">{}</td><td class=\"code\">{}</td></tr>\n",
                    row_cls,
                    dyn_cell,
                    ln,
                    badges_html,
                    esc_html(line_str)
                ));
            }
        }
        h.push_str("</tbody></table>\n</details>\n");
    }

    h.push_str("</main>\n</body>\n</html>\n");
    h
}

fn format_badges_html(badges: Option<&Vec<String>>) -> String {
    let Some(bs) = badges else {
        return String::new();
    };
    let mut out = String::new();
    for b in bs {
        out.push_str(&format!(
            "<span class=\"badge b-{}\">{}</span>",
            esc_html(b),
            esc_html(b)
        ));
    }
    out
}

fn normalize_sarif_uri(p: &str) -> String {
    p.replace('\\', "/")
}

fn esc_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
    out
}
