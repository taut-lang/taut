use std::fs;
use std::path::Path;
use taut_pkg::load_program_with_imports;
use taut_verify::{
    check_program, check_program_cached_on_disk, check_program_protocols,
    check_program_protocols_cached_on_disk,
};

pub(crate) fn disk_cache_enabled() -> bool {
    !taut_syntax::cache::disk_cache_disabled()
}

pub(crate) fn verify_program_cached(prog: &taut_syntax::Program) -> (taut_verify::CheckReport, bool) {
    if disk_cache_enabled() {
        let dir = taut_syntax::cache::verify_cache_dir();
        check_program_cached_on_disk(prog, &dir)
    } else {
        (check_program(prog), false)
    }
}

pub(crate) fn modelcheck_program_cached(
    prog: &taut_syntax::Program,
    no_cache: bool,
) -> (taut_verify::ModelCheckSuiteReport, bool) {
    if !no_cache && disk_cache_enabled() {
        let dir = taut_syntax::cache::verify_cache_dir();
        check_program_protocols_cached_on_disk(prog, &dir)
    } else {
        (check_program_protocols(prog), false)
    }
}


pub(crate) fn load_and_parse(path: &str) -> Result<taut_syntax::Program, String> {
    load_program_with_imports(Path::new(path))
}

pub(crate) fn is_verification_diag_code(code: &str) -> bool {
    code.starts_with("V10")
        || matches!(
            code,
            "E0410" | "E0411" | "E0412" | "E0413" | "E0420" | "E0421" | "E0430" | "E0440" | "E0441" | "E0442" | "E0443" | "E0461" | "E0462"
        )
}

pub(crate) fn extract_span_snippet(src: &str, span: taut_syntax::Span) -> Option<String> {
    if span.end <= span.start || span.end > src.len() {
        return None;
    }
    if !src.is_char_boundary(span.start) || !src.is_char_boundary(span.end) {
        return None;
    }
    let raw = src[span.start..span.end].trim();
    if raw.is_empty() {
        return None;
    }
    // Collapse multiline whitespace to a single readable condition line (capped at 140 Unicode chars)
    let compact: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if compact.is_empty() {
        None
    } else if compact.chars().count() > 140 {
        let prefix: String = compact.chars().take(137).collect();
        Some(format!("{}...", prefix))
    } else {
        Some(compact)
    }
}

pub(crate) fn format_rich_diagnostic(file: &str, prog: &taut_syntax::Program, d: &taut_verify::Diagnostic) -> String {
    format_rich_diag_inner("error", file, prog, d, None)
}

pub(crate) fn format_rich_warning(file: &str, prog: &taut_syntax::Program, d: &taut_verify::Diagnostic) -> String {
    format_rich_diag_inner("warning", file, prog, d, None)
}

#[allow(dead_code)]
pub(crate) fn format_rich_diagnostic_with_src(
    file: &str,
    prog: &taut_syntax::Program,
    d: &taut_verify::Diagnostic,
    src_override: Option<&str>,
) -> String {
    format_rich_diag_inner("error", file, prog, d, src_override)
}

fn format_rich_diag_inner(
    severity: &str,
    file: &str,
    prog: &taut_syntax::Program,
    d: &taut_verify::Diagnostic,
    src_override: Option<&str>,
) -> String {
    let mut out = String::new();
    let diag_file = prog
        .source_files
        .get(d.span.file_id as usize)
        .map(|s| s.as_str())
        .unwrap_or(file);
    out.push_str(&format!(
        "{}[{}]: {}\n  --> {}:{}:{}\n",
        severity, d.code, d.message, diag_file, d.span.line, d.span.col
    ));
    let owned_src;
    let src_opt: Option<&str> = if let Some(s) = src_override {
        Some(s)
    } else if d.span.line > 0 {
        owned_src = fs::read_to_string(diag_file).ok();
        owned_src.as_deref()
    } else {
        None
    };
    let mut condition_snippet: Option<String> = None;
    if d.span.line > 0 {
        if let Some(src) = src_opt {
            if is_verification_diag_code(&d.code) {
                condition_snippet = extract_span_snippet(src, d.span);
            }
            if let Some(src_line) = src.lines().nth(d.span.line - 1) {
                let lno = format!("{}", d.span.line);
                let pad = " ".repeat(lno.len());
                let col_off = d.span.col.saturating_sub(1);
                let max_line_w = src_line.len().saturating_sub(col_off).clamp(1, 100);
                let width = d.span.end.saturating_sub(d.span.start).clamp(1, max_line_w);
                out.push_str(&format!("  {} |\n", pad));
                out.push_str(&format!("  {} | {}\n", lno, src_line));
                out.push_str(&format!("  {} | {}{}\n", pad, " ".repeat(col_off), "^".repeat(width)));
            }
        }
    }
    if let Some(cond) = condition_snippet {
        out.push_str(&format!("  = condition: {}\n", cond));
    }
    for n in &d.notes {
        if let Some(v) = n.strip_prefix("verdict: ") {
            out.push_str(&format!("  = verdict: {}\n", v));
        } else {
            out.push_str(&format!("  = note: {}\n", n));
        }
    }
    if !d.counterexample.is_empty() {
        let pairs: Vec<String> = d
            .counterexample
            .iter()
            .map(|(k, v)| format!("{} = {}", k, v))
            .collect();
        out.push_str(&format!("  = counterexample: {}\n", pairs.join(", ")));
    }
    out
}

pub(crate) fn emit_sarif_report(file: &str, prog: &taut_syntax::Program, report: &taut_verify::CheckReport) -> String {
    let to_sarif = |d: &taut_verify::Diagnostic, level: &str| {
        let diag_file = prog
            .source_files
            .get(d.span.file_id as usize)
            .map(|s| s.as_str())
            .unwrap_or(file);
        let mut msg = d.message.clone();
        if !d.counterexample.is_empty() {
            let pairs: Vec<String> = d
                .counterexample
                .iter()
                .map(|(k, v)| format!("{}={}", k, v))
                .collect();
            msg.push_str(&format!(" (counterexample: {})", pairs.join(", ")));
        }
        let mut obj = serde_json::json!({
            "ruleId": d.code,
            "level": level,
            "message": { "text": msg },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": diag_file },
                    "region": {
                        "startLine": d.span.line.max(1),
                        "startColumn": d.span.col.max(1)
                    }
                }
            }]
        });
        if let Some(kind) = d.counterexample_kind {
            obj["properties"] = serde_json::json!({
                "counterexample_kind": kind.as_str(),
            });
        }
        obj
    };
    let mut results: Vec<serde_json::Value> = report
        .diagnostics
        .iter()
        .map(|d| to_sarif(d, "error"))
        .collect();
    results.extend(report.warnings.iter().map(|w| to_sarif(w, "warning")));
    let doc = serde_json::json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "taut",
                    "version": "1.0.0",
                    "informationUri": "https://github.com/taut-lang/taut"
                }
            },
            "results": results
        }]
    });
    serde_json::to_string_pretty(&doc).unwrap_or_else(|_| "{}".into())
}

/// Validates a `comptime_emit_artifact(name, content)` relative artifact path fail-closed.
/// Rejects empty paths, NUL/control characters, backslashes, Windows drive prefixes,
/// absolute paths, `.` / `..` traversal components, empty segments, and trailing slashes.
pub(crate) fn validate_comptime_artifact_rel_path(raw: &str) -> Result<Vec<String>, String> {
    if raw.is_empty() || raw.trim().is_empty() {
        return Err("`--emit-artifacts` security violation: artifact name cannot be empty".into());
    }
    if raw.contains('\0') || raw.contains('\r') || raw.contains('\n') {
        return Err(format!(
            "`--emit-artifacts` security violation: artifact name `{}` contains forbidden NUL or newline byte",
            raw.escape_debug()
        ));
    }
    if raw.contains('\\') {
        return Err(format!(
            "`--emit-artifacts` security violation: backslash in artifact name `{}` is forbidden (use `/` relative paths)",
            raw
        ));
    }
    let bytes = raw.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return Err(format!(
            "`--emit-artifacts` security violation: drive-prefixed artifact name `{}` is forbidden",
            raw
        ));
    }
    if raw.starts_with('/') || Path::new(raw).is_absolute() {
        return Err(format!(
            "`--emit-artifacts` security violation: absolute artifact path `{}` is forbidden",
            raw
        ));
    }
    if raw.ends_with('/') {
        return Err(format!(
            "`--emit-artifacts` security violation: artifact path `{}` must name a file, not a directory",
            raw
        ));
    }

    let mut segments: Vec<String> = Vec::new();
    for seg in raw.split('/') {
        if seg.is_empty() {
            return Err(format!(
                "`--emit-artifacts` security violation: empty path segment in `{}` is forbidden",
                raw
            ));
        }
        if seg == "." || seg == ".." {
            return Err(format!(
                "`--emit-artifacts` security violation: path traversal segment `{}` in `{}` is forbidden",
                seg, raw
            ));
        }
        segments.push(seg.to_string());
    }
    if segments.is_empty() {
        return Err("`--emit-artifacts` security violation: artifact path has no segments".into());
    }
    for comp in Path::new(raw).components() {
        match comp {
            std::path::Component::Normal(_) => {}
            _ => {
                return Err(format!(
                    "`--emit-artifacts` security violation: non-normal path component in `{}` is forbidden",
                    raw
                ));
            }
        }
    }
    Ok(segments)
}

/// Writes `program.comptime_artifacts` safely into `out_dir` with strict path-traversal
/// and symlink-escape hardening. All artifact keys and existing filesystem components
/// are validated fail-closed BEFORE any directories or files are written.
pub(crate) fn emit_comptime_artifacts_to_dir(
    artifacts: &std::collections::BTreeMap<String, String>,
    out_dir: &Path,
) -> Result<usize, String> {
    let mut seen = std::collections::BTreeMap::new();
    emit_comptime_artifacts_to_dir_checked(artifacts, out_dir, "<target>", &mut seen)
}

/// Multi-target variant of `emit_comptime_artifacts_to_dir` that tracks emitted canonical
/// relative paths across targets in `seen` (`rel_path -> first_target`) and fails closed
/// on any cross-target artifact path collision instead of silently overwriting outputs.
pub(crate) fn emit_comptime_artifacts_to_dir_checked(
    artifacts: &std::collections::BTreeMap<String, String>,
    out_dir: &Path,
    source_label: &str,
    seen: &mut std::collections::BTreeMap<String, String>,
) -> Result<usize, String> {
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::PathBuf;

    // 1. Validate every artifact key syntactically and detect file/dir & cross-target collisions
    //    upfront (case-insensitively on ASCII so macOS/Windows volumes never silently overwrite
    //    `Report.json` with `report.json`!).
    let mut parsed: Vec<(String, Vec<String>, &str)> = Vec::with_capacity(artifacts.len());
    let mut dir_prefixes_ci: BTreeSet<String> = BTreeSet::new();
    let mut file_keys_ci: BTreeMap<String, String> = BTreeMap::new();
    for (name, content) in artifacts {
        let segs = validate_comptime_artifact_rel_path(name)?;
        let canon_rel = segs.join("/");
        let canon_ci = canon_rel.to_lowercase();
        if let Some(prev_name) = file_keys_ci.get(&canon_ci) {
            return Err(format!(
                "`--emit-artifacts` collision: artifact `{}` collides (case-insensitively) with `{}` in `{}`",
                canon_rel, prev_name, source_label
            ));
        }
        if let Some(prev_target) = seen.get(&canon_ci) {
            return Err(format!(
                "`--emit-artifacts` collision: artifact `{}` emitted by both `{}` and `{}` (refusing to silently overwrite)",
                canon_rel, prev_target, source_label
            ));
        }
        for depth in 1..segs.len() {
            let prefix_ci = segs[..depth].join("/").to_lowercase();
            if let Some(prev_target) = seen.get(&prefix_ci) {
                return Err(format!(
                    "`--emit-artifacts` conflict: `{}` emitted as file by `{}` collides with parent directory of `{}` from `{}`",
                    segs[..depth].join("/"),
                    prev_target,
                    canon_rel,
                    source_label
                ));
            }
            dir_prefixes_ci.insert(prefix_ci);
        }
        let child_prefix_ci = format!("{}/", canon_ci);
        if let Some((existing_child, prev_target)) = seen
            .iter()
            .find(|(k, _)| k.starts_with(&child_prefix_ci))
        {
            return Err(format!(
                "`--emit-artifacts` conflict: `{}` emitted as file by `{}` collides with existing child `{}` from `{}`",
                canon_rel, source_label, existing_child, prev_target
            ));
        }
        file_keys_ci.insert(canon_ci, canon_rel);
        parsed.push((name.clone(), segs, content.as_str()));
    }
    for (fk_ci, fk_orig) in &file_keys_ci {
        if dir_prefixes_ci.contains(fk_ci) {
            return Err(format!(
                "`--emit-artifacts` conflict: `{}` is used as both a file and a parent directory",
                fk_orig
            ));
        }
    }

    // 2. Ensure `out_dir` exists and canonicalize its root directory.
    if let Ok(meta) = fs::symlink_metadata(out_dir) {
        if !meta.is_dir() && !meta.file_type().is_symlink() {
            return Err(format!(
                "`--emit-artifacts` target `{}` exists and is not a directory",
                out_dir.display()
            ));
        }
    }
    fs::create_dir_all(out_dir).map_err(|e| {
        format!(
            "failed to create `--emit-artifacts` directory `{}`: {}",
            out_dir.display(),
            e
        )
    })?;
    let canon_root = fs::canonicalize(out_dir).map_err(|e| {
        format!(
            "failed to canonicalize `--emit-artifacts` directory `{}`: {}",
            out_dir.display(),
            e
        )
    })?;
    if !canon_root.is_dir() {
        return Err(format!(
            "`--emit-artifacts` target `{}` is not a directory",
            canon_root.display()
        ));
    }

    // 3. Pre-flight symlink/type check across ALL existing components under `canon_root`
    //    before mutating the filesystem.
    for (raw_name, segs, _) in &parsed {
        let mut cur = canon_root.clone();
        for (idx, seg) in segs.iter().enumerate() {
            cur.push(seg);
            match fs::symlink_metadata(&cur) {
                Ok(meta) => {
                    if meta.file_type().is_symlink() {
                        return Err(format!(
                            "`--emit-artifacts` security violation: refusing to traverse or overwrite symlink `{}` for artifact `{}`",
                            cur.display(),
                            raw_name
                        ));
                    }
                    let is_last = idx + 1 == segs.len();
                    if is_last && meta.is_dir() {
                        return Err(format!(
                            "`--emit-artifacts` error: target `{}` for artifact `{}` is an existing directory",
                            cur.display(),
                            raw_name
                        ));
                    }
                    if !is_last && !meta.is_dir() {
                        return Err(format!(
                            "`--emit-artifacts` error: parent `{}` for artifact `{}` exists and is not a directory",
                            cur.display(),
                            raw_name
                        ));
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => break,
                Err(e) => {
                    return Err(format!(
                        "`--emit-artifacts` error inspecting `{}`: {}",
                        cur.display(),
                        e
                    ));
                }
            }
        }
    }

    // 4. Create directories step-by-step and write each validated artifact strictly inside `canon_root`.
    for (raw_name, segs, content) in &parsed {
        let mut cur: PathBuf = canon_root.clone();
        for seg in &segs[..segs.len() - 1] {
            cur.push(seg);
            match fs::symlink_metadata(&cur) {
                Ok(meta) => {
                    if meta.file_type().is_symlink() || !meta.is_dir() {
                        return Err(format!(
                            "`--emit-artifacts` security violation: unsafe directory component `{}` for artifact `{}`",
                            cur.display(),
                            raw_name
                        ));
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    fs::create_dir(&cur).map_err(|e| {
                        format!(
                            "failed to create artifact subdir `{}`: {}",
                            cur.display(),
                            e
                        )
                    })?;
                }
                Err(e) => {
                    return Err(format!(
                        "`--emit-artifacts` error checking subdir `{}`: {}",
                        cur.display(),
                        e
                    ));
                }
            }
        }
        let canon_parent = fs::canonicalize(&cur).map_err(|e| {
            format!(
                "failed to canonicalize artifact parent `{}`: {}",
                cur.display(),
                e
            )
        })?;
        if !canon_parent.starts_with(&canon_root) {
            return Err(format!(
                "`--emit-artifacts` security violation: artifact `{}` resolved outside `{}`",
                raw_name,
                canon_root.display()
            ));
        }
        let target = canon_parent.join(segs.last().expect("non-empty segments"));
        if let Ok(meta) = fs::symlink_metadata(&target) {
            if meta.file_type().is_symlink() || meta.is_dir() {
                return Err(format!(
                    "`--emit-artifacts` security violation: refusing to write artifact `{}` to symlink or directory `{}`",
                    raw_name,
                    target.display()
                ));
            }
        }
        fs::write(&target, content).map_err(|e| {
            format!(
                "failed to write comptime artifact `{}` -> `{}`: {}",
                raw_name,
                target.display(),
                e
            )
        })?;
        seen.insert(segs.join("/").to_lowercase(), source_label.to_string());
    }

    Ok(parsed.len())
}

#[cfg(test)]
mod artifact_emit_tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn emit_comptime_artifacts_rejects_traversal_and_symlinks() {
        let base = std::env::temp_dir().join(format!(
            "taut_emit_art_sec_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let out_dir = base.join("out");
        let outside_dir = base.join("outside");
        fs::create_dir_all(&out_dir).unwrap();
        fs::create_dir_all(&outside_dir).unwrap();

        for bad in [
            "",
            "   ",
            "../escape.txt",
            "a/../../escape.txt",
            "/etc/passwd",
            "a\\b.txt",
            "C:foo.txt",
            "C:/foo.txt",
            "foo\0bar.txt",
            "dir/",
            "a//b.txt",
            "./a.txt",
            "a/./b.txt",
        ] {
            let mut arts = BTreeMap::new();
            arts.insert(bad.to_string(), "bad".to_string());
            let res = emit_comptime_artifacts_to_dir(&arts, &out_dir);
            assert!(res.is_err(), "must reject unsafe artifact path `{}`", bad.escape_debug());
        }

        // Symlink inside `out_dir` pointing to `outside_dir` must be rejected fail-closed!
        #[cfg(unix)]
        {
            let link_dir = out_dir.join("escape_link");
            std::os::unix::fs::symlink(&outside_dir, &link_dir).unwrap();
            let mut arts = BTreeMap::new();
            arts.insert("escape_link/pwn.txt".to_string(), "pwn".to_string());
            let res = emit_comptime_artifacts_to_dir(&arts, &out_dir);
            assert!(res.is_err(), "must reject symlink subdir escaping out_dir");
            assert!(!outside_dir.join("pwn.txt").exists(), "must not write outside out_dir");

            let link_file = out_dir.join("file_link.txt");
            let outside_file = outside_dir.join("secret.txt");
            fs::write(&outside_file, "original").unwrap();
            std::os::unix::fs::symlink(&outside_file, &link_file).unwrap();
            let mut arts2 = BTreeMap::new();
            arts2.insert("file_link.txt".to_string(), "overwritten".to_string());
            let res2 = emit_comptime_artifacts_to_dir(&arts2, &out_dir);
            assert!(res2.is_err(), "must reject symlink file target");
            assert_eq!(fs::read_to_string(&outside_file).unwrap(), "original");
        }

        // Valid relative & nested artifacts succeed cleanly!
        let mut good = BTreeMap::new();
        good.insert("manifest.json".to_string(), "{\"ok\":true}\n".to_string());
        good.insert("nested/routes/api.json".to_string(), "[]\n".to_string());
        let n = emit_comptime_artifacts_to_dir(&good, &out_dir).expect("valid artifacts must succeed");

        // R3 #10: Case-insensitive collisions (`Report.json` vs `report.json`) must fail closed
        // both within one target AND across separate targets (macOS/Windows safety).
        let mut ci_intra = BTreeMap::new();
        ci_intra.insert("Report.json".to_string(), "1".to_string());
        ci_intra.insert("report.json".to_string(), "2".to_string());
        let ci_intra_res = emit_comptime_artifacts_to_dir(&ci_intra, &out_dir);
        assert!(
            ci_intra_res.is_err() && ci_intra_res.unwrap_err().contains("collision"),
            "R3 #10: intra-target case-insensitive collision must fail closed"
        );

        let mut seen = BTreeMap::new();
        let mut a1 = BTreeMap::new();
        a1.insert("Docs/Schema.json".to_string(), "first".to_string());
        emit_comptime_artifacts_to_dir_checked(&a1, &out_dir, "pkg_a", &mut seen)
            .expect("first target succeeds");
        let mut a2 = BTreeMap::new();
        a2.insert("docs/schema.json".to_string(), "second".to_string());
        let ci_cross_res = emit_comptime_artifacts_to_dir_checked(&a2, &out_dir, "pkg_b", &mut seen);
        assert!(
            ci_cross_res.is_err() && ci_cross_res.unwrap_err().contains("collision"),
            "R3 #10: cross-target case-insensitive collision must fail closed"
        );

        // R4 #6: Full Unicode case-folding collision (`État.json` vs `état.json` on APFS)
        let mut uni_ci = BTreeMap::new();
        uni_ci.insert("État.json".to_string(), "1".to_string());
        uni_ci.insert("état.json".to_string(), "2".to_string());
        let uni_res = emit_comptime_artifacts_to_dir(&uni_ci, &out_dir);
        assert!(
            uni_res.is_err() && uni_res.unwrap_err().contains("collision"),
            "R4 #6: Unicode case-folding collision (`État.json` vs `état.json`) must fail closed"
        );
        assert_eq!(n, 2);
        assert_eq!(fs::read_to_string(out_dir.join("manifest.json")).unwrap(), "{\"ok\":true}\n");
        assert_eq!(fs::read_to_string(out_dir.join("nested/routes/api.json")).unwrap(), "[]\n");

        let _ = fs::remove_dir_all(&base);
    }
}

