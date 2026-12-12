use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

fn run_taut(dir: &Path, cache_dir: &Path, args: &[&str]) -> std::process::Output {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    Command::new(taut_bin)
        .current_dir(dir)
        .env("TAUT_CACHE_DIR", cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .args(args)
        .output()
        .expect("spawn taut CLI")
}

fn extract_fn_cache_hits_misses(stdout: &str) -> Option<(usize, usize)> {
    let marker = "fn_cache=HIT:";
    let pos = stdout.find(marker)?;
    let rest = &stdout[pos + marker.len()..];
    let slash = rest.find("/MISS:")?;
    let hits: usize = rest[..slash].parse().ok()?;
    let after_miss = &rest[slash + "/MISS:".len()..];
    let digits_len = after_miss
        .bytes()
        .take_while(|b| b.is_ascii_digit())
        .count();
    let misses: usize = after_miss[..digits_len].parse().ok()?;
    Some((hits, misses))
}

fn extract_pub_digest_for(stdout: &str, pkg_name: &str) -> Option<String> {
    let needle = format!(" {} [pub:", pkg_name);
    for line in stdout.lines() {
        if let Some(pos) = line.find(&needle) {
            let rest = &line[pos + needle.len()..];
            if let Some(end) = rest.find(']') {
                return Some(rest[..end].to_string());
            }
        }
    }
    None
}

#[test]
fn pkg_dep_graph_detects_import_and_manifest_cycles_with_e0111() {
    let tmp = std::env::temp_dir().join(format!(
        "taut_pkg_dep_cycle_e2e_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let cache = tmp.join("cache");

    // 1. Cyclic package imports: pkg_a -> pkg_b -> pkg_a
    let imp_ws = tmp.join("import_cycle");
    fs::create_dir_all(imp_ws.join("pkg_a")).unwrap();
    fs::create_dir_all(imp_ws.join("pkg_b")).unwrap();
    fs::write(
        imp_ws.join("taut.toml"),
        "[package]\nname = \"imp_cycle_root\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        imp_ws.join("pkg_a/a.taut"),
        "import pkg_b\npub fn fa() Int { pkg_b.fb() }\n",
    )
    .unwrap();
    fs::write(
        imp_ws.join("pkg_b/b.taut"),
        "import pkg_a\npub fn fb() Int { pkg_a.fa() }\n",
    )
    .unwrap();

    let out = run_taut(&imp_ws, &cache, &["check", "pkg_a/a.taut", "--print-dep-graph"]);
    assert!(!out.status.success(), "cyclic imports must fail closed");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("E0111") && stderr.contains("pkg_a -> pkg_b -> pkg_a"),
        "expected E0111 with exact cycle chain `pkg_a -> pkg_b -> pkg_a`, got stderr:\n{}",
        stderr
    );

    // 2. Cyclic taut.toml [dependencies]: m_a -> m_b -> m_a (even without source imports!)
    let man_ws = tmp.join("manifest_cycle");
    fs::create_dir_all(man_ws.join("m_a")).unwrap();
    fs::create_dir_all(man_ws.join("m_b")).unwrap();
    fs::write(
        man_ws.join("m_a/taut.toml"),
        "[package]\nname = \"m_a\"\nversion = \"0.1.0\"\n\n[dependencies.m_b]\npath = \"../m_b\"\n",
    )
    .unwrap();
    fs::write(
        man_ws.join("m_b/taut.toml"),
        "[package]\nname = \"m_b\"\nversion = \"0.1.0\"\n\n[dependencies.m_a]\npath = \"../m_a\"\n",
    )
    .unwrap();
    fs::write(man_ws.join("m_a/lib.taut"), "pub fn fa() Int { 1 }\n").unwrap();
    fs::write(man_ws.join("m_b/lib.taut"), "pub fn fb() Int { 2 }\n").unwrap();

    let out_m = run_taut(&man_ws, &cache, &["check", "m_a"]);
    assert!(!out_m.status.success(), "cyclic taut.toml dependencies must fail closed");
    let stderr_m = String::from_utf8_lossy(&out_m.stderr);
    assert!(
        stderr_m.contains("E0111") && stderr_m.contains("m_a -> m_b -> m_a"),
        "expected E0111 with exact manifest cycle chain `m_a -> m_b -> m_a`, got stderr:\n{}",
        stderr_m
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn pkg_public_interface_digest_isolates_private_edits_and_invalidates_pub_contracts() {
    let tmp = std::env::temp_dir().join(format!(
        "taut_pkg_pub_iso_e2e_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let cache = tmp.join("cache");
    let up_dir = tmp.join("upstream");
    let app_dir = tmp.join("app");
    fs::create_dir_all(&up_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();
    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"iso_ws\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let up_v1 = r#"
fn internal_adjust(x Int) Int {
    x + 1
}

pub fn guarded_inc(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    let v = internal_adjust(x)
    if v >= 1 { v } else { 1 }
}

pub pure fn triple(x Int) Int
    requires x >= 0 && x <= 100
{
    x * 3
}
"#;
    let app_src = r#"
import upstream

pub fn downstream_one(a Int) Int
    requires a >= 0
    ensures result >= 1
{
    upstream.guarded_inc(a)
}

pub fn downstream_two(b Int) Int
    requires b >= 0 && b <= 20
    ensures result == b * 3
{
    upstream.triple(b)
}

pub fn downstream_three(c Int) Int
    requires c >= 0 && c <= 10
    ensures result >= 1
{
    upstream.guarded_inc(c) + upstream.triple(c)
}
"#;
    fs::write(up_dir.join("lib.taut"), up_v1).unwrap();
    fs::write(app_dir.join("main.taut"), app_src).unwrap();

    // Run 1: Cold check warms disk fn cache and prints baseline dep graph digest.
    let out1 = run_taut(
        &tmp,
        &cache,
        &["check", "app/main.taut", "--print-dep-graph", "--profile-compile"],
    );
    let stdout1 = String::from_utf8_lossy(&out1.stdout);
    let stderr1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        out1.status.success(),
        "baseline check must pass:\nstdout:\n{}\nstderr:\n{}",
        stdout1,
        stderr1
    );
    let up_digest_1 = extract_pub_digest_for(&stdout1, "upstream")
        .expect("expected upstream [pub:...] digest in --print-dep-graph output");
    let (hits1, misses1) = extract_fn_cache_hits_misses(&stdout1)
        .expect("expected fn_cache=HIT:/MISS: in --profile-compile output");
    assert_eq!(hits1, 0, "cold run should have 0 fn_cache hits");
    assert!(misses1 >= 5, "cold run should verify upstream + downstream functions (misses={})", misses1);

    // Run 2: Edit ONLY private upstream helper body + add comments + add a new private helper!
    let up_v2 = r#"
// Completely rewritten private helper with extra comments & whitespace
fn internal_adjust(x Int) Int {
    let shifted = x + 10
    shifted - 5
}

fn unused_private_helper(k Int) Int {
    k * 7 + 3
}

pub fn guarded_inc(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    let v = internal_adjust(x)
    if v >= 1 { v } else { 1 }
}

pub pure fn triple(x Int) Int
    requires x >= 0 && x <= 100
{
    x * 3
}
"#;
    fs::write(up_dir.join("lib.taut"), up_v2).unwrap();
    let out2 = run_taut(
        &tmp,
        &cache,
        &["check", "app/main.taut", "--print-dep-graph", "--profile-compile"],
    );
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        out2.status.success(),
        "private edit check must pass:\nstdout:\n{}\nstderr:\n{}",
        stdout2,
        stderr2
    );
    let up_digest_2 = extract_pub_digest_for(&stdout2, "upstream")
        .expect("expected upstream digest after private edit");
    assert_eq!(
        up_digest_1, up_digest_2,
        "editing private upstream function body/helpers MUST NOT change upstream public digest"
    );
    let (hits2, misses2) = extract_fn_cache_hits_misses(&stdout2)
        .expect("expected fn_cache stats after private edit");
    assert!(
        hits2 >= 3,
        "all 3 downstream functions in `app` MUST hit fn cache after private upstream edit (hits={}, misses={})\nstdout:\n{}",
        hits2,
        misses2,
        stdout2
    );

    // Run 3: Edit `pub` upstream `ensures` contract (`result >= 1` -> `result >= 0`) -> MUST MISS & FAIL CLOSED!
    let up_v3 = up_v1.replace("ensures result >= 1", "ensures result >= 0");
    fs::write(up_dir.join("lib.taut"), &up_v3).unwrap();
    let out3 = run_taut(
        &tmp,
        &cache,
        &["check", "app/main.taut", "--print-dep-graph", "--profile-compile"],
    );
    let stdout3 = String::from_utf8_lossy(&out3.stdout);
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(
        !out3.status.success(),
        "weakening upstream `pub` ensures contract MUST invalidate downstream cache and fail closed!\nstdout:\n{}\nstderr:\n{}",
        stdout3,
        stderr3
    );
    let up_digest_3 = extract_pub_digest_for(&stdout3, "upstream")
        .expect("expected upstream digest after pub contract edit");
    assert_ne!(
        up_digest_1, up_digest_3,
        "editing upstream `pub` ensures contract MUST change upstream public digest"
    );
    assert!(
        stderr3.contains("V1004") || stdout3.contains("FAIL"),
        "expected V1004 verification failure on downstream caller:\nstdout:\n{}\nstderr:\n{}",
        stdout3,
        stderr3
    );
    let (_hits3, misses3) = extract_fn_cache_hits_misses(&stdout3)
        .expect("expected fn_cache stats after pub contract edit");
    assert!(
        misses3 >= 3,
        "downstream callers MUST miss verification cache when upstream pub contract changes (misses={})",
        misses3
    );

    // Run 4: Edit unfolded `pub pure` body (`x * 3` -> `x * 4`) -> MUST change digest & fail closed!
    let up_v4 = up_v1.replace("x * 3", "x * 4");
    fs::write(up_dir.join("lib.taut"), &up_v4).unwrap();
    let out4 = run_taut(
        &tmp,
        &cache,
        &["check", "app/main.taut", "--print-dep-graph", "--profile-compile"],
    );
    let stdout4 = String::from_utf8_lossy(&out4.stdout);
    assert!(
        !out4.status.success(),
        "editing unfolded `pub pure` upstream body MUST invalidate downstream cache and fail closed"
    );
    let up_digest_4 = extract_pub_digest_for(&stdout4, "upstream")
        .expect("expected upstream digest after pub pure body edit");
    assert_ne!(
        up_digest_1, up_digest_4,
        "editing unfolded `pub pure` body MUST change upstream public digest"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn taut_check_print_dep_graph_is_deterministic_topological_order() {
    let tmp = std::env::temp_dir().join(format!(
        "taut_pkg_dep_topo_e2e_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let cache = tmp.join("cache");
    for sub in ["pkg_core", "pkg_left", "pkg_right", "app"] {
        fs::create_dir_all(tmp.join(sub)).unwrap();
    }
    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"diamond_ws\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        tmp.join("pkg_core/core.taut"),
        "pub pure fn base_val() Int { 10 }\n",
    )
    .unwrap();
    fs::write(
        tmp.join("pkg_left/left.taut"),
        "import pkg_core\npub pure fn left_val() Int { pkg_core.base_val() + 1 }\n",
    )
    .unwrap();
    fs::write(
        tmp.join("pkg_right/right.taut"),
        "import pkg_core\npub pure fn right_val() Int { pkg_core.base_val() + 2 }\n",
    )
    .unwrap();
    fs::write(
        tmp.join("app/main.taut"),
        "import pkg_left\nimport pkg_right\npub fn main() Int { pkg_left.left_val() + pkg_right.right_val() }\n",
    )
    .unwrap();

    let out_a = run_taut(&tmp, &cache, &["check", "app/main.taut", "--print-dep-graph"]);
    let out_b = run_taut(&tmp, &cache, &["check", "app/main.taut", "--print-dep-graph"]);
    assert!(out_a.status.success() && out_b.status.success());

    let text_a = String::from_utf8_lossy(&out_a.stdout);
    let text_b = String::from_utf8_lossy(&out_b.stdout);

    let dag_lines_a: Vec<&str> = text_a
        .lines()
        .take_while(|l| !l.starts_with("PASS"))
        .collect();
    let dag_lines_b: Vec<&str> = text_b
        .lines()
        .take_while(|l| !l.starts_with("PASS"))
        .collect();
    assert_eq!(
        dag_lines_a, dag_lines_b,
        "--print-dep-graph output MUST be byte-for-byte deterministic across runs"
    );

    let joined = dag_lines_a.join("\n");
    let pos_core = joined.find("pkg_core [pub:").expect("pkg_core line");
    let pos_left = joined.find("pkg_left [pub:").expect("pkg_left line");
    let pos_right = joined.find("pkg_right [pub:").expect("pkg_right line");
    let pos_app = joined.find("app [pub:").expect("app line");
    assert!(
        pos_core < pos_left && pos_core < pos_right && pos_left < pos_app && pos_right < pos_app,
        "topological order violated in --print-dep-graph:\n{}",
        joined
    );
    assert!(
        pos_left < pos_right,
        "deterministic tie-breaking should order pkg_left before pkg_right:\n{}",
        joined
    );

    // Also verify `--print-dep-graph --json` emits valid JSON with topological_order and digests.
    let out_json = run_taut(
        &tmp,
        &cache,
        &["check", "app/main.taut", "--print-dep-graph", "--json"],
    );
    assert!(out_json.status.success());
    let val: serde_json::Value =
        serde_json::from_slice(&out_json.stdout).expect("valid JSON with --print-dep-graph --json");
    let order: Vec<&str> = val["dep_graph"]["topological_order"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert_eq!(order, vec!["pkg_core", "pkg_left", "pkg_right", "app"]);

    // Verify direct `taut_pkg::build_program_dep_graph` agrees with CLI output.
    let prog = taut_pkg::load_package_with_overlays(
        &tmp.join("app/main.taut"),
        taut_pkg::LoadMode::Production,
        &BTreeMap::new(),
        &BTreeMap::new(),
    )
    .expect("load diamond");
    let g = taut_pkg::build_program_dep_graph(&prog).expect("build dag");
    let names: Vec<&str> = g.nodes.iter().filter(|n| !n.is_std).map(|n| n.name.as_str()).collect();
    assert_eq!(names, vec!["pkg_core", "pkg_left", "pkg_right", "app"]);

    let _ = fs::remove_dir_all(&tmp);
}
