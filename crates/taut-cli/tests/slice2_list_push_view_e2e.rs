//! Slice 2 End-to-End CLI Tests:
//! 1. Runtime execution parity (Kova + LLVM AOT, `live_objects=0`, CoW cloning exercised)
//! 2. Strict 0-byte / 0-symbol ghost erasure (`list_view`, `GhostSeq`, `seq_push_*` absent from binaries)
//! 3. Official Lean 4.36.0 export & independent kernel replay (`taut check --export-lean4` +
//!    `taut verify-proofs --solver lean4`), plus Lean 4 negative mutation control!

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_slice2_cli_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn lean4_36_bin() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"))
        .filter(|p| p.exists())
}

#[test]
fn slice2_runtime_parity_kova_llvm_and_zero_byte_ghost_erasure() {
    let dir = temp_dir("parity_erasure");
    let std_dir = repo_root().join("std");
    let src_path = dir.join("list_push_business.taut");
    let src = r#"
import std.proof.{list_view}

@derive(Eq)
pub type FileId = Int where self >= 0

pub record Entry {
    pub id Int
    pub val Int
}

pub fn append_via_view(inout xs List[Int], v Int) Int
    ensures list_view(xs) == old(list_view(xs)).push(v)
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}

pub fn append_int(inout xs List[Int], v Int) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())] == v
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}

pub fn append_record(inout xs List[Entry], e Entry) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())].id == e.id
    ensures xs[old(xs.len())].val == e.val
    ensures forall k in 0..old(xs.len()): xs[k].id == old(xs)[k].id && xs[k].val == old(xs)[k].val
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(e)
    id
}

pub fn main() Int {
    // 1. Empty list -> push under CoW sharing
    var empty List[Int] = []
    let snap0 = empty
    let id0 = append_via_view(empty, 7)
    ghost {
        assert snap0.len() == 0
        assert empty.len() == 1
        assert empty[id0] == 7
        assert list_view(empty) == list_view(snap0).push(7)
    }

    // 2. Non-empty list -> view-only contract + direct contract under CoW sharing
    var xs List[Int] = [10, 20]
    let snap1 = xs
    let id1 = append_via_view(xs, 30)
    ghost {
        assert xs.len() == snap1.len() + 1
        assert forall k in 0..snap1.len(): xs[k] == snap1[k]
    }
    let id2 = append_int(xs, 40)

    // 3. List[Record] push + prefix preservation
    var es List[Entry] = [Entry { id = 0, val = 100 }]
    let eid = append_record(es, Entry { id = 1, val = 200 })

    let total = empty[id0] + snap0.len() + xs[0] + xs[1] + xs[id1] + xs[id2] + snap1.len() + es[0].val + es[eid].val
    print(total)
    0
}
"#;
    fs::write(&src_path, src).expect("write source");

    let llvm_bin = dir.join("app_llvm");
    let build_llvm = Command::new(taut_bin())
        .env("TAUT_STD_DIR", &std_dir)
        .args(["build", "--backend", "llvm", "-o"])
        .arg(&llvm_bin)
        .arg(&src_path)
        .output()
        .expect("build llvm");
    assert!(
        build_llvm.status.success(),
        "llvm build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_llvm.stdout),
        String::from_utf8_lossy(&build_llvm.stderr)
    );

    let run_llvm = Command::new(&llvm_bin).output().expect("run llvm binary");
    assert!(run_llvm.status.success(), "llvm run failed");
    let llvm_stdout = String::from_utf8_lossy(&run_llvm.stdout);

    // 7 + 0 + 10 + 20 + 30 + 40 + 2 + 100 + 200 = 409
    assert!(
        llvm_stdout.contains("409"),
        "expected LLVM output to contain 409, got:\n{}",
        llvm_stdout
    );
    assert!(
        llvm_stdout.contains("live_objects=0"),
        "expected zero Perceus RC leaks (live_objects=0), got:\n{}",
        llvm_stdout
    );
    assert!(
        !llvm_stdout.contains("cow_clones=0"),
        "expected real CoW clone exercised at runtime, got:\n{}",
        llvm_stdout
    );

    // Cranelift JIT parity (unconditional across hosted CI runners).
    let run_jit = Command::new(taut_bin())
        .env("TAUT_STD_DIR", &std_dir)
        .args(["run", "--backend", "jit"])
        .arg(&src_path)
        .output()
        .expect("run jit");
    let jit_stdout = String::from_utf8_lossy(&run_jit.stdout);
    assert!(
        run_jit.status.success() && jit_stdout.contains("409"),
        "JIT run failed:\nstatus={:?}\nstdout:\n{}\nstderr:\n{}",
        run_jit.status,
        jit_stdout,
        String::from_utf8_lossy(&run_jit.stderr)
    );

    // Kova parity + 0-byte erasure whenever the `kova` compiler is installed.
    let mut binaries_to_audit: Vec<(&str, PathBuf)> = vec![("llvm", llvm_bin)];
    if taut_kova::is_kova_available() {
        let kova_bin = dir.join("app_kova");
        let build_kova = Command::new(taut_bin())
            .env("TAUT_STD_DIR", &std_dir)
            .env("TAUT_KOVA_JOBS", "1")
            .args(["build", "--backend", "kova", "-o"])
            .arg(&kova_bin)
            .arg(&src_path)
            .output()
            .expect("build kova");
        assert!(
            build_kova.status.success(),
            "kova build failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build_kova.stdout),
            String::from_utf8_lossy(&build_kova.stderr)
        );
        let run_kova = Command::new(&kova_bin).output().expect("run kova binary");
        assert!(run_kova.status.success(), "kova run failed");
        let kova_stdout = String::from_utf8_lossy(&run_kova.stdout);
        assert!(
            kova_stdout.contains("409"),
            "expected Kova output to contain 409, got:\n{}",
            kova_stdout
        );
        binaries_to_audit.push(("kova", kova_bin));
    }

    // Verify 0-byte / 0-symbol ghost erasure in emitted native binaries.
    #[cfg(unix)]
    for (label, bin) in &binaries_to_audit {
        let nm = Command::new("nm").arg(bin).output().expect("run nm");
        let syms = String::from_utf8_lossy(&nm.stdout).to_lowercase();
        for forbidden in ["list_view", "ghostseq", "seq_push", "seq_empty"] {
            assert!(
                !syms.contains(forbidden),
                "0-byte erasure violation: `{}` leaked into {} binary symbols",
                forbidden,
                label
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slice2_lean4_export_and_official_kernel_replay() {
    let dir = temp_dir("lean4_replay");
    let std_dir = repo_root().join("std");
    let src_path = dir.join("list_push_lean.taut");
    let lean_dir = dir.join("lean_out");

    let src = r#"
import std.proof.{list_view}

@derive(Eq)
pub type FileId = Int where self >= 0

pub record Entry {
    pub id Int
    pub val Int
}

pub fn append_int(inout xs List[Int], v Int) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())] == v
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}

pub fn double_append(inout xs List[Int], a Int, b Int)
    ensures xs.len() == old(xs.len()) + 2
    ensures xs[old(xs.len())] == a
    ensures xs[old(xs.len()) + 1] == b
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
{
    xs.push(a)
    xs.push(b)
}

pub fn append_file_id(inout xs List[FileId], fid FileId) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())] == fid
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(fid)
    id
}

pub fn append_record(inout xs List[Entry], e Entry) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())].id == e.id
    ensures xs[old(xs.len())].val == e.val
    ensures forall k in 0..old(xs.len()): xs[k].id == old(xs)[k].id && xs[k].val == old(xs)[k].val
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(e)
    id
}

pub fn append_via_view(inout xs List[Int], v Int) Int
    ensures list_view(xs) == old(list_view(xs)).push(v)
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}
"#;
    fs::write(&src_path, src).expect("write source");

    let export = Command::new(taut_bin())
        .env("TAUT_STD_DIR", &std_dir)
        .args(["check", "--export-lean4"])
        .arg(&lean_dir)
        .arg(&src_path)
        .output()
        .expect("run taut check --export-lean4");
    assert!(
        export.status.success(),
        "taut check --export-lean4 failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&export.stdout),
        String::from_utf8_lossy(&export.stderr)
    );

    let lean_src = fs::read_to_string(lean_dir.join("TautSpec.lean")).expect("read TautSpec.lean");
    let has_code_sorry = lean_src.lines().any(|line| {
        let code = line.split("--").next().unwrap_or("");
        code.split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|tok| tok == "sorry" || tok == "admit")
    });
    assert!(!has_code_sorry, "exported Lean 4 spec must have 0 sorry/admit in code");
    for expected in [
        "taut_obl_append_int_ensures_2",
        "taut_obl_double_append_ensures_3",
        "taut_obl_append_file_id_ensures_2",
        "taut_obl_append_record_ensures_3",
        "taut_obl_append_via_view_ensures_0",
        "theorem tautIdx_append_left",
        "theorem tautIdx_append_self",
        "def tautListView",
    ] {
        assert!(
            lean_src.contains(expected),
            "expected `{}` in exported TautSpec.lean",
            expected
        );
    }

    if let Some(lean_bin) = lean4_36_bin() {
        let lean_parent = lean_bin.parent().expect("lean bin parent");
        let cur_path = std::env::var("PATH").unwrap_or_default();
        let new_path = format!("{}:{}", lean_parent.display(), cur_path);
        let audit = Command::new(taut_bin())
            .env("TAUT_STD_DIR", &std_dir)
            .env("PATH", &new_path)
            .args(["verify-proofs"])
            .arg(&lean_dir)
            .args(["--solver", "lean4"])
            .output()
            .expect("run taut verify-proofs --solver lean4");
        assert!(
            audit.status.success(),
            "official Lean 4.36.0 audit failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&audit.stdout),
            String::from_utf8_lossy(&audit.stderr)
        );

        // Negative Lean 4 control: corrupting prefix in exported spec MUST fail Lean 4.36.0!
        let bad_src_path = dir.join("bad_prefix.taut");
        let bad_lean_dir = dir.join("bad_lean_out");
        fs::write(
            &bad_src_path,
            r#"
pub fn bad_corrupt(inout xs List[Int], v Int)
    requires xs.len() > 0
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
{
    xs[0] = v
    xs.push(v)
}
"#,
        )
        .expect("write bad source");
        let _ = Command::new(taut_bin())
            .env("TAUT_STD_DIR", &std_dir)
            .args(["check", "--export-lean4"])
            .arg(&bad_lean_dir)
            .arg(&bad_src_path)
            .output()
            .expect("export bad lean");
        let bad_lean_file = bad_lean_dir.join("TautSpec.lean");
        assert!(bad_lean_file.exists(), "expected bad TautSpec.lean exported");
        let bad_check = Command::new(&lean_bin)
            .arg(&bad_lean_file)
            .output()
            .expect("run lean 4.36.0 on bad spec");
        assert!(
            !bad_check.status.success(),
            "Lean 4.36.0 MUST reject corrupted prefix proof!"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slice2_branch_merge_list_push_view_cli_and_negative_e2e() {
    let dir = temp_dir("branch_push_view");
    let std_dir = repo_root().join("std");
    let ok_path = dir.join("branch_ok.taut");
    let bad_path = dir.join("branch_bad.taut");

    fs::write(
        &ok_path,
        r#"
import std.proof.{list_view}

pub fn both(inout xs List[Int], v Int, flag Bool)
    ensures xs.len() == old(xs.len()) + 1
    ensures forall j in 0..old(xs.len()): xs[j] == old(xs)[j]
    ensures xs[old(xs.len())] == (if flag { v } else { 3 })
{
    if flag { xs.push(v) } else { xs.push(3) }
}

pub fn choose_view(inout xs List[Int], b Bool)
    ensures list_view(xs) == old(list_view(xs)).push(if b { 1 } else { 2 })
{
    if b { xs.push(1) } else { xs.push(2) }
}
"#,
    )
    .expect("write branch_ok.taut");

    let ok_out = Command::new(taut_bin())
        .env("TAUT_STD_DIR", &std_dir)
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("run taut check branch_ok.taut");
    assert!(
        ok_out.status.success(),
        "branch_ok.taut must pass `taut check`:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );

    fs::write(
        &bad_path,
        r#"
pub fn both_bad(inout xs List[Int], v Int, flag Bool)
    ensures xs.len() == old(xs.len()) + 1
    ensures forall j in 0..old(xs.len()): xs[j] == old(xs)[j]
    ensures xs[old(xs.len())] == (if flag { v } else { 3 })
{
    if flag { xs.push(v) } else { xs.push(4) }
}
"#,
    )
    .expect("write branch_bad.taut");

    let bad_out = Command::new(taut_bin())
        .env("TAUT_STD_DIR", &std_dir)
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("run taut check branch_bad.taut");
    let bad_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&bad_out.stdout),
        String::from_utf8_lossy(&bad_out.stderr)
    );
    assert!(
        !bad_out.status.success() && bad_combined.contains("V1004"),
        "branch_bad.taut MUST fail closed with V1004:\n{bad_combined}"
    );

    let _ = fs::remove_dir_all(&dir);
}
