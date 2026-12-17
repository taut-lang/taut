//! Cross-Backend CLI E2E Parity Suite for `DEF-211` — General CoW Elimination Passes
//! across `--backend kova` (`O0`/`O2`), `--backend aot` (`O0`/`O2`), and `--backend jit`:
//!   - Runs every Gap A / Gap B / Gap C unique (`cow_count() == 0`, `@mem.no_cow`) AND aliased
//!     (`RC >= 2`) regression test through `taut test` (strict per-test Perceus `live == 0`!).
//!   - Verifies Kova `--emit-kir` lowers Gap A with `tmo_uniq` and Gap C with `mo_uniq`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_def211_cli_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def211_general_cow_all_three_gaps_kova_aot_jit_live_zero_parity() {
    let dir = temp_dir("matrix");
    let test_path = dir.join("def211_matrix_test.taut");
    let src = r#"
import std.mem

record GcHeap {
    headers List[Int]
    bs Bytes
    count Int
}

record Inst {
    heap GcHeap
    tag Int
}

record Deep {
    inst Inst
}

enum Step {
    Zero
    Val(Int)
    Pair(Int, Int)
}

fn make_pair(n Int) (List[Int], List[Int]) {
    var a List[Int] = []
    var b List[Int] = []
    var i = 0
    while i < n {
        a.push(i)
        b.push(i * 2)
        i += 1
    }
    (a, b)
}

fn make_nested(n Int) ((List[Int], List[Int]), Int) {
    var a List[Int] = []
    var b List[Int] = []
    a.push(n)
    b.push(n + 10)
    ((a, b), n + 100)
}

fn make_pair_res(ok Bool, n Int) Result[(List[Int], List[Int]), Text] {
    if !ok {
        return Err("fail_" ++ n.to_text())
    }
    Ok(make_pair(n))
}

fn identity_tuple(t (List[Int], List[Int])) (List[Int], List[Int]) {
    t
}

@mem.no_cow
fn run_try_pair(ok Bool, n Int) Result[Int, Text] {
    var (a, b) = make_pair_res(ok, n)?
    a.push(99)
    b.push(100)
    Ok(a.len() + b.len())
}

@test
fn test_gap_a_unique_let_tuple_zero_cow() {
    let c0 = mem.cow_count()
    var (a, b) = make_pair(4)
    var i = 0
    while i < 25 {
        a.push(i)
        b.push(i)
        i += 1
    }
    var (k1, _) = make_pair(3)
    k1.push(1)
    var (_, k2) = make_pair(3)
    k2.push(2)
    var (nx, ny) = make_nested(5).0
    nx.push(1)
    ny.push(2)
    let nz = make_nested(5).1
    var (ca, cb) = if nz > 0 { make_pair(2) } else { make_pair(3) }
    ca.push(5)
    cb.push(6)
    let ok_v = match run_try_pair(true, 3) { Ok(v) => v Err(_) => -1 }
    let err_v = match run_try_pair(false, 3) { Ok(v) => v Err(_) => 7 }
    var loop_sum = 0
    var j = 0
    while j < 12 {
        var (la, lb) = make_pair(2)
        la.push(j)
        lb.push(j)
        loop_sum += la.len() + lb.len()
        j += 1
    }
    assert mem.cow_count() - c0 == 0
    assert a.len() == 29 && b.len() == 29 && k1.len() == 4 && k2.len() == 4
    assert nx.len() == 2 && ny.len() == 2 && nz == 105
    assert ca.len() == 3 && cb.len() == 3 && ok_v == 8 && err_v == 7 && loop_sum == 72
}

@test
fn test_gap_a_aliased_and_runtime_shared_tuple_safety() {
    let existing = make_pair(10)
    var (a, b) = existing
    a.push(99)
    b.push(88)
    assert existing.0.len() == 10 && existing.1.len() == 10
    assert a.len() == 11 && a[10] == 99 && b.len() == 11 && b[10] == 88

    var (sa, sb) = identity_tuple(existing)
    sa.push(77)
    sb.push(66)
    assert existing.0.len() == 10 && existing.1.len() == 10
    assert sa.len() == 11 && sa[10] == 77 && sb.len() == 11 && sb[10] == 66

    var (ma, _) = if false { make_pair(1) } else { existing }
    ma.push(55)
    assert existing.0.len() == 10 && ma.len() == 11 && ma[10] == 55
}

fn make_row() List[Int] {
    var r List[Int] = []
    r.push(0)
    r
}

@test
fn test_gap_b_cfg_arg_push_and_nested_rmw_zero_cow() {
    let c0 = mem.cow_count()
    var xs List[Int] = []
    var bs = Bytes.filled(8, 0u8)
    var m List[List[Int]] = []
    m.push(make_row())
    var inst = Inst {
        heap = GcHeap { headers = [], bs = Bytes.filled(8, 0u8), count = 0 },
        tag = 5,
    }
    inst.heap.headers.push(0)
    var i = 0
    while i < 25 {
        xs.push(if i % 2 == 0 { i } else { xs.len() })
        let st = if i % 3 == 0 { Step.Zero } else if i % 3 == 1 { Step.Val(i) } else { Step.Pair(i, 2) }
        xs.push(match st { Zero => 0 Val(v) => v Pair(a, b) => a + b })
        inst.heap.headers.push(if i % 2 == 0 { i } else { inst.tag })
        bs.push(if i % 2 == 0 { 1u8 } else { 2u8 })
        m[0][0] = if i % 2 == 0 { i } else { i + 1 }
        inst.heap.headers[0] = if i % 2 == 0 { i } else { i + 2 }
        inst.heap.bs[0] = if i % 2 == 0 { 1u8 } else { 2u8 }
        i += 1
    }
    assert mem.cow_count() - c0 == 0
    assert xs.len() == 50 && inst.heap.headers.len() == 26 && bs.len() == 33
    assert m[0][0] == 24 && inst.heap.headers[0] == 24 && inst.heap.bs.get(0).as!(Int) == 1
}

@test
fn test_gap_b_aliased_nested_rmw_safety() {
    var m List[List[Int]] = []
    m.push([10])
    let m_alias = m
    m[0][0] = if true { 99 } else { 1 }
    assert m_alias[0][0] == 10 && m[0][0] == 99

    var inst = Inst { heap = GcHeap { headers = [20], bs = Bytes.filled(4, 3u8), count = 0 }, tag = 1 }
    let inst_alias = inst
    inst.heap.headers[0] = if false { 1 } else { 77 }
    inst.heap.bs[0] = if true { 9u8 } else { 1u8 }
    assert inst_alias.heap.headers[0] == 20 && inst_alias.heap.bs.get(0).as!(Int) == 3
    assert inst.heap.headers[0] == 77 && inst.heap.bs.get(0).as!(Int) == 9
}

@mem.no_cow
fn gap_c_nested_loop(n Int) Int {
    let c0 = mem.cow_count()
    var inst = Inst { heap = GcHeap { headers = [], bs = Bytes.filled(4, 0u8), count = 0 }, tag = 1 }
    var i = 0
    while i < n {
        var h = mem.take(inst.heap.headers, [])
        h.push(i)
        inst.heap.headers = h
        inst.heap.count += 1
        i += 1
    }
    var deep = Deep { inst = Inst { heap = GcHeap { headers = [], bs = Bytes.filled(4, 0u8), count = 0 }, tag = 2 } }
    var j = 0
    while j < n {
        var dh = mem.take(deep.inst.heap.headers, [])
        dh.push(j * 2)
        deep.inst.heap.headers = dh
        deep.inst.heap.count += 1
        j += 1
    }
    assert mem.cow_count() - c0 == 0
    inst.heap.headers.len() + inst.heap.count + deep.inst.heap.headers.len() + deep.inst.heap.count
}

@test
fn test_gap_c_unique_nested_record_zero_cow() {
    assert gap_c_nested_loop(30) == 120
}

@test
fn test_gap_c_aliased_nested_record_safety() {
    var inst = Inst { heap = GcHeap { headers = [1, 2], bs = Bytes.filled(4, 0u8), count = 10 }, tag = 1 }
    let inst2 = inst
    inst.heap.headers = [99]
    inst.heap.count += 5
    assert inst2.heap.headers.len() == 2 && inst2.heap.headers[0] == 1 && inst2.heap.count == 10
    assert inst.heap.headers.len() == 1 && inst.heap.headers[0] == 99 && inst.heap.count == 15

    let saved_heap = inst.heap
    inst.heap.headers = [88, 89]
    assert saved_heap.headers.len() == 1 && saved_heap.headers[0] == 99
    assert inst.heap.headers.len() == 2 && inst.heap.headers[0] == 88

    let inst3 = inst
    let taken = mem.take(inst.heap.headers, [])
    assert inst3.heap.headers.len() == 2 && taken.len() == 2 && inst.heap.headers.len() == 0

    var deep = Deep { inst = Inst { heap = GcHeap { headers = [5], bs = Bytes.filled(2, 0u8), count = 1 }, tag = 2 } }
    let deep2 = deep
    deep.inst.heap.headers = [50]
    assert deep2.inst.heap.headers[0] == 5 && deep.inst.heap.headers[0] == 50
    let saved_inst = deep.inst
    deep.inst.heap.headers = [60]
    assert saved_inst.heap.headers[0] == 50 && deep.inst.heap.headers[0] == 60
    let saved_dheap = deep.inst.heap
    deep.inst.heap.headers = [70]
    assert saved_dheap.headers[0] == 60 && deep.inst.heap.headers[0] == 70
}
"#;
    fs::write(&test_path, src).expect("write test file");

    // 1. Run `taut test` (with built-in Perceus live==0 check on every @test) across kova, aot, jit!
    for (backend, opt) in [
        ("kova", Some("O0")),
        ("kova", Some("O2")),
        ("aot", Some("O0")),
        ("aot", Some("O2")),
        ("jit", None),
    ] {
        if backend == "kova" && !taut_kova::is_kova_available() {
            continue;
        }
        let mut cmd = Command::new(taut_bin());
        cmd.args(["test", "--backend", backend]);
        if let Some(o) = opt {
            cmd.args(["--opt", o]);
        }
        let out = cmd
            .arg(&test_path)
            .output()
            .unwrap_or_else(|e| panic!("failed to run taut test --backend {backend}: {e}"));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "`taut test --backend {backend} --opt {opt:?}` failed:\nstdout={stdout}\nstderr={stderr}"
        );
        assert!(
            stdout.contains("6 passed; 0 failed") && stdout.matches("live=0").count() == 6,
            "`taut test --backend {backend} --opt {opt:?}` unexpected summary or leak:\nstdout={stdout}\nstderr={stderr}"
        );
    }

    // 2. Also build & run via Kova at BOTH -O0 and -O2, and verify emitted KIR contains
    //    `tmo_uniq` (Gap A) and `mo_uniq` (Gap C).
    if taut_kova::is_kova_available() {
        let kir_src_path = dir.join("kir_check.taut");
        let kir_body = src.replace("@test\n", "");
        let kir_src = format!(
            "{kir_body}\npub fn main() Int {{\n    test_gap_a_unique_let_tuple_zero_cow()\n    test_gap_a_aliased_and_runtime_shared_tuple_safety()\n    test_gap_b_cfg_arg_push_and_nested_rmw_zero_cow()\n    test_gap_b_aliased_nested_rmw_safety()\n    test_gap_c_unique_nested_record_zero_cow()\n    test_gap_c_aliased_nested_record_safety()\n    0\n}}\n"
        );
        fs::write(&kir_src_path, kir_src).expect("write kir check source");
        for opt in ["O0", "O2"] {
            let bin = dir.join(format!("kova_{opt}"));
            let kir_path = dir.join(format!("kova_{opt}.kir"));
            let build = Command::new(taut_bin())
                .args(["build", "--backend", "kova", "--opt", opt, "--emit-kir"])
                .arg(&kir_path)
                .arg("-o")
                .arg(&bin)
                .arg(&kir_src_path)
                .output()
                .unwrap_or_else(|e| panic!("kova build -{opt} failed: {e}"));
            assert!(
                build.status.success(),
                "kova build -{opt} failed:\nstdout={}\nstderr={}",
                String::from_utf8_lossy(&build.stdout),
                String::from_utf8_lossy(&build.stderr)
            );
            if opt == "O2" {
                let kir = fs::read_to_string(&kir_path).expect("read emitted KIR");
                assert!(
                    kir.contains("tmo_uniq_"),
                    "expected Gap A `tmo_uniq_` move-out in Kova KIR"
                );
                assert!(
                    kir.contains("mo_uniq_"),
                    "expected Gap C `mo_uniq_` move-out in Kova KIR"
                );
            }
            let run = Command::new(&bin)
                .env("TAUT_CHECK_LEAKS", "1")
                .output()
                .unwrap_or_else(|e| panic!("run kova -{opt} binary failed: {e}"));
            let stdout = String::from_utf8_lossy(&run.stdout);
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert!(
                run.status.success() && stdout.contains("main() => 0"),
                "kova -{opt} binary failed:\nstdout={stdout}\nstderr={stderr}"
            );
            assert!(
                !stderr.contains("LEAK") && !stdout.contains("LEAK"),
                "kova -{opt} reported Perceus leak:\nstdout={stdout}\nstderr={stderr}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
