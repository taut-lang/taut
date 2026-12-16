//! Wave 5 MVS Ergonomics End-to-End Parity Suite (D-49):
//! Exercises across Cranelift JIT (`--backend=jit`), LLVM AOT (`--backend=aot`),
//! and Kova AOT (`--backend=kova`, when `kova` / `libkova` is available):
//! 1. Hylo-style zero-CoW nested `inout` path projection (`inst.memories[0].data.write_u32_le(...)`,
//!    `bump(inst.memories[0].data)`, `mem.take(...)`, `mem.swap(pair.left, pair.right)`) with
//!    `mem.cow_count() == 0` inside `@mem.no_cow`, plus shared-root MVS CoW isolation.
//! 2. Compile-time negative controls: `E0820` Law of Exclusivity, `E0203` immutable root,
//!    `E0704` static `@mem.no_cow` aliased/borrowed CoW, `E0821` unconsumed `linear record ScratchArena`.
//! 3. Runtime observability & guards: `TAUT_TRACE_COW=1` stderr logging and `@mem.no_cow` dynamic trap.
//! 4. `std.mem.ScratchArena` O(1) bump-reset linear arena (`live=0`).
//! 5. `std.sync.Frozen[T]` zero-contention immortal DAG freeze across 4 threads + CoW mutation isolation.
//! 6. 150,000-node deep recursive linked-list iterative drop (`live=0`, O(1) stack).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_wave5_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn kova_available() -> bool {
    Command::new("kova")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
        || std::env::var("HOME")
            .ok()
            .is_some_and(|h| PathBuf::from(h).join(".local/lib/libkova.a").exists())
}

#[test]
fn wave5_nested_inout_zero_cow_arena_frozen_and_deep_drop_across_backends() {
    let dir = fresh_tmp_dir("e2e_all");
    let cache = dir.join("cache");
    let src = dir.join("app.taut");
    fs::write(
        &src,
        r#"
import std.collections
import std.mem
import std.sync

record Mem {
    data Bytes
}

record Inst {
    memories List[Mem]
}

record Pair {
    left List[Int]
    right List[Int]
}

record Cfg {
    name Text
    weights List[Int]
}

enum DeepNode {
    Nil
    Cons(Int, DeepNode)
}

fn bump_first(inout b Bytes) {
    b.write_u32_le(0, 0x11223344u32)
}

@mem.no_cow
fn run_nested_zero_cow(inout inst Inst, inout p Pair) Int {
    mem.reset_cow_count()
    inst.memories[0].data.write_u32_le(4, 0x55667788u32)
    bump_first(inst.memories[0].data)
    let taken = mem.take(inst.memories[0].data, Bytes.new(0))
    let w0 = taken.read_u32_le(0).as!(Int)
    let w1 = taken.read_u32_le(4).as!(Int)
    inst.memories[0].data = taken
    mem.swap(p.left, p.right)
    let cows = mem.cow_count()
    assert(cows == 0)
    w0 + w1 + p.left[0] + p.right[0]
}

fn run_shared_cow_isolation() Int {
    let orig = Pair { left = [10, 20], right = [30, 40] }
    var copy = orig
    mem.swap(copy.left, copy.right)
    assert(orig.left[0] == 10 && orig.right[0] == 30)
    assert(copy.left[0] == 30 && copy.right[0] == 10)
    copy.left[0] + orig.left[0]
}

fn run_scratch_arena() Int {
    var arena = mem.ScratchArena.with_capacity(64)
    var total = 0
    var round = 0
    while round < 4 {
        arena.reset()
        let s = arena.alloc_zeroed(16)
        arena.write_u32_le(s.off, 100 + round)
        arena.write_u64_le(s.off + 8, 1000 + round)
        total += arena.read_u32_le(s.off) + arena.read_u64_le(s.off + 8)
        round += 1
    }
    arena.release()
    total
}

fn run_frozen_multithread() Int {
    let frozen = sync.Frozen.new(Cfg { name = "prod", weights = [3, 5, 7, 11] })
    assert(frozen.is_immortal())
    var threads List[sync.Thread] = []
    var t = 0
    while t < 4 {
        let f = frozen
        threads.push(sync.thread_start(|| {
            var acc = 0
            var r = 0
            while r < 200 {
                let c = f.get()
                acc += c.weights[0] + c.weights[1] + c.weights[2] + c.weights[3]
                r += 1
            }
            acc
        }))
        t += 1
    }
    var sum = 0
    var i = 0
    while i < threads.len() {
        sum += threads[i].join()
        i += 1
    }
    var mut_cfg = frozen.get()
    mut_cfg.weights.push(99)
    assert(frozen.get().weights.len() == 4)
    assert(mut_cfg.weights.len() == 5)
    sum
}

fn run_deep_iterative_drop() Int {
    var cur = DeepNode.Nil
    var i = 0
    while i < 150000 {
        cur = DeepNode.Cons(i, cur)
        i += 1
    }
    let head_val = match cur {
        DeepNode.Cons(v, _) => v
        DeepNode.Nil => -1
    }
    head_val
}

pub fn main() Int {
    var inst = Inst { memories = [Mem { data = Bytes.zeroed(64) }] }
    var p = Pair { left = [1, 2], right = [3, 4] }
    let r1 = run_nested_zero_cow(inst, p)
    let r2 = run_shared_cow_isolation()
    let r3 = run_scratch_arena()
    let r4 = run_frozen_multithread()
    let r5 = run_deep_iterative_drop()
    print(f"r1={r1} r2={r2} r3={r3} r4={r4} r5={r5}")
    0
}
"#,
    )
    .unwrap();

    let expected = format!(
        "r1={} r2=40 r3=4412 r4=20800 r5=149999",
        0x11223344i64 + 0x55667788i64 + 3 + 1
    );

    // 1. Cranelift JIT & LLVM AOT via `taut run`
    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, src.to_str().unwrap()])
            .output()
            .expect("spawn taut run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "taut run --backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.contains(&expected),
            "backend={} expected `{}` in stdout, got:\n{}",
            backend,
            expected,
            stdout
        );
    }

    // 2. Kova AOT (`taut build --backend kova --opt O2` + execute binary)
    if kova_available() {
        let kova_bin = dir.join("app_kova");
        let b = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args([
                "build",
                "--backend",
                "kova",
                "--opt",
                "O2",
                src.to_str().unwrap(),
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("spawn taut build --backend kova");
        assert!(
            b.status.success(),
            "taut build --backend kova failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&b.stdout),
            String::from_utf8_lossy(&b.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("run kova binary");
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success() && stdout.contains(&expected),
            "kova binary failed or mismatched (status={:?}):\nstdout:\n{}\nstderr:\n{}",
            run.status,
            stdout,
            String::from_utf8_lossy(&run.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_negative_compile_checks_and_runtime_cow_observability() {
    let dir = fresh_tmp_dir("neg_and_trace");
    let cache = dir.join("cache");

    // 1. Static compile-fail controls (`E0820`, `E0203`, `E0704`, `E0821`)
    let cases = [
        (
            "excl_e0820.taut",
            "E0820",
            r#"
import std.mem
record P { a List[Int], b List[Int] }
pub fn main() Int {
    var p = P { a = [1], b = [2] }
    mem.swap(p.a, p.a)
    0
}
"#,
        ),
        (
            "immut_e0203.taut",
            "E0203",
            r#"
import std.mem
record P { a List[Int], b List[Int] }
pub fn main() Int {
    let p = P { a = [1], b = [2] }
    mem.swap(p.a, p.b)
    0
}
"#,
        ),
        (
            "nocow_e0704.taut",
            "E0704",
            r#"
import std.mem
@mem.no_cow
fn bad_alias(inout xs List[Int]) Int {
    let alias = xs
    xs.push(1)
    alias.len() + xs.len()
}
pub fn main() Int {
    var xs = [1, 2]
    bad_alias(xs)
}
"#,
        ),
        (
            "arena_leak_e0821.taut",
            "E0821",
            r#"
import std.mem
pub fn main() Int {
    var a = mem.ScratchArena.with_capacity(64)
    discard a.alloc(8)
    0
}
"#,
        ),
    ];

    for (fname, expected_code, code) in cases {
        let p = dir.join(fname);
        fs::write(&p, code).unwrap();
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("spawn taut check");
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            !out.status.success() && combined.contains(expected_code),
            "expected {} failure for {}, got status={:?}:\n{}",
            expected_code,
            fname,
            out.status,
            combined
        );
    }

    // 2. Runtime `TAUT_TRACE_COW=1` stderr trace + dynamic `@mem.no_cow` abort on AOT binary
    let trace_src = dir.join("trace_cow.taut");
    fs::write(
        &trace_src,
        r#"
import std.mem
fn trigger_cow(xs List[Int]) Int {
    var c = xs
    c.push(99)
    c.len() + xs.len()
}
pub fn main() Int {
    let base = [1, 2, 3, 4]
    let n = trigger_cow(base)
    print(f"n={n} cows={mem.cow_count()}")
    0
}
"#,
    )
    .unwrap();
    let trace_bin = dir.join("trace_cow_bin");
    let b = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args([
            "build",
            "--backend",
            "llvm",
            trace_src.to_str().unwrap(),
            "-o",
            trace_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build trace_cow");
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let r = Command::new(&trace_bin)
        .env("TAUT_TRACE_COW", "1")
        .output()
        .expect("run trace_cow");
    let trace_stderr = String::from_utf8_lossy(&r.stderr);
    assert!(
        r.status.success() && trace_stderr.contains("[taut:cow]"),
        "expected [taut:cow] trace on stderr, got status={:?}\nstdout={}\nstderr={}",
        r.status,
        String::from_utf8_lossy(&r.stdout),
        trace_stderr
    );

    let nocow_rt_src = dir.join("nocow_rt.taut");
    fs::write(
        &nocow_rt_src,
        r#"
import std.mem
@mem.no_cow
fn hot_push(inout xs List[Int]) {
    xs.push(42)
}
pub fn main() Int {
    let keep = [1, 2, 3]
    var shared = keep
    hot_push(shared)
    keep.len() + shared.len()
}
"#,
    )
    .unwrap();
    let nocow_bin = dir.join("nocow_rt_bin");
    let b2 = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args([
            "build",
            "--backend",
            "llvm",
            nocow_rt_src.to_str().unwrap(),
            "-o",
            nocow_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build nocow_rt");
    assert!(b2.status.success(), "{}", String::from_utf8_lossy(&b2.stderr));
    let r2 = Command::new(&nocow_bin).output().expect("run nocow_rt");
    let r2_stderr = String::from_utf8_lossy(&r2.stderr);
    assert!(
        !r2.status.success() && r2_stderr.contains("[taut:no_cow]"),
        "expected @mem.no_cow runtime abort with [taut:no_cow], got status={:?}\nstderr={}",
        r2.status,
        r2_stderr
    );

    let _ = fs::remove_dir_all(&dir);
}
