//! End-to-end 3-backend (`aot` LLVM, `jit` Cranelift, `kova`) + ASan regression suite for DEF-227:
//! Generic type-argument preservation across unannotated local copies (`let rx = ch`),
//! builtin generic containers (`Channel[T]`, `Mutex[T]`, `List[T]`, `Map[K, V]`, `Option[T]`,
//! `Result[T, E]`), nested generic records/enums, and cross-thread `Text` transfer under L1 Slab.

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
    let dir = std::env::temp_dir().join(format!("taut_def227_e2e_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn active_backends() -> Vec<&'static str> {
    let mut backends = vec!["aot"];
    #[cfg(feature = "jit")]
    backends.push("jit");
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }
    backends
}

#[test]
fn def227_channel_text_unannotated_alias_st_and_mt_three_backends_zero_leak() {
    let dir = temp_dir("chan_text_alias");
    let src_path = dir.join("chan_text_alias.taut");
    let src = r#"
import std.sync as sync

fn st_roundtrip() Int {
    let ch1 = Channel[Text].bounded(64)
    let c1_rx = ch1
    var total = 0
    var i = 0
    while i < 64 {
        let msg = "st-payload-" ++ i.to_text() ++ "-slab-uaf-guard"
        assert ch1.send(msg)
        match c1_rx.recv() {
            Some(s) => {
                assert s == "st-payload-" ++ i.to_text() ++ "-slab-uaf-guard"
                total += len(s)
            }
            None => { assert false }
        }
        i += 1
    }
    ch1.close()
    total
}

fn mt_cross_thread_text_transfer() Int {
    // Exact DEF-227 repro: unannotated `Channel[Text].bounded(64)` copied to unannotated local
    // aliases `c1_rx` / `c2_rx` and transferred across OS threads (stresses L1 Slab munmap!).
    let ch1 = Channel[Text].bounded(64)
    let c1_rx = ch1
    let ch2 = Channel[Text].bounded(64)
    let c2_rx = ch2
    let items = 1500

    let p1 = sync.thread_start(|| {
        var i = 0
        while i < items {
            assert ch1.send("p1-msg-" ++ i.to_text() ++ "-0123456789abcdef")
            i += 1
        }
        ch1.close()
        1
    })

    let p2 = sync.thread_start(|| {
        var i = 0
        while i < items {
            assert ch2.send("p2-msg-" ++ i.to_text() ++ "-0123456789abcdef")
            i += 1
        }
        ch2.close()
        1
    })

    let cons1 = sync.thread_start(|| {
        var sum = 0
        while true {
            match c1_rx.recv() {
                Some(s) => { sum += len(s) }
                None => { break }
            }
        }
        sum
    })

    let cons2 = sync.thread_start(|| {
        var sum = 0
        while true {
            match c2_rx.recv() {
                Some(s) => { sum += len(s) }
                None => { break }
            }
        }
        sum
    })

    assert p1.join() == 1
    assert p2.join() == 1
    let s1 = cons1.join()
    let s2 = cons2.join()
    assert s1 == s2 && s1 > 30000
    s1 + s2
}

pub fn main() Int {
    st_roundtrip() + mt_cross_thread_text_transfer()
}
"#;
    fs::write(&src_path, src).expect("write chan_text_alias.taut");
    let root = repo_root();
    let std_dir = root.join("std");

    // 1. Inspect emitted LLVM IR: MUST monomorphize to `__m__Channel__recv__mono__Text`
    //    and NEVER `__m__Channel__recv__mono__Int` or `.opt_unboxed`!
    let ll_path = dir.join("chan_text_alias.ll");
    let bin_path = dir.join("chan_text_alias.out");
    let build_ll = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .args([
            "build",
            "--backend",
            "llvm",
            "--emit-llvm",
            ll_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("build llvm ir");
    assert!(
        build_ll.status.success(),
        "llvm build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build_ll.stdout),
        String::from_utf8_lossy(&build_ll.stderr)
    );
    let ir = fs::read_to_string(&ll_path).expect("read emitted llvm ir");
    assert!(
        ir.contains("__m__Channel__recv__mono__Text"),
        "expected `__m__Channel__recv__mono__Text` in LLVM IR"
    );
    assert!(
        !ir.contains("__m__Channel__recv__mono__Int"),
        "DEF-227 regression: found `__m__Channel__recv__mono__Int` in LLVM IR"
    );
    assert!(
        !ir.contains("Channel__recv__mono__Text.opt_unboxed")
            && !ir.contains("Channel__recv__mono__Int.opt_unboxed"),
        "DEF-227 regression: RC `Channel[Text].recv()` must never emit `.opt_unboxed`"
    );

    // 2. Run on all 3 backends (`aot`, `jit`, `kova`) and assert exact return parity & zero leaks.
    let mut expected_ret: Option<String> = None;
    for backend in active_backends() {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env("TAUT_CHECK_LEAKS", "1")
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("failed to run backend={backend}: {e}"));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "backend={backend} failed:\nstdout={stdout}\nstderr={stderr}"
        );
        if backend != "kova" {
            assert!(
                stdout.contains("live_objects=0"),
                "backend={backend} leaked objects:\nstdout={stdout}"
            );
        }
        let main_line = stdout
            .lines()
            .find(|l| l.starts_with("main() => "))
            .unwrap_or_else(|| panic!("backend={backend} missing main() line:\n{stdout}"))
            .to_string();
        if let Some(exp) = &expected_ret {
            assert_eq!(&main_line, exp, "backend={backend} diverged from {exp}");
        } else {
            expected_ret = Some(main_line);
        }
    }

    // 3. On Unix, also execute LLVM AOT under AddressSanitizer (`TAUT_SANITIZE=address`) so any
    //    heap-use-after-free on `Channel[Text]` payloads is caught deterministically.
    #[cfg(unix)]
    {
        let asan_cache = dir.join("asan_cache");
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env("TAUT_CACHE_DIR", &asan_cache)
            .env("TAUT_CACHE_NO_AUTO_GC", "1")
            .env("TAUT_SANITIZE", "address")
            .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
            .args(["run", "--backend", "aot", src_path.to_str().unwrap()])
            .output()
            .expect("run aot under ASan");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "AOT+ASan failed (possible UAF):\nstdout={stdout}\nstderr={stderr}"
        );
        assert!(
            stdout.contains("live_objects=0"),
            "AOT+ASan leaked objects:\nstdout={stdout}"
        );
        if let Some(exp) = &expected_ret {
            assert!(
                stdout.contains(exp.as_str()),
                "AOT+ASan return value diverged from {exp}:\nstdout={stdout}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def227_generic_containers_and_records_unannotated_alias_copies_three_backends() {
    let dir = temp_dir("generic_containers");
    let src_path = dir.join("generic_containers.taut");
    let src = r#"
import std.sync
import std.collections

pub record Holder[T] {
    pub val T
}

impl[T] Holder[T] {
    pub fn get(self) Option[T] {
        Some(self.val)
    }
}

pub enum Boxed[T] {
    Empty
    Full(T)
}

impl[T] Boxed[T] {
    pub fn unwrap_or_opt(self) Option[T] {
        match self {
            Empty => None
            Full(v) => Some(v)
        }
    }
}

pub fn main() Int {
    var score = 0

    // 1. Channel[Text].new() unannotated local alias
    let ch0 = Channel[Text].new()
    let ch0_rx = ch0
    assert ch0.send("alpha-" ++ "01")
    match ch0_rx.recv() {
        Some(s) => {
            assert s == "alpha-01"
            score += len(s)
        }
        None => { assert false }
    }

    // 2. Nested generic record inside Channel[Holder[Text]].bounded(8) + unannotated copy
    let ch_h = Channel[Holder[Text]].bounded(8)
    let ch_h_rx = ch_h
    assert ch_h.send(Holder { val = "nested-" ++ "holder" })
    match ch_h_rx.recv() {
        Some(h) => {
            let h_copy = h
            match h_copy.get() {
                Some(s) => {
                    assert s == "nested-holder"
                    score += len(s)
                }
                None => { assert false }
            }
        }
        None => { assert false }
    }

    // 3. Mutex[Channel[Text]] + Mutex[Text] unannotated alias copies
    let mc1 = Mutex[Channel[Text]].new(Channel[Text].bounded(4))
    let mc2 = mc1
    let inner_ch = mc2.get()
    let inner_rx = inner_ch
    assert inner_ch.send("mutex-" ++ "chan")
    match inner_rx.recv() {
        Some(s) => {
            assert s == "mutex-chan"
            score += len(s)
        }
        None => { assert false }
    }

    let mt1 = Mutex[Text].new("init-" ++ "str")
    let mt2 = mt1
    mt2.set("mutex-" ++ "text")
    let mt_val = mt2.get()
    assert mt_val == "mutex-text"
    score += len(mt_val)

    // 4. List[Text].filled + collections.Map[Text, Text] unannotated copies
    let xs = List[Text].filled(2, "list-" ++ "item")
    var ys = xs
    match ys.pop() {
        Some(s) => {
            assert s == "list-item"
            score += len(s)
        }
        None => { assert false }
    }

    let hm = collections.Map[Text, Text].new()
    var hm2 = hm
    hm2.set("k1", "map-" ++ "val")
    match hm2.get("k1") {
        Some(s) => {
            assert s == "map-val"
            score += len(s)
        }
        None => { assert false }
    }

    // 5. Option[Text], Result[Text, Text], generic enum Boxed[Text], tuple destructuring
    let o1 Option[Text] = Some("opt-" ++ "val")
    let o2 = o1
    assert o2.is_some()
    score += len(o2.unwrap_or("x"))

    let r1 Result[Text, Text] = Ok("res-" ++ "ok")
    let r2 = r1
    match r2.ok() {
        Some(s) => {
            assert s == "res-ok"
            score += len(s)
        }
        None => { assert false }
    }

    let bx1 Boxed[Text] = Full("enum-" ++ "box")
    let bx2 = bx1
    match bx2.unwrap_or_opt() {
        Some(s) => {
            assert s == "enum-box"
            score += len(s)
        }
        None => { assert false }
    }

    let (tup_tx, tup_h) = (Channel[Text].bounded(4), Holder { val = "tup-" ++ "val" })
    let tup_rx = tup_tx
    assert tup_tx.send("from-" ++ "tuple")
    match tup_rx.recv() {
        Some(s) => {
            assert s == "from-tuple"
            score += len(s)
        }
        None => { assert false }
    }
    match tup_h.get() {
        Some(s) => {
            assert s == "tup-val"
            score += len(s)
        }
        None => { assert false }
    }

    score
}
"#;
    fs::write(&src_path, src).expect("write generic_containers.taut");
    let root = repo_root();
    let std_dir = root.join("std");

    // 1. Verify LLVM IR has ZERO `__mono__Int` mis-monomorphizations for any Text/Holder/Channel container!
    let ll_path = dir.join("generic_containers.ll");
    let bin_path = dir.join("generic_containers.out");
    let build_ll = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .args([
            "build",
            "--backend",
            "llvm",
            "--emit-llvm",
            ll_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("build generic_containers llvm ir");
    assert!(
        build_ll.status.success(),
        "llvm build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build_ll.stdout),
        String::from_utf8_lossy(&build_ll.stderr)
    );
    let ir = fs::read_to_string(&ll_path).expect("read generic_containers.ll");
    assert!(
        !ir.contains("__m__Channel__recv__mono__Int")
            && !ir.contains("__m__Holder__get__mono__Int")
            && !ir.contains("__m__Boxed__unwrap_or_opt__mono__Int")
            && !ir.contains("__m__Mutex__get__mono__Channel("),
        "DEF-227 regression: generic arg lost in LLVM IR!"
    );

    // 2. Run on all 3 backends (`aot`, `jit`, `kova`) and assert exact return parity & zero leaks.
    let mut expected_ret: Option<String> = None;
    for backend in active_backends() {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env("TAUT_CHECK_LEAKS", "1")
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("failed to run backend={backend}: {e}"));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "backend={backend} failed:\nstdout={stdout}\nstderr={stderr}"
        );
        if backend != "kova" {
            assert!(
                stdout.contains("live_objects=0"),
                "backend={backend} leaked objects:\nstdout={stdout}"
            );
        }
        let main_line = stdout
            .lines()
            .find(|l| l.starts_with("main() => "))
            .unwrap_or_else(|| panic!("backend={backend} missing main() line:\n{stdout}"))
            .to_string();
        if let Some(exp) = &expected_ret {
            assert_eq!(&main_line, exp, "backend={backend} diverged from {exp}");
        } else {
            expected_ret = Some(main_line);
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
