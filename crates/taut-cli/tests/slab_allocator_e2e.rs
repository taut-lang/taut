//! End-to-end L1 Per-Thread Size-Class Slab Allocator verification across Kova, LLVM AOT, and JIT:
//!   1. Single-threaded small/medium record/enum/list alloc+free churn (`live_objects=0`)
//!   2. 4-thread concurrent producer/consumer cross-thread alloc+remote-free + thread-exit abandonment (`live_objects=0`)
//!   3. Post-burst OS 64 KiB page reclamation (`taut_slab_os_pages_live_abi` drops after freeing burst)
//!   4. Formal verification + protocol model checking (`tests/formal/slab_allocator_model.taut`)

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
    let dir = std::env::temp_dir().join(format!("taut_slab_e2e_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn slab_single_thread_adt_and_list_churn_three_backends_zero_leak() {
    let dir = temp_dir("st_churn");
    let src_path = dir.join("st_churn.taut");
    let src = r#"
pub enum Node {
    Leaf(Int)
    Pair(Int, Int, Int)
    Quad(Int, Int, Int, Int, Int)
}

pub record SmallRec {
    a Int
    b Int
}

pub record MedRec {
    x0 Int
    x1 Int
    x2 Int
    x3 Int
    x4 Int
    x5 Int
    x6 Int
    x7 Int
}

fn make_node(i Int) Node {
    let k = i % 3
    if k == 0 { Leaf(i) }
    else if k == 1 { Pair(i, i + 1, i + 2) }
    else { Quad(i, i + 1, i + 2, i + 3, i + 4) }
}

fn score_node(n Node) Int {
    match n {
        Leaf(a) => a
        Pair(a, b, c) => a + b + c
        Quad(a, b, c, d, e) => a + b + c + d + e
    }
}

pub fn main() Int {
    var acc = 0
    var i = 0
    while i < 20000 {
        let s = SmallRec { a = i, b = i * 2 }
        let m = MedRec { x0 = s.a, x1 = s.b, x2 = 3, x3 = 4, x4 = 5, x5 = 6, x6 = 7, x7 = 8 }
        let n = make_node(i)
        acc = (acc + score_node(n) + m.x0 + m.x7) % 1000000007
        i += 1
    }
    // Also exercise List growth across slab (<= 2048B) -> L3 malloc (> 2048B) boundary!
    var xs List[Int] = []
    var j = 0
    while j < 1000 {
        xs.push(j * 3)
        j += 1
    }
    assert len(xs) == 1000 && xs[0] == 0 && xs[999] == 2997
    acc + xs[999]
}
"#;
    fs::write(&src_path, src).expect("write st_churn.taut");
    let root = repo_root();
    let std_dir = root.join("std");

    let mut backends = vec!["aot"];
    #[cfg(feature = "jit")]
    backends.push("jit");
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }

    let mut expected_ret: Option<String> = None;
    for backend in backends {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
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

#[test]
fn slab_four_thread_cross_thread_remote_free_and_abandonment_zero_leak() {
    let dir = temp_dir("mt_remote_free");
    let src_path = dir.join("mt_remote_free.taut");
    let src = r#"
import std.sync as sync

pub record Msg {
    id Int
    tag Int
    payload Text
}

pub fn main() Int {
    // 2 producer threads allocate Msg records + Text payloads & send across bounded channels;
    // 2 consumer threads receive & drop them (lock-free cross-thread remote free + abandonment!).
    let ch1 Channel[Msg] = Channel.bounded(64)
    let ch2 Channel[Msg] = Channel.bounded(64)
    let done = AtomicInt.new(0)
    let items_per_prod = 4000

    let p1 = sync.thread_start(|| {
        var i = 0
        while i < items_per_prod {
            let m = Msg { id = i, tag = 1, payload = "p1-payload-" ++ i.to_text() }
            assert ch1.send(m)
            i += 1
        }
        ch1.close()
        1
    })

    let p2 = sync.thread_start(|| {
        var i = 0
        while i < items_per_prod {
            let m = Msg { id = i, tag = 2, payload = "p2-payload-" ++ i.to_text() }
            assert ch2.send(m)
            i += 1
        }
        ch2.close()
        1
    })

    let cons1 = sync.thread_start(|| {
        var sum = 0
        while true {
            match ch1.recv() {
                Some(m) => { sum += len(m.payload) + m.tag }
                None => { break }
            }
        }
        discard done.fetch_add(1, sync.ORDER_SEQ_CST)
        sum
    })

    let cons2 = sync.thread_start(|| {
        var sum = 0
        while true {
            match ch2.recv() {
                Some(m) => { sum += len(m.payload) + m.tag }
                None => { break }
            }
        }
        discard done.fetch_add(1, sync.ORDER_SEQ_CST)
        sum
    })

    assert p1.join() == 1
    assert p2.join() == 1
    let s1 = cons1.join()
    let s2 = cons2.join()
    assert done.load(sync.ORDER_SEQ_CST) == 2
    assert s2 - s1 == items_per_prod && s1 > 50000
    s1 + s2
}
"#;
    fs::write(&src_path, src).expect("write mt_remote_free.taut");
    let root = repo_root();
    let std_dir = root.join("std");

    let mut backends = vec!["aot"];
    #[cfg(feature = "jit")]
    backends.push("jit");
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }

    let mut expected_ret: Option<String> = None;
    for backend in backends {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("failed to run MT backend={backend}: {e}"));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "MT backend={backend} failed:\nstdout={stdout}\nstderr={stderr}"
        );
        if backend != "kova" {
            assert!(
                stdout.contains("live_objects=0"),
                "MT backend={backend} leaked objects:\nstdout={stdout}"
            );
        }
        let main_line = stdout
            .lines()
            .find(|l| l.starts_with("main() => "))
            .unwrap_or_else(|| panic!("MT backend={backend} missing main() line:\n{stdout}"))
            .to_string();
        if let Some(exp) = &expected_ret {
            assert_eq!(&main_line, exp, "MT backend={backend} diverged from {exp}");
        } else {
            expected_ret = Some(main_line);
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slab_post_burst_os_page_reclamation_aot_and_kova() {
    let dir = temp_dir("os_reclaim");
    let src_path = dir.join("os_reclaim.taut");
    let src = r#"
extern "C" fn taut_slab_os_pages_live_abi() Int

pub enum HeapItem {
    Small(Int, Int)
    Med(Int, Int, Int, Int)
}

fn burst_and_measure_peak(n Int) Int {
    var xs List[HeapItem] = []
    var i = 0
    while i < n {
        if (i & 1) == 0 {
            xs.push(Small(i, i + 1))
        } else {
            xs.push(Med(i, i + 1, i + 2, i + 3))
        }
        i += 1
    }
    let peak = unsafe { taut_slab_os_pages_live_abi() }
    assert len(xs) == n
    peak
}

pub fn main() Int {
    let base = unsafe { taut_slab_os_pages_live_abi() }
    let peak = burst_and_measure_peak(100000)
    let post = unsafe { taut_slab_os_pages_live_abi() }
    // 100k heap-allocated ADT nodes (>= 32B..80B each -> >= 68..117 x 64 KiB pages) must be
    // allocated at peak and returned to the OS immediately after xs is dropped (leaving only
    // 1 sole active page per touched size class + 2 TLS empty + 4 global empty <= 16 pages)!
    assert peak >= base + 40
    assert post <= base + 16 && post * 3 < peak
    peak - post
}
"#;
    fs::write(&src_path, src).expect("write os_reclaim.taut");
    let root = repo_root();
    let std_dir = root.join("std");

    let mut backends = vec!["aot"];
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }

    for backend in backends {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("failed to run os_reclaim backend={backend}: {e}"));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "os_reclaim backend={backend} failed:\nstdout={stdout}\nstderr={stderr}"
        );
        if backend != "kova" {
            assert!(
                stdout.contains("live_objects=0"),
                "os_reclaim backend={backend} leaked objects:\nstdout={stdout}"
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slab_formal_model_check_and_modelcheck_cli_gate() {
    let root = repo_root();
    let model = root.join("tests/formal/slab_allocator_model.taut");
    let chk = Command::new(taut_bin())
        .current_dir(&root)
        .args(["check", model.to_str().unwrap()])
        .output()
        .expect("run taut check on slab_allocator_model.taut");
    let chk_out = String::from_utf8_lossy(&chk.stdout);
    let chk_err = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk.status.success() && chk_out.contains("PASS"),
        "taut check failed:\nstdout={chk_out}\nstderr={chk_err}"
    );

    let mc = Command::new(taut_bin())
        .current_dir(&root)
        .args(["modelcheck", model.to_str().unwrap()])
        .output()
        .expect("run taut modelcheck on slab_allocator_model.taut");
    let mc_out = String::from_utf8_lossy(&mc.stdout);
    let mc_err = String::from_utf8_lossy(&mc.stderr);
    assert!(
        mc.status.success() && mc_out.contains("ALL 4 PROTOCOL CHECKS PASSED"),
        "taut modelcheck failed:\nstdout={mc_out}\nstderr={mc_err}"
    );
}
