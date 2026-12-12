//! Wave 9 Kova Backend Build & Runtime Peak-RSS End-to-End + ASan/UBSan Regression Suite:
//! 1. Tracked-borrow early release (`after_inst` + `at_block_entry`) on boxed `List[Rec]` with
//!    subsequent in-place `xs[i].field = ...` mutation, multi-borrow `k=2`, and MVS CoW isolation.
//! 2. Read-only local alias (`compute_ro_local_aliases`: argument-spill temp before `inout` arg
//!    for a `param_is_non_escaping_ro` call) keeping the source record unpoisoned (`hdr == 1`).
//! 3. `shell_non_escaping_ro` callee retaining a COW sub-field while freeing parent shell,
//!    self-mutating local record returning a sub-field (`decode_const_expr` pattern), and
//!    multi-branch `FieldStore` overwrite reclamation with exact CFG liveness.
//! 4. Same-slot RMW `StoreIndex` + promoted push loop with tracked-borrow `List[BoxedRec]`, plus
//!    stack-allocated `flat_load_slots` (`hdr == 5`) stored into locals / mutated via `FieldStore`
//!    without ever freeing a stack pointer (all verified under ASan+UBSan!).
//! 5. Multi-package `taut test --backend kova` split compilation & `.o` caching.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_kova_w9_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn build_and_run_normal_and_asan(
    dir: &Path,
    name: &str,
    src: &str,
    expected_stdout: &str,
    max_rss_bytes: Option<u64>,
) -> String {
    let src_path = dir.join(format!("{name}.taut"));
    let kir_path = dir.join(format!("{name}.kir"));
    let bin_path = dir.join(format!("{name}_bin"));
    let san_bin = dir.join(format!("{name}_san"));
    fs::write(&src_path, src).expect("write taut source");

    let build = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "kova",
            "--opt",
            "O3",
            "--dump-kir",
            kir_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .output()
        .expect("invoke taut build kova");
    assert!(
        build.status.success(),
        "kova -O3 build failed for {name}:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    #[cfg(target_os = "macos")]
    {
        let out = Command::new("/usr/bin/time")
            .args(["-l", bin_path.to_str().unwrap()])
            .output()
            .expect("run /usr/bin/time -l");
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        let stderr = String::from_utf8_lossy(&out.stderr).to_string();
        assert!(
            out.status.success(),
            "{name} binary failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert_eq!(stdout.trim(), expected_stdout, "{name} stdout mismatch");
        if let Some(limit) = max_rss_bytes {
            let rss = stderr
                .lines()
                .find(|l| l.contains("maximum resident set size"))
                .and_then(|l| l.split_whitespace().next())
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(0);
            assert!(
                rss > 0 && rss <= limit,
                "{name} RSS exceeded bound: got {} MiB (limit {} MiB)",
                rss as f64 / (1024.0 * 1024.0),
                limit as f64 / (1024.0 * 1024.0)
            );
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = max_rss_bytes;
        let out = Command::new(&bin_path).output().expect("run kova binary");
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        assert!(
            out.status.success(),
            "{name} binary failed:\nstdout:\n{stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(stdout.trim(), expected_stdout, "{name} stdout mismatch");
    }

    let san_build = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "kova",
            "--opt",
            "O2",
            src_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env("TAUT_SANITIZE", "address,undefined")
        .output()
        .expect("invoke taut build kova asan");
    assert!(
        san_build.status.success(),
        "kova ASan+UBSan build failed for {name}:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&san_build.stdout),
        String::from_utf8_lossy(&san_build.stderr)
    );
    let san_run = Command::new(&san_bin)
        .env("ASAN_OPTIONS", "detect_leaks=0")
        .output()
        .expect("run kova asan binary");
    assert!(
        san_run.status.success(),
        "{name} ASan+UBSan failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&san_run.stdout),
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        expected_stdout,
        "{name} ASan stdout mismatch"
    );

    fs::read_to_string(&kir_path).unwrap_or_default()
}

#[test]
fn kova_wave9_tracked_borrow_early_release_and_ro_local_alias_asan_and_rss() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("tb_early_and_ro_alias");
    let src = r#"
record Slot {
    tag Int
    reg Int
    val Int
    extra List[Int]
}

record Block {
    opcode Int
    arity Int
    end_reachable Bool
    patches List[Int]
}

record State {
    blocks List[Block]
    traps List[Int]
}

fn inspect_slot_and_record(s Slot, inout traps List[Int]) {
    if s.tag == 1 {
        traps.push(s.reg + s.val)
    }
}

fn step_control(inout st State, idx Int, mode Int) Int {
    // 1. Tracked borrow of boxed `List[Block]` element with short-circuit `&&`,
    //    followed immediately by in-place mutation of `st.blocks[idx]`.
    let tb = st.blocks[idx]
    let ok = tb.opcode != 3 && tb.arity == 0
    if ok {
        st.blocks[idx].end_reachable = true
        st.blocks[idx].patches.push(mode)
    }
    // 2. Second tracked borrow after mutation (verifies first borrow restored `hdr == 3`
    //    instead of stacking `k = 2` -> `poison_multi`).
    let tb2 = st.blocks[idx]
    let plen = tb2.patches.len()
    if plen > 0 {
        st.blocks[idx].arity = plen
    }
    // 3. RO local alias before `inout` arg (`addr` stays alive after call -> `val_live_local_copy`).
    let addr = Slot { tag = 1, reg = mode, val = idx, extra = [1, 2, 3, 4] }
    inspect_slot_and_record(addr, st.traps)
    addr.reg + addr.val + st.blocks[idx].arity
}

fn main() Int {
    var blks List[Block] = []
    var i = 0
    while i < 8 {
        blks.push(Block { opcode = 1, arity = 0, end_reachable = false, patches = [] })
        i = i + 1
    }
    // Snapshot BEFORE mutation to prove MVS CoW isolation still holds when shared!
    let snap = blks
    var st = State { blocks = blks, traps = [] }
    var total = 0
    var iter = 0
    while iter < 15000 {
        let idx = iter % 8
        total = total + step_control(st, idx, iter % 5)
        if st.blocks[idx].patches.len() > 16 {
            st.blocks[idx].patches = []
            st.blocks[idx].arity = 0
        }
        if st.traps.len() > 64 {
            st.traps = []
        }
        iter = iter + 1
    }
    // Snapshot MUST remain completely untouched (`end_reachable == false`, `patches.len() == 0`)!
    let snap_ok = if !snap[0].end_reachable && snap[0].patches.len() == 0 { 1 } else { 0 }
    let mut_ok = if st.blocks[0].end_reachable { 1 } else { 0 }
    if total > 0 { snap_ok * 10 + mut_ok } else { 0 }
}
"#;
    let kir = build_and_run_normal_and_asan(
        &dir,
        "tb_ro_alias",
        src,
        "main() => 11",
        Some(48 * 1024 * 1024),
    );
    assert!(
        kir.contains("tbrz_"),
        "expected early tracked-borrow release (`tbrz_`) in step_control KIR"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave9_shell_ro_self_mut_rec_cfg_field_store_and_flat_load_slots_asan() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("shell_ro_and_flat_slots");
    let src = r#"
record PodInstr {
    op Int
    a Int
    b Int
    c Int
}

record Frame {
    kind Int
    results List[Int]
}

record Holder {
    items List[PodInstr]
    stack List[Int]
}

record TempBody {
    code List[Int]
    locals List[Int]
    flag Bool
}

// `shell_non_escaping_ro` callee: extracts & retains COW sub-field `f.results` without escaping `f` shell.
fn push_frame_results(f Frame, inout out List[Int]) {
    var i = 0
    while i < f.results.len() {
        out.push(f.results[i])
        i = i + 1
    }
}

// Self-mutating local record returning an `rc_inc`'d sub-field (`decode_const_expr` pattern).
fn build_and_extract_code(seed Int) List[Int] {
    var b = TempBody { code = [], locals = [10, 20, 30, 40], flag = false }
    b.code.push(seed)
    b.code.push(seed + 1)
    b.flag = true
    b.code
}

// Multi-branch `FieldStore` overwriting `h.stack` + stack-allocated `flat_load_slots` (`hdr = 5`)
// stored into a local and mutated via `FieldStore` (MUST NEVER `free(stack_ptr)`!).
fn step_holder(inout h Holder, mode Int, idx Int) Int {
    var inst = h.items[idx]
    if mode == 0 {
        inst.a = inst.a + 1
        h.stack = [inst.op, inst.a, inst.b]
        return inst.a
    }
    let cur = h.stack
    let n = cur.len()
    inst.op + inst.b + n
}

// Promoted push loop pushing tracked-borrow boxed records (`Bug #A` regression!).
record BoxedItem {
    id Int
    tags List[Int]
}

fn clone_into_locals(src List[BoxedItem]) Int {
    var dst List[BoxedItem] = []
    var i = 0
    while i < src.len() {
        let item = src[i]
        dst.push(item)
        i = i + 1
    }
    var sum = 0
    var j = 0
    while j < dst.len() {
        sum = sum + dst[j].id + dst[j].tags.len()
        j = j + 1
    }
    sum
}

fn main() Int {
    var h = Holder {
        items = [
            PodInstr { op = 1, a = 2, b = 3, c = 4 },
            PodInstr { op = 5, a = 6, b = 7, c = 8 }
        ],
        stack = [1, 2]
    }
    var acc = 0
    var i = 0
    while i < 20000 {
        let f = Frame { kind = 1, results = [i, i + 1, i + 2, i + 3] }
        var out List[Int] = []
        push_frame_results(f, out)
        let code = build_and_extract_code(i)
        let s = step_holder(h, i % 2, i % 2)
        acc = acc + out.len() + code.len() + s
        i = i + 1
    }
    let boxed = [
        BoxedItem { id = 7, tags = [1, 2] },
        BoxedItem { id = 11, tags = [3, 4, 5] }
    ]
    var k = 0
    var bsum = 0
    while k < 200 {
        bsum = bsum + clone_into_locals(boxed)
        k = k + 1
    }
    // Verify `boxed` was NEVER corrupted after `clone_into_locals` dropped `dst`!
    if boxed[0].id == 7 && boxed[1].tags.len() == 3 && acc > 0 && bsum == 200 * 23 {
        1
    } else {
        0
    }
}
"#;
    let _ = build_and_run_normal_and_asan(
        &dir,
        "shell_flat_slots",
        src,
        "main() => 1",
        Some(48 * 1024 * 1024),
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave9_multi_package_test_harness_split_and_cache() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("multipkg_test_split");
    let cache_dir = dir.join("cache");
    let pkg_a = dir.join("pkga");
    let pkg_b = dir.join("pkgb");
    fs::create_dir_all(&pkg_a).expect("mkdir pkga");
    fs::create_dir_all(&pkg_b).expect("mkdir pkgb");

    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"w9test\"\nversion = \"0.1.0\"\n",
    )
    .expect("write taut.toml");
    fs::write(
        pkg_a.join("lib.taut"),
        "pub fn double_sum(xs List[Int]) Int {\n    var s = 0\n    var i = 0\n    while i < xs.len() {\n        s = s + xs[i] * 2\n        i = i + 1\n    }\n    s\n}\n",
    )
    .expect("write pkga/lib.taut");
    fs::write(
        pkg_b.join("lib.taut"),
        "import pkga\n\npub fn check_double(n Int) Int {\n    pkga.double_sum([n, n + 1, n + 2])\n}\n",
    )
    .expect("write pkgb/lib.taut");
    fs::write(
        pkg_b.join("split_test.taut"),
        "import pkga\n\n@test\nfn test_multi_pkg_kova_split_harness() {\n    assert check_double(3) == 24\n    assert pkga.double_sum([10, 20]) == 60\n}\n",
    )
    .expect("write pkgb/split_test.taut");

    // Cold run populates `kova_pkg_v1/` split `.o` cache; second run reuses it.
    for pass in ["cold", "warm"] {
        let out = Command::new(taut_bin())
            .current_dir(&dir)
            .args(["test", "-r", "--backend", "kova", "."])
            .env("TAUT_CACHE_DIR", &cache_dir)
            .output()
            .expect("run taut test -r --backend kova");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "multi-pkg kova test ({pass}) failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("1 passed; 0 failed"),
            "unexpected test summary ({pass}):\n{stdout}"
        );
    }

    let pkg_cache_sub = cache_dir.join("build").join("kova_pkg_v1");
    let cached_objs = fs::read_dir(&pkg_cache_sub)
        .map(|rd| {
            rd.flatten()
                .filter(|e| e.path().extension().is_some_and(|x| x == "o" || x == "obj"))
                .count()
        })
        .unwrap_or(0);
    assert!(
        cached_objs >= 2,
        "expected >= 2 per-package cached split objects in {}, found {}",
        pkg_cache_sub.display(),
        cached_objs
    );

    let _ = fs::remove_dir_all(&dir);
}
