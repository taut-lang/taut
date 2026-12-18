//! Permanent 3-Backend E2E Regression Suite for `DEF-213` Bonus Follow-Up:
//! Moving `Match` Scrutinee Payload Extraction (Zero-CoW) across:
//!   - **Kova Native** (`-O0` and `-O3`, including Check 7 `@mem.no_cow` KIR gate + `emo_uniq_` check)
//!   - **LLVM AOT** (`-O0` and `-O3`, including `@taut_rc_take_slot` IR check + `TAUT_CHECK_LEAKS=1`)
//!   - **Cranelift JIT** (strict `live_objects == 0` and `cow_clones == 0`)
//!
//! Scenarios verified:
//!   1. Exact `DEF-213` / `wasmvm#10` pattern: `var inst = match mem.take(reg[0].inst, None) { Some(x) => x, None => ... }`
//!      mutated inside `@mem.no_cow` -> `mem.cow_count() == 0`, `live == 0`!
//!   2. Direct temporary `match make_opt() { Some(x) => x, None => ... }` + mutation -> `cow == 0`, `live == 0`.
//!   3. Dead owned local `var opt = Some(make_rec()); var inst = match opt { ... }` + mutation -> `cow == 0`, `live == 0`.
//!   4. Multi-payload enum `Pair(xs, ys)` extracting both fields (`cow == 0`, `live == 0`) AND
//!      extracting one field `Pair(xs, _)` (`cow == 0`, unextracted sibling dropped -> `live == 0`).
//!   5. Negative controls (soundness):
//!      - Shared scrutinee `RC >= 2` (`let opt2 = opt1; var x = match opt1 { ... }; x.push(99)`) ->
//!        `opt2` completely untouched, NO UAF, NO double-free, `live == 0`!
//!      - Live local scrutinee (`let opt = Some([1, 2]); var xs = match opt { ... }; xs.push(3); assert opt untouched`) -> `live == 0`!
//!      - Match guard failure fallthrough (`Some(xs) if len(xs) > 100 => xs, Some(ys) => ys`) ->
//!        second arm sees intact payload, `live == 0`!

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::time::{SystemTime, UNIX_EPOCH};

use taut_codegen::JitProgram;
use taut_kova::{
    KirEmitOptions, KovaBuildOptions, build_test_harness_with_kova, emit_kir_from_mir,
    is_kova_available, prepare_ssa_mir_and_meta_for_kova,
};
use taut_llvm::llvm_aot::{BuildOptions, compile_with_options};
use taut_pkg::{LoadMode, load_package};
use taut_verify::check_program;

static JIT_RT_LOCK: Mutex<()> = Mutex::new(());

fn temp_dir(tag: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "taut_def213_match_cow_{}_{}_{}",
        tag,
        std::process::id(),
        nonce
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn parse_kova_test_ok_metrics(stdout: &str) -> Vec<(usize, i64, i64, i64)> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("@@TAUT_TEST_OK ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() >= 4 {
                out.push((
                    parts[0].parse().unwrap_or(0),
                    parts[1].parse().unwrap_or(0),
                    parts[2].parse().unwrap_or(0),
                    parts[3].parse().unwrap_or(0),
                ));
            }
        }
    }
    out
}

fn verify_all_three_backends(
    tag: &str,
    src: &str,
    expected_main: i64,
    expect_zero_cow: bool,
    required_llvm_ir: &[&str],
    required_kova_kir: &[&str],
) {
    let dir = temp_dir(tag);
    let src_path = dir.join("main.taut");
    fs::write(&src_path, src).expect("write test source");

    let prog = load_package(&src_path, LoadMode::Production).expect("load package");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "[{tag}] verification failed: {:?}",
        rep.diagnostics
    );

    // 1. LLVM AOT at both -O0 and -O3 with TAUT_CHECK_LEAKS=1.
    for opt in ["O0", "O3"] {
        let bin = dir.join(format!("{tag}_llvm_{opt}"));
        let ir_path = dir.join(format!("{tag}_llvm_{opt}.ll"));
        let mut opts = BuildOptions {
            opt_level: opt.into(),
            emit_ll_path: Some(ir_path.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("[{tag}] LLVM AOT -{opt} compile failed: {e}"));

        if opt == "O0" && !required_llvm_ir.is_empty() {
            let ir = fs::read_to_string(&ir_path).expect("read emitted LLVM IR");
            for pat in required_llvm_ir {
                assert!(
                    ir.contains(pat),
                    "[{tag}] expected `{pat}` in emitted LLVM IR"
                );
            }
        }

        let run = Command::new(&bin)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .unwrap_or_else(|e| panic!("[{tag}] run LLVM AOT -{opt} failed: {e}"));
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        let want_ret = format!("main() => {expected_main}");
        assert!(
            run.status.success()
                && stdout.contains(&want_ret)
                && stdout.contains("live_objects=0"),
            "[{tag}] LLVM AOT -{opt} failed (want `{want_ret}` + `live_objects=0`):\nstdout={stdout}\nstderr={stderr}"
        );
        if expect_zero_cow {
            assert!(
                stdout.contains("cow_clones=0"),
                "[{tag}] LLVM AOT -{opt} expected cow_clones=0:\nstdout={stdout}\nstderr={stderr}"
            );
        }
    }

    // 2. Cranelift JIT with strict Perceus live_objects == 0 & cow_clones == 0 check.
    {
        let _guard = JIT_RT_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let jit = JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .unwrap_or_else(|e| panic!("[{tag}] JIT compile failed: {e}"));
        taut_rt::perceus::reset_stats();
        let ret = jit
            .call_0("main")
            .unwrap_or_else(|e| panic!("[{tag}] JIT run main() failed: {e}"));
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(ret, expected_main, "[{tag}] JIT return mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "[{tag}] JIT Perceus leak detected: live_objects={}",
            stats.live_objects
        );
        if expect_zero_cow {
            assert_eq!(
                stats.cow_clones, 0,
                "[{tag}] JIT unexpected CoW clones: cow_clones={}",
                stats.cow_clones
            );
        }
    }

    // 3. Kova KIR validation (always) + Kova native execution at -O0 and -O3 (when libkova available).
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None)
        .unwrap_or_else(|e| panic!("[{tag}] prepare_ssa_mir_and_meta_for_kova failed: {e}"));
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: format!("def213_{tag}"),
            checked_overflow: true,
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .unwrap_or_else(|e| panic!("[{tag}] Kova KIR emit/validate failed: {e}"))
    .kir_text;
    for pat in required_kova_kir {
        assert!(
            kir.contains(pat),
            "[{tag}] expected `{pat}` in emitted Kova KIR"
        );
    }

    if is_kova_available() {
        let exe_ext = if cfg!(windows) { ".exe" } else { "" };
        for opt in ["O0", "O3"] {
            let out_path = dir.join(format!("{tag}_kova_{opt}{exe_ext}"));
            let opts = KovaBuildOptions {
                module_name: format!("def213_h_{tag}_{opt}"),
                opt_level: opt.to_string(),
                checked_overflow: true,
                meta: Some(meta.clone()),
                ..KovaBuildOptions::default()
            };
            build_test_harness_with_kova(&mir, &out_path, &["run_test_entry".to_string()], &opts)
                .unwrap_or_else(|e| panic!("[{tag}] Kova build -{opt} failed: {e}"));
            let run = Command::new(&out_path)
                .output()
                .unwrap_or_else(|e| panic!("[{tag}] run Kova -{opt} failed: {e}"));
            let stdout = String::from_utf8_lossy(&run.stdout);
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert!(
                run.status.success(),
                "[{tag}] Kova -{opt} failed (status={:?}):\nstdout={stdout}\nstderr={stderr}",
                run.status
            );
            let metrics = parse_kova_test_ok_metrics(&stdout);
            assert_eq!(
                metrics.len(),
                1,
                "[{tag}] Kova -{opt} expected 1 @@TAUT_TEST_OK line:\nstdout={stdout}"
            );
            let (_, _, _, live) = metrics[0];
            assert_eq!(
                live, 0,
                "[{tag}] Kova -{opt} Perceus leak detected: live={live}\nstdout={stdout}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def213_moving_match_mem_take_and_direct_and_dead_local_zero_cow() {
    let src = r#"
import std.mem

record WasmInst {
    stack List[Int]
    pc Int
}

record RegSlot {
    inst Option[WasmInst]
    id Int
}

enum PairBox {
    Pair(List[Int], List[Int])
    Empty
}

fn make_opt_inst(seed Int) Option[WasmInst] {
    Option.Some(WasmInst { stack = [seed, seed + 1], pc = 0 })
}

fn make_pair_box(seed Int) PairBox {
    PairBox.Pair([seed, seed + 1], [seed + 10, seed + 20])
}

@mem.no_cow
fn step_mem_take_match(inout reg List[RegSlot], n Int) Int {
    var i = 0
    while i < n {
        var inst = match mem.take(reg[0].inst, Option.None) {
            Option.Some(x) => x,
            Option.None => WasmInst { stack = [], pc = -1 },
        }
        inst.stack.push(i)
        inst.pc += 1
        reg[0].inst = Option.Some(inst)
        i += 1
    }
    let final_inst = match mem.take(reg[0].inst, Option.None) {
        Option.Some(x) => x,
        Option.None => WasmInst { stack = [], pc = 0 },
    }
    let out = len(final_inst.stack) * 100 + final_inst.pc
    reg[0].inst = Option.Some(final_inst)
    out
}

@mem.no_cow
fn step_direct_and_dead_local_and_multi_payload() Int {
    // 1. Direct temporary `match make_opt_inst(...)`
    var a = match make_opt_inst(10) {
        Option.Some(x) => x,
        Option.None => WasmInst { stack = [], pc = 0 },
    }
    a.stack.push(99)
    a.pc += 3

    // 2. Dead owned local `var opt = Some(...); var b = match opt { ... }`
    let opt = Option.Some(WasmInst { stack = List.filled(3, 1), pc = 5 })
    var b = match opt {
        Option.Some(x) => x,
        Option.None => WasmInst { stack = [], pc = 0 },
    }
    b.stack.push(4)
    b.pc += 1

    // 3. Multi-payload enum extracting BOTH fields
    var sum_both = match make_pair_box(7) {
        PairBox.Pair(xs, ys) => {
            var lx = xs
            var ly = ys
            lx.push(100)
            ly.push(200)
            len(lx) + len(ly)
        },
        PairBox.Empty => 0,
    }

    // 4. Multi-payload enum extracting ONE field + wildcard `_` (unextracted sibling MUST drop!)
    var sum_one = match make_pair_box(9) {
        PairBox.Pair(xs, _) => {
            var lx = xs
            lx.push(300)
            len(lx)
        },
        PairBox.Empty => 0,
    }

    len(a.stack) + a.pc + len(b.stack) + b.pc + sum_both + sum_one
}

pub fn main() Int {
    mem.reset_cow_count()
    var reg = [RegSlot { inst = Option.Some(WasmInst { stack = List.filled(2, 10), pc = 0 }), id = 1 }]
    let r1 = step_mem_take_match(reg, 25)
    let r2 = step_direct_and_dead_local_and_multi_payload()
    assert(mem.cow_count() == 0)
    // r1 = (2 + 25) * 100 + 25 = 2725
    // r2 = (3 + 3) + (4 + 6) + (3 + 3) + 3 = 25
    r1 + r2
}

pub fn run_test_entry() {
    assert(main() == 2750)
}
"#;

    verify_all_three_backends(
        "positive_zero_cow",
        src,
        2750,
        true,
        &["@taut_rc_take_slot"],
        &["emo_uniq_", "emo_sh_"],
    );
}

#[test]
fn def213_moving_match_negative_controls_shared_live_and_guard_soundness() {
    let src = r#"
import std.mem

record Payload {
    xs List[Int]
    tag Int
}

fn check_shared_scrutinee_rc2() Int {
    // Shared enum RC == 2: mutating extracted payload MUST CoW-clone and leave `opt2` untouched!
    let opt1 = Option.Some(Payload { xs = [1, 2, 3], tag = 7 })
    let opt2 = opt1
    var p = match opt1 {
        Option.Some(x) => x,
        Option.None => Payload { xs = [], tag = 0 },
    }
    p.xs.push(99)
    p.tag = 42
    let orig_sum = match opt2 {
        Option.Some(o) => len(o.xs) * 10 + o.tag + o.xs[2],
        Option.None => -1,
    }
    // orig_sum = 3 * 10 + 7 + 3 = 40; mutated = 4 * 10 + 42 + 99 = 181
    orig_sum * 1000 + len(p.xs) * 10 + p.tag
}

fn check_live_local_scrutinee() Int {
    // Local `opt` stays live after first match -> first match MUST NOT zero `opt`'s slot!
    let opt = Option.Some([10, 20])
    var xs = match opt {
        Option.Some(v) => v,
        Option.None => [],
    }
    xs.push(30)
    let kept = match opt {
        Option.Some(v) => len(v) * 100 + v[0] + v[1],
        Option.None => -1,
    }
    // kept = 2 * 100 + 30 = 230; len(xs) = 3
    kept * 10 + len(xs)
}

fn make_opt_list(seed Int) Option[List[Int]] {
    Option.Some([seed, seed + 1, seed + 2])
}

fn check_match_guard_fallthrough() Int {
    // Arm 1 guard fails -> arm 2 MUST still see intact payload `[5, 6, 7]`!
    var out = match make_opt_list(5) {
        Option.Some(xs) if len(xs) > 100 => xs,
        Option.Some(ys) => ys,
        Option.None => [],
    }
    out.push(8)
    // len=4, elements sum = 5+6+7+8 = 26
    len(out) * 100 + out[0] + out[1] + out[2] + out[3]
}

pub fn main() Int {
    let a = check_shared_scrutinee_rc2()
    assert(a == 40082)
    let b = check_live_local_scrutinee()
    assert(b == 2303)
    let c = check_match_guard_fallthrough()
    assert(c == 426)
    a + b + c
}

pub fn run_test_entry() {
    assert(main() == 42811)
}
"#;

    verify_all_three_backends(
        "negative_controls",
        src,
        42811,
        false,
        &[],
        &[],
    );
}

#[test]
fn def213_moving_match_custom_drop_enum_preserves_payload_on_drop() {
    // Regression for CI failure in `step5_drop_raii_and_weak_cycle_breaking`:
    // An enum with `impl ops.Drop` MUST NEVER have its payload slots zeroed by moving-match
    // extraction (dead local wildcard, dead local bound payload, OR fresh temporary match),
    // because `Drop::drop(inout self)` runs before shell free and legitimately reads payloads!
    let src = r#"
import std.core as ops

enum Handle {
    Open(Int, AtomicInt),
    Closed(AtomicInt),
}

impl ops.Drop for Handle {
    pub fn drop(inout self) {
        match self {
            Open(code, log) => {
                discard log.fetch_add(code, 0)
            }
            Closed(log) => {
                discard log.fetch_add(1, 0)
            }
        }
    }
}

fn make_open_handle(code Int, log AtomicInt) Handle {
    Handle.Open(code, log)
}

fn run_custom_drop_matches(log AtomicInt) Int {
    var observed = 0
    // 1. Dead locals matched with wildcards (`Open(_, _)`, `Closed(_)`) -> Drop adds +50 + 1
    {
        let h1 = Handle.Open(50, log)
        let h2 = Handle.Closed(log)
        match h1 { Open(_, _) => {} Closed(_) => { return -1 } }
        match h2 { Closed(_) => {} Open(_, _) => { return -2 } }
    }
    // 2. Dead local matched with BOUND payload (`Open(code, l)`) -> reads `l` AND Drop adds +20
    {
        let h3 = Handle.Open(20, log)
        match h3 {
            Open(code, l) => {
                observed += code + l.load(0)
            }
            Closed(_) => { return -3 }
        }
    }
    // 3. Fresh temporary matched with BOUND payload (`make_open_handle(7, log)`) -> Drop adds +7
    let tmp_code = match make_open_handle(7, log) {
        Open(code, l) => {
            assert(l.load(0) >= 71)
            code
        }
        Closed(_) => -4,
    }
    observed + tmp_code
}

pub fn main() Int {
    let log = AtomicInt.new(0)
    let obs = run_custom_drop_matches(log)
    // After 1: log == 51; in 2: observed = 20 + 51 = 71, then h3 drops => log == 71;
    // in 3: tmp_code = 7, temp Handle drops with intact `log` => log == 78.
    // obs = 71 + 7 = 78; final log = 78.
    obs * 1000 + log.load(0)
}

pub fn kova_no_slot_zero_entry() {
    let log = AtomicInt.new(0)
    var h = Handle.Open(30, log)
    match h {
        Open(code, l) => {
            assert(code == 30)
            assert(l.load(0) == 0)
        }
        Closed(_) => { assert(false) }
    }
    // Calling explicit drop after match MUST still see intact `log` payload (+30)!
    h.drop()
    assert(log.load(0) == 30)
}
"#;

    let dir = temp_dir("custom_drop_enum");
    let src_path = dir.join("main.taut");
    fs::write(&src_path, src).expect("write custom drop enum source");
    let prog = load_package(&src_path, LoadMode::Production).expect("load package");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "[custom_drop_enum] verification failed: {:?}",
        rep.diagnostics
    );

    // 1. LLVM AOT at -O0 and -O3: Drop sees intact payloads, live_objects=0, and
    //    `run_custom_drop_matches` MUST NOT emit `@taut_rc_take_slot`.
    for opt in ["O0", "O3"] {
        let bin = dir.join(format!("custom_drop_llvm_{opt}"));
        let ir_path = dir.join(format!("custom_drop_llvm_{opt}.ll"));
        let mut opts = BuildOptions {
            opt_level: opt.into(),
            emit_ll_path: Some(ir_path.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("[custom_drop_enum] LLVM AOT -{opt} compile failed: {e}"));
        if opt == "O0" {
            let ir = fs::read_to_string(&ir_path).expect("read LLVM IR");
            let start = ir
                .find("define internal i64 @taut_fn_run_custom_drop_matches(")
                .expect("run_custom_drop_matches in LLVM IR");
            let end = ir[start..].find("\n}\n").map_or(ir.len(), |o| start + o);
            let body = &ir[start..end];
            assert!(
                !body.contains("@taut_rc_take_slot"),
                "[custom_drop_enum] LLVM IR MUST NOT emit @taut_rc_take_slot on custom-Drop enum:\n{body}"
            );
        }
        let run = Command::new(&bin)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .unwrap_or_else(|e| panic!("[custom_drop_enum] run LLVM AOT -{opt} failed: {e}"));
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success()
                && stdout.contains("main() => 78078")
                && stdout.contains("live_objects=0"),
            "[custom_drop_enum] LLVM AOT -{opt} mismatch:\nstdout={stdout}\nstderr={stderr}"
        );
    }

    // 2. Cranelift JIT: Drop sees intact payloads AND live_objects == 0.
    {
        let _guard = JIT_RT_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let jit = JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("[custom_drop_enum] JIT compile failed");
        taut_rt::perceus::reset_stats();
        let ret = jit.call_0("main").expect("[custom_drop_enum] JIT main failed");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(ret, 78078, "[custom_drop_enum] JIT return mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "[custom_drop_enum] JIT leak detected: live_objects={}",
            stats.live_objects
        );
    }

    // 3. Kova KIR structural gate + native execution at -O0 and -O3:
    //    MUST NOT emit `emo_uniq_` / `emo_sh_` / `kova_taut_free_words` on custom-Drop enum
    //    `Handle`, AND payload remains intact through match + `h.drop()` with `live == 0`.
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None)
        .expect("[custom_drop_enum] prepare_ssa_mir_and_meta_for_kova failed");
    assert!(
        meta.drop_types.contains("Handle"),
        "[custom_drop_enum] KovaProgramMeta.drop_types must record `Handle`, got {:?}",
        meta.drop_types
    );
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "def213_custom_drop_enum".to_string(),
            checked_overflow: true,
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("[custom_drop_enum] Kova KIR emit failed")
    .kir_text;
    for fn_sym in ["fn @taut_fn_run_custom_drop_matches(", "fn @taut_fn_kova_no_slot_zero_entry("] {
        let start = kir
            .find(fn_sym)
            .unwrap_or_else(|| panic!("missing `{fn_sym}` in Kova KIR"));
        let end = kir[start..].find("\n}\n").map_or(kir.len(), |o| start + o);
        let body = &kir[start..end];
        assert!(
            !body.contains("emo_uniq_") && !body.contains("emo_sh_"),
            "[custom_drop_enum] Kova KIR `{fn_sym}` MUST NOT zero payload slots on custom-Drop enum:\n{body}"
        );
    }
    if is_kova_available() {
        let exe_ext = if cfg!(windows) { ".exe" } else { "" };
        for opt in ["O0", "O3"] {
            let out_path = dir.join(format!("custom_drop_kova_{opt}{exe_ext}"));
            let opts = KovaBuildOptions {
                module_name: format!("def213_cd_h_{opt}"),
                opt_level: opt.to_string(),
                checked_overflow: true,
                meta: Some(meta.clone()),
                ..KovaBuildOptions::default()
            };
            build_test_harness_with_kova(&mir, &out_path, &["kova_no_slot_zero_entry".to_string()], &opts)
                .unwrap_or_else(|e| panic!("[custom_drop_enum] Kova build -{opt} failed: {e}"));
            let run = Command::new(&out_path)
                .output()
                .unwrap_or_else(|e| panic!("[custom_drop_enum] Kova run -{opt} failed: {e}"));
            let stdout = String::from_utf8_lossy(&run.stdout);
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert!(
                run.status.success(),
                "[custom_drop_enum] Kova -{opt} failed (status={:?}):\nstdout={stdout}\nstderr={stderr}",
                run.status
            );
            let metrics = parse_kova_test_ok_metrics(&stdout);
            assert_eq!(metrics.len(), 1);
            assert_eq!(
                metrics[0].3, 0,
                "[custom_drop_enum] Kova -{opt} leaked objects: live={}",
                metrics[0].3
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def226_nested_moving_match_critical_edge_fallthrough_and_or_arm_zero_leak_zero_cow() {
    // Regression for DEF-226 (`taut-lean` `Elaborator.tac_omega_ext` Kova Perceus leak):
    // 1. Nested moving match `match res { ResOk(DecProved(_, _)) => ..., _ => {} }` where
    //    `res` is `ResOk(DecDisproved(List[InnerProb]))` takes the critical fallback edge
    //    (`pred_count[bb_default] >= 2`): MUST drop the moved inner `Decision` on that edge
    //    with `live_objects == 0` and `cow_clones == 0` across all 3 backends!
    // 2. Nested moving match mutating an extracted `List[Int]` payload inside `@mem.no_cow`
    //    while non-matching inner variants fall through `_ => {}` -> `cow_clones == 0`, `live == 0`.
    // 3. 3-variant `FreeableEnumPlan` critical-edge OR-arm `TriB(_) | TriC => 0` -> `live == 0`, `cow == 0`.
    let src = r#"
import std.mem

record InnerProb {
    tags List[Int]
}

record InnerCert {
    steps List[Int]
}

enum Decision {
    DecProved(InnerProb, InnerCert)
    DecDisproved(List[InnerProb])
    DecUnknown
}

enum OuterRes {
    ResOk(Decision)
    ResErr(List[Int])
}

enum InnerMut {
    MutList(List[Int])
    MutOther(List[Int])
}

enum OuterMut {
    Wrap(InnerMut)
    Empty
}

enum TriEnum {
    TriA(List[Int])
    TriB(List[Int])
    TriC
}

fn make_res(kind Int, seed Int) OuterRes {
    if kind == 0 {
        OuterRes.ResOk(Decision.DecProved(InnerProb { tags = [seed, seed + 1] }, InnerCert { steps = [seed + 2] }))
    } else if kind == 1 {
        OuterRes.ResOk(Decision.DecDisproved([InnerProb { tags = [seed, seed + 10] }, InnerProb { tags = [seed + 20] }]))
    } else if kind == 2 {
        OuterRes.ResOk(Decision.DecUnknown)
    } else {
        OuterRes.ResErr([seed, seed + 3])
    }
}

fn check_tac_omega_pattern(kind Int, seed Int) Int {
    let res = make_res(kind, seed)
    match res {
        OuterRes.ResOk(Decision.DecProved(_, _)) => return 10
        _ => {}
    }
    1
}

fn make_outer_mut(kind Int, seed Int) OuterMut {
    if kind == 0 {
        OuterMut.Wrap(InnerMut.MutList([seed, seed + 1]))
    } else if kind == 1 {
        OuterMut.Wrap(InnerMut.MutOther([seed + 10, seed + 20]))
    } else {
        OuterMut.Empty
    }
}

@mem.no_cow
fn check_nested_mutate_or_fallthrough(kind Int, seed Int) Int {
    let w = make_outer_mut(kind, seed)
    match w {
        OuterMut.Wrap(InnerMut.MutList(xs)) => {
            var ys = xs
            ys.push(seed + 5)
            return ys.len()
        }
        _ => {}
    }
    0
}

fn make_tri(kind Int, seed Int) TriEnum {
    if kind == 0 {
        TriEnum.TriA([seed, seed + 1])
    } else if kind == 1 {
        TriEnum.TriB([seed + 10, seed + 20, seed + 30])
    } else {
        TriEnum.TriC
    }
}

fn check_tri_or_arm(kind Int, seed Int) Int {
    match make_tri(kind, seed) {
        TriEnum.TriA(xs) => {
            var v = xs
            v.push(seed + 9)
            v.len()
        }
        TriEnum.TriB(_) | TriEnum.TriC => 0
    }
}

pub fn run_test_entry() {
    let got = main()
    assert got == 3800
}

pub fn main() Int {
    let c0 = mem.cow_count()
    var total = 0
    var i = 0
    while i < 200 {
        // 1. Nested match fallthrough (Proved=10, Disproved=1, Unknown=1, Err=1 => 13)
        total = total + check_tac_omega_pattern(0, i)
        total = total + check_tac_omega_pattern(1, i)
        total = total + check_tac_omega_pattern(2, i)
        total = total + check_tac_omega_pattern(3, i)
        // 2. Nested moving-match mutate + fallthrough (MutList=3, MutOther=0, Empty=0 => 3)
        total = total + check_nested_mutate_or_fallthrough(0, i)
        total = total + check_nested_mutate_or_fallthrough(1, i)
        total = total + check_nested_mutate_or_fallthrough(2, i)
        // 3. 3-variant OR-arm critical edge (TriA=3, TriB=0, TriC=0 => 3)
        total = total + check_tri_or_arm(0, i)
        total = total + check_tri_or_arm(1, i)
        total = total + check_tri_or_arm(2, i)
        i = i + 1
    }
    let cows = mem.cow_count() - c0
    assert cows == 0
    total
}
"#;

    verify_all_three_backends(
        "def226_nested_crit_edge",
        src,
        3800,
        true,
        &["@taut_rc_take_slot"],
        &["emo_uniq_", "br_rc"],
    );
}
