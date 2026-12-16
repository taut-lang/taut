use super::common::*;
use std::fs;
use std::path::Path;
use std::process::Command;
use taut_llvm::llvm_aot::*;


#[test]
fn multi_task_reactor_async_executor_join_select_timeout_tcp_zero_leaks() {
    let src = r#"import std.text
import std.os.net
import std.net.async_net
import std.time

async fn slow_worker_with_rc(label Text, ms Int) Text {
    let tag = "slow:" ++ label
    discard async_net.async_sleep_ms(ms).await
    tag
}

async fn fast_label(name Text) Text {
    discard async_net.async_sleep_ms(10).await
    "fast:" ++ name
}

async fn cancellable_counter(tok async_net.CancelToken) Int {
    var ticks = 0
    while !tok.is_cancelled() && ticks < 100 {
        discard yield_val(0).await
        ticks += 1
        if ticks == 5 {
            tok.cancel()
        }
    }
    ticks
}

async fn async_echo_server_task(listen_fd Int) Int {
    let cfd = async_net.async_accept_nb(listen_fd, 2000).await
    if cfd < 0 { return -1 }
    let req = async_net.async_tcp_read(cfd, 64, 2000).await
    let n = async_net.async_tcp_write(cfd, req, 2000).await
    net.raw_close(cfd)
    n
}

async fn async_echo_client_task(port Int) Int {
    discard async_net.async_sleep_ms(10).await
    let fd = net.raw_tcp_connect(f"127.0.0.1:{text.from_int(port)}")
    if fd < 0 { return -2 }
    discard async_net.async_tcp_write(fd, "ASYNC_REACTOR_OK".to_bytes(), 2000).await
    let resp = async_net.async_tcp_read(fd, 64, 2000).await
    net.raw_close(fd)
    if resp.to_text() == "ASYNC_REACTOR_OK" { resp.len() } else { -3 }
}

pub fn main() Int {
    let exec = match async_net.AsyncExecutor.new() {
        Ok(e) => e
        Err(_) => { return -10 }
    }

    // 1. Concurrent TCP echo server + client + non-blocking timers on ONE AsyncExecutor!
    let listener = match net.tcp_listen("127.0.0.1:0") {
        Ok(l) => l
        Err(_) => { return -11 }
    }
    let port = listener.local_port()
    let listen_fd = match listener.socket_fd() {
        Some(s) => s.raw()
        None => { return -11 }
    }
    let tok = async_net.CancelToken.new()
    let results = exec.run_all([
        async_task(async_echo_server_task(listen_fd)),
        async_task(async_echo_client_task(port)),
        async_task(async_net.async_sleep_ms(15)),
        async_task(cancellable_counter(tok)),
    ])
    if len(results) != 4 { return -12 }
    if results[0] != 16 || results[1] != 16 || results[2] != 15 || results[3] != 5 {
        return -13
    }

    // 2. Heterogeneous join2[Text, Int] (RC + scalar!)
    let (lbl, ms) = exec.join2(
        async_task(fast_label("taut")),
        async_task(async_net.async_sleep_ms(12)),
    )
    if lbl != "fast:taut" || ms != 12 {
        return -14
    }

    // 3. with_timeout cancels & deterministically drops slow future + RC locals + child timer!
    let t0 = time.monotonic_ms()
    let timed = exec.with_timeout(async_task(slow_worker_with_rc("never", 5000)), 20)
    let elapsed = time.monotonic_ms() - t0
    match timed {
        Some(_) => { return -15 }
        None => {}
    }
    if elapsed >= 2500 {
        return -16
    }

    // 4. select2 where fast Text future wins over slow Int timer
    match exec.select2(async_task(fast_label("win")), async_task(async_net.async_sleep_ms(5000))) {
        Ok(s) => {
            if s != "fast:win" { return -17 }
        }
        Err(_) => { return -18 }
    }

    0
}
"#;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
    let main_path = root.join(format!("test_async_exec_{}.taut", std::process::id()));
    std::fs::write(&main_path, src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&main_path)
        .expect("load async executor test");
    let _ = std::fs::remove_file(&main_path);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "async executor verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT verification (zero leaks including cancelled slow futures!)
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT async executor");
        let r = jit.call_0("main").expect("JIT call main async executor");
        assert_eq!(r, 0, "JIT async executor returned error code {}", r);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT async executor leaked objects: {:?}", stats);
    }

    // 2. LLVM AOT -O2 verification (zero leaks!)
    let bin = std::env::temp_dir().join(format!("taut_async_exec_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let _art = compile_with_options(&prog, &bin, &opts).expect("AOT async executor compile");
    let run = Command::new(&bin)
        .env("TAUT_PRINT_STATS", "1")
        .output()
        .expect("AOT async executor run");
    let _ = fs::remove_file(&bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    let aot_err = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && (aot_out.contains("live_objects=0") || aot_err.contains("live_objects=0")),
        "AOT async executor failed: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        aot_err
    );
}


#[test]
fn step4_jit_repr_c_byval_structs_and_debug_multi_unit_cache() {
    // Part A: Real `clang -shared` C library with by-value HFA (`Vec2`), 16B (`Pair16`), and >16B (`Big32` sret/indirect)
    // invoked directly from Cranelift JIT via `@ffi.link("<dylib>") extern "C"` (`live_objects == 0`)!
    let ws = std::env::temp_dir().join(format!(
        "taut_step4_jit_ffi_dbg_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    fs::create_dir_all(&ws).unwrap();

    let c_src = r#"
#include <stdint.h>

typedef struct { float x; float y; } Vec2;
typedef struct { int64_t a; int32_t b; int32_t c; } Pair16;
typedef struct { int64_t a; int64_t b; int64_t c; int64_t d; } Big32;

Vec2 c_jit_add_vec2(Vec2 u, Vec2 v) {
    Vec2 r = { u.x + v.x, u.y + v.y };
    return r;
}

Pair16 c_jit_mix_pair16(Pair16 p, int32_t k) {
    Pair16 r = { p.a + k, p.b * 2, p.c + p.b };
    return r;
}

Big32 c_jit_shift_big32(Big32 x, int64_t delta) {
    Big32 r = { x.a + delta, x.b + delta * 2, x.c + delta * 3, x.d + delta * 4 };
    return r;
}
"#;
    let c_file = ws.join("ffi_jit_test.c");
    let dylib_ext = if cfg!(target_os = "macos") { "dylib" } else { "so" };
    let dylib_path = ws.join(format!("libffi_jit_test.{}", dylib_ext));
    fs::write(&c_file, c_src).unwrap();
    let cc = Command::new("clang")
        .args(["-shared", "-fPIC", "-O2", c_file.to_str().unwrap(), "-o", dylib_path.to_str().unwrap()])
        .output()
        .expect("clang -shared");
    assert!(
        cc.status.success(),
        "clang -shared failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );

    let tn_src = format!(
        r#"import std.ffi
@ffi.repr(C)
pub record Vec2 {{
    x Float32
    y Float32
}}

@ffi.repr(C)
pub record Pair16 {{
    a Int64
    b Int32
    c Int32
}}

@ffi.repr(C)
pub record Big32 {{
    a Int64
    b Int64
    c Int64
    d Int64
}}

@ffi.link("{dylib}")
extern "C" {{
    fn c_jit_add_vec2(u Vec2, v Vec2) Vec2
    fn c_jit_mix_pair16(p Pair16, k Int32) Pair16
    fn c_jit_shift_big32(x Big32, delta Int64) Big32
}}

pub fn main() Int {{
    let v = unsafe {{
        c_jit_add_vec2(Vec2 {{ x = 1.5.as(Float32), y = 2.25.as(Float32) }}, Vec2 {{ x = 2.5.as(Float32), y = 3.75.as(Float32) }})
    }}
    let vx = (v.x.as(Float64)).as!(Int)
    let vy = (v.y.as(Float64)).as!(Int)
    if vx != 4 || vy != 6 {{ return -1 }}

    let p = unsafe {{
        c_jit_mix_pair16(Pair16 {{ a = 100.as(Int64), b = 7.as(Int32), c = 3.as(Int32) }}, 5.as(Int32))
    }}
    if (p.a.as!(Int)) != 105 || (p.b.as!(Int)) != 14 || (p.c.as!(Int)) != 10 {{ return -2 }}

    let b = unsafe {{
        c_jit_shift_big32(Big32 {{ a = 1.as(Int64), b = 2.as(Int64), c = 3.as(Int64), d = 4.as(Int64) }}, 10.as(Int64))
    }}
    let sum = (b.a.as!(Int)) + (b.b.as!(Int)) + (b.c.as!(Int)) + (b.d.as!(Int))
    if sum != 110 {{ return -3 }}
    vx * 100 + vy * 10 + (p.b.as!(Int)) + sum
}}
"#,
        dylib = dylib_path.to_string_lossy().replace('\\', "/")
    );

    let prog = taut_syntax::parse(&tn_src).expect("parse JIT repr(C) test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "JIT repr(C) verify failed: {:?}", rep.diagnostics);
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile repr(C) FFI");
        let r = jit.call_0("main").expect("JIT call main repr(C) FFI");
        // 4*100 + 6*10 + 14 + 110 = 584
        assert_eq!(r, 584, "JIT by-value @ffi.repr(C) struct FFI mismatch");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT repr(C) FFI leaked objects: {:?}", stats);
    }

    // Part B: `-g` debug info builds MUST split by package & hit incremental `.o` cache on unchanged packages!
    let cache_disabled = std::env::var("TAUT_NO_CACHE").is_ok_and(|v| v == "1")
        || std::env::var("TAUT_NO_DISK_CACHE").is_ok_and(|v| v == "1");
    let dbg_ws = ws.join("dbg_multi");
    let lib_dir = dbg_ws.join("pkg_lib");
    let app_dir = dbg_ws.join("pkg_app");
    let cache_dir = dbg_ws.join("obj_cache");
    fs::create_dir_all(&lib_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();
    fs::write(lib_dir.join("taut.toml"), "[package]\nname = \"pkg_lib\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(lib_dir.join("lib.taut"), "pub pure fn sq(x Int) Int { x * x }\n").unwrap();
    fs::write(app_dir.join("taut.toml"), "[package]\nname = \"pkg_app\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_lib]\npath = \"../pkg_lib\"\n").unwrap();
    fs::write(app_dir.join("main.taut"), "import pkg_lib\n\npub fn main() Int { pkg_lib.sq(7) }\n").unwrap();

    let bin = dbg_ws.join("dbg_app");
    let run_dbg = |expected: i64| -> BuildArtifact {
        let p = taut_pkg::load_package(&app_dir.join("main.taut"), taut_pkg::LoadMode::Production).unwrap();
        let r = taut_verify::check_program(&p);
        assert!(r.ok, "dbg verify failed: {:?}", r.diagnostics);
        let mut opts = BuildOptions {
            opt_level: "O0".into(),
            debug_info: true,
            build_cache_dir: Some(cache_dir.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&r.mir);
        let art = compile_with_options(&p, &bin, &opts).expect("AOT -g multi-unit compile");
        let run = Command::new(&bin).output().expect("run -g binary");
        let out = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success() && out.contains(&format!("main() => {}", expected)),
            "-g binary output mismatch: status={:?} stdout={} stderr={}",
            run.status,
            out,
            String::from_utf8_lossy(&run.stderr)
        );
        art
    };

    let d1 = run_dbg(49);
    if !cache_disabled {
        assert_eq!(d1.cached_objects, 0);
        assert!(d1.compiled_objects >= 3, "expected >=3 units with -g: {:?}", d1);
    }
    // Edit ONLY pkg_app/main.taut: pkg_lib + runtime MUST hit `-g` `.o` cache!
    fs::write(app_dir.join("main.taut"), "import pkg_lib\n\npub fn main() Int { pkg_lib.sq(9) }\n").unwrap();
    let d2 = run_dbg(81);
    if !cache_disabled {
        assert_eq!(d2.compiled_objects, 1, "-g edit of pkg_app must recompile ONLY 1 unit: {:?}", d2);
        assert!(d2.cached_objects >= 2, "-g pkg_lib + rt must remain cached: {:?}", d2);
    }

    let _ = fs::remove_dir_all(&ws);
}


#[test]
fn step5_parallel_build_size_optimization_and_cache_gc() {
    let ws = std::env::temp_dir().join(format!(
        "taut_step5_size_gc_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    let pa = ws.join("pkg_a");
    let pb = ws.join("pkg_b");
    let app = ws.join("pkg_app");
    let cache_dir = ws.join("obj_cache");
    for d in [&pa, &pb, &app] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(pa.join("taut.toml"), "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(pa.join("a.taut"), "pub pure fn f_a(x Int) Int { x * 3 + 1 }\npub pure fn dead_a(x Int) Int { x * 999 }\n").unwrap();
    fs::write(pb.join("taut.toml"), "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(pb.join("b.taut"), "pub pure fn f_b(x Int) Int { x + 20 }\npub pure fn dead_b(x Int) Int { x * 888 }\n").unwrap();
    fs::write(
        app.join("taut.toml"),
        "[package]\nname = \"pkg_app\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_a]\npath = \"../pkg_a\"\n\n[dependencies.pkg_b]\npath = \"../pkg_b\"\n",
    )
    .unwrap();
    fs::write(
        app.join("main.taut"),
        "import pkg_a\nimport pkg_b\n\npub fn main() Int { pkg_a.f_a(pkg_b.f_b(5)) }\n",
    )
    .unwrap();

    let prog = taut_pkg::load_package(&app.join("main.taut"), taut_pkg::LoadMode::Production).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Build with `-O0 -g` (debug)
    let bin_dbg = ws.join("bin_dbg");
    let mut opts_dbg = BuildOptions {
        opt_level: "O0".into(),
        debug_info: true,
        build_cache_dir: Some(cache_dir.clone()),
        ..Default::default()
    };
    opts_dbg.apply_verified_mir(&rep.mir);
    let art_dbg = compile_with_options(&prog, &bin_dbg, &opts_dbg).expect("debug build");

    // 2. Build with `--size` (`-Oz` + section GC + dead_strip + strip)
    let bin_sz = ws.join("bin_size");
    let mut opts_sz = BuildOptions {
        optimize_size: true,
        strip_symbols: true,
        build_cache_dir: Some(cache_dir.clone()),
        ..Default::default()
    };
    opts_sz.apply_verified_mir(&rep.mir);
    let art_sz = compile_with_options(&prog, &bin_sz, &opts_sz).expect("size build");
    assert_eq!(art_sz.opt_level, "-Oz");
    assert!(
        art_sz.binary_bytes <= art_dbg.binary_bytes,
        "expected --size binary ({} B) <= debug binary ({} B)",
        art_sz.binary_bytes,
        art_dbg.binary_bytes
    );

    let run = Command::new(&bin_sz).output().expect("run size binary");
    let out = String::from_utf8_lossy(&run.stdout);
    // f_a(f_b(5)) = f_a(25) = 76
    assert!(
        run.status.success() && out.contains("main() => 76"),
        "size binary output mismatch: status={:?} stdout={}",
        run.status,
        out
    );

    // 3. Cache GC removes orphan tmp/ll files and enforces byte budget via LRU eviction!
    fs::create_dir_all(&cache_dir).unwrap();
    fs::write(cache_dir.join("unit_tmp_999.ll"), "orphan ll").unwrap();
    fs::write(cache_dir.join("stale_a.o"), vec![0u8; 4096]).unwrap();
    fs::write(cache_dir.join("stale_b.o"), vec![0u8; 4096]).unwrap();
    let (before_files, before_bytes) = cache_dir_stats(&cache_dir);
    assert!(before_files >= 3 && before_bytes >= 8192);
    let (removed, freed) = prune_build_cache(&cache_dir, 4096).expect("prune cache");
    assert!(removed >= 2 && freed > 0, "expected >=2 files pruned: removed={} freed={}", removed, freed);
    let (_, after_bytes) = cache_dir_stats(&cache_dir);
    assert!(after_bytes <= 4096, "expected cache <= 4096 bytes after GC, got {}", after_bytes);
    assert!(!cache_dir.join("unit_tmp_999.ll").exists(), "orphan .ll must be removed");

    let _ = fs::remove_dir_all(&ws);
}


#[test]
fn standalone_object_build_omits_runtime_trace_hooks() {
    let src = "pub pure fn add1(x Int) Int { x + 1 }\npub fn main() Int { add1(41) }\n";
    let prog = taut_syntax::parse(src).unwrap();
    let opts = BuildOptions {
        output_kind: OutputKind::Object,
        opt_level: "O0".into(),
        ..Default::default()
    };
    let combined = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit object IR");
    assert!(
        !combined.contains("call void @taut_trace_push")
            && !combined.contains("call void @taut_trace_pop"),
        "standalone OutputKind::Object IR must not call taut_trace_push/pop without taut_rt"
    );
}


#[test]
fn lease_fence_mir_modelcheck_and_compiled_counterexample_replay() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let lease_path = repo_root.join("examples/protocols/lease_fence.taut");
    let prog = taut_pkg::load_package(&lease_path, taut_pkg::LoadMode::Production)
        .expect("load lease_fence.taut");

    // 1. Full static verification + embedded `@verify.model_check` must pass!
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "lease_fence.taut verification failed: {:?}",
        rep.diagnostics
    );

    // 2. Inspect modelcheck results directly:
    //    - Safe LeaseFence: ExhaustiveInModel, 12 states (matching TLC 2.19 on LeaseFence.tla!)
    //    - No-epoch-fence negative control: CounterexampleFound violating `no_stale_commit`
    //    - No-run-fence negative control: CounterexampleFound violating `no_terminal_resurrection`
    let mrep = taut_verify::check_program_protocols(&prog);
    assert!(mrep.ok, "modelcheck failed: {:?}", mrep.cases);
    let safe_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_safe")
        .expect("safe case");
    assert_eq!(safe_case.verdict, taut_verify::ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(safe_case.states_explored, 12, "must match TLC distinct state count (12)");

    let no_epoch_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_no_epoch_fence")
        .expect("no_epoch case");
    assert_eq!(
        no_epoch_case.verdict,
        taut_verify::ModelCheckVerdict::CounterexampleFound
    );
    assert_eq!(
        no_epoch_case.violated_invariant.as_deref(),
        Some("no_stale_commit")
    );
    assert_eq!(
        no_epoch_case.fault_traversed,
        Some(true),
        "paired baseline + mutation replay must confirm fault_traversed=Some(true)"
    );
    assert!(
        !no_epoch_case.counterexample_events.is_empty(),
        "must emit concrete replayable counterexample events"
    );

    let no_run_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_no_run_fence")
        .expect("no_run case");
    assert_eq!(
        no_run_case.verdict,
        taut_verify::ModelCheckVerdict::CounterexampleFound
    );
    assert_eq!(
        no_run_case.violated_invariant.as_deref(),
        Some("no_terminal_resurrection")
    );
    assert_eq!(
        no_run_case.fault_traversed,
        Some(true),
        "paired baseline + mutation replay must confirm fault_traversed=Some(true)"
    );
    let unfair_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_unfair_liveness_fails")
        .expect("unfair liveness case");
    assert_eq!(
        unfair_case.fault_traversed, None,
        "standalone expect_violation without paired baseline must report fault_traversed=None"
    );
    assert!(
        !no_run_case.counterexample_events.is_empty(),
        "must emit concrete replayable counterexample events"
    );

    // 3. Splice the ACTUAL counterexample event traces emitted by the shared-MIR model checker
    //    into a replay harness calling production `replay(init_*(), [...])`, and execute through
    //    BOTH Cranelift JIT and LLVM AOT (`-O2`, zero Perceus leaks)!
    let ce_no_epoch_lit = format!("[{}]", no_epoch_case.counterexample_events.join(", "));
    let ce_no_run_lit = format!("[{}]", no_run_case.counterexample_events.join(", "));
    let base_src = fs::read_to_string(&lease_path).unwrap();
    let base_without_main = base_src
        .split("pub fn main() Int {")
        .next()
        .expect("strip main");
    let replay_src = format!(
        "{base_without_main}
pub fn main() Int {{
    let r_epoch = ops.replay(init_no_epoch(), {ce_no_epoch_lit})
    let hit_stale = match r_epoch {{
        Ok(st) => if !no_stale_commit(st) && st.stale_write {{ 100 }} else {{ 1 }}
        Err(_) => 2
    }}
    let r_run = ops.replay(init_no_run(), {ce_no_run_lit})
    let hit_term = match r_run {{
        Ok(st) => if !no_terminal_resurrection(st) && st.terminal_write {{ 10 }} else {{ 3 }}
        Err(_) => 4
    }}
    let r_safe_1 = ops.replay(init_safe(), {ce_no_epoch_lit})
    let safe_blocked_1 = match r_safe_1 {{
        Err(StaleEpochFence) => 1
        _ => 0
    }}
    let r_safe_2 = ops.replay(init_safe(), {ce_no_run_lit})
    let safe_blocked_2 = match r_safe_2 {{
        Err(TerminalRunFence) => 1000
        _ => 0
    }}
    safe_blocked_2 + hit_stale + hit_term + safe_blocked_1
}}
"
    );
    let replay_file = repo_root.join(format!(
        "examples/protocols/.tmp_lease_replay_{}.taut",
        std::process::id()
    ));
    fs::write(&replay_file, &replay_src).unwrap();
    let replay_prog = taut_pkg::load_package(&replay_file, taut_pkg::LoadMode::Production)
        .expect("load replay harness");
    let _ = fs::remove_file(&replay_file);

    let replay_vrep = taut_verify::check_program(&replay_prog);
    assert!(
        replay_vrep.ok,
        "replay harness verification failed: {:?}",
        replay_vrep.diagnostics
    );

    // 3a. Cranelift JIT replay
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&replay_prog)
            .unwrap_or_else(|e| panic!("JIT compile failed for LeaseFence replay: {e}"));
        assert_eq!(
            jit.call_0("main").unwrap(),
            1111,
            "Cranelift JIT must replay BOTH counterexamples to exact violating states and block both in safe mode"
        );
    }

    // 3b. LLVM AOT (-O2) replay + Perceus live_objects=0 check
    let bin = std::env::temp_dir().join(format!("taut_lease_replay_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&replay_vrep.mir);
    let (_, run) = compile_and_run_for_test(&replay_prog, &bin, &opts)
        .unwrap_or_else(|e| panic!("LLVM AOT failed for LeaseFence replay: {e}"));
    let _ = fs::remove_file(&bin);
    assert!(run.status.success());
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        aot_out.contains("main() => 1111") && aot_out.contains("live_objects=0"),
        "LLVM AOT replay mismatch or leak: {aot_out}"
    );
}


#[test]
fn mir_modelcheck_narrow_int_wrapping_and_rejection_parity_with_jit_and_aot() {
    let src = r#"
import std.verify
trait StateMachine {
    type Event
    type Rejection
    pure fn step(self, event Self.Event) Result[Self, Self.Rejection]
}

pure fn replay[M StateMachine](initial M, events List[M.Event]) Result[M, M.Rejection] {
    var state = initial
    for event in events {
        state = state.step(event)?
    }
    Ok(state)
}

record WrapCounter {
    u UInt8
    s Int8
}

enum WrapEv {
    IncU
    IncS
    RejectMe
}

enum WrapErr {
    Rejected
}

impl StateMachine for WrapCounter {
    type Event = WrapEv
    type Rejection = WrapErr

    @verify.strict_match
    pure fn step(self, event WrapEv) Result[WrapCounter, WrapErr] {
        match event {
            IncU => Ok(WrapCounter { u = wrapping { wrapping_add(self.u.as!(Int), 1).as!(UInt8) }, s = self.s })
            IncS => Ok(WrapCounter { u = self.u, s = wrapping { wrapping_add(self.s.as!(Int), 1).as!(Int8) } })
            RejectMe => Err(Rejected)
        }
    }
}

pure fn init_wrap() WrapCounter {
    WrapCounter { u = 254.as(UInt8), s = 126.as(Int8) }
}

pure fn wrap_events() List[WrapEv] {
    [IncU, IncS, RejectMe]
}

pure fn never_wraps_both(c WrapCounter) Bool {
    !((c.u.as!(Int)) == 0 && (c.s.as!(Int)) == -128)
}

@verify.model_check(
    init = init_wrap,
    events = wrap_events,
    invariants = [never_wraps_both],
    expect_violation = "never_wraps_both",
    max_states = 200
)
pure fn check_wrap() Bool { true }

pub fn main() Int {
    let r = replay(init_wrap(), [IncU, IncU, IncS, IncS])
    match r {
        Ok(c) => if (c.u.as!(Int)) == 0 && (c.s.as!(Int)) == -128 { 42 } else { 1 }
        Err(_) => 2
    }
}
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let vrep = taut_verify::check_program(&prog);
    assert!(vrep.ok, "wrap parity verify failed: {:?}", vrep.diagnostics);

    let mrep = taut_verify::check_program_protocols(&prog);
    assert!(mrep.ok, "wrap modelcheck failed: {:?}", mrep.cases);
    let case = &mrep.cases[0];
    assert_eq!(case.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(case.violated_invariant.as_deref(), Some("never_wraps_both"));
    assert_eq!(case.counterexample_events.len(), 4, "shortest wrap trace is 4 steps");

    // Splice exact counterexample trace into replay and verify BOTH JIT and LLVM AOT agree!
    let ce_lit = format!("[{}]", case.counterexample_events.join(", "));
    let replay_src = src.replace("[IncU, IncU, IncS, IncS]", &ce_lit);
    let rprog = taut_syntax::parse(&replay_src).unwrap();
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&rprog).expect("JIT wrap replay");
        assert_eq!(jit.call_0("main").unwrap(), 42);
    }
    let bin = std::env::temp_dir().join(format!("taut_wrap_parity_{}", std::process::id()));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&rprog, &bin, &opts).expect("AOT wrap replay");
    let _ = fs::remove_file(&bin);
    assert!(run.status.success());
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(out.contains("main() => 42"), "AOT wrap mismatch: {out}");
}


#[test]
fn barrier_and_effect_budget_mir_modelcheck_and_compiled_replay() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();

    // --- Part A: BarrierProtocol (245 distinct states, exact TLC match) ---
    let bar_path = repo_root.join("examples/protocols/barrier_protocol.taut");
    let bar_prog = taut_pkg::load_package(&bar_path, taut_pkg::LoadMode::Production)
        .expect("load barrier_protocol.taut");
    let bar_vrep = taut_verify::check_program(&bar_prog);
    assert!(
        bar_vrep.ok,
        "barrier_protocol.taut verification failed: {:?}",
        bar_vrep.diagnostics
    );
    let bar_mc = taut_verify::check_program_protocols(&bar_prog);
    assert!(bar_mc.ok, "barrier modelcheck failed: {:?}", bar_mc.cases);

    let bar_safe = bar_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_barrier_safe")
        .unwrap();
    assert_eq!(bar_safe.verdict, taut_verify::ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(bar_safe.states_explored, 245, "must match TLC distinct state count (245)");

    let bar_bug = bar_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_barrier_partial_emit_bug_caught")
        .unwrap();
    assert_eq!(bar_bug.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        bar_bug.violated_invariant.as_deref(),
        Some("no_partial_tool_results_to_llm")
    );
    assert_eq!(bar_bug.fault_traversed, Some(true));
    assert!(!bar_bug.counterexample_events.is_empty());

    let bar_unfair = bar_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_barrier_missing_handler_fairness_fails_liveness")
        .unwrap();
    assert_eq!(bar_unfair.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        bar_unfair.violated_invariant.as_deref(),
        Some("eventually::eventually_resolved")
    );
    assert_eq!(bar_unfair.fault_traversed, None);

    // Replay actual BarrierProtocol counterexample through Cranelift JIT and LLVM AOT!
    let bar_ce_lit = format!("[{}]", bar_bug.counterexample_events.join(", "));
    let bar_src = fs::read_to_string(&bar_path).unwrap();
    let bar_base = bar_src.split("pub fn main() Int {").next().unwrap();
    let bar_replay_src = format!(
        "{bar_base}
pub fn main() Int {{
    let bad = replay(init_barrier_buggy_partial(), {bar_ce_lit})
    let reproduced = match bad {{
        Ok(st) => if !no_partial_tool_results_to_llm(st) && is_llm_emitted(st.agent_state) && st.llm_result_count < 3 {{ 10 }} else {{ 1 }}
        Err(_) => 2
    }}
    let safe = replay(init_barrier_safe(), {bar_ce_lit})
    let protected = match safe {{
        Ok(st) => if is_waiting(st.agent_state) && no_partial_tool_results_to_llm(st) && barrier_tracks_unrecorded(st) {{ 100 }} else {{ 3 }}
        Err(_) => 4
    }}
    protected + reproduced
}}
"
    );
    let bar_tmp = repo_root.join(format!(
        "examples/protocols/.tmp_barrier_replay_{}.taut",
        std::process::id()
    ));
    fs::write(&bar_tmp, &bar_replay_src).unwrap();
    let bar_rprog = taut_pkg::load_package(&bar_tmp, taut_pkg::LoadMode::Production)
        .expect("load barrier replay");
    let _ = fs::remove_file(&bar_tmp);
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&bar_rprog).expect("JIT barrier replay");
        assert_eq!(jit.call_0("main").unwrap(), 110);
    }
    let bar_bin = std::env::temp_dir().join(format!("taut_barrier_replay_{}", std::process::id()));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&bar_rprog, &bar_bin, &opts).expect("AOT barrier replay");
    let _ = fs::remove_file(&bar_bin);
    assert!(run.status.success());
    let bar_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        bar_out.contains("main() => 110") && bar_out.contains("live_objects=0"),
        "AOT barrier replay mismatch or leak: {bar_out}"
    );

    // --- Part B: EffectBudgetProtocol (1,846 distinct states, exact TLC match, mixed WF + SF!) ---
    let eb_path = repo_root.join("examples/protocols/effect_budget_protocol.taut");
    let eb_prog = taut_pkg::load_package(&eb_path, taut_pkg::LoadMode::Production)
        .expect("load effect_budget_protocol.taut");
    let eb_vrep = taut_verify::check_program(&eb_prog);
    assert!(
        eb_vrep.ok,
        "effect_budget_protocol.taut verification failed: {:?}",
        eb_vrep.diagnostics
    );
    let eb_mc = taut_verify::check_program_protocols(&eb_prog);
    assert!(eb_mc.ok, "effect_budget modelcheck failed: {:?}", eb_mc.cases);

    let eb_safe = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_safe")
        .unwrap();
    assert_eq!(eb_safe.verdict, taut_verify::ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(eb_safe.states_explored, 1846, "must match TLC distinct state count (1846)");

    let eb_reopen = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_reopen_settled_bug_caught")
        .unwrap();
    assert_eq!(eb_reopen.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        eb_reopen.violated_invariant.as_deref(),
        Some("settled_reservation_never_reopens")
    );
    assert_eq!(eb_reopen.fault_traversed, Some(true));
    assert!(!eb_reopen.counterexample_events.is_empty());

    let eb_dup = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_duplicate_settle_bug_caught")
        .unwrap();
    assert_eq!(eb_dup.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(eb_dup.violated_invariant.as_deref(), Some("ledger_sum_exact"));
    assert_eq!(eb_dup.fault_traversed, Some(true));
    assert!(
        eb_dup
            .counterexample_events
            .iter()
            .any(|e| e.starts_with("CrashAfterSettleBeforeMark(")),
        "duplicate settle counterexample must traverse SIGKILL cutpoint: {:?}",
        eb_dup.counterexample_events
    );

    let eb_wf_fail = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_wf_insufficient_without_sf")
        .unwrap();
    assert_eq!(eb_wf_fail.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        eb_wf_fail.violated_invariant.as_deref(),
        Some("leads_to::effect_started~>terminal_and_settled")
    );
    assert_eq!(eb_wf_fail.fault_traversed, None);
    assert!(
        eb_wf_fail
            .counterexample_cycle_events
            .iter()
            .any(|e| e.starts_with("CrashAfterSettleBeforeMark("))
            && eb_wf_fail
                .counterexample_cycle_events
                .iter()
                .any(|e| e.starts_with("FlushSettle(")),
        "WF-without-SF lasso cycle must exhibit CrashAfterSettleBeforeMark <-> FlushSettle loop: {:?}",
        eb_wf_fail.counterexample_cycle_events
    );

    // Splice ALL THREE EffectBudget counterexamples (reopen bug, double-charge crash redelivery,
    // AND WF-without-SF lasso stem+2*cycle) into production `replay(...)` and run on JIT + LLVM AOT!
    let ce_reopen_lit = format!("[{}]", eb_reopen.counterexample_events.join(", "));
    let ce_dup_lit = format!("[{}]", eb_dup.counterexample_events.join(", "));
    let mut lasso_2x = eb_wf_fail.counterexample_events.clone();
    lasso_2x.extend(eb_wf_fail.counterexample_cycle_events.iter().cloned());
    lasso_2x.extend(eb_wf_fail.counterexample_cycle_events.iter().cloned());
    let ce_lasso_lit = format!("[{}]", lasso_2x.join(", "));

    let eb_src = fs::read_to_string(&eb_path).unwrap();
    let eb_base = eb_src.split("pub fn main() Int {").next().unwrap();
    // Production replay verifies all runtime business fields (with `ghost ever_settled` erased!):
    // - `r1` (`init_eb_reopen_bug` on `ce_reopen_lit`): cancelled effect has its settled reservation
    //   reopened (`!st.rsv_settled && st.rsv_hold == 20 && st.available == 80 && is_rsv_active(st.rsv_status)`).
    // - `r2` (`init_eb_dup_settle_bug` on `ce_dup_lit`): double-charge yields `st.ledger_sum == 14`.
    // - `r3` (`init_eb_safe` on `ce_dup_lit`): idempotent settle preserves `st.ledger_sum == 7`.
    // - `r4` (`init_eb_safe` on `ce_lasso_lit`): WF-without-SF crash-loop leaves effect non-terminal.
    let eb_replay_src = format!(
        "{eb_base}
pub fn main() Int {{
    let r1 = ops.replay(init_eb_reopen_bug(), {ce_reopen_lit})
    let hit_reopen = match r1 {{
        Ok(st) => if !st.rsv_settled && st.rsv_hold == 20 && st.available == 80 && is_eff_cancelled(st.effect_state) && is_rsv_active(st.rsv_status) {{ 1 }} else {{ 0 }}
        Err(_) => 0
    }}
    let r2 = ops.replay(init_eb_dup_settle_bug(), {ce_dup_lit})
    let hit_dup = match r2 {{
        Ok(st) => if !ledger_sum_exact(st) && st.ledger_sum == 14 {{ 10 }} else {{ 0 }}
        Err(_) => 0
    }}
    let r3 = ops.replay(init_eb_safe(), {ce_dup_lit})
    let safe_idemp = match r3 {{
        Ok(st) => if ledger_sum_exact(st) && balance_conservation(st) && st.ledger_sum == 7 {{ 100 }} else {{ 0 }}
        Err(_) => 0
    }}
    let r4 = ops.replay(init_eb_safe(), {ce_lasso_lit})
    let hit_lasso_non_terminal = match r4 {{
        Ok(st) => if effect_started(st) && !terminal_and_settled(st) && balance_conservation(st) {{ 1000 }} else {{ 0 }}
        Err(_) => 0
    }}
    hit_lasso_non_terminal + safe_idemp + hit_dup + hit_reopen
}}
"
    );
    let eb_tmp = repo_root.join(format!(
        "examples/protocols/.tmp_eb_replay_{}.taut",
        std::process::id()
    ));
    fs::write(&eb_tmp, &eb_replay_src).unwrap();
    let eb_rprog = taut_pkg::load_package(&eb_tmp, taut_pkg::LoadMode::Production)
        .expect("load eb replay");
    let _ = fs::remove_file(&eb_tmp);
    let eb_rep = taut_verify::check_program(&eb_rprog);
    assert!(eb_rep.ok, "verify eb replay failed: {:?}", eb_rep.diagnostics);
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &eb_rprog,
            Some(&eb_rep.mir.infallible_casts),
            Some(&eb_rep.mir.hir),
        )
        .expect("JIT eb replay");
        assert_eq!(jit.call_0("main").unwrap(), 1111);
    }
    let eb_bin = std::env::temp_dir().join(format!("taut_eb_replay_{}", std::process::id()));
    let (_, run) = compile_and_run_for_test(&eb_rprog, &eb_bin, &opts).expect("AOT eb replay");
    let _ = fs::remove_file(&eb_bin);
    assert!(run.status.success());
    let eb_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        eb_out.contains("main() => 1111") && eb_out.contains("live_objects=0"),
        "AOT effect_budget replay mismatch or leak: {eb_out}"
    );
}


#[test]
fn ghost_field_ever_settled_cranelift_and_llvm_erasure_and_business_state_replay() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let eb_path = repo_root.join("examples/protocols/effect_budget_protocol.taut");
    let eb_src = fs::read_to_string(&eb_path).unwrap();
    let eb_base = eb_src.split("pub fn main() Int {").next().unwrap();

    // 1. Add a helper exposing `size_of[EffectBudget]()` plus full business-state checksum across
    //    BOTH the safe SIGKILL-cutpoint trace AND the reopen-bug trace.
    let probe_src = format!(
        "{eb_base}
pub pure fn pack_business_state(st EffectBudget) Int {{
    let eff_code = match st.effect_state {{
        EffNone => 0
        EffPending => 1
        EffDispatched => 2
        EffSucceeded => 3
        EffFailed => 4
        EffCancelled => 5
        EffUnknown => 6
    }}
    let rsv_code = match st.rsv_status {{
        RsvNone => 0
        RsvReserved => 1
        RsvCommitted => 2
        RsvReleased => 3
        RsvExpired => 4
    }}
    let set_bit = if st.rsv_settled {{ 1 }} else {{ 0 }}
    let w1 = st.worker_pc.get_or(1, 0)
    let w2 = st.worker_pc.get_or(2, 0)
    let p1 = st.available + st.rsv_hold * 1000 + st.ledger_sum * 100000
    let p2 = set_bit * 10000000 + eff_code * 20000000 + rsv_code * 200000000
    let p3 = (st.outbox.len() + st.settled_unmarked.len() * 10 + st.ledger.len() * 100 + st.business_winners.len() * 1000) * 1000000000
    let p4 = (w1 + w2 * 10 + st.active_attempt * 100 + st.attempt_seq * 1000) * 10000000000000
    p1 + p2 + p3 + p4
}}

pub pure fn eb_runtime_size() Int {{
    size_of[EffectBudget]() as Int
}}

pub pure fn replay_eb(init EffectBudget, evs List[EffectEvent]) Result[EffectBudget, EffectReject] {{
    var cur = init
    for ev in evs {{
        match cur.step(ev) {{
            Ok(nxt) => {{ cur = nxt }}
            Err(e) => {{ return Err(e) }}
        }}
    }}
    Ok(cur)
}}

pub pure fn replay_safe_checksum() Int {{
    let primary_item = pack_outbox(KIND_PRIMARY, 1, false, false)
    let r = replay_eb(
        init_eb_safe(),
        [
            CommitEffect,
            ClaimPending(1),
            WorkerConfirm(1),
            WorkerLookupAndDispatch(1),
            WorkerUpstreamComplete(1),
            FlushSettle(primary_item),
            CrashAfterSettleBeforeMark(primary_item),
            FlushSettle(primary_item),
            FlushMarkSettled(primary_item)
        ]
    )
    match r {{
        Ok(st) => pack_business_state(st)
        Err(_) => -1
    }}
}}

pub pure fn replay_reopen_bug_checksum() Int {{
    let cancel_item = pack_outbox(KIND_CANCEL, 0, false, true)
    let r = replay_eb(
        init_eb_reopen_bug(),
        [
            CommitEffect,
            ClaimPending(1),
            CancelEffect,
            FlushSettle(cancel_item),
            WorkerConfirm(1)
        ]
    )
    match r {{
        Ok(st) => pack_business_state(st)
        Err(_) => -2
    }}
}}

pub pure fn replay_generic_matches() Int {{
    let cancel_item = pack_outbox(KIND_CANCEL, 0, false, true)
    let r = ops.replay(
        init_eb_reopen_bug(),
        [
            CommitEffect,
            ClaimPending(1),
            CancelEffect,
            FlushSettle(cancel_item),
            WorkerConfirm(1)
        ]
    )
    match r {{
        Ok(st) => pack_business_state(st)
        Err(_) => -3
    }}
}}

pub fn main() Int {{
    discard print(eb_runtime_size())
    discard print(replay_safe_checksum())
    discard print(replay_reopen_bug_checksum())
    discard print(replay_generic_matches())
    eb_runtime_size()
}}
"
    );

    let tmp_path = repo_root.join(format!(
        "examples/protocols/.tmp_eb_ghost_erasure_{}.taut",
        std::process::id()
    ));
    fs::write(&tmp_path, &probe_src).unwrap();
    let prog = taut_pkg::load_package(&tmp_path, taut_pkg::LoadMode::Production)
        .expect("load ghost erasure probe");
    let _ = fs::remove_file(&tmp_path);

    let vrep = taut_verify::check_program(&prog);
    assert!(vrep.ok, "probe failed verification: {:?}", vrep.diagnostics);

    // 2. Shared-MIR ground-truth business state (where `ever_settled` IS live in MIR!).
    let mir = taut_mir::lower_program_to_mir(&prog);
    let mir_safe = taut_mir::eval_mir_fn(&mir, "replay_safe_checksum", &[])
        .expect("MIR eval replay_safe_checksum")
        .as_i64()
        .unwrap();
    let mir_reopen = taut_mir::eval_mir_fn(&mir, "replay_reopen_bug_checksum", &[])
        .expect("MIR eval replay_reopen_bug_checksum")
        .as_i64()
        .unwrap();
    assert!(mir_safe > 0 && mir_reopen > 0);

    // 3. Control program with `ever_settled` completely absent (16 fields) to compare exact layout.
    let mut control_prog = prog.clone();
    for item in &mut control_prog.items {
        if let taut_syntax::Item::Record(r) = item {
            if r.name == "EffectBudget" {
                r.fields.retain(|f| f.name != "ever_settled");
            }
        }
    }
    let control_field_names: Vec<String> = control_prog
        .items
        .iter()
        .find_map(|it| match it {
            taut_syntax::Item::Record(r) if r.name == "EffectBudget" => {
                Some(r.fields.iter().map(|f| f.name.clone()).collect())
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(control_field_names.len(), 16);
    assert!(!control_field_names.contains(&"ever_settled".to_string()));

    // 4. Cranelift JIT verification:
    //    - Runtime `RecordLayout` has 16 fields (exact match with control, no `ever_settled`)!
    //    - Spec-only `settled_reservation_never_reopens` is NOT compiled!
    //    - `size_of[EffectBudget]() == 128` (16 * 8 bytes, not 17 * 8 = 136)!
    //    - Replayed business state matches Shared-MIR bit-for-bit!
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&vrep.mir.infallible_casts),
            vrep.verified_hir(),
        )
        .expect("Cranelift JIT compile with ghost field");
        let jit_fields = jit
            .runtime_record_fields("EffectBudget")
            .expect("EffectBudget runtime layout");
        assert_eq!(
            jit_fields,
            control_field_names.as_slice(),
            "Cranelift JIT runtime layout must strip `ghost ever_settled` completely"
        );
        assert!(
            !jit.compiled_fns
                .iter()
                .any(|f| f == "settled_reservation_never_reopens"),
            "spec-only ghost-observing predicate must be erased from Cranelift JIT"
        );
        assert_eq!(jit.call_0("eb_runtime_size").unwrap(), 128);
        assert_eq!(jit.call_0("replay_safe_checksum").unwrap(), mir_safe);
        assert_eq!(jit.call_0("replay_reopen_bug_checksum").unwrap(), mir_reopen);
        assert_eq!(jit.call_0("replay_generic_matches").unwrap(), mir_reopen);
    }

    // 5. LLVM AOT verification:
    //    - Emitted LLVM IR allocates 16 slots (`taut_rc_alloc(..., i64 16)`), NOT 17!
    //    - Zero occurrences of `ever_settled` or `settled_reservation_never_reopens` in LLVM IR!
    //    - Native binary prints `128`, exact `mir_safe`, exact `mir_reopen`, and `live_objects=0`!
    let ir = emit_llvm_ir(&prog).expect("emit LLVM IR with ghost field");
    assert!(
        !ir.contains("ever_settled"),
        "ghost field `ever_settled` leaked into LLVM IR!"
    );
    assert!(
        !ir.contains("settled_reservation_never_reopens"),
        "spec-only ghost-observing predicate leaked into LLVM IR!"
    );
    let make_eb_idx = ir
        .find("define internal i64 @taut_fn_make_effect_budget(")
        .expect("find make_effect_budget in LLVM IR");
    let make_eb_slice = &ir[make_eb_idx..(make_eb_idx + 4096).min(ir.len())];
    assert!(
        make_eb_slice.contains("@taut_rc_alloc(") && make_eb_slice.contains(", i64 16)"),
        "expected EffectBudget LLVM allocation to use 16 runtime slots (erasing ever_settled), got:\n{}",
        make_eb_slice
    );
    assert!(
        !make_eb_slice.contains(", i64 17)"),
        "EffectBudget LLVM allocation must NOT allocate 17 slots!"
    );

    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!("taut_eb_ghost_aot_{}", std::process::id()));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("LLVM AOT run");
    let _ = fs::remove_file(&aot_bin);
    assert!(run.status.success(), "LLVM AOT binary failed");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let expected_lines = [
        "128".to_string(),
        mir_safe.to_string(),
        mir_reopen.to_string(),
    ];
    for expected in &expected_lines {
        assert!(
            stdout.lines().any(|l| l.trim() == expected),
            "LLVM AOT output missing `{expected}`:\n{stdout}"
        );
    }
    assert!(
        stdout.contains("main() => 128") && stdout.contains("live_objects=0"),
        "LLVM AOT return value or Perceus leak check failed:\n{stdout}"
    );

    // 6. Defense-in-depth: direct codegen on an unverified program that tries to read `st.ever_settled`
    //    in production `main()` MUST be rejected fail-closed by BOTH Cranelift JIT AND LLVM AOT!
    let illegal_src = format!(
        "{eb_base}
pub fn main() Int {{
    let st = init_eb_safe()
    if st.ever_settled {{ 1 }} else {{ 0 }}
}}
"
    );
    let bad_tmp = repo_root.join(format!(
        "examples/protocols/.tmp_eb_ghost_illegal_{}.taut",
        std::process::id()
    ));
    fs::write(&bad_tmp, &illegal_src).unwrap();
    let bad_prog = taut_pkg::load_package(&bad_tmp, taut_pkg::LoadMode::Production)
        .expect("load illegal ghost read");
    let _ = fs::remove_file(&bad_tmp);
    assert!(
        taut_codegen::JitProgram::compile(&bad_prog).is_err(),
        "Cranelift JIT must fail-closed on illegal production read of ghost field"
    );
    assert!(
        emit_llvm_ir(&bad_prog).is_err(),
        "LLVM AOT must fail-closed on illegal production read of ghost field"
    );
}
