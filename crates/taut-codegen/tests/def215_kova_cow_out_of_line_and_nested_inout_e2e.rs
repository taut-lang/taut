//! Permanent E2E & KIR Regression Suite for `DEF-215`:
//!   - `DEF-215a`: Nested `inout` mutation on uniquely-owned records (`self.ctx.clear_trap()`,
//!     `self.code.call2(..., self.ctx.raw_addr())`, `self.ctx.field = ...`) performs ZERO forced
//!     `rc_inc` before uniqueness, ZERO CoW clones (`mem.cow_count() == 0`), O(1) heap allocs over
//!     10,000 calls, and `live == 0` at `-O0` and `-O3`.
//!   - `DEF-215a` (unique local records): Non-escaping local records mutated via
//!     `inout_preserves_unique` methods (e.g. `Deque.push_back`/`pop_front`) emit ZERO CoW checks,
//!     while aliasing `inout` functions (`dst = src`) fail closed and still clone when shared.
//!   - `DEF-215b`: Multi-word records (`nwords >= 3`) emit shared out-of-line cold CoW clone
//!     helpers `@__kova_cow_clone_<Record>` placed in the shared helper unit (`FnKind::DropHelper`)
//!     rather than inline word-copy loops at every mutation site; shared (`RC >= 2`) parent/child
//!     controls MUST clone properly, preserve originals unchanged, and finish `live == 0` at
//!     `-O0` and `-O3`.
//!   - Null-guarded drops: `FieldStore` old-field drops and `emit_drop_managed_slot` guard drop
//!     calls behind inline `icmp.ne.i1` + `br.cold` null checks.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use taut_kova::{
    KirEmitOptions, KovaBuildOptions, build_test_harness_with_kova, emit_kir_from_mir,
    is_kova_available, prepare_ssa_mir_and_meta_for_kova,
};
use taut_syntax::{expand_program, parse_with_file_id};
use taut_verify::check_program;

fn load_and_prepare(src: &str, name: &str) -> (taut_mir::MirProgram, taut_kova::KovaProgramMeta) {
    let prog = if src.contains("import std.") {
        let dir = std::env::temp_dir().join(format!(
            "taut_def215_pkg_{}_{}",
            name,
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp pkg dir");
        let main_path = dir.join("main.taut");
        std::fs::write(&main_path, src).expect("write temp main.taut");
        let p = taut_pkg::load_package(&main_path, taut_pkg::LoadMode::Production)
            .unwrap_or_else(|e| panic!("load_package `{name}` failed: {e}"));
        let _ = std::fs::remove_dir_all(&dir);
        p
    } else {
        let mut p = parse_with_file_id(src, 0).expect("parse program");
        p.source_files = vec![format!("{name}.taut")];
        taut_syntax::virtual_std::resolve_virtual_std_imports(&mut p)
            .expect("resolve virtual std");
        expand_program(&mut p).expect("expand program");
        p
    };
    let report = check_program(&prog);
    assert!(
        report.ok,
        "program `{name}` must verify cleanly, got: {:?}",
        report.diagnostics
    );
    prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir")
}

fn emit_kir_text(src: &str, name: &str) -> String {
    let (mir, meta) = load_and_prepare(src, name);
    let opts = KirEmitOptions {
        module_name: name.to_string(),
        checked_overflow: true,
        meta: Some(meta),
        ..KirEmitOptions::default()
    };
    emit_kir_from_mir(&mir, &opts)
        .unwrap_or_else(|e| panic!("emit KIR for `{name}` failed: {e}"))
        .kir_text
}

fn extract_kir_fn<'a>(kir: &'a str, needle: &str) -> &'a str {
    let mut start = None;
    for (idx, _) in kir.match_indices("\nfn @") {
        let line_end = kir[idx + 1..].find('\n').map_or(kir.len(), |o| idx + 1 + o);
        let header = &kir[idx + 1..line_end];
        if header.contains(needle) {
            start = Some(idx + 1);
            break;
        }
    }
    let start = start.unwrap_or_else(|| panic!("function `{needle}` not found in KIR"));
    let rest = &kir[start..];
    let end = rest.find("\n}\n").map_or(rest.len(), |o| o + 3);
    &rest[..end]
}

fn parse_test_ok_metrics(stdout: &str) -> Vec<(usize, i64, i64, i64)> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("@@TAUT_TEST_OK ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() >= 4 {
                let idx = parts[0].parse().unwrap_or(0);
                let dt = parts[1].parse().unwrap_or(0);
                let allocs = parts[2].parse().unwrap_or(0);
                let live = parts[3].parse().unwrap_or(0);
                out.push((idx, dt, allocs, live));
            }
        }
    }
    out
}

fn run_kova_test_harness(
    src: &str,
    name: &str,
    opt_level: &str,
    trace_cow: bool,
    test_fns: &[&str],
) -> (Vec<(usize, i64, i64, i64)>, String, String) {
    let (mir, meta) = load_and_prepare(src, name);
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let exe_ext = if cfg!(windows) { ".exe" } else { "" };
    let out_path: PathBuf = std::env::temp_dir().join(format!(
        "taut_def215_harness_{}_{}_{}_{}{}",
        name,
        opt_level,
        std::process::id(),
        nonce,
        exe_ext
    ));
    let opts = KovaBuildOptions {
        module_name: format!("def215_h_{}_{}", name, opt_level),
        opt_level: opt_level.to_string(),
        checked_overflow: true,
        meta: Some(meta),
        ..KovaBuildOptions::default()
    };
    let syms: Vec<String> = test_fns.iter().map(|s| s.to_string()).collect();
    build_test_harness_with_kova(&mir, &out_path, &syms, &opts)
        .unwrap_or_else(|e| panic!("Kova test harness build `{name}` ({opt_level}) failed: {e}"));

    let mut cmd = Command::new(&out_path);
    if trace_cow {
        cmd.env("TAUT_TRACE_COW", "1");
    }
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("failed to run `{}`: {e}", out_path.display()));
    let _ = std::fs::remove_file(&out_path);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "Kova test harness `{name}` ({opt_level}) failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status
    );
    let metrics = parse_test_ok_metrics(&stdout);
    assert_eq!(
        metrics.len(),
        test_fns.len(),
        "expected {} @@TAUT_TEST_OK lines for `{name}` ({opt_level}), got:\n{stdout}",
        test_fns.len()
    );
    for (idx, _dt, _allocs, live) in &metrics {
        assert_eq!(
            *live, 0,
            "DEF-215 leak in `{name}` ({opt_level}) test #{idx}: live={live}\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
    }
    (metrics, stdout, stderr)
}

#[test]
fn def215a_nested_inout_unique_zero_cow_clones_and_zero_forced_rc_inc() {
    let src = r#"
import std.mem

record NativeCtx {
    trap_code Int
    fuel Int
    addr Int
    tag Int
}

impl NativeCtx {
    fn clear_trap(inout self) {
        self.trap_code = 0
    }

    fn raw_addr(inout self) Int {
        self.addr
    }
}

record Code {
    base Int
    len Int
    flags Int
}

impl Code {
    fn call2(self, a Int, b Int, ctx_addr Int) Int {
        a + b + ctx_addr + self.base
    }
}

record Instance {
    ctx NativeCtx
    code Code
    items List[Int]
    globals Int
    epoch Int
}

impl Instance {
    fn call2_u64(inout self, a Int, b Int) Int {
        self.ctx.clear_trap()
        let r = self.code.call2(a, b, self.ctx.raw_addr())
        self.epoch = self.epoch + 1
        r
    }

    fn bump_ctx(inout self, delta Int) Int {
        self.ctx.fuel = self.ctx.fuel + delta
        self.ctx.fuel
    }
}

fn test_unique_nested_inout_zero_cow() {
    var inst = Instance {
        ctx = NativeCtx { trap_code = 7, fuel = 100, addr = 11, tag = 3 },
        code = Code { base = 5, len = 64, flags = 1 },
        items = [1, 2, 3],
        globals = 9,
        epoch = 0,
    }
    let c0 = mem.cow_count()
    var sum = 0
    var i = 0
    while i < 10000 {
        sum = sum + inst.call2_u64(i, 2)
        discard inst.bump_ctx(1)
        i = i + 1
    }
    let c1 = mem.cow_count()
    assert c1 - c0 == 0
    assert inst.epoch == 10000
    assert inst.ctx.trap_code == 0
    assert inst.ctx.fuel == 10100
    assert sum == 10000 * 9999 / 2 + 10000 * (2 + 11 + 5)
}

fn main() Int {
    test_unique_nested_inout_zero_cow()
    0
}
"#;

    // 1. Structural KIR checks:
    //    - `call2_u64` MUST NOT emit `@kova_taut_rec_rc_inc` before uniqueness checks.
    //    - Multi-word records (`NativeCtx`, `Instance`) MUST call out-of-line `@__kova_cow_clone_*`.
    //    - `FieldStore` old-field drops MUST be null-guarded via `br.cold`.
    let kir = emit_kir_text(src, "def215a_nested_inout");
    let call2_fn = extract_kir_fn(&kir, "Instance__call2_u64");
    // Every `@kova_taut_rec_rc_inc` inside `call2_u64` MUST live strictly inside a cold
    // `mo_sh_*` shared-fallback block (NEVER unconditionally on the unique hot path!),
    // and `self` (`Instance`) MUST mutate in-place without cloning across `self.code` borrow!
    let mut cur_blk = "";
    for line in call2_fn.lines() {
        let t = line.trim();
        if t.ends_with(':') {
            cur_blk = t;
        } else if t.contains("@kova_taut_rec_rc_inc(") {
            assert!(
                cur_blk.starts_with("mo_sh_"),
                "DEF-215a regression: `call2_u64` emitted `@kova_taut_rec_rc_inc` outside cold `mo_sh_*` block (in `{cur_blk}`):\n{call2_fn}"
            );
        }
    }
    assert!(
        call2_fn.contains("mo_uniq_") && !call2_fn.contains("@__kova_cow_clone_Instance("),
        "DEF-215a regression: `call2_u64` must move out unique `self.ctx` via `mo_uniq_` and update `self` in-place (0 `Instance` clones):\n{call2_fn}"
    );
    assert!(
        kir.contains("fn @__kova_cow_clone_"),
        "DEF-215b regression: multi-word records must emit shared `@__kova_cow_clone_*` helpers"
    );
    assert!(
        call2_fn.contains("@__kova_cow_clone_NativeCtx(")
            && !call2_fn.contains("@kova_taut_alloc_words("),
        "DEF-215b regression: `call2_u64` must call out-of-line `@__kova_cow_clone_*` rather than inline `@kova_taut_alloc_words` loops:\n{call2_fn}"
    );
    assert!(
        call2_fn.contains("fdrop_") && call2_fn.contains("br.cold"),
        "DEF-215 regression: `FieldStore` old-field drop in `call2_u64` must be null-guarded via `br.cold`:\n{call2_fn}"
    );

    if !is_kova_available() {
        return;
    }

    // 2. Runtime verification at -O0 and -O3:
    //    - 10,000 nested `inout` calls MUST trigger 0 CoW clones, O(1) total allocs, and live == 0!
    for opt in ["O0", "O3"] {
        let (metrics, stdout, stderr) = run_kova_test_harness(
            src,
            "def215a_nested_inout",
            opt,
            true,
            &["test_unique_nested_inout_zero_cow"],
        );
        let (_idx, _dt, allocs, live) = metrics[0];
        assert_eq!(live, 0, "expected live=0 at -{opt}");
        assert!(
            allocs <= 20,
            "DEF-215a regression at -{opt}: 10,000 unique nested-inout calls allocated {allocs} objects (expected O(1) <= 20; forced CoW clone?)\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stderr.trim().is_empty(),
            "DEF-215a regression at -{opt}: unexpected TAUT_TRACE_COW output:\n{stderr}"
        );
    }
}

#[test]
fn def215b_shared_parent_and_child_aliasing_controls_clone_out_of_line_zero_leak() {
    let src = r#"
record NativeCtx {
    trap_code Int
    fuel Int
    addr Int
    tag Int
}

impl NativeCtx {
    fn clear_trap(inout self) {
        self.trap_code = 0
    }

    fn raw_addr(inout self) Int {
        self.addr
    }
}

record Code {
    base Int
    len Int
    flags Int
}

impl Code {
    fn call2(self, a Int, b Int, ctx_addr Int) Int {
        a + b + ctx_addr + self.base
    }
}

record Instance {
    ctx NativeCtx
    code Code
    items List[Int]
    globals Int
    epoch Int
}

impl Instance {
    fn call2_u64(inout self, a Int, b Int) Int {
        self.ctx.clear_trap()
        let r = self.code.call2(a, b, self.ctx.raw_addr())
        self.epoch = self.epoch + 1
        r
    }
}

record Pair {
    a Int
    b Int
    tag Int
}

fn test_shared_parent_clone() {
    var inst = Instance {
        ctx = NativeCtx { trap_code = 7, fuel = 100, addr = 11, tag = 3 },
        code = Code { base = 5, len = 64, flags = 1 },
        items = [10, 20],
        globals = 9,
        epoch = 0,
    }
    // Share parent (`RC == 2`): mutating `inst` MUST clone `Instance` and `NativeCtx` + `List`!
    let orig = inst
    let r = inst.call2_u64(3, 4)
    inst.ctx.fuel = 999
    inst.items.push(30)
    inst.globals = 77

    assert r == 3 + 4 + 11 + 5
    // Mutated copy sees all updates:
    assert inst.epoch == 1
    assert inst.ctx.trap_code == 0
    assert inst.ctx.fuel == 999
    assert inst.items.len() == 3
    assert inst.items[2] == 30
    assert inst.globals == 77
    // Original shared parent is completely untouched:
    assert orig.epoch == 0
    assert orig.ctx.trap_code == 7
    assert orig.ctx.fuel == 100
    assert orig.items.len() == 2
    assert orig.items[0] == 10
    assert orig.items[1] == 20
    assert orig.globals == 9
}

fn test_shared_child_clone() {
    var inst = Instance {
        ctx = NativeCtx { trap_code = 9, fuel = 200, addr = 22, tag = 4 },
        code = Code { base = 1, len = 16, flags = 0 },
        items = [5],
        globals = 2,
        epoch = 0,
    }
    // Share ONLY child `ctx` (`inst` is unique, `inst.ctx` has `RC == 2`):
    let saved_ctx = inst.ctx
    let r = inst.call2_u64(1, 2)
    inst.ctx.fuel = 555

    assert r == 1 + 2 + 22 + 1
    assert inst.epoch == 1
    assert inst.ctx.trap_code == 0
    assert inst.ctx.fuel == 555
    assert saved_ctx.trap_code == 9
    assert saved_ctx.fuel == 200
}

fn test_same_field_swap_safety() {
    var p = Pair { a = 10, b = 20, tag = 1 }
    p = Pair { ..p, a = p.b, b = p.a }
    assert p.a == 20
    assert p.b == 10
    assert p.tag == 1
}

fn main() Int {
    test_shared_parent_clone()
    test_shared_child_clone()
    test_same_field_swap_safety()
    0
}
"#;

    let kir = emit_kir_text(src, "def215b_shared_controls");
    // Ensure both scalar-only (`NativeCtx`) and RC-bearing (`Instance`, with `%skip` param)
    // out-of-line CoW clone helpers are generated cleanly.
    assert!(
        kir.contains("fn @__kova_cow_clone_Instance(ptr<as0>, i64) -> (ptr<as0>) cc(c)"),
        "expected 2-arg RC-bearing `@__kova_cow_clone_Instance` helper in KIR"
    );
    assert!(
        kir.contains("fn @__kova_cow_clone_NativeCtx(ptr<as0>) -> (ptr<as0>) cc(c)"),
        "expected 1-arg pure-scalar `@__kova_cow_clone_NativeCtx` helper in KIR"
    );

    if !is_kova_available() {
        return;
    }

    for opt in ["O0", "O3"] {
        let _ = run_kova_test_harness(
            src,
            "def215b_shared_controls",
            opt,
            false,
            &[
                "test_shared_parent_clone",
                "test_shared_child_clone",
                "test_same_field_swap_safety",
            ],
        );
    }
}

#[test]
fn def215a_unique_local_record_across_inout_methods_and_aliasing_negative_control() {
    let src = r#"
import std.mem

record Deque {
    buf List[Int]
    head Int
    tail Int
    cap Int
    len Int
}

impl Deque {
    fn new(cap Int) Deque {
        var b List[Int] = []
        var i = 0
        while i < cap {
            b.push(0)
            i = i + 1
        }
        Deque { buf = b, head = 0, tail = 0, cap = cap, len = 0 }
    }

    fn push_back(inout self, v Int) {
        if self.len < self.cap {
            self.buf[self.tail] = v
            let nt = self.tail + 1
            if nt == self.cap {
                self.tail = 0
            } else {
                self.tail = nt
            }
            self.len = self.len + 1
        }
    }

    fn pop_front(inout self) Int {
        if self.len == 0 {
            return -1
        }
        let v = self.buf[self.head]
        let nh = self.head + 1
        if nh == self.cap {
            self.head = 0
        } else {
            self.head = nh
        }
        self.len = self.len - 1
        v
    }
}

fn replace_deque(inout dst Deque, src Deque) {
    dst = src
}

fn test_unique_local_deque_elides_cow_check() {
    var dq = Deque.new(16)
    let c0 = mem.cow_count()
    var sum = 0
    var i = 0
    while i < 1000 {
        dq.push_back(i)
        sum = sum + dq.pop_front()
        i = i + 1
    }
    assert mem.cow_count() - c0 == 0
    assert sum == 1000 * 999 / 2
    assert dq.len == 0
}

fn test_aliasing_replace_deque_fails_closed_and_clones() {
    var saved = Deque.new(8)
    saved.push_back(42)
    var dq = Deque.new(8)
    // `replace_deque` overwrites `dst = src`, aliasing `dq` with `saved`!
    replace_deque(dq, saved)
    dq.push_back(99)
    let first_dq = dq.pop_front()
    let second_dq = dq.pop_front()
    assert first_dq == 42
    assert second_dq == 99
    assert dq.len == 0
    // `saved` MUST remain untouched!
    assert saved.len == 1
    assert saved.pop_front() == 42
}

fn main() Int {
    test_unique_local_deque_elides_cow_check()
    test_aliasing_replace_deque_fails_closed_and_clones()
    0
}
"#;

    let kir = emit_kir_text(src, "def215a_unique_deque");
    let uniq_fn = extract_kir_fn(&kir, "test_unique_local_deque_elides_cow_check");
    assert!(
        !uniq_fn.contains("rclone_slow_") && !uniq_fn.contains("@__kova_cow_clone_"),
        "DEF-215a regression: unique local `dq` mutated only via `inout_preserves_unique` methods must elide CoW uniqueness checks:\n{uniq_fn}"
    );
    let alias_fn = extract_kir_fn(&kir, "test_aliasing_replace_deque_fails_closed_and_clones");
    assert!(
        alias_fn.contains("@__kova_cow_clone_Deque("),
        "DEF-215a soundness: `replace_deque` overwrites `dst = src`, so caller MUST retain CoW uniqueness check on `dq`:\n{alias_fn}"
    );

    if !is_kova_available() {
        return;
    }

    for opt in ["O0", "O3"] {
        let _ = run_kova_test_harness(
            src,
            "def215a_unique_deque",
            opt,
            false,
            &[
                "test_unique_local_deque_elides_cow_check",
                "test_aliasing_replace_deque_fails_closed_and_clones",
            ],
        );
    }
}

#[test]
fn def215b_split_kir_places_cow_clone_helpers_in_shared_drop_unit() {
    let kir_sample = r#"module "split_cow_clone_test"
extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)
extern fn @kova_taut_rec_rc_inc(ptr<as0>) -> () cc(c)

fn @pkg_a__mutate(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %p):
    %c = call.ptr<as0> @__kova_cow_clone_BigRec(%p, %z)
    ret %c
}

fn @pkg_b__mutate(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %p):
    %c = call.ptr<as0> @__kova_cow_clone_BigRec(%p, %z)
    ret %c
}

fn @__kova_cow_clone_BigRec(ptr<as0>, i64) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %src, i64 %skip):
    %nw = const.i64 4
    %dst = call.ptr<as0> @kova_taut_alloc_words(%nw)
    ret %dst
}
"#;
    let mut pkg_map = BTreeMap::new();
    pkg_map.insert("pkg_a__mutate".to_string(), 1u32);
    pkg_map.insert("pkg_b__mutate".to_string(), 2u32);
    let mut pkg_buckets = BTreeMap::new();
    pkg_buckets.insert(1u32, "pkg_a".to_string());
    pkg_buckets.insert(2u32, "pkg_b".to_string());
    let units = taut_kova::split::split_kir_by_package(
        kir_sample,
        "split_cow_clone_test",
        &pkg_map,
        &pkg_buckets,
        0,
    )
    .expect("expected split_kir_by_package to split into multiple units");
    let mut def_count = 0usize;
    let mut shared_has_def = false;
    let mut caller_externs = 0usize;
    for u in &units {
        if u.kir_text.contains("fn @__kova_cow_clone_BigRec(")
            && !u.kir_text.contains("extern fn @__kova_cow_clone_BigRec(")
        {
            def_count += 1;
            if u.bucket.contains("drop") {
                shared_has_def = true;
            }
        }
        if u.kir_text.contains("extern fn @__kova_cow_clone_BigRec(") {
            caller_externs += 1;
        }
    }
    assert_eq!(def_count, 1, "expected exactly 1 definition of `@__kova_cow_clone_BigRec` across split units");
    assert!(shared_has_def, "expected `@__kova_cow_clone_BigRec` to reside in the shared drop helper unit");
    assert_eq!(caller_externs, 2, "expected both caller package units to declare `extern fn @__kova_cow_clone_BigRec`");
}
