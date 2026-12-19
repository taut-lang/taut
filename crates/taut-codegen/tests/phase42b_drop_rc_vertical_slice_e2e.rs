//! Phase 4.2b Single-Authority Drop/RC Vertical Slice — Fault-Injection & 3-Backend E2E Suite.
//!
//! Runs in BOTH debug and `--release` builds, proving:
//! 1. **MIR plan verifier (`taut_mir::verify_mir_rc_plan`)** rejects injected double-drop,
//!    double-move / use-after-move, leaked `FreshOwned`, and custom-`Drop`-enum move-out faults.
//! 2. **LLVM emitted-IR verifier (`taut_llvm::verify_emitted_llvm_rc_balance`)** rejects injected
//!    double-dec, use-after-dec, and post-terminator drop faults on real lowered LLVM IR.
//! 3. **Kova emitted-KIR verifier (`taut_kova::verify_emitted_kir_rc_balance`)** rejects injected
//!    double-drop, use-after-drop, and post-return drop faults on real lowered Kova KIR.
//! 4. **Canonical `VerifiedHir::drop_impls` -> `MirProgram::drop_impls` -> ALL 3 Backends**
//!    (LLVM AOT, Cranelift JIT, AND Kova) execute custom `ops.Drop` on scalar & nested records,
//!    generic records, `D-76` aggregated inherent drops, custom-`Drop` enums (unit + payload
//!    variants & moving matches), critical-edge branches, loops with `break`/`continue`,
//!    `Result`/`?`, closures, and COW containers identically with **`live=0`**!

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use taut_codegen::JitProgram;
use taut_kova::{
    KirEmitOptions, KovaBuildOptions, build_test_harness_with_kova, compile_mir_with_kova,
    emit_kir_from_mir, is_kova_available, prepare_ssa_mir_and_meta_for_kova,
    verify_emitted_kir_rc_balance,
};
use taut_llvm::llvm_aot::{
    BuildOptions, compile_with_options, emit_llvm_ir_with_build_options,
};
use taut_llvm::verify_emitted_llvm_rc_balance;
use taut_mir::rc_analysis::{
    ConsumeSite, MirRcPlan, SlotOwnership, ValOwnership, verify_mir_rc_plan,
};
use taut_mir::{MirInst, MirVal, lower_program_to_ssa_mir};
use taut_pkg::{LoadMode, load_package};
use taut_syntax::parse;
use taut_verify::check_program;

static JIT_LOCK: Mutex<()> = Mutex::new(());

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_phase42b_{tag}_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

/// 1. MIR plan verifier fault injection (`taut_mir::verify_mir_rc_plan`).
#[test]
fn phase42b_mir_rc_plan_verifier_rejects_injected_faults() {
    let src = r#"
pub trait Drop {
    fn drop(inout self)
}

enum Tok {
    Val(Int, List[Int])
    Unit
}

impl Drop for Tok {
    fn drop(inout self) {
        match self {
            Val(_, _) => {}
            Unit => {}
        }
    }
}

pub fn sample_fn(flag Bool) Int {
    let t = if flag { Tok.Val(10, [1, 2]) } else { Tok.Unit }
    match t {
        Val(x, xs) => x + len(xs)
        Unit => 0
    }
}
"#;
    let prog = parse(src).expect("parse MIR FI fixture");
    let rep = check_program(&prog);
    assert!(rep.ok, "MIR FI fixture must verify: {:?}", rep.diagnostics);
    assert!(
        rep.mir.hir.drop_impls.contains_key("Tok")
            && rep.mir.hir.drop_impls["Tok"].is_enum,
        "VerifiedHir::drop_impls must record custom-Drop enum `Tok`"
    );

    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        rep.verified_hir(),
        |_| Ok(()),
    )
    .expect("prepare_program_for_codegen_with_hir");
    let mut hints = rep.mir.to_mir_hints();
    hints.drop_impls = prepared.drop_impls.clone();
    let mir = lower_program_to_ssa_mir(&prepared.program, &hints);
    assert!(
        mir.custom_drop_enum_types().contains("Tok"),
        "MirProgram::custom_drop_enum_types must propagate `Tok`"
    );

    let mfn = mir
        .functions
        .iter()
        .find(|f| f.name == "sample_fn")
        .expect("sample_fn in MIR");
    let reachable: Vec<usize> = (0..mfn.blocks.len()).collect();

    // Locate an `EnumFieldLoad` and a `FreshOwned`-eligible `AllocEnum` / `AllocList` in `sample_fn`.
    let mut alloc_val: Option<(u32, usize, MirVal)> = None;
    let mut enum_load: Option<(MirVal, MirVal)> = None;
    for bb in &mfn.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::AllocList { dst, .. } if alloc_val.is_none() => {
                    alloc_val = Some((bb.id.0, ii, *dst));
                }
                MirInst::EnumFieldLoad {
                    dst,
                    target,
                    index,
                    ..
                } if enum_load.is_none() && *index == 1 => {
                    enum_load = Some((*dst, *target));
                }
                _ => {}
            }
        }
    }
    let (alloc_bb, alloc_ii, v_alloc) = alloc_val.expect("AllocList in sample_fn");
    let (el_dst, el_target) = enum_load.expect("EnumFieldLoad in sample_fn");

    // Baseline valid plan: single inline drop for `v_alloc` -> MUST PASS!
    let mut clean = MirRcPlan::default();
    clean.val_ownership.insert(v_alloc, ValOwnership::FreshOwned);
    clean
        .drops_before_term
        .entry(alloc_bb)
        .or_default()
        .push(v_alloc);
    verify_mir_rc_plan(mfn, &reachable, &clean)
        .expect("clean baseline MirRcPlan must pass verify_mir_rc_plan");

    // Fault A: Double-drop (`drops_after_inst` + `drops_before_term` on same `FreshOwned` val).
    let mut double_drop = clean.clone();
    double_drop
        .drops_after_inst
        .entry((alloc_bb, alloc_ii))
        .or_default()
        .push(v_alloc);
    let errs = verify_mir_rc_plan(mfn, &reachable, &double_drop)
        .expect_err("injected MIR double-drop MUST fail closed");
    assert!(
        errs.iter().any(|e| e.message.contains("double-drop")),
        "expected MIR double-drop diagnostic, got: {errs:?}"
    );

    // Fault B: Use-after-move / double-move (moving `v_alloc` twice).
    let mut double_move = MirRcPlan::default();
    double_move
        .val_ownership
        .insert(v_alloc, ValOwnership::FreshOwned);
    double_move
        .move_sites
        .insert((ConsumeSite::Inst(alloc_bb, alloc_ii, 0), v_alloc));
    double_move
        .move_sites
        .insert((ConsumeSite::Inst(alloc_bb, alloc_ii, 1), v_alloc));
    let errs = verify_mir_rc_plan(mfn, &reachable, &double_move)
        .expect_err("injected MIR double-move MUST fail closed");
    assert!(
        errs.iter().any(|e| e.message.contains("double-move")),
        "expected MIR double-move diagnostic, got: {errs:?}"
    );

    // Fault C: Leaked `FreshOwned` (neither moved, spilled, nor dropped).
    let mut leaked = MirRcPlan::default();
    leaked
        .val_ownership
        .insert(v_alloc, ValOwnership::FreshOwned);
    let errs = verify_mir_rc_plan(mfn, &reachable, &leaked)
        .expect_err("injected leaked FreshOwned MUST fail closed");
    assert!(
        errs.iter().any(|e| e.message.contains("neither moved")),
        "expected MIR leak diagnostic, got: {errs:?}"
    );

    // Fault D: Illegal moving-enum load on custom-Drop enum (or non-FreshOwned target / dst).
    let mut bad_enum_move = MirRcPlan::default();
    bad_enum_move
        .val_ownership
        .insert(el_dst, ValOwnership::Borrowed);
    bad_enum_move
        .val_ownership
        .insert(el_target, ValOwnership::Borrowed);
    bad_enum_move
        .slot_ownership
        .insert("t".to_string(), SlotOwnership::BorrowedParamRc);
    bad_enum_move.moving_enum_loads.insert(el_dst);
    let errs = verify_mir_rc_plan(mfn, &reachable, &bad_enum_move)
        .expect_err("injected invalid moving_enum_loads MUST fail closed");
    assert!(
        errs.iter().any(|e| e.message.contains("moving_enum_loads")),
        "expected MIR moving_enum_loads diagnostic, got: {errs:?}"
    );
}

/// 2 & 3. Real-IR Fault Injection on BOTH LLVM IR (`verify_emitted_llvm_rc_balance`)
/// and Kova KIR (`verify_emitted_kir_rc_balance`) from the EXACT SAME Taut program!
#[test]
fn phase42b_llvm_and_kova_emitted_ir_verifiers_reject_injected_faults() {
    let src = r#"
pub trait Drop {
    fn drop(inout self)
}

record Boxed {
    tag Int
    items List[Int]
}

impl Drop for Boxed {
    fn drop(inout self) {
        self.tag = 0
    }
}

pub fn work(flag Bool) Int {
    var xs = [10, 20, 30]
    if flag {
        xs.push(40)
    } else {
        xs.push(50)
    }
    let b = Boxed { tag = 3, items = xs }
    b.tag + len(b.items)
}

pub fn main() Int {
    work(true) + work(false)
}
"#;
    let prog = parse(src).expect("parse dual IR FI program");
    let rep = check_program(&prog);
    assert!(rep.ok, "dual IR FI program must verify: {:?}", rep.diagnostics);

    // --- A. LLVM IR emitted verifier ---
    let mut llvm_opts = BuildOptions {
        opt_level: "O0".into(),
        ..Default::default()
    };
    llvm_opts.apply_verified_mir(&rep.mir);
    let llvm_ir = emit_llvm_ir_with_build_options(&prog, &llvm_opts)
        .expect("emit LLVM IR for phase42b fault injection");
    verify_emitted_llvm_rc_balance(&llvm_ir)
        .expect("clean emitted LLVM IR must pass verify_emitted_llvm_rc_balance");

    let work_start = llvm_ir
        .find("define internal i64 @taut_fn_work(")
        .expect("@taut_fn_work in LLVM IR");
    let work_end = llvm_ir[work_start..]
        .find("\n}\n")
        .map_or(llvm_ir.len(), |o| work_start + o + 3);
    let work_llvm = &llvm_ir[work_start..work_end];

    let dec_line_idx = work_llvm
        .lines()
        .position(|l| l.contains("@__tn_rc_dec(") || l.contains("@taut_rc_dec("))
        .expect("rc_dec call in @taut_fn_work LLVM IR");
    let dec_line = work_llvm.lines().nth(dec_line_idx).unwrap();
    let dec_reg = dec_line
        .split("rc_dec(i64 ")
        .nth(1)
        .and_then(|s| s.split(')').next())
        .expect("rc_dec i64 reg")
        .trim();

    // LLVM Fault 1: duplicate rc_dec
    {
        let mut ls: Vec<String> = work_llvm.lines().map(String::from).collect();
        ls.insert(dec_line_idx + 1, dec_line.to_string());
        let bad = ls.join("\n") + "\n";
        let err = verify_emitted_llvm_rc_balance(&bad)
            .expect_err("injected LLVM duplicate rc_dec MUST fail closed");
        assert!(err.contains("double-dec"), "expected double-dec, got: {err}");
    }
    // LLVM Fault 2: use-after-dec (`rc_inc` on decremented reg)
    {
        let mut ls: Vec<String> = work_llvm.lines().map(String::from).collect();
        ls.insert(
            dec_line_idx + 1,
            format!("  call void @__tn_rc_inc(i64 {dec_reg})"),
        );
        let bad = ls.join("\n") + "\n";
        let err = verify_emitted_llvm_rc_balance(&bad)
            .expect_err("injected LLVM use-after-dec MUST fail closed");
        assert!(
            err.contains("use-after-dec"),
            "expected use-after-dec, got: {err}"
        );
    }
    // LLVM Fault 3: post-terminator drop (after `ret i64`)
    {
        let ret_idx = work_llvm
            .lines()
            .position(|l| l.trim().starts_with("ret i64 "))
            .expect("ret i64 in @taut_fn_work LLVM IR");
        let mut ls: Vec<String> = work_llvm.lines().map(String::from).collect();
        ls.insert(ret_idx + 1, dec_line.to_string());
        let bad = ls.join("\n") + "\n";
        let err = verify_emitted_llvm_rc_balance(&bad)
            .expect_err("injected LLVM post-terminator drop MUST fail closed");
        assert!(
            err.contains("post-terminator"),
            "expected post-terminator, got: {err}"
        );
    }

    // --- B. Kova KIR emitted verifier ---
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None)
        .expect("prepare Kova MIR for phase42b fault injection");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "phase42b_dual_fi".into(),
            checked_overflow: true,
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit Kova KIR")
    .kir_text;
    verify_emitted_kir_rc_balance(&kir)
        .expect("clean emitted Kova KIR must pass verify_emitted_kir_rc_balance");

    let kw_start = kir
        .find("fn @taut_fn_work(")
        .expect("@taut_fn_work in Kova KIR");
    let kw_end = kir[kw_start..]
        .find("\n}\n")
        .map_or(kir.len(), |o| kw_start + o + 3);
    let work_kir = &kir[kw_start..kw_end];

    let kdrop_idx = work_kir
        .lines()
        .position(|l| l.contains("@__kova_drop_rec_Boxed("))
        .expect("@__kova_drop_rec_Boxed in @taut_fn_work KIR");
    let kdrop_line = work_kir.lines().nth(kdrop_idx).unwrap();
    let kdrop_reg = kdrop_line
        .split("@__kova_drop_rec_Boxed(")
        .nth(1)
        .and_then(|s| s.split(')').next())
        .expect("drop reg")
        .trim();

    // Kova Fault 1: duplicate drop
    {
        let mut ls: Vec<String> = work_kir.lines().map(String::from).collect();
        ls.insert(kdrop_idx + 1, kdrop_line.to_string());
        let bad = ls.join("\n") + "\n";
        let err = verify_emitted_kir_rc_balance(&bad)
            .expect_err("injected Kova duplicate drop MUST fail closed");
        assert!(
            err.contains("double-drop"),
            "expected double-drop, got: {err}"
        );
    }
    // Kova Fault 2: use-after-drop
    {
        let mut ls: Vec<String> = work_kir.lines().map(String::from).collect();
        ls.insert(
            kdrop_idx + 1,
            format!("    %_uaf = load.i64 {kdrop_reg}, align 8"),
        );
        let bad = ls.join("\n") + "\n";
        let err = verify_emitted_kir_rc_balance(&bad)
            .expect_err("injected Kova use-after-drop MUST fail closed");
        assert!(
            err.contains("use-after-release"),
            "expected use-after-release, got: {err}"
        );
    }
    // Kova Fault 3: post-return drop
    {
        let ret_idx = work_kir
            .lines()
            .position(|l| l.trim().starts_with("ret "))
            .expect("ret in @taut_fn_work KIR");
        let mut ls: Vec<String> = work_kir.lines().map(String::from).collect();
        ls.insert(ret_idx + 1, kdrop_line.to_string());
        let bad = ls.join("\n") + "\n";
        let err = verify_emitted_kir_rc_balance(&bad)
            .expect_err("injected Kova post-return drop MUST fail closed");
        assert!(
            err.contains("post-terminator"),
            "expected post-terminator, got: {err}"
        );
    }
}

/// 4. Complete 3-Backend E2E Parity (LLVM AOT, Cranelift JIT, AND Kova) with `live=0`!
///
/// Covers:
/// - Custom `ops.Drop` on scalar-only records, nested COW/record structs, generic records,
///   and `D-76` aggregated inherent `impl ops.Drop for AggHandle {}`
/// - Custom `ops.Drop` on enums (BOTH unit variants AND payload variants) + moving matches
/// - Critical-edge branches, loops with reassignments & `break`/`continue`, `Result`/`?`,
///   closures capturing COW values, and `List[CustomDrop]` / `Option[CustomDrop]` / `Result[CustomDrop, Text]`!
#[test]
fn phase42b_three_backend_drop_rc_parity_live_zero() {
    let src = r#"
import std.core as ops

// 1. Record with scalar-only fields + AtomicInt counter handle (custom Drop)
record ScalarGuard {
    weight Int
    log AtomicInt
}

impl ops.Drop for ScalarGuard {
    pub fn drop(inout self) {
        discard self.log.fetch_add(self.weight, 0)
        self.weight = 0
    }
}

// 2. D-76 aggregated inherent `impl ops.Drop for AggHandle {}` + nested COW `Bytes`
record AggHandle {
    bonus Int
    buf Bytes
    log AtomicInt
}

impl AggHandle {
    pub fn drop(inout self) {
        discard self.log.fetch_add(self.bonus + self.buf.len(), 0)
    }
}

impl ops.Drop for AggHandle {}

// 3. Generic record with `impl[T] ops.Drop for BoxGuard[T]`
record BoxGuard[T] {
    val T
    tag Int
    log AtomicInt
}

impl[T] ops.Drop for BoxGuard[T] {
    pub fn drop(inout self) {
        discard self.log.fetch_add(self.tag, 0)
    }
}

// 4. Custom-Drop Enum with BOTH payload variants AND unit variant + moving match
enum Resource {
    Active(Int, AtomicInt, List[Int]),
    Closed(AtomicInt),
    Idle,
}

impl ops.Drop for Resource {
    pub fn drop(inout self) {
        match self {
            Active(code, log, xs) => {
                discard log.fetch_add(code + len(xs), 0)
            }
            Closed(log) => {
                discard log.fetch_add(3, 0)
            }
            Idle => {}
        }
    }
}

fn make_active(code Int, log AtomicInt) Resource {
    Resource.Active(code, log, [1, 2, 3])
}

fn try_step(fail Bool, log AtomicInt) Result[Int, Text] {
    let g = ScalarGuard { weight = 11, log = log }
    if fail {
        return Err("boom")
    }
    Ok(g.weight)
}

fn run_try_chain(fail Bool, log AtomicInt) Result[Int, Text] {
    let a = try_step(false, log)?
    let b = try_step(fail, log)?
    Ok(a + b)
}

fn run_loop_and_branches(log AtomicInt) Int {
    var acc = 0
    var i = 0
    while i < 5 {
        i += 1
        let g = ScalarGuard { weight = 2, log = log }
        if i == 2 {
            continue
        }
        if i == 4 {
            acc += g.weight
            break
        }
        acc += g.weight
    }
    // Iterations 1, 2, 3, 4 each create & drop ScalarGuard(2) => +8 to log; acc = 2 + 2 + 2 = 6.
    acc
}

fn run_containers_and_closures(log AtomicInt) Int {
    // List[ScalarGuard] drop must invoke ScalarGuard::drop on every element!
    var gs List[ScalarGuard] = []
    gs.push(ScalarGuard { weight = 5, log = log })
    gs.push(ScalarGuard { weight = 7, log = log })

    // Option[ScalarGuard] drop must invoke ScalarGuard::drop!
    let opt Option[ScalarGuard] = Some(ScalarGuard { weight = 13, log = log })
    let opt_w = match opt {
        Some(g) => g.weight
        None => 0
    }

    // D-76 aggregated drop with COW Bytes
    var b = Bytes.new()
    b.push(65u8)
    b.push(66u8)
    let ah = AggHandle { bonus = 10, buf = b, log = log }

    // Generic BoxGuard[Int] and BoxGuard[Text]
    let bi BoxGuard[Int] = BoxGuard { val = 99, tag = 17, log = log }
    let bt BoxGuard[Text] = BoxGuard { val = "hello", tag = 19, log = log }

    // Closure capturing COW List[Int]
    let captured = [10, 20, 30]
    let f = |x Int| x + len(captured)
    let cl_res = f(bi.val) + len(bt.val) + ah.bonus + opt_w + len(gs)
    // Drops on exit: gs (+5+7=12), opt (+13), ah (+10+2=12), bi (+17), bt (+19) => +73 to log.
    cl_res
}

fn run_custom_drop_enum(log AtomicInt) Int {
    var obs = 0
    {
        let r1 = Resource.Active(50, log, [1, 2])
        let r2 = Resource.Closed(log)
        let r3 = Resource.Idle
        match r1 { Active(_, _, _) => {} Closed(_) => { return -1 } Idle => { return -2 } }
        match r2 { Closed(_) => {} Active(_, _, _) => { return -3 } Idle => { return -4 } }
        match r3 { Idle => {} Active(_, _, _) => { return -5 } Closed(_) => { return -6 } }
    }
    // After block 1: r1 (+52), r2 (+3), r3 (+0) => +55
    {
        let r4 = Resource.Active(20, log, [9])
        match r4 {
            Active(c, l, xs) => {
                obs += c + len(xs) + l.load(0)
            }
            Closed(_) => { return -7 }
            Idle => { return -8 }
        }
    }
    // r4 adds +21 after block 2 => log delta +76
    let tmp = match make_active(7, log) {
        Active(c, l, xs) => {
            assert(l.load(0) >= 76)
            c + len(xs)
        }
        Closed(_) => -9
        Idle => -10
    }
    // temp Active(7, [1,2,3]) drops => +10 => total enum log delta = +86
    obs + tmp
}

pub fn main() Int {
    let log = AtomicInt.new(0)
    let e_obs = run_custom_drop_enum(log)
    let l_acc = run_loop_and_branches(log)
    let c_res = run_containers_and_closures(log)
    let t_ok = match run_try_chain(false, log) { Ok(v) => v Err(_) => -100 }
    let t_err = match run_try_chain(true, log) { Ok(v) => v Err(e) => len(e) }
    // Expected log totals:
    //   run_custom_drop_enum:        +86  (e_obs = (20+1+55) + (7+3) = 86)
    //   run_loop_and_branches:       +8   (l_acc = 6)
    //   run_containers_and_closures: +73  (c_res = (99+3)+5+10+13+2 = 132)
    //   run_try_chain(false):        +22  (t_ok = 22)
    //   run_try_chain(true):         +22  (t_err = 4)
    // Total log = 86 + 8 + 73 + 22 + 22 = 211
    // Total obs = 86 + 6 + 132 + 22 + 4 = 250
    let total_obs = e_obs + l_acc + c_res + t_ok + t_err
    total_obs * 1000 + log.load(0)
}

pub fn kova_test_entry() {
    assert(main() == 250211)
}
"#;
    let expected = 250_211_i64;
    let dir = temp_dir("three_backend_parity");
    let src_path = dir.join("main.taut");
    fs::write(&src_path, src).expect("write vertical slice fixture");
    let prog = load_package(&src_path, LoadMode::Production).expect("load package");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "[phase42b_parity] verification failed: {:?}",
        rep.diagnostics
    );

    // Verify canonical `VerifiedHir::drop_impls` captured ALL 4 drop impls once in `taut-verify`!
    let hir_drops: BTreeSet<&str> = rep
        .mir
        .hir
        .drop_impls
        .keys()
        .map(String::as_str)
        .collect();
    for ty in ["ScalarGuard", "AggHandle", "BoxGuard", "Resource"] {
        assert!(
            hir_drops.contains(ty),
            "VerifiedHir::drop_impls missing `{ty}`: got {hir_drops:?}"
        );
    }
    assert!(
        rep.mir.hir.drop_impls["Resource"].is_enum,
        "Resource must be marked is_enum=true in VerifiedHir::drop_impls"
    );
    assert_eq!(
        rep.mir.hir.drop_impls["AggHandle"].fn_name, "__m__AggHandle__drop",
        "D-76 aggregated drop must resolve to inherent __m__AggHandle__drop"
    );
    assert_eq!(
        rep.mir.hir.drop_impls["BoxGuard"].type_params,
        vec!["T".to_string()],
        "generic BoxGuard drop must preserve type_params"
    );

    // 1. LLVM AOT at -O0 and -O3 -> expected return + live_objects=0
    for opt in ["O0", "O3"] {
        let bin = dir.join(format!("vertical_llvm_{opt}"));
        let ll_path = dir.join(format!("vertical_llvm_{opt}.ll"));
        let mut opts = BuildOptions {
            opt_level: opt.into(),
            emit_ll_path: Some(ll_path.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("[phase42b_parity] LLVM AOT -{opt} compile failed: {e}"));
        let run = Command::new(&bin)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .unwrap_or_else(|e| panic!("[phase42b_parity] LLVM AOT -{opt} run failed: {e}"));
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success()
                && stdout.contains(&format!("main() => {expected}"))
                && stdout.contains("live_objects=0"),
            "[phase42b_parity] LLVM AOT -{opt} mismatch (ir={}):\nstdout={stdout}\nstderr={stderr}",
            ll_path.display()
        );
    }

    // 2. Cranelift JIT -> expected return + live_objects == 0
    {
        let _guard = JIT_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let jit = JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("[phase42b_parity] Cranelift JIT compile failed");
        taut_rt::perceus::reset_stats();
        let ret = jit
            .call_0("main")
            .expect("[phase42b_parity] Cranelift JIT main failed");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(ret, expected, "[phase42b_parity] Cranelift JIT return mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "[phase42b_parity] Cranelift JIT leak detected: live_objects={}",
            stats.live_objects
        );
    }

    // 3. Kova Native at -O0 and -O3 -> expected return + live_objects=0 + emitted-KIR verifier pass
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None)
        .expect("[phase42b_parity] prepare_ssa_mir_and_meta_for_kova failed");
    assert!(
        mir.drop_impls.iter().any(|d| d.target_type == "ScalarGuard")
            && mir.drop_impls.iter().any(|d| d.target_type == "AggHandle")
            && mir.drop_impls.iter().any(|d| d.target_type == "Resource")
            && mir.drop_impls.iter().any(|d| d.target_type == "BoxGuard__Int")
            && mir.drop_impls.iter().any(|d| d.target_type == "BoxGuard__Text"),
        "MirProgram::drop_impls must propagate concrete + monomorphized drop impls: {:?}",
        mir.drop_impls
    );

    if is_kova_available() {
        let exe_ext = if cfg!(windows) { ".exe" } else { "" };
        for opt in ["O0", "O3"] {
            let out_bin = dir.join(format!("vertical_kova_{opt}{exe_ext}"));
            let kopts = KovaBuildOptions {
                module_name: format!("phase42b_vslice_{opt}"),
                opt_level: opt.to_string(),
                checked_overflow: true,
                print_return_value: true,
                meta: Some(meta.clone()),
                ..KovaBuildOptions::default()
            };
            compile_mir_with_kova(&mir, &out_bin, &kopts)
                .unwrap_or_else(|e| panic!("[phase42b_parity] Kova -{opt} compile failed: {e}"));
            let run = Command::new(&out_bin)
                .output()
                .unwrap_or_else(|e| panic!("[phase42b_parity] Kova -{opt} run failed: {e}"));
            let stdout = String::from_utf8_lossy(&run.stdout);
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert!(
                run.status.success() && stdout.contains(&format!("main() => {expected}")),
                "[phase42b_parity] Kova -{opt} mismatch (status={:?}):\nstdout={stdout}\nstderr={stderr}",
                run.status,
            );

            // Also run via Kova native test harness to assert exact `live_delta == 0`!
            let test_bin = dir.join(format!("vertical_kova_test_{opt}{exe_ext}"));
            build_test_harness_with_kova(
                &mir,
                &test_bin,
                &["kova_test_entry".to_string()],
                &kopts,
            )
            .unwrap_or_else(|e| panic!("[phase42b_parity] Kova test harness -{opt} failed: {e}"));
            let trun = Command::new(&test_bin)
                .output()
                .unwrap_or_else(|e| panic!("[phase42b_parity] Kova test run -{opt} failed: {e}"));
            let tstdout = String::from_utf8_lossy(&trun.stdout);
            let tstderr = String::from_utf8_lossy(&trun.stderr);
            let ok_line = tstdout
                .lines()
                .find(|l| l.starts_with("@@TAUT_TEST_OK 0 "))
                .unwrap_or_else(|| {
                    panic!(
                        "[phase42b_parity] Kova -{opt} harness missing OK line:\nstdout={tstdout}\nstderr={tstderr}"
                    )
                });
            let parts: Vec<&str> = ok_line.split_whitespace().collect();
            let live_delta: i64 = parts
                .get(4)
                .and_then(|s| s.parse().ok())
                .unwrap_or_else(|| panic!("malformed OK line: {ok_line}"));
            assert!(
                trun.status.success() && live_delta == 0,
                "[phase42b_parity] Kova -{opt} leaked objects: live_delta={live_delta} ({ok_line})"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

/// 5. Phase 4.3 B0: `std.sync.Frozen` (`Frozen.new` + `.get()` + `.is_immortal()` +
///    multithreaded concurrent reads + CoW mutation isolation + `live_objects == 0`)
///    verified end-to-end across LLVM AOT (`-O0`/`-O3`), Cranelift JIT, and Kova (`-O0`/`-O2`).
#[test]
fn phase43_b0_frozen_immortal_three_backend_e2e_and_multithreaded_reads() {
    let src = r#"
import std.sync

pub record UnitWorkItem {
    pub name Text
    pub cost Int
}

pub record ConfigBundle {
    pub label Text
    pub head  UnitWorkItem
    pub items List[UnitWorkItem]
}

pub fn main() Int {
    // 1. Exact Gantry B0 shape: `Frozen.new(List[UnitWorkItem])` + `.get()` + 4-thread reads + CoW isolation
    var xs List[UnitWorkItem] = []
    xs.push(UnitWorkItem { name = "alpha", cost = 10 })
    xs.push(UnitWorkItem { name = "beta", cost = 20 })
    xs.push(UnitWorkItem { name = "gamma", cost = 30 })
    let f_list = sync.Frozen.new(xs)
    assert(f_list.is_immortal())

    let t0 = sync.thread_start(|| {
        var acc = 0
        var i = 0
        while i < 100 {
            let g = f_list.get()
            acc += len(g) + g[0].cost + g[1].cost + g[2].cost
            i += 1
        }
        acc
    })
    let t1 = sync.thread_start(|| {
        var acc = 0
        var i = 0
        while i < 100 {
            let g = f_list.get()
            acc += g[0].name.len() + g[1].name.len() + g[2].name.len()
            i += 1
        }
        acc
    })
    let t2 = sync.thread_start(|| {
        var acc = 0
        var i = 0
        while i < 100 {
            let g = f_list.get()
            acc += g[2].cost
            i += 1
        }
        acc
    })
    let t3 = sync.thread_start(|| {
        var acc = 0
        var i = 0
        while i < 100 {
            let g = f_list.get()
            acc += g[0].cost
            i += 1
        }
        acc
    })
    // t0 = 100*(3+10+20+30)=6300, t1 = 100*(5+4+5)=1400, t2 = 3000, t3 = 1000 => sum = 11700
    let mt_list_sum = t0.join() + t1.join() + t2.join() + t3.join()
    assert(mt_list_sum == 11700)

    // CoW isolation: mutating a copy obtained from `f_list.get()` must leave frozen DAG untouched!
    var mut_xs = f_list.get()
    mut_xs.push(UnitWorkItem { name = "delta", cost = 40 })
    assert(len(mut_xs) == 4)
    assert(len(f_list.get()) == 3)

    // 2. Nested record `Frozen.new(ConfigBundle)` + 2-thread reads + CoW mutation
    let f_cfg = sync.Frozen.new(ConfigBundle {
        label = "gantry",
        head = UnitWorkItem { name = "root", cost = 7 },
        items = [
            UnitWorkItem { name = "k1", cost = 11 },
            UnitWorkItem { name = "k2", cost = 19 },
        ],
    })
    assert(f_cfg.is_immortal())

    let c0 = sync.thread_start(|| {
        var s = 0
        var i = 0
        while i < 50 {
            let c = f_cfg.get()
            s += c.label.len() + c.head.cost + c.items[0].cost + c.items[1].cost
            i += 1
        }
        s
    })
    let c1 = sync.thread_start(|| {
        var s = 0
        var i = 0
        while i < 50 {
            let c = f_cfg.get()
            s += len(c.items) + c.head.name.len()
            i += 1
        }
        s
    })
    // c0 = 50*(6+7+11+19)=2150, c1 = 50*(2+4)=300 => 2450
    let mt_cfg_sum = c0.join() + c1.join()
    assert(mt_cfg_sum == 2450)

    var cfg_copy = f_cfg.get()
    cfg_copy.items.push(UnitWorkItem { name = "k3", cost = 23 })
    assert(len(cfg_copy.items) == 3)
    assert(len(f_cfg.get().items) == 2)

    mt_list_sum + mt_cfg_sum + len(mut_xs) + len(cfg_copy.items)
}

pub fn kova_test_entry() {
    assert(main() == 14157)
}
"#;
    let expected = 14_157_i64;
    let dir = temp_dir("phase43_b0_frozen");
    let src_path = dir.join("main.taut");
    fs::write(&src_path, src).expect("write B0 frozen E2E fixture");
    let prog = load_package(&src_path, LoadMode::Production).expect("load package");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "[phase43_b0_frozen] verification failed: {:?}",
        rep.diagnostics
    );

    // 1. LLVM AOT at -O0 and -O3 with TAUT_CHECK_LEAKS=1 (`live_objects=0`)
    for opt in ["O0", "O3"] {
        let bin = dir.join(format!("b0_frozen_llvm_{opt}"));
        let mut opts = BuildOptions {
            opt_level: opt.into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("[phase43_b0_frozen] LLVM AOT -{opt} compile failed: {e}"));
        let run = Command::new(&bin)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .unwrap_or_else(|e| panic!("[phase43_b0_frozen] LLVM AOT -{opt} run failed: {e}"));
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success()
                && stdout.contains(&format!("main() => {expected}"))
                && stdout.contains("live_objects=0"),
            "[phase43_b0_frozen] LLVM AOT -{opt} mismatch:\nstdout={stdout}\nstderr={stderr}"
        );
    }

    // 2. Cranelift JIT (`live_objects == 0`)
    {
        let _guard = JIT_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let jit = JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("[phase43_b0_frozen] Cranelift JIT compile failed");
        taut_rt::perceus::reset_stats();
        let ret = jit
            .call_0("main")
            .expect("[phase43_b0_frozen] Cranelift JIT main failed");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(ret, expected, "[phase43_b0_frozen] Cranelift JIT return mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "[phase43_b0_frozen] Cranelift JIT leak detected: live_objects={}",
            stats.live_objects
        );
    }

    // 3. Kova KIR structural guard + Kova Native execution at -O0 and -O2 (`live_delta == 0`)
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None)
        .expect("[phase43_b0_frozen] prepare_ssa_mir_and_meta_for_kova failed");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "phase43_b0_frozen_kir".into(),
            checked_overflow: true,
            root_fns: Some(vec!["main".to_string(), "kova_test_entry".to_string()]),
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("[phase43_b0_frozen] emit_kir_from_mir must pass rc_verify");
    verify_emitted_kir_rc_balance(&kir.kir_text)
        .expect("[phase43_b0_frozen] full emitted KIR must pass verify_emitted_kir_rc_balance");
    let frozen_new_start = kir
        .kir_text
        .find("fn @taut_fn___m__Frozen__new__mono__List__UnitWorkItem(")
        .unwrap_or_else(|| panic!("missing Frozen.new(List[UnitWorkItem]) in KIR"));
    let frozen_new_rest = &kir.kir_text[frozen_new_start..];
    let frozen_new_end = frozen_new_rest
        .find("\n}\n")
        .map(|i| i + 3)
        .unwrap_or(frozen_new_rest.len());
    let frozen_new_fn = &frozen_new_rest[..frozen_new_end];
    assert!(
        frozen_new_fn.contains("@__kova_freeze_rec_Frozen__List__UnitWorkItem(")
            && !frozen_new_fn.contains("@__kova_drop_"),
        "Frozen.new(List[UnitWorkItem]) must freeze in place with ZERO drops:\n{frozen_new_fn}"
    );

    if is_kova_available() {
        let exe_ext = if cfg!(windows) { ".exe" } else { "" };
        for opt in ["O0", "O2"] {
            let out_bin = dir.join(format!("b0_frozen_kova_{opt}{exe_ext}"));
            let kopts = KovaBuildOptions {
                module_name: format!("phase43_b0_frozen_{opt}"),
                opt_level: opt.to_string(),
                checked_overflow: true,
                print_return_value: true,
                meta: Some(meta.clone()),
                ..KovaBuildOptions::default()
            };
            compile_mir_with_kova(&mir, &out_bin, &kopts)
                .unwrap_or_else(|e| panic!("[phase43_b0_frozen] Kova -{opt} compile failed: {e}"));
            let run = Command::new(&out_bin)
                .output()
                .unwrap_or_else(|e| panic!("[phase43_b0_frozen] Kova -{opt} run failed: {e}"));
            let stdout = String::from_utf8_lossy(&run.stdout);
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert!(
                run.status.success() && stdout.contains(&format!("main() => {expected}")),
                "[phase43_b0_frozen] Kova -{opt} mismatch (status={:?}):\nstdout={stdout}\nstderr={stderr}",
                run.status,
            );

            let test_bin = dir.join(format!("b0_frozen_kova_test_{opt}{exe_ext}"));
            build_test_harness_with_kova(
                &mir,
                &test_bin,
                &["kova_test_entry".to_string()],
                &kopts,
            )
            .unwrap_or_else(|e| panic!("[phase43_b0_frozen] Kova test harness -{opt} failed: {e}"));
            let trun = Command::new(&test_bin)
                .output()
                .unwrap_or_else(|e| panic!("[phase43_b0_frozen] Kova test run -{opt} failed: {e}"));
            let tstdout = String::from_utf8_lossy(&trun.stdout);
            let tstderr = String::from_utf8_lossy(&trun.stderr);
            let ok_line = tstdout
                .lines()
                .find(|l| l.starts_with("@@TAUT_TEST_OK 0 "))
                .unwrap_or_else(|| {
                    panic!(
                        "[phase43_b0_frozen] Kova -{opt} harness missing OK line:\nstdout={tstdout}\nstderr={tstderr}"
                    )
                });
            let parts: Vec<&str> = ok_line.split_whitespace().collect();
            let live_delta: i64 = parts
                .get(4)
                .and_then(|s| s.parse().ok())
                .unwrap_or_else(|| panic!("malformed OK line: {ok_line}"));
            assert!(
                trun.status.success() && live_delta == 0,
                "[phase43_b0_frozen] Kova -{opt} leaked objects: live_delta={live_delta} ({ok_line})"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
