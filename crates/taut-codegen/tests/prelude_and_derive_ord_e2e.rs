//! End-to-End Parity & Soundness Suite for Canonical `std.prelude`, Uniform `@derive(Eq, Ord, Hash, Display)`
//! across `record`, `enum`, and nominal `type`, `@no_prelude` opt-out, purged ghost attributes, and
//! cleaned `resolve.rs` domain type isolation.

use std::sync::Mutex;
use taut_codegen::JitProgram;
use taut_kova::{
    KovaBuildOptions, KovaOutputKind, compile_mir_with_kova, find_kova_binary,
    prepare_ssa_mir_and_meta_for_kova,
};
use taut_llvm::llvm_aot::{BuildOptions, compile_and_run_for_test, has_clang};
use taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir;
use taut_mir::{eval_mir_fn, lower_program_to_ssa_mir};
use taut_syntax::{expand_program, parse};
use taut_verify::check_program;

static PERCEUS_LOCK: Mutex<()> = Mutex::new(());

/// Standalone program with ZERO `import std.core` / `import std.prelude` exercising
/// `@derive(Eq, Ord, Hash, Display)` uniformly on nominal `type`, `record`, unit `enum`,
/// and mixed payload `enum` (plus `.cmp()`, `<`/`<=`/`>`/`>=`, `==`/`!=`, `.hash()`, `.display()`).
const UNIFORM_DERIVE_SRC: &str = r#"
@derive(Eq, Ord, Hash, Display)
pub type UserId = Int where self >= 0

@derive(Eq, Ord, Hash, Display)
pub record Item {
    pub id UserId
    pub tag Int
    pub label Text
    pub active Bool
}

@derive(Eq, Ord, Hash, Display)
pub enum Color {
    Red
    Green
    Blue
}

@derive(Eq, Ord, Hash, Display)
pub enum Shape {
    Empty
    Circle(Int)
    Rect(Int, Int)
    Named(UserId, Text)
}

pub fn main() Int {
    // 1. Nominal `type` with `@derive(Eq, Ord, Hash, Display)`
    let u1 = UserId.from(10)
    let u2 = UserId.from(20)
    let u3 = UserId.from(10)
    let ok_u = u1 == u3 && u1 != u2 && u1 < u2 && u2 > u1 && u1.cmp(u2) < 0 && u2.cmp(u1) > 0 && u1.cmp(u3) == 0 && u1.hash() == u3.hash() && u1.display() == "10"

    // 2. Record with nominal `type`, `Int`, `Text`, `Bool`
    let i1 = Item { id = u1, tag = 1, label = "alpha", active = false }
    let i2 = Item { id = u1, tag = 1, label = "beta", active = false }
    let i3 = Item { id = u1, tag = 1, label = "beta", active = true }
    let i4 = Item { id = u2, tag = 0, label = "aaa", active = false }
    let ok_r = i1 == i1
        && i1 != i2
        && i1 < i2
        && i2 < i3
        && i3 < i4
        && i4 > i1
        && i1.cmp(i1) == 0
        && i1.cmp(i2) < 0
        && i3.cmp(i2) > 0
        && i1.hash() >= 0
        && i1.display() == "Item(id=10, tag=1, label=alpha, active=false)"

    // 3. Unit enum
    let ok_c = Color.Red == Color.Red
        && Color.Red != Color.Blue
        && Color.Red < Color.Green
        && Color.Green < Color.Blue
        && Color.Blue.cmp(Color.Red) > 0
        && Color.Green.cmp(Color.Green) == 0
        && Color.Red.hash() >= 0
        && Color.Green.display() == "Green"

    // 4. Mixed payload enum (tag order + lexicographic payload order)
    let s0 = Shape.Empty
    let s1 = Shape.Circle(5)
    let s2 = Shape.Circle(9)
    let s3 = Shape.Rect(2, 3)
    let s4 = Shape.Rect(2, 8)
    let s5 = Shape.Named(u1, "a")
    let s6 = Shape.Named(u1, "z")
    let s7 = Shape.Named(u2, "a")
    let ok_s = s0 < s1
        && s1 < s2
        && s2 < s3
        && s3 < s4
        && s4 < s5
        && s5 < s6
        && s6 < s7
        && s7.cmp(s0) > 0
        && s3.cmp(s3) == 0
        && s3 == Shape.Rect(2, 3)
        && s3 != s4
        && s5.hash() >= 0
        && s3.display() == "Rect(2, 3)"
        && s5.display() == "Named(10, a)"

    var score = 0
    if ok_u { score += 1000 }
    if ok_r { score += 100 }
    if ok_c { score += 10 }
    if ok_s { score += 1 }
    score
}
"#;

#[test]
fn uniform_derive_eq_ord_hash_display_record_enum_and_distinct_type_four_way_parity() {
    let mut prog = parse(UNIFORM_DERIVE_SRC).expect("parse uniform derive program");
    expand_program(&mut prog).expect("expand prelude derives");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "uniform @derive(Eq, Ord, Hash, Display) must verify cleanly without explicit std.core import:\n{:?}",
        rep.diagnostics
    );

    let hir = rep.verified_hir().expect("verified hir");
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(hir),
        |_| Ok(()),
    )
    .expect("prepare for MIR");
    let mir = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());

    // 1. MIR reference evaluator
    let mir_val = eval_mir_fn(&mir, "main", &[])
        .expect("MIR eval uniform derive")
        .as_i64()
        .expect("MIR Int");
    assert_eq!(mir_val, 1111, "MIR eval mismatch: {:?}", mir_val);

    // 2. Cranelift JIT + Perceus live_objects == 0
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_options(
            &prog,
            Some(&rep.mir.infallible_casts),
            Some(hir),
            Some(&rep.mir.proved_no_overflow),
            true,
        )
        .expect("JIT compile");
        let jit_res = jit.call_0("main").expect("JIT run");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(jit_res, 1111, "JIT result mismatch");
        assert_eq!(stats.live_objects, 0, "JIT Perceus leak: {:?}", stats);
    }

    // 3. LLVM AOT -O2 + Perceus live_objects == 0
    if has_clang() {
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let bin = std::env::temp_dir().join(format!(
            "taut_prelude_ord_llvm_{}{}",
            std::process::id(),
            if cfg!(windows) { ".exe" } else { "" }
        ));
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT run");
        let _ = std::fs::remove_file(&bin);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success()
                && stdout.contains("main() => 1111")
                && stdout.contains("live_objects=0"),
            "LLVM AOT output/zero-leak mismatch:\nstatus={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout,
            stderr
        );
    }

    // 4. Kova AOT -O2 + Perceus live_objects == 0
    if find_kova_binary().is_ok() {
        let (kova_mir, meta) =
            prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prepare Kova MIR + meta");
        let out_bin = std::env::temp_dir().join(format!(
            "taut_prelude_ord_kova_{}{}",
            std::process::id(),
            if cfg!(windows) { ".exe" } else { "" }
        ));
        compile_mir_with_kova(
            &kova_mir,
            &out_bin,
            &KovaBuildOptions {
                module_name: "prelude_derive_ord".into(),
                opt_level: "O2".into(),
                checked_overflow: true,
                output_kind: KovaOutputKind::Executable,
                print_return_value: true,
                force_run_stats_main: true,
                meta: Some(meta),
                ..Default::default()
            },
        )
        .expect("Kova AOT build");
        let run = std::process::Command::new(&out_bin)
            .output()
            .expect("exec Kova binary");
        let _ = std::fs::remove_file(&out_bin);
        assert!(
            run.status.success(),
            "Kova stderr: {}",
            String::from_utf8_lossy(&run.stderr)
        );
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            stdout.contains("main() => 1111"),
            "Kova output mismatch:\n{}",
            stdout
        );
        if stdout.contains("live_objects=") {
            assert!(
                stdout.contains("live_objects=0"),
                "Kova Perceus zero-leak expected in stats:\n{}",
                stdout
            );
        }
    }
}

#[test]
fn prelude_span_statemachine_no_prelude_and_ghost_attr_negative_controls() {
    // 1. Standalone `Span[UInt8]` (`b"..."`) and `StateMachine` work via canonical `std.prelude` with 0 imports.
    let ok_src = r#"
pub enum Ev { Tick }
pub enum Rej { Full }
pub record Ctr { pub n Int }
impl StateMachine for Ctr {
    type Event = Ev
    type Rejection = Rej
    pub pure fn step(self, event Ev) Result[Ctr, Rej] {
        if self.n >= 10 { Err(Rej.Full) } else { Ok(Ctr { n = self.n + 1 }) }
    }
}
pub pure fn first_byte(s Span[UInt8]) UInt8 requires s.len > 0 { s[0] }
pub fn main() Int {
    let b = first_byte(b"ABC")
    b.as(Int)
}
"#;
    let mut ok_prog = parse(ok_src).expect("parse standalone prelude Span + StateMachine");
    expand_program(&mut ok_prog).expect("expand standalone prelude");
    let ok_rep = check_program(&ok_prog);
    assert!(
        ok_rep.ok,
        "standalone Span + StateMachine via std.prelude must verify cleanly: {:?}",
        ok_rep.diagnostics
    );

    // 2. Nominal `type.cmp` MUST reject cross-type argument (`uid.cmp(42)`) fail-closed with E0205.
    let bad_cmp_src = r#"
@derive(Eq, Ord)
pub type UserId = Int
pub pure fn bad(a UserId) Int { a.cmp(42) }
"#;
    let mut bad_cmp = parse(bad_cmp_src).expect("parse bad cmp");
    expand_program(&mut bad_cmp).expect("expand bad cmp");
    let bad_cmp_rep = check_program(&bad_cmp);
    assert!(
        bad_cmp_rep.diagnostics.iter().any(|d| d.code == "E0205"),
        "UserId.cmp(42) must fail closed with E0205: {:?}",
        bad_cmp_rep.diagnostics
    );

    // 3. `@no_prelude` opts out of implicit `Span` / `StateMachine` / `Eq` declarations.
    let no_pre_src = r#"
@no_prelude
pub pure fn uses_span(s Span[UInt8]) Int { 0 }
"#;
    let mut no_pre = parse(no_pre_src).expect("parse @no_prelude");
    expand_program(&mut no_pre).expect("expand @no_prelude");
    let no_pre_rep = check_program(&no_pre);
    assert!(
        !no_pre_rep.ok,
        "@no_prelude must reject unimported `Span` fail-closed: {:?}",
        no_pre_rep.diagnostics
    );

    // 4. Purged domain types (`Tensor`, `GpuBuffer`, `DeviceBuffer`, `SharedArray`, `Buffer`)
    //    must no longer be accepted as global builtin types in `resolve.rs` without declaration/import.
    for ghost_ty in ["Tensor", "GpuBuffer", "DeviceBuffer", "SharedArray", "Buffer"] {
        let src = format!("pub fn f(x {ghost_ty}) Int {{ 0 }}\n");
        let prog = parse(&src).expect("parse ghost domain ty");
        let rep = check_program(&prog);
        assert!(
            !rep.ok,
            "undeclared domain type `{ghost_ty}` must fail closed in resolve.rs: {:?}",
            rep.diagnostics
        );
    }

    // 5. All 8 purged ghost attributes MUST fail closed with E0216!
    for (label, src) in [
        ("@verify.skip", "import std.verify\n@verify.skip\npub fn f() Int { 0 }\n"),
        ("@verify.assume", "import std.verify\n@verify.assume\npub fn f() Int { 0 }\n"),
        ("@verify.trusted", "import std.verify\n@verify.trusted\npub fn f() Int { 0 }\n"),
        ("@verify.total", "import std.verify\n@verify.total\npub fn f() Int { 0 }\n"),
        ("@verify.decreases", "import std.verify\n@verify.decreases(1)\npub fn f() Int { 0 }\n"),
        ("@ffi.naked", "import std.ffi\n@ffi.naked\npub fn f() Int { 0 }\n"),
        ("@ffi.callback", "import std.ffi\n@ffi.callback\npub fn f() Int { 0 }\n"),
        ("@redact", "pub record R { @redact pub x Int }\n"),
    ] {
        let mut p = parse(src).expect("parse ghost attr case");
        let _ = expand_program(&mut p);
        let rep = check_program(&p);
        assert!(
            rep.diagnostics.iter().any(|d| d.code == "E0216"),
            "purged ghost attr {label} MUST fail closed with E0216, got: {:?}",
            rep.diagnostics
        );
    }
}
