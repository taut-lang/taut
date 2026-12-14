//! End-to-End Integration Tests for Taut Language Wave 4 (`D-62`, `D-63`, `D-64a`, `D-67`, `DEF-83`, `DEF-89`).

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn run_taut(args: &[&str]) -> Output {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let workspace_root = manifest_dir.parent().unwrap().parent().unwrap();
    Command::new(taut_bin())
        .args(args)
        .current_dir(workspace_root)
        .output()
        .expect("failed to execute taut binary")
}

fn combined_out(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn has_lean_cli() -> bool {
    Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn wave4_d62_linear_attr_clean_cut_and_legacy_rejection() {
    let tmp = std::env::temp_dir().join(format!("taut_wave4_d62_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. Positive: `@linear pub record` + `@linear pub ghost record` + `let linear = 42` check & run cleanly.
    let ok_file = tmp.join("ok_linear.taut");
    fs::write(
        &ok_file,
        r#"
@linear pub record Lease {
    id Int
}

@linear pub ghost record GhostCap {
    tag Int
}

impl Lease {
    pub pure fn open(id Int) Lease
        ensures result.id == id
    {
        Lease { id }
    }

    pub pure fn release(self) Int {
        self.id
    }
}

pub fn main() Int {
    let linear = 40
    let tok = Lease.open(2)
    let res = linear + tok.release()
    assert res == 42
    print(res)
    0
}
"#,
    )
    .unwrap();
    let chk = run_taut(&["check", ok_file.to_str().unwrap()]);
    assert!(
        chk.status.success(),
        "D-62 `@linear pub record` must verify cleanly:\n{}",
        combined_out(&chk)
    );
    let run = run_taut(&["run", ok_file.to_str().unwrap()]);
    assert!(
        run.status.success() && String::from_utf8_lossy(&run.stdout).contains("42"),
        "D-62 `@linear pub record` must execute cleanly:\n{}",
        combined_out(&run)
    );

    // 2. Negative: unconsumed `@linear pub record` fails with E0821.
    let leak_file = tmp.join("leak_linear.taut");
    fs::write(
        &leak_file,
        r#"
@linear pub record Lease {
    id Int
}

pub fn leak() Int {
    let tok = Lease { id = 1 }
    0
}
"#,
    )
    .unwrap();
    let leak = run_taut(&["check", leak_file.to_str().unwrap()]);
    let leak_txt = combined_out(&leak);
    assert!(
        !leak.status.success() && leak_txt.contains("E0821"),
        "D-62 leaked `@linear pub record` must fail with E0821:\n{}",
        leak_txt
    );

    // 3. Negative: legacy `pub linear record` syntax is rejected cleanly (zero dual syntax).
    let legacy_file = tmp.join("legacy_linear.taut");
    fs::write(
        &legacy_file,
        "pub linear record OldLease { id Int }\npub fn main() Int { 0 }\n",
    )
    .unwrap();
    let leg = run_taut(&["check", legacy_file.to_str().unwrap()]);
    let leg_txt = combined_out(&leg);
    assert!(
        !leg.status.success() && (leg_txt.contains("D-62") || leg_txt.contains("@linear")),
        "D-62 legacy `linear record` must be rejected with migration guidance:\n{}",
        leg_txt
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave4_d63_package_private_record_fields_and_capability_forgery_rejection() {
    let tmp = std::env::temp_dir().join(format!("taut_wave4_d63_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let auth_dir = tmp.join("auth");
    let app_dir = tmp.join("app");
    fs::create_dir_all(&auth_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();

    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"d63_demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        auth_dir.join("auth.taut"),
        r#"
pub record Point {
    pub x Int
    pub y Int
}

@linear pub record AdminAuthCap {
    token_ok Bool
}

pub record DefaultCap {
    sealed Bool = true
}

impl AdminAuthCap {
    pub pure fn issue(pin Int) Option[AdminAuthCap] {
        if pin == 1337 {
            Some(AdminAuthCap { token_ok = true })
        } else {
            None
        }
    }

    pub pure fn consume_admin(self) Int {
        if self.token_ok { 99 } else { 0 }
    }
}
"#,
    )
    .unwrap();

    // 1. Positive: cross-package public DTO fields + public capability constructor/consumer PASS and run!
    let ok_main = app_dir.join("main.taut");
    fs::write(
        &ok_main,
        r#"import auth

pub fn main() Int {
    var pt = auth.Point { x = 3, y = 4 }
    pt.x = 10
    let sum = match pt {
        Point { x, y } => x + y
    }
    let res = match auth.AdminAuthCap.issue(1337) {
        Some(cap) => cap.consume_admin() + sum
        None => 0
    }
    print(res)
    0
}
"#,
    )
    .unwrap();
    let chk_ok = run_taut(&["check", ok_main.to_str().unwrap()]);
    assert!(
        chk_ok.status.success(),
        "D-63 positive DTO + encapsulated capability flow must pass:\n{}",
        combined_out(&chk_ok)
    );
    let run_ok = run_taut(&["run", ok_main.to_str().unwrap()]);
    assert!(
        run_ok.status.success() && String::from_utf8_lossy(&run_ok.stdout).contains("113"),
        "D-63 positive flow must print 113 (99 + 10 + 4):\n{}",
        combined_out(&run_ok)
    );

    // 2. Negative controls: EVERY cross-package private-field escape hatch MUST fail closed with E0235!
    let attacks = [
        (
            "forge_literal",
            r#"import auth
pub fn main() Int {
    let cap = auth.AdminAuthCap { token_ok = true }
    cap.consume_admin()
}
"#,
        ),
        (
            "forge_default_field",
            r#"import auth
pub fn main() Int {
    let _c = auth.DefaultCap {}
    0
}
"#,
        ),
        (
            "read_private_field",
            r#"import auth
pub fn main() Int {
    match auth.AdminAuthCap.issue(1337) {
        Some(cap) => {
            let leaked = cap.token_ok
            discard cap.consume_admin()
            if leaked { 1 } else { 0 }
        }
        None => 0
    }
}
"#,
        ),
        (
            "mutate_private_field",
            r#"import auth
pub fn main() Int {
    match auth.AdminAuthCap.issue(1337) {
        Some(cap) => {
            var c = cap
            c.token_ok = false
            c.consume_admin()
        }
        None => 0
    }
}
"#,
        ),
        (
            "destructure_private_field",
            r#"import auth
pub fn main() Int {
    match auth.AdminAuthCap.issue(1337) {
        Some(cap) => match cap {
            AdminAuthCap { token_ok } => if token_ok { 1 } else { 0 }
        }
        None => 0
    }
}
"#,
        ),
        (
            "const_forge_literal",
            r#"import auth
const FORGED auth.DefaultCap = auth.DefaultCap { sealed = true }
pub fn main() Int {
    discard FORGED
    0
}
"#,
        ),
    ];

    for (label, code) in attacks {
        fs::write(&ok_main, code).unwrap();
        let bad = run_taut(&["check", ok_main.to_str().unwrap()]);
        let out = combined_out(&bad);
        assert!(
            !bad.status.success() && out.contains("E0235"),
            "D-63 negative control `{}` MUST fail closed with E0235:\n{}",
            label,
            out
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave4_d64a_distinct_auto_try_from_check_and_run() {
    let tmp = std::env::temp_dir().join(format!("taut_wave4_d64a_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("port_try_from.taut");
    fs::write(
        &src_file,
        r#"
@distinct
@derive(Eq)
pub type Port = Int where self >= 1 && self <= 65535

@distinct
@derive(Eq)
pub type CustomByte = Int where self >= 0 && self <= 255

impl CustomByte {
    pub pure fn try_from(v Int) Option[CustomByte] {
        if v >= 10 && v <= 200 {
            Some(CustomByte.from(v))
        } else {
            None
        }
    }
}

pub fn main() Int {
    let ok_p = Port.try_from(80)
    let hi_p = Port.try_from(70000)
    let lo_p = Port.try_from(0)
    assert ok_p == Some(Port.from(80))
    assert hi_p == None
    assert lo_p == None

    let raw_val = match ok_p {
        Some(p) => p.raw()
        None => -1
    }
    assert raw_val == 80

    // Explicit user override of `try_from` is preserved without collision
    assert CustomByte.try_from(5) == None
    assert CustomByte.try_from(42) == Some(CustomByte.from(42))

    print(raw_val)
    0
}
"#,
    )
    .unwrap();

    let chk = run_taut(&["check", src_file.to_str().unwrap()]);
    assert!(
        chk.status.success(),
        "D-64a auto `Port.try_from` must verify cleanly:\n{}",
        combined_out(&chk)
    );
    let run = run_taut(&["run", src_file.to_str().unwrap()]);
    assert!(
        run.status.success() && String::from_utf8_lossy(&run.stdout).contains("80"),
        "D-64a auto `Port.try_from` must execute cleanly and print 80:\n{}",
        combined_out(&run)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave4_d67_fmt_modifier_order_and_wired_verify_pin_gate() {
    let tmp = std::env::temp_dir().join(format!("taut_wave4_d67_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("proofs")).unwrap();
    fs::create_dir_all(tmp.join("verify")).unwrap();

    // 1. `taut fmt` reorders valid non-canonical modifiers and passes `--check` afterward.
    let fmt_file = tmp.join("modifiers.taut");
    fs::write(
        &fmt_file,
        "pub unsafe async fn io_task() Int {\n    1\n}\n\npub pure ghost fn law_id(x Int) {\n}\n\npub unsafe pure fn mix(x Int) Int {\n    x\n}\n",
    )
    .unwrap();
    let f1 = run_taut(&["fmt", fmt_file.to_str().unwrap()]);
    assert!(f1.status.success(), "taut fmt failed:\n{}", combined_out(&f1));
    let formatted = fs::read_to_string(&fmt_file).unwrap();
    assert!(formatted.contains("pub async unsafe fn io_task() Int"), "got:\n{}", formatted);
    assert!(formatted.contains("pub ghost pure fn law_id(x Int)"), "got:\n{}", formatted);
    assert!(formatted.contains("pub pure unsafe fn mix(x Int) Int"), "got:\n{}", formatted);
    let f2 = run_taut(&["fmt", "--check", fmt_file.to_str().unwrap()]);
    assert!(f2.status.success(), "taut fmt --check must pass after formatting");

    // 2. Dead/unwired `@verify.pin` in a binary MUST fail closed in BOTH `taut check` (E0762)
    //    AND `taut verify-proofs --pins` (`PIN UNWIRED`)!
    let lean_file = tmp.join("proofs/Spec.lean");
    fs::write(&lean_file, "theorem ok_thm (x : Int) : x + 1 > x := by omega\n").unwrap();

    let dead_bin = tmp.join("dead_pin.taut");
    fs::write(
        &dead_bin,
        r#"import std.verify

@verify.pin("proofs/Spec.lean#ok_thm")
pub pure fn dead_spec(x Int) Int
    requires x < 100
    ensures result > x
{
    x + 1
}

pub fn main() Int {
    0
}
"#,
    )
    .unwrap();

    let chk_dead = run_taut(&["check", dead_bin.to_str().unwrap()]);
    let dead_txt = combined_out(&chk_dead);
    assert!(
        !chk_dead.status.success() && dead_txt.contains("E0762"),
        "D-67 dead `@verify.pin` in binary MUST fail closed in `taut check` with E0762:\n{}",
        dead_txt
    );

    let pins_file = tmp.join("verify/pins.txt");
    let vp_dead = run_taut(&[
        "verify-proofs",
        "--solver",
        "kernel",
        "--pins",
        pins_file.to_str().unwrap(),
        "--root",
        tmp.to_str().unwrap(),
        "--scan",
        dead_bin.to_str().unwrap(),
        "--update-pins",
    ]);
    let vp_dead_txt = combined_out(&vp_dead);
    assert!(
        !vp_dead.status.success() && vp_dead_txt.contains("PIN UNWIRED"),
        "D-67 dead `@verify.pin` MUST fail closed in `taut verify-proofs --pins`:\n{}",
        vp_dead_txt
    );

    // 3. Wire `dead_spec` into `main()` -> BOTH `taut check` AND `taut verify-proofs --pins` PASS!
    fs::write(
        &dead_bin,
        r#"import std.verify

@verify.pin("proofs/Spec.lean#ok_thm")
pub pure fn dead_spec(x Int) Int
    requires x < 100
    ensures result > x
{
    x + 1
}

pub fn main() Int {
    let v = dead_spec(10)
    if v > 0 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    let chk_wired = run_taut(&["check", dead_bin.to_str().unwrap()]);
    assert!(
        chk_wired.status.success(),
        "D-67 wired `@verify.pin` MUST pass `taut check`:\n{}",
        combined_out(&chk_wired)
    );
    let vp_wired = run_taut(&[
        "verify-proofs",
        "--solver",
        "kernel",
        "--pins",
        pins_file.to_str().unwrap(),
        "--root",
        tmp.to_str().unwrap(),
        "--scan",
        dead_bin.to_str().unwrap(),
        "--update-pins",
    ]);
    assert!(
        vp_wired.status.success(),
        "D-67 wired `@verify.pin` MUST pass `taut verify-proofs --pins`:\n{}",
        combined_out(&vp_wired)
    );

    // 4. Library mode (`pub fn` without `main`): passes default `taut check`, fails `--strict-wired`.
    let lib_file = tmp.join("lib_pin.taut");
    fs::write(
        &lib_file,
        r#"import std.verify

@verify.pin("proofs/Spec.lean#ok_thm")
pub pure fn api_add(x Int) Int
    requires x < 100
    ensures result > x
{
    x + 1
}
"#,
    )
    .unwrap();
    let chk_lib = run_taut(&["check", lib_file.to_str().unwrap()]);
    assert!(
        chk_lib.status.success(),
        "D-67 library `pub fn` with `@verify.pin` must pass default `taut check`:\n{}",
        combined_out(&chk_lib)
    );
    let chk_strict = run_taut(&["check", "--strict-wired", lib_file.to_str().unwrap()]);
    let strict_txt = combined_out(&chk_strict);
    assert!(
        !chk_strict.status.success() && strict_txt.contains("E0762"),
        "D-67 `--strict-wired` must fail closed on uncalled `pub fn` with `@verify.pin`:\n{}",
        strict_txt
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave4_def83_def89_lean4_export_and_live_verify_cli() {
    let tmp = std::env::temp_dir().join(format!("taut_wave4_lean4_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let out_dir = tmp.join("lean4_out");
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("shift_and_wrap.taut");
    fs::write(
        &src_file,
        r#"
pub pure fn ushr_msb() UInt64
    ensures result == 0x4000000000000000u64
{
    0x8000000000000000u64 >> 1u64
}

pub pure fn hi16_core(v Int) Int
    ensures 0 <= result && result <= 65535
{
    (v >> 48) & 65535
}

pub pure fn hi16_wrap(v Int) Int
    ensures 0 <= result && result <= 65535
{
    hi16_core(v)
}
"#,
    )
    .unwrap();

    let exp = run_taut(&[
        "check",
        src_file.to_str().unwrap(),
        "--export-lean4",
        out_dir.to_str().unwrap(),
    ]);
    assert!(
        exp.status.success(),
        "`taut check --export-lean4` failed:\n{}",
        combined_out(&exp)
    );
    let spec = fs::read_to_string(out_dir.join("TautSpec.lean")).expect("TautSpec.lean emitted");
    assert!(
        spec.contains("def tautUshr") && spec.contains("(tautUshr "),
        "DEF-83: expected `tautUshr` in exported Lean 4 spec:\n{}",
        spec
    );
    let has_code_sorry = spec
        .lines()
        .any(|l| !l.trim_start().starts_with("--") && l.contains("sorry"));
    assert!(
        !has_code_sorry,
        "DEF-83/DEF-89: expected 0 `sorry` in exported Lean 4 spec:\n{}",
        spec
    );

    if has_lean_cli() {
        let vp = run_taut(&[
            "verify-proofs",
            out_dir.to_str().unwrap(),
            "--solver",
            "lean4",
        ]);
        assert!(
            vp.status.success(),
            "Live `taut verify-proofs --solver lean4` failed:\n{}",
            combined_out(&vp)
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn def111_external_dep_verify_pins_do_not_false_positive_in_consumer_binary() {
    let tmp = std::env::temp_dir().join(format!("taut_def111_ext_pins_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let ext_dir = tmp.join("ext_kit");
    let app_dir = tmp.join("app");
    fs::create_dir_all(ext_dir.join("pins")).unwrap();
    fs::create_dir_all(app_dir.join("cmd")).unwrap();
    fs::create_dir_all(app_dir.join("local_core")).unwrap();

    fs::write(
        ext_dir.join("taut.toml"),
        "[package]\nname = \"ext_kit\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        ext_dir.join("pins/pins.taut"),
        r#"import std.verify

@verify.pin("proofs/Ext.lean#used_thm")
pub pure fn ext_used(x Int) Int
    requires x < 100
    ensures result > x
{
    x + 1
}

@verify.pin("proofs/Ext.lean#unused_thm")
pub pure fn ext_unused_pin(x Int) Int
    requires x < 100
    ensures result > x
{
    x + 2
}
"#,
    )
    .unwrap();

    fs::write(
        app_dir.join("taut.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\next_kit = { path = \"../ext_kit\" }\n",
    )
    .unwrap();
    fs::write(
        app_dir.join("cmd/main.taut"),
        r#"import ext_kit.pins

pub fn main() Int {
    let v = pins.ext_used(10)
    if v == 11 { 0 } else { 1 }
}
"#,
    )
    .unwrap();

    // 1. Consumer binary importing `ext_kit` MUST PASS without E0762 on `ext_unused_pin`.
    let ok_out = run_taut(&["check", app_dir.join("cmd/main.taut").to_str().unwrap()]);
    assert!(
        ok_out.status.success(),
        "DEF-111: consumer binary importing external verified lib must NOT fail E0762:\n{}",
        combined_out(&ok_out)
    );

    // 2. Adding a dead `@verify.pin` inside the consumer's OWN subpackage MUST still fail E0762.
    fs::write(
        app_dir.join("local_core/core.taut"),
        r#"import std.verify

@verify.pin("proofs/App.lean#used_local")
pub pure fn local_used(x Int) Int { x + 1 }

@verify.pin("proofs/App.lean#dead_local")
pub pure fn local_dead_pin(x Int) Int { x + 2 }
"#,
    )
    .unwrap();
    fs::write(
        app_dir.join("cmd/main.taut"),
        r#"import ext_kit.pins
import app.local_core

pub fn main() Int {
    let a = pins.ext_used(10)
    let b = local_core.local_used(20)
    if a + b == 32 { 0 } else { 1 }
}
"#,
    )
    .unwrap();

    let bad_out = run_taut(&["check", app_dir.join("cmd/main.taut").to_str().unwrap()]);
    let bad_txt = combined_out(&bad_out);
    assert!(
        !bad_out.status.success()
            && bad_txt.contains("E0762")
            && bad_txt.contains("local_dead_pin")
            && !bad_txt.contains("ext_unused_pin"),
        "DEF-111: root dead pin MUST fail E0762 while external dep pin MUST NOT:\n{}",
        bad_txt
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn def112_ffi_repr_unit_enum_derive_eq_hash_display_four_backends() {
    let tmp = std::env::temp_dir().join(format!("taut_def112_enum_eq_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("repr_enum_eq.taut");
    fs::write(
        &src_file,
        r#"import std.core
import std.ffi
import std.os.fs
import std.os.io

@ffi.repr(UInt8)
@derive(Eq, Hash, Display, FromRepr, Name)
pub enum LibKovaStatus {
    Ok           = 0
    Err          = 1
    NotFound     = 2
    InvalidInput = 3
}

@ffi.repr(UInt8)
@derive(Eq, Hash, Display)
pub enum AltStatus {
    Ok       = 10
    NotFound = 20
}

fn manual_unqual_match(s LibKovaStatus) Int {
    match s {
        Ok => 100
        Err => 200
        NotFound => 300
        InvalidInput => 400
    }
}

pub fn main() Int {
    let a = LibKovaStatus.Ok
    let b = LibKovaStatus.Err
    let c = LibKovaStatus.NotFound
    let d = LibKovaStatus.InvalidInput
    let alt_ok = AltStatus.Ok
    let alt_nf = AltStatus.NotFound

    let eq_ok = (a == LibKovaStatus.Ok)
        && (b == LibKovaStatus.Err)
        && (c == LibKovaStatus.NotFound)
        && (d == LibKovaStatus.InvalidInput)
        && !(a == b)
        && !(c == d)
        && (a != b)
        && (c != LibKovaStatus.Ok)
        && (alt_ok == AltStatus.Ok)
        && (alt_ok != alt_nf)
        && a.eq(LibKovaStatus.Ok)
        && !c.eq(LibKovaStatus.Err)

    let hash_ok = a.hash() == LibKovaStatus.Ok.hash()
        && c.hash() == LibKovaStatus.NotFound.hash()
        && a.hash() != c.hash()

    let disp_ok = a.display() == "Ok"
        && c.display() == "NotFound"
        && d.name() == "InvalidInput"
        && alt_nf.display() == "NotFound"

    let match_ok = manual_unqual_match(a) == 100
        && manual_unqual_match(b) == 200
        && manual_unqual_match(c) == 300
        && manual_unqual_match(d) == 400

    let fs_err = fs.FsError.NotFound("probe")
    let fs_ok = match fs_err {
        fs.FsError.NotFound(_) => true
        _ => false
    }

    io.println(f"def112={eq_ok}:{hash_ok}:{disp_ok}:{match_ok}:{fs_ok}")
    if eq_ok && hash_ok && disp_ok && match_ok && fs_ok { 0 } else { 1 }
}
"#,
    )
    .unwrap();

    let mut backends = vec!["mir", "jit", "aot"];
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }
    for backend in backends {
        let out = run_taut(&[
            "run",
            src_file.to_str().unwrap(),
            "--backend",
            backend,
        ]);
        let txt = combined_out(&out);
        assert!(
            out.status.success() && txt.contains("def112=true:true:true:true:true"),
            "DEF-112 failed on backend `{}` (exit={:?}):\n{}",
            backend,
            out.status.code(),
            txt
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
