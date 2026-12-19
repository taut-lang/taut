//! End-to-end CLI tests for Slice 1 (`@verify.law`):
//! 1. Official Lean 4.36.0 export (`taut check --export-lean4 <dir>`) & replay of `@verify.law`
//!    concrete impl obligations (`GoodId::Eq`, `BytePct::Eq/Ord/Bounded`) and generic callers
//!    (`check_refl[T Eq]`, `check_sym[T Eq]`, `check_cmp_eq[T Ord]`, `check_bounds[T Bounded]`,
//!    `check_nonneg[T UnsignedInt]`) with ZERO `sorry` and ZERO custom `axiom`.
//! 2. Zero-byte runtime erasure & cross-backend execution parity (`taut run`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_slice1_law_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn find_lean4_bin() -> Option<PathBuf> {
    if let Ok(home) = std::env::var("HOME") {
        let pinned = PathBuf::from(&home)
            .join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean");
        if pinned.exists() {
            return Some(pinned);
        }
        let elan = PathBuf::from(&home).join(".elan/bin/lean");
        if elan.exists() {
            return Some(elan);
        }
    }
    let out = Command::new("which").arg("lean").output().ok()?;
    if out.status.success() {
        let p = String::from_utf8_lossy(&out.stdout).trim().to_string();
        if !p.is_empty() {
            return Some(PathBuf::from(p));
        }
    }
    None
}

#[test]
fn slice1_lean4_export_and_official_lean436_replay() {
    let dir = temp_dir("lean4");
    let src_path = dir.join("slice1_laws.taut");
    let export_dir = dir.join("lean4_out");

    let src = r#"
pub record GoodId {
    pub v Int
}

impl PartialEq for GoodId {
    pub pure fn eq(self, other GoodId) Bool {
        self.v == other.v
    }
}

impl Eq for GoodId {}

pub record BytePct {
    pub v Int
    where v >= 0 && v <= 100
}

impl PartialEq for BytePct {
    pub pure fn eq(self, other BytePct) Bool {
        self.v == other.v
    }
}

impl Eq for BytePct {}

impl PartialOrd for BytePct {
    pub pure fn partial_cmp(self, other BytePct) Option[Int] {
        Some(self.cmp(other))
    }
}

impl Ord for BytePct {
    pub pure fn cmp(self, other BytePct) Int {
        if self.v < other.v {
            -1
        } else if self.v > other.v {
            1
        } else {
            0
        }
    }
}

impl Bounded for BytePct {
    pub pure fn min_value() BytePct {
        BytePct { v = 0 }
    }
    pub pure fn max_value() BytePct {
        BytePct { v = 100 }
    }
}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}

pub pure fn check_sym[T Eq](x T, y T) Bool
    ensures result == true
{
    x.eq(y) == y.eq(x)
}

pub pure fn check_cmp_eq[T Ord](x T, y T) Bool
    ensures result == true
{
    (x.cmp(y) == 0) == x.eq(y)
}

pub pure fn check_bounds[T Bounded](x T) Bool
    ensures result == true
{
    T.min_value() <= x && x <= T.max_value()
}

pub pure fn check_nonneg[T UnsignedInt](x T) Bool
    ensures x >= T.zero()
{
    x >= T.zero()
}
"#;
    fs::write(&src_path, src).expect("write slice1_laws.taut");

    let out = Command::new(taut_bin())
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--export-lean4",
            export_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --export-lean4");
    assert!(
        out.status.success(),
        "taut check --export-lean4 failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let spec_path = export_dir.join("TautSpec.lean");
    let manifest_path = export_dir.join("lean4_manifest.json");
    let spec = fs::read_to_string(&spec_path).expect("read TautSpec.lean");
    let manifest = fs::read_to_string(&manifest_path).expect("read lean4_manifest.json");

    assert!(
        !spec.contains("sorry"),
        "Exported Lean 4 spec MUST be 100% sorry-free!\n{}",
        spec
    );
    assert!(
        !spec.contains("\naxiom "),
        "Exported Lean 4 spec MUST contain zero custom axioms!\n{}",
        spec
    );
    for expected in [
        "GoodId_Eq_law_refl",
        "GoodId_Eq_law_sym",
        "BytePct_Eq_law_refl",
        "BytePct_Eq_law_sym",
        "BytePct_Ord_law_cmp_eq",
        "BytePct_Bounded_law_bounds",
        "check_refl",
        "check_sym",
        "check_cmp_eq",
        "check_bounds",
        "check_nonneg",
        "\"kind\": \"trait_law\"",
    ] {
        assert!(
            manifest.contains(expected),
            "lean4_manifest.json missing `{}`:\n{}",
            expected,
            manifest
        );
    }

    if let Some(lean_bin) = find_lean4_bin() {
        let lean_out = Command::new(&lean_bin)
            .arg(&spec_path)
            .output()
            .expect("invoke official Lean 4");
        assert!(
            lean_out.status.success(),
            "Official Lean 4 ({}) rejected exported TautSpec.lean!\nstdout:\n{}\nstderr:\n{}\n--- TautSpec.lean ---\n{}",
            lean_bin.display(),
            String::from_utf8_lossy(&lean_out.stdout),
            String::from_utf8_lossy(&lean_out.stderr),
            spec
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slice1_zero_byte_erasure_and_cross_backend_runtime() {
    let dir = temp_dir("runtime");
    let src_path = dir.join("slice1_rt.taut");
    let src = r#"
import std.verify

pub trait PositiveVal {
    pure fn val(self) Int
    @verify.law pure fn law_positive(x Self) Bool
        ensures result == true
    {
        x.val() > 0
    }
}

pub record PosBox {
    pub n Int
    where n > 0
}

impl PositiveVal for PosBox {
    pub pure fn val(self) Int { self.n }
}

pub record BytePct {
    pub v Int
    where v >= 0 && v <= 100
}

impl PartialEq for BytePct {
    pub pure fn eq(self, other BytePct) Bool { self.v == other.v }
}
impl Eq for BytePct {}
impl PartialOrd for BytePct {
    pub pure fn partial_cmp(self, other BytePct) Option[Int] { Some(self.cmp(other)) }
}
impl Ord for BytePct {
    pub pure fn cmp(self, other BytePct) Int {
        if self.v < other.v { -1 } else if self.v > other.v { 1 } else { 0 }
    }
}
impl Bounded for BytePct {
    pub pure fn min_value() BytePct { BytePct { v = 0 } }
    pub pure fn max_value() BytePct { BytePct { v = 100 } }
}

pub pure fn safe_div[T PositiveVal](num Int, denom T) Int
    requires num >= -1000000 && num <= 1000000
{
    num / denom.val()
}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}

pub fn main() {
    let p = BytePct { v = 42 }
    assert check_refl(p)
    assert BytePct.min_value().v == 0
    assert BytePct.max_value().v == 100
    assert safe_div(100, PosBox { n = 4 }) == 25
    print("SLICE1_OK")
}
"#;
    fs::write(&src_path, src).expect("write slice1_rt.taut");

    for backend in ["auto", "mir"] {
        let out = Command::new(taut_bin())
            .env("TAUT_KOVA_JOBS", "1")
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .expect("run taut");
        assert!(
            out.status.success(),
            "taut run --backend {} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("SLICE1_OK"),
            "backend {} missing SLICE1_OK: {}",
            backend,
            String::from_utf8_lossy(&out.stdout)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slice1_user_verify_law_field_where_lean4_replay_and_sealed_override_cli() {
    let dir = temp_dir("user_law_lean4");
    let signal_path = dir.join("signal.taut");
    let lean_dir = dir.join("lean_signal");
    let signal_src = r#"
import std.verify
pub trait Beacon {
    pure fn signal(self) Int
    @verify.law pure fn lit(a Self) Bool
        ensures result == true
    { a.signal() >= 7 }
}
pub record Lamp { pub watt Int where watt >= 7 }
impl Beacon for Lamp {
    pub pure fn signal(self) Int { self.watt }
}
pub pure fn observer[T Beacon](b T) Bool
    ensures result == true
{ b.signal() >= 7 }
"#;
    fs::write(&signal_path, signal_src).expect("write signal.taut");

    let exp = Command::new(taut_bin())
        .args([
            "check",
            "--export-lean4",
            lean_dir.to_str().unwrap(),
            signal_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --export-lean4 signal.taut");
    assert!(
        exp.status.success(),
        "signal.taut check+export failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );
    let lean_file = lean_dir.join("TautSpec.lean");
    let lean_txt = fs::read_to_string(&lean_file).expect("read signal TautSpec.lean");
    assert!(
        lean_txt.contains("def Lamp.inv") && lean_txt.contains("h_inv_a : Lamp.inv a"),
        "expected field-level `Lamp.inv` hypothesis in TautSpec.lean:\n{lean_txt}"
    );
    let has_sorry_code = lean_txt
        .lines()
        .any(|line| !line.trim_start().starts_with("--") && line.contains("sorry"));
    assert!(!has_sorry_code, "zero sorry allowed in code:\n{lean_txt}");

    if let Some(lean) = find_lean4_bin() {
        let lean_parent = lean.parent().expect("lean parent");
        let cur_path = std::env::var("PATH").unwrap_or_default();
        let new_path = format!("{}:{}", lean_parent.display(), cur_path);
        let audit = Command::new(taut_bin())
            .env("PATH", &new_path)
            .args(["verify-proofs", lean_dir.to_str().unwrap(), "--solver", "lean4"])
            .output()
            .expect("verify-proofs signal");
        assert!(
            audit.status.success(),
            "Lean 4.36.0 audit of signal.taut failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&audit.stdout),
            String::from_utf8_lossy(&audit.stderr)
        );
        let ax_file = dir.join("signal_axioms.lean");
        fs::write(
            &ax_file,
            format!(
                "{lean_txt}\n#print axioms signal.taut_obl_Lamp_Beacon_lit_ensures_0\n"
            ),
        )
        .expect("write signal_axioms.lean");
        let ax_out = Command::new(&lean)
            .arg(&ax_file)
            .output()
            .expect("lean #print axioms signal");
        let ax_stdout = String::from_utf8_lossy(&ax_out.stdout);
        let ax_list_ok = ax_stdout.lines().all(|line| {
            let Some((_, rhs)) = line.split_once("depends on axioms:") else {
                return true;
            };
            rhs.trim()
                .trim_matches(|c| c == '[' || c == ']')
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .all(|ax| matches!(ax, "propext" | "Classical.choice" | "Quot.sound"))
        });
        assert!(
            ax_out.status.success() && !ax_stdout.contains("sorryAx") && ax_list_ok,
            "signal.taut Lean 4 axioms must be strictly standard, got:\nstdout:\n{ax_stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&ax_out.stderr)
        );
    }

    // Negative CLI control: overriding `@verify.law` MUST fail with E0504 + E0505.
    let ov_path = dir.join("override.taut");
    let ov_src = r#"
import std.verify
pub trait Beacon {
    pure fn signal(self) Int
    @verify.law pure fn lit(a Self) Bool ensures result == true { a.signal() >= 7 }
}
pub record Lamp { pub watt Int }
impl Beacon for Lamp {
    pub pure fn signal(self) Int { 0 }
    pub pure fn lit(a Lamp) Bool ensures result == true { true }
}
pub pure fn observer[T Beacon](b T) Bool ensures result == true { b.signal() >= 7 }
pub fn main() { discard print(observer(Lamp { watt = 0 })) }
"#;
    fs::write(&ov_path, ov_src).expect("write override.taut");
    let ov_out = Command::new(taut_bin())
        .args(["check", ov_path.to_str().unwrap()])
        .output()
        .expect("run taut check override.taut");
    let ov_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&ov_out.stdout),
        String::from_utf8_lossy(&ov_out.stderr)
    );
    assert!(
        !ov_out.status.success() && ov_combined.contains("E0504") && ov_combined.contains("E0505"),
        "override.taut MUST fail with E0504 and E0505, got:\n{ov_combined}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slice1_derive_eq_std_and_user_records_plus_helper_field_where_lean4_replay() {
    let dir = temp_dir("derive_eq_and_field_where");
    let src_path = dir.join("handles_and_dates.taut");
    let lean_dir = dir.join("lean_out");
    let src = r#"
import std.collections.{Handle}

@derive(Eq)
pub record UserHandle {
    pub index Int
    pub gen Int
}

pub pure fn max_day(m Int) Int
    requires 1 <= m && m <= 12
    ensures 28 <= result && result <= 31
{
    if m == 2 { 28 } else { 31 }
}

pub record MiniDate {
    pub month Int where 1 <= self && self <= 12
    pub day Int where 1 <= self && self <= max_day(month)
}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}

pub pure fn touch_std_handle(h Handle) Int
    ensures result == h.index
{
    h.index
}

pub fn make_valid_date() MiniDate {
    MiniDate { month = 2, day = 28 }
}

pub fn use_both(h UserHandle) Bool {
    check_refl(h)
}
"#;
    fs::write(&src_path, src).expect("write handles_and_dates.taut");

    let exp = Command::new(taut_bin())
        .args([
            "check",
            "--export-lean4",
            lean_dir.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --export-lean4 handles_and_dates.taut");
    assert!(
        exp.status.success(),
        "handles_and_dates.taut check+export failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );
    let lean_file = lean_dir.join("TautSpec.lean");
    let lean_txt = fs::read_to_string(&lean_file).expect("read TautSpec.lean");
    assert!(
        !lean_txt.contains("def Handle_Eq_law_"),
        "must not emit synthetic std Handle Eq law obligations without Handle_eq:\n{lean_txt}"
    );
    assert!(
        lean_txt.contains("def UserHandle_Eq_law_refl")
            && lean_txt.contains("def UserHandle_Eq_law_sym")
            && lean_txt.contains("def MiniDate.inv"),
        "expected UserHandle Eq laws and deferred MiniDate.inv:\n{lean_txt}"
    );
    assert!(
        lean_txt.find("def max_day") < lean_txt.find("def MiniDate.inv"),
        "MiniDate.inv must be emitted AFTER referenced helper `max_day`:\n{lean_txt}"
    );
    let has_sorry_code = lean_txt
        .lines()
        .any(|line| !line.trim_start().starts_with("--") && line.contains("sorry"));
    assert!(!has_sorry_code, "zero sorry allowed in code:\n{lean_txt}");

    if let Some(lean) = find_lean4_bin() {
        let lean_parent = lean.parent().expect("lean parent");
        let cur_path = std::env::var("PATH").unwrap_or_default();
        let new_path = format!("{}:{}", lean_parent.display(), cur_path);
        let audit = Command::new(taut_bin())
            .env("PATH", &new_path)
            .args(["verify-proofs", lean_dir.to_str().unwrap(), "--solver", "lean4"])
            .output()
            .expect("verify-proofs handles_and_dates.taut");
        assert!(
            audit.status.success(),
            "Lean 4.36.0 audit of handles_and_dates.taut failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&audit.stdout),
            String::from_utf8_lossy(&audit.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
