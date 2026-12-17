//! M5.1 End-to-End Tests for Native `taut-lean` Engine Integration:
//! - Deterministic cross-platform mock tests (run on Linux/macOS/Windows CI without `taut-lean`)
//! - Live real-binary E2E test gated on `TAUT_LEAN_BIN` env var (zero hardcoded user paths).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "taut_m5_lean_e2e_{}_{}_{}",
        tag,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_mock_script(dir: &Path, name: &str, unix_body: &str, win_body: &str) -> PathBuf {
    #[cfg(windows)]
    {
        let _ = unix_body;
        let p = dir.join(format!("{}.cmd", name));
        fs::write(&p, win_body).expect("write mock cmd");
        p
    }
    #[cfg(not(windows))]
    {
        let _ = win_body;
        use std::os::unix::fs::PermissionsExt;
        let p = dir.join(name);
        fs::write(&p, format!("#!/bin/sh\n{}\n", unix_body)).expect("write mock sh");
        let mut perms = fs::metadata(&p).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&p, perms).unwrap();
        p
    }
}

fn find_live_taut_lean_bin() -> Option<PathBuf> {
    taut_verify::find_taut_lean_bin()
}

#[test]
fn cli_help_and_flag_validation_for_taut_lean_and_engine() {
    let h_vp = Command::new(taut_bin())
        .args(["verify-proofs", "--help"])
        .output()
        .expect("run verify-proofs --help");
    assert!(h_vp.status.success());
    let vp_out = String::from_utf8_lossy(&h_vp.stdout);
    assert!(vp_out.contains("taut-lean"), "help missing taut-lean:\n{}", vp_out);
    assert!(
        vp_out.contains("--cross-check-lean"),
        "help missing --cross-check-lean:\n{}",
        vp_out
    );

    let h_lean = Command::new(taut_bin())
        .args(["lean", "--help"])
        .output()
        .expect("run lean --help");
    assert!(h_lean.status.success());
    let lean_out = String::from_utf8_lossy(&h_lean.stdout);
    assert!(
        lean_out.contains("--engine") && lean_out.contains("auto|taut-lean|lean4|both"),
        "help missing --engine modes:\n{}",
        lean_out
    );

    // Invalid `--engine` value must exit with usage code 2.
    let bad_eng = Command::new(taut_bin())
        .args(["lean", "sync", "--engine", "bogus-engine"])
        .output()
        .expect("run lean sync --engine bogus");
    assert_eq!(bad_eng.status.code(), Some(2));
}

#[test]
fn cli_verify_proofs_taut_lean_mock_pass_and_adversarial_fail_closed() {
    let tmp = make_temp_dir("mock_cli");
    let taut_file = tmp.join("sample.taut");
    let export_dir = tmp.join("exported");
    fs::write(
        &taut_file,
        r#"pub record Pair {
    pub a Int
    pub b Int
}

pub pure fn pair_sum(p Pair) Int
    requires p.a >= 0 && p.b >= 0
    ensures result >= p.a
{
    p.a + p.b
}
"#,
    )
    .unwrap();

    let exp = Command::new(taut_bin())
        .args(["check", "--export-lean4"])
        .arg(&export_dir)
        .arg(&taut_file)
        .output()
        .expect("export-lean4");
    assert!(
        exp.status.success(),
        "export failed: stdout={} stderr={}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );

    // 1. Valid mock script -> PASS
    let mock_ok = write_mock_script(
        &tmp,
        "fake-taut-lean-ok",
        "echo \"VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=0 certified=1 transitive_axioms=['Taut.CertifiedOmega']\"\nexit 0",
        "@echo off\r\necho VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=0 certified=1 transitive_axioms=['Taut.CertifiedOmega']\r\nexit /b 0\r\n",
    );
    let vp_ok = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &mock_ok)
        .output()
        .expect("verify-proofs taut-lean ok");
    assert!(
        vp_ok.status.success(),
        "expected PASS with mock taut-lean: stdout={} stderr={}",
        String::from_utf8_lossy(&vp_ok.stdout),
        String::from_utf8_lossy(&vp_ok.stderr)
    );
    assert!(
        String::from_utf8_lossy(&vp_ok.stdout).contains("via `taut-lean`): PASS"),
        "unexpected stdout: {}",
        String::from_utf8_lossy(&vp_ok.stdout)
    );

    // 2. Nonexistent `TAUT_LEAN_BIN` -> FAIL CLOSED
    let missing = tmp.join("nonexistent-taut-lean");
    let vp_missing = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &missing)
        .output()
        .expect("verify-proofs missing taut-lean");
    assert!(!vp_missing.status.success(), "missing taut-lean must fail closed");

    // 3. Disallowed axiom mock -> FAIL CLOSED
    let mock_evil = write_mock_script(
        &tmp,
        "fake-taut-lean-evil",
        "echo \"VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=1 certified=0 transitive_axioms=['Bad.Axiom']\"\nexit 0",
        "@echo off\r\necho VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=1 certified=0 transitive_axioms=['Bad.Axiom']\r\nexit /b 0\r\n",
    );
    let vp_evil = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &mock_evil)
        .output()
        .expect("verify-proofs evil axiom");
    assert!(!vp_evil.status.success(), "disallowed axiom must fail closed");

    // 4. Tampered `TautSpec.lean` with `sorry` -> FAIL CLOSED
    let spec_path = export_dir.join("TautSpec.lean");
    let orig_spec = fs::read_to_string(&spec_path).unwrap();
    fs::write(&spec_path, format!("{}\ntheorem sneak : False := by sorry\n", orig_spec)).unwrap();
    let vp_sorry = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &mock_ok)
        .output()
        .expect("verify-proofs sorry");
    assert!(!vp_sorry.status.success(), "sorry tamper must fail closed");
    fs::write(&spec_path, &orig_spec).unwrap();

    // 5. Corrupted `statement_sha256` -> FAIL CLOSED
    let mpath = export_dir.join("lean4_manifest.json");
    let orig_m = fs::read_to_string(&mpath).unwrap();
    let bad_m = orig_m.replace("\"statement_sha256\": \"", "\"statement_sha256\": \"0000");
    fs::write(&mpath, bad_m).unwrap();
    let vp_sha = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &mock_ok)
        .output()
        .expect("verify-proofs sha");
    assert!(!vp_sha.status.success(), "corrupted sha256 must fail closed");

    let _ = fs::remove_dir_all(&tmp);
}

#[cfg(unix)]
#[test]
fn cli_verify_proofs_taut_lean_sigpipe_safe_on_immediate_exit_worker() {
    use std::os::unix::process::ExitStatusExt;

    let tmp = make_temp_dir("sigpipe_cli");
    let taut_file = tmp.join("sample.taut");
    let export_dir = tmp.join("exported");
    fs::write(
        &taut_file,
        "pub pure fn inc(x Int) Int\n    requires x >= 0\n    ensures result > x\n{\n    x + 1\n}\n",
    )
    .unwrap();

    let exp = Command::new(taut_bin())
        .args(["check", "--export-lean4"])
        .arg(&export_dir)
        .arg(&taut_file)
        .output()
        .expect("export-lean4");
    assert!(exp.status.success(), "export failed");

    // 1. Legacy mock that closes stdin and exits 1 immediately on `worker` (without reading stdin).
    //    `taut-cli` runs with `SIGPIPE = SIG_DFL` (D-20), so unguarded pipe writes would kill `taut`
    //    with signal 13 and empty stdout/stderr instead of falling back cleanly to `verify-file`.
    let mock_fast_exit = write_mock_script(
        &tmp,
        "fake-taut-lean-fast-exit",
        "if [ \"$1\" = \"worker\" ]; then exec <&-; exit 1; fi\necho \"VERIFIED [lean4-native, mode=compatible] decls=3 thms=1 defs=2 inds=0 axioms=0 certified=1 transitive_axioms=['Taut.CertifiedOmega']\"\nexit 0",
        "",
    );
    for iter in 0..5 {
        let out = Command::new(taut_bin())
            .args(["verify-proofs"])
            .arg(&export_dir)
            .args(["--solver", "taut-lean"])
            .env("TAUT_LEAN_BIN", &mock_fast_exit)
            .output()
            .expect("verify-proofs fast-exit mock");
        assert_ne!(
            out.status.signal(),
            Some(13),
            "iter {}: `taut` was killed by SIGPIPE (signal 13)!",
            iter
        );
        assert!(
            out.status.success(),
            "iter {}: expected clean fallback to verify-file PASS: status={:?} stdout={} stderr={}",
            iter,
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Instant-exit native binary (`/usr/bin/false` or `/bin/false`) that terminates in <100us
    //    before parent `write_all`: MUST fail closed with exit code 1 and diagnostics, NEVER signal 13!
    let false_bin = ["/usr/bin/false", "/bin/false"]
        .into_iter()
        .map(PathBuf::from)
        .find(|p| p.is_file());
    if let Some(fb) = false_bin {
        for iter in 0..5 {
            let out = Command::new(taut_bin())
                .args(["verify-proofs"])
                .arg(&export_dir)
                .args(["--solver", "taut-lean"])
                .env("TAUT_LEAN_BIN", &fb)
                .output()
                .expect("verify-proofs instant-exit binary");
            assert_ne!(
                out.status.signal(),
                Some(13),
                "iter {}: `taut` was killed by SIGPIPE (signal 13) against `{}`!",
                iter,
                fb.display()
            );
            assert_eq!(
                out.status.code(),
                Some(1),
                "iter {}: expected clean fail-closed exit code 1, got {:?} stdout={} stderr={}",
                iter,
                out.status,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                !out.stderr.is_empty() || !out.stdout.is_empty(),
                "iter {}: expected diagnostic output, not silent crash",
                iter
            );
        }
    }

    // 3. Worker passes `ping` handshake, then immediately closes stdin & crashes on first `verify`,
    //    and succeeds after respawn -> MUST survive SIGPIPE=SIG_DFL, respawn once, and PASS!
    let marker = tmp.join("crashed_once");
    let mock_crash_recover = write_mock_script(
        &tmp,
        "fake-taut-lean-crash-sigpipe",
        &format!(
            "if [ \"$1\" = \"worker\" ]; then\n\
  IFS= read -r _ping\n\
  printf '{{\"id\":0,\"ok\":true,\"pong\":true}}\\n'\n\
  if [ ! -f \"{marker}\" ]; then\n\
    touch \"{marker}\"\n\
    exec <&-\n\
    exit 1\n\
  fi\n\
  while IFS= read -r line; do\n\
    id=$(printf '%s\\n' \"$line\" | sed -n 's/.*\"id\":\\([0-9][0-9]*\\).*/\\1/p')\n\
    case \"$line\" in\n\
      *'\"cmd\":\"shutdown\"'*) exit 0 ;;\n\
      *) printf '{{\"id\":%s,\"ok\":true,\"mode\":\"compatible\",\"decls\":3,\"thms\":1,\"defs\":2,\"inds\":0,\"axioms\":0,\"certified\":1,\"transitive_axioms\":[\"Taut.CertifiedOmega\"]}}\\n' \"$id\" ;;\n\
    esac\n\
  done\n\
  exit 0\n\
fi\n\
exit 1",
            marker = marker.display()
        ),
        "",
    );
    let out_rec = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &mock_crash_recover)
        .output()
        .expect("verify-proofs crash recover under SIGPIPE=SIG_DFL");
    assert_ne!(
        out_rec.status.signal(),
        Some(13),
        "`taut` was killed by SIGPIPE (signal 13) during worker crash recovery!"
    );
    assert!(
        out_rec.status.success(),
        "expected respawn recovery PASS: status={:?} stdout={} stderr={}",
        out_rec.status,
        String::from_utf8_lossy(&out_rec.stdout),
        String::from_utf8_lossy(&out_rec.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn live_real_taut_lean_full_workflow_and_adversarial_e2e() {
    let Some(tl_bin) = find_live_taut_lean_bin() else {
        eprintln!("skipping live real-binary taut-lean E2E: `taut-lean` not found via TAUT_LEAN_BIN or PATH");
        return;
    };

    let tmp = make_temp_dir("live_workflow");
    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"m5_live_demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let lean_dir = tmp.join("proofs").join("lean4");
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(
        lean_dir.join("DemoProofs.lean"),
        r#"import TautSpecDefs
open TautSpec_demo

theorem double_pos_proved : TautObligation.double_pos_ensures := by
  dsimp only [TautObligation.double_pos_ensures, TautObligation.double_pos_ensures_0, double_pos]
  intro x h
  omega
"#,
    )
    .unwrap();

    let demo_taut = tmp.join("demo.taut");
    fs::write(
        &demo_taut,
        r#"import std.verify

pub record Pair {
    pub a Int
    pub b Int
}

pub enum Color {
    Red,
    Green,
    Blue,
}

pub pure fn add_pos(x Int, y Int) Int
    requires x >= 0 && y >= 0
    ensures result >= x && result >= y
{
    x + y
}

@verify.lean("proofs/lean4/DemoProofs.lean#double_pos_proved")
pub pure fn double_pos(x Int) Int
    requires x >= 0
    ensures result >= x && result == x + x
{
    x + x
}

pub pure fn pair_sum(p Pair) Int
    requires p.a >= 0 && p.b >= 0
    ensures result >= p.a
{
    p.a + p.b
}

pub pure fn color_code(c Color) Int
    ensures result >= 0 && result <= 2
{
    match c {
        Color.Red => 0,
        Color.Green => 1,
        Color.Blue => 2,
    }
}

pub pure fn read_byte_at(buf Bytes, off Int) Int
    requires off >= 0 && off < buf.len()
    ensures result == buf[off].as(Int)
{
    buf[off].as(Int)
}
"#,
    )
    .unwrap();

    // 1. Run `taut lean sync --engine taut-lean` -> verify `.taut/lean4_receipt.json` is written!
    let t_sync0 = Instant::now();
    let sync_out = Command::new(taut_bin())
        .args(["lean", "sync", "--engine", "taut-lean"])
        .arg(&demo_taut)
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run taut lean sync --engine taut-lean");
    let sync_ms = t_sync0.elapsed().as_secs_f64() * 1000.0;
    let sync_stdout = String::from_utf8_lossy(&sync_out.stdout);
    let sync_stderr = String::from_utf8_lossy(&sync_out.stderr);
    assert!(
        sync_out.status.success(),
        "taut lean sync --engine taut-lean failed:\nstdout:\n{}\nstderr:\n{}",
        sync_stdout,
        sync_stderr
    );
    assert!(
        sync_stdout.contains("engine=taut-lean"),
        "expected engine=taut-lean in sync output:\n{}",
        sync_stdout
    );
    let receipt_path = tmp.join(".taut").join("lean4_receipt.json");
    assert!(receipt_path.is_file(), "expected .taut/lean4_receipt.json to be written");
    let receipt_txt = fs::read_to_string(&receipt_path).unwrap();
    assert!(
        receipt_txt.contains("taut-lean (lean4-native)"),
        "expected taut-lean engine tag in receipt:\n{}",
        receipt_txt
    );

    // 2. Run `taut check --export-lean4 <export_dir> demo.taut` -> verify `[OK:Lean4]` acceptance!
    let export_dir = tmp.join("exported");
    let chk = Command::new(taut_bin())
        .args(["check", "--export-lean4"])
        .arg(&export_dir)
        .arg(&demo_taut)
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run taut check --export-lean4");
    let chk_stdout = String::from_utf8_lossy(&chk.stdout);
    let chk_stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk.status.success(),
        "taut check failed after taut lean sync --engine taut-lean:\nstdout:\n{}\nstderr:\n{}",
        chk_stdout,
        chk_stderr
    );
    assert!(
        chk_stdout.contains("[OK:Lean4]") && chk_stdout.contains("double_pos"),
        "expected [OK:Lean4] for double_pos:\n{}",
        chk_stdout
    );

    // 3. Run `taut verify-proofs <export_dir> --solver taut-lean` (verbatim Bytes/tautIdx/TautGet!)
    let exported_spec = fs::read_to_string(export_dir.join("TautSpec.lean")).unwrap();
    assert!(
        exported_spec.contains("def tautIdx") && exported_spec.contains("class TautGet"),
        "expected verbatim LEAN4_CORE_PRELUDE with tautIdx & TautGet in TautSpec.lean"
    );
    assert!(
        exported_spec.contains("(Int.ofNat ((tautIdx buf off)).toNat)"),
        "expected verbatim Bytes indexing obligation in TautSpec.lean"
    );

    let t_tl0 = Instant::now();
    let vp_tl = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("verify-proofs --solver taut-lean");
    let tl_ms = t_tl0.elapsed().as_secs_f64() * 1000.0;
    let vp_tl_stdout = String::from_utf8_lossy(&vp_tl.stdout);
    assert!(
        vp_tl.status.success(),
        "verify-proofs --solver taut-lean failed:\nstdout:\n{}\nstderr:\n{}",
        vp_tl_stdout,
        String::from_utf8_lossy(&vp_tl.stderr)
    );
    assert!(
        vp_tl_stdout.contains("PASS (5/5"),
        "expected 5/5 PASS (incl. verbatim Bytes indexing):\n{}",
        vp_tl_stdout
    );

    // 3b. Verify `--no-lean-worker` clean-process replay parity on the exact same verbatim export!
    let t_now0 = Instant::now();
    let vp_now = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean", "--no-lean-worker"])
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("verify-proofs --solver taut-lean --no-lean-worker");
    let now_ms = t_now0.elapsed().as_secs_f64() * 1000.0;
    assert!(
        vp_now.status.success(),
        "verify-proofs --solver taut-lean --no-lean-worker failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&vp_now.stdout),
        String::from_utf8_lossy(&vp_now.stderr)
    );
    assert!(
        String::from_utf8_lossy(&vp_now.stdout).contains("PASS (5/5"),
        "expected 5/5 PASS with --no-lean-worker:\n{}",
        String::from_utf8_lossy(&vp_now.stdout)
    );

    // Compare against official `lean` when installed AND test `--cross-check-lean` dual-oracle!
    let has_official_lean = Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if has_official_lean {
        let t_ln0 = Instant::now();
        let vp_ln = Command::new(taut_bin())
            .args(["verify-proofs"])
            .arg(&export_dir)
            .args(["--solver", "lean4-kernel"])
            .env("TAUT_LEAN_BIN", &tl_bin)
            .output()
            .expect("verify-proofs --solver lean4-kernel");
        let ln_ms = t_ln0.elapsed().as_secs_f64() * 1000.0;
        assert!(
            vp_ln.status.success(),
            "official lean4-kernel failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&vp_ln.stdout),
            String::from_utf8_lossy(&vp_ln.stderr)
        );

        let vp_cc = Command::new(taut_bin())
            .args(["verify-proofs"])
            .arg(&export_dir)
            .args(["--solver", "taut-lean", "--cross-check-lean"])
            .env("TAUT_LEAN_BIN", &tl_bin)
            .output()
            .expect("verify-proofs --solver taut-lean --cross-check-lean");
        assert!(
            vp_cc.status.success(),
            "cross-check-lean failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&vp_cc.stdout),
            String::from_utf8_lossy(&vp_cc.stderr)
        );
        assert!(
            String::from_utf8_lossy(&vp_cc.stdout).contains("taut-lean+lean4-kernel"),
            "expected dual-oracle solver label:\n{}",
            String::from_utf8_lossy(&vp_cc.stdout)
        );

        let vp_all = Command::new(taut_bin())
            .args(["verify-proofs"])
            .arg(&export_dir)
            .args(["--solver", "all"])
            .env("TAUT_LEAN_BIN", &tl_bin)
            .output()
            .expect("verify-proofs --solver all");
        assert!(
            vp_all.status.success(),
            "verify-proofs --solver all failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&vp_all.stdout),
            String::from_utf8_lossy(&vp_all.stderr)
        );
        assert!(
            String::from_utf8_lossy(&vp_all.stdout).contains("taut-lean+lean4-kernel"),
            "expected dual-oracle solver label for --solver all:\n{}",
            String::from_utf8_lossy(&vp_all.stdout)
        );

        let sync_auto = Command::new(taut_bin())
            .args(["lean", "sync", "--engine", "auto"])
            .arg(&demo_taut)
            .env("TAUT_LEAN_BIN", &tl_bin)
            .output()
            .expect("taut lean sync --engine auto");
        assert!(
            sync_auto.status.success(),
            "taut lean sync --engine auto failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&sync_auto.stdout),
            String::from_utf8_lossy(&sync_auto.stderr)
        );
        assert!(
            String::from_utf8_lossy(&sync_auto.stdout).contains("engine=taut-lean"),
            "expected auto mode to use fast taut-lean path:\n{}",
            String::from_utf8_lossy(&sync_auto.stdout)
        );

        let sync_both = Command::new(taut_bin())
            .args(["lean", "sync", "--engine", "both"])
            .arg(&demo_taut)
            .env("TAUT_LEAN_BIN", &tl_bin)
            .output()
            .expect("taut lean sync --engine both");
        assert!(
            sync_both.status.success(),
            "taut lean sync --engine both failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&sync_both.stdout),
            String::from_utf8_lossy(&sync_both.stderr)
        );
        eprintln!(
            "[M5.2 LIVE BENCH] verify-proofs(5 verbatim thms incl. Bytes): taut-lean(worker)={:.1}ms vs taut-lean(--no-lean-worker)={:.1}ms vs official lean4-kernel={:.1}ms (speedup={:.1}x); lean sync(--engine taut-lean)={:.1}ms",
            tl_ms,
            now_ms,
            ln_ms,
            ln_ms / tl_ms.max(0.1),
            sync_ms
        );
    } else {
        eprintln!(
            "[M5.2 LIVE BENCH] verify-proofs(5 verbatim thms incl. Bytes): taut-lean(worker)={:.1}ms vs taut-lean(--no-lean-worker)={:.1}ms; lean sync(--engine taut-lean)={:.1}ms",
            tl_ms, now_ms, sync_ms
        );
    }

    // 4. Adversarial tamper checks — ALL MUST FAIL CLOSED under `--solver taut-lean`!
    // 4a. False omega goal (`1 = 2 := by omega`)
    let bad_omega = tmp.join("bad_omega.lean");
    fs::write(&bad_omega, "theorem bogus : 1 = 2 := by omega\n").unwrap();
    let r_omega = Command::new(taut_bin())
        .args(["verify-proofs", "--solver", "taut-lean", "--lean"])
        .arg(&bad_omega)
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run adversarial omega");
    assert!(!r_omega.status.success(), "1 = 2 := by omega must fail closed");

    // 4b. Custom `axiom`
    let bad_axiom = tmp.join("bad_axiom.lean");
    fs::write(&bad_axiom, "axiom forged : False\ntheorem cheat : False := forged\n").unwrap();
    let r_ax = Command::new(taut_bin())
        .args(["verify-proofs", "--solver", "taut-lean", "--lean"])
        .arg(&bad_axiom)
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run adversarial axiom");
    assert!(!r_ax.status.success(), "custom axiom must fail closed");

    // 4c. `sorry` in exported `TautSpec.lean`
    let spec_path = export_dir.join("TautSpec.lean");
    let orig_spec = fs::read_to_string(&spec_path).unwrap();
    fs::write(&spec_path, format!("{}\ntheorem sneak : False := by sorry\n", orig_spec)).unwrap();
    let r_sorry = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run adversarial sorry");
    assert!(!r_sorry.status.success(), "sorry tamper must fail closed");
    fs::write(&spec_path, &orig_spec).unwrap();

    // 4d. Corrupted SHA-256 in `lean4_manifest.json`
    let mpath = export_dir.join("lean4_manifest.json");
    let orig_m = fs::read_to_string(&mpath).unwrap();
    let bad_m = orig_m.replace("\"statement_sha256\": \"", "\"statement_sha256\": \"dead");
    fs::write(&mpath, bad_m).unwrap();
    let r_sha = Command::new(taut_bin())
        .args(["verify-proofs"])
        .arg(&export_dir)
        .args(["--solver", "taut-lean"])
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run adversarial sha");
    assert!(!r_sha.status.success(), "corrupted SHA-256 must fail closed");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn live_real_taut_lean_sync_multi_theorem_persistent_worker_batch_e2e() {
    let Some(tl_bin) = find_live_taut_lean_bin() else {
        eprintln!("skipping live multi-theorem batch benchmark: `taut-lean` not found");
        return;
    };

    let tmp = make_temp_dir("live_batch_sync");
    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"m52_batch\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let lean_dir = tmp.join("proofs").join("lean4");
    fs::create_dir_all(&lean_dir).unwrap();

    let mut taut_src = String::from("import std.verify\n\n");
    let mut lean_proofs = String::from("import TautSpecDefs\nopen TautSpec_batch\n\n");
    const N: usize = 8;
    for i in 0..N {
        taut_src.push_str(&format!(
            "@verify.lean(\"proofs/lean4/BatchProofs.lean#inc_{i}_ok\")\n\
             pub pure fn inc_{i}(x Int) Int\n\
                 requires x >= 0\n\
                 ensures result == x + {k} && result > x\n\
             {{\n\
                 x + {k}\n\
             }}\n\n",
            i = i,
            k = i + 1
        ));
        lean_proofs.push_str(&format!(
            "theorem inc_{i}_ok : TautObligation.inc_{i}_ensures := by\n  dsimp only [TautObligation.inc_{i}_ensures, TautObligation.inc_{i}_ensures_0, inc_{i}]\n  intro x h\n  omega\n\n",
            i = i
        ));
    }
    let batch_taut = tmp.join("batch.taut");
    fs::write(&batch_taut, &taut_src).unwrap();
    fs::write(lean_dir.join("BatchProofs.lean"), &lean_proofs).unwrap();

    // 1. Warm persistent worker inside `taut lean sync --engine taut-lean` (8 external theorems in 1 CLI run)
    let t_w0 = Instant::now();
    let out_w = Command::new(taut_bin())
        .args(["lean", "sync", "--engine", "taut-lean"])
        .arg(&batch_taut)
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("taut lean sync --engine taut-lean (worker)");
    let worker_ms = t_w0.elapsed().as_secs_f64() * 1000.0;
    assert!(
        out_w.status.success(),
        "batch sync (worker) failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_w.stdout),
        String::from_utf8_lossy(&out_w.stderr)
    );

    // 2. Cold one-shot `verify-file` via `TAUT_LEAN_NO_WORKER=1`
    let t_c0 = Instant::now();
    let out_c = Command::new(taut_bin())
        .args(["lean", "sync", "--engine", "taut-lean"])
        .arg(&batch_taut)
        .env("TAUT_LEAN_BIN", &tl_bin)
        .env("TAUT_LEAN_NO_WORKER", "1")
        .output()
        .expect("taut lean sync --engine taut-lean (no-worker)");
    let cold_ms = t_c0.elapsed().as_secs_f64() * 1000.0;
    assert!(
        out_c.status.success(),
        "batch sync (no-worker) failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_c.stdout),
        String::from_utf8_lossy(&out_c.stderr)
    );

    let has_official_lean = Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if has_official_lean {
        let t_l0 = Instant::now();
        let out_l = Command::new(taut_bin())
            .args(["lean", "sync", "--engine", "lean4"])
            .arg(&batch_taut)
            .env("TAUT_LEAN_BIN", &tl_bin)
            .output()
            .expect("taut lean sync --engine lean4");
        let lean_ms = t_l0.elapsed().as_secs_f64() * 1000.0;
        assert!(
            out_l.status.success(),
            "batch sync (lean4) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out_l.stdout),
            String::from_utf8_lossy(&out_l.stderr)
        );
        eprintln!(
            "[M5.2 LIVE CLI BATCH] taut lean sync ({N} @verify.lean thms): taut-lean(worker)={:.1}ms vs taut-lean(no-worker)={:.1}ms ({:.2}x) vs official lean4={:.1}ms ({:.1}x)",
            worker_ms,
            cold_ms,
            cold_ms / worker_ms.max(0.1),
            lean_ms,
            lean_ms / worker_ms.max(0.1),
        );
    } else {
        eprintln!(
            "[M5.2 LIVE CLI BATCH] taut lean sync ({N} @verify.lean thms): taut-lean(worker)={:.1}ms vs taut-lean(no-worker)={:.1}ms ({:.2}x)",
            worker_ms,
            cold_ms,
            cold_ms / worker_ms.max(0.1),
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
