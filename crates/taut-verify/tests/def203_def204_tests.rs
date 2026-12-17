//! Regression tests for DEF-203 (`pub(pkg)` / private visibility enforcement on `impl`
//! inherent associated & instance methods) and DEF-204 (record `where` invariant sealing
//! across `if`/`match` branches with `Bytes.clear()` + conjunct framing, plus sound
//! `modifies` propagation through `ExprKind::Try` `?`).

use std::path::Path;
use taut_syntax::parse;
use taut_verify::check_program;

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).expect("create parent dirs");
    }
    std::fs::write(path, content).expect("write test file");
}

// =========================================================================
// DEF-204: Record `where` invariant sealing & conjunct framing
// =========================================================================

#[test]
fn def204_async_byte_stream_clear_and_reset_passes() {
    // 1. Minimal repro: `if` without `else` calling `self.buf.clear(); self.read_pos = 0`.
    let minimal = r#"
pub record S {
    buf Bytes
    read_pos Int
} where read_pos >= 0 && read_pos <= len(buf)

impl S {
    pub pure fn read_chunk(inout self, max_bytes Int) Bytes {
        let rem = len(self.buf) - self.read_pos
        if rem <= 0 || max_bytes <= 0 { return Bytes.new(0) }
        let n = if max_bytes < rem { max_bytes } else { rem }
        self.read_pos += n
        if self.read_pos == len(self.buf) {
            self.buf.clear()
            self.read_pos = 0
        }
        Bytes.new(0)
    }
}
"#;
    let prog = parse(minimal).expect("parse minimal def204");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "minimal AsyncByteStream.read_chunk repro must pass, got: {:?}",
        rep.diagnostics
    );

    // 2. Full AsyncByteStream shape with unrelated `cap >= 0` conjunct, early `return`
    //    guards, post-`if` `assert`s, and `ensures`.
    let full = r#"
pub record AsyncByteStream {
    buf Bytes
    read_pos Int
    pub cap Int
    closed_reader Bool
} where read_pos >= 0 && read_pos <= len(buf) && cap >= 0

impl AsyncByteStream {
    pub pure fn read_chunk(inout self, max_bytes Int) Bytes
        ensures self.cap >= 0
    {
        if self.closed_reader {
            return Bytes.new(0)
        }
        let rem = len(self.buf) - self.read_pos
        if rem <= 0 || max_bytes <= 0 {
            return Bytes.new(0)
        }
        let n = if max_bytes < rem { max_bytes } else { rem }
        var out = Bytes.new(0)
        out.append_range(self.buf, self.read_pos, n)
        self.read_pos += n
        if self.read_pos == len(self.buf) {
            self.buf.clear()
            self.read_pos = 0
        }
        assert self.read_pos >= 0 && self.read_pos <= len(self.buf)
        out
    }

    pub pure fn match_reset(inout self, mode Int, max_bytes Int) {
        let rem = len(self.buf) - self.read_pos
        if rem <= 0 || max_bytes <= 0 { return }
        let n = if max_bytes < rem { max_bytes } else { rem }
        self.read_pos += n
        match mode {
            0 => {
                self.buf.clear()
                self.read_pos = 0
            }
            _ => {}
        }
        assert self.read_pos <= len(self.buf)
    }
}
"#;
    let prog_full = parse(full).expect("parse full AsyncByteStream");
    let rep_full = check_program(&prog_full);
    assert!(
        rep_full.ok,
        "full AsyncByteStream with cap>=0 conjunct and match_reset must pass, got: {:?}",
        rep_full.diagnostics
    );
}

#[test]
fn def204_negative_controls_fail_closed_with_e0421() {
    // 1. Missing `self.read_pos = 0` after `self.buf.clear()` -> MUST fail with E0421!
    let missing_reset = r#"
pub record S {
    buf Bytes
    read_pos Int
    pub cap Int
} where read_pos >= 0 && read_pos <= len(buf) && cap >= 0

impl S {
    pub pure fn bad_read_chunk(inout self, max_bytes Int) Bytes {
        let rem = len(self.buf) - self.read_pos
        if rem <= 0 || max_bytes <= 0 { return Bytes.new(0) }
        let n = if max_bytes < rem { max_bytes } else { rem }
        self.read_pos += n
        if self.read_pos == len(self.buf) {
            self.buf.clear()
        }
        Bytes.new(0)
    }
}
"#;
    let prog = parse(missing_reset).expect("parse missing_reset");
    let rep = check_program(&prog);
    assert!(
        !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0421"),
        "missing `self.read_pos = 0` after `self.buf.clear()` must fail with E0421, got: {:?}",
        rep.diagnostics
    );

    // 2. Implicit `else` branch violates `read_pos <= len(buf)` -> MUST fail with E0421!
    let bad_implicit_else = r#"
pub record S {
    buf Bytes
    read_pos Int
} where read_pos >= 0 && read_pos <= len(buf)

impl S {
    pub pure fn bad_else(inout self, max_bytes Int) {
        if max_bytes <= 0 { return }
        self.read_pos += max_bytes
        if self.read_pos > len(self.buf) + 1 {
            self.read_pos = 0
        }
    }
}
"#;
    let prog2 = parse(bad_implicit_else).expect("parse bad_implicit_else");
    let rep2 = check_program(&prog2);
    assert!(
        !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "E0421"),
        "implicit else branch violating invariant must fail with E0421, got: {:?}",
        rep2.diagnostics
    );

    // 3. Unrelated conjunct `cap >= 0` broken inside `then` -> MUST fail with E0421!
    let broken_cap = r#"
pub record S {
    buf Bytes
    read_pos Int
    pub cap Int
} where read_pos >= 0 && read_pos <= len(buf) && cap >= 0

impl S {
    pub pure fn bad_cap(inout self, max_bytes Int) {
        let rem = len(self.buf) - self.read_pos
        if rem <= 0 || max_bytes <= 0 { return }
        let n = if max_bytes < rem { max_bytes } else { rem }
        self.read_pos += n
        if self.read_pos == len(self.buf) {
            self.buf.clear()
            self.read_pos = 0
            self.cap = -1
        }
    }
}
"#;
    let prog3 = parse(broken_cap).expect("parse broken_cap");
    let rep3 = check_program(&prog3);
    assert!(
        !rep3.ok && rep3.diagnostics.iter().any(|d| d.code == "E0421"),
        "breaking `cap >= 0` inside `then` must fail with E0421, got: {:?}",
        rep3.diagnostics
    );
}

#[test]
fn def204_modifies_through_try_operator_blocks_vacuous_narrowing_cast_proof() {
    // Regression guard for DEF-204 item 2 (soundness fix in #351 `9cb2171c`):
    // `dispatch` mutates `self.xs` via `self.inner()?` (`ExprKind::Try`), so `assert rt.xs.len() == 1`
    // MUST be invalidated across `rt.dispatch()`, preventing a vacuous contradiction with
    // `assert rt.xs.len() == 0` that would otherwise falsely discharge `f.as(Int32)`.
    let src = r#"
record Rt {
    xs List[Int]
}

impl Rt {
    fn inner(inout self) Result[Option[Int], Int] {
        self.xs.push(1)
        Ok(Some(0))
    }

    pub fn dispatch(inout self) Result[Int, Int] {
        if let Some(r) = self.inner()? {
            return Ok(r)
        }
        Ok(0)
    }
}

pub fn check_no_vacuous_cast(u UInt64) Int32 {
    var rt = Rt { xs = [1] }
    let f = (u & 0xFFFFFFFFu64).as(Int)
    assert rt.xs.len() == 1
    assert rt.dispatch().is_ok()
    assert rt.xs.len() == 0
    f.as(Int32)
}
"#;
    let prog = parse(src).expect("parse modifies try soundness test");
    let rep = check_program(&prog);
    assert!(
        !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0413"),
        "unproved `(u & 0xFFFFFFFFu64).as(Int).as(Int32)` must fail with E0413, got: {:?}",
        rep.diagnostics
    );
}

// =========================================================================
// DEF-203: `pub(pkg)` and private visibility on `impl` methods
// =========================================================================

#[test]
fn def203_impl_method_pub_pkg_and_private_visibility_enforced_across_packages() {
    let pid = std::process::id();
    let ws = std::env::temp_dir().join(format!("taut_def203_method_vis_{}", pid));
    let _ = std::fs::remove_dir_all(&ws);

    let pkg_a = ws.join("pkg_a");
    let pkg_b = ws.join("pkg_b");

    // Package A manifest root (`pkg_a/taut.toml`)
    write_file(
        &pkg_a.join("taut.toml"),
        "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n",
    );
    // Defining package `pkg_a/core/foo.taut`
    write_file(
        &pkg_a.join("core").join("foo.taut"),
        r#"
pub trait Showable {
    pure fn show(self) Int
}

pub trait Taggable {
    pure fn tag_val(self) Int
}

pub record Foo {
    x Int
}

impl Foo {
    pub pure fn public_ctor(x Int) Foo { Foo { x = x } }
    pub pure fn public_method(self) Int { self.x }

    pub(pkg) pure fn secret_ctor(x Int) Foo { Foo { x = x + 1 } }
    pub(pkg) pure fn secret_method(self) Int { self.x + 10 }

    pure fn priv_ctor(x Int) Foo { Foo { x = x + 2 } }
    pure fn priv_method(self) Int { self.x + 20 }

    pure fn tag_val(self) Int { self.x + 30 }
}

impl Showable for Foo {
    pure fn show(self) Int { self.x + 40 }
}

impl Taggable for Foo {}

pub record Wrap[T] {
    val T
}

impl[T] Wrap[T] {
    pub pure fn new(v T) Wrap[T] { Wrap { val = v } }
    pub(pkg) pure fn pkg_new(v T) Wrap[T] { Wrap { val = v } }
    pub(pkg) pure fn pkg_get(self) T { self.val }
}
"#,
    );
    // Same-package sibling file `pkg_a/core/same_pkg.taut`:
    // may call `pub`, `pub(pkg)`, AND private inherent methods!
    write_file(
        &pkg_a.join("core").join("same_pkg.taut"),
        r#"
pub pure fn same_pkg_all() Int {
    let a = Foo.public_ctor(1)
    let b = Foo.secret_ctor(2)
    let c = Foo.priv_ctor(3)
    let w = Wrap[Int].pkg_new(4)
    a.public_method() + b.secret_method() + c.priv_method() + w.pkg_get()
}
"#,
    );

    // Sibling sub-package under SAME manifest root `pkg_a`:
    // 1. Calling `pub(pkg)` + `pub` assoc & instance methods -> MUST PASS!
    write_file(
        &pkg_a.join("sib_ok").join("main.taut"),
        r#"
import pkg_a.core.{Foo, Wrap}

pub pure fn main() Int {
    let f = Foo.secret_ctor(1)
    let g = Foo.public_ctor(2)
    let w = Wrap[Int].pkg_new(3)
    f.secret_method() + g.public_method() + w.pkg_get()
}
"#,
    );
    // 2. Sibling sub-package calling private assoc method -> MUST FAIL E0105!
    write_file(
        &pkg_a.join("sib_priv_assoc").join("main.taut"),
        r#"
import pkg_a.core.{Foo}

pub pure fn main() Int {
    let f = Foo.priv_ctor(1)
    f.public_method()
}
"#,
    );
    // 3. Sibling sub-package calling private instance method -> MUST FAIL E0105!
    write_file(
        &pkg_a.join("sib_priv_inst").join("main.taut"),
        r#"
import pkg_a.core.{Foo}

pub pure fn main() Int {
    let f = Foo.public_ctor(1)
    f.priv_method()
}
"#,
    );

    // External package B (SEPARATE `taut.toml` manifest root depending on `pkg_a`)
    write_file(
        &pkg_b.join("taut.toml"),
        "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_a]\npath = \"../pkg_a\"\n",
    );
    // 1. External package calling `pub` methods + `pub trait` impl methods -> MUST PASS!
    write_file(
        &pkg_b.join("ext_pub_ok").join("main.taut"),
        r#"
import pkg_a.core.{Foo, Wrap, same_pkg_all}

pub pure fn main() Int {
    let f = Foo.public_ctor(5)
    let _w = Wrap[Int].new(6)
    f.public_method() + f.show() + f.tag_val() + same_pkg_all()
}
"#,
    );
    // 2. External package calling `pub(pkg)` assoc method -> MUST FAIL E0105!
    write_file(
        &pkg_b.join("ext_pkg_assoc").join("main.taut"),
        r#"
import pkg_a.core.{Foo}

pub pure fn main() Int {
    let f = Foo.secret_ctor(1)
    f.public_method()
}
"#,
    );
    // 3. External package calling `pub(pkg)` instance method -> MUST FAIL E0105!
    write_file(
        &pkg_b.join("ext_pkg_inst").join("main.taut"),
        r#"
import pkg_a.core.{Foo}

pub pure fn main() Int {
    let f = Foo.public_ctor(1)
    f.secret_method()
}
"#,
    );
    // 4. External package calling `pub(pkg)` generic container assoc method -> MUST FAIL E0105!
    write_file(
        &pkg_b.join("ext_pkg_generic_assoc").join("main.taut"),
        r#"
import pkg_a.core.{Wrap}

pub pure fn main() Int {
    let _w = Wrap[Int].pkg_new(1)
    0
}
"#,
    );
    // 5. External package calling `pub(pkg)` generic container instance method -> MUST FAIL E0105!
    write_file(
        &pkg_b.join("ext_pkg_generic_inst").join("main.taut"),
        r#"
import pkg_a.core.{Wrap}

pub pure fn main() Int {
    let w = Wrap[Int].new(1)
    w.pkg_get()
}
"#,
    );
    // 6. External package calling `pub(pkg)` assoc method inside a `const` -> MUST FAIL E0105!
    write_file(
        &pkg_b.join("ext_pkg_const").join("main.taut"),
        r#"
import pkg_a.core.{Foo}

pub const LEAKED Foo = Foo.secret_ctor(1)

pub pure fn main() Int {
    LEAKED.public_method()
}
"#,
    );
    // 7. External package calling private assoc method -> MUST FAIL E0105!
    write_file(
        &pkg_b.join("ext_priv_assoc").join("main.taut"),
        r#"
import pkg_a.core.{Foo}

pub pure fn main() Int {
    let f = Foo.priv_ctor(1)
    f.public_method()
}
"#,
    );
    // 8. External package calling private instance method -> MUST FAIL E0105!
    write_file(
        &pkg_b.join("ext_priv_inst").join("main.taut"),
        r#"
import pkg_a.core.{Foo}

pub pure fn main() Int {
    let f = Foo.public_ctor(1)
    f.priv_method()
}
"#,
    );

    // Run positive checks
    for (label, entry) in [
        ("same_pkg", pkg_a.join("core").join("same_pkg.taut")),
        ("sibling_pub_pkg_ok", pkg_a.join("sib_ok").join("main.taut")),
        ("external_pub_ok", pkg_b.join("ext_pub_ok").join("main.taut")),
    ] {
        let prog = taut_pkg::load_package(&entry, taut_pkg::LoadMode::Production)
            .unwrap_or_else(|e| panic!("{label}: load_package failed: {e}"));
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "{label}: expected PASS, got diagnostics: {:?}",
            rep.diagnostics
        );
    }

    // Run negative checks (every one MUST fail with E0105!)
    for (label, entry) in [
        ("sibling_priv_assoc", pkg_a.join("sib_priv_assoc").join("main.taut")),
        ("sibling_priv_inst", pkg_a.join("sib_priv_inst").join("main.taut")),
        ("external_pub_pkg_assoc", pkg_b.join("ext_pkg_assoc").join("main.taut")),
        ("external_pub_pkg_inst", pkg_b.join("ext_pkg_inst").join("main.taut")),
        (
            "external_pub_pkg_generic_assoc",
            pkg_b.join("ext_pkg_generic_assoc").join("main.taut"),
        ),
        (
            "external_pub_pkg_generic_inst",
            pkg_b.join("ext_pkg_generic_inst").join("main.taut"),
        ),
        ("external_pub_pkg_const", pkg_b.join("ext_pkg_const").join("main.taut")),
        ("external_priv_assoc", pkg_b.join("ext_priv_assoc").join("main.taut")),
        ("external_priv_inst", pkg_b.join("ext_priv_inst").join("main.taut")),
    ] {
        let loaded = taut_pkg::load_package(&entry, taut_pkg::LoadMode::Production);
        match loaded {
            Err(msg) => assert!(
                msg.contains("E0105"),
                "{label}: expected E0105 load error, got: {msg}"
            ),
            Ok(prog) => {
                let rep = check_program(&prog);
                assert!(
                    !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0105"),
                    "{label}: expected E0105 verification error, got ok={} diagnostics={:?}",
                    rep.ok,
                    rep.diagnostics
                );
            }
        }
    }

    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn def203_method_visibility_change_invalidates_pkg_and_fn_cache() {
    let pid = std::process::id();
    let ws = std::env::temp_dir().join(format!("taut_def203_cache_inval_{}", pid));
    let _ = std::fs::remove_dir_all(&ws);

    let cache_dir = ws.join("cache");
    let pkg_a = ws.join("pkg_a");
    let pkg_b = ws.join("pkg_b");

    write_file(
        &pkg_a.join("taut.toml"),
        "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n",
    );
    write_file(
        &pkg_b.join("taut.toml"),
        "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_a]\npath = \"../pkg_a\"\n",
    );
    write_file(
        &pkg_b.join("main.taut"),
        "import pkg_a.core.{Foo}\npub pure fn main() Int { Foo.new(7).get() }\n",
    );
    write_file(
        &pkg_a.join("sib").join("main.taut"),
        "import pkg_a.core.{Foo}\npub pure fn main() Int { Foo.new(7).get() }\n",
    );

    let foo_path = pkg_a.join("core").join("foo.taut");
    // Step 1: `pub` method -> external package `pkg_b` PASSES and warms disk cache.
    write_file(
        &foo_path,
        "pub record Foo { x Int }\nimpl Foo {\n    pub pure fn new(x Int) Foo { Foo { x = x } }\n    pub pure fn get(self) Int { self.x }\n}\n",
    );
    let prog_ext_pub =
        taut_pkg::load_package(&pkg_b.join("main.taut"), taut_pkg::LoadMode::Production)
            .expect("load ext pub");
    let (rep1, _) = taut_verify::check_program_cached_on_disk(&prog_ext_pub, &cache_dir);
    assert!(rep1.ok, "external pub method must pass: {:?}", rep1.diagnostics);

    // Step 2: Downgrade `get` from `pub` -> `pub(pkg)` -> external `pkg_b` MUST invalidate & FAIL E0105,
    // while sibling `pkg_a.sib` PASSES and warms sibling disk cache.
    write_file(
        &foo_path,
        "pub record Foo { x Int }\nimpl Foo {\n    pub pure fn new(x Int) Foo { Foo { x = x } }\n    pub(pkg) pure fn get(self) Int { self.x }\n}\n",
    );
    let prog_ext_pkg =
        taut_pkg::load_package(&pkg_b.join("main.taut"), taut_pkg::LoadMode::Production)
            .expect("load ext pub(pkg)");
    let (rep2, hit2) = taut_verify::check_program_cached_on_disk(&prog_ext_pkg, &cache_dir);
    assert!(
        !hit2 && !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "E0105"),
        "pub -> pub(pkg) must invalidate cache and fail E0105 externally, got hit={} ok={} diags={:?}",
        hit2,
        rep2.ok,
        rep2.diagnostics
    );

    let prog_sib_pkg =
        taut_pkg::load_package(&pkg_a.join("sib").join("main.taut"), taut_pkg::LoadMode::Production)
            .expect("load sib pub(pkg)");
    let (rep3, _) = taut_verify::check_program_cached_on_disk(&prog_sib_pkg, &cache_dir);
    assert!(rep3.ok, "sibling pub(pkg) method must pass: {:?}", rep3.diagnostics);

    // Step 3: Downgrade `get` from `pub(pkg)` -> private (`fn`) -> sibling `pkg_a.sib` MUST invalidate
    // (exercises `pub_pkg` in `db_fn_index.rs` `impl_m_sig`) and FAIL E0105!
    write_file(
        &foo_path,
        "pub record Foo { x Int }\nimpl Foo {\n    pub pure fn new(x Int) Foo { Foo { x = x } }\n    pure fn get(self) Int { self.x }\n}\n",
    );
    let prog_sib_priv =
        taut_pkg::load_package(&pkg_a.join("sib").join("main.taut"), taut_pkg::LoadMode::Production)
            .expect("load sib priv");
    let (rep4, hit4) = taut_verify::check_program_cached_on_disk(&prog_sib_priv, &cache_dir);
    assert!(
        !hit4 && !rep4.ok && rep4.diagnostics.iter().any(|d| d.code == "E0105"),
        "pub(pkg) -> private must invalidate cache and fail E0105 in sibling pkg, got hit={} ok={} diags={:?}",
        hit4,
        rep4.ok,
        rep4.diagnostics
    );

    let _ = std::fs::remove_dir_all(&ws);
}
