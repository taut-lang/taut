//! Focused verification, parsing, contextual-alias, transitional `W0452`, and `taut fmt` tests
//! for default-nominal `type` and contextual transparent `alias` (`D-01`, `D-08`, `D-54`, `D-64`).

use taut_mir::{MirValue, eval_mir_fn, lower_program_to_ssa_mir};
use taut_syntax::fmt::format_taut_source;
use taut_syntax::lang_inventory::CORE_KEYWORDS;
use taut_syntax::lexer::{TokenKind, lex};
use taut_syntax::{Item, expand_program, parse};
use taut_verify::{CheckConfig, check_program, check_program_with_config};

fn parse_expanded(src: &str) -> taut_syntax::Program {
    let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {}", e));
    expand_program(&mut prog).unwrap_or_else(|e| panic!("expand failed: {}", e));
    prog
}

#[test]
fn default_nominal_type_isolation_try_from_raw_and_w0451() {
    // 0 new hard lexer keywords (D-01 locked at 35) and `alias` stays `TokenKind::Ident`.
    assert_eq!(CORE_KEYWORDS.len(), 35, "D-01 locks hard keywords at 35");
    assert!(!CORE_KEYWORDS.contains(&"alias"));
    let toks = lex("alias").expect("lex alias");
    assert!(
        matches!(&toks[0].kind, TokenKind::Ident(s) if s == "alias"),
        "`alias` must lex as TokenKind::Ident, got {:?}",
        toks[0].kind
    );

    // 1. Default nominal `type UserId = Int where self > 0` synthesizes `.from()`, `.try_from()`, `.raw()`
    //    and participates in W0451 dead-branch folding (default OFF, opt-in ON).
    let ok_src = r#"
@derive(Eq, Ord, Hash, Display)
pub type UserId = Int where self > 0

@derive(Eq, Ord, Hash)
pub type OrderId = Int where self > 0

pub fn folded_uid(u UserId, xs List[Int]) Int
    requires u.raw() < len(xs)
{
    if u.raw() <= 0 { -1 } else { xs[u.raw()] }
}

pub fn check_uid(u UserId, xs List[Int]) Int
    requires u.raw() < len(xs)
{
    let checked = folded_uid(u, xs)
    let parsed = match UserId.try_from(42) {
        Some(v) => v.raw()
        None => 0
    }
    let bad = match UserId.try_from(0) {
        Some(v) => v.raw()
        None => -1
    }
    checked + parsed + bad
}

pub fn roundtrip() Int {
    let u = UserId.from(1)
    let xs = [10, 20, 30]
    check_uid(u, xs)
}
"#;
    let prog_ok = parse_expanded(ok_src);
    let rep_def = check_program(&prog_ok);
    assert!(
        rep_def.ok && rep_def.diagnostics.is_empty(),
        "default nominal `type` program must verify cleanly, got: {:?}",
        rep_def.diagnostics
    );
    assert!(
        rep_def.warnings.is_empty(),
        "default check must emit 0 warnings (W0451 opt-in, no @distinct -> 0 W0452), got: {:?}",
        rep_def.warnings
    );
    assert_eq!(
        rep_def.mir.hir.const_if_conds.len(),
        1,
        "dead branch `if u.raw() <= 0` must still fold when W0451 is off by default"
    );

    let rep_w0451 = check_program_with_config(
        &prog_ok,
        CheckConfig {
            warn_redundant_checks: true,
            ..CheckConfig::default()
        },
    );
    assert!(rep_w0451.ok);
    assert_eq!(
        rep_w0451.warnings.iter().filter(|w| w.code == "W0451").count(),
        1,
        "opt-in warn_redundant_checks must emit 1 W0451 for `if u.raw() <= 0`, got: {:?}",
        rep_w0451.warnings
    );

    // Verify MIR folds the W0451-proved dead `if u.raw() <= 0` check away (0 conditional Branch in `folded_uid`)
    let mir = lower_program_to_ssa_mir(&prog_ok, &rep_def.mir.to_mir_hints());
    let mf = mir
        .functions
        .iter()
        .find(|f| f.name == "folded_uid")
        .expect("folded_uid in MIR");
    assert!(
        !mf.blocks
            .iter()
            .any(|bb| matches!(bb.term, taut_mir::MirTerminator::Branch { .. })),
        "MIR must fold W0451-proved dead `if u.raw() <= 0` away, blocks: {:?}",
        mf.blocks
    );

    // 2. Strict nominal isolation: reject bare Int, cross-type mixing, and bare sequence indexing.
    for (label, bad_src) in [
        (
            "bare Int passed to UserId",
            "pub type UserId = Int where self > 0\npub fn f(u UserId) Int { u.raw() }\npub fn main() Int { f(1) }\n",
        ),
        (
            "OrderId passed to UserId",
            "pub type UserId = Int where self > 0\npub type OrderId = Int where self > 0\npub fn f(u UserId) Int { u.raw() }\npub fn g(o OrderId) Int { f(o) }\n",
        ),
        (
            "bare UserId indexing List[Int]",
            "pub type UserId = Int where self > 0\npub fn f(u UserId, xs List[Int]) Int { xs[u] }\n",
        ),
        (
            "UserId.from(0) violates where self > 0",
            "pub type UserId = Int where self > 0\npub fn f() UserId { UserId.from(0) }\n",
        ),
    ] {
        let rep = check_program(&parse_expanded(bad_src));
        assert!(
            !rep.ok,
            "nominal isolation failure `{}` must be rejected, got ok=true",
            label
        );
    }
}

#[test]
fn contextual_alias_is_transparent_and_legal_identifier_everywhere() {
    let src = r#"
pub alias Percent = Int where 0 <= self && self <= 100
pub alias Range[LO Int, HI Int] = Int where self >= LO && self <= HI

pub record AliasHolder {
    pub alias Text
    pub pct Percent
}

pub pure fn alias(alias Int) Int {
    let x Percent = 42
    let r Range[1, 10] = 5
    var local_alias = alias + x + r
    local_alias = local_alias + 1
    local_alias
}

pub pure fn use_holder() Int {
    let h = AliasHolder { alias = "ok", pct = 75 }
    let alias = h.pct
    alias + alias(2)
}
"#;
    let prog = parse_expanded(src);
    let rep = check_program(&prog);
    assert!(
        rep.ok && rep.diagnostics.is_empty() && rep.warnings.is_empty(),
        "contextual `alias` + `alias` as identifier everywhere must verify cleanly, got diags={:?} warns={:?}",
        rep.diagnostics,
        rep.warnings
    );

    // Verify AST flags: `Percent` and `Range` are transparent (`is_distinct == false`).
    let mut alias_flags = Vec::new();
    for item in &prog.items {
        if let Item::TypeAlias(ta) = item {
            alias_flags.push((ta.name.as_str(), ta.is_distinct));
        }
    }
    assert_eq!(alias_flags, vec![("Percent", false), ("Range", false)]);

    // Execute via MIR: h.pct=75, alias(2)=2+42+5+1=50 => 125
    let mir = lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
    assert_eq!(
        eval_mir_fn(&mir, "use_holder", &[]).expect("eval use_holder"),
        MirValue::Int(125)
    );

    // Negative: transparent refinement alias still enforces `where` predicate (`E0410`)!
    let bad_alias = r#"
pub alias Percent = Int where 0 <= self && self <= 100
pub pure fn bad() Percent { 101 }
"#;
    let rep_bad = check_program(&parse_expanded(bad_alias));
    assert!(
        !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0410"),
        "transparent `alias` refinement violation must fail with E0410, got: {:?}",
        rep_bad.diagnostics
    );
}

#[test]
fn transitional_distinct_attr_emits_w0452_on_type_and_fails_closed_on_alias() {
    // 1. `@distinct type` emits non-fatal W0452 while remaining strictly nominal.
    let warn_src = r#"
@distinct
@derive(Eq)
pub type LegacyId = Int where self >= 0

@allow(redundant_distinct)
@distinct
pub type SilencedId = Int where self >= 0

pub pure fn ok_use(id LegacyId, s SilencedId) Int {
    id.raw() + s.raw()
}
"#;
    let prog = parse_expanded(warn_src);
    let rep = check_program(&prog);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "@distinct type must remain non-fatal (ok=true), got: {:?}",
        rep.diagnostics
    );
    let w0452: Vec<_> = rep.warnings.iter().filter(|w| w.code == "W0452").collect();
    assert_eq!(
        w0452.len(),
        1,
        "expected exactly 1 W0452 warning (LegacyId warns, SilencedId suppressed), got: {:?}",
        rep.warnings
    );
    assert!(
        w0452[0].message.contains("LegacyId") && w0452[0].message.contains("alias"),
        "W0452 message should mention type name and `alias` guidance, got: {}",
        w0452[0].message
    );

    // Still strictly nominal even with `@distinct`!
    let bad_mix = "@distinct pub type LegacyId = Int\npub fn f(x LegacyId) Int { x.raw() }\npub fn g() Int { f(1) }\n";
    assert!(!check_program(&parse_expanded(bad_mix)).ok);

    // Survives warm `.tautmeta` cache hits!
    let tmp = std::env::temp_dir().join(format!("taut_w0452_meta_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let fpath = tmp.join("legacy_mod.taut");
    std::fs::write(&fpath, warn_src).unwrap();
    let p_disk = taut_pkg::load_program_with_imports(&fpath).expect("load legacy_mod.taut");
    let r_cold = taut_verify::check_program_cli_with_meta(&p_disk, true, true);
    let r_warm = taut_verify::check_program_cli_with_meta(&p_disk, true, true);
    assert!(r_cold.ok && r_warm.ok);
    assert_eq!(r_cold.warnings.iter().filter(|w| w.code == "W0452").count(), 1);
    assert_eq!(
        r_warm.warnings.iter().filter(|w| w.code == "W0452").count(),
        1,
        "warm .tautmeta hit must preserve W0452, got: {:?}",
        r_warm.warnings
    );
    let _ = std::fs::remove_dir_all(&tmp);

    // 2. `@distinct alias` fails closed with E0216!
    let bad_alias = "@distinct pub alias Pct = Int where self >= 0\n";
    let rep_bad = check_program(&parse_expanded(bad_alias));
    assert!(
        !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0216"),
        "@distinct alias MUST fail closed with E0216, got: {:?}",
        rep_bad.diagnostics
    );
}

#[test]
fn taut_fmt_round_trip_for_type_alias_and_preserves_distinct() {
    let raw = r#"@derive(Eq, Hash) pub type UserId = Int where self > 0
@doc("pct") pub alias Percent = Int where 0 <= self && self <= 100
@distinct @derive(Eq) pub type LegacyId = Int where self >= 0

pub fn f() Int {
    var alias = 1
    alias = alias + 2
    alias
}
"#;
    let once = format_taut_source(raw);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "taut fmt must be idempotent on type & alias");
    assert!(
        once.contains("@derive(Eq, Hash)\npub type UserId = Int where self > 0\n"),
        "fmt must hoist attrs on `type`, got:\n{}",
        once
    );
    assert!(
        once.contains("@doc(\"pct\")\npub alias Percent = Int where 0 <= self && self <= 100\n"),
        "fmt must hoist attrs on `alias`, got:\n{}",
        once
    );
    assert!(
        once.contains("@distinct\n@derive(Eq)\npub type LegacyId = Int where self >= 0\n"),
        "fmt must NOT strip `@distinct` during transitional period, got:\n{}",
        once
    );
    assert!(
        once.contains("    alias = alias + 2\n"),
        "fmt must not misclassify `alias = ...` statement as an alias decl, got:\n{}",
        once
    );
    // Formatted output must still parse cleanly (`parse` = 4 source decls; `expand_program` synthesizes 2 `try_from` impls = 6).
    let parsed_raw = parse(&once).expect("reparse formatted source");
    assert_eq!(parsed_raw.items.len(), 6);
    let reparsed = parse_expanded(&once);
    assert_eq!(reparsed.items.len(), 6);
}

#[test]
fn overridden_nominal_type_ctor_never_propagates_false_identity_fact() {
    // Negative controls: custom `impl Foo { pub pure fn new(x Int) Foo { Foo.from(0) } }` and
    // impure `impl Bar { pub fn new(x Int) Bar { Bar.from(0) } }` MUST NOT prove result == arg.
    let bad_let_pure = r#"
pub type Foo = Int
impl Foo {
    pub pure fn new(x Int) Foo { Foo.from(0) }
}
pub fn bad() Int
    ensures result == 1
{
    let a = Foo.new(1)
    a.raw()
}
"#;
    let rep_let_pure = check_program(&parse_expanded(bad_let_pure));
    assert!(
        !rep_let_pure.ok,
        "custom pure `Foo.new(1)` returning `Foo.from(0)` must NOT prove `ensures result == 1`!"
    );

    let bad_assert_by_pure = r#"
pub type Foo = Int
impl Foo {
    pub pure fn new(x Int) Foo { Foo.from(0) }
}
pub fn bad() Int {
    let a = Foo.new(1)
    assert a.raw() == 1 by {}
    a.raw()
}
"#;
    let rep_assert_by_pure = check_program(&parse_expanded(bad_assert_by_pure));
    assert!(
        !rep_assert_by_pure.ok,
        "custom pure `Foo.new(1)` must NOT prove `assert a.raw() == 1 by {{}}`!"
    );

    let bad_inline_pure = r#"
pub type Foo = Int
impl Foo {
    pub pure fn new(x Int) Foo { Foo.from(0) }
}
pub fn bad() Int
    ensures result == 1
{
    Foo.new(1).raw()
}
"#;
    let rep_inline_pure = check_program(&parse_expanded(bad_inline_pure));
    assert!(
        !rep_inline_pure.ok,
        "inline custom pure `Foo.new(1).raw()` must NOT prove `ensures result == 1`!"
    );

    let bad_impure = r#"
pub type Bar = Int
impl Bar {
    pub fn new(x Int) Bar { Bar.from(0) }
}
pub fn bad() Int
    ensures result == 1
{
    let b = Bar.new(1)
    b.raw()
}
"#;
    let rep_impure = check_program(&parse_expanded(bad_impure));
    assert!(
        !rep_impure.ok,
        "custom impure `Bar.new(1)` must NOT prove `ensures result == 1`!"
    );

    // Positive control: intrinsic `Foo.from(1)` (not overridden) STILL proves `raw() == 1`!
    let ok_intrinsic = r#"
pub type Foo = Int
impl Foo {
    pub pure fn new(x Int) Foo { Foo.from(0) }
}
pub fn ok() Int
    ensures result == 1
{
    let c = Foo.from(1)
    assert c.raw() == 1 by {}
    assert Foo.from(1).raw() == 1 by {}
    c.raw()
}
"#;
    let rep_ok = check_program(&parse_expanded(ok_intrinsic));
    assert!(
        rep_ok.ok && rep_ok.diagnostics.is_empty(),
        "intrinsic `Foo.from(1)` must still prove `raw() == 1`, got: {:?}",
        rep_ok.diagnostics
    );
}
