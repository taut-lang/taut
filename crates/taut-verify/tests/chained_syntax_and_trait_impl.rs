//! Formal-first integration test suite for `D-76` (Language Convergence Wave):
//!   1. `impl XTrait for Type {}` cross-file same-package inherent method aggregation
//!      (explicit > inherent > trait default > `E0501`, signature `E0502`, effect `E0503`,
//!       `D-61` Liskov contract `E0504`, `@verify.requires_gate` Liskov `E0504`, `VerifiedHir` target,
//!       and foreign-package isolation).
//!   2. Chained postfix `expr.await` (+ transitional `W0453` on legacy `await expr` & `@allow`).
//!   3. Chained cast quartet (`.as(T)` proved-lossless + `E0413`, `.as?(T)` `Option[T]` zero-alloc,
//!      `.as!(T)` runtime-checked + `@verify.checkfree` `E0622`, `.wrapping_as(T)` + refined reject `E0205`,
//!      legacy `x as T` / `x as? T` `W0454`).
//!   4. Postfix `.match(Pat)` pure Bool predicate (OR/range/nested, L0/L1 path refinement,
//!      `@linear` non-consuming inspection, anti-footgun `E0306` on fresh bindings) & chained `.match { ... }`.
//!   5. Comptime `T.type` / `x.type` (`TypeInfo`, 0 RTTI, `.size`/`.align`/`.name`/`.offset_of`,
//!      `const`, `requires`/`ensures`, `comptime if T.type == U`, `@linear` non-consuming,
//!      impure call guard `E0610`, unknown field / bare runtime `E0206`).

use std::collections::BTreeMap;
use taut_mir::{MirInst, lower_program_to_ssa_mir};
use taut_syntax::{FileVisibility, Item, Program, expand_program, parse, parse_with_file_id};
use taut_verify::check_program;

fn parse_expanded(src: &str) -> Program {
    let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {}\n{}", e, src));
    expand_program(&mut prog).unwrap_or_else(|e| panic!("expand failed: {:?}\n{}", e, src));
    prog
}

fn build_multi_pkg_program(chunks: &[(u32, u32, &str, FileVisibility)]) -> Program {
    let max_fid = chunks.iter().map(|(f, _, _, _)| *f).max().unwrap_or(0) as usize;
    let mut source_files = vec![String::new(); max_fid + 1];
    let mut file_packages = vec![0u32; max_fid + 1];
    let mut file_pkg_roots = vec![0u32; max_fid + 1];
    let mut file_visibility = vec![FileVisibility::default(); max_fid + 1];
    let mut items: Vec<Item> = Vec::new();
    for (fid, pid, src, vis) in chunks {
        let p = parse_with_file_id(src, *fid)
            .unwrap_or_else(|e| panic!("parse chunk fid={} failed: {}\n{}", fid, e, src));
        source_files[*fid as usize] = format!("pkg{}_file{}.taut", pid, fid);
        file_packages[*fid as usize] = *pid;
        file_pkg_roots[*fid as usize] = *pid;
        file_visibility[*fid as usize] = vis.clone();
        items.extend(p.items);
    }
    let mut prog = parse("").expect("empty program");
    prog.items = items;
    prog.source_files = source_files;
    prog.file_packages = file_packages;
    prog.file_pkg_roots = file_pkg_roots;
    prog.file_visibility = file_visibility;
    expand_program(&mut prog).expect("expand multi-pkg program");
    prog
}

fn vis_own(pkg_id: u32, glob_pkgs: Vec<u32>) -> FileVisibility {
    FileVisibility {
        own_pkg_id: pkg_id,
        glob_pkgs,
        direct_items: BTreeMap::new(),
        qualified_spans: BTreeMap::new(),
        imported_namespaces: BTreeMap::new(),
    }
}

fn has_err(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

fn has_warn(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.warnings.iter().any(|w| w.code == code)
}

// =========================================================================
// 1. Cross-File `impl XTrait for Type {}` Inherent Method Aggregation
// =========================================================================

#[test]
fn trait_impl_aggregates_cross_file_inherent_methods_and_preserves_hir_targets() {
    // File 1 declares trait, record, and empty `impl Codec for Packet {}` BEFORE inherent impls
    // split across File 2 and File 3 in the same package (pkg 1).
    let f1 = r#"
pub trait Codec {
    pure fn tag(self) Int
        ensures result >= 0
    pure fn score(self, bias Int) Int
        requires bias >= 0
    pure fn version(self) Int { 1 }
}

pub record Packet {
    kind Int where self >= 0
    weight Int
}

impl Codec for Packet {}

pub pure fn eval_generic[T Codec](x T, b Int) Int
    requires b >= 0
{
    x.tag() + x.score(b) + x.version()
}

pub pure fn eval_dyn(d dyn Codec, b Int) Int
    requires b >= 0
{
    d.tag() + d.score(b) + d.version()
}

pub pure fn run_all() Int {
    let p = Packet { kind = 3, weight = 10 }
    let d dyn Codec = p.as(dyn Codec)
    eval_generic(p, 2) + eval_dyn(d, 2)
}
"#;
    let f2 = r#"
impl Packet {
    pub pure fn tag(self) Int
        ensures result >= 0
    {
        self.kind
    }
}
"#;
    let f3 = r#"
impl Packet {
    pub pure fn score(self, bias Int) Int
        requires bias >= 0
    {
        self.weight + bias
    }
}
"#;

    let prog = build_multi_pkg_program(&[
        (1, 1, f1, vis_own(1, vec![])),
        (2, 1, f2, vis_own(1, vec![])),
        (3, 1, f3, vis_own(1, vec![])),
    ]);
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "expected cross-file `impl Codec for Packet {{}}` to verify cleanly, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.warnings.is_empty(),
        "unexpected warnings: {:?}",
        rep.warnings
    );

    let hir = rep.verified_hir().expect("verified HIR");
    let tag_target = hir
        .trait_impl_method_targets
        .get(&("Packet".into(), "Codec".into(), "tag".into()))
        .expect("missing HIR target for Packet::Codec::tag");
    assert_eq!(tag_target.lowered_sym, "__m__Packet__tag");
    assert_eq!(tag_target.def_span.file_id, 2);
    assert!(tag_target.is_inherent);

    let score_target = hir
        .trait_impl_method_targets
        .get(&("Packet".into(), "Codec".into(), "score".into()))
        .expect("missing HIR target for Packet::Codec::score");
    assert_eq!(score_target.lowered_sym, "__m__Packet__score");
    assert_eq!(score_target.def_span.file_id, 3);
    assert!(score_target.is_inherent);

    // Format check: empty `impl Codec for Packet {}` stays cleanly single-line.
    let formatted = taut_syntax::fmt::format_taut_source("impl Codec for Packet {\n}\n");
    assert_eq!(formatted.trim(), "impl Codec for Packet {}");
}

#[test]
fn trait_impl_aggregation_rejects_missing_sig_effect_liskov_gate_and_foreign_pkg() {
    // (a) Missing method -> E0501
    let rep_missing = check_program(&parse_expanded(
        r#"
pub trait T { pure fn foo(self) Int }
pub record R { x Int }
impl T for R {}
"#,
    ));
    assert!(!rep_missing.ok && has_err(&rep_missing, "E0501"), "{:?}", rep_missing.diagnostics);

    // (b) Signature / inout mismatch on aggregated inherent method -> E0502
    let rep_sig = check_program(&parse_expanded(
        r#"
pub trait T { fn step(inout self) Int }
pub record R { x Int }
impl R { pub fn step(self) Int { self.x } }
impl T for R {}
"#,
    ));
    assert!(!rep_sig.ok && has_err(&rep_sig, "E0502"), "{:?}", rep_sig.diagnostics);

    // (c) Purity/effect mismatch (trait requires `pure`, inherent is impure) -> E0503
    let rep_eff = check_program(&parse_expanded(
        r#"
pub trait T { pure fn val(self) Int }
pub record R { x Int }
impl R { pub fn val(self) Int { print(self.x); self.x } }
impl T for R {}
"#,
    ));
    assert!(!rep_eff.ok && has_err(&rep_eff, "E0503"), "{:?}", rep_eff.diagnostics);

    // (d) D-61 Liskov contract strengthening on aggregated inherent method -> E0504
    let rep_liskov = check_program(&parse_expanded(
        r#"
pub trait T {
    pure fn calc(self, x Int) Int
        requires x >= 0
}
pub record R { v Int }
impl R {
    pub pure fn calc(self, x Int) Int
        requires x >= 10
    {
        self.v + x
    }
}
impl T for R {}
"#,
    ));
    assert!(!rep_liskov.ok && has_err(&rep_liskov, "E0504"), "{:?}", rep_liskov.diagnostics);

    // (e) `@verify.requires_gate` Liskov strengthening on aggregated inherent method -> E0504
    let rep_gate = check_program(&parse_expanded(
        r#"
import std.verify

@verify.gate
pub pure fn strict_auth() Bool { true }

pub trait Svc {
    pure fn handle(self) Int
}
pub record ImplSvc { id Int }
impl ImplSvc {
    @verify.requires_gate(strict_auth)
    pub pure fn handle(self) Int { self.id }
}
impl Svc for ImplSvc {}
"#,
    ));
    assert!(!rep_gate.ok && has_err(&rep_gate, "E0504"), "{:?}", rep_gate.diagnostics);

    // (f) Foreign-package inherent method MUST NOT be aggregated -> E0501
    let pkg_a = r#"
pub trait Ping { pure fn ping(self) Int }
pub record Node { id Int }
"#;
    let pkg_b = r#"
impl Node { pub pure fn ping(self) Int { self.id } }
impl Ping for Node {}
"#;
    let foreign_prog = build_multi_pkg_program(&[
        (1, 1, pkg_a, vis_own(1, vec![])),
        (2, 2, pkg_b, vis_own(2, vec![1])),
    ]);
    let rep_foreign = check_program(&foreign_prog);
    assert!(
        !rep_foreign.ok && has_err(&rep_foreign, "E0501"),
        "expected E0501 when impl tries to aggregate foreign-package inherent method, got: {:?}",
        rep_foreign.diagnostics
    );
}

// =========================================================================
// 2. Chained Postfix `expr.await` (+ Transitional `W0453`)
// =========================================================================

#[test]
fn postfix_await_chains_cleanly_and_legacy_prefix_emits_w0453() {
    let chained = r#"
async fn fetch_code(id Int) Result[Int, Text] {
    if id >= 0 { Ok(id) } else { Err("neg") }
}

pub async fn run_chain(id Int) Result[Int, Text] {
    let out = fetch_code(id).await?.as?(UInt16).match {
        Some(v) => v.as(Int)
        None => -1
    }
    Ok(out)
}
"#;
    let rep = check_program(&parse_expanded(chained));
    assert!(rep.ok, "chained .await failed: {:?}", rep.diagnostics);
    assert!(rep.warnings.is_empty(), "unexpected warnings: {:?}", rep.warnings);

    // Legacy prefix `await expr` warns W0453; `@allow(legacy_await)` silences it.
    let legacy = r#"
async fn step(x Int) Int { x + 1 }
pub async fn old_style(x Int) Int { await step(x) }
@allow(legacy_await)
pub async fn allowed_style(x Int) Int { await step(x) }
"#;
    let rep_leg = check_program(&parse_expanded(legacy));
    assert!(rep_leg.ok, "legacy await should still verify: {:?}", rep_leg.diagnostics);
    let w453_count = rep_leg.warnings.iter().filter(|w| w.code == "W0453").count();
    assert_eq!(w453_count, 1, "expected exactly 1 W0453 warning, got: {:?}", rep_leg.warnings);
}

// =========================================================================
// 3. Chained Cast Quartet (`.as` / `.as?` / `.as!` / `.wrapping_as`)
// =========================================================================

#[test]
fn cast_quartet_positive_proved_try_checked_and_wrapping() {
    let src = r#"
import std.verify

@verify.checkfree
pub pure fn proved_and_wrapping(b UInt8, x Int, f Float) Int
    requires x >= 0 && x <= 255
{
    let wide = b.as(Int)
    let narrow = x.as(UInt8)
    let f64 = x.as(Float)
    let f32_rounded = f.as!(Float32)
    let w_byte = (x + 1000).wrapping_as(UInt8)
    let maybe = x.as?(UInt16) ?? 0u16
    let wrapped_block = wrapping { (x + 500).as(UInt8) }
    discard f64 == f32_rounded.as(Float)
    wide + narrow.as(Int) + w_byte.as(Int) + maybe.as(Int) + wrapped_block.as(Int)
}

pub pure fn try_cast_chain(v Int) Option[UInt8] {
    let b = v.as?(UInt8)?
    Some(b)
}

@verify.checkfree
pub pure fn checked_cast_elided_when_proved(x Int) UInt8
    requires x >= 0 && x <= 255
{
    x.as!(UInt8)
}

pub pure fn checked_cast_runtime_trap(x Int) UInt8 {
    x.as!(UInt8)
}
"#;
    let prog = parse_expanded(src);
    let rep = check_program(&prog);
    assert!(rep.ok, "cast quartet positive failed: {:?}", rep.diagnostics);
    assert!(rep.warnings.is_empty(), "unexpected warnings: {:?}", rep.warnings);

    // Verify MIR trap elision: `proved_and_wrapping` & `checked_cast_elided_when_proved` have 0 traps;
    // `checked_cast_runtime_trap` emits a runtime Trap.
    let mir = lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
    let has_trap = |name: &str| {
        mir.functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .blocks
            .iter()
            .any(|bb| bb.insts.iter().any(|i| matches!(i, MirInst::Trap { .. })))
    };
    assert!(!has_trap("proved_and_wrapping"));
    assert!(!has_trap("checked_cast_elided_when_proved"));
    assert!(has_trap("checked_cast_runtime_trap"));
}

#[test]
fn cast_quartet_negative_e0413_e0622_e0205_and_legacy_w0454() {
    // Unproved `.as(UInt8)`, `.as(Int)` from Float, `.as(Float32)` from Float -> E0413
    for (label, expr) in [
        ("int->u8", "pub pure fn f(x Int) UInt8 { x.as(UInt8) }"),
        ("float->int", "pub pure fn f(x Float) Int { x.as(Int) }"),
        ("f64->f32", "pub pure fn f(x Float) Float32 { x.as(Float32) }"),
    ] {
        let rep = check_program(&parse_expanded(expr));
        assert!(
            !rep.ok && has_err(&rep, "E0413"),
            "[{}] expected E0413, got: {:?}",
            label,
            rep.diagnostics
        );
    }

    // Unproved `.as!(UInt8)` inside `@verify.checkfree` -> E0622
    let rep_cf = check_program(&parse_expanded(
        r#"
import std.verify
@verify.checkfree
pub pure fn bad_cf(x Int) UInt8 { x.as!(UInt8) }
"#,
    ));
    assert!(!rep_cf.ok && has_err(&rep_cf, "E0622"), "{:?}", rep_cf.diagnostics);

    // `.wrapping_as(RefinedAlias)` -> E0205
    let rep_ref = check_program(&parse_expanded(
        r#"
alias Pos = Int where self > 0
pub pure fn bad_wrap_ref(x Int) Pos { x.wrapping_as(Pos) }
"#,
    ));
    assert!(!rep_ref.ok && has_err(&rep_ref, "E0205"), "{:?}", rep_ref.diagnostics);

    // Legacy infix `x as T` and `x as? T` emit W0454
    let rep_leg = check_program(&parse_expanded(
        r#"
pub pure fn leg_a(x Int) UInt8 { x as UInt8 }
pub pure fn leg_b(x Int) Result[UInt8, Text] { x as? UInt8 }
"#,
    ));
    assert!(rep_leg.ok, "{:?}", rep_leg.diagnostics);
    assert!(has_warn(&rep_leg, "W0454"), "{:?}", rep_leg.warnings);
}

// =========================================================================
// 4. Postfix `.match(Pat)` & Chained `.match { ... }`
// =========================================================================

#[test]
fn postfix_match_pred_refinement_linear_and_chained_arms() {
    let src = r#"
pub const OP_ADD Int = 1
pub const OP_XOR Int = 4

pub record HttpResp { status Int }
pub enum ApiRes { OkResp(HttpResp), Conflict, Failed }
pub enum State { Active(Int), Idle, Failed }

@linear pub record Token { tag Int }
impl Token { pub fn close(self) Int { self.tag } }

pub pure fn classify_and_narrow(x Int) UInt8 {
    if x.match(0..=255) {
        x.as(UInt8)
    } else {
        0u8
    }
}

pub pure fn smt_adt_match_pred_contract(op Int, s State) Bool
    requires op.match(OP_ADD..=OP_XOR) && s.match(Active(_))
    ensures result == true
{
    s.match(Active(_) | Idle)
}

pub pure fn nested_record_match_pred(r ApiRes) Bool {
    r.match(OkResp(HttpResp { status: 200..=299 }) | Conflict)
}

pub fn linear_non_consuming_match_pred(tok Token) Int {
    let ok = tok.match(Token { tag: 1..=10 })
    let v = tok.close()
    if ok { v } else { 0 }
}

pub pure fn chained_match_in_if(x Int) Int {
    if x.match { 0 => true, 1 | 2 => true, _ => false } {
        10
    } else {
        20
    }
}
"#;
    let rep = check_program(&parse_expanded(src));
    assert!(rep.ok, "postfix match positive failed: {:?}", rep.diagnostics);
    assert!(rep.warnings.is_empty(), "unexpected warnings: {:?}", rep.warnings);
}

#[test]
fn postfix_match_pred_rejects_fresh_bindings_and_leaked_linear_temp() {
    // Fresh bindings inside `.match(...)` -> E0306
    for (label, src) in [
        (
            "bare_ident",
            "pub pure fn f(x Int, y Int) Bool { x.match(y) }",
        ),
        (
            "enum_payload_bind",
            "pub pure fn f(o Option[Int]) Bool { o.match(Some(v)) }",
        ),
        (
            "record_field_shorthand",
            "pub record R { status Int }\npub pure fn f(r R) Bool { r.match(R { status }) }",
        ),
        (
            "at_binding",
            "pub pure fn f(x Int) Bool { x.match(v @ 1) }",
        ),
    ] {
        let rep = check_program(&parse_expanded(src));
        assert!(
            !rep.ok && has_err(&rep, "E0306"),
            "[{}] expected E0306, got: {:?}",
            label,
            rep.diagnostics
        );
    }

    // Non-local `@linear` temporary in `.match(...)` cannot be consumed afterwards -> E0821
    let rep_lin = check_program(&parse_expanded(
        r#"
@linear pub record Tok { v Int }
fn make_tok() Tok { Tok { v = 1 } }
pub fn leak() Bool { make_tok().match(Tok { v: 1 }) }
"#,
    ));
    assert!(!rep_lin.ok && has_err(&rep_lin, "E0821"), "{:?}", rep_lin.diagnostics);
}

// =========================================================================
// 5. Comptime `T.type` / `x.type` (`TypeInfo`, Zero RTTI)
// =========================================================================

#[test]
fn comptime_type_props_layout_const_contracts_linear_and_type_eq() {
    let src = r#"
import std.ffi

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
    ob_type   Int64
}

pub const HDR_SZ  Int = PyObjectHdr.type.size
pub const HDR_AL  Int = PyObjectHdr.type.align
pub const OFF_TY  Int = PyObjectHdr.type.offset_of(ob_type)
pub const OFF_STR Int = PyObjectHdr.type.offset_of("ob_type")

@linear pub record Handle { fd Int }
impl Handle { pub fn close(self) Int { self.fd } }

pub pure fn verify_layout(hdr PyObjectHdr, buf List[Int32], n Int) Int
    requires len(buf) > 0 && n >= hdr.type.size
    ensures result == PyObjectHdr.type.offset_of(ob_type)
{
    let _sz = hdr.type.size
    let _al = buf[0].type.align
    let _nm = List[Int].type.name
    let _alias_sz = PyObjectHdr.type.size_bytes
    let _alias_al = PyObjectHdr.type.align_bytes
    OFF_TY
}

pub pure fn generic_type_eq[T](x T) Int {
    comptime if T.type == Float32 {
        32
    } else if x.type == Int32 {
        16
    } else {
        x.type.size
    }
}

pub fn linear_type_size_does_not_move(h Handle) Int {
    let sz = h.type.size
    sz + h.close()
}

pub pure fn call_generics() Int {
    generic_type_eq(1.0f32) + generic_type_eq(2i32) + generic_type_eq(3)
}
"#;
    let rep = check_program(&parse_expanded(src));
    assert!(rep.ok, "comptime .type positive failed: {:?}", rep.diagnostics);
    assert!(rep.warnings.is_empty(), "unexpected warnings: {:?}", rep.warnings);
}

#[test]
fn comptime_type_rejects_impure_operand_unknown_field_and_bare_runtime_typeinfo() {
    // Impure call inside `expr.type.*` -> E0610
    let rep_impure = check_program(&parse_expanded(
        r#"
fn side_effect() Int { print(1); 42 }
pub fn bad() Int { side_effect().type.size }
"#,
    ));
    assert!(!rep_impure.ok && has_err(&rep_impure, "E0610"), "{:?}", rep_impure.diagnostics);

    // Unknown field in `.type.offset_of(bogus)` -> E0206
    let rep_field = check_program(&parse_expanded(
        r#"
pub record Hdr { a Int }
pub pure fn bad() Int { Hdr.type.offset_of(bogus) }
"#,
    ));
    assert!(!rep_field.ok && has_err(&rep_field, "E0206"), "{:?}", rep_field.diagnostics);

    // Bare runtime `T.type` (escaping compile time without property) -> E0206
    let rep_bare = check_program(&parse_expanded(
        r#"
pub pure fn bad() Int {
    let ti = Int.type
    0
}
"#,
    ));
    assert!(!rep_bare.ok && has_err(&rep_bare, "E0206"), "{:?}", rep_bare.diagnostics);
}

// =========================================================================
// 6. R1 Codex Soundness Regressions + Integer-Only `.wrapping_as(T)`
// =========================================================================

#[test]
fn r1_codex_soundness_and_integer_only_wrapping_as_regressions() {
    // (1) `dyn Trait` cast rejects non-implementing scalar source (E0205) while accepting implementing scalar
    let rep_dyn_bad = check_program(&parse_expanded(
        r#"
pub trait Foo { pure fn foo(self) Int }
pub pure fn bad() dyn Foo { 42.as(dyn Foo) }
"#,
    ));
    assert!(!rep_dyn_bad.ok && has_err(&rep_dyn_bad, "E0205"), "{:?}", rep_dyn_bad.diagnostics);

    let rep_dyn_ok = check_program(&parse_expanded(
        r#"
pub trait Foo { pure fn foo(self) Int }
impl Foo for Int { pub pure fn foo(self) Int { self } }
pub pure fn ok() dyn Foo { 42.as(dyn Foo) }
"#,
    ));
    assert!(rep_dyn_ok.ok, "{:?}", rep_dyn_ok.diagnostics);

    // (2) Fallible `u.as?(Int)` on unconstrained `UInt64` MUST NOT be marked infallible,
    //     whereas bounded `u <= 100u64` IS proved infallible.
    let prog_u64 = parse_expanded(
        r#"
pub pure fn fallible_u64(u UInt64) Option[Int] { u.as?(Int) }
pub pure fn bounded_u64(u UInt64) Option[Int]
    requires u <= 100u64
{
    u.as?(Int)
}
"#,
    );
    let rep_u64 = check_program(&prog_u64);
    assert!(rep_u64.ok, "{:?}", rep_u64.diagnostics);
    // Only the bounded cast (plus `100u64` literal) should be in `infallible_casts` — NOT `fallible_u64`'s `u.as?(Int)`.
    let fallible_cast_id = {
        let f = prog_u64.items.iter().find_map(|it| match it {
            Item::Fn(f) if f.name == "fallible_u64" => Some(f),
            _ => None,
        }).unwrap();
        f.body.tail.as_ref().unwrap().id
    };
    let bounded_cast_id = {
        let f = prog_u64.items.iter().find_map(|it| match it {
            Item::Fn(f) if f.name == "bounded_u64" => Some(f),
            _ => None,
        }).unwrap();
        f.body.tail.as_ref().unwrap().id
    };
    assert!(
        !rep_u64.mir.infallible_casts.contains_for(fallible_cast_id, None),
        "unconstrained UInt64.as?(Int) MUST NOT be elided as infallible"
    );
    assert!(
        rep_u64.mir.infallible_casts.contains_for(bounded_cast_id, None),
        "bounded UInt64 (<= 100u64).as?(Int) should be proved infallible"
    );

    // (3) Float-to-int constant proof accounts for intermediate `Float32` rounding:
    //     2147483647.0 rounds to 2147483648.0 in Float32 (outside Int32) -> E0413; 42.0f32 -> OK.
    let rep_f32_round_bad = check_program(&parse_expanded(
        r#"
pub pure fn bad_lit() Int32 { (2147483647.0f32).as(Int32) }
pub pure fn bad_cast() Int32 { (2147483647.0.as!(Float32)).as(Int32) }
"#,
    ));
    assert!(
        !rep_f32_round_bad.ok
            && rep_f32_round_bad.diagnostics.iter().filter(|d| d.code == "E0413").count() == 2,
        "expected 2 E0413 errors for Float32-rounded overflow, got {:?}",
        rep_f32_round_bad.diagnostics
    );
    let rep_f32_ok = check_program(&parse_expanded(
        "pub pure fn ok_lit() Int32 { (42.0f32).as(Int32) }\n",
    ));
    assert!(rep_f32_ok.ok, "{:?}", rep_f32_ok.diagnostics);

    // (4) `.type` purity resolves exact receiver method overload: pure 0-arg OK, impure 1-arg -> E0610.
    let rep_ov_ok = check_program(&parse_expanded(
        r#"
pub record Boxed { x Int }
impl Boxed {
    pub pure fn get(self) Int { self.x }
    pub fn get(self, delta Int) Int { print(delta); self.x + delta }
}
pub fn ok(b Boxed) Int { b.get().type.size }
"#,
    ));
    assert!(rep_ov_ok.ok, "{:?}", rep_ov_ok.diagnostics);

    let rep_ov_bad = check_program(&parse_expanded(
        r#"
pub record Boxed { x Int }
impl Boxed {
    pub pure fn get(self) Int { self.x }
    pub fn get(self, delta Int) Int { print(delta); self.x + delta }
}
pub fn bad(b Boxed) Int { b.get(1).type.size }
"#,
    ));
    assert!(!rep_ov_bad.ok && has_err(&rep_ov_bad, "E0610"), "{:?}", rep_ov_bad.diagnostics);

    // (5) Generic `T.type.size` MUST NOT prematurely fold to 8 before monomorphization.
    let rep_gen_bad = check_program(&parse_expanded(
        r#"
pub pure fn bad_generic_size[T]() Bool
    ensures result == true
{
    T.type.size == 8
}
"#,
    ));
    assert!(
        !rep_gen_bad.ok,
        "generic `T.type.size == 8` must fail closed before monomorphization"
    );
    let rep_concrete_ok = check_program(&parse_expanded(
        r#"
pub pure fn concrete_size() Bool
    ensures result == true
{
    Int64.type.size == 8
}
"#,
    ));
    assert!(rep_concrete_ok.ok, "{:?}", rep_concrete_ok.diagnostics);

    // (6) `.match(Pat)` rejects temporary-rooted projections of `@linear` values (`E0821`),
    //     while allowing persistent local-rooted projections.
    let rep_proj_bad = check_program(&parse_expanded(
        r#"
@linear pub record Tok { v Int }
pub record Wrap { tok Tok, n Int }
fn make_pair() (Tok, Int) { (Tok { v = 1 }, 2) }
fn make_wrap() Wrap { Wrap { tok = Tok { v = 1 }, n = 2 } }
pub fn bad_first() Bool { make_pair().0.match(Tok { v: 1 }) }
pub fn bad_second() Bool { make_pair().1.match(2) }
pub fn bad_field() Bool { make_wrap().tok.match(Tok { v: 1 }) }
"#,
    ));
    assert!(
        !rep_proj_bad.ok
            && rep_proj_bad.diagnostics.iter().filter(|d| d.code == "E0821").count() >= 3,
        "expected E0821 for temporary-rooted linear projections, got {:?}",
        rep_proj_bad.diagnostics
    );

    let rep_proj_ok = check_program(&parse_expanded(
        r#"
@linear pub record Tok { v Int }
impl Tok { pub fn close(self) Int { self.v } }
pub record Wrap { tok Tok, n Int }
pub fn ok_local_proj(w Wrap) Int {
    let hit = w.tok.match(Tok { v: 1 })
    let Wrap { tok, n } = w
    let v = tok.close()
    if hit { v + n } else { 0 }
}
"#,
    ));
    assert!(rep_proj_ok.ok, "{:?}", rep_proj_ok.diagnostics);

    // (7) `.wrapping_as(T)` is strictly two's-complement integer-only (rejects float src or dst with E0413).
    for (label, src) in [
        ("float->int", "pub pure fn f(x Float) Int { x.wrapping_as(Int) }"),
        ("f64->f32", "pub pure fn f(x Float) Float32 { x.wrapping_as(Float32) }"),
        ("int->f32", "pub pure fn f(x Int) Float32 { x.wrapping_as(Float32) }"),
    ] {
        let rep = check_program(&parse_expanded(src));
        assert!(
            !rep.ok && has_err(&rep, "E0413"),
            "[{}] expected E0413 on float .wrapping_as, got {:?}",
            label,
            rep.diagnostics
        );
    }
}
