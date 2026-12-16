use super::format_taut_source;

#[test]
fn formats_pub_import_pub_attr_domain_attrs_and_unsafe_idempotently() {
    let messy = "\
pub   import   std.gpu.attr   as   gpu
import   std.ffi.{ CStr ,  Ptr  as  RawPtr }


@builtin_attr (\"demo.tag\")
pub   attr   tag (...args Any)

@verify.model_check (
init = init_s,
events = all_evs,
invariants = [
inv_a,
inv_b,
],
)
pub fn run_it(x Int) Int {
let s = \"\"\"
  keep raw
    indentation { intact }
\"\"\"
unsafe {
let y = x + 1
y
}
}
";
    let once = format_taut_source(messy);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "formatter must be strictly idempotent");
    assert!(once.contains("pub import std.gpu.attr as gpu\n"));
    assert!(once.contains("import std.ffi.{CStr, Ptr as RawPtr}\n"));
    assert!(once.contains("@builtin_attr(\"demo.tag\")\n"));
    assert!(once.contains("pub attr tag(...args Any)\n"));
    assert!(once.contains("@verify.model_check(\n    init = init_s,\n    events = all_evs,\n    invariants = [\n        inv_a,\n        inv_b,\n    ],\n)\n"));
    assert!(once.contains("  keep raw\n    indentation { intact }\n"));
    assert!(once.contains("    unsafe {\n        let y = x + 1\n        y\n    }\n"));
}

#[test]
fn formats_byte_literals_with_delimiters_and_record_shorthand_idempotently() {
    let src = "\
pub pure fn scan(b Bytes) Bool {
if b[0] == b'{' || b[0] == b'}' || b[0] == b'\"' || b[0] == b'\\'' || b[0] == b'/' {
    return true
}
false
}
";
    let once = format_taut_source(src);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "byte literals with delimiters must format idempotently");
    assert!(once.contains("    if b[0] == b'{'"));
    assert!(once.contains("        return true\n    }\n    false\n"));
}

#[test]
fn indents_fn_and_loop_header_clauses_expands_semicolon_blocks_and_preserves_simple_if() {
    let messy = "\
pub pure fn align_up[T](
n Int,
xs List[T],
) Int
where T: Eq
requires n >= 0
ensures result >= n
{
let simple = if n > 0 { n } else { 0 }
while n > 0
invariant n >= 0
decreases n
{
    return simple
}
simple
}

pub pure fn enc_add_w(rd Int, rn Int, rm Int) UInt32  { let hi = 0x0b000000 | (rm << 16); let lo = (rn << 5) | rd; (hi | lo).wrapping_as(UInt32) }

pub record Deque {
cap Int
where cap >= 0
}
";
    let once = format_taut_source(messy);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "upgraded formatter must be strictly idempotent");
    assert!(
        once.contains(") Int\n    where T: Eq\n    requires n >= 0\n    ensures result >= n\n{\n"),
        "fn header clauses must be indented +1:\n{}",
        once
    );
    assert!(
        once.contains("    let simple = if n > 0 { n } else { 0 }\n"),
        "simple single-line if must be preserved:\n{}",
        once
    );
    assert!(
        once.contains("    while n > 0\n        invariant n >= 0\n        decreases n\n    {\n"),
        "while header clauses must be indented +1:\n{}",
        once
    );
    assert!(
        once.contains("pub pure fn enc_add_w(rd Int, rn Int, rm Int) UInt32 {\n    let hi = 0x0b000000 | (rm << 16)\n    let lo = (rn << 5) | rd\n    (hi | lo).wrapping_as(UInt32)\n}\n"),
        "multi-statement semicolon block must expand cleanly with single space before `{{`:\n{}",
        once
    );
    assert!(
        once.contains("pub record Deque {\n    cap Int\n    where cap >= 0\n}\n"),
        "record body `where` must stay aligned with fields (no double indent):\n{}",
        once
    );
}

#[test]
fn formats_all_stdlib_taut_files_idempotently_and_preserves_parsing() {
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for ent in entries.flatten() {
            let p = ent.path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().and_then(|e| e.to_str()) == Some("taut") {
                out.push(p);
            }
        }
    }
    let std_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut files = Vec::new();
    walk(&std_dir, &mut files);
    assert!(files.len() >= 50, "expected >= 50 std/ .taut files");
    for f in files {
        let src = std::fs::read_to_string(&f).unwrap();
        let once = format_taut_source(&src);
        let twice = format_taut_source(&once);
        assert_eq!(
            once,
            twice,
            "formatter not idempotent on {}",
            f.display()
        );
        crate::parse_with_file_id(&once, 0).unwrap_or_else(|e| {
            panic!("formatted {} failed to parse: {}", f.display(), e);
        });
    }
}

#[test]
fn leading_binary_operators_and_long_line_auto_wrap_are_idempotent_and_parse_preserving() {
    // 1. Parser accepts leading binary continuation operators across newlines (`&&`, `||`, `+`, `*`, `++`)
    //    while preserving `-1` as a standalone tail expression (not subtraction!).
    let leading_src = r#"
pub fn check_leading(a Bool, b Bool, c Bool, x Int, y Int) Int {
if a
    && b
    || c {
    let v = x
        + y
        * 2
    let s = "hello"
        ++ " world"
    if len(s) > 0 {
        return v
    }
}
let _u = x
-1
}
"#;
    let prog = crate::parse_with_file_id(leading_src, 0)
        .expect("leading binary operators across newlines must parse cleanly");
    assert_eq!(prog.items.len(), 1);
    let fmt1 = format_taut_source(leading_src);
    let fmt2 = format_taut_source(&fmt1);
    assert_eq!(fmt1, fmt2, "leading binop formatting must be idempotent");
    crate::parse_with_file_id(&fmt1, 0).expect("formatted leading binop code must parse");

    // 2. Long >120-char boolean chain wraps at top-level `&&`/`||` with leading operator & idempotence,
    //    and >120-char single-line helper expands to 3 lines while short `if cond { a } else { b }` stays intact.
    let long_src = r#"
pub fn long_helper(alpha_value Int, beta_value Int, gamma_value Int, delta_value Int) Int { alpha_value + beta_value + gamma_value + delta_value + 12345 }

pub fn check_long(first_flag Bool, second_flag Bool, third_flag Bool, fourth_flag Bool, fifth_flag Bool) Int {
if first_flag && second_flag && third_flag && fourth_flag && fifth_flag && (first_flag || second_flag) && third_flag {
    return if first_flag { 1 } else { 2 }
}
0
}
"#;
    let wrapped1 = format_taut_source(long_src);
    let wrapped2 = format_taut_source(&wrapped1);
    assert_eq!(wrapped1, wrapped2, "auto-wrapped output must be strictly idempotent");
    assert!(
        wrapped1.contains("        && "),
        "expected wrapped continuation line with leading `&& `, got:\n{}",
        wrapped1
    );
    assert!(
        wrapped1.contains("return if first_flag { 1 } else { 2 }"),
        "short single-line if/else must remain compact, got:\n{}",
        wrapped1
    );
    assert!(
        wrapped1.contains("pub fn long_helper(alpha_value Int, beta_value Int, gamma_value Int, delta_value Int) Int {\n    alpha_value"),
        "over-120-char single-line helper must expand, got:\n{}",
        wrapped1
    );
    crate::parse_with_file_id(&wrapped1, 0)
        .expect("auto-wrapped code must parse cleanly");
}

#[test]
fn round5_b3_leading_pipe_and_advanced_auto_wrapping() {
    // 1. Parser accepts leading `|` inside `(...)` (`paren_depth > 0`) and in `match` arm patterns.
    let leading_pipe_src = r#"
pub fn encode_word(op Int, rd Int, rn Int, rm Int) Int {
(
    (op << 24)
    | (rm << 16)
    | (rn << 5)
    | rd
)
}

pub fn classify_op(op Int) Int {
match op {
    1 | 2
        | 3
        | 4 => 10
    _ => 0
}
}
"#;
    let prog = crate::parse_with_file_id(leading_pipe_src, 0)
        .expect("leading `|` inside (...) and in match arms must parse cleanly");
    assert_eq!(prog.items.len(), 2);
    let lp1 = format_taut_source(leading_pipe_src);
    let lp2 = format_taut_source(&lp1);
    assert_eq!(lp1, lp2, "leading pipe formatting must be idempotent");
    crate::parse_with_file_id(&lp1, 0).expect("formatted leading pipe code must parse");

    // 2. Auto-wrap >120-col multi-pattern match arm, >120-col parenthesized bitwise `|` chain,
    //    and >120-col >=3-item function signature & call argument lists.
    let long_src = r#"
pub fn emit_long_signature(first_register_index Int, second_register_index Int, third_register_index Int, fourth_register_index Int) Int {
let packed = ((first_register_index << 24) | (second_register_index << 16) | (third_register_index << 8) | (fourth_register_index << 4) | 255)
let fallback = helper_call(first_register_index + 1000, second_register_index + 2000, third_register_index + 3000, fourth_register_index + 4000)
match packed {
    100001 | 100002 | 100003 | 100004 | 100005 | 100006 | 100007 | 100008 | 100009 | 100010 | 100011 | 100012 | 100013 => 42
    _ => fallback
}
}
"#;
    let w1 = format_taut_source(long_src);
    let w2 = format_taut_source(&w1);
    assert_eq!(w1, w2, "Round 5 B3 auto-wrapping must be strictly idempotent");
    assert!(
        w1.contains("\n        | 1000") || w1.contains("\n            | 1000"),
        "expected wrapped multi-pattern match arm, got:\n{}",
        w1
    );
    assert!(
        w1.contains(" |\n        ("),
        "expected wrapped parenthesized bitwise-OR chain with trailing `|`, got:\n{}",
        w1
    );
    assert!(
        w1.contains("pub fn emit_long_signature(\n"),
        "expected wrapped long function signature, got:\n{}",
        w1
    );
    assert!(
        w1.contains("helper_call(\n"),
        "expected wrapped long call argument list, got:\n{}",
        w1
    );
    crate::parse_with_file_id(&w1, 0)
        .unwrap_or_else(|e| panic!("wrapped B3 output failed to parse: {}\n{}", e, w1));
}

#[test]
fn d67_canonical_modifier_order_is_enforced_and_idempotent() {
    let messy = r#"pure pub fn add(a Int, b Int) Int {
a + b
}

unsafe async pub fn io_task() Int {
1
}

ghost pub pure fn law_id(x Int) {
}

pure proof pub fn law_proof(x Int) {
}

extern "C" pub fn c_puts(s CStr) Int

ghost pub record GhostTok {
pub id Int
}

pub @linear record LinearTok {
id Int
}

pure pub(pkg) fn pkg_helper() Int {
let linear = 1
unsafe {
    linear
}
}
"#;
    let once = format_taut_source(messy);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "D-67 canonical modifier formatting must be strictly idempotent");
    assert!(once.contains("pub pure fn add(a Int, b Int) Int {\n"), "got:\n{}", once);
    assert!(once.contains("pub async unsafe fn io_task() Int {\n"), "got:\n{}", once);
    assert!(once.contains("pub ghost pure fn law_id(x Int) {\n"), "got:\n{}", once);
    assert!(once.contains("pub proof pure fn law_proof(x Int) {\n"), "got:\n{}", once);
    assert!(once.contains("pub extern \"C\" fn c_puts(s CStr) Int\n"), "got:\n{}", once);
    assert!(once.contains("pub ghost record GhostTok {\n"), "got:\n{}", once);
    assert!(once.contains("@linear\npub record LinearTok {\n"), "got:\n{}", once);
    assert!(once.contains("pub(pkg) pure fn pkg_helper() Int {\n"), "got:\n{}", once);
    assert!(once.contains("    let linear = 1\n    unsafe {\n"), "must not mangle local bindings/unsafe blocks:\n{}", once);
    crate::parse_with_file_id(&once, 0)
        .unwrap_or_else(|e| panic!("D-67 canonical formatted output failed to parse: {}\n{}", e, once));
}

#[test]
fn def93_call_paren_bitor_and_binop_wrap_reparse_and_idempotent() {
    let src = r#"
pub fn emit_bits(vals List[Int], first_field_bits Int, second_field_bits Int, third_field_bits Int, fourth_field_bits Int) List[Int] {
var out = vals
out.push((first_field_bits << 24) | (second_field_bits << 16) | (third_field_bits << 8) | (fourth_field_bits << 4) | 255)
let ok = first_field_bits > 0 && second_field_bits > 0 && third_field_bits > 0 && fourth_field_bits > 0 && (first_field_bits + second_field_bits) > 10
if ok { out } else { out }
}
"#;
    let f1 = format_taut_source(src);
    let f2 = format_taut_source(&f1);
    assert_eq!(f1, f2, "DEF-93 formatted call-paren bitwise-OR must be strictly idempotent");
    assert!(
        !f1.contains("\n        | "),
        "DEF-93 must keep trailing `|` rather than emitting leading `|` inside call parens:\n{}",
        f1
    );
    crate::parse_with_file_id(&f1, 0)
        .unwrap_or_else(|e| panic!("DEF-93 formatted output failed to re-parse: {}\n{}", e, f1));

    // Hand-written leading `|` inside call parens must also parse cleanly now that call parens track `paren_depth`.
    let hand_leading_pipe = r#"
pub fn hand_call(vals List[Int], a Int, b Int, c Int) {
vals.push(
    a
    | b
    | c
)
}
"#;
    crate::parse_with_file_id(hand_leading_pipe, 0)
        .expect("leading `|` inside call parens must also parse cleanly");
}

#[test]
fn hoists_leading_item_attrs_onto_own_lines_idempotently() {
    let src = r#"@linear pub record LinearTok {
id Int
}

@ffi.repr(UInt8) pub enum WireKind {
Ping,
Pong,
}

@doc("token") @derive(Eq, Hash) pub type TokenId = Int where self > 0

@verify.gate pub pure fn check_tok(t TokenId) Bool {
t.raw() > 0
}

@custom trait GateSink {
@verify.requires_gate(check_tok) fn commit(self) Int
}

@custom impl GateSink for LinearTok {
@verify.requires_gate(check_tok) fn commit(self) Int {
    self.id
}
}

@doc("already") @derive(Eq)
pub type AlreadyHoisted = Int
"#;
    let once = format_taut_source(src);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "attr hoisting must be strictly idempotent");
    assert!(once.contains("@linear\npub record LinearTok {\n"), "got:\n{}", once);
    assert!(once.contains("@ffi.repr(UInt8)\npub enum WireKind {\n"), "got:\n{}", once);
    assert!(
        once.contains("@doc(\"token\")\n@derive(Eq, Hash)\npub type TokenId = Int where self > 0\n"),
        "got:\n{}",
        once
    );
    assert!(
        once.contains("@verify.gate\npub pure fn check_tok(t TokenId) Bool {\n"),
        "got:\n{}",
        once
    );
    assert!(
        once.contains("@custom\ntrait GateSink {\n    @verify.requires_gate(check_tok)\n    fn commit(self) Int\n}\n"),
        "got:\n{}",
        once
    );
    assert!(
        once.contains("@custom\nimpl GateSink for LinearTok {\n    @verify.requires_gate(check_tok)\n    fn commit(self) Int {\n"),
        "got:\n{}",
        once
    );
    assert!(
        once.contains("@doc(\"already\") @derive(Eq)\npub type AlreadyHoisted = Int\n"),
        "already-hoisted attr line must stay untouched:\n{}",
        once
    );
    crate::parse_with_file_id(&once, 0)
        .unwrap_or_else(|e| panic!("hoisted formatted output failed to parse: {}\n{}", e, once));
}

#[test]
fn formats_ergonomics_l2a_dot_variant_named_enum_and_opt_chain_idempotently() {
    let src = "\
pub enum EffectResolution {
    DispatchDenied
    CompletedOk { pub attempt Int, pub cost Int }
    OutcomeUnknown { pub attempt Int, pub exited Bool, pub slot_held Bool }
    where !exited || !slot_held
}

pub fn run(cfg Option[Int], s EffectResolution) EffectResolution {
    let x = cfg??.to_text() ?? \"none\"
    discard x
    if s == .DispatchDenied {
        return .OutcomeUnknown { attempt = 1, exited = false, slot_held = true }
    }
    .DispatchDenied
}
";
    let once = format_taut_source(src);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "Wave L-2a formatting must be strictly idempotent");
    assert!(once.contains("    .DispatchDenied\n"), "got:\n{}", once);
    assert!(once.contains("cfg??.to_text() ?? \"none\""), "got:\n{}", once);
    crate::parse_with_file_id(&once, 0).unwrap_or_else(|e| {
        panic!("formatted Wave L-2a source must re-parse cleanly: {}\n{}", e, once)
    });
}
