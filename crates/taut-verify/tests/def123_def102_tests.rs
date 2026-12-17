//! Regression & soundness tests for `D-71` (`DEF-123` strict `match` variant-vs-scrutinee typing
//! + `E0301`/`E0302` exhaustiveness, and `DEF-102` bare `@distinct` built-in sequence index rejection).

use taut_syntax::parse;
use taut_verify::check_program;

fn has_code(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

#[test]
fn def123_rejects_mismatched_variant_patterns_on_non_enum_and_wrong_enum_fail_closed() {
    // 1. Exact Pivot M10 bug: matching Result `Ok`/`Err` on `List[Text]` -> E0205!
    let list_result_bug = r#"
fn bad_read_dir(xs List[Text]) Int {
    match xs {
        Ok(ents) => len(ents)
        Err(_) => 0
    }
}
"#;
    let rep = check_program(&parse(list_result_bug).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0205"),
        "Ok/Err on List[Text] must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 2. Matching `Option` (`Some`/`None`) on `Int` -> E0205!
    let int_option_bug = r#"
fn bad_int(x Int) Int {
    match x {
        Some(v) => v
        None => 0
    }
}
"#;
    let rep = check_program(&parse(int_option_bug).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0205"),
        "Some/None on Int must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 3. Matching `Result` variant (`Ok`) on `Option[Int]` -> E0205!
    let opt_with_ok = r#"
fn bad_opt(x Option[Int]) Int {
    match x {
        Ok(v) => v
        _ => 0
    }
}
"#;
    let rep = check_program(&parse(opt_with_ok).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0205"),
        "Ok(v) on Option[Int] must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 4. Matching `Option` variant (`Some`) on `Result[Int, Text]` -> E0205!
    let res_with_some = r#"
fn bad_res(x Result[Int, Text]) Int {
    match x {
        Some(v) => v
        _ => 0
    }
}
"#;
    let rep = check_program(&parse(res_with_some).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0205"),
        "Some(v) on Result[Int, Text] must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 5. Wrong enum qualifier (both unit and payload variants) -> E0205!
    let wrong_qual = r#"
enum Color { Red, Green }
enum Shape { Red, Circle(Int) }

fn bad_qual_unit(c Color) Int {
    match c {
        Shape.Red => 1
        _ => 0
    }
}

fn bad_qual_payload(c Color) Int {
    match c {
        Shape.Circle(r) => r
        _ => 0
    }
}
"#;
    let rep = check_program(&parse(wrong_qual).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 2,
        "wrong enum qualifiers must emit >=2 E0205 diagnostics, got: {:?}",
        rep.diagnostics
    );

    // 6. Nonexistent payload variant on user enum -> E0205!
    let unknown_payload_var = r#"
enum Status { Ready, Busy(Int) }

fn bad_var(s Status) Int {
    match s {
        Bogus(x) => x
        _ => 0
    }
}
"#;
    let rep = check_program(&parse(unknown_payload_var).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0205"),
        "unknown payload variant must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 7. Generic function with known outer container `List[T]` or `Option[T]` -> STILL E0205!
    let generic_bad = r#"
fn bad_generic_list[T](xs List[T]) Int {
    match xs {
        Ok(_) => 1
        Err(_) => 0
    }
}

fn bad_generic_opt[T](x Option[T]) Int {
    match x {
        Ok(_) => 1
        _ => 0
    }
}
"#;
    let rep = check_program(&parse(generic_bad).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 2,
        "generic List[T]/Option[T] wrong variant patterns must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def123_rejects_arity_mismatches_nested_mismatches_and_preserves_e0303() {
    // 1. Unit variant `None` matched with payload `None(x)` -> E0205!
    let unit_with_payload = r#"
fn bad_none_payload(x Option[Int]) Int {
    match x {
        Some(v) => v
        None(y) => y
    }
}
"#;
    let rep = check_program(&parse(unit_with_payload).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0205"),
        "None(y) must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 2. Multi-payload enum arity mismatch (1 binding or 3 subpatterns for 2-field variant) -> E0205!
    let arity_mismatch = r#"
enum PairEnum { Pair(Int, Int), Empty }

fn bad_arity_1(p PairEnum) Int {
    match p {
        Pair(a) => a
        Empty => 0
    }
}

fn bad_arity_3(p PairEnum) Int {
    match p {
        Pair(a, b, c) => a + b + c
        Empty => 0
    }
}
"#;
    let rep = check_program(&parse(arity_mismatch).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 2,
        "payload arity mismatches must emit >=2 E0205 diagnostics, got: {:?}",
        rep.diagnostics
    );

    // 3. Recursive nested mismatches (inside Ok(..), Tuple, Record, Bind, Or) -> E0205!
    let nested_bad = r#"
record Boxed { inner Int }

fn bad_nested_result(r Result[List[Int], Text]) Int {
    match r {
        Ok(Some(x)) => x
        _ => 0
    }
}

fn bad_nested_tuple(t (List[Int], Int)) Int {
    match t {
        (Ok(x), _) => 1
        _ => 0
    }
}

fn bad_nested_record(b Boxed) Int {
    match b {
        Boxed { inner = Some(x) } => x
        _ => 0
    }
}

fn bad_bind_pattern(xs List[Int]) Int {
    match xs {
        whole @ Ok(_) => 1
        _ => 0
    }
}

fn bad_or_pattern(r Result[Int, Text]) Int {
    match r {
        Ok(x) | Some(x) => x
        Err(_) => 0
    }
}
"#;
    let rep = check_program(&parse(nested_bad).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 5,
        "all 5 nested variant mismatch cases must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 4. Unresolved uppercase non-variant typo on Int still reports E0303 (not silently ignored).
    let const_typo = r#"
const OP_ADD Int = 1
fn check_op(op Int) Int {
    match op {
        OP_ADDD => 1
        _ => 0
    }
}
"#;
    let rep = check_program(&parse(const_typo).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0303"),
        "unresolved uppercase constant typo must keep E0303, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def123_preserves_exhaustiveness_e0301_strict_match_e0302_and_valid_matches() {
    // 1. Non-exhaustive enum match -> E0301.
    let non_exhaustive = r#"
enum Dir { North, South, East }
fn bad_dir(d Dir) Int {
    match d {
        North => 1
        South => 2
    }
}
"#;
    let rep = check_program(&parse(non_exhaustive).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0301"),
        "missing enum variant must fail with E0301, got: {:?}",
        rep.diagnostics
    );

    // 2. Opt-in `@deny(wildcard_match)` rejects wildcard `_` -> E0302.
    let strict_match_wildcard = r#"
enum Dir { North, South, East }
@deny(wildcard_match)
fn strict_dir(d Dir) Int {
    match d {
        North => 1
        _ => 0
    }
}
"#;
    let rep = check_program(&parse(strict_match_wildcard).expect("parse"));
    assert!(
        !rep.ok && has_code(&rep, "E0302"),
        "@deny(wildcard_match) with wildcard must fail with E0302, got: {:?}",
        rep.diagnostics
    );

    // 3. Valid matches (wildcard `_` without `@deny(wildcard_match)`, nested Option/Result,
    //    multi-payload enum, qualified enum, generic Option[T]) -> ALL PASS!
    let valid = r#"
enum Op { Add, Sub }

enum ExprVal { Pair(Int, Int), Empty }

fn ok_wildcard(o Op) Int {
    match o {
        Op.Add => 1
        _ => 0
    }
}

fn ok_result(r Result[Option[Int], Text]) Int {
    match r {
        Ok(Some(v)) => v
        Ok(None) => 0
        Err(_) => -1
    }
}

fn ok_multi(e ExprVal) Int {
    match e {
        Pair(a, b) => a + b
        Empty => 0
    }
}

fn ok_generic[T](opt Option[T]) Bool {
    match opt {
        Some(_) => true
        None => false
    }
}
"#;
    let rep = check_program(&parse(valid).expect("parse"));
    assert!(
        rep.ok,
        "valid matches (including wildcard `_` without @deny(wildcard_match)) must pass, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def102_rejects_bare_distinct_indices_on_builtin_sequences_read_write_and_slice() {
    // 1. Bare `@distinct` read & write on `List[Int]` -> E0205!
    let list_idx = r#"
pub type UserId = Int where self >= 0

fn bad_list_read(xs List[Int], uid UserId) Int {
    xs[uid]
}

fn bad_list_write(inout xs List[Int], uid UserId) {
    xs[uid] = 42
}
"#;
    let rep = check_program(&parse(list_idx).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 2,
        "bare @distinct index read & write on List[Int] must emit >=2 E0205, got: {:?}",
        rep.diagnostics
    );

    // 2. Bare `@distinct` read & write on fixed array `[Int; 4]` -> E0205!
    let array_idx = r#"
pub type SlotIdx = Int where self >= 0 && self < 4

fn bad_arr_read(arr [Int; 4], s SlotIdx) Int {
    arr[s]
}

fn bad_arr_write(inout arr [Int; 4], s SlotIdx) {
    arr[s] = 9
}
"#;
    let rep = check_program(&parse(array_idx).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 2,
        "bare @distinct index read & write on [Int; 4] must emit >=2 E0205, got: {:?}",
        rep.diagnostics
    );

    // 3. Bare `@distinct` on `Bytes`, `b"..."` ByteStr, `Text` slice, `List` slice, and phantom `Id[T]` -> E0205!
    let other_seqs = r#"
pub type BytePos = Int where self >= 0

pub type Id[T] = Int where self >= 0

record Block { x Int }

fn bad_bytes(bs Bytes, p BytePos) UInt8 {
    bs[p]
}

fn bad_bytestr(p BytePos) UInt8 {
    b"hello"[p]
}

fn bad_text_slice(s Text, p BytePos) Text {
    s[p..3]
}

fn bad_list_slice(xs List[Int], p BytePos) List[Int] {
    xs[0..p]
}

fn bad_phantom(xs List[Int], bid Id[Block]) Int {
    xs[bid]
}
"#;
    let rep = check_program(&parse(other_seqs).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 5,
        "bare @distinct on Bytes/ByteStr/Text slice/List slice/phantom Id[T] must emit >=5 E0205, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def102_allows_raw_extraction_and_trait_index_typed_containers_and_rejects_wrong_key() {
    // 1. `.raw()` extraction works cleanly (including L0Fast bounds-check elision!) AND custom
    //    `trait Index` keyed by `@distinct` `BlockId` works cleanly!
    let valid = r#"
@derive(Eq, Ord, Hash)
pub type BlockId = Int where self >= 0 && self < 4

@derive(Eq, Ord, Hash)
pub type VRegId = Int where self >= 0 && self < 4

trait Index {
    type Key
    type Output
    pure fn index(self, key Self.Key) Self.Output
}

record BlockTable {
    items List[Int]
}

impl Index for BlockTable {
    type Key = BlockId
    type Output = Int

    pub pure fn index(self, key BlockId) Int {
        self.items[key.raw()]
    }
}

fn ok_raw_and_typed_list(
    inout xs List[Int],
    inout arr [Int; 4],
    s Text,
    tbl BlockTable,
    bid BlockId,
) Int
    requires len(xs) >= 4
{
    xs[bid.raw()] = 10
    arr[bid.raw()] = 20
    let _sub = s[bid.raw()..4]
    let _b = b"abcd"[bid.raw()]
    xs[bid.raw()] + arr[bid.raw()] + tbl[bid]
}
"#;
    let rep = check_program(&parse(valid).expect("parse"));
    assert!(
        rep.ok,
        ".raw() indexing and trait Index[BlockId] must pass cleanly, got: {:?}",
        rep.diagnostics
    );

    // 2. Indexing `BlockTable` (`Index<Key = BlockId>`) with a `VRegId` OR bare `Int` -> E0205!
    let wrong_key = r#"
@derive(Eq, Ord, Hash)
pub type BlockId = Int where self >= 0

@derive(Eq, Ord, Hash)
pub type VRegId = Int where self >= 0

trait Index {
    type Key
    type Output
    pure fn index(self, key Self.Key) Self.Output
}

record BlockTable {
    items List[Int]
}

impl Index for BlockTable {
    type Key = BlockId
    type Output = Int

    pub pure fn index(self, key BlockId) Int {
        self.items[key.raw()]
    }
}

fn bad_wrong_distinct_key(tbl BlockTable, vid VRegId) Int {
    tbl[vid]
}

fn bad_bare_int_key(tbl BlockTable) Int {
    tbl[0]
}
"#;
    let rep = check_program(&parse(wrong_key).expect("parse"));
    let e0205_count = rep.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep.ok && e0205_count >= 2,
        "indexing BlockTable with VRegId or bare Int must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def123_def102_real_stdlib_fs_typed_list_span_and_ffi_enum() {
    let uniq = format!(
        "taut_def123_def102_std_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let tmp = std::env::temp_dir().join(uniq);
    let _ = std::fs::create_dir_all(&tmp);

    // 1. Exact Pivot M10 bug against real `std.os.fs.read_dir(path) -> List[Text]` -> E0205!
    let fs_bug = tmp.join("fs_bug.taut");
    std::fs::write(
        &fs_bug,
        r#"
import std.os.fs as fs

pub fn count_dir(dir Text) Int {
    match fs.read_dir(dir) {
        Ok(ents) => len(ents)
        Err(_) => 0
    }
}
"#,
    )
    .unwrap();
    let prog = taut_pkg::load_program_with_imports(&fs_bug).expect("load fs_bug");
    let rep = check_program(&prog);
    assert!(
        !rep.ok && has_code(&rep, "E0205"),
        "real std.os.fs.read_dir matched against Ok/Err must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 2. Real `std.collections.TypedList[BlockId, Int]`, `std.mem.Span[UInt8]`, and `@ffi.repr(UInt8)` enum:
    //    valid positive usages PASS; mismatched keys / bare Span[BlockId] / payload on unit ffi enum -> E0205!
    let std_ok = tmp.join("std_ok.taut");
    std::fs::write(
        &std_ok,
        r#"
import std.collections.{TypedList, ListKey}
import std.mem as mem
import std.ffi

@derive(Eq, Ord, Hash)
pub type BlockId = Int where self >= 0

impl ListKey for BlockId {
    pub pure fn to_index(self) Int
        ensures result >= 0
    {
        self.raw()
    }
    pub pure fn from_index(idx Int) BlockId
        requires idx >= 0
    {
        BlockId.from(idx)
    }
}

@ffi.repr(UInt8)
pub enum AluOp { Add = 1, Sub = 2 }

pub fn ok_usage(tl TypedList[BlockId, Int], sp mem.Span[UInt8], bid BlockId, op AluOp) Int {
    let a = tl[bid]
    let b = sp[bid.raw()].as!(Int)
    let c = match op {
        AluOp.Add => 1
        _ => 0
    }
    a + b + c
}
"#,
    )
    .unwrap();
    let prog_ok = taut_pkg::load_program_with_imports(&std_ok).expect("load std_ok");
    let rep_ok = check_program(&prog_ok);
    assert!(
        rep_ok.ok,
        "valid TypedList[BlockId, Int] + Span[bid.raw()] + @ffi.repr enum match must pass, got: {:?}",
        rep_ok.diagnostics
    );

    let std_bad = tmp.join("std_bad.taut");
    std::fs::write(
        &std_bad,
        r#"
import std.collections.{TypedList, ListKey}
import std.mem as mem
import std.ffi

@derive(Eq, Ord, Hash)
pub type BlockId = Int where self >= 0

@derive(Eq, Ord, Hash)
pub type VRegId = Int where self >= 0

impl ListKey for BlockId {
    pub pure fn to_index(self) Int
        ensures result >= 0
    {
        self.raw()
    }
    pub pure fn from_index(idx Int) BlockId
        requires idx >= 0
    {
        BlockId.from(idx)
    }
}

@ffi.repr(UInt8)
pub enum AluOp { Add = 1, Sub = 2 }

pub fn bad_span_distinct(sp mem.Span[UInt8], bid BlockId) UInt8 {
    sp[bid]
}

pub fn bad_typed_list_wrong_key(tl TypedList[BlockId, Int], vid VRegId) Int {
    tl[vid]
}

pub fn bad_ffi_enum_payload(op AluOp) Int {
    match op {
        AluOp.Add(x) => x
        AluOp.Sub => 0
    }
}
"#,
    )
    .unwrap();
    let prog_bad = taut_pkg::load_program_with_imports(&std_bad).expect("load std_bad");
    let rep_bad = check_program(&prog_bad);
    let e0205_count = rep_bad.diagnostics.iter().filter(|d| d.code == "E0205").count();
    assert!(
        !rep_bad.ok && e0205_count >= 3,
        "real stdlib bad Span[bid], TypedList[vid], and AluOp.Add(x) must emit >=3 E0205, got: {:?}",
        rep_bad.diagnostics
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn deny_wildcard_match_rejects_catch_all_and_accepts_exhaustive_enum_on_fn_and_impl() {
    // 1. `@deny(wildcard_match)` (zero imports needed!) rejects catch-all `_` -> E0302.
    let deny_wildcard_fn = r#"
enum Dir { North, South, East }

@deny(wildcard_match)
fn strict_dir(d Dir) Int {
    match d {
        North => 1
        _ => 0
    }
}
"#;
    let rep_bad = check_program(&parse(deny_wildcard_fn).expect("parse deny_wildcard_fn"));
    assert!(
        !rep_bad.ok
            && has_code(&rep_bad, "E0302")
            && rep_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0302" && d.message.contains("@deny(wildcard_match)")),
        "@deny(wildcard_match) with wildcard `_` must fail with E0302, got: {:?}",
        rep_bad.diagnostics
    );

    // 2. `@deny(wildcard_match)` accepts exhaustive enum match (no `_`)!
    let deny_exhaustive_fn = r#"
enum Dir { North, South, East }

@deny(wildcard_match)
fn exhaustive_dir(d Dir) Int {
    match d {
        North => 1
        South => 2
        East => 3
    }
}
"#;
    let rep_ok = check_program(&parse(deny_exhaustive_fn).expect("parse deny_exhaustive_fn"));
    assert!(
        rep_ok.ok,
        "@deny(wildcard_match) with exhaustive enum match must pass, got: {:?}",
        rep_ok.diagnostics
    );

    // 3. `@deny(wildcard_match)` on an `impl` block enforces wildcard rejection on all its methods!
    let deny_impl_bad = r#"
enum Mode { Fast, Safe }
record Runner { id Int }

@deny(wildcard_match)
impl Runner {
    fn run_bad(self, m Mode) Int {
        match m {
            Fast => self.id
            _ => 0
        }
    }
}
"#;
    let rep_impl_bad = check_program(&parse(deny_impl_bad).expect("parse deny_impl_bad"));
    assert!(
        !rep_impl_bad.ok && has_code(&rep_impl_bad, "E0302"),
        "@deny(wildcard_match) on impl block must reject wildcard `_` with E0302, got: {:?}",
        rep_impl_bad.diagnostics
    );

    let deny_impl_ok = r#"
enum Mode { Fast, Safe }
record Runner { id Int }

@deny(wildcard_match)
impl Runner {
    fn run_ok(self, m Mode) Int {
        match m {
            Fast => self.id
            Safe => self.id + 1
        }
    }
}
"#;
    let rep_impl_ok = check_program(&parse(deny_impl_ok).expect("parse deny_impl_ok"));
    assert!(
        rep_impl_ok.ok,
        "@deny(wildcard_match) on impl block with exhaustive match must pass, got: {:?}",
        rep_impl_ok.diagnostics
    );
}

#[test]
fn step_c_retires_verify_pin_strict_match_induct_and_validates_replacements() {
    // 1. Negative controls: retired `@verify.pin` -> E0456, `@verify.strict_match` -> E0457,
    //    `@verify.induct` -> E0458 (both with and without `import std.verify`, on `fn` and `impl`
    //    methods, and via aliased/direct imports).
    let retired_pin_src = r#"
@verify.pin("proofs/lean4/Spec.lean#thm_ok")
pub pure fn f_pin(x Int) Int { x + 1 }
"#;
    let rep_pin = check_program(&parse(retired_pin_src).expect("parse retired_pin"));
    assert!(
        !rep_pin.ok
            && rep_pin.diagnostics.iter().any(|d| d.code == "E0456"
                && d.message.contains("@verify.lean")),
        "retired @verify.pin must fail closed with E0456 pointing to @verify.lean, got: {:?}",
        rep_pin.diagnostics
    );

    let retired_strict_src = r#"
enum Light { Red, Green }

@verify.strict_match
pub pure fn light_code(l Light) Int {
    match l {
        Red => 0
        Green => 1
    }
}
"#;
    let rep_strict = check_program(&parse(retired_strict_src).expect("parse retired_strict"));
    assert!(
        !rep_strict.ok
            && rep_strict.diagnostics.iter().any(|d| d.code == "E0457"
                && d.message.contains("@deny(wildcard_match)")),
        "retired @verify.strict_match must fail closed with E0457 pointing to @deny(wildcard_match), got: {:?}",
        rep_strict.diagnostics
    );

    let retired_induct_src = r#"
pub pure fn sum_to(n Int) Int {
    if n <= 0 { 0 } else { n + sum_to(n - 1) }
}

@verify.induct
pub ghost fn lemma_sum(n Int)
    requires n >= 0
    ensures 2 * sum_to(n) == n * (n + 1)
{}
"#;
    let rep_induct = check_program(&parse(retired_induct_src).expect("parse retired_induct"));
    assert!(
        !rep_induct.ok
            && rep_induct.diagnostics.iter().any(|d| d.code == "E0458"
                && d.message.contains("automatic")),
        "retired @verify.induct must fail closed with E0458 explaining automatic induction, got: {:?}",
        rep_induct.diagnostics
    );

    // Imported via `import std.verify` (including `as v` alias, direct `{pin}`, and `impl` method)
    let tmp = std::env::temp_dir().join(format!(
        "taut_stepc_retired_attrs_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    let neg_dir = tmp.join("neg_pkg");
    let ok_dir = tmp.join("ok_pkg");
    std::fs::create_dir_all(&neg_dir).unwrap();
    std::fs::create_dir_all(&ok_dir).unwrap();
    std::fs::write(
        neg_dir.join("taut.toml"),
        "[package]\nname = \"stepc_neg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let imported_bad = neg_dir.join("main.taut");
    std::fs::write(
        &imported_bad,
        r#"import std.verify as v
import std.verify.{strict_match, induct}

pub record Boxed { pub x Int }
pub enum Color { Red, Blue }

impl Boxed {
    @v.pin("proofs/Foo.lean#m_thm")
    pub pure fn pinned_m(self) Int { self.x }

    @strict_match
    pub pure fn color_m(self, c Color) Int {
        match c {
            Red => 1
            Blue => 2
        }
    }
}

pub pure fn rec_sum(n Int) Int {
    if n <= 0 { 0 } else { n + rec_sum(n - 1) }
}

@induct
pub ghost fn bad_ind(n Int)
    requires n >= 0
    ensures 2 * rec_sum(n) == n * (n + 1)
{}
"#,
    )
    .unwrap();
    let loaded_bad = taut_pkg::load_program_with_imports(&imported_bad).expect("load imported_bad");
    let rep_imp = check_program(&loaded_bad);
    assert!(
        !rep_imp.ok
            && has_code(&rep_imp, "E0456")
            && has_code(&rep_imp, "E0457")
            && has_code(&rep_imp, "E0458"),
        "aliased/direct imports of retired @verify.{{pin,strict_match,induct}} must emit E0456/E0457/E0458, got: {:?}",
        rep_imp.diagnostics
    );

    // 2. Positive controls: canonical replacements `@verify.lean`, `@deny(wildcard_match)`,
    //    and zero-attribute automatic structural well-founded induction all pass cleanly!
    std::fs::write(
        ok_dir.join("taut.toml"),
        "[package]\nname = \"stepc_ok\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let imported_ok = ok_dir.join("main.taut");
    std::fs::write(
        &imported_ok,
        r#"import std.verify

pub enum Color { Red, Blue }

@verify.lean("proofs/Foo.lean#add_thm")
pub pure fn ok_add(x Int) Int
    requires x >= 0 && x < 100
    ensures result == x + 1
{
    x + 1
}

@deny(wildcard_match)
pub pure fn ok_color(c Color) Int {
    match c {
        Red => 1
        Blue => 2
    }
}

pub pure fn rec_sum(n Int) Int {
    if n <= 0 { 0 } else { n + rec_sum(n - 1) }
}

pub ghost fn ok_auto_ind(n Int)
    requires n >= 0
    ensures 2 * rec_sum(n) == n * (n + 1)
{}

pub fn main() Int {
    ok_add(40) + ok_color(Color.Red)
}
"#,
    )
    .unwrap();
    let loaded_ok = taut_pkg::load_program_with_imports(&imported_ok).expect("load imported_ok");
    let rep_ok = check_program(&loaded_ok);
    assert!(
        rep_ok.ok,
        "canonical @verify.lean + @deny(wildcard_match) + auto induction must pass cleanly, got: {:?}",
        rep_ok.diagnostics
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
