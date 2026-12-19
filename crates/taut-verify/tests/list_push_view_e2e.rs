//! Slice 2 formal verification tests: Real CoW `List.push` mathematical `View`
//! via top-level `ghost pure fn list_view` (`std.proof`) and automatic prefix preservation.
//!
//! Covers:
//! - Direct `List.push` on `inout List[Int]`, `List[FileId]` (nominal `type`), and `List[Entry]` (SoA records)
//! - Bounded (`forall k in 0..old(xs.len())`) and unbounded (`forall k Int { ... => ... }`) prefix preservation
//! - Chained double push (`xs.push(a); xs.push(b)`)
//! - Top-level `ghost pure fn list_view[T Eq]` (`std.proof`) constructive proof & view-only callee contracts
//! - Real business callers deriving length, last element, and prefix preservation with ZERO manual lemmas
//! - CoW sharing on both empty (`[]`) and non-empty (`[10, 20]`) lists (`let snap = xs; xs.push(v)`)
//! - Strict negative controls (corrupt prefix, wrong value, off-by-one ID, runtime ghost escape, `List[Float]` NaN)

use taut_prove::CounterexampleKind;
use taut_syntax::parse;
use taut_verify::{CheckReport, check_program};

fn check_inline(src: &str) -> CheckReport {
    let prog = parse(src).expect("parse inline program");
    check_program(&prog)
}

fn check_with_std(tag: &str, src: &str) -> CheckReport {
    let dir = std::env::temp_dir().join(format!(
        "taut_slice2_list_view_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let file = dir.join("main.taut");
    std::fs::write(&file, src).expect("write temp source");
    let prog = taut_pkg::load_program_with_imports(&file).expect("load program with std");
    let rep = check_program(&prog);
    let _ = std::fs::remove_dir_all(&dir);
    rep
}

#[test]
fn slice2_list_push_direct_and_chained_prefix_preservation() {
    let src = r#"
@derive(Eq)
pub type FileId = Int where self >= 0

pub record Entry {
    pub id Int
    pub val Int
}

pub fn append_int(inout xs List[Int], v Int) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())] == v
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}

pub fn append_int_unbounded(inout xs List[Int], v Int) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())] == v
    ensures forall k Int { (0 <= k && k < old(xs.len())) => xs[k] == old(xs)[k] }
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}

pub fn double_append(inout xs List[Int], a Int, b Int)
    ensures xs.len() == old(xs.len()) + 2
    ensures xs[old(xs.len())] == a
    ensures xs[old(xs.len()) + 1] == b
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
{
    xs.push(a)
    xs.push(b)
}

pub fn append_file_id(inout xs List[FileId], fid FileId) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())] == fid
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(fid)
    id
}

pub fn append_record(inout xs List[Entry], e Entry) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())].id == e.id
    ensures xs[old(xs.len())].val == e.val
    ensures forall k in 0..old(xs.len()): xs[k].id == old(xs)[k].id && xs[k].val == old(xs)[k].val
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(e)
    id
}

pub fn update_in_place_frame(inout xs List[Int], i Int, v Int)
    requires 0 <= i && i < xs.len()
    ensures xs.len() == old(xs.len())
    ensures xs[i] == v
    ensures forall k in 0..old(xs.len()): k == i || xs[k] == old(xs)[k]
{
    xs[i] = v
}
"#;
    let rep = check_inline(src);
    assert!(
        rep.diagnostics.is_empty(),
        "direct List.push & index-frame specs must verify cleanly, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn slice2_list_view_std_proof_and_business_caller_chaining() {
    let src = r#"
import std.proof.{list_view}

pub fn append_with_view(inout xs List[Int], v Int) Int
    ensures list_view(xs) == old(list_view(xs)).push(v)
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}

pub fn append_direct(inout xs List[Int], v Int) Int
    ensures xs.len() == old(xs.len()) + 1
    ensures xs[old(xs.len())] == v
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
    ensures result == old(xs.len())
{
    let id = xs.len()
    xs.push(v)
    id
}

pub fn business_caller_via_view_only(xs_in List[Int], v Int) Int
    ensures result == v
{
    var xs = xs_in
    let snap = xs
    let id = append_with_view(xs, v)
    ghost {
        assert xs.len() == snap.len() + 1
        assert 0 <= id && id < xs.len()
        assert forall k in 0..snap.len(): xs[k] == snap[k]
    }
    xs[id]
}

pub fn business_caller_via_direct(xs_in List[Int], v Int) Int
    ensures result == v
{
    var xs = xs_in
    let snap = xs
    let id = append_direct(xs, v)
    ghost {
        assert xs.len() == snap.len() + 1
        assert 0 <= id && id < xs.len()
        assert forall k in 0..snap.len(): xs[k] == snap[k]
    }
    xs[id]
}

pub fn cow_empty_and_nonempty_sharing() Int
    ensures result == 60
{
    var empty List[Int] = []
    let snap0 = empty
    empty.push(10)
    ghost {
        assert snap0.len() == 0
        assert empty.len() == 1
        assert empty[0] == 10
        assert list_view(empty) == list_view(snap0).push(10)
    }
    var ys List[Int] = [10, 20]
    let snap1 = ys
    ys.push(30)
    ghost {
        assert snap1.len() == 2
        assert ys.len() == 3
        assert ys[0] == 10 && ys[1] == 20 && ys[2] == 30
        assert forall k in 0..snap1.len(): ys[k] == snap1[k]
        assert list_view(ys) == list_view(snap1).push(30)
    }
    ys[0] + ys[1] + ys[2]
}
"#;
    let rep = check_with_std("pos_view", src);
    assert!(
        rep.diagnostics.is_empty(),
        "list_view + business caller + CoW sharing must verify cleanly, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn slice2_negative_controls_must_reject_with_concrete_counterexamples() {
    // 1. Corrupting an existing prefix element before push MUST be refuted with a concrete CE.
    let corrupt_prefix = r#"
pub fn bad_corrupt_prefix(inout xs List[Int], v Int)
    requires xs.len() > 0
    ensures forall k in 0..old(xs.len()): xs[k] == old(xs)[k]
{
    xs[0] = v
    xs.push(v)
}
"#;
    let rep1 = check_inline(corrupt_prefix);
    assert!(
        rep1.diagnostics.iter().any(|d| d.code == "V1004"
            && d.counterexample_kind == Some(CounterexampleKind::Concrete)),
        "corrupting prefix before push MUST fail V1004 with concrete CE, got: {:?}",
        rep1.diagnostics
    );

    // 2. Pushing the wrong value MUST be refuted with a concrete CE.
    let wrong_val = r#"
pub fn bad_push_wrong_val(inout xs List[Int], v Int)
    requires v < 1000000
    ensures xs[old(xs.len())] == v
{
    xs.push(v + 1)
}
"#;
    let rep2 = check_inline(wrong_val);
    assert!(
        rep2.diagnostics.iter().any(|d| d.code == "V1004"
            && d.counterexample_kind == Some(CounterexampleKind::Concrete)),
        "pushing wrong value MUST fail V1004 with concrete CE, got: {:?}",
        rep2.diagnostics
    );

    // 3. Returning off-by-one post-push len MUST be refuted.
    let oob_id = r#"
pub fn bad_oob_id(inout xs List[Int], v Int) Int
    ensures result < xs.len()
{
    xs.push(v)
    xs.len()
}
"#;
    let rep3 = check_inline(oob_id);
    assert!(
        rep3.diagnostics.iter().any(|d| d.code == "V1004"),
        "off-by-one return ID MUST fail V1004, got: {:?}",
        rep3.diagnostics
    );

    // 4. Corrupting prefix under `list_view` spec MUST be refuted with a concrete CE.
    let corrupt_view = r#"
import std.proof.{list_view}

pub fn bad_corrupt_view(inout xs List[Int], v Int)
    requires xs.len() > 0
    ensures list_view(xs) == old(list_view(xs)).push(v)
{
    xs[0] = v
    xs.push(v)
}
"#;
    let rep4 = check_with_std("neg_corrupt_view", corrupt_view);
    assert!(
        rep4.diagnostics.iter().any(|d| d.code == "V1004"
            && d.counterexample_kind == Some(CounterexampleKind::Concrete)),
        "corrupting prefix under list_view spec MUST fail V1004 with concrete CE, got: {:?}",
        rep4.diagnostics
    );

    // 5. Ghost non-interference: calling `list_view` from runtime code MUST fail E0703.
    let runtime_view = r#"
import std.proof.{list_view}

pub fn bad_runtime_escape(xs List[Int]) Int {
    let s = list_view(xs)
    len(s)
}
"#;
    let rep5 = check_with_std("neg_runtime_view", runtime_view);
    assert!(
        rep5.diagnostics.iter().any(|d| d.code == "E0703"),
        "calling list_view in runtime code MUST fail E0703, got: {:?}",
        rep5.diagnostics
    );

    // 6. D-80 NaN soundness: `list_view[T Eq]` MUST reject `List[Float]` (E0505 in ghost body + fail-closed in ensures).
    let float_view_body = r#"
import std.proof.{list_view}

pub fn bad_float_view_body(xs List[Float]) {
    ghost {
        let s = list_view(xs)
        assert len(s) == len(xs)
    }
}
"#;
    let rep6a = check_with_std("neg_float_view_body", float_view_body);
    assert!(
        rep6a.diagnostics.iter().any(|d| d.code == "E0505"),
        "List[Float] in ghost block MUST be rejected by list_view[T Eq] with E0505, got: {:?}",
        rep6a.diagnostics
    );

    let float_view_ensures = r#"
import std.proof.{list_view}

pub fn bad_float_view_ensures(inout xs List[Float], v Float)
    ensures list_view(xs) == old(list_view(xs)).push(v)
{
    xs.push(v)
}
"#;
    let rep6b = check_with_std("neg_float_view_ensures", float_view_ensures);
    assert!(
        !rep6b.diagnostics.is_empty(),
        "List[Float] in ensures MUST fail closed (never falsely proved), got: {:?}",
        rep6b.diagnostics
    );
}

#[test]
fn slice2_branch_merge_list_push_and_list_view_positive_and_negative() {
    let ok_src = r#"
import std.proof.{list_view}

pub fn both(inout xs List[Int], v Int, flag Bool)
    ensures xs.len() == old(xs.len()) + 1
    ensures forall j in 0..old(xs.len()): xs[j] == old(xs)[j]
    ensures xs[old(xs.len())] == (if flag { v } else { 3 })
{
    if flag { xs.push(v) } else { xs.push(3) }
}

pub fn choose_stmt(inout xs List[Int], b Bool)
    ensures forall i in 0..old(xs.len()): xs[i] == old(xs)[i]
{
    if b { xs.push(1) } else { xs.push(2) }
    return
}

pub fn choose_view(inout xs List[Int], b Bool)
    ensures list_view(xs) == old(list_view(xs)).push(if b { 1 } else { 2 })
{
    if b { xs.push(1) } else { xs.push(2) }
}

pub fn maybe_push(inout xs List[Int], v Int, do_push Bool)
    ensures xs.len() == old(xs.len()) + (if do_push { 1 } else { 0 })
    ensures forall i in 0..old(xs.len()): xs[i] == old(xs)[i]
    ensures list_view(xs) == (if do_push { old(list_view(xs)).push(v) } else { old(list_view(xs)) })
{
    if do_push { xs.push(v) }
}
"#;
    let rep_ok = check_with_std("branch_merge_ok", ok_src);
    assert!(
        rep_ok.ok,
        "branch-merged List.push / list_view obligations must pass, got: {:?}",
        rep_ok.diagnostics
    );

    // Negative 1: wrong pushed value in `else` branch MUST fail closed (`V1004`).
    let bad_val = r#"
pub fn both_bad(inout xs List[Int], v Int, flag Bool)
    ensures xs.len() == old(xs.len()) + 1
    ensures forall j in 0..old(xs.len()): xs[j] == old(xs)[j]
    ensures xs[old(xs.len())] == (if flag { v } else { 3 })
{
    if flag { xs.push(v) } else { xs.push(4) }
}
"#;
    let rep_bad = check_with_std("branch_merge_bad_val", bad_val);
    assert!(
        !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "V1004"),
        "wrong branch push value MUST fail with V1004, got: {:?}",
        rep_bad.diagnostics
    );

    // Negative 2: mutated `xs` MUST NOT retain stale `list_view(xs) == old(list_view(xs))`.
    let bad_stale_view = r#"
import std.proof.{list_view}

pub fn stale_view_bad(inout xs List[Int], b Bool)
    ensures list_view(xs) == old(list_view(xs))
{
    if b { xs.push(1) } else { xs.push(2) }
}
"#;
    let rep_stale = check_with_std("branch_merge_stale_view", bad_stale_view);
    assert!(
        !rep_stale.ok
            && rep_stale
                .diagnostics
                .iter()
                .any(|d| d.code == "V1004" || d.code == "V1005"),
        "stale list_view equality after branch push MUST fail closed (V1004/V1005), got: {:?}",
        rep_stale.diagnostics
    );
}
