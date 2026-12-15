//! End-to-end Perceus RC `live=0` & 3-way parity regression suite for `DEF-149` and `DEF-150`.
//!
//! Exercises all Kova Perceus RC edge cases uncovered while bringing Carve (`17/17`),
//! `std/encoding/json`, `std/crypto`, and `packages/taut-kernel` to `live=0` under
//! `TAUT_CHECK_LEAKS=1` (at both `-O0` and `-O2`), plus `DEF-150` user-defined enum
//! variants colliding with `Option.Some` / `Result.Ok` / `Result.Err` across Kova, LLVM AOT,
//! and Cranelift JIT.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_def149_150_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def149_kova_perceus_live_zero_regression_matrix() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping def149_kova_perceus_live_zero_regression_matrix: kova not available");
        return;
    }

    let dir = temp_dir("def149_matrix");
    let src_path = dir.join("def149_matrix_test.taut");
    let src = r#"
import std.collections
import std.ffi

record Item {
    name Text
    val Int
}

record Holder {
    items List[Item]
}

// Two distinct record types sharing the exact same field name `stmts` (FieldStore reclaim alias test).
record StmtNode {
    kind Int
    stmts List[Int]
}

record AstUnit {
    stmts List[StmtNode]
}

@ffi.repr(Int32)
enum TokKind {
    IntLit = 0
    Plus = 1
    Eof = 2
}

record Tok {
    kind TokKind
    text Text
}

// 1. mut_ptr_of(scratch) UAF regression: `"k_" ++ i.to_s()` in loop + Map[Text, Item]
@test
fn test_def149_scratch_concat_and_map_rec() {
    var m collections.Map[Text, Item] = collections.Map.new()
    var i = 0
    while i < 8 {
        let k = "k_" ++ i.to_s()
        let v = Item { name = "v_" ++ i.to_s(), val = i * 10 }
        m.insert(k, v)
        i += 1
    }
    var sum = 0
    var j = 0
    while j < 8 {
        let k = "k_" ++ j.to_s()
        match m.get(k) {
            Some(it) => {
                assert(it.name == "v_" ++ j.to_s())
                sum += it.val
            }
            None => { assert(false) }
        }
        j += 1
    }
    assert(sum == 280)
}

// 2. Map[Text, List[Item]] and Set[Text]
@test
fn test_def149_map_list_rec_and_set_text() {
    var ml collections.Map[Text, List[Item]] = collections.Map.new()
    var st collections.Set[Text] = collections.Set.new()
    var i = 0
    while i < 5 {
        let key = "grp_" ++ i.to_s()
        var bucket List[Item] = []
        bucket.push(Item { name = "a_" ++ i.to_s(), val = i })
        bucket.push(Item { name = "b_" ++ i.to_s(), val = i + 100 })
        ml.insert(key, bucket)
        st.insert(key)
        i += 1
    }
    // Overwrite an existing key to exercise old-value drop in Map[Text, List[Item]]
    var replacement List[Item] = []
    replacement.push(Item { name = "rep_0", val = 999 })
    ml.insert("grp_2", replacement)

    assert(st.contains("grp_0"))
    assert(st.contains("grp_4"))
    assert(st.remove("grp_1"))
    assert(!st.contains("grp_1"))
    match ml.get("grp_2") {
        Some(xs) => {
            assert(xs.len() == 1)
            assert(xs[0].val == 999)
        }
        None => { assert(false) }
    }
}

// 3. List[(Text, Int)] unified tuple Perceus RC
@test
fn test_def149_list_tuple_perceus_rc() {
    var pairs List[(Text, Int)] = []
    var i = 0
    while i < 6 {
        pairs.push((f"pair_{i}", i * 3))
        i += 1
    }
    let alias_pairs = pairs
    var total = 0
    var j = 0
    while j < pairs.len() {
        let (lbl, n) = pairs[j]
        assert(lbl == f"pair_{j}")
        total += n
        j += 1
    }
    discard pairs.pop()
    assert(pairs.len() == 5)
    assert(alias_pairs.len() == 6)
    assert(total == 45)
}

// 4. Loop-local `var xs List[Item] = []` (`exit_free_lists` vs `unique_local_lists`)
fn loop_local_lists_helper(rounds Int) Int {
    var acc = 0
    var r = 0
    while r < rounds {
        var xs List[Item] = []
        xs.push(Item { name = "tmp_" ++ r.to_s(), val = r + 1 })
        xs.push(Item { name = "tmp2_" ++ r.to_s(), val = r + 2 })
        acc += xs[0].val + xs[1].val
        if r == 99 {
            return acc
        }
        r += 1
    }
    acc
}

@test
fn test_def149_loop_local_list_rec_exit_free() {
    assert(loop_local_lists_helper(6) == 48)
}

// 5. Mixed fresh + borrowed BlockParam and f"{...}" borrowed COW params
fn pick_label(flag Bool, fallback Text, n Int) Text {
    let chosen = if flag {
        "fresh_" ++ n.to_s()
    } else {
        fallback
    }
    f"lbl={chosen}"
}

@test
fn test_def149_mixed_block_param_and_format_borrowed() {
    let fb = "borrowed_" ++ 7.to_s()
    let a = pick_label(true, fb, 3)
    let b = pick_label(false, fb, 4)
    assert(a == "lbl=fresh_3")
    assert(b == "lbl=borrowed_7")
    assert(fb == "borrowed_7")
}

// 6. FieldStore reclaim with colliding field name (`AstUnit.stmts` vs `StmtNode.stmts`)
fn subst_stmt(u AstUnit, sid Int) StmtNode {
    let s = u.stmts[sid]
    var ns = s
    var nstmts List[Int] = []
    var i = 0
    while i < s.stmts.len() {
        nstmts.push(s.stmts[i] + 10)
        i += 1
    }
    ns.stmts = nstmts
    ns
}

@test
fn test_def149_field_store_reclaim_distinct_record_same_field_name() {
    var stmts List[StmtNode] = []
    stmts.push(StmtNode { kind = 1, stmts = [1, 2, 3] })
    stmts.push(StmtNode { kind = 2, stmts = [4, 5] })
    let u = AstUnit { stmts = stmts }
    let r0 = subst_stmt(u, 0)
    let r1 = subst_stmt(u, 1)
    assert(r0.stmts.len() == 3 && r0.stmts[0] == 11 && r0.stmts[2] == 13)
    assert(r1.stmts.len() == 2 && r1.stmts[0] == 14 && r1.stmts[1] == 15)
    assert(u.stmts[0].stmts[0] == 1)
}

// 7. eval_pp_if_expr pattern: owned-param sub-extract + borrowed-param live-out + slice + parse_float
fn e_tok(toks List[Tok], pos Int) Tok {
    if pos >= 0 && pos < toks.len() {
        toks[pos]
    } else {
        Tok { kind = TokKind.Eof, text = "" }
    }
}

fn tokenize_sum_expr(src Text) List[Tok] {
    var out List[Tok] = []
    var i = 0
    let n = src.len()
    while i < n {
        let ch = src.byte_at(i)
        if ch == 32 {
            i += 1
        } else if ch == 43 {
            out.push(Tok { kind = TokKind.Plus, text = "+" })
            i += 1
        } else {
            let st = i
            while i < n && src.byte_at(i) >= 48 && src.byte_at(i) <= 57 {
                i += 1
            }
            out.push(Tok { kind = TokKind.IntLit, text = src[st..i] })
        }
    }
    out
}

fn eval_sum_rec(toks List[Tok], inout pos Int) Int {
    let t = e_tok(toks, pos)
    if t.kind == TokKind.Eof {
        return 0
    }
    pos += 1
    let lhs = match Int.parse(t.text) {
        Ok(v) => v
        Err(_) => 0
    }
    let next = e_tok(toks, pos)
    if next.kind == TokKind.Plus {
        pos += 1
        return lhs + eval_sum_rec(toks, pos)
    }
    lhs
}

@test
fn test_def149_pp_expr_pattern_and_parse_float() {
    let toks = tokenize_sum_expr("12 + 34 + 56")
    var pos = 0
    let res = eval_sum_rec(toks, pos)
    assert(res == 102)
    let ftxt = "3." ++ 14.to_s()
    let fv = match Float.parse(ftxt) {
        Ok(x) => x
        Err(_) => 0.0
    }
    assert(fv > 3.1 && fv < 3.2)
}

// 8. Shared-parent move-out StoreIndex and shared-record List[Item].push()
fn bump_first(inout h Holder, delta Int) {
    h.items[0].val = h.items[0].val + delta
}

@test
fn test_def149_shared_parent_rmw_and_push() {
    var h = Holder { items = [Item { name = "first_" ++ 0.to_s(), val = 10 }] }
    let snap = h
    h.items.push(Item { name = "second_" ++ 1.to_s(), val = 20 })
    bump_first(h, 5)
    assert(snap.items.len() == 1)
    assert(snap.items[0].val == 10)
    assert(snap.items[0].name == "first_0")
    assert(h.items.len() == 2)
    assert(h.items[0].val == 15)
    assert(h.items[1].val == 20)
}

// 9. Shared List[Rec] & Map[Text, Rec] discard pop / remove (`kova_taut_list_pop_rec_discard` slow_shared)
@test
fn test_def149_shared_list_pop_rec_discard_and_map_remove() {
    var xs List[Item] = []
    var i = 0
    while i < 6 {
        xs.push(Item { name = "el_" ++ i.to_s(), val = i })
        i += 1
    }
    let xs_snap = xs
    discard xs.pop()
    discard xs.pop()
    assert(xs.len() == 4)
    assert(xs_snap.len() == 6)
    assert(xs_snap[5].name == "el_5")

    var m collections.Map[Text, Item] = collections.Map.new()
    var j = 0
    while j < 6 {
        m.insert("m_" ++ j.to_s(), Item { name = "mv_" ++ j.to_s(), val = j * 2 })
        j += 1
    }
    let m_snap = m
    var k = 0
    while k < 4 {
        discard m.remove("m_" ++ k.to_s())
        k += 1
    }
    assert(m.len() == 2)
    assert(m_snap.len() == 6)
    match m_snap.get("m_0") {
        Some(v) => { assert(v.name == "mv_0") }
        None => { assert(false) }
    }
}

// 10. Borrowed param aliasing disjoint `inout` field + `discard` inout writeback + `list_slice` on List[Item]
record Cursor {
    src Text
    pos Int
}

fn advance_ws(s Text, n Int, inout pos Int) {
    while pos < n && s.byte_at(pos) == 32 {
        pos += 1
    }
}

fn read_word(s Text, inout pos Int) Text {
    let st = pos
    while pos < s.len() && s.byte_at(pos) != 32 {
        pos += 1
    }
    s[st..pos]
}

impl Cursor {
    fn skip_ws(inout self) {
        advance_ws(self.src, self.src.len(), self.pos)
    }

    fn skip_word(inout self) {
        self.skip_ws()
        discard read_word(self.src, self.pos)
    }
}

@test
fn test_def149_borrowed_inout_alias_discard_and_list_slice() {
    var c = Cursor { src = "  alpha   beta" ++ "!", pos = 0 }
    c.skip_word()
    c.skip_ws()
    let second = read_word(c.src, c.pos)
    assert(second == "beta!")

    var xs List[Item] = []
    xs.push(Item { name = "s_" ++ 0.to_s(), val = 10 })
    xs.push(Item { name = "s_" ++ 1.to_s(), val = 20 })
    xs.push(Item { name = "s_" ++ 2.to_s(), val = 30 })
    let sub = xs[1..3]
    assert(sub.len() == 2 && sub[0].name == "s_1" && sub[1].val == 30)

    // Also exercise List.filled(n, rec) with both fresh and borrowed record elements (KIR ptr->i64 coercion + RC bump)
    let proto = Item { name = "fill_" ++ 7.to_s(), val = 77 }
    let filled_a = List.filled(4, proto)
    let filled_b = List.filled(3, Item { name = "fresh_fill_" ++ 2.to_s(), val = 22 })
    assert(filled_a.len() == 4 && filled_a[3].name == "fill_7" && proto.val == 77)
    assert(filled_b.len() == 3 && filled_b[2].name == "fresh_fill_2")
}

// 11. Nested match BlockParam join merging fresh + borrowed Text across inner/outer joins
fn nested_join_label(a Int, b Int, fallback Text) Text {
    let res = match a {
        0 => fallback
        1 => match b {
            0 => "inner_fresh_" ++ a.to_s()
            _ => fallback
        }
        _ => "outer_fresh_" ++ b.to_s()
    }
    f"[{res}]"
}

@test
fn test_def149_nested_match_block_param_join() {
    let fb = "fb_" ++ 9.to_s()
    assert(nested_join_label(0, 0, fb) == "[fb_9]")
    assert(nested_join_label(1, 0, fb) == "[inner_fresh_1]")
    assert(nested_join_label(1, 2, fb) == "[fb_9]")
    assert(nested_join_label(2, 5, fb) == "[outer_fresh_5]")
}

// 12. Opaque TautObj sync handle (`Mutex`) RC reclamation (`live=0`)
@test
fn test_def149_sync_mutex_handle_live_zero() {
    let mtx = Mutex.new(10)
    assert(mtx.get() == 10)
    mtx.set(42)
    assert(mtx.get() == 42)
}

// 13. Sibling borrowed extract live across last-use move (`do_work(argv[2], argv[3], slice_argv(argv, 4))`)
pure fn slice_tail_strs(xs List[Text], start Int) List[Text] {
    var out List[Text] = []
    var i = start
    while i < len(xs) {
        out.push(xs[i])
        i += 1
    }
    out
}

fn check_args_after_allocs(a Text, b Text, tail List[Text]) Int {
    var trash List[Text] = []
    var i = 0
    while i < 64 {
        trash.push("junk_" ++ i.to_s())
        i += 1
    }
    assert(a == "target_aarch64")
    assert(b == "out_obj.o")
    assert(len(tail) == 1 && tail[0] == "-O2")
    len(trash)
}

@test
fn test_def149_sibling_borrow_last_use_move_no_uaf() {
    var argv List[Text] = []
    argv.push("kova_" ++ 0.to_s())
    argv.push("compile")
    argv.push("target_" ++ "aarch" ++ 64.to_s())
    argv.push("out_" ++ "obj.o")
    argv.push("-O" ++ 2.to_s())
    let cmd = argv[1]
    let n = match cmd {
        "compile" if len(argv) >= 4 => check_args_after_allocs(argv[2], argv[3], slice_tail_strs(argv, 4))
        _ => -1
    }
    assert(n == 64)
}

// 14. Flat-POD last-use `dead_move_zero_sites` StoreIndex / AllocList (zero double-free with RecRcPlan)
record FlatPod4 {
    op Int32
    dst Int32
    src0 Int32
    src1 Int32
    aux0 Int32
    aux1 Int32
}

pure fn make_flat_pod4(op Int, dst Int, s0 Int, s1 Int, a0 Int, a1 Int) FlatPod4 {
    FlatPod4 {
        op = op as Int32,
        dst = dst as Int32,
        src0 = s0 as Int32,
        src1 = s1 as Int32,
        aux0 = a0 as Int32,
        aux1 = a1 as Int32,
    }
}

@test
fn test_def149_flat_pod_store_index_dead_move_no_double_free() {
    let p0 = make_flat_pod4(1, 2, 3, 4, 5, 6)
    let p1 = make_flat_pod4(7, 8, 9, 10, 11, 12)
    var insts List[FlatPod4] = [p0, p1]
    var i = 0
    while i < 8 {
        let tagged = make_flat_pod4(100 + i, i, i + 1, i + 2, i + 3, i + 4)
        insts[i % 2] = tagged
        i += 1
    }
    assert((insts[0].op as Int) == 106 && (insts[1].op as Int) == 107)
}

// 15. Channel.send / Channel.recv of heap enum Result[List[Item], Text] (`chan_send` owning sink)
@test
fn test_def149_channel_send_recv_result_list_rec_live_zero() {
    let ch Channel[Result[List[Item], Text]] = chan_bounded[Result[List[Item], Text]](2)
    var xs List[Item] = []
    xs.push(Item { name = "ch_" ++ 1.to_s(), val = 11 })
    xs.push(Item { name = "ch_" ++ 2.to_s(), val = 22 })
    let ok_res Result[List[Item], Text] = Ok(xs)
    let err_res Result[List[Item], Text] = Err("err_" ++ 9.to_s())
    assert(ch.send(ok_res))
    assert(ch.send(err_res))
    match ch.recv() {
        Some(Ok(got)) => {
            assert(len(got) == 2 && got[0].name == "ch_1" && got[1].val == 22)
        }
        _ => { assert(false) }
    }
    match ch.recv() {
        Some(Err(msg)) => {
            assert(msg == "err_9")
        }
        _ => { assert(false) }
    }
    ch.close()
}
"#;
    fs::write(&src_path, src).expect("write DEF-149 matrix source");

    let root = repo_root();
    let std_dir = root.join("std");

    for opt in ["O0", "O2"] {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .env("TAUT_KOVA_OPT", opt)
            .env("TAUT_KOVA_JOBS", "2")
            .args(["test", "--backend", "kova", src_path.to_str().unwrap()])
            .output()
            .expect("run taut test --backend kova");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-149 Kova matrix ({opt}) failed:\nstdout={stdout}\nstderr={stderr}"
        );
        assert!(
            stdout.contains("test result: ok. 15 passed; 0 failed"),
            "DEF-149 Kova matrix ({opt}) expected 15 passed:\nstdout={stdout}\nstderr={stderr}"
        );
        assert!(
            !stdout.contains("LEAK") && !stderr.contains("LEAK"),
            "DEF-149 Kova matrix ({opt}) reported leaks:\nstdout={stdout}\nstderr={stderr}"
        );
        // Every individual test line must report `live=0`
        let live0_count = stdout.matches("live=0").count();
        assert!(
            live0_count >= 15,
            "DEF-149 Kova matrix ({opt}) expected >=15 `live=0` lines, got {live0_count}:\nstdout={stdout}\nstderr={stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def149_kova_box_dyn_fresh_and_borrowed_rec_no_uaf() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping def149_kova_box_dyn_fresh_and_borrowed_rec_no_uaf: kova not available");
        return;
    }

    let dir = temp_dir("def149_box_dyn");
    let src_path = dir.join("def149_box_dyn_test.taut");
    let src = r#"
trait Named {
    fn label(self) Text
}

record BoxedRec {
    tag Text
    n Int
}

impl Named for BoxedRec {
    fn label(self) Text {
        f"{self.tag}:{self.n}"
    }
}

pub fn main() Int {
    // Exercises both `__kova_box_dyn` owning-sink RC handling (fresh + borrowed record)
    // and `Text`-returning `dyn Named` dispatch fallback `ConstInt(0)` -> `ptr<as0>` coercion.
    var d1 dyn Named = BoxedRec { tag = "fresh_" ++ 1.to_s(), n = 7 }
    let kept = BoxedRec { tag = "kept_" ++ 2.to_s(), n = 9 }
    var d2 dyn Named = kept
    assert(d1.label() == "fresh_1:7")
    assert(d2.label() == "kept_2:9")
    assert(kept.tag == "kept_2")
    print(f"dyn_ok={d1.label()}|{d2.label()}")
    0
}
"#;
    fs::write(&src_path, src).expect("write DEF-149 box_dyn source");

    let root = repo_root();
    let std_dir = root.join("std");
    for opt in ["O0", "O2"] {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_KOVA_OPT", opt)
            .env("TAUT_KOVA_JOBS", "2")
            .args(["run", "--backend", "kova", src_path.to_str().unwrap()])
            .output()
            .expect("run box_dyn on Kova");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("dyn_ok=fresh_1:7|kept_2:9"),
            "DEF-149 box_dyn ({opt}) failed:\nstdout={stdout}\nstderr={stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def150_user_enum_some_ok_err_three_way_parity() {
    let dir = temp_dir("def150_enum_names");
    let src_path = dir.join("def150_enum_test.taut");
    let src = r#"
enum MaybeText {
    None
    Some(Text)
}

enum MyOutcome {
    Ok(Int)
    Err(Text)
}

fn measure_maybe(m MaybeText) Int {
    match m {
        MaybeText.Some(s) => s.len()
        MaybeText.None => -1
    }
}

fn score_outcome(o MyOutcome) Int {
    match o {
        MyOutcome.Ok(v) => v * 2
        MyOutcome.Err(msg) => 0 - msg.len()
    }
}

@test
fn test_def150_user_some_ok_err_variants() {
    let a = MaybeText.Some("hello_" ++ 42.to_s())
    let b = MaybeText.None
    let c = MyOutcome.Ok(21)
    let d = MyOutcome.Err("bad_" ++ 9.to_s())
    assert(measure_maybe(a) == 8)
    assert(measure_maybe(b) == -1)
    assert(score_outcome(c) == 42)
    assert(score_outcome(d) == -5)
}
"#;
    fs::write(&src_path, src).expect("write DEF-150 source");

    let root = repo_root();
    let std_dir = root.join("std");

    // 1. LLVM AOT
    let aot = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env("TAUT_CHECK_LEAKS", "1")
        .args(["test", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run DEF-150 on LLVM AOT");
    let aot_out = String::from_utf8_lossy(&aot.stdout);
    let aot_err = String::from_utf8_lossy(&aot.stderr);
    assert!(
        aot.status.success()
            && aot_out.contains("test result: ok. 1 passed; 0 failed")
            && aot_out.contains("live=0"),
        "DEF-150 LLVM AOT failed:\nstdout={aot_out}\nstderr={aot_err}"
    );

    // 2. Cranelift JIT (if built with default `jit` feature)
    #[cfg(feature = "jit")]
    {
        let jit = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .args(["test", "--backend", "jit", src_path.to_str().unwrap()])
            .output()
            .expect("run DEF-150 on Cranelift JIT");
        let jit_out = String::from_utf8_lossy(&jit.stdout);
        let jit_err = String::from_utf8_lossy(&jit.stderr);
        assert!(
            jit.status.success() && jit_out.contains("test result: ok. 1 passed; 0 failed"),
            "DEF-150 Cranelift JIT failed:\nstdout={jit_out}\nstderr={jit_err}"
        );
    }

    // 3. Kova native AOT (O0 + O2, live=0)
    if taut_kova::is_kova_available() {
        for opt in ["O0", "O2"] {
            let kova = Command::new(taut_bin())
                .current_dir(&root)
                .env("TAUT_STD_DIR", &std_dir)
                .env("TAUT_NO_CACHE", "1")
                .env("TAUT_CHECK_LEAKS", "1")
                .env("TAUT_KOVA_OPT", opt)
                .env("TAUT_KOVA_JOBS", "2")
                .args(["test", "--backend", "kova", src_path.to_str().unwrap()])
                .output()
                .expect("run DEF-150 on Kova");
            let kova_out = String::from_utf8_lossy(&kova.stdout);
            let kova_err = String::from_utf8_lossy(&kova.stderr);
            assert!(
                kova.status.success()
                    && kova_out.contains("test result: ok. 1 passed; 0 failed")
                    && kova_out.contains("live=0"),
                "DEF-150 Kova ({opt}) failed:\nstdout={kova_out}\nstderr={kova_err}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
