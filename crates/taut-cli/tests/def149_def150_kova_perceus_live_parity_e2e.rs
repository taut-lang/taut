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
        op = op.as!(Int32),
        dst = dst.as!(Int32),
        src0 = s0.as!(Int32),
        src1 = s1.as!(Int32),
        aux0 = a0.as!(Int32),
        aux1 = a1.as!(Int32),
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
    assert((insts[0].op.as!(Int)) == 106 && (insts[1].op.as!(Int)) == 107)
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

// 16. Codex R1 #1 (P0): Enum payload UAF across `?` (both Bytes and HeapRecord across second `?`)
fn r1_read_bytes(ok Bool) Result[Bytes, Text] {
    if !ok {
        return Err("read_fail_" ++ 1.to_s())
    }
    var b = Bytes.new(8)
    b.push(41.as(UInt8))
    b.push(42.as(UInt8))
    b.push(43.as(UInt8))
    Ok(b)
}

fn r1_read_item(ok Bool) Result[Item, Text] {
    if !ok {
        return Err("item_fail_" ++ 2.to_s())
    }
    Ok(Item { name = "ok_item_" ++ 7.to_s(), val = 77 })
}

fn r1_other_fallible(ok Bool) Result[Int, Text] {
    if !ok {
        return Err("other_fail_" ++ 3.to_s())
    }
    Ok(100)
}

fn r1_try_pipeline(ok1 Bool, ok2 Bool) Result[Int, Text] {
    let buf = r1_read_bytes(ok1)?
    let it = r1_read_item(ok1)?
    let extra = r1_other_fallible(ok2)?
    // Heap allocation noise catches premature free of `buf` or `it`!
    var noise List[Bytes] = []
    var i = 0
    while i < 32 {
        var nb = Bytes.new(16)
        nb.push(99.as(UInt8))
        nb.push(88.as(UInt8))
        noise.push(nb)
        i += 1
    }
    assert(buf.len() == 3)
    assert((buf.get(0).as!(Int)) == 41 && (buf.get(2).as!(Int)) == 43)
    assert(it.name == "ok_item_7" && it.val == 77)
    Ok((buf.get(1).as!(Int)) + it.val + extra + noise.len())
}

@test
fn test_codex_r1_1_enum_payload_across_try_no_uaf() {
    match r1_try_pipeline(true, true) {
        Ok(v) => { assert(v == 42 + 77 + 100 + 32) }
        Err(_) => { assert(false) }
    }
    match r1_try_pipeline(true, false) {
        Ok(_) => { assert(false) }
        Err(msg) => { assert(msg == "other_fail_3") }
    }
    match r1_try_pipeline(false, true) {
        Ok(_) => { assert(false) }
        Err(msg) => { assert(msg == "read_fail_1") }
    }
}

// 17. Codex R1 #2 (P0): Borrowed raw data pointers keep owning record/buffer alive
record BufHolder {
    buf Bytes
    tag Text
}

fn r1_make_buf_holder(seed Int) BufHolder {
    var b = Bytes.new(8)
    b.push((seed + 1).as!(UInt8))
    b.push((seed + 2).as!(UInt8))
    b.push((seed + 3).as!(UInt8))
    b.push((seed + 4).as!(UInt8))
    BufHolder { buf = b, tag = "bh_" ++ seed.to_s() }
}

fn r1_read_ptr_after_noise(p Ptr[UInt8]) Int {
    var noise List[Bytes] = []
    var i = 0
    while i < 32 {
        var nb = Bytes.new(16)
        nb.push(0xAA.as(UInt8))
        nb.push(0xBB.as(UInt8))
        noise.push(nb)
        i += 1
    }
    let b0 = unsafe { p.read().as!(Int) }
    let b1 = unsafe { p.add(1).read().as!(Int) }
    b0 + b1 + noise.len() - noise.len()
}

fn r1_consume_bytes(b Bytes) Int {
    var owned = b
    owned.push(77.as(UInt8))
    owned.len()
}

fn r1_use_ptr_and_len(p Ptr[UInt8], n Int) Int {
    let s = r1_read_ptr_after_noise(p)
    s + n
}

fn r1_make_fresh_bytes(seed Int) Bytes {
    var b = Bytes.new(8)
    b.push((seed + 1).as!(UInt8))
    b.push((seed + 2).as!(UInt8))
    b.push((seed + 3).as!(UInt8))
    b
}

@test
fn test_codex_r1_2_borrowed_raw_ptr_parent_liveness() {
    // 1. Direct temporary record -> field -> as_ptr()
    let s1 = r1_read_ptr_after_noise(r1_make_buf_holder(40).buf.as_ptr())
    assert(s1 == 41 + 42)
    // 1b. Direct fresh Bytes temporary -> as_ptr() (COW parent kept alive through call!)
    let s1b = r1_read_ptr_after_noise(r1_make_fresh_bytes(50).as_ptr())
    assert(s1b == 51 + 52)
    // 2. Pointer arithmetic (`wrapping_add` / integer cast) preserving parent provenance
    let p_arith = unsafe { ((r1_make_buf_holder(10).buf.as_ptr().as!(Int)) + 2).as(Ptr[UInt8]) }
    let b2 = unsafe { p_arith.read().as!(Int) }
    assert(b2 == 13)
    // 3. Evaluating `b.as_ptr()` before a later argument consumes `b`
    var b = Bytes.new(4)
    b.push(20.as(UInt8))
    b.push(30.as(UInt8))
    let s3 = r1_use_ptr_and_len(b.as_ptr(), r1_consume_bytes(b))
    assert(s3 == 20 + 30 + 3)
}

// 18. Codex R1 #3 (P0): Boxed-record `list.clear()` 1-arg ABI & shared/unique element drop
@test
fn test_codex_r1_3_list_rec_clear_unique_and_shared() {
    var xs List[Item] = []
    var i = 0
    while i < 6 {
        xs.push(Item { name = "clr_" ++ i.to_s(), val = i })
        i += 1
    }
    xs.clear()
    assert(xs.len() == 0)
    xs.push(Item { name = "after_clr_" ++ 1.to_s(), val = 11 })
    xs.push(Item { name = "after_clr_" ++ 2.to_s(), val = 22 })
    let snap = xs
    xs.clear()
    assert(xs.len() == 0)
    assert(snap.len() == 2 && snap[0].name == "after_clr_1" && snap[1].val == 22)
}

// 19. Codex R1 #4 (P0): `List.filled(n, inner)` where `inner: List[Item]` (no double-free!)
fn r1_make_items(seed Int) List[Item] {
    var out List[Item] = []
    out.push(Item { name = "fi_" ++ seed.to_s(), val = seed })
    out.push(Item { name = "fj_" ++ (seed + 1).to_s(), val = seed + 1 })
    out
}

@test
fn test_codex_r1_4_list_filled_nested_list_rec() {
    let inner = r1_make_items(10)
    let nested_b = List.filled(3, inner)
    assert(nested_b.len() == 3)
    assert(nested_b[0][0].name == "fi_10" && nested_b[2][1].val == 11)
    assert(inner.len() == 2 && inner[1].name == "fj_11")
    let nested_f = List.filled(3, r1_make_items(20))
    assert(nested_f.len() == 3 && nested_f[1][0].name == "fi_20")
}

// 20. Codex R1 #6 (P1): Failed `try_send` / closed `send` + undrained Channel[T] teardown
record ChanHolder {
    ch Channel[Item]
}

@test
fn test_codex_r1_6_channel_send_fail_and_undrained_teardown() {
    // A. Failed try_send on full bounded channels (Text, Item, List[Item])
    let c_txt Channel[Text] = chan_bounded[Text](1)
    assert(c_txt.try_send("kept_txt_" ++ 1.to_s()))
    assert(!c_txt.try_send("dropped_txt_" ++ 2.to_s()))
    let c_it Channel[Item] = chan_bounded[Item](1)
    assert(c_it.try_send(Item { name = "kept_it_" ++ 1.to_s(), val = 1 }))
    assert(!c_it.try_send(Item { name = "dropped_it_" ++ 2.to_s(), val = 2 }))
    let c_list Channel[List[Item]] = chan_bounded[List[Item]](1)
    assert(c_list.try_send(r1_make_items(30)))
    assert(!c_list.try_send(r1_make_items(40)))
    // B. Failed send on closed channel
    c_it.close()
    assert(!c_it.send(Item { name = "closed_it_" ++ 3.to_s(), val = 3 }))
    // C. Undrained channel teardown (all 3 channels above STILL hold 1 unread heap item!)
    //    Plus undrained Channel[Result[List[Item], Text]] & record-hosted Channel[Item]
    let c_res Channel[Result[List[Item], Text]] = chan_bounded[Result[List[Item], Text]](2)
    let ok_msg Result[List[Item], Text] = Ok(r1_make_items(50))
    let err_msg Result[List[Item], Text] = Err("unread_err_" ++ 5.to_s())
    assert(c_res.send(ok_msg))
    assert(c_res.send(err_msg))
    let ch_in_rec = chan_bounded[Item](2)
    assert(ch_in_rec.send(Item { name = "rec_ch_" ++ 6.to_s(), val = 6 }))
    let holder = ChanHolder { ch = ch_in_rec }
    assert(holder.ch.try_send(Item { name = "rec_ch_" ++ 7.to_s(), val = 7 }))
}

// 21. Codex R1 #7 (P1): Fresh COW temporary surviving an if/else join and dying on `?`
record JoinRec {
    name Text
    tag Int
    n Int
}

fn r1_build_join_rec(cond Bool, ok Bool) Result[JoinRec, Text] {
    let r = JoinRec {
        name = "join_" ++ 99.to_s(),
        tag = if cond { 10 } else { 20 },
        n = r1_other_fallible(ok)?,
    }
    Ok(r)
}

@test
fn test_codex_r1_7_fresh_cow_across_cf_join_and_try() {
    match r1_build_join_rec(true, true) {
        Ok(r) => { assert(r.name == "join_99" && r.tag == 10 && r.n == 100) }
        Err(_) => { assert(false) }
    }
    match r1_build_join_rec(false, true) {
        Ok(r) => { assert(r.name == "join_99" && r.tag == 20 && r.n == 100) }
        Err(_) => { assert(false) }
    }
    match r1_build_join_rec(true, false) {
        Ok(_) => { assert(false) }
        Err(msg) => { assert(msg == "other_fail_3") }
    }
    match r1_build_join_rec(false, false) {
        Ok(_) => { assert(false) }
        Err(msg) => { assert(msg == "other_fail_3") }
    }
}

// 22. Codex R1 #8 (P1): Pointer-valued indexing on fresh list temporary in a loop
fn r1_make_text_list(seed Int) List[Text] {
    var xs List[Text] = []
    xs.push("row_" ++ seed.to_s())
    xs.push("alt_" ++ seed.to_s())
    xs
}

fn r1_pick_first_text(seed Int) Text {
    r1_make_text_list(seed)[0]
}

@test
fn test_codex_r1_8_fresh_list_index_ptr_loop() {
    var total_len = 0
    var i = 0
    while i < 12 {
        total_len += r1_make_text_list(i)[0].len()
        let copied = r1_make_text_list(i)[1]
        assert(copied == "alt_" ++ i.to_s())
        let returned = r1_pick_first_text(i)
        assert(returned == "row_" ++ i.to_s())
        let it_name = r1_make_items(i)[0].name
        assert(it_name == "fi_" ++ i.to_s())
        i += 1
    }
    assert(total_len > 0)
}

// 23. Codex R1 #9 (P1): Aliased `List[Item]` locals (return alias & self-overwrite)
fn r1_ret_aliased_list_rec() List[Item] {
    let a = r1_make_items(60)
    let b = a
    b
}

@test
fn test_codex_r1_9_aliased_list_rec_return_and_overwrite() {
    let ret = r1_ret_aliased_list_rec()
    assert(ret.len() == 2 && ret[0].name == "fi_60")
    var a = r1_make_items(70)
    let b = a
    a = b
    assert(a.len() == 2 && a[0].name == "fi_70")
    assert(b.len() == 2 && b[1].val == 71)
}

// 24. Codex R1 #10 (P1): Discarded fresh `chan_bounded` and `Weak.new` opaque handles
@test
fn test_codex_r1_10_discarded_chan_bounded_and_weak_new() {
    discard chan_bounded[Int](4)
    let target = "weak_target_" ++ 8.to_s()
    discard Weak.new(target)
    discard Weak.new("ephemeral_" ++ 9.to_s())
    assert(target == "weak_target_8")
}

// 25. Nested enum match (`Ok(InnerVal.Num(n))`) + `Result[(Text, Text), Text]` tuple payload drop
enum InnerVal {
    Empty
    Num(Int)
    Str(Text)
}

fn r1_make_nested_enum(kind Int) Result[InnerVal, Text] {
    if kind == 0 {
        Ok(InnerVal.Num(9223372036854775807))
    } else if kind == 1 {
        Ok(InnerVal.Str("nested_" ++ kind.to_s()))
    } else {
        Err("nested_err_" ++ kind.to_s())
    }
}

fn r1_make_res_tuple(ok Bool) Result[(Text, Text), Text] {
    if ok {
        Ok(("tup_a_" ++ 1.to_s(), "tup_b_" ++ 2.to_s()))
    } else {
        Err("tup_err_" ++ 3.to_s())
    }
}

@test
fn test_codex_r1_nested_enum_and_result_tuple_live_zero() {
    assert match r1_make_nested_enum(0) {
        Ok(InnerVal.Num(n)) => n == 9223372036854775807
        _ => false
    }
    assert match r1_make_nested_enum(1) {
        Ok(InnerVal.Str(s)) => s == "nested_1"
        _ => false
    }
    assert match r1_make_nested_enum(2) {
        Err(e) => e == "nested_err_2"
        _ => false
    }
    match r1_make_res_tuple(true) {
        Ok((a, b)) => {
            assert a == "tup_a_1" && b == "tup_b_2"
        }
        Err(_) => { assert false }
    }
    match r1_make_res_tuple(false) {
        Ok(_) => { assert false }
        Err(e) => { assert e == "tup_err_3" }
    }
}

// 26. Codex R2 #1 (P0): Slicing & popping `List[Channel[Text]]` and `List[List[Channel[Text]]]`
@test
fn test_codex_r2_1_slice_list_of_channels_live_zero() {
    let c0 Channel[Text] = chan_bounded[Text](4)
    let c1 Channel[Text] = chan_bounded[Text](4)
    let c2 Channel[Text] = chan_bounded[Text](4)
    assert c0.try_send("ch0_msg_" ++ 1.to_s())
    assert c1.try_send("ch1_msg_" ++ 2.to_s())
    assert c2.try_send("ch2_msg_" ++ 3.to_s())
    let chans List[Channel[Text]] = [c0, c1, c2]
    let sliced = chans[0..2]
    assert sliced.len() == 2
    assert match sliced[0].recv() {
        Some(msg) => msg == "ch0_msg_1"
        None => false
    }
    // Leave unread message in c1 & c2 across BOTH `chans` and `sliced` drops!
    let nested List[List[Channel[Text]]] = [chans, sliced]
    let nested_slice = nested[0..1]
    assert nested_slice.len() == 1 && nested_slice[0].len() == 3
    var popped = chans[0..3]
    discard popped.pop()
    assert popped.len() == 2
}

// 27. Codex R2 #2B (P1): Branch-local fresh `List[Text]` `LoadIndex` crossing all-borrowed join
fn r2_branch_local_list_index_join(take_fresh Bool, seed Int, fallback Text) Text {
    let picked = if take_fresh {
        r1_make_text_list(seed)[0]
    } else {
        fallback
    }
    picked
}

@test
fn test_codex_r2_2b_branch_local_load_index_all_borrowed_join() {
    let fb = "fallback_" ++ 9.to_s()
    var i = 0
    while i < 8 {
        let a = r2_branch_local_list_index_join(true, i, fb)
        assert a == "row_" ++ i.to_s()
        let b = r2_branch_local_list_index_join(false, i, fb)
        assert b == "fallback_9"
        i += 1
    }
}

// 28. Codex R2 #5 (P1): Wrapper returning `List.filled(n, record)` must NOT stack-promote record!
fn r2_wrap_list_filled_item(n Int, it Item) List[Item] {
    List.filled(n, it)
}

fn r2_build_filled_items_via_wrapper(seed Int) List[Item] {
    let local_item = Item { name = "wrapped_" ++ seed.to_s(), val = seed * 3 }
    r2_wrap_list_filled_item(3, local_item)
}

fn r2_wrap_list_filled_text(n Int, s Text) List[Text] {
    List.filled(n, s)
}

@test
fn test_codex_r2_5_list_filled_wrapper_no_stack_escape() {
    let xs = r2_build_filled_items_via_wrapper(14)
    assert xs.len() == 3
    assert xs[0].name == "wrapped_14" && xs[0].val == 42
    assert xs[2].name == "wrapped_14" && xs[2].val == 42
    let ts = r2_wrap_list_filled_text(3, "txt_" ++ 7.to_s())
    assert ts.len() == 3 && ts[1] == "txt_7"
    let empty_xs = r2_wrap_list_filled_item(0, Item { name = "zero_" ++ 1.to_s(), val = 0 })
    assert empty_xs.len() == 0
}

// 29. Codex R2 #6 (P1): Raw-pointer wrapper functions must NOT be marked non-escaping RO!
fn r2_wrap_bytes_ptr(b Bytes) Ptr[UInt8] {
    b.as_ptr()
}

fn r2_wrap_bytes_ptr_nested(b Bytes) Ptr[UInt8] {
    r2_wrap_bytes_ptr(b)
}

fn r2_wrap_bytes_addr_int(b Bytes) Int {
    b.as_ptr().as!(Int)
}

fn r2_wrap_holder_ptr(h BufHolder) Ptr[UInt8] {
    h.buf.as_ptr()
}

fn r2_read_via_ptr_wrapper_fresh(seed Int) Int {
    let p = r2_wrap_bytes_ptr_nested(r1_make_fresh_bytes(seed))
    unsafe { p.read().as!(Int) }
}

fn r2_read_via_addr_wrapper_fresh(seed Int) Int {
    let a = r2_wrap_bytes_addr_int(r1_make_fresh_bytes(seed))
    unsafe { (a.as(Ptr[UInt8])).read().as!(Int) }
}

fn r2_read_via_holder_wrapper_fresh(seed Int) Int {
    let p = r2_wrap_holder_ptr(r1_make_buf_holder(seed))
    unsafe { p.read().as!(Int) }
}

@test
fn test_codex_r2_6_raw_pointer_wrapper_no_uaf_live_zero() {
    var i = 0
    while i < 8 {
        assert r2_read_via_ptr_wrapper_fresh(40 + i) == 41 + i
        assert r2_read_via_addr_wrapper_fresh(50 + i) == 51 + i
        assert r2_read_via_holder_wrapper_fresh(60 + i) == 61 + i
        let b = r1_make_fresh_bytes(80 + i)
        let p = r2_wrap_bytes_ptr_nested(b)
        let consumed = r1_consume_bytes(b)
        let first = unsafe { p.read().as!(Int) }
        assert consumed == 4 && first == 81 + i
        i += 1
    }
}

// 30. Codex R2 #7 (P1): Boxed scalar-payload enums in `List.filled`, undrained `Channel`, & records
record R2OptHolder {
    opt Option[Int]
    res Result[Int, Int]
}

@test
fn test_codex_r2_7_boxed_scalar_payload_enums_live_zero() {
    let opts List[Option[Int]] = List.filled(3, Some(42))
    assert opts.len() == 3
    let nones List[Option[Int]] = List.filled(2, None)
    assert nones.len() == 2
    let ress List[Result[Int, Int]] = List.filled(3, Ok(99))
    assert ress.len() == 3
    let ch_opt Channel[Option[Int]] = chan_bounded[Option[Int]](4)
    assert ch_opt.try_send(Some(7))
    assert ch_opt.try_send(None)
    assert ch_opt.try_send(Some(8))
    let ch_res Channel[Result[Int, Int]] = chan_bounded[Result[Int, Int]](4)
    assert ch_res.try_send(Ok(11))
    assert ch_res.try_send(Err(22))
    let h = R2OptHolder { opt = Some(123), res = Err(456) }
    assert match h.opt {
        Some(v) => v == 123
        None => false
    }
}

// 31. Codex R2 #8 (P1): Switch fusion preserves sole-predecessor `on_branch_entry` drops on arms 1..N & default
fn r2_switch_first_arm_only_temp(k Int) Int {
    let cow_tmp = "sw_cow_" ++ k.to_s()
    let rec_tmp = Item { name = "sw_rec_" ++ k.to_s(), val = k }
    match k {
        0 => cow_tmp.len() + rec_tmp.name.len()
        1 => 11
        2 => 22
        3 => 33
        4 => 44
        _ => 99
    }
}

@test
fn test_codex_r2_8_switch_fusion_first_arm_only_drops_live_zero() {
    assert r2_switch_first_arm_only_temp(0) == 16
    assert r2_switch_first_arm_only_temp(1) == 11
    assert r2_switch_first_arm_only_temp(2) == 22
    assert r2_switch_first_arm_only_temp(3) == 33
    assert r2_switch_first_arm_only_temp(4) == 44
    assert r2_switch_first_arm_only_temp(9) == 99
}

// 32. Codex R2 #9a (P2): Branch-local record supplying retained child to promoted COW join (`live=0`)
fn r2_branch_local_rec_promoted_cow_join(cond Bool, seed Int, fallback Text) Text {
    let mixed = if cond {
        Item { name = "br_rec_" ++ seed.to_s(), val = seed }.name
    } else {
        "fresh_alt_" ++ seed.to_s()
    }
    let all_borrowed = if cond {
        Item { name = "br_bor_" ++ seed.to_s(), val = seed }.name
    } else {
        fallback
    }
    mixed ++ "|" ++ all_borrowed
}

@test
fn test_codex_r2_9a_branch_local_rec_promoted_cow_join_live_zero() {
    let fb = "fb_" ++ 5.to_s()
    assert r2_branch_local_rec_promoted_cow_join(true, 1, fb) == "br_rec_1|br_bor_1"
    assert r2_branch_local_rec_promoted_cow_join(false, 2, fb) == "fresh_alt_2|fb_5"
}

// 33. Codex R2 #9b (P2): Enum carrying undrained `Channel[(Text, Int)]` frees tuple `Text` children!
enum R2ChanWrap {
    Empty
    HasChan(Channel[(Text, Int)])
}

fn r2_make_chan_tuple_enum(seed Int) R2ChanWrap {
    let ch Channel[(Text, Int)] = chan_bounded[(Text, Int)](4)
    assert ch.try_send(("ctup_a_" ++ seed.to_s(), seed))
    assert ch.try_send(("ctup_b_" ++ (seed + 1).to_s(), seed + 1))
    R2ChanWrap.HasChan(ch)
}

@test
fn test_codex_r2_9b_enum_containing_channel_tuple_undrained_live_zero() {
    let w = r2_make_chan_tuple_enum(10)
    assert match w {
        R2ChanWrap.HasChan(c) => match c.try_recv() {
            Some((txt, n)) => txt == "ctup_a_10" && n == 10
            None => false
        }
        R2ChanWrap.Empty => false
    }
    let opt Option[Channel[(Text, Int)]] = Some(chan_bounded[(Text, Int)](4))
    match opt {
        Some(c) => {
            assert c.try_send(("opt_ctup_" ++ 3.to_s(), 3))
        }
        None => { assert false }
    }
}
// 34. Codex R3 #1: Raw-pointer forwarding wrappers (`id_ptr`, chained, `add`, `Int` addr) stay `live=0` & UAF-free
fn r4_id_ptr(p Ptr[UInt8]) Ptr[UInt8] {
    p
}

fn r4_id_ptr_chain(p Ptr[UInt8]) Ptr[UInt8] {
    r4_id_ptr(p)
}

fn r4_off_ptr(p Ptr[UInt8], n Int) Ptr[UInt8] {
    unsafe { p.add(n) }
}

fn r4_id_addr(a Int) Int {
    a
}

fn r4_read_ptr_ro(p Ptr[UInt8]) Int {
    unsafe { p.read().as!(Int) }
}

@test
fn test_codex_r3_1_raw_ptr_forwarding_wrappers_live_zero() {
    var i = 0
    while i < 8 {
        let p1 = r4_id_ptr_chain(r1_make_fresh_bytes(30 + i).as_ptr())
        let noise1 = r1_make_fresh_bytes(99)
        assert noise1.len() == 3
        assert r4_read_ptr_ro(p1) == 31 + i

        let p2 = r4_off_ptr(r4_id_ptr(r1_make_fresh_bytes(40 + i).as_ptr()), 2)
        let noise2 = r1_make_fresh_bytes(88)
        assert noise2.len() == 3
        assert unsafe { p2.read().as!(Int) } == 43 + i

        let a3 = r4_id_addr(r1_make_fresh_bytes(50 + i).as_ptr().as!(Int))
        let noise3 = r1_make_fresh_bytes(77)
        assert noise3.len() == 3
        assert unsafe { (a3.as(Ptr[UInt8])).read().as!(Int) } == 51 + i

        let p4 = r4_id_ptr_chain(r1_make_buf_holder(60 + i).buf.as_ptr())
        let noise4 = r1_make_buf_holder(66)
        assert noise4.tag == "bh_66"
        assert unsafe { p4.read().as!(Int) } == 61 + i
        i += 1
    }
}

// 35. Codex R3 #3: Non-dominating raw-pointer join reclamation (acyclic, dead post-join arm, & loop -> `live=0`!)
fn r4_non_dom_raw_ptr_join(take_fresh Bool, seed Int, fb Bytes) Int {
    let p = if take_fresh {
        r1_make_fresh_bytes(seed).as_ptr()
    } else {
        fb.as_ptr()
    }
    unsafe { p.read().as!(Int) }
}

fn r4_non_dom_raw_ptr_join_skip(take_fresh Bool, use_p Bool, seed Int, fb Bytes) Int {
    let p = if take_fresh {
        r1_make_fresh_bytes(seed).as_ptr()
    } else {
        fb.as_ptr()
    }
    if use_p {
        unsafe { p.read().as!(Int) }
    } else {
        -1
    }
}

@test
fn test_codex_r3_3_non_dom_raw_ptr_join_reclamation_live_zero() {
    let fb = r1_make_fresh_bytes(10)
    assert r4_non_dom_raw_ptr_join(true, 70, fb) == 71
    assert r4_non_dom_raw_ptr_join(false, 70, fb) == 11
    assert r4_non_dom_raw_ptr_join_skip(true, true, 72, fb) == 73
    assert r4_non_dom_raw_ptr_join_skip(true, false, 72, fb) == -1
    assert r4_non_dom_raw_ptr_join_skip(false, true, 72, fb) == 11
    assert r4_non_dom_raw_ptr_join_skip(false, false, 72, fb) == -1

    var acc = 0
    var i = 0
    while i < 12 {
        let p = if (i % 2) == 0 {
            r1_make_fresh_bytes(20 + i).as_ptr()
        } else {
            fb.as_ptr()
        }
        acc += unsafe { p.read().as!(Int) }
        i += 1
    }
    // 6 even iterations: (21+23+25+27+29+31)=156; 6 odd iterations: 6*11=66 -> 222
    assert acc == 222
}

// 36. Codex R3 #4: Shared `List[Channel[Text]]` & `List[Item]` extended with empty source -> `live=0`
@test
fn test_codex_r3_4_shared_list_extend_empty_src_live_zero() {
    let c0 Channel[Text] = chan_bounded[Text](4)
    let c1 Channel[Text] = chan_bounded[Text](4)
    let c2 Channel[Text] = chan_bounded[Text](4)
    assert c0.try_send("ext0_" ++ 1.to_s())
    assert c1.try_send("ext1_" ++ 2.to_s())
    assert c2.try_send("ext2_" ++ 3.to_s())
    var xs List[Channel[Text]] = [c0, c1]
    let shared_alias = xs
    let empty List[Channel[Text]] = []
    xs.extend(empty)
    assert xs.len() == 2 && shared_alias.len() == 2
    let extra List[Channel[Text]] = [c2]
    xs.extend(extra)
    assert xs.len() == 3 && shared_alias.len() == 2
    assert match xs[2].try_recv() {
        Some(s) => s == "ext2_3"
        None => false
    }

    var items = r1_make_items(90)
    let items_alias = items
    let empty_items List[Item] = []
    items.extend(empty_items)
    assert items.len() == 2 && items_alias.len() == 2
}

// 37. Codex R3 #5: `List[Channel[ScalarEnum]]` (`@ffi.repr(Int32)`) unified allocation/retain/drop -> `live=0`
@ffi.repr(Int32)
enum R4TokKind {
    Ident = 0
    Number = 1
    Plus = 2
}

@test
fn test_codex_r3_5_list_channel_unit_enum_live_zero() {
    let c0 Channel[R4TokKind] = chan_bounded[R4TokKind](4)
    let c1 Channel[R4TokKind] = chan_bounded[R4TokKind](4)
    let c2 Channel[R4TokKind] = chan_bounded[R4TokKind](4)
    assert c0.try_send(R4TokKind.Ident)
    assert c1.try_send(R4TokKind.Number)
    assert c2.try_send(R4TokKind.Plus)
    var chans List[Channel[R4TokKind]] = [c0, c1]
    let alias = chans
    let empty List[Channel[R4TokKind]] = []
    chans.extend(empty)
    chans.extend([c2])
    let sliced = chans[0..2]
    assert alias.len() == 2 && chans.len() == 3 && sliced.len() == 2
    assert match sliced[1].try_recv() {
        Some(R4TokKind.Number) => true
        _ => false
    }
    let nested List[List[Channel[R4TokKind]]] = [chans, sliced]
    let ns = nested[0..1]
    assert ns.len() == 1 && ns[0].len() == 3
}

// 38. Managed-local self-update `FieldStore` chains & `SelectDiamond` Ptr-local RC:
//     (a) `rc == 1` heap managed local mutates in-place (`r.x += 1` & `r.x = r.x + 1`, zero per-iter clone),
//     (b) aliased `rc == 2` managed local (`if share { snap = r }`) clones once without mutating alias,
//     (c) overlapping Ptr field-swap (`Pair { ..p, a = p.b, b = p.a }`), nested swap, and `p.a = p.a`,
//     (d) mutated by-value record parameter clones once and keeps caller's copy intact (`live=0`)!
record R5ManagedRec {
    x Int
    tag Text
}

record R5TextPair {
    a Text
    b Text
}

record R5OuterPair {
    left R5ManagedRec
    right R5ManagedRec
}

enum R5OptText {
    None
    Some(Text)
}

fn r5_select_diamond_enum(share Bool, seed Int) Text {
    var e1 = R5OptText.Some("e_" ++ seed.to_s())
    var e2 = R5OptText.Some("init_" ++ 0.to_s())
    if share {
        e2 = e1
    }
    e1 = R5OptText.None
    match e2 {
        R5OptText.Some(s) => s
        R5OptText.None => "none"
    }
}

fn r5_mutate_dynamic_rec(share Bool, iters Int) Int {
    var r = R5ManagedRec { x = 1, tag = "dyn_" ++ iters.to_s() }
    var snap = R5ManagedRec { x = 0, tag = "init_" ++ 0.to_s() }
    if share {
        snap = r
    }
    var i = 0
    while i < iters {
        r.x += 1
        i += 1
    }
    r.x * 1000 + snap.x
}

fn r5_bump_byval_param(r_in R5ManagedRec, iters Int) Int {
    var r = r_in
    var i = 0
    while i < iters {
        r.x += 1
        i += 1
    }
    r.x
}

fn r5_swap_managed_pair(seed Int) Text {
    var p = R5TextPair { a = "left_" ++ seed.to_s(), b = "right_" ++ seed.to_s() }
    p = R5TextPair { ..p, a = p.b, b = p.a }
    p.a = p.a
    p.a ++ "|" ++ p.b
}

fn r5_swap_nested_outer(seed Int) Text {
    var o = R5OuterPair {
        left = R5ManagedRec { x = seed, tag = "L" ++ seed.to_s() },
        right = R5ManagedRec { x = seed + 1, tag = "R" ++ seed.to_s() },
    }
    o = R5OuterPair {
        ..o,
        left = R5ManagedRec { x = o.right.x, tag = o.right.tag },
        right = R5ManagedRec { x = o.left.x, tag = o.left.tag },
    }
    o.left.tag ++ ":" ++ o.right.tag
}

@test
fn test_r5_managed_local_field_store_inplace_cow_and_swap_live_zero() {
    // (a) Dynamically unique `rc == 1` (`+=` single LoadLocal): zero per-iter CoW clones!
    assert r5_mutate_dynamic_rec(false, 300) == 301000
    // (b) Shared `rc == 2` (`if share { snap = r }` also guards SelectDiamond Ptr-local RC!):
    //     iteration 0 clones once (`snap.x` stays `1`), remaining 299 mutate in-place!
    assert r5_mutate_dynamic_rec(true, 300) == 301001
    // (c) Mutated by-value record param clones once and preserves caller's copy!
    let base = R5ManagedRec { x = 10, tag = "base_" ++ 10.to_s() }
    assert r5_bump_byval_param(base, 250) == 260 && base.x == 10
    // (d) Overlapping Ptr field-swap (`a = p.b, b = p.a`), self-assign `p.a = p.a`, and nested swap!
    assert r5_swap_managed_pair(7) == "right_7|left_7"
    assert r5_swap_nested_outer(9) == "R9:L9"
    // (e) `SelectDiamond` Ptr-local guard on conditional boxed enum reassignment:
    assert r5_select_diamond_enum(true, 42) == "e_42"
    assert r5_select_diamond_enum(false, 42) == "init_0"
    // (f) Direct in-place text + scalar field updates (`m.tag = m.tag ++ "_ok"`)
    var m = R5ManagedRec { x = 3, tag = "hi_" ++ 3.to_s() }
    m.tag = m.tag ++ "_ok"
    m.x += 5
    assert m.x == 8 && m.tag == "hi_3_ok"
}

// 39. Codex R6 #1: Shared-record mutation after `inout` reassignment MUST NOT bypass dynamic
//     `rc == 1` check (both free `inout` call and `inout self` method call, plus chained `inout`!).
record R6Rec {
    x Int
    tag Text
    spare Text
}

impl R6Rec {
    fn replace_self(inout self, src R6Rec) {
        self = src
    }
}

fn r6_make(n Int) R6Rec {
    R6Rec { x = n, tag = "tag_" ++ n.to_s(), spare = "spare_" ++ n.to_s() }
}

fn r6_replace(inout dst R6Rec, src R6Rec) {
    dst = src
}

fn r6_bump_inout(inout dst R6Rec) {
    dst.x += 1
}

@test
fn test_codex_r6_1_inout_reassignment_preserves_mvs_isolation_live_zero() {
    let snap = r6_make(7)
    var r = R6Rec { x = 0, tag = "init_" ++ 0.to_s(), spare = "sp_" ++ 0.to_s() }
    r6_replace(r, snap)
    r.x += 1
    assert r.x * 100 + snap.x == 807

    var r2 = R6Rec { x = 0, tag = "init2_" ++ 0.to_s(), spare = "sp2_" ++ 0.to_s() }
    r6_replace(r2, snap)
    r6_bump_inout(r2)
    assert r2.x * 100 + snap.x == 807

    var r3 = R6Rec { x = 0, tag = "init3_" ++ 0.to_s(), spare = "sp3_" ++ 0.to_s() }
    r3.replace_self(snap)
    r3.x += 1
    assert r3.x * 100 + snap.x == 807
}

// 40. Codex R6 #2: Managed COW field overwrite whose inline reclaim is suppressed by a live
//     same-(Type, field) borrow (`other.tag`) MUST NOT leak old `r.tag` (neither via Step 5b
//     nor via `dead_move_zero_sites` in loops!).
fn r6_join(a Text, b Text) Text {
    a ++ ":" ++ b
}

fn r6_suppressed_reclaim_branch(c Bool) Text {
    let other = r6_make(1)
    var r = r6_make(2)
    let out = r6_join(other.tag, if c {
        r.tag = r.spare
        "!"
    } else {
        "?"
    })
    out ++ "|" ++ r.tag
}

fn r6_suppressed_reclaim_loop(iters Int) Text {
    let other = r6_make(1)
    var r = r6_make(2)
    let out = r6_join(other.tag, {
        var i = 0
        while i < iters {
            r.tag = "loop_" ++ i.to_s()
            i += 1
        }
        "!"
    })
    out ++ "|" ++ r.tag
}

@test
fn test_codex_r6_2_suppressed_cow_field_reclaim_branch_and_loop_live_zero() {
    assert r6_suppressed_reclaim_branch(true) == "tag_1:!|spare_2"
    assert r6_suppressed_reclaim_branch(false) == "tag_1:?|tag_2"
    assert r6_suppressed_reclaim_loop(3) == "tag_1:!|loop_2"
}

// 41. Codex R7 #2: Unmanaged `inout` record param overwriting a COW field while another
//     same-type record's COW field (or the `inout` param's own COW field!) is borrowed live!
fn r7_rewrite_inout(inout r R6Rec, other R6Rec) Text {
    r6_join(other.tag, {
        r.tag = r.spare
        "!"
    })
}

fn r7_rewrite_inout_same(inout r R6Rec) Text {
    r6_join(r.tag, {
        r.tag = r.spare
        "!"
    })
}

fn r7_rewrite_tag_inout(inout r R6Rec) {
    r.tag = r.spare
}

@test
fn test_codex_r7_2_inout_param_cow_field_overwrite_live_zero() {
    let other = r6_make(1)
    var r1 = r6_make(2)
    let out1 = r7_rewrite_inout(r1, other)
    assert out1 == "tag_1:!" && r1.tag == "spare_2"

    var r2 = r6_make(3)
    let out2 = r7_rewrite_inout_same(r2)
    assert out2 == "tag_3:!" && r2.tag == "spare_3"

    var r3 = r6_make(4)
    let out3 = r6_join(r3.tag, {
        r7_rewrite_tag_inout(r3)
        "!"
    })
    assert out3 == "tag_4:!" && r3.tag == "spare_4"
}

// 42. Codex R7 #3: Same-parent live COW borrow (`r.tag` live across `r.tag = r.spare` or full
//     parent replacement `r = r6_make(99)`), both on unique `rc == 1` and shared `rc == 2` `r`!
fn r7_same_parent_borrow(share Bool, c Bool) Text {
    var r = r6_make(5)
    var snap = r6_make(0)
    if share {
        snap = r
    }
    let out = r6_join(r.tag, if c {
        r.tag = r.spare
        "!"
    } else {
        "?"
    })
    out ++ "|" ++ r.tag ++ "|" ++ snap.tag
}

fn r7_same_parent_full_overwrite() Text {
    var r = r6_make(6)
    let out = r6_join(r.tag, {
        r = r6_make(99)
        "!"
    })
    out ++ "|" ++ r.tag
}

record R7Outer {
    inner R6Rec
}

fn r7_nested_parent_overwrite() Text {
    var o = R7Outer { inner = r6_make(8) }
    let out1 = r6_join(o.inner.tag, {
        o.inner = r6_make(88)
        "!"
    })
    let out2 = r6_join(o.inner.tag, {
        o = R7Outer { inner = r6_make(99) }
        "!"
    })
    out1 ++ "|" ++ out2 ++ "|" ++ o.inner.tag
}

@test
fn test_codex_r7_3_same_parent_live_cow_borrow_no_uaf_live_zero() {
    assert r7_same_parent_borrow(false, true) == "tag_5:!|spare_5|tag_0"
    assert r7_same_parent_borrow(false, false) == "tag_5:?|tag_5|tag_0"
    assert r7_same_parent_borrow(true, true) == "tag_5:!|spare_5|tag_5"
    assert r7_same_parent_borrow(true, false) == "tag_5:?|tag_5|tag_5"
    assert r7_same_parent_full_overwrite() == "tag_6:!|tag_99"
    assert r7_nested_parent_overwrite() == "tag_8:!|tag_88:!|tag_99"
}

// 43. Codex R8 #2 & #3: Nested `inout_field` method (`o.inner.replace_self`), nested free `inout`
//     temp-slot call (`r6_replace(o.inner, ...)`), indexed parent replacement (`rows[0] = ...`),
//     and mutating container method (`rows.clear()`) while COW field is borrowed live!
fn r8_nested_inout_field_and_temp_slot() Text {
    var o = R7Outer { inner = r6_make(11) }
    let out1 = r6_join(o.inner.tag, {
        o.inner.replace_self(r6_make(88))
        "!"
    })
    let out2 = r6_join(o.inner.tag, {
        r6_replace(o.inner, r6_make(77))
        "!"
    })
    out1 ++ "|" ++ out2 ++ "|" ++ o.inner.tag
}

fn r8_indexed_parent_replacement(c Bool) Text {
    var rows List[R6Rec] = [r6_make(12), r6_make(13)]
    let out1 = r6_join(rows[0].tag, if c {
        rows[0] = r6_make(99)
        "!"
    } else {
        "?"
    })
    let out2 = r6_join(rows[0].tag, {
        rows.clear()
        "!"
    })
    out1 ++ "|" ++ out2 ++ "|" ++ rows.len().to_s()
}

@test
fn test_codex_r8_nested_inout_field_and_indexed_parent_replace_live_zero() {
    assert r8_nested_inout_field_and_temp_slot() == "tag_11:!|tag_88:!|tag_77"
    assert r8_indexed_parent_replacement(true) == "tag_12:!|tag_99:!|0"
    assert r8_indexed_parent_replacement(false) == "tag_12:?|tag_12:!|0"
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
        // Codex R1 #11: verify `TAUT_KOVA_OPT` actually selected the requested optimization level!
        let opt_tag = format!("backend=kova, opt={opt}");
        assert!(
            stdout.contains(&opt_tag),
            "DEF-149 Kova matrix ({opt}) expected `{opt_tag}` in stdout:\nstdout={stdout}\nstderr={stderr}"
        );
        assert!(
            stdout.contains("test result: ok. 43 passed; 0 failed"),
            "DEF-149 Kova matrix ({opt}) expected 43 passed:\nstdout={stdout}\nstderr={stderr}"
        );
        assert!(
            !stdout.contains("LEAK") && !stderr.contains("LEAK"),
            "DEF-149 Kova matrix ({opt}) reported leaks:\nstdout={stdout}\nstderr={stderr}"
        );
        // Every individual test line must report `live=0`
        let live0_count = stdout.matches("live=0").count();
        assert!(
            live0_count >= 43,
            "DEF-149 Kova matrix ({opt}) expected >=43 `live=0` lines, got {live0_count}:\nstdout={stdout}\nstderr={stderr}"
        );
        // Verify `test_r5_managed_local_field_store_inplace_cow_and_swap_live_zero` performs
        // zero per-iteration CoW clones across 850 loop iterations (`allocs` must stay tiny!).
        let r5_line = stdout
            .lines()
            .find(|l| l.contains("test_r5_managed_local_field_store_inplace_cow_and_swap_live_zero"))
            .unwrap_or_else(|| panic!("missing test_r5 line in {opt} output:\n{stdout}"));
        let r5_allocs: usize = r5_line
            .split("allocs=")
            .nth(1)
            .and_then(|rest| rest.split(|c: char| !c.is_ascii_digit()).next())
            .and_then(|num| num.parse().ok())
            .unwrap_or_else(|| panic!("failed to parse `allocs=` from `{r5_line}`"));
        assert!(
            r5_allocs <= 80,
            "DEF-149 ({opt}) managed-local FieldStore regressed to per-iteration CoW cloning: allocs={r5_allocs} across 850 loop iters (line: {r5_line})"
        );
    }

    // Codex R2 #9c: verify `--opt O2` succeeds, `--opt O1` is rejected cleanly on Kova,
    // and `TAUT_CHECK_LEAKS=0` / `--no-leak-check` genuinely suppress failure on a real leak!
    let cli_opt = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_KOVA_JOBS", "2")
        .args([
            "test",
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--filter",
            "test_codex_r1_nested_enum_and_result_tuple_live_zero",
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut test --backend kova --opt O2");
    let cli_opt_out = String::from_utf8_lossy(&cli_opt.stdout);
    let cli_opt_err = String::from_utf8_lossy(&cli_opt.stderr);
    assert!(
        cli_opt.status.success()
            && cli_opt_out.contains("backend=kova, opt=O2")
            && cli_opt_out.contains("test result: ok. 1 passed; 0 failed"),
        "CLI `--opt O2` check failed:\nstdout={cli_opt_out}\nstderr={cli_opt_err}"
    );

    let bad_opt = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .args([
            "test",
            "--backend",
            "kova",
            "--opt",
            "O1",
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut test --backend kova --opt O1");
    let bad_opt_err = String::from_utf8_lossy(&bad_opt.stderr);
    assert!(
        !bad_opt.status.success() && bad_opt_err.contains("unsupported `--opt` level `O1`"),
        "CLI `--opt O1` on Kova MUST be rejected:\nstderr={bad_opt_err}"
    );

    // Genuine leaking fixture proving default leak check fails while `TAUT_CHECK_LEAKS=0` and
    // `--no-leak-check` genuinely disable the leak gate.
    let leak_dir = dir.join("leak_toggle_pkg");
    fs::create_dir_all(&leak_dir).expect("create leak_toggle_pkg");
    let leak_src = leak_dir.join("leak_toggle_test.taut");
    fs::write(
        &leak_src,
        r#"
extern "C" fn taut_rc_alloc(tag Int, len Int) Int

@test
fn test_intentional_live_object() {
    let h = unsafe { taut_rc_alloc(5, 8) }
    assert h != 0
}
"#,
    )
    .expect("write leak_toggle_test.taut");

    let leak_fail = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_CHECK_LEAKS", "1")
        .env("TAUT_KOVA_JOBS", "2")
        .args(["test", "--backend", "kova", leak_src.to_str().unwrap()])
        .output()
        .expect("run leak fixture with leak check enabled");
    let lf_out = String::from_utf8_lossy(&leak_fail.stdout);
    let lf_err = String::from_utf8_lossy(&leak_fail.stderr);
    assert!(
        !leak_fail.status.success()
            && (lf_out.contains("live_objects=1")
                || lf_err.contains("live_objects=1")
                || lf_err.to_ascii_lowercase().contains("leak")),
        "expected leak check failure on intentional leak:\nstdout={lf_out}\nstderr={lf_err}"
    );

    let leak_env_off = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_CHECK_LEAKS", "0")
        .env("TAUT_KOVA_JOBS", "2")
        .args(["test", "--backend", "kova", leak_src.to_str().unwrap()])
        .output()
        .expect("run leak fixture with TAUT_CHECK_LEAKS=0");
    let leo_out = String::from_utf8_lossy(&leak_env_off.stdout);
    let leo_err = String::from_utf8_lossy(&leak_env_off.stderr);
    assert!(
        leak_env_off.status.success() && leo_out.contains("test result: ok. 1 passed; 0 failed"),
        "expected TAUT_CHECK_LEAKS=0 to pass intentional leak:\nstdout={leo_out}\nstderr={leo_err}"
    );

    let leak_flag_off = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_CHECK_LEAKS", "1")
        .env("TAUT_KOVA_JOBS", "2")
        .args([
            "test",
            "--backend",
            "kova",
            "--no-leak-check",
            leak_src.to_str().unwrap(),
        ])
        .output()
        .expect("run leak fixture with --no-leak-check");
    let lfo_out = String::from_utf8_lossy(&leak_flag_off.stdout);
    let lfo_err = String::from_utf8_lossy(&leak_flag_off.stderr);
    assert!(
        leak_flag_off.status.success() && lfo_out.contains("test result: ok. 1 passed; 0 failed"),
        "expected --no-leak-check to pass intentional leak:\nstdout={lfo_out}\nstderr={lfo_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def149_codex_r2_raw_ptr_non_dom_join_memstore_and_run_opt_no_uaf() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping def149_codex_r2_raw_ptr_non_dom_join_memstore_and_run_opt_no_uaf: kova not available");
        return;
    }

    let dir = temp_dir("def149_r2_raw_ptr");
    let src_path = dir.join("r2_raw_ptr_main.taut");
    let src = r#"
fn make_bytes_val(v Int) Bytes {
    var b = Bytes.new(8)
    b.push(v.as!(UInt8))
    b.push((v + 1).as!(UInt8))
    b.push((v + 2).as!(UInt8))
    b.push((v + 3).as!(UInt8))
    b
}

fn non_dom_raw_ptr_join(take_fresh Bool, fallback Bytes) Int {
    let p = if take_fresh {
        make_bytes_val(73).as_ptr()
    } else {
        fallback.as_ptr()
    }
    unsafe { p.read().as!(Int) }
}

fn memstore_raw_ptr_recover() Int {
    var slot = Bytes.filled(8, 0.as(UInt8))
    let slot_p = slot.as_ptr()
    let raw_p = make_bytes_val(91).as_ptr()
    let addr = raw_p.as!(Int)
    // Store derived raw pointer into raw memory via `MutPtr.write` (`MemStore`) and read back!
    let mp = unsafe { (slot_p.as!(Int)).as(MutPtr[Int]) }
    unsafe {
        mp.write(addr)
        let recovered = mp.read().as(Ptr[UInt8])
        recovered.read().as!(Int)
    }
}

record R4RecHolder {
    buf Bytes
    tag Text
}

fn make_rec_holder(v Int) R4RecHolder {
    R4RecHolder { buf = make_bytes_val(v), tag = "rh_" ++ v.to_s() }
}

fn store_and_ret_bytes(b Bytes, slot MutPtr[Int]) Ptr[UInt8] {
    let p = b.as_ptr()
    unsafe { slot.write(p.as!(Int)) }
    p
}

fn store_and_ret_ptr(p Ptr[UInt8], slot MutPtr[Int]) Ptr[UInt8] {
    unsafe { slot.write(p.as!(Int)) }
    p
}

// Codex R4 #1: user-defined escaping wrapper ending with `_as_ptr` / `__as_ptr` MUST obey escape mask!
fn leak__as_ptr(p Ptr[UInt8], slot MutPtr[Int]) Ptr[UInt8] {
    unsafe { slot.write(p.as!(Int)) }
    p
}

// Codex R4 #2: owned temporary record passed directly to a wrapper escaping `h.buf.as_ptr()`!
fn store_rec_bytes_ptr(h R4RecHolder, slot MutPtr[Int]) Ptr[UInt8] {
    let p = h.buf.as_ptr()
    unsafe { slot.write(p.as!(Int)) }
    p
}

fn escaping_raw_ptr_wrappers_no_uaf() Int {
    var s1 = Bytes.filled(8, 0.as(UInt8))
    let mp1 = unsafe { (s1.as_ptr().as!(Int)).as(MutPtr[Int]) }
    let p1 = store_and_ret_bytes(make_bytes_val(47), mp1)
    let v1a = unsafe { p1.read().as!(Int) }
    let n1 = make_bytes_val(1)
    let n2 = make_bytes_val(2)
    assert n1.len() == 4 && n2.len() == 4
    let v1b = unsafe { (mp1.read().as(Ptr[UInt8])).read().as!(Int) }

    var s2 = Bytes.filled(8, 0.as(UInt8))
    let mp2 = unsafe { (s2.as_ptr().as!(Int)).as(MutPtr[Int]) }
    let p2 = store_and_ret_ptr(make_bytes_val(83).as_ptr(), mp2)
    let v2a = unsafe { p2.read().as!(Int) }
    let n3 = make_bytes_val(3)
    assert n3.len() == 4
    let v2b = unsafe { (mp2.read().as(Ptr[UInt8])).read().as!(Int) }

    var s3 = Bytes.filled(8, 0.as(UInt8))
    let mp3 = unsafe { (s3.as_ptr().as!(Int)).as(MutPtr[Int]) }
    let p3 = leak__as_ptr(make_bytes_val(53).as_ptr(), mp3)
    let v3a = unsafe { p3.read().as!(Int) }
    let n4 = make_bytes_val(4)
    assert n4.len() == 4
    let v3b = unsafe { (mp3.read().as(Ptr[UInt8])).read().as!(Int) }

    var s4 = Bytes.filled(8, 0.as(UInt8))
    let mp4 = unsafe { (s4.as_ptr().as!(Int)).as(MutPtr[Int]) }
    let p4 = store_rec_bytes_ptr(make_rec_holder(67), mp4)
    let v4a = unsafe { p4.read().as!(Int) }
    let n5 = make_rec_holder(5)
    assert n5.tag == "rh_5"
    let v4b = unsafe { (mp4.read().as(Ptr[UInt8])).read().as!(Int) }

    assert v1a == 47 && v1b == 47 && v2a == 83 && v2b == 83
    assert v3a == 53 && v3b == 53 && v4a == 67 && v4b == 67
    v1b + v2b + v3b + v4b
}

fn loop_carried_raw_ptr_no_uaf() Int {
    let fb = make_bytes_val(15)
    var p = fb.as_ptr()
    var acc = 0
    var i = 0
    while i < 4 {
        if i == 0 {
            p = make_bytes_val(61).as_ptr()
        }
        let noise = make_bytes_val(10 + i)
        assert noise.len() == 4
        acc += unsafe { p.read().as!(Int) }
        i += 1
    }
    acc
}

pub fn main() Int {
    let fb = make_bytes_val(15)
    let a = non_dom_raw_ptr_join(true, fb)
    let b = non_dom_raw_ptr_join(false, fb)
    let c = memstore_raw_ptr_recover()
    let d = escaping_raw_ptr_wrappers_no_uaf()
    let e = loop_carried_raw_ptr_no_uaf()
    assert a == 73 && b == 15 && c == 91 && d == 250 && e == 244
    print(f"r2_raw_ok={a}|{b}|{c}|{d}|{e}")
    0
}
"#;
    fs::write(&src_path, src).expect("write r2_raw_ptr_main.taut");

    let root = repo_root();
    let std_dir = root.join("std");
    for opt in ["O0", "O2"] {
        let out = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_KOVA_JOBS", "2")
            .args([
                "run",
                "--backend",
                "kova",
                "--opt",
                opt,
                src_path.to_str().unwrap(),
            ])
            .output()
            .expect("run r2_raw_ptr_main.taut");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("r2_raw_ok=73|15|91|250|244"),
            "Codex R2/R3/R4 raw-ptr join / MemStore / escaping wrappers / loop-carried / `taut run --opt {opt}` failed:\nstdout={stdout}\nstderr={stderr}"
        );
    }

    // Codex R3 #6 / R4 #4: `Auto` backend resolving to Kova (no `clang` on PATH + `-- arg`,
    // preserving resolved `KOVA_BIN` for PATH-only installs) MUST reject `--opt O1` with exit code 2!
    let empty_path = dir.join("empty_bin_dir");
    fs::create_dir_all(&empty_path).expect("create empty_bin_dir");
    let mut auto_cmd = Command::new(taut_bin());
    auto_cmd
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env("PATH", &empty_path);
    if let Ok(kova_bin) = taut_kova::find_kova_binary() {
        auto_cmd.env("KOVA_BIN", kova_bin);
    }
    let auto_o1 = auto_cmd
        .args([
            "run",
            "--backend",
            "auto",
            "--opt",
            "O1",
            src_path.to_str().unwrap(),
            "--",
            "probe_arg",
        ])
        .output()
        .expect("run auto --opt O1 fallback to kova");
    let auto_o1_err = String::from_utf8_lossy(&auto_o1.stderr);
    assert!(
        auto_o1.status.code() == Some(2)
            && auto_o1_err.contains("unsupported `--opt` level `O1` for `--backend kova`"),
        "Auto->Kova fallback MUST reject `--opt O1` with exit code 2:\nstatus={:?}\nstderr={auto_o1_err}",
        auto_o1.status.code()
    );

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

enum GenericMaybe[T] {
    None
    Some(T)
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

fn measure_generic_qualified(m GenericMaybe[Text]) Int {
    match m {
        GenericMaybe.Some(s) => s.len()
        GenericMaybe.None => -1
    }
}

fn measure_generic_unqualified(m GenericMaybe[Text]) Int {
    match m {
        Some(s) => s.len()
        None => -2
    }
}

@test
fn test_def150_user_some_ok_err_variants() {
    let a = MaybeText.Some("hello_" ++ 42.to_s())
    let b = MaybeText.None
    let c = MyOutcome.Ok(21)
    let d = MyOutcome.Err("bad_" ++ 9.to_s())
    let g1 GenericMaybe[Text] = GenericMaybe.Some("generic_" ++ 7.to_s())
    let g2 GenericMaybe[Text] = GenericMaybe.None
    assert(measure_maybe(a) == 8)
    assert(measure_maybe(b) == -1)
    assert(score_outcome(c) == 42)
    assert(score_outcome(d) == -5)
    assert(measure_generic_qualified(g1) == 9)
    assert(measure_generic_qualified(g2) == -1)
    assert(measure_generic_unqualified(g1) == 9)
    assert(measure_generic_unqualified(g2) == -2)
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
            let opt_tag = format!("backend=kova, opt={opt}");
            assert!(
                kova.status.success()
                    && kova_out.contains(&opt_tag)
                    && kova_out.contains("test result: ok. 1 passed; 0 failed")
                    && kova_out.contains("live=0"),
                "DEF-150 Kova ({opt}) failed:\nstdout={kova_out}\nstderr={kova_err}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
