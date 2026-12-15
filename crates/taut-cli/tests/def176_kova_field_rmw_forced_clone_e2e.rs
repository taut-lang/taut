//! End-to-end Perceus RC soundness (`live=0`, zero UAF / double-free) & 3-way parity
//! regression suite for `DEF-176`.
//!
//! Covers `prune_forced_clone_field_rmw_guards` and `local_mutated_between_cfg`:
//! 1. Exact Carve `finalize_record_decl` pattern: `inout` record with `List[Item]` + `Map` +
//!    live borrowed sibling field across `s.items.push(Item { ... s.flag_of(k) && cond ... })`
//!    (crossing basic blocks while forcing parent record clone + drop of old parent!), followed
//!    by fresh empty list allocations that reuse any prematurely-freed Perseceus freelist slot.
//! 2. `StoreIndex` (`s.items[i] = new_item`, `__mir_rmw_*` slot) with a live borrowed sibling
//!    field on `inout` record `s`.
//! 3. Nested 2-ancestor `StoreIndex` (`a.b.items[i] = new_item`) with live borrowed sibling
//!    fields on both unique (`rc=1`) and shared (`let snap = a`) parents.
//! 4. Intervening `inout` mutation of `s` inside the argument expression of `s.items.push(...)`
//!    (`s.items.push(mutate_s_and_make_item(s))` both same-block and cross-block `if`/`else`).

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
        "taut_def176_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def176_kova_field_rmw_forced_clone_zero_uaf_live_zero_three_way_parity() {
    if !taut_kova::is_kova_available() {
        eprintln!(
            "skipping def176_kova_field_rmw_forced_clone_zero_uaf_live_zero_three_way_parity: kova not available"
        );
        return;
    }

    let dir = temp_dir("matrix");
    let src_path = dir.join("def176_test.taut");
    let src = r#"
import std.collections

record Item {
    name Text
    flag Bool
    val Int
}

record State {
    items List[Item]
    by_name collections.Map[Text, Int]
    tag Text
    flags List[Bool]
}

record Inner {
    items List[Item]
    label Text
}

record Outer {
    inner Inner
    note Text
}

fn flag_at(s State, idx Int) Bool {
    if idx >= 0 && idx < len(s.flags) { s.flags[idx] } else { false }
}

// 1. Exact Carve `finalize_record_decl` pattern: live borrowed sibling field `keep = s.tag`
//    across `s.items.push(Item { ... flag_at(s, k) && cond ... })` + `s.by_name.set(k, gid)`,
//    followed by empty list allocations to immediately clobber any prematurely-freed list slot!
fn push_static_global(inout s State, key Text, idx Int, cond Bool) Int {
    let keep = s.tag
    let gid = len(s.items)
    s.items.push(Item {
        name = key,
        flag = flag_at(s, idx) && cond,
        val = idx * 10 + 7,
    })
    s.by_name.set(key, gid)
    // Allocate fresh empty lists to detect any UAF/freelist reuse of `s.items` immediately!
    var noise1 List[Int] = []
    var noise2 List[Int] = []
    var noise3 List[Item] = []
    assert len(noise1) == 0 && len(noise2) == 0 && len(noise3) == 0
    len(keep) + gid
}

// 2. `StoreIndex` (`__mir_rmw_*`) on `s.items[idx]` while sibling borrowed field `keep` is live.
fn update_item_with_live_borrow(inout s State, idx Int, new_val Int) Int {
    let keep = s.tag
    if idx >= 0 && idx < len(s.items) {
        s.items[idx] = Item {
            name = "upd_" ++ idx.to_s(),
            flag = true,
            val = new_val,
        }
    }
    var noise List[Int] = []
    assert len(noise) == 0
    len(keep) + len(s.items)
}

// 3. Nested 2-ancestor `a.inner.items[idx] = ...` while sibling borrowed fields stay live.
fn update_nested_with_live_borrow(inout o Outer, idx Int, new_val Int) Int {
    let keep_o = o.note
    let keep_i = o.inner.label
    if idx >= 0 && idx < len(o.inner.items) {
        o.inner.items[idx] = Item {
            name = "nest_" ++ new_val.to_s(),
            flag = true,
            val = new_val,
        }
    }
    var noise List[Int] = []
    assert len(noise) == 0
    len(keep_o) + len(keep_i)
}

// 4. Intervening `inout` mutation of `s` during argument evaluation of `s.items.push(...)`.
fn side_effect_make_item(inout s State, k Int) Item {
    s.flags.push(k % 2 == 0)
    s.tag = "mut_" ++ k.to_s()
    Item { name = "se_" ++ k.to_s(), flag = true, val = k * 100 }
}

fn push_with_intervening_mut(inout s State, k Int, branch Bool) {
    s.items.push(side_effect_make_item(s, k))
    s.items.push(if branch {
        side_effect_make_item(s, k + 1)
    } else {
        Item { name = "plain_" ++ k.to_s(), flag = false, val = k }
    })
}

@test
fn test_def176_finalize_record_decl_forced_clone_push_zero_uaf() {
    var st = State {
        items = [],
        by_name = collections.Map[Text, Int].new(),
        tag = "owner_tag",
        flags = [true, false, true],
    }
    var i = 0
    while i < 6 {
        let k = "b::Owner::K" ++ i.to_s()
        let r = push_static_global(st, k, i % 3, true)
        assert r == 9 + i
        let found = st.by_name.get(k).unwrap_or(-1)
        assert found == i
        assert len(st.items) == i + 1
        assert st.items[found].name == k
        assert st.items[found].val == (i % 3) * 10 + 7
        i += 1
    }
    // Shared-parent CoW isolation check (`snap` must keep 6 items while `st` grows to 7!)
    let snap = st
    let r6 = push_static_global(st, "b::Owner::K6", 0, true)
    assert r6 == 9 + 6
    assert len(snap.items) == 6 && len(st.items) == 7
    assert st.items[6].name == "b::Owner::K6"
}

@test
fn test_def176_rmw_store_index_single_and_nested_forced_clone() {
    var st = State {
        items = [
            Item { name = "i0", flag = false, val = 1 },
            Item { name = "i1", flag = false, val = 2 },
        ],
        by_name = collections.Map[Text, Int].new(),
        tag = "tag_rmw",
        flags = [true],
    }
    let u = update_item_with_live_borrow(st, 1, 99)
    assert u == 7 + 2
    assert st.items[0].val == 1 && st.items[1].val == 99 && st.items[1].name == "upd_1"

    var o = Outer {
        inner = Inner {
            items = [Item { name = "n0", flag = false, val = 10 }],
            label = "lbl",
        },
        note = "outer_note",
    }
    let snap_o = o
    let n1 = update_nested_with_live_borrow(o, 0, 555)
    assert n1 == 10 + 3
    assert o.inner.items[0].val == 555 && o.inner.items[0].name == "nest_555"
    assert snap_o.inner.items[0].val == 10 && snap_o.inner.items[0].name == "n0"

    // Unique (`rc == 1`) nested update too
    var o2 = Outer {
        inner = Inner {
            items = [Item { name = "u0", flag = false, val = 20 }],
            label = "lbl2",
        },
        note = "note2",
    }
    let n2 = update_nested_with_live_borrow(o2, 0, 777)
    assert n2 == 5 + 4
    assert o2.inner.items[0].val == 777
}

@test
fn test_def176_intervening_inout_mutation_inside_push_arg() {
    var st = State {
        items = [],
        by_name = collections.Map[Text, Int].new(),
        tag = "init",
        flags = [],
    }
    push_with_intervening_mut(st, 3, true)
    assert len(st.items) == 2
    assert st.items[0].val == 300 && st.items[1].val == 400
    assert len(st.flags) == 2
    assert st.tag == "mut_4"

    push_with_intervening_mut(st, 5, false)
    assert len(st.items) == 4
    assert st.items[2].val == 500 && st.items[3].val == 5
    assert len(st.flags) == 3
}

fn make_item_reading_ptr(sp MutPtr[State], k Int) Item {
    discard sp
    Item { name = "ptr_" ++ k.to_s(), flag = true, val = k * 11 }
}

fn push_after_mut_ptr_of(inout st State, k Int) Int {
    let sp = unsafe { MutPtr.of(st) }
    st.items.push(make_item_reading_ptr(sp, k))
    len(st.items)
}

@test
fn test_def176_p1_3_addr_of_escaping_local_push() {
    var st = State {
        items = [Item { name = "base", flag = false, val = 1 }],
        by_name = collections.Map[Text, Int].new(),
        tag = "esc",
        flags = [true],
    }
    let snap = st
    assert push_after_mut_ptr_of(st, 7) == 2
    assert st.items[1].val == 77 && st.items[1].name == "ptr_7"
    assert len(snap.items) == 1 && snap.items[0].val == 1
}
"#;
    fs::write(&src_path, src).expect("write def176_test.taut");

    for (backend, opt) in [
        ("kova", "O0"),
        ("kova", "O2"),
        ("jit", "O0"),
        ("aot", "O0"),
    ] {
        let mut cmd = Command::new(taut_bin());
        cmd.current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .arg("test")
            .arg(&src_path)
            .arg("--backend")
            .arg(backend);
        if backend != "jit" {
            cmd.arg("--opt").arg(opt);
        }
        let out = cmd.output().expect("run taut test for DEF-176");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-176 failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("4 passed; 0 failed"),
            "DEF-176 expected 4 passed on backend={backend} opt={opt}:\n{stdout}"
        );
        for line in stdout.lines().filter(|l| l.contains("test test_def176_")) {
            assert!(
                line.contains("live=0"),
                "DEF-176 leak detected on backend={backend} opt={opt}: {line}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
