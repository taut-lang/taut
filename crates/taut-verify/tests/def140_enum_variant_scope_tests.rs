//! Regression tests for `DEF-140`: import-order-invariant unqualified enum variant resolution
//! across multiple packages/enums sharing overlapping variant names (e.g., `TokKind.{Shl,Shr}`
//! vs `BvOpTag.{Shl,Shr}`).

use std::collections::BTreeMap;
use taut_syntax::{FileVisibility, Item, Program};
use taut_verify::check_program;

fn parse_with_file_id(src: &str, file_id: u32) -> Program {
    taut_syntax::parse_with_file_id(src, file_id).expect("parse program")
}

/// Assembles a multi-package `Program` from `(file_id, pkg_id, src, vis)` chunks in the given order.
fn build_multi_pkg_program(chunks: &[(u32, u32, &str, FileVisibility)]) -> Program {
    let max_fid = chunks.iter().map(|(f, _, _, _)| *f).max().unwrap_or(0) as usize;
    let mut source_files = vec![String::new(); max_fid + 1];
    let mut file_packages = vec![0u32; max_fid + 1];
    let mut file_pkg_roots = vec![0u32; max_fid + 1];
    let mut file_visibility = vec![FileVisibility::default(); max_fid + 1];
    let mut items: Vec<Item> = Vec::new();
    for (fid, pid, src, vis) in chunks {
        let p = parse_with_file_id(src, *fid);
        source_files[*fid as usize] = format!("pkg{}_file{}.taut", pid, fid);
        file_packages[*fid as usize] = *pid;
        file_pkg_roots[*fid as usize] = *pid;
        file_visibility[*fid as usize] = vis.clone();
        items.extend(p.items);
    }
    let mut prog = taut_syntax::parse("").expect("empty program");
    prog.items = items;
    prog.source_files = source_files;
    prog.file_packages = file_packages;
    prog.file_pkg_roots = file_pkg_roots;
    prog.file_visibility = file_visibility;
    taut_syntax::derive::expand_derives(&mut prog);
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

#[test]
fn def140_multi_module_import_order_invariant_bare_variant() {
    let syntax_src = r#"
pub enum TokKind {
    Lt,
    Gt,
    Shl,
    Shr,
}

pub pure fn tok_code(k TokKind) Int {
    match k {
        Lt => 1
        Gt => 2
        Shl => 3
        Shr => 4
    }
}
"#;
    let kernel_src = r#"
pub enum BvOpTag {
    Add,
    Shl,
    Shr,
}

pub pure fn parse_bv_op_tag(name Text) Option[BvOpTag] {
    if name == "add" { return Some(Add) }
    if name == "shl" { return Some(Shl) }
    if name == "shr" { return Some(Shr) }
    None
}
"#;
    let main_src = r#"
pub fn main() Int {
    let a = tok_code(TokKind.Shl)
    let b = match parse_bv_op_tag("shl") {
        Some(BvOpTag.Shl) => 10
        _ => 0
    }
    a + b
}
"#;

    // Order 1: syntax (TokKind) loaded BEFORE kernel (BvOpTag) — previously broke `bv_bounds.taut`!
    let prog_ab = build_multi_pkg_program(&[
        (1, 1, syntax_src, vis_own(1, vec![])),
        (2, 2, kernel_src, vis_own(2, vec![])),
        (3, 3, main_src, vis_own(3, vec![1, 2])),
    ]);
    let rep_ab = check_program(&prog_ab);
    assert!(
        rep_ab.ok,
        "DEF-140 order A->B must pass cleanly, got diagnostics: {:?}",
        rep_ab.diagnostics
    );

    // Order 2: kernel (BvOpTag) loaded BEFORE syntax (TokKind).
    let prog_ba = build_multi_pkg_program(&[
        (1, 1, kernel_src, vis_own(1, vec![])),
        (2, 2, syntax_src, vis_own(2, vec![])),
        (3, 3, main_src, vis_own(3, vec![1, 2])),
    ]);
    let rep_ba = check_program(&prog_ba);
    assert!(
        rep_ba.ok,
        "DEF-140 order B->A must pass identically, got diagnostics: {:?}",
        rep_ba.diagnostics
    );
}

#[test]
fn def140_same_package_locality_without_expected_type() {
    let pkg_a = r#"
pub enum TokKind {
    Shl,
    Shr,
}
"#;
    // Unannotated `let local_v = Shl` inside pkg B MUST resolve to pkg B's `BvOpTag.Shl`
    // regardless of whether pkg A was loaded before or after pkg B!
    let pkg_b = r#"
pub enum BvOpTag {
    Shl,
    Shr,
}

pub pure fn local_shift_code() Int {
    let local_v = Shl
    match local_v {
        Shl => 1
        Shr => 2
    }
}
"#;
    let prog_ab = build_multi_pkg_program(&[
        (1, 1, pkg_a, vis_own(1, vec![])),
        (2, 2, pkg_b, vis_own(2, vec![])),
    ]);
    let rep_ab = check_program(&prog_ab);
    assert!(
        rep_ab.ok,
        "DEF-140 same-package bare variant (A->B) must resolve to local enum: {:?}",
        rep_ab.diagnostics
    );

    let prog_ba = build_multi_pkg_program(&[
        (1, 1, pkg_b, vis_own(1, vec![])),
        (2, 2, pkg_a, vis_own(2, vec![])),
    ]);
    let rep_ba = check_program(&prog_ba);
    assert!(
        rep_ba.ok,
        "DEF-140 same-package bare variant (B->A) must resolve to local enum: {:?}",
        rep_ba.diagnostics
    );
}

#[test]
fn def140_expected_type_disambiguates_colliding_enums_in_single_file() {
    let src = r#"
pub enum Alpha {
    Shl,
    Shr,
}

pub enum Beta {
    Shl,
    Shr,
}

pub pure fn ret_beta() Beta {
    return Shl
}

pub pure fn ret_opt_beta(flag Bool) Option[Beta] {
    if flag { return Some(Shl) }
    None
}

pub pure fn ret_res_alpha(flag Bool) Result[Alpha, Text] {
    if flag { return Ok(Shr) }
    Err("nope")
}

pub pure fn match_alpha(a Alpha) Int {
    match a {
        Shl => 10
        Shr => 20
    }
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse");
    taut_syntax::derive::expand_derives(&mut prog);
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "DEF-140 expected type (`Beta`, `Option[Beta]`, `Result[Alpha, Text]`, match scrutinee) must disambiguate cleanly: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def140_truly_ambiguous_bare_variant_fails_closed() {
    let src = r#"
pub enum Alpha {
    Shl,
}

pub enum Beta {
    Shl,
}

pub pure fn ambiguous_local() Int {
    let x = Shl
    0
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse");
    taut_syntax::derive::expand_derives(&mut prog);
    let rep = check_program(&prog);
    assert!(
        !rep.ok
            && rep.diagnostics.iter().any(|d| {
                d.code == "E0205"
                    && d.message.contains("ambiguous unqualified enum variant `Shl`")
                    && d.notes.iter().any(|n| n.contains("Alpha.Shl") && n.contains("Beta.Shl"))
            }),
        "DEF-140 ambiguous bare variant without expected type must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def140_cross_package_ambiguous_in_third_module_fails_closed_import_order_invariantly() {
    let pkg_a = "pub enum TokKind { Shl, Shr }\n";
    let pkg_b = "pub enum BvOpTag { Shl, Shr }\n";
    let pkg_c_bad = "pub pure fn bad() Int {\n    let x = Shl\n    0\n}\n";
    let pkg_c_ok = r#"
pub pure fn ok_expected() Option[BvOpTag] {
    Some(Shl)
}

pub pure fn ok_qualified() TokKind {
    TokKind.Shl
}
"#;

    for reverse in [false, true] {
        let (p1, p2) = if !reverse { (pkg_a, pkg_b) } else { (pkg_b, pkg_a) };
        let prog_bad = build_multi_pkg_program(&[
            (1, 1, p1, vis_own(1, vec![])),
            (2, 2, p2, vis_own(2, vec![])),
            (3, 3, pkg_c_bad, vis_own(3, vec![1, 2])),
        ]);
        let rep_bad = check_program(&prog_bad);
        assert!(
            !rep_bad.ok
                && rep_bad
                    .diagnostics
                    .iter()
                    .any(|d| d.code == "E0205" && d.message.contains("ambiguous unqualified enum variant `Shl`")),
            "DEF-140 (reverse={}) third-module ambiguous bare `Shl` must fail closed with E0205, got: {:?}",
            reverse,
            rep_bad.diagnostics
        );

        let prog_ok = build_multi_pkg_program(&[
            (1, 1, p1, vis_own(1, vec![])),
            (2, 2, p2, vis_own(2, vec![])),
            (3, 3, pkg_c_ok, vis_own(3, vec![1, 2])),
        ]);
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "DEF-140 (reverse={}) third-module expected-type and qualified variants must pass: {:?}",
            reverse,
            rep_ok.diagnostics
        );
    }
}
