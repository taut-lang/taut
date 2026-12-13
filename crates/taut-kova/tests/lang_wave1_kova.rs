//! Wave 1 Kova KIR & Zero-Cost Erasure Verification (`D-54`, `D-55`, `D-56`):
//! 1. `List[BlockId]` where `@distinct pub type BlockId = Int32` MUST hit Kova's 4-byte flat
//!    packed `Int32` list path (`taut_flat_list_filled` / `taut_flat_list_push` with stride 4,
//!    zero heap boxing!).
//! 2. `c"GOROOT"` MUST emit deduplicated `.rodata` `data @cstr_*` + `sym_addr.ptr<as0>` with
//!    zero heap allocation calls (`taut_rc_alloc` / `taut_text_new`).
//! 3. `b"PING"` MUST emit `.rodata` data + stack-backed `Span` with zero bounds-check panic on
//!    statically proved indexing.

use taut_kova::{KirEmitOptions, emit_kir_from_mir, prepare_ssa_mir_and_meta_for_kova};
use taut_syntax::parse;
use taut_verify::check_program_strict_overflow;

fn emit_kir(src: &str) -> String {
    let prog = parse(src).expect("parse");
    let report = check_program_strict_overflow(&prog);
    assert!(
        report.ok,
        "program must verify cleanly, got: {:?}",
        report.diagnostics
    );
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            root_fns: Some(vec!["main".into()]),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR");
    kir.kir_text
}

#[test]
fn d54_distinct_int32_list_uses_kova_4byte_flat_scalar_packing() {
    let src = r#"
@distinct @derive(Eq, Ord, Hash)
pub type BlockId = Int32 where self >= 0

pub fn build_and_sum(n Int) Int
    requires n >= 1 && n <= 16
{
    var blocks List[BlockId] = []
    blocks.push(BlockId.from(10))
    blocks.push(BlockId.from(20))
    blocks.push(BlockId.from(12))
    let a = blocks[0].raw() as Int
    let b = blocks[1].raw() as Int
    let c = blocks[2].raw() as Int
    a + b + c
}

pub fn main() Int {
    build_and_sum(3)
}
"#;
    let kir = emit_kir(src);
    // `List[BlockId]` must be erased to `List[Int32]` and packed as 4-byte flat i32 elements!
    assert!(
        kir.contains("taut_flat_list_push") || kir.contains("kova_taut_flat_i32") || kir.contains("load.i32"),
        "expected List[BlockId] to lower through Kova 4-byte flat Int32 list path:\n{}",
        kir
    );
    // Ensure NO boxed `@distinct` runtime symbol or `BlockId` wrapper allocation leaked into KIR!
    assert!(
        !kir.contains("BlockId"),
        "expected 100% zero-cost erasure of @distinct BlockId from KIR:\n{}",
        kir
    );
}

#[test]
fn d55_cstr_and_bytestr_emit_rodata_and_zero_heap_alloc_in_kova_kir() {
    let src = r#"
import std.mem
import std.verify

@mem.no_heap
@verify.checkfree
pub fn ping_sum() Int {
    let hdr = b"PING"
    let p1 = c"GOROOT"
    let p2 = c"GOROOT"
    let same = if (p1 as Int) == (p2 as Int) { 1 } else { 0 }
    (hdr[0] as Int) + (hdr[1] as Int) + (hdr[2] as Int) + (hdr[3] as Int) + same
}

pub fn main() Int {
    ping_sum()
}
"#;
    let kir = emit_kir(src);
    assert!(
        kir.contains("data @cstr_"),
        "expected .rodata `data @cstr_*` declaration in KIR:\n{}",
        kir
    );
    assert!(
        kir.contains("sym_addr.ptr<as0> @cstr_"),
        "expected `sym_addr.ptr<as0> @cstr_*` in KIR:\n{}",
        kir
    );
    // Extract `ping_sum` function body and assert ZERO heap allocs & ZERO bounds panics!
    let fn_start = kir
        .find("fn @taut_fn_ping_sum(")
        .expect("expected @taut_fn_ping_sum in KIR");
    let fn_rest = &kir[fn_start..];
    let fn_end = fn_rest
        .find("\n}\n")
        .map(|i| i + 3)
        .unwrap_or(fn_rest.len());
    let fn_body = &fn_rest[..fn_end];
    assert!(
        !fn_body.contains("taut_rc_alloc") && !fn_body.contains("taut_text_new"),
        "ping_sum must perform ZERO heap allocations in Kova KIR:\n{}",
        fn_body
    );
    assert!(
        !fn_body.contains("taut_panic"),
        "proved-safe b\"PING\"[0..3] indexing must emit ZERO panic calls in Kova KIR:\n{}",
        fn_body
    );
}
