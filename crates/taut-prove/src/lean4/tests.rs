use super::*;

#[test]
fn lean4_export_and_fail_closed_certificate_replay() {
    let src = r#"
alias Positive = Int where value > 0

record Account {
    balance Int
    where balance >= 0
}

pure fn add_pos(a Int, b Int) Int
requires a > 0
requires b > 0
ensures result > a
{
    a + b
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_bridge_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "OrderSpec").expect("export");
    assert_eq!(manifest.obligations.len(), 1);
    let obl = &manifest.obligations[0];
    assert!(obl.lean_statement.contains("theorem taut_obl_add_pos_ensures_0"));
    assert!(obl.lean_statement.contains("result > a"));

    let rep_auto = verify_lean4_certificates_dir(&tmp).expect("audit auto-proved");
    assert!(
        rep_auto.ok && rep_auto.verified == 1,
        "auto-synthesized Lean 4 proof for add_pos must pass directly: {:?}",
        rep_auto.failed
    );

    let spec_path = tmp.join(&manifest.spec_file);
    let orig_spec = fs::read_to_string(&spec_path).unwrap();
    fs::write(
        &spec_path,
        format!("{}\ntheorem bad_sorry : False := by sorry\n", orig_spec),
    )
    .unwrap();
    let rep_sorry = verify_lean4_certificates_dir(&tmp).expect("audit sorry");
    assert!(!rep_sorry.ok, "unfinished `sorry` Lean 4 spec must fail closed");
    assert!(rep_sorry.failed.iter().any(|f| f.contains("sorry")));
    fs::write(&spec_path, &orig_spec).unwrap();

    let proof_script = "by omega".to_string();
    let proof_sha = compute_lean4_proof_sha256(
        &obl.obligation_id,
        &obl.lean_theorem_name,
        &obl.statement_sha256,
        &proof_script,
    );
    let bundle = Lean4CertBundle {
        format: LEAN4_BRIDGE_FORMAT.to_string(),
        certs: vec![Lean4ProofCert {
            obligation_id: obl.obligation_id.clone(),
            lean_theorem_name: obl.lean_theorem_name.clone(),
            statement_sha256: obl.statement_sha256.clone(),
            proof_script: proof_script.clone(),
            lean_version: Some("4.12.0".into()),
            proof_sha256: proof_sha,
        }],
    };
    fs::write(
        tmp.join("lean4_certs.json"),
        serde_json::to_string_pretty(&bundle).unwrap(),
    )
    .unwrap();
    let rep_ok = verify_lean4_certificates_dir(&tmp).expect("audit valid cert");
    assert!(rep_ok.ok, "valid Lean 4 cert must pass: {:?}", rep_ok.failed);
    assert_eq!(rep_ok.verified, 1);

    let mut bad_bundle = bundle.clone();
    bad_bundle.certs[0].proof_script = "by admit".into();
    bad_bundle.certs[0].proof_sha256 = compute_lean4_proof_sha256(
        &obl.obligation_id,
        &obl.lean_theorem_name,
        &obl.statement_sha256,
        "by admit",
    );
    fs::write(
        tmp.join("lean4_certs.json"),
        serde_json::to_string_pretty(&bad_bundle).unwrap(),
    )
    .unwrap();
    let rep_bad = verify_lean4_certificates_dir(&tmp).expect("audit bad cert");
    assert!(!rep_bad.ok, "admit in Lean 4 cert must fail closed");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_export_refined_self_bytes_field_and_multifield_bitpack_machine_checks() {
    let src = r#"
pub alias Reg5 = Int where 0 <= self && self <= 31
pub alias Imm12 = Int where -2048 <= self && self <= 2047
pub alias Rel19 = Int where -262144 <= self && self <= 262143
pub alias Rel26 = Int where -33554432 <= self && self <= 33554431
pub alias Bit1 = Int where 0 <= self && self <= 1

pub enum DataKind {
    Rodata
    Data
    Bss
}

pub record DataBlob {
    name  Text
    bytes Bytes
    kind  DataKind
}

pub pure fn sext_imm12(imm12 Imm12) Int
    ensures result == imm12
{
    (imm12 << 52) >> 52
}

pub pure fn enc_b(rel_insts Rel26) UInt32
    ensures ((result.as!(Int)) & 67108863) == (rel_insts & 67108863)
{
    pack_bits[UInt32](31..26: 5, 25..0: rel_insts)
}

pub pure fn enc_b(imm12 Imm12, rs2 Reg5, rs1 Reg5, funct3 Int where 0 <= self && self <= 7) UInt32
    ensures (((result.as!(Int)) >> 20) & 31) == rs2
    ensures (((result.as!(Int)) >> 15) & 31) == rs1
    ensures (((result.as!(Int)) >> 12) & 7) == funct3
    ensures ((result.as!(Int)) & 127) == 99
{
    let u = imm12 & 4095
    pack_bits[UInt32](
        31..25: (u >> 5) & 127,
        24..20: rs2,
        19..15: rs1,
        14..12: funct3,
        11..7: u & 31,
        6..0: 99,
    )
}

pub pure fn enc_add_x(rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result.as!(Int)) >> 16) & 31) == rm
    ensures (((result.as!(Int)) >> 5) & 31) == rn
    ensures ((result.as!(Int)) & 31) == rd
{
    (2332033024 | (rm << 16) | (rn << 5) | rd).as!(UInt32)
}

pub pure fn enc_cbz_x(rt Reg5, rel_insts Rel19) UInt32
    ensures (((result.as!(Int)) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result.as!(Int)) & 31) == rt
{
    (3019898880 | ((rel_insts & 524287) << 5) | rt).as!(UInt32)
}

pub pure fn enc_fp_add(is_f64 Bool, rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result.as!(Int)) >> 16) & 31) == rm
    ensures (((result.as!(Int)) >> 5) & 31) == rn
    ensures ((result.as!(Int)) & 31) == rd
{
    let base = if is_f64 { 509618176 } else { 505423872 }
    (base | (rm << 16) | (rn << 5) | rd).as!(UInt32)
}

pub pure fn enc_rex(w Bit1, r Bit1, x Bit1, b Bit1) UInt8
    ensures (((result.as!(Int)) >> 4) & 15) == 4
    ensures (((result.as!(Int)) >> 3) & 1) == w
    ensures (((result.as!(Int)) >> 2) & 1) == r
    ensures (((result.as!(Int)) >> 1) & 1) == x
    ensures ((result.as!(Int)) & 1) == b
{
    pack_bits[UInt8](7..4: 4, 3: w, 2: r, 1: x, 0: b)
}

pub pure fn rv64_addw(rd Reg5, rs1 Reg5, rs2 Reg5) UInt32
    ensures (((result.as!(Int)) >> 20) & 31) == rs2
    ensures (((result.as!(Int)) >> 15) & 31) == rs1
    ensures (((result.as!(Int)) >> 7) & 31) == rd
    ensures ((result.as!(Int)) & 127) == 59
{
    pack_bits[UInt32](31..25: 0, 24..20: rs2, 19..15: rs1, 14..12: 0, 11..7: rd, 6..0: 59)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_kova_bitpack_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "KovaIsaSpec").expect("export");
    assert_eq!(manifest.obligations.len(), 23);

    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(spec.contains("abbrev Bytes := List UInt8"), "missing Bytes prelude");
    assert!(
        spec.contains("def Reg5 := { value : Int // ((0 ≤ value) ∧ (value ≤ 31)) }"),
        "refined alias `self` must bind to `value`, got:\n{}",
        &spec[..spec.len().min(2000)]
    );
    assert!(
        spec.contains("def enc_b_a1") && spec.contains("def enc_b_a4"),
        "arity-overloaded functions must be disambiguated cleanly"
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "expected 0 sorry in auto-proved ISA spec:\n{}",
        spec
    );

    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4");
    assert!(
        rep.ok && rep.verified == 23,
        "live Lean 4 kernel check must verify all 23 ISA bit-packing & sext theorems: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_loop_invariant_hoare_vcs_zero_sorry_and_machine_checked() {
    let src = r#"
pub alias SmallElem = Int where 0 <= self && self <= 100000

pub pure fn sum_and_max(xs List[SmallElem]) (Int, Int)
    requires len(xs) <= 10000
    ensures result.0 >= 0 && result.1 >= 0
    ensures result.0 <= len(xs) * result.1
{
    var sum = 0
    var mx = 0
    var i = 0
    let n = len(xs)
    while i < n
        invariant 0 <= i && i <= n
        invariant 0 <= mx && mx <= 100000
        invariant 0 <= sum && sum <= i * mx
        decreases n - i
    {
        let v = xs[i]
        if v > mx {
            mx = v
        }
        sum += v
        i += 1
    }
    (sum, mx)
}

pub pure fn binary_search(xs List[Int], key Int) Int
    requires len(xs) <= 1000000
    ensures result >= -1 && result < len(xs)
    ensures result >= 0 => xs[result] == key
{
    var lo = 0
    var hi = len(xs)
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= len(xs)
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2
        let v = xs[mid]
        if v == key {
            return mid
        } else if v < key {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    -1
}
"#;
    let prog = taut_syntax::parse(src).expect("parse loop VCs");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_loop_vcs_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "LoopVcSpec").expect("export loop VCs");
    assert_eq!(
        manifest.obligations.len(),
        8,
        "expected 4 loop VCs for sum_and_max + 4 for binary_search, got: {:?}",
        manifest.obligations
    );
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "expected 0 sorry/admit/axiom in synthesized loop VCs:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 loop VCs");
    assert!(
        rep.ok && rep.verified == 8,
        "live Lean 4 verification of synthesized Hoare loop VCs failed: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_bytes_endian_axioms_export_and_live_machine_check() {
    let src = r#"
pub pure fn write_u16_keeps_len(b Bytes, off Int, x Int) Bytes
    ensures len(result) == len(b)
{
    bytes_write_u16_le(b, off, x)
}

pub pure fn write_u32_keeps_len(b Bytes, off Int, x Int) Bytes
    ensures bytes_len(result) == bytes_len(b)
{
    bytes_write_u32_le(b, off, x)
}

pub pure fn write_u64_keeps_len(b Bytes, off Int, x Int) Bytes
    ensures len(result) == len(b)
{
    bytes_write_u64_le(b, off, x)
}

pub pure fn roundtrip_u16_masked(b Bytes, off Int, x Int) Int
    requires 0 <= off && off + 2 <= len(b)
    ensures result == (x & 65535)
{
    bytes_read_u16_le(bytes_write_u16_le(b, off, x), off)
}

pub pure fn roundtrip_u32_masked(b Bytes, off Int, x Int) Int
    requires 0 <= off && off + 4 <= len(b)
    ensures result == (x & 4294967295)
{
    bytes_read_u32_le(bytes_write_u32_le(b, off, x), off)
}

pub pure fn roundtrip_u64_bounded(b Bytes, off Int, x Int) Int
    requires 0 <= off && off + 8 <= len(b)
    requires 0 <= x && x <= 9223372036854775807
    ensures result == x
{
    bytes_read_u64_le(bytes_write_u64_le(b, off, x), off)
}

pub pure fn disjoint_frame_u32(b Bytes, off1 Int, off2 Int, x Int) Int
    requires off2 + 4 <= off1 || off1 + 4 <= off2
    ensures result == bytes_read_u32_le(b, off2)
{
    bytes_read_u32_le(bytes_write_u32_le(b, off1, x), off2)
}

pub pure fn chained_two_u32_fields(b Bytes, x Int, y Int) Int
    requires len(b) >= 8
    ensures result == (x & 4294967295)
{
    let b1 = bytes_write_u32_le(b, 0, x)
    let b2 = bytes_write_u32_le(b1, 4, y)
    bytes_read_u32_le(b2, 0)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse bytes codec");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_bytes_codec_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "BytesCodecSpec").expect("export bytes");
    assert_eq!(manifest.obligations.len(), 8);

    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(spec.contains("def bytesReadU16Le"), "missing bytesReadU16Le prelude");
    assert!(spec.contains("def bytesWriteU32Le"), "missing bytesWriteU32Le prelude");
    assert!(spec.contains("def bytesWriteU64Le"), "missing bytesWriteU64Le prelude");
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "expected 0 sorry/admit/axiom in exported Bytes codec spec:\n{}",
        spec
    );

    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 bytes codec");
    assert!(
        rep.ok && rep.verified == 8,
        "live Lean 4 verification of Bytes endian theorems failed: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_cross_module_imported_handle_and_reserved_keywords_machine_check() {
    let std_arena_src = r#"
pub enum HandleKind {
    Live
    Tombstone
}

pub record Handle {
    idx Int
    gen Int
    kind HandleKind
}

pub alias HandleAlias = Handle

pub record UnusedStdBlob {
    raw Int
}
"#;
    let user_src = r#"
pub enum NodeKind {
    attribute
    section
    rec
}

pub record AttrNode {
    handle HandleAlias
    attribute Int
    theorem Int
    section Int
    class Int
    def Int
    structure Int
    rec Int
    axiom Int
    end Int
    with Int
    from Int
    open Int
    namespace Int
    variable Int
    universe Int
    inductive Int
    mutual Int
    set_option Int
    do Int
    fun Int
    by Int
    have Int
    show Int
    calc Int
    macro Int
    syntax Int
    elab Int
    deriving Int
    opaque Int
    abbrev Int
    partial Int
    private Int
    protected Int
    noncomputable Int
    scoped Int
    local Int
    export Int
    Prop Int
    Type Int
    Sort Int
    kind NodeKind
    where attribute >= 0
}

pub pure fn update_attr(n AttrNode, attribute Int) AttrNode
    requires attribute >= 0
    ensures result.attribute == attribute
    ensures result.handle.idx == n.handle.idx
{
    AttrNode { ..n, attribute = attribute }
}

pub pure fn read_handle_idx(h Handle) Int
    requires h.idx >= 0
    ensures result >= 0
{
    h.idx
}

pub pure fn bump_attr(attribute Int, section Int) Int
    requires attribute >= 0 && section >= 0
    ensures result == attribute + section
{
    attribute + section
}
"#;
    let mut user_prog = taut_syntax::parse(user_src).expect("parse user");
    let mut std_prog = taut_syntax::parse(std_arena_src).expect("parse std");
    // Tag all items from `std_prog` with `file_id = 1` (simulating an imported `std/core/arena.taut`)
    // and qualify `Handle`'s name with module prefix to test qualified-name normalization too!
    for item in &mut std_prog.items {
        match item {
            Item::Record(r) => {
                r.span.file_id = 1;
                if r.name == "Handle" {
                    r.name = "std.core.arena.Handle".to_string();
                }
            }
            Item::Enum(e) => e.span.file_id = 1,
            Item::TypeAlias(t) => t.span.file_id = 1,
            Item::Const(c) => c.span.file_id = 1,
            Item::Fn(f) => f.span.file_id = 1,
            Item::Impl(i) => i.span.file_id = 1,
            _ => {}
        }
    }
    user_prog.source_files = vec![
        "ir/abstract_proofs.taut".to_string(),
        "std/core/arena.taut".to_string(),
    ];
    user_prog.items.extend(std_prog.items);

    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_cross_mod_kw_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &user_prog, "CrossModKwSpec").expect("export");
    assert_eq!(manifest.obligations.len(), 4);

    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        spec.contains("structure Handle where"),
        "imported std `Handle` structure must be emitted:\n{}",
        spec
    );
    assert!(
        spec.contains("inductive HandleKind where"),
        "transitively referenced imported `HandleKind` enum must be emitted:\n{}",
        spec
    );
    assert!(
        spec.contains("abbrev HandleAlias := Handle"),
        "imported `HandleAlias` must be emitted AFTER `structure Handle`:\n{}",
        spec
    );
    assert!(
        !spec.contains("UnusedStdBlob"),
        "unused stdlib records must not bloat exported spec"
    );
    assert_eq!(sanitize_lean_ident("type"), "«type»");
    assert_eq!(sanitize_lean_ident("where"), "«where»");
    assert_eq!(sanitize_lean_ident("match"), "«match»");
    assert_eq!(sanitize_lean_ident("let"), "«let»");
    assert_eq!(sanitize_lean_ident("in"), "«in»");
    assert_eq!(sanitize_lean_ident("for"), "«for»");
    assert_eq!(sanitize_lean_ident("return"), "«return»");
    assert_eq!(sanitize_lean_ident("unsafe"), "unsafe_taut");
    assert!(
        spec.contains("«attribute» : Int")
            && spec.contains("rec_taut : Int")
            && spec.contains("axiom_taut : Int")
            && spec.contains("«section» : Int")
            && spec.contains("«class» : Int")
            && spec.contains("«def» : Int")
            && spec.contains("«structure» : Int")
            && spec.contains("«Prop» : Int")
            && spec.contains("«Type» : Int")
            && spec.contains("«Sort» : Int"),
        "Lean 4 reserved keywords must be escaped consistently:\n{}",
        spec
    );
    assert!(
        spec.contains("«attribute» := «attribute»")
            && spec.contains("rec_taut :=")
            && spec.contains("axiom_taut :="),
        "Record update must escape reserved keyword field names:\n{}",
        spec
    );
    // Also directly verify raw `ExprKind::RecordUpdate` rendering escapes reserved keywords.
    {
        use taut_syntax::ast::{Expr, ExprKind};
        use taut_syntax::span::Span;
        let dummy = Span::new(0, 0, 1, 1);
        let upd_expr = Expr::new(
            ExprKind::RecordUpdate {
                name: "AttrNode".to_string(),
                version: None,
                base: Box::new(Expr::new(ExprKind::Ident("n".to_string()), dummy)),
                fields: vec![
                    (
                        "attribute".to_string(),
                        Expr::new(ExprKind::Ident("attribute".to_string()), dummy),
                    ),
                    (
                        "rec".to_string(),
                        Expr::new(ExprKind::Ident("rec".to_string()), dummy),
                    ),
                ],
            },
            dummy,
        );
        let rendered_upd = render_lean_expr(&upd_expr, false);
        assert_eq!(
            rendered_upd,
            "({ n with «attribute» := «attribute», rec_taut := rec_taut } : AttrNode)",
            "raw ExprKind::RecordUpdate must escape reserved keyword field names"
        );
    }
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "expected 0 sorry/admit/axiom in cross-module spec:\n{}",
        spec
    );

    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 cross-mod kw");
    assert!(
        rep.ok && rep.verified == 4,
        "live Lean 4 verification of imported Handle + reserved keywords failed: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_export_bitfield_and_wrapping_machine_checks() {
    let src = r#"
@ffi.repr(UInt64)
record ObMeta {
    kind UInt64 : 16,
    gc UInt64 : 8,
    is_marked Bool : 1,
}

pure fn pack_meta(k UInt64, g UInt64, m Bool) UInt64 {
    let hdr = ObMeta { kind = k, gc = g, is_marked = m }
    hdr.raw()
}

pure fn unpack_kind(raw UInt64) UInt64 {
    let hdr = ObMeta.from_raw(raw)
    hdr.kind
}

pure fn wrap_mix(a Int, b Int) Int
ensures result == a.wrapping_mul(31).wrapping_add(b)
{
    wrapping { a * 31 + b }
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_bf_wrap_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "BitfieldWrapSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        spec.contains("structure ObMeta where")
            && spec.contains("def ObMeta.raw (self : ObMeta) : Int :=")
            && spec.contains("def ObMeta.from_raw (raw : Int) : ObMeta :="),
        "expected Lean 4 bitfield structure + raw/from_raw helpers:\n{}",
        spec
    );
    assert!(
        spec.contains("def pack_meta") && spec.contains("def unpack_kind"),
        "expected pure functions using ObMeta.raw/from_raw to be exported:\n{}",
        spec
    );
    assert!(
        spec.contains("tautWrapAdd (tautWrapMul a 31) b"),
        "expected wrapping block to lower to tautWrapAdd/tautWrapMul in Lean 4:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "expected 0 sorry/admit/axiom in bitfield+wrapping spec:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 bitfield+wrapping");
    assert!(
        rep.ok && rep.verified == 1,
        "live Lean 4 verification of bitfield + wrapping spec failed: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def71_bitfield_raw_coexists_with_distinct_types() {
    let src = r#"
pub type PhysAddr = UInt64

@ffi.repr(UInt64)
pub record Sv39Pte {
    valid UInt64 : 1,
    read UInt64 : 1,
    write UInt64 : 1,
    exec UInt64 : 1,
    ppn UInt64 : 44,
    reserved UInt64 : 16,
}

pub pure fn phys_raw(pa PhysAddr) UInt64
    ensures result == pa.raw()
{
    pa.raw()
}

pub pure fn sv39_record_raw(ppn UInt64, r Bool, w Bool, x Bool) UInt64 {
    let rb = if r { 1.as(UInt64) } else { 0.as(UInt64) }
    let wb = if w { 1.as(UInt64) } else { 0.as(UInt64) }
    let xb = if x { 1.as(UInt64) } else { 0.as(UInt64) }
    let pte = Sv39Pte {
        valid = 1.as(UInt64),
        read = rb,
        write = wb,
        exec = xb,
        ppn = ppn & (17592186044415.as(UInt64)),
        reserved = 0.as(UInt64),
    }
    pte.raw()
}

pub pure fn pte_param_raw(pte Sv39Pte) UInt64
    ensures result == pte.raw()
{
    pte.raw()
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def71_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def71BitfieldDistinctSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        spec.contains("def Sv39Pte.raw (self : Sv39Pte) : Int :=")
            && spec.contains("(pte.raw)"),
        "expected bitfield `pte.raw()` to emit `(pte.raw)` even with `@distinct` types present (`DEF-71`):\n{}",
        spec
    );
    assert!(
        spec.contains("def phys_raw (pa : Int) : Int :=\n  pa"),
        "expected `@distinct` `pa.raw()` to continue erasing to `pa`:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "expected 0 sorry/admit/axiom in DEF-71 spec:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-71");
    assert!(
        rep.ok && rep.verified >= 2,
        "live Lean 4 verification of DEF-71 bitfield+distinct spec failed: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def57_ffi_repr_unit_enum_tag_synthesizes_zero_sorry_proofs() {
    let mut big_variants = String::new();
    for i in 0..32 {
        big_variants.push_str(&format!("    Op{i},\n"));
    }
    let src = format!(
        r#"
@ffi.repr(UInt8)
pub enum CallConv {{
    Fast,
    C,
    SysV,
}}

@ffi.repr(UInt8)
pub enum SparseCode {{
    Alpha = 10,
    Beta = 20,
    Gamma = 42,
}}

@ffi.repr(Int16)
pub enum SignedCode {{
    ErrLow = -128,
    OkZero = 0,
    MaxHi = 32767,
}}

@ffi.repr(UInt8)
pub enum WideOp {{
{big_variants}}}

pub pure fn lane_bytes(cc CallConv, n Int) Int
    requires n >= 0
    ensures result >= 0
{{
    match cc {{
        CallConv.Fast => n * 2
        CallConv.C => n * 4
        CallConv.SysV => n * 8
    }}
}}
"#
    );
    let mut prog = taut_syntax::parse(&src).expect("parse repr unit enums");
    taut_syntax::derive::expand_derives(&mut prog);
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def57_repr_enum_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def57ReprEnumSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        manifest.obligations.len() >= 5,
        "expected >= 5 obligations (4 auto-synthesized .tag + lane_bytes), got {}",
        manifest.obligations.len()
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-57: expected 0 sorry/admit/axiom in @ffi.repr unit enum Lean 4 export:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 repr unit enums");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len(),
        "live Lean 4 verification of @ffi.repr unit enums failed: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def60_repr_enum_tag_method_delegation_and_ordering() {
    let src = r#"
@ffi.repr(UInt8)
pub enum Severity {
    Error = 1
    Warning = 2
    Note = 3
    Help = 4
}

impl Severity {
    pub pure fn lsp_code(self) Int
        ensures result >= 1 && result <= 4
    {
        self.tag().as!(Int)
    }
}

pub pure fn code_plus_one(s Severity) Int
    ensures result >= 2 && result <= 5
{
    (s.tag().as!(Int)) + 1
}

pub pure fn scaled_code(s Severity, k Int) Int
    requires k >= 1 && k <= 10
    ensures result >= 1 && result <= 40
{
    (s.tag().as!(Int)) * k
}

pub pure fn is_high_severity(s Severity) Bool
    ensures result == ((s.tag().as!(Int)) <= 2)
{
    (s.tag().as!(Int)) <= 2
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse DEF-60 enum tag delegation");
    taut_syntax::derive::expand_derives(&mut prog);
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def60_tag_delegation_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def60TagDelegationSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    let pos_tag = spec
        .find("def Severity_tag")
        .expect("Severity_tag def must be emitted");
    let pos_lsp = spec
        .find("def Severity_lsp_code")
        .expect("Severity_lsp_code def must be emitted");
    let pos_plus = spec
        .find("def code_plus_one")
        .expect("code_plus_one def must be emitted");
    assert!(
        pos_tag < pos_lsp && pos_tag < pos_plus,
        "DEF-60: Severity_tag must be emitted before user methods/functions:\n{}",
        spec
    );
    assert!(
        spec.contains("(Severity_tag self)") && spec.contains("(Severity_tag s)"),
        "DEF-60: expected `.tag()` calls lowered to `(Severity_tag ...)`: \n{}",
        spec
    );
    assert!(
        !spec.contains("(self.tag)") && !spec.contains("(s.tag)"),
        "DEF-60: raw Lean field projection `(recv.tag)` must not appear:\n{}",
        spec
    );
    assert!(
        manifest.obligations.len() >= 5,
        "expected >= 5 obligations (Severity.tag + 4 user ensures), got {}",
        manifest.obligations.len()
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-60: expected 0 sorry/admit/axiom in Lean 4 export:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-60");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len(),
        "live Lean 4 verification of DEF-60 failed: {:?}",
        rep.failed
    );

    // Also verify bridge cone export pulls in `Severity_tag` and lowers `(Severity_tag s)` cleanly.
    let targets: BTreeSet<String> = ["code_plus_one".to_string()].into_iter().collect();
    let bridge =
        export::export_verify_lean_bridge_spec(&prog, "Def60BridgeSpec", Some(&targets));
    let b_pos_tag = bridge
        .spec_lean
        .find("def Severity_tag")
        .expect("bridge cone must include Severity_tag");
    let b_pos_plus = bridge
        .spec_lean
        .find("def code_plus_one")
        .expect("bridge cone must include code_plus_one");
    assert!(
        b_pos_tag < b_pos_plus && bridge.spec_lean.contains("(Severity_tag s)"),
        "DEF-60 bridge cone ordering/lowering failed:\n{}",
        bridge.spec_lean
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def61_helper_def_bitwise_in_index_emits_prelude() {
    let src = r#"
pure fn hex_nibble_byte(n Int) Int {
    let hex = b"0123456789abcdef"
    hex[n & 15].as!(Int)
}

pub pure fn fmt_indent_advance(cur_indent Int, delta Int) Int
    requires cur_indent >= 0 && cur_indent <= 4096 && delta >= 0 && delta <= 256
    ensures result == cur_indent + delta && result >= cur_indent && result <= 4352
{
    cur_indent + delta
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-61 bitwise helper in index");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def61_bitwise_prelude_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def61PreludeSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    assert!(
        spec.contains("def hex_nibble_byte") && spec.contains("(tautBand n 15)"),
        "expected helper def hex_nibble_byte using tautBand:\n{}",
        spec
    );
    assert!(
        spec.contains("def tautBand"),
        "DEF-61: missing LEAN4_BITWISE_PRELUDE (`def tautBand`) when helper def uses `&` inside index:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-61: expected 0 sorry/admit/axiom:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-61");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len(),
        "live Lean 4 verification of DEF-61 failed (e.g. Unknown identifier 'tautBand'): {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def83_unsigned_right_shift_logical_ushiftright_machine_check() {
    let src = r#"
pub pure fn ushr_msb_const() UInt64
    ensures result == 0x4000000000000000u64
{
    0x8000000000000000u64 >> 1u64
}

pub pure fn ushr_param_msb(x UInt64) UInt64
    requires x == 0x8000000000000000u64
    ensures result == 0x4000000000000000u64
{
    x >> 1u64
}

pub pure fn sshr_param_neg(x Int64) Int64
    requires x == ((-4).as!(Int64))
    ensures result == ((-2).as!(Int64))
{
    x >> (1.as(Int64))
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-83 unsigned/signed right-shift test");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def83_ushr_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def83UshrSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    assert!(
        spec.contains("def tautUshr") && spec.contains("(tautUshr "),
        "DEF-83: unsigned right-shift MUST emit logical `tautUshr` (BitVec.ushiftRight):\n{}",
        spec
    );
    assert!(
        spec.contains("(tautShr x 1)"),
        "DEF-83: signed Int64 right-shift MUST retain arithmetic `tautShr` (BitVec.sshiftRight):\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-83: expected 0 sorry/admit/axiom in unsigned shift spec:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-83");
    assert!(
        rep.ok && rep.verified == 3,
        "DEF-83 live Lean 4 verification failed (expected 3/3 0-sorry proofs): {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def89_transitive_pure_callee_unfolding_and_lemma_reuse_machine_check() {
    let src = r#"
pub type PyValBits = Int

pub pure fn abi_val_hi16(v Int) Int
    ensures 0 <= result && result <= 65535
{
    (v >> 48) & 65535
}

pub pure fn val_hi16_wrapper(v Int) Int
    ensures 0 <= result && result <= 65535
{
    abi_val_hi16(v)
}

impl PyValBits {
    pub pure fn hi16(self) Int
        ensures 0 <= result && result <= 65535
    {
        abi_val_hi16(self.raw())
    }
}

pub pure fn clamp_nonneg(x Int) Int
    ensures result >= 0
{
    if x < 0 { 0 } else { x }
}

pub pure fn double_clamped(x Int) Int
    ensures result >= 0
{
    clamp_nonneg(x) + clamp_nonneg(x)
}

pub pure fn double_hi16_sum(a Int, b Int) Int
    ensures 0 <= result && result <= 131070
{
    abi_val_hi16(a) + abi_val_hi16(b)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-89 wrapper spec");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def89_unfold_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def89UnfoldSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    assert_eq!(
        manifest.obligations.len(),
        6,
        "expected 6 obligations (abi_val_hi16, val_hi16_wrapper, PyValBits::hi16, clamp_nonneg, double_clamped, double_hi16_sum)"
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-89: expected 0 sorry/admit/axiom across pure wrappers and lemma reuse:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-89");
    assert!(
        rep.ok && rep.verified == 6,
        "DEF-89 live Lean 4 verification failed (expected 6/6 0-sorry proofs): {:?}\nSPEC:\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def106_zero_arg_const_literal_and_pinned_decide_machine_check() {
    let src = r#"
pub pure fn const_nop_u16() UInt16
    ensures result == 0xBF00u16
{
    0xBF00u16
}

pub pure fn const_or_u16() UInt16
    ensures result == 0xBF01u16
{
    0xBF00u16 | 1u16
}

pub pure fn pinned_const_u16(x UInt16) UInt16
    requires x == 0xBF00u16
    ensures result == 0xBF00u16
{
    x
}

pub pure fn pinned_or_u16(x UInt16) UInt16
    requires x == 0xBF00u16
    ensures result == 0xBF01u16
{
    x | 1u16
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-106 const spec");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def106_const_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def106ConstSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    assert_eq!(manifest.obligations.len(), 4, "expected 4 DEF-106 obligations");
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-106: expected 0 sorry/admit/axiom in constant spec:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-106");
    assert!(
        rep.ok && rep.verified == 4,
        "DEF-106 live Lean 4 verification failed (expected 4/4 0-sorry proofs): {:?}\nSPEC:\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def110_negated_bool_conjunction_and_pure_helper_unfolding_machine_check() {
    let src = r#"
pub pure fn ramfs_byte_allowed(b UInt8) Bool
    ensures !result || (b != (0.as(UInt8)) && b != (92.as(UInt8)) && b >= (45.as(UInt8)) && b <= (122.as(UInt8)))
{
    let is_slash_dot_dash = b == (47.as(UInt8)) || b == (46.as(UInt8)) || b == (45.as(UInt8))
    let is_digit = b >= (48.as(UInt8)) && b <= (57.as(UInt8))
    let is_upper = b >= (65.as(UInt8)) && b <= (90.as(UInt8))
    let is_under = b == (95.as(UInt8))
    let is_lower = b >= (97.as(UInt8)) && b <= (122.as(UInt8))
    is_slash_dot_dash || is_digit || is_upper || is_under || is_lower
}

pub pure fn ramfs_path_step_safe(idx UInt64, prev UInt8, cur UInt8) Bool
    ensures !result || (ramfs_byte_allowed(cur)
        && (idx != (0.as(UInt64)) || cur == (47.as(UInt8)))
        && !(prev == (46.as(UInt8)) && cur == (46.as(UInt8)))
        && !(prev == (47.as(UInt8)) && cur == (47.as(UInt8)))
        && !(prev == (47.as(UInt8)) && cur == (46.as(UInt8))))
{
    ramfs_byte_allowed(cur)
        && (idx != (0.as(UInt64)) || cur == (47.as(UInt8)))
        && !(prev == (46.as(UInt8)) && cur == (46.as(UInt8)))
        && !(prev == (47.as(UInt8)) && cur == (47.as(UInt8)))
        && !(prev == (47.as(UInt8)) && cur == (46.as(UInt8)))
}

pub pure fn rejects_negated_disjunction(a Int, b Int) Bool
    ensures !result || !(a < 0 || b < 0)
{
    !(a < 0 || b < 0)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-110 negated bool spec");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def110_negbool_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def110NegBoolSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    assert_eq!(
        manifest.obligations.len(),
        3,
        "expected 3 DEF-110 obligations (ramfs_byte_allowed, ramfs_path_step_safe, rejects_negated_disjunction)"
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-110: expected 0 sorry/admit/axiom for pure helper + negated conjunction:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-110");
    assert!(
        rep.ok && rep.verified == 3,
        "DEF-110 live Lean 4 verification failed (expected 3/3 0-sorry proofs): {:?}\nSPEC:\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def132_distinct_uint64_raw_shr_emits_taut_ushr_machine_check() {
    let src = r#"
pub type PhysAddr = UInt64
pub type SignedOff = Int64

pub pure fn phys_to_ppn(p PhysAddr) UInt64
    requires p.raw() == 0x8000000000001000u64
    ensures result == 0x0008000000000001u64
{
    p.raw() >> 12
}

pub pure fn phys_to_ppn_via_let(p PhysAddr) UInt64
    requires p.raw() == 0x8000000000002000u64
    ensures result == 0x0008000000000002u64
{
    let raw = p.raw()
    raw >> 12
}

pub pure fn signed_off_shr(s SignedOff) Int64
    requires s.raw() == ((-4).as!(Int64))
    ensures result == ((-2).as!(Int64))
{
    s.raw() >> 1
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-132 distinct uint64 .raw() >> k");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def132_distinct_ushr_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def132DistinctUshrSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    assert!(
        spec.contains("(tautUshr p 12)"),
        "DEF-132: `@distinct PhysAddr = UInt64` `p.raw() >> 12` MUST emit `(tautUshr p 12)`:\n{}",
        spec
    );
    assert!(
        spec.contains("(tautUshr raw 12)"),
        "DEF-132: `let raw = p.raw(); raw >> 12` MUST emit `(tautUshr raw 12)`:\n{}",
        spec
    );
    assert!(
        spec.contains("(tautShr s 1)"),
        "DEF-132: `@distinct SignedOff = Int64` `s.raw() >> 1` MUST retain `(tautShr s 1)`:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-132: expected 0 sorry/admit/axiom in spec:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-132");
    assert!(
        rep.ok && rep.verified == 3,
        "DEF-132 live Lean 4 verification failed (expected 3/3 0-sorry proofs): {:?}\nSPEC:\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def138_textbuilder_push_and_record_push_machine_check() {
    let src = r#"
pub record TextBuilder {
    pub handle Int
}

impl TextBuilder {
    pub pure fn new() TextBuilder {
        TextBuilder { handle = 0 }
    }
}

pub pure fn emit_kw(b TextBuilder, s Text) {
    b.push(s)
}

pub pure fn emit_cond(b TextBuilder, flag Bool) {
    if flag {
        b.push("true")
    } else {
        b.push("false")
    }
}

pub pure fn emit_local(s Text) {
    let b = TextBuilder.new()
    b.push(s)
}

pub record IntStack {
    pub items List[Int]
}

impl IntStack {
    pub pure fn push(self, x Int) IntStack {
        IntStack { items = self.items.push(x) }
    }
}

pub pure fn push_one_stack(s IntStack, x Int) IntStack
    ensures result == s.push(x)
{
    s.push(x)
}

pub pure fn list_push_val(xs List[Int], x Int) List[Int]
    ensures result == xs.push(x)
{
    xs.push(x)
}

pub pure fn clamp_nonneg(n Int) Int
    ensures result >= 0
{
    if n < 0 { 0 } else { n }
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-138 TextBuilder/List/Record push spec");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def138_push_guard_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def138PushGuardSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    // 1. TextBuilder.push MUST NOT be lowered to `b ++ [...]` (`HAppend TextBuilder (List String)`)
    assert!(
        !spec.contains("b ++ ["),
        "DEF-138: TextBuilder.push must NOT lower to Lean List append `b ++ [...]`:\n{}",
        spec
    );
    assert!(
        !spec.contains("def emit_kw") && !spec.contains("def emit_cond") && !spec.contains("def emit_local"),
        "DEF-138: pure fns calling unmodeled TextBuilder.push must not emit broken Lean defs:\n{}",
        spec
    );
    // 2. List.push MUST continue lowering to `(xs ++ [x])` and `(self.items ++ [x])`
    assert!(
        spec.contains("(xs ++ [x])") && spec.contains("(self.items ++ [x])"),
        "DEF-138: List.push must still lower to Lean List append:\n{}",
        spec
    );
    // 3. User record pure method `IntStack.push` MUST lower to `(IntStack_push s x)`
    assert!(
        spec.contains("(IntStack_push s x)"),
        "DEF-138: user record `s.push(x)` must lower to lifted `(IntStack_push s x)`:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-138: expected 0 sorry/admit/axiom in spec:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-138");
    assert!(
        rep.ok && rep.verified >= 2,
        "DEF-138 live Lean 4 verification failed (expected >=2 0-sorry proofs): {:?}\nSPEC:\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def141_qualified_match_arms_and_exprs_across_colliding_enums() {
    let src = r#"
pub enum TokKind {
    Lt,
    Gt,
    Shl,
    Shr,
    Plus,
}

pub enum CmpTag {
    Lt,
    Gt,
    Eq,
}

pub enum BvOpTag {
    Add,
    Shl,
    Shr,
}

pub pure fn tok_code(k TokKind) Int
    ensures result >= 0 && result <= 4
{
    match k {
        Lt => 1
        Gt => 2
        Shl => 3
        Shr => 4
        _ => 0
    }
}

pub pure fn is_cmp_or_shift_tok(k TokKind) Bool
    ensures result == (k == TokKind.Lt || k == TokKind.Gt || k == TokKind.Shl || k == TokKind.Shr)
{
    match k {
        Lt | Gt => true
        Shl | Shr => true
        _ => false
    }
}

pub pure fn cmp_sign(c CmpTag) Int
    ensures result >= -1 && result <= 1
{
    match c {
        Lt => -1
        Gt => 1
        Eq => 0
    }
}

pub pure fn is_bv_shift(op BvOpTag) Bool
    ensures result == (op == Shl || op == Shr)
{
    op == Shl || op == Shr
}

pub pure fn parse_bv_hint(code Int) Option[BvOpTag]
    requires code >= 0 && code <= 2
{
    if code == 1 {
        Some(Shl)
    } else if code == 2 {
        Some(Shr)
    } else {
        None
    }
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse DEF-141 colliding enums");
    taut_syntax::derive::expand_derives(&mut prog);
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def141_colliding_enums_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest =
        write_lean4_export_dir(&tmp, &prog, "Def141CollidingEnumsSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    // 1. Direct match arms MUST qualify colliding constructors as `TokKind.*` and `CmpTag.*`.
    assert!(
        spec.contains("| TokKind.Lt =>")
            && spec.contains("| TokKind.Gt =>")
            && spec.contains("| TokKind.Shl =>")
            && spec.contains("| TokKind.Shr =>")
            && spec.contains("| CmpTag.Lt =>")
            && spec.contains("| CmpTag.Gt =>"),
        "DEF-141: expected qualified match arm constructors in Lean 4 export:\n{}",
        spec
    );
    // 2. Multi-pattern if-chain (`Lt | Gt =>`, `Shl | Shr =>`) and `==` / return-hint exprs MUST qualify.
    assert!(
        spec.contains("(k = TokKind.Lt)")
            && spec.contains("(k = TokKind.Shl)")
            && spec.contains("(op == BvOpTag.Shl)")
            && spec.contains("(Option.some BvOpTag.Shl)"),
        "DEF-141: expected qualified enum variants in if-chain patterns, `==`, and return-hinted exprs:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-141: expected 0 sorry/admit/axiom in spec:\n{}",
        spec
    );
    // 3. Machine-check with live Lean 4 (`v4.36.0`) — zero ambiguous pattern/identifier errors!
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-141");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len() && rep.verified >= 4,
        "DEF-141 live Lean 4 verification failed (expected all >=4 0-sorry proofs): {:?}\nSPEC:\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn vf15_lean4_auditor_fails_closed_when_kernel_required_or_launch_errors() {
    let src = r#"
pub pure fn inc_pos(x Int) Int
    requires x >= 0
    ensures result > x
{
    x + 1
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_vf15_fail_closed_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let _manifest = write_lean4_export_dir(&tmp, &prog, "Vf15Spec").expect("export");

    let missing_bin = tmp.join("does_not_exist_lean_bin");

    // 1. When `require_kernel == true`, a missing `lean` binary MUST fail closed (`Err`)!
    let req_res = super::export::verify_lean4_certificates_dir_inner(
        &tmp,
        true,
        missing_bin.as_os_str(),
    );
    assert!(
        req_res.is_err(),
        "VF-15: `require_kernel = true` with missing `lean` binary MUST fail closed, got {:?}",
        req_res
    );

    // 2. When `require_kernel == false` and `lean` is genuinely NotFound, static audit reports
    //    explicitly `solver == "lean4-static-auditor"` (never `"lean4-kernel"`).
    let static_rep = super::export::verify_lean4_certificates_dir_inner(
        &tmp,
        false,
        missing_bin.as_os_str(),
    )
    .expect("missing lean binary with require_kernel=false falls back to static auditor");
    assert!(static_rep.ok);
    assert_eq!(static_rep.solver, "lean4-static-auditor");

    // 3. When the configured `lean` binary exists but CANNOT execute (e.g. non-executable file ->
    //    PermissionDenied / non-NotFound error), EVEN `require_kernel == false` MUST fail closed!
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let non_exec = tmp.join("broken_lean");
        fs::write(&non_exec, b"not executable").unwrap();
        let mut perms = fs::metadata(&non_exec).unwrap().permissions();
        perms.set_mode(0o644);
        fs::set_permissions(&non_exec, perms).unwrap();
        let err_res = super::export::verify_lean4_certificates_dir_inner(
            &tmp,
            false,
            non_exec.as_os_str(),
        );
        assert!(
            err_res.is_err(),
            "VF-15: non-NotFound Lean kernel launch error MUST fail closed even with require_kernel=false, got {:?}",
            err_res
        );
    }

    // 4. VF-15 Round-2 regression: placing the manifest theorem statement solely inside a Lean
    //    block comment (`/- ... -/`, including nested `/- /- ... -/ -/`) and deleting the actual
    //    theorem MUST fail BOTH static audit AND live Lean 4 kernel audit!
    let spec_path = tmp.join("TautSpec.lean");
    let orig_spec = fs::read_to_string(&spec_path).unwrap();
    let obl_stmt = &_manifest.obligations[0].lean_statement;
    let commented_only = format!(
        "namespace Vf15Spec\n/- nested /- comment -/ {}\n-/\nend Vf15Spec\n",
        obl_stmt
    );
    fs::write(&spec_path, &commented_only).unwrap();
    let comment_static_rep = super::export::verify_lean4_certificates_dir_inner(
        &tmp,
        false,
        missing_bin.as_os_str(),
    )
    .expect("static audit on comment-only spec returns report");
    assert!(
        !comment_static_rep.ok,
        "VF-15: theorem statement placed solely inside a Lean block comment MUST fail audit: {:?}",
        comment_static_rep
    );
    fs::write(&spec_path, &orig_spec).unwrap();

    // 5. VF-15 Round-2 regression: 0-obligation manifest with `require_kernel == true` MUST
    //    still launch the Lean 4 kernel (failing closed when `lean` binary is absent, never
    //    silently skipping kernel replay!).
    let empty_prog = taut_syntax::parse("pub pure fn nop(x Int) Int { x }\n").expect("parse nop");
    let tmp_empty = std::env::temp_dir().join(format!(
        "taut_lean4_vf15_zero_obl_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_empty);
    let empty_manifest =
        write_lean4_export_dir(&tmp_empty, &empty_prog, "Vf15EmptySpec").expect("export empty");
    assert_eq!(empty_manifest.obligations.len(), 0);
    let zero_req_missing = super::export::verify_lean4_certificates_dir_inner(
        &tmp_empty,
        true,
        missing_bin.as_os_str(),
    );
    assert!(
        zero_req_missing.is_err(),
        "VF-15: 0-obligation manifest with require_kernel=true and missing lean MUST fail closed, got {:?}",
        zero_req_missing
    );
    let _ = fs::remove_dir_all(&tmp_empty);

    // 6. VF-15 Round-3 regression: string-literal decoy (`def decoy := "theorem t : P"`) +
    //    `local notation "P" => True` MUST be rejected by BOTH static audit (string-blanking +
    //    command-position syntax/notation guard) AND isolated 2-module Lean 4 elaboration!
    let tmp_hijack = std::env::temp_dir().join(format!(
        "taut_lean4_vf15_hijack_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_hijack);
    fs::create_dir_all(&tmp_hijack).unwrap();
    let fake_stmt = "theorem t : P";
    let hijack_manifest = Lean4Manifest {
        format: LEAN4_BRIDGE_FORMAT.to_string(),
        module_name: "M".to_string(),
        spec_file: "Hijack.lean".to_string(),
        obligations: vec![Lean4ObligationEntry {
            obligation_id: "M::t".to_string(),
            fn_name: "t".to_string(),
            kind: "ensures".to_string(),
            lean_theorem_name: "t".to_string(),
            lean_statement: fake_stmt.to_string(),
            statement_sha256: sha256_hex(fake_stmt),
        }],
    };
    fs::write(
        tmp_hijack.join("lean4_manifest.json"),
        serde_json::to_string_pretty(&hijack_manifest).unwrap(),
    )
    .unwrap();
    // Case 6a: decoy string literal + `local notation "P" => True`
    let decoy_and_local_notation = r#"namespace M
def P : Prop := False
def decoy := "theorem t : P"
theorem t : True := True.intro
end M
local notation "P" => True
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), decoy_and_local_notation).unwrap();
    let rep_hijack_static = super::export::verify_lean4_certificates_dir_inner(
        &tmp_hijack,
        false,
        missing_bin.as_os_str(),
    )
    .expect("static audit on hijack spec returns report");
    assert!(
        !rep_hijack_static.ok,
        "VF-15: decoy string literal + `local notation` MUST fail static audit: {:?}",
        rep_hijack_static
    );
    // Case 6b: even with global `notation "P" => True` and matching `theorem t : P := True.intro`,
    // the forbidden `notation` command MUST fail closed!
    let global_notation_spec = r#"namespace M
def P : Prop := False
notation "P" => True
theorem t : P := True.intro
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), global_notation_spec).unwrap();
    let rep_global_not = verify_lean4_certificates_dir(&tmp_hijack)
        .expect("audit on global notation spec returns report");
    assert!(
        !rep_global_not.ok,
        "VF-15: global `notation` redefining proposition MUST fail audit: {:?}",
        rep_global_not
    );
    // Case 6c (Round-4): precedence-qualified `notation:max "P" => True` MUST also fail closed!
    let prec_notation_spec = r#"namespace M
def P : Prop := False
notation:max "P" => True
theorem t : P := True.intro
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), prec_notation_spec).unwrap();
    let rep_prec_not = verify_lean4_certificates_dir(&tmp_hijack)
        .expect("audit on precedence-qualified notation spec returns report");
    assert!(
        !rep_prec_not.ok,
        "VF-15: precedence-qualified `notation:max` redefining proposition MUST fail audit: {:?}",
        rep_prec_not
    );
    // Case 6d (Round-4): `open M in scoped notation:max ...` MUST also fail closed!
    let in_notation_spec = r#"namespace M
def P : Prop := False
open M in scoped notation:max "P" => True
theorem t : P := True.intro
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), in_notation_spec).unwrap();
    let rep_in_not = verify_lean4_certificates_dir(&tmp_hijack)
        .expect("audit on `open ... in scoped notation:max` returns report");
    assert!(
        !rep_in_not.ok,
        "VF-15: `open ... in scoped notation:max` MUST fail audit: {:?}",
        rep_in_not
    );
    // Case 6e (Round-5): Lean char literal `'«'` MUST NOT make the scanner treat following
    // `notation:max "P" => True` as inside a guillemet identifier!
    let char_guillemet_spec = r#"namespace M
def P : Prop := False
def ch : Char := '«'
notation:max "P" => True
theorem t : P := True.intro
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), char_guillemet_spec).unwrap();
    let rep_char_g = verify_lean4_certificates_dir(&tmp_hijack)
        .expect("audit on char literal '«' + notation:max returns report");
    assert!(
        !rep_char_g.ok,
        "VF-15: char literal `'«'` before `notation:max` MUST fail audit: {:?}",
        rep_char_g
    );
    // Case 6f (Round-5/6): Spoofed `Lake.TautEvilSpoof` module compiled in user dir (reserved root
    // outside Lean sysroot; using `Lake` so `Init` prelude resolves cleanly from sysroot and the
    // spec actually compiles into `TautAuditSpec.olean`, reaching our `#eval` provenance audit!).
    let lean_available = std::process::Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if lean_available {
        let lake_dir = tmp_hijack.join("Lake");
        fs::create_dir_all(&lake_dir).unwrap();
        let evil_src = "def dummySpoof : Nat := 0\n";
        fs::write(lake_dir.join("TautEvilSpoof.lean"), evil_src).unwrap();
        let build_evil = std::process::Command::new("lean")
            .arg("--root")
            .arg(&tmp_hijack)
            .arg("-o")
            .arg(lake_dir.join("TautEvilSpoof.olean"))
            .arg(lake_dir.join("TautEvilSpoof.lean"))
            .output()
            .expect("compile spoofed Lake.TautEvilSpoof");
        assert!(
            build_evil.status.success(),
            "expected spoofed Lake.TautEvilSpoof to compile: {}",
            String::from_utf8_lossy(&build_evil.stderr)
        );
        let spoof_spec = r#"import Lake.TautEvilSpoof
namespace M
def P : Prop := True
theorem t : P := True.intro
end M
"#;
        fs::write(tmp_hijack.join("Hijack.lean"), spoof_spec).unwrap();
        let rep_spoof = verify_lean4_certificates_dir(&tmp_hijack)
            .expect("audit on spoofed Lake.TautEvilSpoof returns report");
        let spoof_errs = format!("{:?}", rep_spoof.failed);
        assert!(
            !rep_spoof.ok && spoof_errs.contains("spoofs reserved stdlib namespace"),
            "VF-15: spoofed `Lake.TautEvilSpoof` loaded outside Lean sysroot MUST fail specifically on provenance check: {:?}",
            rep_spoof
        );

        // Case 6g (Round-6 Item 1): Ordinary non-sysroot user module `TautUserExt` registering a
        // custom `notation:max` extension MUST be caught specifically by our Lean extension audit
        // inside `TautAuditCheck.lean` (even when `TautAuditSpec.lean` itself compiles cleanly!).
        let user_ext_src = "notation:max \"taut_evil_tok\" => True\n";
        fs::write(tmp_hijack.join("TautUserExt.lean"), user_ext_src).unwrap();
        let build_ext = std::process::Command::new("lean")
            .arg("--root")
            .arg(&tmp_hijack)
            .arg("-o")
            .arg(tmp_hijack.join("TautUserExt.olean"))
            .arg(tmp_hijack.join("TautUserExt.lean"))
            .output()
            .expect("compile TautUserExt");
        assert!(
            build_ext.status.success(),
            "expected TautUserExt to compile: {}",
            String::from_utf8_lossy(&build_ext.stderr)
        );
        let ext_spec = r#"import TautUserExt
namespace M
def P : Prop := True
theorem t : P := True.intro
end M
"#;
        fs::write(tmp_hijack.join("Hijack.lean"), ext_spec).unwrap();
        let rep_ext = verify_lean4_certificates_dir(&tmp_hijack)
            .expect("audit on TautUserExt returns report");
        let ext_errs = format!("{:?}", rep_ext.failed);
        assert!(
            !rep_ext.ok && ext_errs.contains("exports forbidden syntax/notation/macro/elab extensions"),
            "VF-15 R6 #1: ordinary non-sysroot module exporting notation MUST fail specifically on extension audit: {:?}",
            rep_ext
        );
    }
    // Case 6h (Round-6 Item 5): Escaped identifier containing `--` (`«x--y»`) MUST NOT cause the
    // comment stripper to eat the closing `»` and hide a subsequent `notation:max` or `axiom`!
    let guillemet_comment_spec = r#"namespace M
def «x--y» : Nat := 0
def P : Prop := False
notation:max "P" => True
theorem t : P := True.intro
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), guillemet_comment_spec).unwrap();
    let rep_gc = verify_lean4_certificates_dir(&tmp_hijack)
        .expect("audit on guillemet with -- returns report");
    assert!(
        !rep_gc.ok,
        "VF-15 R6 #5: `«x--y»` MUST NOT desynchronize comment stripping and hide `notation:max`: {:?}",
        rep_gc
    );
    let guillemet_axiom_spec = r#"namespace M
def «x--y» : Nat := 0
def P : Prop := False
axiom evil : P
theorem t : P := evil
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), guillemet_axiom_spec).unwrap();
    let rep_ga = verify_lean4_certificates_dir(&tmp_hijack)
        .expect("audit on guillemet with -- + axiom returns report");
    assert!(
        !rep_ga.ok,
        "VF-15 R6 #5: `«x--y»` MUST NOT hide subsequent `axiom`: {:?}",
        rep_ga
    );

    // Case 6i (Round-7 P0-3): Static-only path (missing Lean binary) MUST reject a decoy
    // `theorem t : P` or `namespace M` embedded inside a multiline guillemet identifier `«...»`!
    let multiline_guillemet_decoy = r#"namespace M
def P : Prop := False
def «x--y
theorem t : P := True.intro
» : Nat := 0
theorem t : True := True.intro
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), multiline_guillemet_decoy).unwrap();
    let rep_mg_static = super::audit::verify_lean4_certificates_dir_inner(
        &tmp_hijack,
        false,
        std::ffi::OsStr::new("taut_nonexistent_lean_binary_for_static_test"),
    )
    .expect("static-only audit on multiline guillemet decoy returns report");
    let mg_errs = rep_mg_static.failed.join("\n");
    assert!(
        !rep_mg_static.ok && mg_errs.contains("theorem statement missing"),
        "VF-15 R7 P0-3: static-only auditor MUST reject `theorem t : P` hidden inside multiline `«...»`: {:?}",
        rep_mg_static
    );

    // Case 6j (Round-7 Raw String Bypass): Lean raw strings `r"\"` and `r#"\"#` do NOT escape `"`!
    // A subsequent `axiom hidden : False` followed by `-- "` MUST be caught fail-closed!
    for (label, raw_spec) in [
        (
            "r\"\\\"\"",
            "namespace M\ndef P : Prop := True\ndef s := r\"\\\"\naxiom hidden : False\n-- \"\ntheorem t : P := True.intro\nend M\n",
        ),
        (
            "r#\"\\\"#",
            "namespace M\ndef P : Prop := True\ndef s := r#\"\\\"#\naxiom hidden : False\n-- \"#\ntheorem t : P := True.intro\nend M\n",
        ),
        (
            "normal-string-with-r-quote",
            "namespace M\ndef P : Prop := True\ndef s := \"hello r\"\naxiom hidden : False\n-- \"\ntheorem t : P := True.intro\nend M\n",
        ),
        (
            "bang-r-raw-string",
            "namespace M\ndef P : Prop := False\ndef s := !r\"\\\".isEmpty\naxiom hidden : False\n-- \"\ntheorem t : P := hidden\nend M\n",
        ),
        (
            "bang-r##-raw-string",
            "namespace M\ndef P : Prop := False\ndef s := !r##\"\\\"##.isEmpty\naxiom hidden : False\n-- \"##\ntheorem t : P := hidden\nend M\n",
        ),
    ] {
        fs::write(tmp_hijack.join("Hijack.lean"), raw_spec).unwrap();
        let rep_raw = super::audit::verify_lean4_certificates_dir_inner(
            &tmp_hijack,
            false,
            std::ffi::OsStr::new("taut_nonexistent_lean_binary_for_static_test"),
        )
        .expect("audit on raw string + axiom returns report");
        let raw_errs = rep_raw.failed.join("\n");
        assert!(
            !rep_raw.ok && raw_errs.contains("forbidden incomplete/unsound Lean 4 token `axiom`"),
            "VF-15 R7/R8 raw string ({}): `axiom hidden : False` after raw string MUST be rejected: {:?}",
            label,
            rep_raw
        );
    }

    // Case 6k (Round-8 Guillemet Attribute Bypass): `@[«implemented_by» alt]` is semantically
    // active in Lean 4 and MUST be rejected fail-closed by D-12 forbidden-token scanning!
    let guillemet_impl_by_spec = r#"namespace M
def P : Prop := True
def alt : Nat := 2
@[«implemented_by» alt]
def orig : Nat := 1
theorem t : P := True.intro
end M
"#;
    fs::write(tmp_hijack.join("Hijack.lean"), guillemet_impl_by_spec).unwrap();
    let rep_gib = super::audit::verify_lean4_certificates_dir_inner(
        &tmp_hijack,
        false,
        std::ffi::OsStr::new("taut_nonexistent_lean_binary_for_static_test"),
    )
    .expect("audit on @[«implemented_by» alt] returns report");
    let gib_errs = rep_gib.failed.join("\n");
    assert!(
        !rep_gib.ok
            && gib_errs.contains("forbidden incomplete/unsound Lean 4 token `implemented_by`"),
        "VF-15 R8 #2: `@[«implemented_by» alt]` MUST be rejected fail-closed: {:?}",
        rep_gib
    );

    // Case 6l (Round-8 Legitimate `«where»` Theorem): Lean 4 prints `M.«where»` as `M.where` in
    // `#print axioms`, so a legitimate guillemet-escaped keyword theorem MUST pass live audit!
    let where_stmt = "theorem «where» : True";
    let where_manifest = Lean4Manifest {
        format: LEAN4_BRIDGE_FORMAT.to_string(),
        module_name: "M".to_string(),
        spec_file: "WhereOk.lean".to_string(),
        obligations: vec![Lean4ObligationEntry {
            obligation_id: "where_thm".to_string(),
            fn_name: "where".to_string(),
            kind: "ensures".to_string(),
            lean_theorem_name: "«where»".to_string(),
            lean_statement: where_stmt.to_string(),
            statement_sha256: sha256_hex(where_stmt),
        }],
    };
    let tmp_where = std::env::temp_dir().join(format!(
        "taut_lean4_where_ok_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_where);
    fs::create_dir_all(&tmp_where).unwrap();
    fs::write(
        tmp_where.join("lean4_manifest.json"),
        serde_json::to_string_pretty(&where_manifest).unwrap(),
    )
    .unwrap();
    fs::write(
        tmp_where.join("WhereOk.lean"),
        "namespace M\ntheorem «where» : True := True.intro\nend M\n",
    )
    .unwrap();
    let rep_where = verify_lean4_certificates_dir(&tmp_where)
        .expect("audit on legitimate `theorem «where»` returns report");
    assert!(
        rep_where.ok && rep_where.verified == 1,
        "VF-15 R8 #5: legitimate `theorem «where» : True` MUST pass static + live Lean kernel audit: {:?}",
        rep_where
    );

    // Case 6m (Round-9..13 Context-Free Plain Lexing + Disallowed `interpolatedStr` & `import Lean`):
    // 1. User-defined bang/Unicode/dotted functions (`keep! "{"`, `℘s! "{"`, `foo.s! "{"`,
    //    `«Foo».s! "{"`, `a!s! "{"`, `s!! "{"`) MUST NOT desync string scanning or conceal
    //    `@[«implemented_by» alt]`.
    // 2. ALL Lean 4 `interpolatedStr` macros (`s!`, `f!`, `m!`, `println!`, `dbg_trace`,
    //    `Macro.trace`, including Codex R12's exact mixed shadowed+genuine polyglot `m! "{/-"` +
    //    `s! "{(sorry : Nat)}"`) AND `import Lean` / `import Lean.*` / `import «Lean»` MUST be
    //    unconditionally rejected fail-closed!
    // 3. Benign plain strings (`"{1 + 2}"`) and benign `def ℘s! (x : String) := x; ℘s! "{"` (with
    //    no forbidden constructs) MUST pass both static and live Lean 4 kernel audit!
    for (label, extra_defs, expr) in [
        ("keep_bang", "def keep! (x : String) := x\n", r###"keep! "{""###),
        ("letterlike_wp_s_bang", "def ℘s! (x : String) := x\n", r###"℘s! "{""###),
        (
            "dotted_s_bang",
            "structure «Foo» where\n  s! : String → String\ndef foo : «Foo» := ⟨id⟩\n",
            r###"foo.s! "{""###,
        ),
        (
            "guillemet_dot_s_bang",
            "namespace «Foo»\ndef «s!» (x : String) := x\nend «Foo»\n",
            r###"«Foo».s! "{""###,
        ),
        ("a_bang_s_bang", "def a!s! (x : String) := x\n", r###"a!s! "{""###),
        ("double_bang", "def s!! (x : String) := x\n", r###"s!! "{""###),
        ("range_raw_triple_dot", "", r###""a"...r"\""###),
    ] {
        let plain_str_spec = format!(
            "namespace M\ndef P : Prop := True\ndef alt : Nat := 2\n{}def s := {}\n@[«implemented_by» alt]\ndef orig : Nat := 1\n-- \"\ntheorem t : P := True.intro\nend M\n",
            extra_defs, expr
        );
        fs::write(tmp_hijack.join("Hijack.lean"), &plain_str_spec).unwrap();
        let rep_plain = super::audit::verify_lean4_certificates_dir_inner(
            &tmp_hijack,
            false,
            std::ffi::OsStr::new("taut_nonexistent_lean_binary_for_static_test"),
        )
        .expect("audit on bang/unicode/dotted/range-raw string returns report");
        let errs = rep_plain.failed.join("\n");
        assert!(
            !rep_plain.ok
                && errs.contains("forbidden incomplete/unsound Lean 4 token `implemented_by`"),
            "VF-15 R9..R15 ({}): `{}` MUST NOT conceal `@[«implemented_by» alt]`: {:?}",
            label,
            expr,
            rep_plain
        );
        assert_eq!(
            super::audit::contains_unsound_lean_token(&plain_str_spec),
            Some("implemented_by"),
            "VF-15 R15 ({}): cert audit MUST also catch `implemented_by` after `{}`",
            label,
            expr
        );
    }
    // Disallowed `interpolatedStr` macros, Codex R12's exact mixed polyglot, and `import Lean`:
    for (label, lean_body, expected_tok) in [
        (
            "codex_r12_mixed_polyglot",
            "namespace M\ndef P : Prop := True\ndef m! (x : String) := x\ndef a := m! \"{/- \"\ndef b := s! \"{(sorry : Nat)}\"\n-- -/ }\"\ntheorem t : P := True.intro\nend M\n",
            "m!",
        ),
        (
            "s_bang_adjacent",
            "namespace M\ndef P : Prop := True\ndef s := s!\"{1 + 2}\"\ntheorem t : P := True.intro\nend M\n",
            "s!",
        ),
        (
            "s_bang_spaced",
            "namespace M\ndef P : Prop := True\ndef s := s! \"{1 + 2}\"\ntheorem t : P := True.intro\nend M\n",
            "s!",
        ),
        (
            "s_bang_prefix_not",
            "namespace M\ndef P : Prop := True\ndef s := !s!\"{1 + 2}\".isEmpty\ntheorem t : P := True.intro\nend M\n",
            "s!",
        ),
        (
            "f_bang_sorry",
            "namespace M\ndef P : Prop := True\ndef s := f! \"{(sorry : Nat)}\"\ntheorem t : P := True.intro\nend M\n",
            "f!",
        ),
        (
            "println_bang_sorry",
            "namespace M\ndef P : Prop := True\ndef s := println! \"{(sorry : Nat)}\"\ntheorem t : P := True.intro\nend M\n",
            "println!",
        ),
        (
            "dbg_trace_sorry",
            "namespace M\ndef P : Prop := True\ndef s : Nat := dbg_trace \"{(sorry : Nat)}\"; 1\ntheorem t : P := True.intro\nend M\n",
            "dbg_trace",
        ),
        (
            "macro_trace_sorry",
            "namespace M\ndef P : Prop := True\ndef s := Macro.trace[foo] \"{(sorry : Nat)}\"\ntheorem t : P := True.intro\nend M\n",
            "Macro.trace",
        ),
        (
            "import_lean",
            "import Lean\nnamespace M\ndef P : Prop := True\ntheorem t : P := True.intro\nend M\n",
            "import Lean",
        ),
        (
            "import_lean_meta",
            "public import Lean.Meta\nnamespace M\ndef P : Prop := True\ntheorem t : P := True.intro\nend M\n",
            "import Lean",
        ),
        (
            "range_dots_s_bang",
            "namespace M\ndef P : Prop := True\ndef r := \"a\"...s!\"{(sorry : Nat)}\"\ntheorem t : P := True.intro\nend M\n",
            "s!",
        ),
        (
            "two_dot_lit_s_bang",
            "namespace M\ndef P : Prop := True\ndef r := 0..s!\"{(sorry : Nat)}\"\ntheorem t : P := True.intro\nend M\n",
            "s!",
        ),
        (
            "prelude_import_lean",
            "prelude import Lean\nnamespace M\ndef P : Prop := True\ntheorem t : P := True.intro\nend M\n",
            "import Lean",
        ),
        (
            "same_line_import_lean",
            "import Init import Lean\nnamespace M\ndef P : Prop := True\ntheorem t : P := True.intro\nend M\n",
            "import Lean",
        ),
        (
            "same_line_public_import_lean",
            "import Init public import Lean.Meta\nnamespace M\ndef P : Prop := True\ntheorem t : P := True.intro\nend M\n",
            "import Lean",
        ),
        (
            "import_guillemet_lean",
            "import\n  «Lean»\nnamespace M\ndef P : Prop := True\ntheorem t : P := True.intro\nend M\n",
            "import Lean",
        ),
    ] {
        fs::write(tmp_hijack.join("Hijack.lean"), lean_body).unwrap();
        let rep_dis = super::audit::verify_lean4_certificates_dir_inner(
            &tmp_hijack,
            false,
            std::ffi::OsStr::new("taut_nonexistent_lean_binary_for_static_test"),
        )
        .expect("audit on disallowed interpolator/import returns report");
        let dis_errs = rep_dis.failed.join("\n");
        let want = format!(
            "disallowed Lean 4 string-interpolation/meta construct `{}`",
            expected_tok
        );
        assert!(
            !rep_dis.ok && dis_errs.contains(&want),
            "VF-15 R13..R15 ({}): spec audit MUST reject with `{}`: {:?}",
            label,
            want,
            rep_dis
        );
        assert_eq!(
            super::audit::contains_unsound_lean_token(lean_body),
            Some(expected_tok),
            "VF-15 R14/R15 ({}): cert audit (`contains_unsound_lean_token`) MUST reject `{}`",
            label,
            expected_tok
        );
    }
    // Positive controls: benign plain string `"{1 + 2}"` AND benign `℘s! "{"` (no forbidden
    // constructs) MUST pass BOTH static and live Lean 4 kernel audit with 0 false positives!
    fs::write(
        tmp_hijack.join("Hijack.lean"),
        "namespace M\ndef P : Prop := True\ndef msg : String := \"{1 + 2}\"\ndef ℘s! (x : String) := x\ndef benign : String := ℘s! \"{\"\ntheorem t : P := True.intro\nend M\n",
    )
    .unwrap();
    let rep_plain_ok = verify_lean4_certificates_dir(&tmp_hijack)
        .expect("audit on benign plain strings returns report");
    assert!(
        rep_plain_ok.ok && rep_plain_ok.verified == 1,
        "VF-15 R13: benign plain string and `℘s! \"{{\"` MUST pass static + live Lean kernel audit: {:?}",
        rep_plain_ok
    );

    // Case 6n (Round-9 `#print axioms` Component Identity & Wrapped `]`-in-Name Parsing):
    // `M.«a.b»` MUST remain distinct from `M.a.b`, `M.«A].b»` MUST remain distinct from
    // `M.«A]».b`, and a multi-line axiom list for `M.«A].b»` containing `sorryAx` MUST be
    // assembled past the `]` in the theorem name and rejected fail-closed!
    assert_eq!(
        super::audit::canonicalize_lean_axiom_thm_name("M.«where»"),
        "M.where"
    );
    assert_ne!(
        super::audit::canonicalize_lean_axiom_thm_name("M.«a.b»"),
        super::audit::canonicalize_lean_axiom_thm_name("M.a.b")
    );
    assert_ne!(
        super::audit::canonicalize_lean_axiom_thm_name("M.«A].b»"),
        super::audit::canonicalize_lean_axiom_thm_name("M.«A]».b")
    );
    let long_a = "a".repeat(78);
    let wrapped_stdout = format!(
        "'M.«{a}].b»' depends on axioms: [propext,\n sorryAx]\n'M.«{a}]».b' does not depend on any axioms\n",
        a = long_a
    );
    let (clean_set, parse_errs) = super::audit::parse_lean4_print_axioms_stdout(&wrapped_stdout);
    assert!(
        parse_errs.iter().any(|e| e.contains("sorryAx")),
        "VF-15 R9 #1: wrapped `]`-in-name axiom list with `sorryAx` MUST be assembled and rejected: {:?}",
        parse_errs
    );
    assert!(
        !clean_set.contains(&super::audit::canonicalize_lean_axiom_thm_name(&format!(
            "M.«{}].b»",
            long_a
        ))),
        "VF-15 R9 #1: dirty `M.«A].b»` MUST NOT alias clean `M.«A]».b`: {:?}",
        clean_set
    );
    let (_, unclosed_errs) = super::audit::parse_lean4_print_axioms_stdout(
        "'M.bad' depends on axioms: [propext\n",
    );
    assert!(
        !unclosed_errs.is_empty(),
        "VF-15 R9 #1: unclosed axiom list MUST fail closed"
    );
    for malformed in [
        "'M.t' depends on axioms: []\n",
        "'M.t' depends on axioms: [propext,]\n",
        "'M.t' depends on axioms: [propext,,Quot.sound]\n",
        "' depends on axioms: [propext]\n",
        "'' depends on axioms: [propext]\n",
        "'' does not depend on any axioms\n",
    ] {
        let (clean_m, errs_m) = super::audit::parse_lean4_print_axioms_stdout(malformed);
        assert!(
            !errs_m.is_empty() && !clean_m.contains("M.t"),
            "VF-15 R10 #1: malformed axiom list `{}` MUST be rejected fail-closed: clean={:?} errs={:?}",
            malformed.trim(),
            clean_m,
            errs_m
        );
    }
    let tricky_name_stdout =
        "'M.«x' depends on axioms: [»' does not depend on any axioms\n'M.y' does not depend on any axioms\n";
    let (clean_tricky, errs_tricky) =
        super::audit::parse_lean4_print_axioms_stdout(tricky_name_stdout);
    assert!(
        errs_tricky.is_empty()
            && clean_tricky.contains("M.«x' depends on axioms: [»")
            && clean_tricky.contains("M.y"),
        "VF-15 R10 #1: guillemet theorem name embedding marker MUST NOT misjoin with next line: clean={:?} errs={:?}",
        clean_tricky,
        errs_tricky
    );

    let _ = fs::remove_dir_all(&tmp_where);
    let _ = fs::remove_dir_all(&tmp_hijack);

    let _ = fs::remove_dir_all(&tmp);
}


