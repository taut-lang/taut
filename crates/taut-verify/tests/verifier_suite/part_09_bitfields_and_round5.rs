use super::*;

    #[test]
    fn kova_p1_oop_push_post_loop_len_eq_n_and_negative_controls() {
        // 1. Positive control: `var xs = []; var i = 0; while i < n { xs.push(...); i += 1 }`
        //    proves `len(xs) == n` directly in L0Fast (zero redundant `if len(xs) == n` guard, 0 L1-Z3!)
        let ok_src = r#"
pub pure fn verify_arena(xs List[Int32], n Int) Int
    requires n >= 0 && len(xs) == n
{
    var sum = 0
    var j = 0
    while j < n {
        sum += xs[j].as!(Int)
        j += 1
    }
    sum
}

pub fn build_while_oop(n Int) Int
    requires n >= 0
{
    var xs List[Int32] = []
    var i = 0
    while i < n {
        xs.push(i.as!(Int32))
        i += 1
    }
    verify_arena(xs, n)
}

pub fn build_for_oop(n Int) Int
    requires n >= 0
{
    var ys List[Int32] = []
    for i in 0..n {
        ys.push(i.as!(Int32))
    }
    verify_arena(ys, n)
}

pub fn straight_line_oop_push() Int {
    var zs List[Int] = []
    zs.push(42)
    zs[0]
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse oop push len==n"));
        assert!(ok_rep.ok, "expected L0Fast proof of post-loop len(xs) == n: {:?}", ok_rep.diagnostics);
        let l1_count = ok_rep.proofs.iter().filter(|p| p.tier == ProofTier::L1Smt).count();
        assert_eq!(
            l1_count, 0,
            "expected 100% L0Fast discharge (0 L1-Z3) for counting OOP push loops, got proofs: {:?}",
            ok_rep.proofs
        );
        assert!(
            ok_rep.proofs.iter().any(|p| p.obligation.contains("zs[...]") && p.obligation.contains("bounds-check elided")),
            "expected straight-line `zs.push(42); zs[0]` bounds-check elision, got: {:?}",
            ok_rep.proofs
        );

        // 2. Negative control: conditional `if ... { xs.push(...) }` MUST NOT falsely prove `len(xs) == n`!
        let bad_cond = r#"
pub pure fn need_exact(xs List[Int], n Int) Int
    requires n >= 0 && len(xs) == n
{
    n
}

pub fn bad_conditional_push(n Int) Int
    requires n >= 0
{
    var xs List[Int] = []
    var i = 0
    while i < n {
        if i % 2 == 0 {
            xs.push(i)
        }
        i += 1
    }
    need_exact(xs, n)
}
"#;
        let bad_rep = check_program(&parse(bad_cond).expect("parse conditional push"));
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0440" || d.code == "E0441"),
            "conditional push inside loop MUST fail closed with E0440/E0441, got: {:?}",
            bad_rep.diagnostics
        );
    }


    #[test]
    fn kova_p2_bv_disjoint_bitor_aarch64_encoding_and_auto_u32_narrowing() {
        // 1. Positive control: AArch64 `ADD Xd, Xn, Xm` encoding with refined `ArmReg` (`0..=31`):
        //    proves bitfield non-overlap `(lhs & rhs) == 0` AND exact `UInt32` fit (`<= 0xFFFF_FFFF`)
        //    100% in L0Fast (0 L1-Z3!) with genuine `BvBoundsUnsat` kernel witnesses!
        let ok_src = r#"
pub alias ArmReg = Int where self >= 0 && self <= 31

pub pure fn bitor_disjoint(a Int, b Int) Int
    requires (a & b) == 0
{
    a | b
}

pub pure fn encode_add_aarch64(rd ArmReg, rn ArmReg, rm ArmReg) UInt32
    ensures ((0x8b000000 | (rm << 16)) & (rn << 5)) == 0
    ensures (((0x8b000000 | (rm << 16)) | (rn << 5)) & rd) == 0
{
    let op = 0x8b000000
    let f_rm = rm << 16
    let f_rn = rn << 5
    let s1 = bitor_disjoint(op, f_rm)
    let s2 = bitor_disjoint(s1, f_rn)
    let inst = bitor_disjoint(s2, rd)
    inst.as!(UInt32)
}

pub pure fn encode_add_inline(rd ArmReg, rn ArmReg, rm ArmReg) UInt32
    ensures ((0x8b000000 | (rm << 16)) & (rn << 5)) == 0
{
    (0x8b000000 | (rm << 16) | (rn << 5) | rd).as!(UInt32)
}

pub pure fn encode_add_int(rd ArmReg, rn ArmReg, rm ArmReg) Int
    ensures result >= 0 && result <= 4294967295
{
    0x8b000000 | (rm << 16) | (rn << 5) | rd
}
"#;
        let prog = parse(ok_src).expect("parse aarch64 bv encoder");
        let _ = taut_prove::smt::begin_proof_recording();
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        let _ = taut_prove::smt::end_proof_recording();
        assert!(rep.ok, "expected AArch64 bitfield encoder to verify cleanly: {:?}", rep.diagnostics);
        let l1_count = rep.proofs.iter().filter(|p| p.tier == ProofTier::L1Smt).count();
        assert_eq!(
            l1_count, 0,
            "expected 100% L0Fast discharge (0 L1-Z3) for disjoint bitfield OR + UInt32 narrowing, got proofs: {:?}",
            rep.proofs
        );
        assert!(
            !rep.infallible_casts.is_empty(),
            "expected `(op | f_rm | f_rn | rd) as UInt32` to be recorded as infallible zero-truncation cast"
        );
        let has_bv_disjoint_kernel = rep.kernel_witnesses.iter().any(|(_, rule)| {
            matches!(
                rule,
                taut_prove::proof_kernel::KernelRule::BvBoundsUnsat {
                    op: taut_prove::proof_kernel::KernelBvOp::BitAnd,
                    out_lo: 0,
                    out_hi: 0,
                    a_mask: Some(_),
                    b_mask: Some(_),
                    ..
                }
            )
        });
        assert!(
            has_bv_disjoint_kernel,
            "expected genuine `BvBoundsUnsat(BitAnd, a_mask, b_mask, out=[0,0])` kernel audit witness, got: {:?}",
            rep.kernel_witnesses
        );

        // 2. Negative control: overlapping bitfields `bitor_disjoint(rm << 4, rd)` (bit 4 collides!) MUST FAIL CLOSED!
        let bad_overlap = r#"
pub alias ArmReg = Int where self >= 0 && self <= 31

pub pure fn bitor_disjoint(a Int, b Int) Int
    requires (a & b) == 0
{
    a | b
}

pub pure fn encode_bad_overlap(rd ArmReg, rm ArmReg) Int {
    bitor_disjoint(rm << 4, rd)
}
"#;
        let bad_rep = check_program(&parse(bad_overlap).expect("parse overlapping bitfield"));
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0440" || d.code == "E0441"),
            "overlapping bitfields `bitor_disjoint(rm << 4, rd)` MUST fail closed with E0440/E0441, got: {:?}",
            bad_rep.diagnostics
        );

        // 3. Negative control: shift overflowing UInt32 (`rm << 28` can reach `31 << 28 > u32::MAX`) MUST FAIL CLOSED!
        let bad_width = r#"
pub alias ArmReg = Int where self >= 0 && self <= 31

pub pure fn encode_bad_width(rd ArmReg, rm ArmReg) Int
    ensures result <= 4294967295
{
    (rm << 28) | rd
}
"#;
        let bad_w_rep = check_program(&parse(bad_width).expect("parse overflowing shift"));
        assert!(
            !bad_w_rep.ok,
            "out-of-UInt32-range bitfield `(rm << 28) | rd` MUST fail `<= u32::MAX` contract!"
        );
    }


    #[test]
    fn kova_p2_linear_record_inout_self_ergonomics_and_negative_controls() {
        let base_decls = r#"
@linear pub record UnsealedBlock {
    id Int
    insts List[Int32]
}

pub record SealedBlock {
    id Int
    count Int
}

impl UnsealedBlock {
    pub fn new(id Int) UnsealedBlock {
        UnsealedBlock { id = id, insts = [] }
    }

    pub fn emit_inst(inout self, op Int32) {
        self.insts.push(op)
    }

    pub fn seal(self) SealedBlock {
        SealedBlock { id = self.id, count = self.insts.len() }
    }
}

pub fn helper_emit(inout b UnsealedBlock, op Int32) {
    b.emit_inst(op)
}
"#;

        // 1. Positive control: chained `inout self` appends + `inout` helper + loop + branch + final `seal(self)`!
        let ok_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn build_pipeline(n Int) SealedBlock
    requires n >= 0 && n <= 100
{
    var b = UnsealedBlock.new(1)
    b.emit_inst(10.as(Int32))
    helper_emit(b, 20.as(Int32))
    for i in 0..n {
        b.emit_inst(i.as!(Int32))
    }
    if n > 5 {
        b.emit_inst(99.as(Int32))
    }
    b.seal()
}
"#
        );
        let ok_rep = check_program(&parse(&ok_src).expect("parse linear inout self positive"));
        assert!(
            ok_rep.ok,
            "expected `linear record` + `inout self` append + `seal(self)` to verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );

        // 2. Negative control A: unconsumed `UnsealedBlock` (forgot `b.seal()`) -> E0821!
        let leak_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_unsealed() Int {
    var b = UnsealedBlock { id = 1, insts = [] }
    b.emit_inst(10.as(Int32))
    1
}
"#
        );
        let leak_rep = check_program(&parse(&leak_src).expect("parse unsealed leak"));
        assert!(
            !leak_rep.ok && leak_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "forgetting `b.seal()` MUST fail with E0821, got: {:?}",
            leak_rep.diagnostics
        );

        // 3. Negative control B: `b.emit_inst(...)` AFTER `b.seal()` (use-after-consume) -> E0821!
        let uac_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_emit_after_seal() SealedBlock {
    var b = UnsealedBlock { id = 1, insts = [] }
    let s = b.seal()
    b.emit_inst(30.as(Int32))
    s
}
"#
        );
        let uac_rep = check_program(&parse(&uac_src).expect("parse emit after seal"));
        assert!(
            !uac_rep.ok && uac_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "calling `b.emit_inst(...)` after `b.seal()` MUST fail with E0821, got: {:?}",
            uac_rep.diagnostics
        );

        // 4. Negative control C: double `b.seal()` -> E0821!
        let dbl_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_double_seal() SealedBlock {
    var b = UnsealedBlock { id = 1, insts = [] }
    let _s1 = b.seal()
    b.seal()
}
"#
        );
        let dbl_rep = check_program(&parse(&dbl_src).expect("parse double seal"));
        assert!(
            !dbl_rep.ok && dbl_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "calling `b.seal()` twice MUST fail with E0821, got: {:?}",
            dbl_rep.diagnostics
        );

        // 5. Negative control D: consuming `b.seal()` inside a loop -> E0821!
        let loop_consume_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_seal_in_loop(n Int) Int
    requires n >= 0 && n <= 10
{
    var b = UnsealedBlock { id = 1, insts = [] }
    for i in 0..n {
        let s = b.seal()
        if s.count < 0 { return 0 }
    }
    0
}
"#
        );
        let loop_rep = check_program(&parse(&loop_consume_src).expect("parse seal in loop"));
        assert!(
            !loop_rep.ok && loop_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "consuming `b.seal()` inside a loop MUST fail with E0821, got: {:?}",
            loop_rep.diagnostics
        );

        // 6. Negative control E: field write `b.id = 9` after `b.seal()` -> E0821!
        let field_uac_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_field_after_seal() SealedBlock {
    var b = UnsealedBlock { id = 1, insts = [] }
    let s = b.seal()
    b.id = 9
    s
}
"#
        );
        let field_rep = check_program(&parse(&field_uac_src).expect("parse field write after seal"));
        assert!(
            !field_rep.ok && field_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "mutating `b.id` after `b.seal()` MUST fail with E0821, got: {:?}",
            field_rep.diagnostics
        );
    }

    #[test]
    fn round4_l0fast_bitfield_tail_let_multisegment_and_negative_controls() {
        let pos_src = r#"
pub alias Nibble = Int where self >= 0 && self < 16
pub alias Reg5 = Int where self >= 0 && self < 32
pub alias U16 = Int where self >= 0 && self < 65536

// Item 2a: Direct anonymous tail expression (no `let w = ...; w` boilerplate)
pub pure fn pack2_tail(hi U16, lo U16) Int
    ensures (result >> 16) == hi
    ensures (result & 65535) == lo
{
    (hi << 16) | lo
}

// Item 2b: Intermediate shifted `let` alias with anonymous tail and early `return`
pub pure fn pack2_let_tail(hi U16, lo U16) Int
    ensures (result >> 16) == hi
    ensures (result & 65535) == lo
{
    let s = hi << 16
    s | lo
}

pub pure fn pack2_early_return(hi U16, lo U16, flag Bool) Int
    ensures (result >> 16) == hi
    ensures (result & 65535) == lo
{
    let s = hi << 16
    if flag {
        return s | lo
    }
    (hi << 16) | lo
}

// Item 3a: Direct 5-field instruction word (Xtensa / RV32 style) with all middle-field extractions
pub pure fn pack5_direct(op2 Nibble, op1 Nibble, r Nibble, s Nibble, t Nibble) Int
    ensures (result >> 20) == op2
    ensures ((result >> 20) & 15) == op2
    ensures ((result >> 16) & 15) == op1
    ensures ((result >> 12) & 15) == r
    ensures ((result & 61440) >> 12) == r
    ensures ((result >> 8) & 15) == s
    ensures ((result >> 4) & 15) == t
    ensures (result & 15) == 0
{
    (op2 << 20) | (op1 << 16) | (r << 12) | (s << 8) | (t << 4)
}

// Item 3b: Incremental `var w = 0; w = w | ...` imperative 5-field accumulation
pub fn pack5_incremental(op2 Nibble, op1 Nibble, r Nibble, s Nibble, t Nibble) Int
    ensures (result >> 20) == op2
    ensures ((result >> 16) & 15) == op1
    ensures ((result >> 12) & 15) == r
    ensures ((result >> 8) & 15) == s
    ensures ((result >> 4) & 15) == t
{
    var w = 0
    w = w | (op2 << 20)
    w = w | (op1 << 16)
    w = w | (r << 12)
    w = w | (s << 8)
    w = w | (t << 4)
    w
}

// Item 3c: AArch64 constant-opcode mix (`0x8b000000 | (rm << 16) | (rn << 5) | rd`) returning UInt32
pub pure fn encode_aarch64_add_roundtrip(rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures ((result >> 16) & 31) == rm
    ensures ((result >> 5) & 31) == rn
    ensures (result & 31) == rd
    ensures (result >> 24) == 0x8b
{
    (0x8b000000 | (rm << 16) | (rn << 5) | rd).as!(UInt32)
}

// Item 3d: Nested pack preserves BOTH outer sub-pack equality and inner sub-field extraction
pub pure fn pack_nested(a Nibble, b Nibble, c Int) Int
    requires c >= 0 && c < 256
    ensures (result >> 8) == ((a << 4) | b) || ((result >> 12) & 15) == a
    ensures ((result >> 12) & 15) == a
    ensures ((result >> 8) & 15) == b
    ensures (result & 255) == c
{
    let p = (a << 4) | b
    (p << 8) | c
}
"#;
        let prog = parse(pos_src).expect("parse round4 positive bitfield suite");
        let _ = taut_prove::smt::begin_proof_recording();
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        let _ = taut_prove::smt::end_proof_recording();
        assert!(
            rep.ok,
            "all round4 bitfield pack/unpack functions must verify cleanly: {:?}",
            rep.diagnostics
        );
        let non_l0: Vec<_> = rep
            .proofs
            .iter()
            .filter(|p| p.tier != ProofTier::L0Fast)
            .collect();
        assert!(
            non_l0.is_empty(),
            "expected 100% L0Fast (0 Z3 fallback) for all multi-segment bitfield proofs, got: {:?}",
            non_l0
        );
        let bv_audits = rep
            .kernel_witnesses
            .iter()
            .filter(|(_, rule)| matches!(rule, taut_prove::proof_kernel::KernelRule::BvBoundsUnsat { .. }))
            .count();
        assert!(
            bv_audits >= 20,
            "expected >= 20 KernelRule::BvBoundsUnsat audits for bitfield extractions, got {}",
            bv_audits
        );

        // Negative control 1: Overlapping bitfields (`op` in 0..32 shifted by 4 overlaps `lo` in 0..32)
        let neg_overlap = r#"
pub pure fn bad_overlap(op Int, lo Int) Int
    requires op >= 0 && op < 32
    requires lo >= 0 && lo < 32
    ensures (result >> 4) == op
{
    (op << 4) | lo
}
"#;
        let rep_overlap = check_program(&parse(neg_overlap).expect("parse neg_overlap"));
        assert!(
            !rep_overlap.ok,
            "overlapping bitfields MUST fail closed, got ok!"
        );

        // Negative control 2: Extraction mask too narrow (`& 7` truncates 4-bit `r` in 0..16)
        let neg_narrow = r#"
pub alias Nibble = Int where self >= 0 && self < 16
pub pure fn bad_narrow_mask(op1 Nibble, r Nibble, s Nibble) Int
    ensures ((result >> 12) & 7) == r
{
    (op1 << 16) | (r << 12) | (s << 8)
}
"#;
        let rep_narrow = check_program(&parse(neg_narrow).expect("parse neg_narrow"));
        assert!(
            !rep_narrow.ok,
            "narrow truncating mask `& 7` on 4-bit field MUST fail closed!"
        );

        // Negative control 3: Extraction mask bleeds into upper neighbor (`& 31` reads bit 16 = `op1` LSB)
        let neg_bleed = r#"
pub alias Nibble = Int where self >= 0 && self < 16
pub pure fn bad_wide_mask(op1 Nibble, r Nibble, s Nibble) Int
    ensures ((result >> 12) & 31) == r
{
    (op1 << 16) | (r << 12) | (s << 8)
}
"#;
        let rep_bleed = check_program(&parse(neg_bleed).expect("parse neg_bleed"));
        assert!(
            !rep_bleed.ok,
            "mask bleeding into upper neighbor bit 16 MUST fail closed!"
        );

        // Negative control 4: Mutating a source field after packing MUST invalidate `bit_pack_bindings`
        let neg_mut = r#"
pub alias Nibble = Int where self >= 0 && self < 16
pub fn bad_after_mutation(op1 Nibble, r0 Nibble, s Nibble) Int {
    var r = r0
    let w = (op1 << 16) | (r << 12) | (s << 8)
    r = (r + 1) & 15
    ghost {
        assert ((w >> 12) & 15) == r
    }
    w
}
"#;
        let rep_mut = check_program(&parse(neg_mut).expect("parse neg_mut"));
        assert!(
            !rep_mut.ok,
            "mutating component variable after packing MUST invalidate unpack equality!"
        );

        // Negative control 5 (soundness): Arithmetic/bitwise ops on refined aliases MUST NOT
        // silently propagate the alias predicate onto the result (`a: Nibble` -> `a + 100` is `Int`, NOT `Nibble`).
        let neg_alias_prop = r#"
pub alias Nibble = Int where self >= 0 && self < 16
pub fn bad_alias_arith(a Nibble) Int
    ensures result < 16
{
    let x = a + 100
    x
}
"#;
        let rep_alias = check_program(&parse(neg_alias_prop).expect("parse neg_alias_prop"));
        assert!(
            !rep_alias.ok,
            "arithmetic on refined type alias MUST NOT assume alias predicate on result!"
        );
    }

    #[test]
    fn complete_match_const_patterns_suffixes_control_flow_and_negative_controls() {
        let pos = r#"
pub const OP_ADD Int32 = 1i32
pub const OP_SUB Int32 = 2i32
pub const OP_AND Int32 = 10i32
pub const OP_XOR Int32 = 12i32
pub const TAG_OK Text = "ok"

pub pure fn classify_op(op Int32) Int {
    match op {
        0i32 => 0
        OP_ADD | OP_SUB => 1
        OP_AND..=OP_XOR => 2
        -1i32 => -1
        _ => 99
    }
}

pub pure fn classify_byte(b Int) Int {
    match b {
        b'0'..=b'9' => 1
        b'a'..=b'z' | b'A'..=b'Z' => 2
        _ => 0
    }
}

pub fn unwrap_or_early_return(r Result[Int, Int]) Int {
    let v = match r {
        Ok(x) => x
        Err(e) => return e
    }
    v + 10
}

pub fn loop_break_continue_match(limit Int) Int
    requires limit >= 0 && limit <= 20
{
    var i = 0
    var acc = 0
    while i < limit {
        i = i + 1
        match i {
            3 => continue
            7 => break
            _ => { acc = acc + i }
        }
    }
    acc
}

pub pure fn match_str_const(tag Text) Int {
    match tag {
        TAG_OK => 1
        _ => 0
    }
}
"#;
        let prog = parse(pos).expect("parse complete match positive suite");
        let rep = check_program(&prog);
        assert!(rep.ok, "complete match positive suite failed: {:?}", rep.diagnostics);

        let mir = taut_mir::lower_program_to_mir(&prog);
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(0)]).unwrap(),
            taut_mir::MirValue::Int(0)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(2)]).unwrap(),
            taut_mir::MirValue::Int(1)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(11)]).unwrap(),
            taut_mir::MirValue::Int(2)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(-1)]).unwrap(),
            taut_mir::MirValue::Int(-1)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_byte", &[taut_mir::MirValue::Int(b'5' as i64)])
                .unwrap(),
            taut_mir::MirValue::Int(1)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_byte", &[taut_mir::MirValue::Int(b'Z' as i64)])
                .unwrap(),
            taut_mir::MirValue::Int(2)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "loop_break_continue_match", &[taut_mir::MirValue::Int(10)])
                .unwrap(),
            taut_mir::MirValue::Int(1 + 2 + 4 + 5 + 6)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(
                &mir,
                "match_str_const",
                &[taut_mir::MirValue::Text("ok".into())]
            )
            .unwrap(),
            taut_mir::MirValue::Int(1)
        );

        // Negative control 1: typo in uppercase constant name MUST emit E0303 (not silently catch-all)!
        let neg_typo = r#"
pub const OP_ADD Int32 = 1i32
pub fn bad_const_typo(op Int32) Int {
    match op {
        OP_ADDD => 1
        _ => 0
    }
}
"#;
        let rep_typo = check_program(&parse(neg_typo).expect("parse neg_typo"));
        assert!(
            !rep_typo.ok && rep_typo.diagnostics.iter().any(|d| d.code == "E0303"),
            "typo `OP_ADDD` in match pattern MUST emit E0303, got: {:?}",
            rep_typo.diagnostics
        );

        // Negative control 2: unresolved constant in range pattern MUST fail closed during expansion!
        let neg_range = r#"
pub fn bad_const_range(op Int32) Int {
    match op {
        0..=NO_SUCH_CONST => 1
        _ => 0
    }
}
"#;
        let err_range = parse(neg_range).expect_err("unresolved const range must fail closed");
        assert!(
            err_range.message.contains("unresolved constant"),
            "unexpected error: {}",
            err_range.message
        );
    }

    #[test]
    fn z3_list_bool_indexing_well_sorted_in_not_and_if_and_bindings() {
        let src = r#"
pub fn check_bool_list_z3(visited List[Bool], flags List[Bool], idx Int, ok Bool) Int
    requires idx >= 0 && idx < len(visited) && idx < len(flags)
    ensures result >= 0
{
    var acc = 0
    if !visited[idx] {
        acc = acc + 1
    }
    if visited[idx] && ok {
        acc = acc + 2
    }
    let b = flags[idx]
    if !b || flags[idx] == true {
        acc = acc + 3
    }
    if flags[idx] == ok {
        acc = acc + 4
    }
    acc
}
"#;
        let prog = parse(src).expect("parse bool list z3 test");
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        assert!(
            rep.ok,
            "List[Bool] indexing in !, &&, ||, if, let, == must never trigger Z3 sort mismatch: {:?}",
            rep.diagnostics
        );
        // Also force an L1-Z3 query directly on a non-L0 property involving `!visited[idx]` and `visited[idx]`:
        let src_l1 = r#"
pub pure fn bool_list_l1_tautology(visited List[Bool], i Int) Int
    requires i >= 0 && i < len(visited)
    ensures result == 1
{
    if visited[i] {
        1
    } else if !visited[i] {
        1
    } else {
        0
    }
}
"#;
        let prog_l1 = parse(src_l1).expect("parse bool_list_l1_tautology");
        let rep_l1 = taut_verify::checker::check_program_with_options(&prog_l1, true, true);
        assert!(
            rep_l1.ok,
            "L1 Z3 query on visited[i] / !visited[i] must prove cleanly without Sort mismatch: {:?}",
            rep_l1.diagnostics
        );
    }

    #[test]
    fn l0_bitpack_if_match_branch_join_and_masked_rhs_ensures() {
        let pos_src = r#"
alias Reg5 = Int where self >= 0 && self <= 31
alias Cond4 = Int where self >= 0 && self <= 15

// Item 6a-1: Expression-level `let base = if is_f64 { C1 } else { C2 }` branch join (`m1 & m2`, `p1 | p2`)
pub pure fn enc_fp_add(is_f64 Bool, rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result.as!(Int)) >> 16) & 31) == rm
    ensures (((result.as!(Int)) >> 5) & 31) == rn
    ensures ((result.as!(Int)) & 31) == rd
{
    let base = if is_f64 { 0x1e602800 } else { 0x1e202800 }
    (base | (rm << 16) | (rn << 5) | rd).as!(UInt32)
}

// Item 6a-2: Statement-level `var base = 0; if is_f64 { base = C1 } else { base = C2 }`
pub fn enc_fp_sub_stmt(is_f64 Bool, rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result.as!(Int)) >> 16) & 31) == rm
    ensures (((result.as!(Int)) >> 5) & 31) == rn
    ensures ((result.as!(Int)) & 31) == rd
{
    var base = 0
    if is_f64 {
        base = 0x1e603800
    } else {
        base = 0x1e203800
    }
    (base | (rm << 16) | (rn << 5) | rd).as!(UInt32)
}

// Item 6b-1: Direct masked compound expression on ensures RHS (including negative signed `rel_insts`)
pub pure fn enc_b_cond_direct(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result.as!(Int)) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result.as!(Int)) & 15) == cond
{
    (0x54000000 | ((rel_insts & 524287) << 5) | cond).as!(UInt32)
}

// Item 6b-2: Intermediate `let imm19 = rel_insts & 524287` alias unpacked against `(rel_insts & 524287)`
pub pure fn enc_b_cond_let(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result.as!(Int)) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result.as!(Int)) & 15) == cond
{
    let imm19 = rel_insts & 524287
    (0x54000000 | (imm19 << 5) | cond).as!(UInt32)
}
"#;
        let prog = parse(pos_src).expect("parse item 6 positive bitpack suite");
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        assert!(
            rep.ok,
            "all item 6 bitpack functions must verify cleanly: {:?}",
            rep.diagnostics
        );
        let non_l0: Vec<_> = rep
            .proofs
            .iter()
            .filter(|p| p.tier != ProofTier::L0Fast)
            .collect();
        assert!(
            non_l0.is_empty(),
            "expected 100% L0Fast for branch-joined opcode masks and masked RHS ensures, got: {:?}",
            non_l0
        );

        // Soundness negative control 1: overlapping opcode in else branch clobbers bit 0 of `rd`!
        let neg_overlap = r#"
alias Reg5 = Int where self >= 0 && self <= 31
pub pure fn bad_overlap(is_f64 Bool, rd Reg5, rn Reg5) UInt32
    ensures ((result.as!(Int)) & 31) == rd
{
    let base = if is_f64 { 0x1e602800 } else { 0x1e202801 }
    (base | (rn << 5) | rd).as!(UInt32)
}
"#;
        let rep_neg1 = taut_verify::checker::check_program_with_options(
            &parse(neg_overlap).expect("parse neg_overlap"),
            true,
            true,
        );
        assert!(
            !rep_neg1.ok,
            "overlapping opcode bit 0 in else branch MUST NOT falsely verify!"
        );

        // Soundness negative control 2: wrong shift in masked RHS ensures MUST fail closed!
        let neg_shift = r#"
alias Cond4 = Int where self >= 0 && self <= 15
pub pure fn bad_b_cond_shift(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result.as!(Int)) >> 6) & 524287) == (rel_insts & 524287)
{
    let imm19 = rel_insts & 524287
    (0x54000000 | (imm19 << 5) | cond).as!(UInt32)
}
"#;
        let rep_neg2 = taut_verify::checker::check_program_with_options(
            &parse(neg_shift).expect("parse neg_shift"),
            true,
            true,
        );
        assert!(
            !rep_neg2.ok,
            "wrong shift `>> 6` vs `<< 5` in masked RHS ensures MUST fail closed!"
        );
    }

    #[test]
    fn round5_a5_multistmt_hygienic_quote_expr_macro_penetrates_l0fast_bitpack() {
        let pos_src = r#"
alias Reg5 = Int where self >= 0 && self <= 31
alias Cond4 = Int where self >= 0 && self <= 15

macro a64_fp3_multi(is_f64, c64, c32, rd, rn, rm) {
    quote expr {
        let base = if is_f64 { c64 } else { c32 }
        let hi = rm << 16
        let mid = rn << 5
        (base | hi | mid | rd).as!(UInt32)
    }
}

macro a64_bcond_multi(cond, rel) {
    quote expr {
        let imm19 = rel & 524287
        let shifted = imm19 << 5
        (0x54000000 | shifted | cond).as!(UInt32)
    }
}

pub pure fn enc_fp_add_macro(is_f64 Bool, rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result.as!(Int)) >> 16) & 31) == rm
    ensures (((result.as!(Int)) >> 5) & 31) == rn
    ensures ((result.as!(Int)) & 31) == rd
{
    a64_fp3_multi!(is_f64, 0x1e602800, 0x1e202800, rd, rn, rm)
}

pub pure fn enc_b_cond_macro(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result.as!(Int)) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result.as!(Int)) & 15) == cond
{
    a64_bcond_multi!(cond, rel_insts)
}
"#;
        let prog = parse(pos_src).expect("parse multistmt quote expr macro");
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        assert!(
            rep.ok,
            "multi-statement hygienic quote expr macro must verify cleanly: {:?}",
            rep.diagnostics
        );
        let non_l0: Vec<_> = rep
            .proofs
            .iter()
            .filter(|p| p.tier != ProofTier::L0Fast)
            .collect();
        assert!(
            non_l0.is_empty(),
            "multi-statement quote expr macro MUST discharge 100% in L0Fast (0 Z3), got: {:?}",
            non_l0
        );

        // Soundness negative control: overlapping opcode bit inside macro block MUST fail closed!
        let neg_src = r#"
alias Reg5 = Int where self >= 0 && self <= 31
macro bad_macro(is_f64, rd, rn) {
    quote expr {
        let base = if is_f64 { 0x1e602800 } else { 0x1e202801 }
        (base | (rn << 5) | rd).as!(UInt32)
    }
}
pub pure fn enc_bad(is_f64 Bool, rd Reg5, rn Reg5) UInt32
    ensures ((result.as!(Int)) & 31) == rd
{
    bad_macro!(is_f64, rd, rn)
}
"#;
        let rep_neg = taut_verify::checker::check_program_with_options(
            &parse(neg_src).expect("parse neg macro"),
            true,
            true,
        );
        assert!(
            !rep_neg.ok,
            "overlapping opcode inside multi-statement macro MUST NOT falsely verify!"
        );
    }

    #[test]
    fn scope_leak_undefined_ident_and_field_compound_assign_soundness_matrix() {
        // 1. Positive control: valid sibling loops, valid record field `=`/`+=`/`/=`, `size_of`/`offset_of`,
        //    quantifiers, `result` in `ensures`, and nested record field mutation all verify cleanly.
        let pos_src = r#"
pub enum Color { Red, Blue }
pub record Inner { count Int }
pub record Stats { folded_consts Int, inner Inner, ratio Float }

pub fn valid_sibling_loops_and_fields(inout stats Stats, n Int, d Int) Int
    requires n >= 0 && n <= 10
    requires d != 0
    ensures result >= 0
{
    var i = 0
    while i < n {
        let extra = i + 1
        stats.folded_consts += extra
        i += 1
    }
    var j = 0
    while j < n {
        let extra = j + 2
        stats.inner.count += extra
        j += 1
    }
    stats.folded_consts /= d
    stats.ratio += 1.5
    let _sz = size_of[Stats]()
    let _al = align_of[Stats]()
    let _off = offset_of(Stats, "folded_consts")
    let _c = Color.Red
    var acc = 0
    for k in 0..n invariant acc >= 0 {
        let local_k = k
        acc += local_k
    }
    acc
}
"#;
        let pos_rep = check_program(&parse(pos_src).expect("parse positive matrix"));
        assert!(
            pos_rep.ok,
            "valid sibling loops and field assignments must pass: {:?}",
            pos_rep.diagnostics
        );

        // 2. Negative controls: lexical scope leaks across EVERY block boundary MUST emit E0201!
        let scope_leaks: &[(&str, &str)] = &[
            (
                "sibling_while_loop",
                r#"
pub fn f(n Int) Int {
    var i = 0
    while i < n {
        let extra = i + 1
        i += 1
    }
    var ai = 0
    while ai < extra {
        ai += 1
    }
    ai
}
"#,
            ),
            (
                "sibling_for_loop",
                r#"
pub fn f(n Int) Int {
    for k in 0..n {
        let local_k = k + 1
    }
    local_k
}
"#,
            ),
            (
                "if_branch_leak",
                r#"
pub fn f(flag Bool) Int {
    if flag {
        let inner = 42
    }
    inner
}
"#,
            ),
            (
                "match_arm_leak",
                r#"
pub fn f(x Option[Int]) Int {
    match x {
        Some(v) => { let y = v + 1 }
        None => {}
    }
    y
}
"#,
            ),
            (
                "block_expr_leak",
                r#"
pub fn f() Int {
    { let secret = 7 }
    secret
}
"#,
            ),
            (
                "phase_block_leak",
                r#"
pub record Box1 { v Int }
pub fn f(inout b Box1) Int {
    phase(b) {
        let tmp = 1
        b.v += tmp
    }
    tmp
}
"#,
            ),
            (
                "defer_block_leak",
                r#"
pub fn f() Int {
    defer { let d = 1 }
    d
}
"#,
            ),
            (
                "ghost_block_leak",
                r#"
pub fn f() Int {
    ghost { let g = 1 }
    g
}
"#,
            ),
            (
                "totally_undefined_ident_expr",
                r#"
pub fn f() Int { no_such_var + 1 }
"#,
            ),
            (
                "undefined_ident_assign_and_compound",
                r#"
pub fn f() { no_such_var += 1 }
"#,
            ),
            (
                "undefined_ident_field_assign",
                r#"
pub fn f() { no_such_rec.x += 1 }
"#,
            ),
            (
                "undefined_ident_index_assign",
                r#"
pub fn f() { no_such_list[0] = 1 }
"#,
            ),
            (
                "undefined_ident_in_requires",
                r#"
pub fn f(x Int) Int
    requires phantom > 0
{ x }
"#,
            ),
            (
                "undefined_ident_in_ensures",
                r#"
pub fn f(x Int) Int
    ensures result == phantom
{ x }
"#,
            ),
            (
                "undefined_ident_in_while_invariant",
                r#"
pub fn f(n Int) Int {
    var i = 0
    while i < n invariant phantom >= 0 {
        i += 1
    }
    i
}
"#,
            ),
        ];
        for (label, src) in scope_leaks {
            let rep = check_program(&parse(src).unwrap_or_else(|e| panic!("parse {}: {:?}", label, e)));
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0201"),
                "scope/ident negative control `{}` MUST fail with E0201, got: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 3. Negative controls: unknown fields on direct `=`, compound `op=`, nested `a.b.c += 1`,
        //    non-record field assign, and unknown enum variant MUST emit E0206!
        let bad_fields: &[(&str, &str)] = &[
            (
                "compound_add_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded += 1 }
"#,
            ),
            (
                "compound_sub_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded -= 1 }
"#,
            ),
            (
                "compound_bitor_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded |= 1 }
"#,
            ),
            (
                "plain_set_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded = 1 }
"#,
            ),
            (
                "nested_compound_unknown_field",
                r#"
pub record Inner { ok Int }
pub record Outer { inner Inner }
pub fn f(inout o Outer) { o.inner.missing += 1 }
"#,
            ),
            (
                "non_record_field_assign",
                r#"
pub fn f(inout x Int) { x.foo += 1 }
"#,
            ),
            (
                "unknown_enum_variant",
                r#"
pub enum Color { Red, Blue }
pub fn f() Color { Color.Purple }
"#,
            ),
        ];
        for (label, src) in bad_fields {
            let rep = check_program(&parse(src).unwrap_or_else(|e| panic!("parse {}: {:?}", label, e)));
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0206"),
                "field negative control `{}` MUST fail with E0206, got: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 4. Negative controls: record field type mismatch (`E0205`) & field `/=` div-by-zero (`E0430`)!
        let field_type_err = r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.folded_consts += "bad" }
"#;
        let rep_ty = check_program(&parse(field_type_err).unwrap());
        assert!(
            !rep_ty.ok && rep_ty.diagnostics.iter().any(|d| d.code == "E0205"),
            "field compound type mismatch MUST fail with E0205, got: {:?}",
            rep_ty.diagnostics
        );

        let field_div_zero = r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats, d Int) { stats.folded_consts /= d }
"#;
        let rep_div = check_program(&parse(field_div_zero).unwrap());
        assert!(
            !rep_div.ok && rep_div.diagnostics.iter().any(|d| d.code == "E0430"),
            "unguarded field `/=` MUST fail with E0430, got: {:?}",
            rep_div.diagnostics
        );
    }

    #[test]
    fn standalone_resolve_pass_rejects_unknown_types_record_lits_and_unit_as_int() {
        // 1. Unknown type names across EVERY AST position MUST fail closed with E0201!
        let unknown_types: &[(&str, &str)] = &[
            ("unknown_param_ty", "pub fn f(x NoSuchType) Int { 0 }\n"),
            ("unknown_ret_ty", "pub fn f() NoSuchType { 0 }\n"),
            ("unknown_record_field_ty", "pub record R { x NoSuchType }\n"),
            ("unknown_enum_payload_ty", "pub enum E { A(NoSuchType) }\n"),
            ("unknown_type_alias_base", "pub type Alias = NoSuchType\n"),
            ("unknown_let_ty", "pub fn f() Int { let x NoSuchType = 1; 0 }\n"),
            ("unknown_cast_ty", "pub fn f(x Int) Int { x.as(NoSuchType); 0 }\n"),
            ("unknown_record_lit", "pub fn f() Int { let _r = NoSuchRec { a = 1 }; 0 }\n"),
        ];
        for (label, src) in unknown_types {
            let prog = parse(src).unwrap_or_else(|e| panic!("parse {}: {:?}", label, e));
            let rrep = taut_verify::resolve::resolve_program(&prog);
            assert!(
                rrep.diagnostics.iter().any(|d| d.code == "E0201"),
                "standalone resolve_program `{}` MUST emit E0201, got: {:?}",
                label,
                rrep.diagnostics
            );
            let rep = check_program(&prog);
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0201"),
                "check_program `{}` MUST fail with E0201, got: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 2. Unit-returning fn / tail-less block MUST NOT silently unify with `Int` via `"Any"`!
        let unit_as_int = r#"
pub fn noop() {}
pub fn bad_unit_bind() Int {
    let x Int = noop()
    x
}
"#;
        let rep_u = check_program(&parse(unit_as_int).unwrap());
        assert!(
            !rep_u.ok && rep_u.diagnostics.iter().any(|d| d.code == "E0205"),
            "assigning Unit-returning fn to `Int` MUST fail with E0205 (no silent Any), got: {:?}",
            rep_u.diagnostics
        );

        let block_unit_as_int = r#"
pub fn bad_block_unit() Int {
    let x Int = { let _a = 1 }
    x
}
"#;
        let rep_bu = check_program(&parse(block_unit_as_int).unwrap());
        assert!(
            !rep_bu.ok && rep_bu.diagnostics.iter().any(|d| d.code == "E0205"),
            "assigning tail-less Unit block to `Int` MUST fail with E0205, got: {:?}",
            rep_bu.diagnostics
        );

        // 3. Positive control: diverging `if` branch + valid `Unit` / `()` return + generic params pass cleanly!
        let pos_src = r#"
pub fn noop() {}
pub fn diverging_if(flag Bool) Int {
    let x Int = if flag { return 1 } else { 2 }
    noop()
    x
}
pub fn generic_id[T](v T) T { v }
"#;
        let rep_pos = check_program(&parse(pos_src).unwrap());
        assert!(
            rep_pos.ok,
            "valid Unit/diverging-if/generic code must pass cleanly: {:?}",
            rep_pos.diagnostics
        );
    }
