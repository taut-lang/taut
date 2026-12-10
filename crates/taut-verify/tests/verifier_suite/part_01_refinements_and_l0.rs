use super::*;


    #[test]
    fn proves_odd_plus_odd_and_date_in_l0_without_z3() {
        let src = r#"
pub type Odd  = Int64 where self % 2 != 0
pub type Even = Int64 where self % 2 == 0

pub pure fn add_odds(a Odd, b Odd) Even {
    a + b
}

pub pure fn is_leap_year(y Int) Bool {
    (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)
}

pub pure fn days_in_month(y Int, m Int where 1 <= self && self <= 12) Int
    ensures 28 <= result && result <= 31
{
    match m {
        2 => if is_leap_year(y) { 29 } else { 28 }
        4 | 6 | 9 | 11 => 30
        _ => 31
    }
}

pub record Date {
    year  Int where 1 <= self && self <= 9999
    month Int where 1 <= self && self <= 12
    day   Int where 1 <= self && self <= days_in_month(year, month)
}

pub fn valid_leap() Date {
    Date { year = 2024, month = 2, day = 29 }
}
"#;
        let prog = parse(src).unwrap();
        let report = check_program(&prog);
        assert!(report.ok, "unexpected diagnostics: {:?}", report.diagnostics);
        assert!(
            report.proofs.iter().any(|p| p.tier == ProofTier::L0Fast && p.obligation.contains("Even")),
            "Odd + Odd -> Even must be proved in L0"
        );
        assert!(
            report.proofs.iter().any(|p| p.tier == ProofTier::L0Fast && p.obligation.contains("Date")),
            "Date 2024-02-29 must be proved in L0"
        );
    }


    #[test]
    fn rejects_invalid_non_leap_feb_29() {
        let src = r#"
pub pure fn is_leap_year(y Int) Bool {
    (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)
}

pub pure fn days_in_month(y Int, m Int where 1 <= self && self <= 12) Int {
    match m {
        2 => if is_leap_year(y) { 29 } else { 28 }
        4 | 6 | 9 | 11 => 30
        _ => 31
    }
}

pub record Date {
    year  Int where 1 <= self && self <= 9999
    month Int where 1 <= self && self <= 12
    day   Int where 1 <= self && self <= days_in_month(year, month)
}

pub fn bad_date() Date {
    Date { year = 2023, month = 2, day = 29 }
}
"#;
        let prog = parse(src).unwrap();
        let report = check_program(&prog);
        assert!(!report.ok, "2023-02-29 must be rejected");
        assert!(report.diagnostics[0].notes.iter().any(|n| n.contains("29 <= 28")));
    }


    #[test]
    fn protocol_model_checker_passes_all_positive_and_negative_controls() {
        let rep = run_all_protocol_checks();
        assert!(rep.ok, "modelcheck failed: {:?}", rep.cases);
        assert_eq!(rep.cases.len(), 9);
    }


    #[test]
    fn z3_proves_safe_mutate_and_rejects_buggy_mutate() {
        let safe_src = r#"
pub pure fn is_leap_year(y Int) Bool {
    (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)
}
pub pure fn days_in_month(y Int, m Int where 1 <= self && self <= 12) Int {
    match m {
        2 => if is_leap_year(y) { 29 } else { 28 }
        4 | 6 | 9 | 11 => 30
        _ => 31
    }
}
pub record Date {
    year  Int where 1 <= self && self <= 9999
    month Int where 1 <= self && self <= 12
    day   Int where 1 <= self && self <= days_in_month(year, month)
}
pub fn shift_safe(inout d Date)
    requires d.year > 1
{
    mutate d {
        d.year -= 1
        if d.month == 2 && d.day == 29 && !is_leap_year(d.year) {
            d.day = 28
        }
    }
}
"#;
        let rep = check_program(&parse(safe_src).unwrap());
        assert!(rep.ok, "safe mutate should verify cleanly: {:?}", rep.diagnostics);

        let buggy_src = safe_src.replace(
            "if d.month == 2 && d.day == 29 && !is_leap_year(d.year) {\n            d.day = 28\n        }",
            "",
        );
        let bad_rep = check_program(&parse(&buggy_src).unwrap());
        assert!(!bad_rep.ok, "buggy mutate without Feb-29 clamp MUST be rejected by Z3!");
        assert!(bad_rep.diagnostics.iter().any(|d| d.code == "E0421"));
    }


    #[test]
    fn incremental_db_memoizes_and_invalidates_on_change() {
        let db = IncrementalDb::new();
        let src = "pub type Odd = Int64 where self % 2 != 0\npub pure fn id_odd(x Odd) Odd { x }\n";
        assert!(db.set_file("a.taut", src));
        let r1 = db.check_file("a.taut").unwrap();
        assert!(r1.ok);
        let r2 = db.check_file("a.taut").unwrap();
        assert!(r2.ok);
        let st = db.stats();
        assert_eq!(st.check_misses, 1);
        assert_eq!(st.check_hits, 1);
        assert!(!db.set_file("a.taut", src)); // unchanged -> early cutoff
        assert!(db.set_file("a.taut", "pub type Even = Int64 where self % 2 == 0\n"));
        let _ = db.check_file("a.taut").unwrap();
        assert_eq!(db.stats().check_misses, 2);
    }


    #[test]
    fn custom_tn_protocol_ast_bfs_lock_lattice_and_trace_refinement() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_inline = |name: &str, src: &str| {
            let fake = repo_root.join(format!("examples/protocols/__{}.taut", name));
            let mut ov = BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &ov,
            )
            .unwrap()
        };
        let src = r#"
import std.verify
import std.lock

@lock.lattice
pub enum KernelLocks {
    SessionLock
    StorageTxnLock
    ReceiptLock
}

@lock.acquires("SessionLock", "StorageTxnLock")
pub fn ok_locks(x Int) Int { x }

pub enum LeaseEv { Takeover, DropFence }
pub enum LeaseRej { Disabled }

pub record CustomFencedLease {
    auth_epoch   Int
    w1_epoch     Int
    stale_commit Bool
}

pub pure fn init_custom_lease() CustomFencedLease {
    CustomFencedLease { auth_epoch = 1, w1_epoch = 1, stale_commit = false }
}
pub pure fn safe_lease_evs(s CustomFencedLease) List[LeaseEv] { [Takeover] }
pub pure fn fault_lease_evs(s CustomFencedLease) List[LeaseEv] { [Takeover, DropFence] }
pub pure fn no_stale(s CustomFencedLease) Bool { !s.stale_commit }

@verify.model_check(name = "safety_proof", init = init_custom_lease, events = safe_lease_evs, invariants = [no_stale], max_states = 64)
@verify.model_check(name = "negative_fault_DropFence", baseline = safety_proof, fault_action = DropFence, init = init_custom_lease, events = fault_lease_evs, invariants = [no_stale], expect_violation = "no_stale", max_states = 64)
impl StateMachine for CustomFencedLease {
    type Event = LeaseEv
    type Rejection = LeaseRej
    pub pure fn step(self, ev LeaseEv) Result[CustomFencedLease, LeaseRej] {
        match ev {
            Takeover => if self.auth_epoch < 3 {
                Ok(CustomFencedLease { auth_epoch = self.auth_epoch + 1, w1_epoch = self.w1_epoch, stale_commit = self.stale_commit })
            } else { Err(Disabled) }
            DropFence => if self.w1_epoch < self.auth_epoch {
                Ok(CustomFencedLease { auth_epoch = self.auth_epoch, w1_epoch = self.w1_epoch, stale_commit = true })
            } else { Err(Disabled) }
        }
    }
}
"#;
        let prog = load_inline("lock_ok", src);
        let rep = check_program_protocols(&prog);
        assert!(rep.ok, "StateMachine protocol checks failed: {:?}", rep.cases);
        assert!(rep.cases.iter().any(|c| c.protocol == "LockLattice::KernelLocks" && c.passed));
        assert!(rep.cases.iter().any(|c| c.protocol == "CustomFencedLease" && c.case_name == "safety_proof" && c.passed));
        assert!(rep.cases.iter().any(|c| c.protocol == "CustomFencedLease" && c.case_name == "negative_fault_DropFence" && c.passed));

        // Negative control 1: direct bad lock order MUST fail via pure-Taut `std/lock/lock.taut`!
        let bad_lock = load_inline("lock_bad_direct", r#"
import std.lock

@lock.lattice
pub enum KernelLocks {
    SessionLock
    StorageTxnLock
}
@lock.acquires("StorageTxnLock", "SessionLock")
pub fn bad_fn(x Int) Int { x }
"#);
        let bad_rep = check_program_protocols(&bad_lock);
        assert!(!bad_rep.ok, "inverted lock acquisition order must fail");
        let bad_chk = check_program(&bad_lock);
        assert!(!bad_chk.ok && bad_chk.diagnostics.iter().any(|d| d.code == "E0953"));

        // Negative control 2: cross-function transitive deadlock caught via `callees_of(fi)` in `std/lock/lock.taut`!
        let bad_trans = load_inline("lock_bad_transitive", r#"
import std.lock

@lock.lattice
pub enum KernelLocks {
    SessionLock
    StorageTxnLock
}
@lock.acquires(KernelLocks.SessionLock)
pub fn inner_session(x Int) Int { x + 1 }

@lock.acquires(KernelLocks.StorageTxnLock)
pub fn outer_txn(x Int) Int { inner_session(x) }
"#);
        let trans_rep = check_program_protocols(&bad_trans);
        assert!(!trans_rep.ok, "cross-function transitive lock inversion must fail");
        let trans_chk = check_program(&bad_trans);
        assert!(
            !trans_chk.ok && trans_chk.diagnostics.iter().any(|d| d.code == "E0953" && d.message.contains("inner_session")),
            "expected E0953 transitive lock inversion naming inner_session, got {:?}",
            trans_chk.diagnostics
        );

        // Runtime Trace Refinement positive + negative check!
        let good_trace = vec![
            TraceEvent::ClaimSlice { session_id: "s1".into(), worker_id: "w1".into(), branch_id: 1, exec_epoch: 1 },
            TraceEvent::ProxyEmit { session_id: "s1".into(), branch_id: 1, exec_epoch: 1, run_id: "r1".into(), seq: 1 },
            TraceEvent::CommitTurn { session_id: "s1".into(), branch_id: 1, exec_epoch: 1, run_id: "r1".into() },
            TraceEvent::SnapshotBuilt { session_id: "s1".into(), active_branch: 1, live_run_id: None, committed_run_ids: vec!["r1".into()] },
        ];
        assert!(verify_runtime_trace(&good_trace).ok);

        let bad_trace = vec![
            TraceEvent::ClaimSlice { session_id: "s1".into(), worker_id: "w1".into(), branch_id: 1, exec_epoch: 1 },
            TraceEvent::ClaimSlice { session_id: "s1".into(), worker_id: "w2".into(), branch_id: 1, exec_epoch: 2 },
            TraceEvent::ProxyEmit { session_id: "s1".into(), branch_id: 1, exec_epoch: 1, run_id: "r1".into(), seq: 2 },
        ];
        let bad_tr = verify_runtime_trace(&bad_trace);
        assert!(!bad_tr.ok);
        assert!(bad_tr.violations[0].contains("NoStaleProxyCall"));
    }


    #[test]
    fn p0_modelcheck_soundness_state_cap_unsupported_init_and_fault_targeting() {
        // 1. State cap exhaustion MUST return Unknown (NEVER false PASS!), even when violating state is just past the cap.
        let cap_src = r#"
import std.verify
pub enum CapEv { Inc }
pub enum CapRej { Done }
pub record ReachPastCap { x Int }
pub pure fn init_cap() ReachPastCap { ReachPastCap { x = 0 } }
pub pure fn cap_evs(s ReachPastCap) List[CapEv] { [Inc] }
pub pure fn below_cap(s ReachPastCap) Bool { s.x < 50 }
@verify.model_check(name = "cap_check", init = init_cap, events = cap_evs, invariants = [below_cap], max_states = 50)
impl StateMachine for ReachPastCap {
    type Event = CapEv
    type Rejection = CapRej
    pub pure fn step(self, ev CapEv) Result[ReachPastCap, CapRej] {
        match ev { Inc => if self.x < 100 { Ok(ReachPastCap { x = self.x + 1 }) } else { Err(Done) } }
    }
}
"#;
        let cap_prog = parse(cap_src).unwrap();
        let cap_rep = check_program_protocols(&cap_prog);
        assert!(!cap_rep.ok, "state cap exhaustion must fail closed, got: {:?}", cap_rep);
        assert_eq!(cap_rep.cases[0].verdict, ModelCheckVerdict::Unknown);
        assert!(cap_rep.cases[0].diagnostic_span.is_some());
        let cap_check = check_program(&cap_prog);
        assert!(!cap_check.ok, "`taut check` must reject Unknown state-cap protocol");
        assert!(cap_check.diagnostics.iter().any(|d| d.code == "E0951"));

        // 2. Pure helper call `increment(self.x)` executes faithfully on Shared-MIR and catches the real violation!
        let call_src = r#"
import std.verify
pub pure fn increment(v Int) Int { v + 1 }
pub enum CallEv { Step }
pub enum CallRej { Done }
pub record HelperCallProto { x Int }
pub pure fn init_call() HelperCallProto { HelperCallProto { x = 0 } }
pub pure fn call_evs(s HelperCallProto) List[CallEv] { [Step] }
pub pure fn bounded(s HelperCallProto) Bool { s.x < 2 }
@verify.model_check(name = "helper_call", init = init_call, events = call_evs, invariants = [bounded], max_states = 32)
impl StateMachine for HelperCallProto {
    type Event = CallEv
    type Rejection = CallRej
    pub pure fn step(self, ev CallEv) Result[HelperCallProto, CallRej] {
        match ev { Step => if self.x < 5 { Ok(HelperCallProto { x = increment(self.x) }) } else { Err(Done) } }
    }
}
"#;
        let call_prog = parse(call_src).unwrap();
        let call_rep = check_program_protocols(&call_prog);
        assert!(!call_rep.ok, "helper call reaching x=2 must violate bounded: {:?}", call_rep);
        assert_eq!(call_rep.cases[0].verdict, ModelCheckVerdict::CounterexampleFound);
        assert_eq!(call_rep.cases[0].violated_invariant.as_deref(), Some("bounded"));
        let call_check = check_program(&call_prog);
        assert!(!call_check.ok);
        assert!(call_check.diagnostics.iter().any(|d| d.code == "E0950"));

        // 3. Init-state invariant violation MUST fail BOTH `taut modelcheck` AND `taut check`,
        //    and MUST NOT let a paired fault case pass vacuously!
        let init_bad_src = r#"
import std.verify
pub enum InitEv { Reset, Bump }
pub enum InitRej { Done }
pub record BrokenInit { x Int }
pub pure fn init_bad() BrokenInit { BrokenInit { x = 10 } }
pub pure fn safe_init_evs(s BrokenInit) List[InitEv] { [Reset] }
pub pure fn fault_init_evs(s BrokenInit) List[InitEv] { [Reset, Bump] }
pub pure fn small(s BrokenInit) Bool { s.x < 5 }
@verify.model_check(name = "baseline_safe", init = init_bad, events = safe_init_evs, invariants = [small], max_states = 32)
@verify.model_check(name = "negative_fault_Bump", baseline = baseline_safe, fault_action = Bump, init = init_bad, events = fault_init_evs, invariants = [small], expect_violation = "small", max_states = 32)
impl StateMachine for BrokenInit {
    type Event = InitEv
    type Rejection = InitRej
    pub pure fn step(self, ev InitEv) Result[BrokenInit, InitRej] {
        match ev {
            Reset => if self.x > 0 { Ok(BrokenInit { x = 0 }) } else { Err(Done) }
            Bump => if self.x >= 0 { Ok(BrokenInit { x = self.x + 1 }) } else { Err(Done) }
        }
    }
}
"#;
        let init_prog = parse(init_bad_src).unwrap();
        let init_rep = check_program_protocols(&init_prog);
        assert!(!init_rep.ok);
        assert_eq!(init_rep.cases[0].verdict, ModelCheckVerdict::CounterexampleFound);
        assert_eq!(init_rep.cases[0].violated_invariant.as_deref(), Some("small"));
        let fault_case = init_rep.cases.iter().find(|c| c.case_name == "negative_fault_Bump").unwrap();
        assert!(!fault_case.passed, "fault cannot pass on broken baseline: {:?}", fault_case);
        assert_eq!(fault_case.verdict, ModelCheckVerdict::Unknown);
        let init_check = check_program(&init_prog);
        assert!(!init_check.ok, "`taut check` must fail on Init-violating protocol");
        assert!(init_check.diagnostics.iter().any(|d| d.code == "E0950"));

        // 4. Fault targeting via `expect_violation`: wrong invariant fails (`E0952`), exact target passes!
        let wrong_target_src = r#"
import std.verify
pub enum TargEv { Tick, BreakA }
pub enum TargRej { Done }
pub record TargetedFaults { a Int, b Int }
pub pure fn init_t() TargetedFaults { TargetedFaults { a = 0, b = 0 } }
pub pure fn safe_t_evs(s TargetedFaults) List[TargEv] { [Tick] }
pub pure fn fault_t_evs(s TargetedFaults) List[TargEv] { [Tick, BreakA] }
pub pure fn inv_a(s TargetedFaults) Bool { s.a <= 1 }
pub pure fn inv_b(s TargetedFaults) Bool { s.b == 0 }
@verify.model_check(name = "safe_t", init = init_t, events = safe_t_evs, invariants = [inv_a, inv_b], max_states = 32)
@verify.model_check(name = "fault_break_a", baseline = safe_t, fault_action = BreakA, init = init_t, events = fault_t_evs, invariants = [inv_a, inv_b], expect_violation = "inv_b", max_states = 32)
impl StateMachine for TargetedFaults {
    type Event = TargEv
    type Rejection = TargRej
    pub pure fn step(self, ev TargEv) Result[TargetedFaults, TargRej] {
        match ev {
            Tick => if self.a < 1 { Ok(TargetedFaults { a = 1, b = self.b }) } else { Err(Done) }
            BreakA => if self.a == 1 { Ok(TargetedFaults { a = 2, b = self.b }) } else { Err(Done) }
        }
    }
}
"#;
        let wt_prog = parse(wrong_target_src).unwrap();
        let wt_rep = check_program_protocols(&wt_prog);
        assert!(!wt_rep.ok, "fault violating inv_a while expecting inv_b must fail: {:?}", wt_rep);
        let wt_check = check_program(&wt_prog);
        assert!(!wt_check.ok);
        assert!(wt_check.diagnostics.iter().any(|d| d.code == "E0952"));

        let right_target_src = wrong_target_src.replace("expect_violation = \"inv_b\"", "expect_violation = \"inv_a\"");
        let rt_prog = parse(&right_target_src).unwrap();
        let rt_rep = check_program_protocols(&rt_prog);
        assert!(rt_rep.ok, "fault violating expected inv_a must pass: {:?}", rt_rep);
        assert_eq!(rt_rep.cases[0].verdict, ModelCheckVerdict::ExhaustiveInModel);
        assert_eq!(rt_rep.cases[1].verdict, ModelCheckVerdict::CounterexampleFound);
        assert_eq!(rt_rep.cases[1].fault_traversed, Some(true));
        assert!(check_program(&rt_prog).ok);

        // 5a. D-08 checked integer arithmetic: `i64::MAX + 1` deterministically traps in MIR eval
        //     and model checking fails closed (`Unknown`) instead of silently wrapping.
        let checked_overflow_src = r#"
import std.verify
pub enum WrapEv { Wrap }
pub enum WrapRej { Done }
pub record CheckedArith { x Int }
pub pure fn init_checked() CheckedArith { CheckedArith { x = 9223372036854775807 } }
pub pure fn checked_evs(s CheckedArith) List[WrapEv] { [Wrap] }
pub pure fn non_neg_checked(s CheckedArith) Bool { s.x >= 0 }
@verify.model_check(name = "checked_overflow", init = init_checked, events = checked_evs, invariants = [non_neg_checked], max_states = 16)
impl StateMachine for CheckedArith {
    type Event = WrapEv
    type Rejection = WrapRej
    pub pure fn step(self, ev WrapEv) Result[CheckedArith, WrapRej] {
        match ev { Wrap => if self.x > 0 { Ok(CheckedArith { x = self.x + 1 }) } else { Err(Done) } }
    }
}
"#;
        let checked_prog = parse(checked_overflow_src).unwrap();
        let checked_rep = check_program_protocols(&checked_prog);
        assert!(
            !checked_rep.ok,
            "D-08 checked overflow trap in StateMachine::step must fail closed"
        );
        assert_eq!(checked_rep.cases[0].verdict, ModelCheckVerdict::Unknown);
        assert!(
            checked_rep.cases[0]
                .reason
                .as_deref()
                .unwrap_or("")
                .contains("TAUT INTEGER OVERFLOW TRAP"),
            "expected D-08 overflow trap diagnostic, got: {:?}",
            checked_rep.cases[0].reason
        );

        // 5b. Explicit D-08 wrapping arithmetic (`wrapping_add`): `i64::MAX.wrapping_add(1)` wraps
        //     to `i64::MIN` (NOT saturating) and yields a concrete counterexample violating `non_neg`.
        let wrap_src = r#"
import std.verify
pub enum WrapEv { Wrap }
pub enum WrapRej { Done }
pub record WrappingArith { x Int }
pub pure fn init_wrap() WrappingArith { WrappingArith { x = 9223372036854775807 } }
pub pure fn wrap_evs(s WrappingArith) List[WrapEv] { [Wrap] }
pub pure fn non_neg(s WrappingArith) Bool { s.x >= 0 }
@verify.model_check(name = "wrap_check", init = init_wrap, events = wrap_evs, invariants = [non_neg], max_states = 16)
impl StateMachine for WrappingArith {
    type Event = WrapEv
    type Rejection = WrapRej
    pub pure fn step(self, ev WrapEv) Result[WrappingArith, WrapRej] {
        match ev { Wrap => if self.x > 0 { Ok(WrappingArith { x = self.x.wrapping_add(1) }) } else { Err(Done) } }
    }
}
"#;
        let wrap_prog = parse(wrap_src).unwrap();
        let wrap_rep = check_program_protocols(&wrap_prog);
        assert!(!wrap_rep.ok, "explicit wrapping_add overflow to i64::MIN must violate NonNeg");
        assert_eq!(wrap_rep.cases[0].verdict, ModelCheckVerdict::CounterexampleFound);
    }


    #[test]
    fn enforces_async_effect_discipline_and_no_heap_alloc_contract() {
        let bad = parse(r#"
import std.mem
pub record Point { x Int, y Int }
pub async fn a(v Int) Int { await yield_val(v) }
pub fn bad_sync(v Int) Int { await a(v) }
@mem.no_heap
pub fn bad_alloc(v Int) Point { Point { x = v, y = v } }
"#).unwrap();
        let rep = check_program(&bad);
        assert!(!rep.ok);
        assert!(rep.diagnostics.iter().any(|d| d.code == "E0601"));
        assert!(rep.diagnostics.iter().any(|d| d.code == "E0701"));
    }


    #[test]
    fn enforces_exhaustiveness_requires_purity_immutability_and_type_checks() {
        // 1. Positive: exhaustive enum/Option/Result match + diverging-if narrowing + call-site requires + pure fn!
        let good = parse(r#"
import std.mem
pub type NonNegative = Int where self >= 0

pub enum JsonVal {
    JNull
    JInt(Int)
    JStr(Text)
}

@mem.no_heap
pub pure fn clamp_non_neg(n Int) NonNegative
    ensures result >= 0
{
    if n < 0 {
        return 0
    }
    n
}

pub pure fn slice_len(start NonNegative, end NonNegative) NonNegative
    requires start <= end
    ensures result >= 0
{
    end - start
}

pub pure fn describe(v JsonVal) Text {
    match v {
        JNull => "null"
        JInt(_) => "int"
        JStr(s) => s
    }
}

pub fn ok_caller(x Int) NonNegative {
    let a = clamp_non_neg(x)
    slice_len(a, a + 5)
}
"#).unwrap();
        let good_rep = check_program(&good);
        assert!(
            good_rep.ok,
            "valid contracts + exhaustive match should pass: {:?}",
            good_rep.diagnostics
        );
        assert!(good_rep.proofs.iter().any(|p| p.obligation.contains("exhaustive match on `JsonVal`")));
        assert!(good_rep.proofs.iter().any(|p| p.obligation.contains("precondition `requires` of `slice_len`")));

        // 2. Negative: missing variant in match (E0301), violated call-site requires (E0440),
        //    impure syscall in pure fn (E0610), immutable assign (E0203), type mismatch (E0205), undefined fn (E0201)!
        let bad = parse(r#"
pub type NonNegative = Int where self >= 0
pub enum JsonVal { JNull, JInt(Int), JStr(Text) }

pub pure fn slice_len(start NonNegative, end NonNegative) NonNegative
    requires start <= end
{
    end - start
}

pub pure fn bad_pure() Text {
    sys_cwd()
}

pub fn bad_checks(v JsonVal) Int {
    let x = 10
    x = 20
    discard slice_len(10, 3)
    discard unknown_fn(1)
    let _x Int = "not_an_int"
    match v {
        JNull => 0
        JInt(n) => n
    }
}
"#).unwrap();
        let bad_rep = check_program(&bad);
        assert!(!bad_rep.ok);
        let codes: Vec<&str> = bad_rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"E0610"), "expected E0610 purity error, got {:?}", codes);
        assert!(codes.contains(&"E0203"), "expected E0203 immutability error, got {:?}", codes);
        assert!(codes.contains(&"E0440"), "expected E0440 requires violation, got {:?}", codes);
        assert!(codes.contains(&"E0201"), "expected E0201 undefined fn, got {:?}", codes);
        assert!(codes.contains(&"E0205"), "expected E0205 type mismatch, got {:?}", codes);
        assert!(codes.contains(&"E0301"), "expected E0301 non-exhaustive match, got {:?}", codes);
    }


    #[test]
    fn rejects_stdlib_v2_contract_violations() {
        let bad = parse(r#"
import std.mem
pub type NonNegative = Int where self >= 0
pub type HexNibble   = Int where 0 <= self && self <= 15
pub type MaxBytes    = Int where self >= 64

pub record SliceRange {
    start NonNegative
    end   NonNegative
    where start <= end
}

pub enum JsonValue {
    JNull
    JStr(Text)
}

pub pure fn hex_nibble(n HexNibble) Text {
    byte_to_text(48 + n)
}

pub pure fn truncate_output(s Text, max_bytes MaxBytes) Text {
    str_slice(s, 0, max_bytes)
}

@mem.no_heap
pub pure fn bad_no_heap(a Text, b Text) JsonValue {
    JStr(a ++ b)
}

pub fn bad_uses(opt Option[Int]) Int {
    discard SliceRange { start = 8, end = 3 }
    discard SliceRange { start = 0 }
    discard hex_nibble(20)
    discard truncate_output("hello", 10)
    discard hex_nibble(1, 2)
    match opt {
        Some(v) => v
    }
}
"#).unwrap();
        let rep = check_program(&bad);
        assert!(!rep.ok);
        let codes: Vec<&str> = rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"E0701"), "expected E0701 @mem.no_heap violation, got {:?}", codes);
        assert!(codes.contains(&"E0414"), "expected E0414 SliceRange invariant violation, got {:?}", codes);
        assert!(codes.contains(&"E0204"), "expected E0204 missing record field, got {:?}", codes);
        assert!(codes.contains(&"E0410"), "expected E0410 HexNibble/MaxBytes violation, got {:?}", codes);
        assert!(codes.contains(&"E0202"), "expected E0202 arity mismatch, got {:?}", codes);
        assert!(codes.contains(&"E0301"), "expected E0301 non-exhaustive Option match, got {:?}", codes);
    }


    #[test]
    fn verifies_interfaces_impls_liskov_contracts_static_bounds_and_dyn_object_safety() {
        // 1. Positive: interface with `ensures`, `pure`, static `[T Scorer]` AND `dyn Scorer`!
        let good = parse(r#"
pub type NonNegative = Int where self >= 0

pub interface Scorer {
    pure fn score(self, bonus NonNegative) Int
        ensures result >= 0
}

pub record FlatScorer {
    base NonNegative
}

impl Scorer for FlatScorer {
    pure fn score(self, bonus NonNegative) Int {
        self.base + bonus
    }
}

pub pure fn run_static[T Scorer](s T, b NonNegative) Int {
    s.score(b)
}

pub pure fn run_dynamic(s dyn Scorer, b NonNegative) Int {
    s.score(b)
}

pub fn demo() Int {
    let f = FlatScorer { base = 10 }
    let a = run_static(f, 5)
    let d dyn Scorer = f
    let b = run_dynamic(d, 3)
    var list List[dyn Scorer] = []
    list = push(list, f)
    a + b
}
"#).unwrap();
        let good_rep = check_program(&good);
        assert!(
            good_rep.ok,
            "valid interface + static bound + dyn dispatch should pass: {:?}",
            good_rep.diagnostics
        );
        assert!(good_rep
            .proofs
            .iter()
            .any(|p| p.obligation.contains("impl `Scorer` for `FlatScorer`")));

        // 2. Negative controls: missing method (E0501), purity mismatch (E0503),
        //    Liskov ensures violation (V1004), unsatisfied bound / dyn coercion (E0505),
        //    non-object-safe dyn (E0506)!
        let bad = parse(r#"
pub interface Scorer {
    pure fn score(self, x Int) Int
        ensures result >= 0
}

pub interface Factory {
    pure fn make() Self
}

pub record MissingImpl { v Int }
pub record ImpureImpl { v Int }
pub record BadContractImpl { v Int }
pub record NoImpl { v Int }

impl Scorer for MissingImpl {}

impl Scorer for ImpureImpl {
    fn score(self, x Int) Int { 1 }
}

impl Scorer for BadContractImpl {
    pure fn score(self, x Int) Int { -1 }
}

pub fn run_static[T Scorer](s T) Int { s.score(1) }

pub fn bad_uses(f dyn Factory) Int {
    let n = NoImpl { v = 1 }
    discard run_static(n)
    let _s dyn Scorer = n
    0
}
"#).unwrap();
        let bad_rep = check_program(&bad);
        assert!(!bad_rep.ok);
        let codes: Vec<&str> = bad_rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"E0501"), "expected E0501 missing method, got {:?}", codes);
        assert!(codes.contains(&"E0503"), "expected E0503 purity mismatch, got {:?}", codes);
        assert!(codes.contains(&"V1004"), "expected V1004 Liskov ensures violation, got {:?}", codes);
        assert!(codes.contains(&"E0505"), "expected E0505 unsatisfied interface bound/dyn, got {:?}", codes);
        assert!(codes.contains(&"E0506"), "expected E0506 non-object-safe dyn, got {:?}", codes);
    }


    #[test]
    fn enforces_oop_list_push_mutability_and_dyn_element_bounds() {
        let src = r#"
pub interface Tool {
    pure fn name(self) Text
}

pub record GoodTool { id Int }
pub record NotATool { id Int }

impl Tool for GoodTool {
    pure fn name(self) Text { "good" }
}

impl[T] List[T] {
    pub pure fn push(inout self, item T) {
        self = push(self, item)
    }
}

pub record Holder {
    tools List[dyn Tool]
}

impl Holder {
    pub pure fn bad_imm_field(self, t dyn Tool) {
        self.tools.push(t)
    }
}

pub fn bad_uses() Int {
    let frozen List[dyn Tool] = []
    frozen.push(GoodTool { id = 1 })

    var ok List[dyn Tool] = []
    ok.push(NotATool { id = 2 })
    0
}
"#;
        let prog = parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(!rep.ok);
        let codes: Vec<&str> = rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        let e0203_count = codes.iter().filter(|&&c| c == "E0203").count();
        assert!(
            e0203_count >= 2,
            "expected >=2 E0203 (immutable `let` and immutable `self.tools.push`), got {:?}",
            rep.diagnostics
        );
        assert!(
            codes.contains(&"E0505"),
            "expected E0505 when pushing non-Tool into List[dyn Tool], got {:?}",
            rep.diagnostics
        );
    }


    #[test]
    fn enforces_index_assignment_mutability_and_type_checks() {
        let src = r#"
pub interface Item {
    pure fn id(self) Int
}
pub record GoodItem { v Int }
pub record BadItem  { v Int }

impl Item for GoodItem {
    pure fn id(self) Int { self.v }
}

pub fn bad_index_assign() Int {
    let frozen List[Int] = [1, 2, 3]
    frozen[0] = 99

    var xs List[Int] = [1, 2]
    xs[0] = "wrong_type"

    var dyn_xs List[dyn Item] = []
    dyn_xs[0] = BadItem { v = 7 }
    0
}
"#;
        let prog = parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(!rep.ok);
        let codes: Vec<&str> = rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"E0203"), "expected E0203 on immutable index assign, got {:?}", codes);
        assert!(codes.contains(&"E0205"), "expected E0205 on mismatched element type, got {:?}", codes);
        assert!(codes.contains(&"E0505"), "expected E0505 on non-Item into List[dyn Item], got {:?}", codes);
    }


    #[test]
    fn benchmarks_taut_compile_and_verify_regression() {
        let ws_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root");
        let bench_dir = ws_root.join("benchmarks/taut");
        let files = [
            "01_fib.taut",
            "02_compute_loop.taut",
            "03_sieve.taut",
            "04_hashmap.taut",
            "05_json.taut",
            "06_dyn_dispatch.taut",
            "07_simd_dot.taut",
            "08_packet_codec.taut",
            "09_mpmc_threads.taut",
            "http_rps_bench.taut",
        ];
        for f in files {
            let path = bench_dir.join(f);
            let prog = taut_pkg::load_program_with_imports(&path)
                .unwrap_or_else(|e| panic!("failed to load benchmark `{}`: {}", f, e));
            let rep = check_program(&prog);
            assert!(
                rep.ok,
                "benchmark `{}` failed static verification: {:?}",
                f, rep.diagnostics
            );
        }
    }


    #[test]
    fn enforces_generic_record_interface_bounds() {
        let src = r#"
pub interface Eq {
    pure fn eq(self, other Self) Bool
}

pub interface Hash {
    pure fn hash(self) Int
}

pub record GoodKey { id Int }
impl Eq for GoodKey {
    pub pure fn eq(self, other GoodKey) Bool { self.id == other.id }
}
impl Hash for GoodKey {
    pub pure fn hash(self) Int { self.id }
}

pub record BadKey { id Int }

pub record BoxMap[K Hash + Eq, V] {
    ks List[K]
    vs List[V]
}

impl[K Hash + Eq, V] BoxMap[K, V] {
    pub pure fn new() BoxMap[K, V] {
        let ek List[K] = []
        let ev List[V] = []
        BoxMap { ks = ek, vs = ev }
    }
}

pub fn ok_usage() Int {
    let m1 = BoxMap[GoodKey, Int].new()
    let m2 BoxMap[GoodKey, Int] = BoxMap.new()
    m1.ks.len() + m2.vs.len()
}

pub fn bad_usage() Int {
    let bad1 = BoxMap[BadKey, Int].new()
    let bad2 BoxMap[BadKey, Int] = BoxMap.new()
    bad1.ks.len() + bad2.vs.len()
}
"#;
        let prog = parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(!rep.ok, "expected E0505 for BadKey missing Hash + Eq");
        let e0505_count = rep.diagnostics.iter().filter(|d| d.code == "E0505").count();
        assert!(
            e0505_count >= 4,
            "expected E0505 for both Hash and Eq on both bad1 and bad2, got {:?}",
            rep.diagnostics
        );
    }


    #[test]
    fn verifies_p0_expressiveness_positive_and_negative_controls() {
        // 1. Positive suite: Float, closures + untyped param inference, for loops, `?`, tuples,
        //    generic enum + nested exhaustive match, f-strings, compound ops, @derive(Eq, Hash) + `==`
        let good = parse(r#"
pub type NonNegative = Int where self >= 0

pub interface Display {
    pure fn display(self) Text
}
pub interface Eq {
    pure fn eq(self, other Self) Bool
}
pub interface Hash {
    pure fn hash(self) NonNegative
}

impl Display for Int {
    pub pure fn display(self) Text { "int" }
}
impl Display for Text {
    pub pure fn display(self) Text { self }
}
impl Eq for Int {
    pub pure fn eq(self, other Int) Bool { self == other }
}
impl Hash for Int {
    pub pure fn hash(self) NonNegative { self & 9223372036854775807 }
}
impl Eq for Text {
    pub pure fn eq(self, other Text) Bool { self == other }
}
impl Hash for Text {
    pub pure fn hash(self) NonNegative { len(self) }
}

@derive(Eq, Hash)
pub record PairRec {
    id   Int
    name Text
}

pub enum Tree[T] {
    Empty
    Leaf(T)
    Node(Tree[T], T, Tree[T])
}

pub pure fn apply_fn(x Int, f fn(Int) Int) Int {
    f(x)
}

pub pure fn try_res(r Result[Int, Text]) Result[Int, Text] {
    let v = r?
    Ok(v + 1)
}

pub pure fn try_opt(o Option[Int]) Option[Int] {
    let v = o?
    Some(v * 2)
}

pub pure fn ok_all() Int {
    var f = 1.5
    f += 2.5
    f *= 2.0
    f /= 4.0
    discard f < 3.0 && -f < 0.0

    let base = 10
    let y = apply_fn(5, |x| x + base)
    let adder fn(Int) Int = |a Int| a + 1
    let z = adder(y)

    var s = 0
    for i in 0..5 {
        s += i
    }
    let xs = [1, 2, 3]
    for x in xs {
        s += x
    }
    s *= 2
    s /= 2
    s |= 1
    s &= 255
    s ^= 0
    s <<= 1
    s >>= 1

    let t = (10, "hi", 2.0)
    let (a, b, _) = t
    let msg = f"{b}:{a}:{t.0}"
    discard len(msg)

    let tr Tree[Int] = Node(Leaf(1), 2, Leaf(3))
    let tv = match tr {
        Empty => 0
        Leaf(v) => v
        Node(Leaf(l), v, Leaf(r)) => l + v + r
        Node(_, v, _) => v
    }

    let nested Option[Result[(Int, Text), Text]] = Some(Ok((7, "ok")))
    let nv = match nested {
        Some(Ok((n, txt))) => n + len(txt)
        Some(Err(_)) => 0
        None => 0
    }

    let p1 = PairRec { id = 1, name = "a" }
    let p2 = PairRec { id = 1, name = "a" }
    let eq_ok = p1 == p2 && !(p1 != p2)
    if eq_ok { z + s + tv + nv } else { 0 }
}
"#)
        .unwrap();
        let mut good_exp = good;
        taut_syntax::expand_derives(&mut good_exp);
        let good_rep = check_program(&good_exp);
        assert!(
            good_rep.ok,
            "valid P0 expressiveness suite should verify cleanly, got: {:?}",
            good_rep.diagnostics
        );

        // 2. Negative controls: Float+Int (E0205), `?` return mismatch (E0208),
        //    non-exhaustive nested match (E0301), `==` without Eq (E0505), tuple OOB (E0206)
        let bad = parse(r#"
pub record NoEq { x Int }

pub fn bad_float_mix() Float {
    1.5 + 2
}

pub fn bad_try_in_int(r Result[Int, Text]) Int {
    let v = r?
    v
}

pub fn bad_try_opt_in_res(o Option[Int]) Result[Int, Text] {
    let v = o?
    Ok(v)
}

pub fn bad_nested_match(o Option[Result[Int, Text]]) Int {
    match o {
        Some(Ok(v)) => v
        None => 0
    }
}

pub fn bad_eq_and_tuple() Int {
    let a = NoEq { x = 1 }
    let b = NoEq { x = 2 }
    discard a == b
    let t = (1, 2)
    t.2
}
"#)
        .unwrap();
        let bad_rep = check_program(&bad);
        assert!(!bad_rep.ok);
        let codes: Vec<&str> = bad_rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"E0205"), "expected E0205 on Float+Int, got {:?}", codes);
        assert!(
            codes.iter().filter(|&&c| c == "E0208").count() >= 2,
            "expected >=2 E0208 on invalid `?`, got {:?}",
            bad_rep.diagnostics
        );
        assert!(codes.contains(&"E0301"), "expected E0301 on non-exhaustive nested match, got {:?}", codes);
        assert!(codes.contains(&"E0505"), "expected E0505 on `==` without Eq, got {:?}", codes);
        assert!(codes.contains(&"E0206"), "expected E0206 on tuple index out of bounds, got {:?}", codes);
    }


    #[test]
    fn verifies_systems_suite_positive_and_negative_controls() {
        // 1. Positive control: full S1 + S2 + S3 systems syntax verifies cleanly
        let good = parse(r#"
import std.ffi
pub const MAX_N USize = 4
pub type UnitFloat = Float where 0.0 <= self && self <= 1.0

@ffi.repr(C)
pub record CPoint {
    tag UInt8
    x   Int32
    y   Float32
}

@ffi.packed
pub record PackedHdr {
    ver  UInt8
    port UInt16
    seq  UInt32
}

@ffi.repr(UInt8)
pub record Flags {
    read  UInt8 : 1
    write UInt8 : 1
    exec  UInt8 : 1
    pad   UInt8 : 5
}

pub union FloatBits {
    f Float32
    u UInt32
}

extern "C" {
    fn strlen(s CStr) USize
}

pub fn ok_systems() Int {
    let a UInt8 = 200
    let b UInt8 = 55
    let _w = wrapping_add(a, b)
    let _u UnitFloat = 0.75
    let f1 Float32 = 1.5
    let f2 Float32 = 2.5
    let _f3 Float32 = f1 + f2

    var arr [Int32; 4] = [1; 4]
    arr[3] = 9
    let _e = arr[3]

    let _sz = size_of[CPoint]() + align_of[PackedHdr]() + offset_of(CPoint, "x")
    let fl = Flags { read = 1, write = 1 }
    let _r = fl.read

    let fb = FloatBits { f = 1.5 }
    let _bits = unsafe {
        let p = mut_ptr_of(arr)
        let p1 = ptr_add(p, 1)
        volatile_write(p1, 42 as Int32)
        let _v = volatile_read(p1)
        let _n = strlen(text_cstr_ptr("ok"))
        fb.u
    }
    var acc = 0
    defer { acc += 1 }
    acc
}
"#)
        .unwrap();
        let good_rep = check_program(&good);
        assert!(
            good_rep.ok,
            "valid systems programming suite should verify cleanly, got: {:?}",
            good_rep.diagnostics
        );

        // 2. Negative controls:
        //    - UInt8 overflow (E0410)
        //    - Mixed int widths UInt8 + Int32 (E0205)
        //    - Mixed float widths Float32 + Float64 (E0205)
        //    - Float refinement violation UnitFloat = 1.5 (E0410)
        //    - Bitfield width overflow > 8 bits (E0610)
        //    - Fixed array constant OOB arr[4] on [Int32; 4] (E0410)
        //    - Unsafe operations outside `unsafe`: union read, ptr_read, extern call (E0800)
        //    - Unknown field in `offset_of` (E0206)
        let bad = parse(r#"
import std.ffi
pub type UnitFloat = Float where 0.0 <= self && self <= 1.0

@ffi.repr(C)
pub record CPoint {
    x Int32
}

@ffi.repr(UInt8)
pub record TooWide {
    lo UInt8 : 5
    hi UInt8 : 4
}

pub union RawU {
    a Int32
    b UInt32
}

extern "C" {
    fn strlen(s CStr) USize
}

pub fn bad_systems() Int {
    let over UInt8 = 256
    let u8_v UInt8 = 1
    let i32_v Int32 = 2
    let _mix_i = u8_v + i32_v
    let f32_v Float32 = 1.0
    let f64_v Float64 = 2.0
    let _mix_f = f32_v + f64_v
    let _bad_uf UnitFloat = 1.5
    let arr [Int32; 4] = [0; 4]
    let _oob = arr[4]
    let u = RawU { a = 1 }
    let _ur = u.b
    let p = null_ptr[Int32]()
    let _pr = ptr_read(p)
    let _sl = strlen(text_cstr_ptr("hi"))
    let _bad_off = offset_of(CPoint, "missing")
    over as Int
}
"#)
        .unwrap();
        let bad_rep = check_program(&bad);
        assert!(!bad_rep.ok);
        let codes: Vec<&str> = bad_rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(
            codes.iter().filter(|&&c| c == "E0410").count() >= 3,
            "expected >=3 E0410 (UInt8 overflow, UnitFloat, fixed array OOB), got {:?}",
            bad_rep.diagnostics
        );
        assert!(
            codes.iter().filter(|&&c| c == "E0205").count() >= 2,
            "expected >=2 E0205 (mixed int widths & mixed float widths), got {:?}",
            bad_rep.diagnostics
        );
        assert!(codes.contains(&"E0610"), "expected E0610 on bitfield overflow, got {:?}", codes);
        assert!(
            codes.iter().filter(|&&c| c == "E0800").count() >= 3,
            "expected >=3 E0800 (union read, ptr_read, extern call outside unsafe), got {:?}",
            bad_rep.diagnostics
        );
        assert!(codes.contains(&"E0206"), "expected E0206 on unknown offset_of field, got {:?}", codes);

        // 3. Cross-module `pub` visibility check (E0105)
        let mut mod_a = parse("fn secret_helper() Int { 7 }\npub fn pub_helper() Int { 1 }").unwrap();
        for it in &mut mod_a.items {
            if let taut_syntax::Item::Fn(f) = it {
                f.span.file_id = 1;
            }
        }
        let mut mod_b = parse("pub fn main() Int { secret_helper() + pub_helper() }").unwrap();
        for it in &mut mod_b.items {
            if let taut_syntax::Item::Fn(f) = it {
                f.span.file_id = 2;
            }
        }
        mod_a.items.extend(mod_b.items);
        let vis_rep = check_program(&mod_a);
        assert!(!vis_rep.ok);
        let vis_codes: Vec<&str> = vis_rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(
            vis_codes.contains(&"E0105"),
            "expected E0105 on cross-module private call, got {:?}",
            vis_rep.diagnostics
        );
    }

    #[test]
    fn c_call_ptr_unsafe_firewall_arity_and_type_checks() {
        let ok_src = r#"
fn f0() Int { 7 }
fn f2(a Int, b Int) Int { a + b }
pub fn main() Int {
    let p0 = c_fn_ptr(f0)
    let p2 = c_fn_ptr(f2) as Int
    let a = unsafe { c_call_ptr(p0) }
    let b = unsafe { c_call_ptr(p2, 19, 23) }
    let (r0, r1) = unsafe { c_call_ptr_pair(p2, 10, 20) }
    a + b + r0 + r1
}
"#;
        let ok_rep = check_program(&parse(ok_src).unwrap());
        assert!(ok_rep.ok, "valid c_call_ptr must pass: {:?}", ok_rep.diagnostics);

        let bad_src = r#"
fn f0() Int { 1 }
pure fn bad_pure(p Int) Int {
    unsafe { c_call_ptr(p) }
}
pub fn bad_calls() Int {
    let fp = c_fn_ptr(f0)
    let a = c_call_ptr(fp)
    let (x, y) = c_call_ptr_pair(fp)
    let b = unsafe { c_call_ptr() }
    let c = unsafe { c_call_ptr("not_a_ptr", 1) }
    let d = unsafe { c_call_ptr(fp, "bad_arg") }
    let e = unsafe { c_call_ptr(fp, 1, 2, 3, 4, 5, 6, 7, 8, 9) }
    a + x + y + b + c + d + e
}
"#;
        let bad_rep = check_program(&parse(bad_src).unwrap());
        assert!(!bad_rep.ok);
        let codes: Vec<&str> = bad_rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(
            codes.iter().filter(|&&c| c == "E0800").count() >= 2,
            "expected >=2 E0800 for c_call_ptr / c_call_ptr_pair outside unsafe, got {:?}",
            bad_rep.diagnostics
        );
        assert!(
            codes.iter().filter(|&&c| c == "E0202").count() >= 2,
            "expected >=2 E0202 for 0-arg and 10-arg c_call_ptr, got {:?}",
            bad_rep.diagnostics
        );
        assert!(
            codes.iter().filter(|&&c| c == "E0205").count() >= 2,
            "expected >=2 E0205 for non-pointer fn_ptr & Text arg, got {:?}",
            bad_rep.diagnostics
        );
    }


    #[test]
    fn enforces_package_visibility_test_isolation_and_thread_send() {
        // 1. Two files in the SAME package (file_packages[1] == file_packages[2] == 1):
        //    private helper call is ALLOWED!
        let mut same_pkg = parse("fn pkg_secret() Int { 9 }").unwrap();
        for it in &mut same_pkg.items {
            if let taut_syntax::Item::Fn(f) = it {
                f.span.file_id = 1;
            }
        }
        let mut sibling = parse("pub fn main() Int { pkg_secret() }").unwrap();
        for it in &mut sibling.items {
            if let taut_syntax::Item::Fn(f) = it {
                f.span.file_id = 2;
            }
        }
        same_pkg.items.extend(sibling.items);
        same_pkg.file_packages = vec![0, 1, 1];
        let rep_same = check_program(&same_pkg);
        assert!(
            rep_same.ok,
            "same-package private call must succeed, got {:?}",
            rep_same.diagnostics
        );

        // 2. Production file (file_id 2) calling helper defined in `*_test.taut` (file_id 1):
        //    MUST be rejected with E0107!
        same_pkg.test_file_ids = vec![1];
        let rep_iso = check_program(&same_pkg);
        assert!(!rep_iso.ok);
        assert!(
            rep_iso.diagnostics.iter().any(|d| d.code == "E0107"),
            "expected E0107 for production calling test-only helper, got {:?}",
            rep_iso.diagnostics
        );

        // 3. MVS Send check (E0810): capturing raw `MutPtr` in `thread_spawn` outside `unsafe` MUST fail!
        let bad_send = parse(r#"
pub fn spawn_raw_ptr() Int {
    let p = null_ptr[Int32]()
    let t = thread_spawn(|| {
        if ptr_is_null(p) { 1 } else { 0 }
    })
    thread_join(t)
}
"#)
        .unwrap();
        let rep_send = check_program(&bad_send);
        assert!(!rep_send.ok);
        assert!(
            rep_send.diagnostics.iter().any(|d| d.code == "E0810"),
            "expected E0810 on capturing raw MutPtr across thread_start, got {:?}",
            rep_send.diagnostics
        );
    }


    #[test]
    fn verifies_while_invariants_decreases_and_exit_propagation() {
        // Positive: Base Case + Inductive Step + decreases + exit propagation + list bounds elimination
        let good = parse(r#"
pub fn sum_verified(n Int where self >= 1 && self <= 32) Int {
    var xs List[Int] = list_filled(n, 1)
    var i = 0
    var acc = 0
    while i < n
        invariant 0 <= i && i <= n
        decreases n - i
    {
        xs[i] = i
        acc += xs[i]
        i += 1
    }
    ghost {
        assert i == n
    }
    acc
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(rep.ok, "valid while verification failed: {:?}", rep.diagnostics);
        assert!(
            rep.proved_safe_indices.len() >= 2,
            "expected >= 2 proved safe indices (write + read), got {:?}",
            rep.proved_safe_indices
        );

        // Negative 1: Bad Base Case (`i = -1` violates `0 <= i`) -> E0431
        let bad_base = parse(r#"
pub fn bad_base(n Int where self >= 1) Int {
    var i = -1
    while i < n
        invariant 0 <= i && i <= n
    {
        i += 1
    }
    i
}
"#)
        .unwrap();
        let r_base = check_program(&bad_base);
        assert!(!r_base.ok);
        assert!(
            r_base.diagnostics.iter().any(|d| d.code == "E0431"),
            "expected E0431 for bad while invariant base case, got {:?}",
            r_base.diagnostics
        );

        // Negative 2: Bad Inductive Step (`i += 2` violates `i <= n`) -> E0432
        let bad_step = parse(r#"
pub fn bad_step(n Int where self >= 1) Int {
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
    {
        i += 2
    }
    i
}
"#)
        .unwrap();
        let r_step = check_program(&bad_step);
        assert!(!r_step.ok);
        assert!(
            r_step.diagnostics.iter().any(|d| d.code == "E0432"),
            "expected E0432 for bad while invariant inductive step, got {:?}",
            r_step.diagnostics
        );

        // Negative 3: Non-decreasing `decreases` (`i += 0`) -> E0433
        let bad_dec = parse(r#"
pub fn bad_dec(n Int where self >= 1) Int {
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        decreases n - i
    {
        i += 0
    }
    i
}
"#)
        .unwrap();
        let r_dec = check_program(&bad_dec);
        assert!(!r_dec.ok);
        assert!(
            r_dec.diagnostics.iter().any(|d| d.code == "E0433"),
            "expected E0433 for non-decreasing while decreases clause, got {:?}",
            r_dec.diagnostics
        );
    }


    #[test]
    fn verifies_inout_old_ghost_lemma_float_real_bitvec_and_recursive_fuel() {
        let ws_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root");
        let adv_path = ws_root.join("examples/refinements/advanced_verification.taut");
        let prog = taut_pkg::load_program_with_imports(&adv_path).unwrap();
        let db = IncrementalDb::new();
        db.set_file("advanced_verification.taut", std::fs::read_to_string(&adv_path).unwrap());
        let rep = db.check_file("advanced_verification.taut").unwrap();
        assert!(rep.ok, "advanced_verification.taut failed: {:?}", rep.diagnostics);
        assert!(rep.proved_safe_indices.len() >= 2);
        assert!(db.vc_cache_entries() > 0, "expected persistent VC cache entries > 0");
        let _ = prog;

        // Negative controls:
        // 1. Wrong `old(x)` postcondition -> V1004
        // 2. Runtime mutation inside `ghost { ... }` -> E0702
        // 3. Unsound `ghost { assert ... }` -> E0434
        // 4. Symbolic Float refinement violation (`a + b` can be 2.0 > 1.0) -> E0410 with Z3 counterexample
        let bad = parse(r#"
pub type UnitFloat = Float where self >= 0.0 && self <= 1.0

pub fn bad_bump(inout x Int)
    ensures x == old(x) + 2
{
    x += 1
}

pub fn bad_ghost() Int {
    var x = 1
    ghost {
        x += 1
        assert 1 == 2
    }
    x
}

pub pure fn bad_float_sum(a UnitFloat, b UnitFloat) UnitFloat {
    a + b
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        let codes: Vec<&str> = r_bad.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"V1004"), "expected V1004 for bad old(x) ensures, got {:?}", codes);
        assert!(codes.contains(&"E0702"), "expected E0702 for ghost runtime mutation, got {:?}", codes);
        assert!(codes.contains(&"E0434"), "expected E0434 for unsound ghost assert, got {:?}", codes);
        assert!(codes.contains(&"E0410"), "expected E0410 for UnitFloat sum > 1.0, got {:?}", codes);
    }


    #[test]
    fn verifies_refinement_casts_as_try_cast_refine_cast_and_is_subtype() {
        let good = parse(r#"
pub type Range3to5 = Int where self >= 3 && self <= 5
pub type Range2to6 = Int where self >= 2 && self <= 6
pub type Range2to4 = Int where self >= 2 && self <= 4

pub pure fn ok_casts(x Range3to5) Int {
    let w1 Range2to6 = x as Range2to6
    let w2 = refine_cast[Range2to6](x)
    let _w Range2to6 = w2
    let n1 Result[Range2to4, Text] = refine_cast[Range2to4](x)
    let n2 Result[Range2to4, Text] = x as? Range2to4
    let sub = comptime if is_subtype[Range3to5, Range2to6]() { 1 } else { 0 }
    let v1 = match n1 { Ok(v) => v  Err(_) => 0 }
    let v2 = match n2 { Ok(v) => v  Err(_) => 0 }
    w1 + w2 + v1 + v2 + sub
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(rep.ok, "valid refinement casts failed: {:?}", rep.diagnostics);
        let rc_vals: Vec<&str> = rep.refine_cast_types.values().map(|s| s.as_str()).collect();
        assert!(rc_vals.contains(&"Range2to6"), "expected Range2to6 in refine_cast_types: {:?}", rc_vals);
        assert!(
            rc_vals.contains(&"Result[Range2to4, Text]"),
            "expected Result[Range2to4, Text] in refine_cast_types: {:?}",
            rc_vals
        );

        // Negative controls:
        // 1. Narrowing `Range3to5 as Range2to4` without `as?` or `refine_cast` -> E0410
        // 2. Disjoint `Range3to5 -> Range10to20` rejected with E0416 on `as`, `as?`, and `refine_cast`!
        let bad = parse(r#"
pub type Range3to5   = Int where self >= 3 && self <= 5
pub type Range2to4   = Int where self >= 2 && self <= 4
pub type Range10to20 = Int where self >= 10 && self <= 20

pub pure fn bad_casts(x Range3to5) Int {
    let a Range2to4 = x as Range2to4
    let b Range10to20 = x as Range10to20
    let c = x as? Range10to20
    let d = refine_cast[Range10to20](x)
    discard c
    discard d
    a + b
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        assert!(
            r_bad.diagnostics.iter().any(|d| d.code == "E0410"),
            "expected E0410 for narrowing Range3to5 as Range2to4, got {:?}",
            r_bad.diagnostics
        );
        let e0416_count = r_bad.diagnostics.iter().filter(|d| d.code == "E0416").count();
        assert!(
            e0416_count >= 3,
            "expected >= 3 E0416 diagnostics for disjoint Range3to5 -> Range10to20 casts, got {:?}",
            r_bad.diagnostics
        );
    }


    #[test]
    fn verifies_mir_overflow_proofs_escape_analysis_and_fip_contract() {
        let good = parse(r#"
import std.mem
pub type Small = Int where self >= 0 && self <= 1000
pub record Pair { a Int  b Int }

@mem.fip
pub pure fn swap_pair_in_place(p Pair) Pair {
    Pair { a = p.b, b = p.a }
}

pub pure fn bounded_sum(a Small, b Small) Int {
    let local = Pair { a = a + b, b = a * b }
    local.a + local.b
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(rep.ok, "valid MIR/@mem.fip program failed: {:?}", rep.diagnostics);
        assert!(
            rep.mir.fip_verified_fns.contains("swap_pair_in_place"),
            "expected swap_pair_in_place to be @mem.fip verified"
        );
        assert!(
            rep.mir.proved_no_overflow.len() >= 2,
            "expected bounded `a + b` and `a * b` to be proved overflow-free, got {:?}",
            rep.mir.proved_no_overflow
        );
        assert!(
            rep.mir
                .non_escaping_vars
                .get("bounded_sum")
                .is_some_and(|s| s.contains("local")),
            "expected `local` to be proved non-escaping in bounded_sum, got {:?}",
            rep.mir.non_escaping_vars
        );

        // Negative `@mem.fip` violations -> E0620
        let bad = parse(r#"
import std.mem
pub record Pair { a Int  b Int }

@mem.fip
pub pure fn bad_fip_alloc(x Int) Pair {
    let xs = [x, x]
    discard xs
    Pair { a = x, b = x }
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        let e0620_count = r_bad.diagnostics.iter().filter(|d| d.code == "E0620").count();
        assert!(
            e0620_count >= 2,
            "expected >= 2 E0620 diagnostics for bad @mem.fip (List + uncredited Record), got {:?}",
            r_bad.diagnostics
        );
    }


    #[test]
    fn verifies_const_param_refinements_quantifiers_arrays_and_higher_order_contracts() {
        // 1. Const-parameterized `Range[LO, HI]` + `refine_cast` + `is_subtype` + Z3 `forall`/`exists` Array invariants + HOF contracts
        let good = parse(r#"
pub type Range[LO Int, HI Int] = Int where self >= LO && self <= HI

pub pure fn widen_range(x Range[3, 5]) Range[2, 6] {
    let w = refine_cast[Range[2, 6]](x)
    let _w Range[2, 6] = w
    w
}

pub pure fn narrow_range(x Range[3, 5]) Result[Range[2, 4], Text] {
    refine_cast[Range[2, 4]](x)
}

pub pure fn neg_range(x Range[-5, -1]) Range[-10, 0] {
    x as Range[-10, 0]
}

pub pure fn comptime_param_sub() Int {
    let a = comptime if is_subtype[Range[3, 5], Range[2, 6]]() { 1 } else { 0 }
    let b = comptime if is_subtype[Range[3, 5], Range[2, 4]]() { 10 } else { 0 }
    a + b
}

pub fn fill_positive(n Int where self >= 1 && self <= 64) Int {
    var xs List[Int] = list_filled(n, 0)
    ghost {
        assert forall k in 0..n: xs[k] == 0
    }
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i: xs[k] >= 1
        decreases n - i
    {
        xs[i] = i + 1
        i += 1
    }
    ghost {
        assert forall k in 0..n: xs[k] >= 1
        assert exists k in 0..n: xs[k] >= 1
    }
    xs[0]
}

pub pure fn apply_refined(x Range[1, 10], f fn(Range[1, 10]) Range[2, 20]) Range[2, 20] {
    f(x)
}

pub pure fn use_hof(x Range[1, 10]) Range[2, 20] {
    apply_refined(x, |v| v + 1)
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(
            rep.ok,
            "const refinements / quantifiers / HOF program failed: {:?}",
            rep.diagnostics
        );
        let rc_vals: Vec<&str> = rep.refine_cast_types.values().map(|s| s.as_str()).collect();
        assert!(rc_vals.contains(&"Range[2, 6]"), "got {:?}", rc_vals);
        assert!(rc_vals.contains(&"Result[Range[2, 4], Text]"), "got {:?}", rc_vals);

        // 2. Negative controls:
        //    - Disjoint `Range[3, 5]` -> `Range[10, 20]` -> E0416
        //    - Bad `forall` inductive invariant -> E0432
        //    - Bad HOF lambda return (`|v| v - 5` violates `Range[2, 20]`) -> E0410
        //    - Bad indirect HOF call (`f(0)` violates `Range[1, 10]`) -> E0410
        let bad = parse(r#"
pub type Range[LO Int, HI Int] = Int where self >= LO && self <= HI

pub pure fn bad_disjoint(x Range[3, 5]) Int {
    discard refine_cast[Range[10, 20]](x)
    0
}

pub fn bad_quant_loop(n Int where self >= 1) Int {
    var xs List[Int] = list_filled(n, 0)
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i: xs[k] >= 5
    {
        xs[i] = 1
        i += 1
    }
    0
}

pub pure fn apply_refined(x Range[1, 10], f fn(Range[1, 10]) Range[2, 20]) Range[2, 20] {
    discard f(0)
    f(x)
}

pub pure fn bad_hof(x Range[1, 10]) Range[2, 20] {
    apply_refined(x, |v| v - 5)
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        let codes: Vec<&str> = r_bad.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"E0416"), "expected E0416 for disjoint Range[3,5]->Range[10,20], got {:?}", codes);
        assert!(codes.contains(&"E0432"), "expected E0432 for bad forall loop invariant, got {:?}", codes);
        assert!(
            codes.iter().filter(|c| **c == "E0410").count() >= 2,
            "expected >= 2 E0410 for HOF lambda return and HOF call arg violations, got {:?}",
            r_bad.diagnostics
        );
    }


    #[test]
    fn exports_independent_smtlib2_proof_certificates_verified_offline_by_z3_and_evolve_migration() {
        let ws_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root");
        let adv_path = ws_root.join("examples/refinements/advanced_verification.taut");
        let prog = taut_pkg::load_program_with_imports(&adv_path).unwrap();

        begin_proof_recording();
        let rep = check_program(&prog);
        let certs = end_proof_recording();
        assert!(rep.ok);
        assert!(
            certs.len() >= 5,
            "expected >= 5 exported L1 SMT-LIB2 proof certificates, got {}",
            certs.len()
        );

        let cert_dir = std::env::temp_dir().join(format!("taut_proof_certs_{}", std::process::id()));
        let count = export_proof_certificates(&cert_dir, &certs).unwrap();
        assert_eq!(count, certs.len());
        assert!(cert_dir.join("proof_manifest.json").is_file());

        // Independently re-verify exported `.smt2` certificates directly with `z3` (TCB minimization)!
        for c in certs.iter().take(4) {
            let f = cert_dir.join(format!("vc_{:04}_{}.smt2", c.index, &c.sha256[..12]));
            let out = std::process::Command::new("z3").arg(&f).output().unwrap();
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success() && stdout.trim() == "unsat",
                "independent Z3 re-check of {} failed: stdout={} stderr={}",
                f.display(),
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let _ = std::fs::remove_dir_all(&cert_dir);
    }


    #[test]
    fn verifies_tier2_stack_promotion_arena_safety_incremental_early_cutoff_and_parallel_smt() {
        let src_ok = r#"
import std.mem
pub record Pair {
    x Int
    y Int
}

@mem.arena
pub fn arena_sum(n Int where self >= 0 && self <= 100) Int {
    var xs = list_filled(n, 3)
    var i = 0
    var acc = 0
    while i < n invariant i >= 0 && i <= n {
        let p = Pair { x = xs[i], y = i }
        acc = acc + p.x + p.y
        i += 1
    }
    acc
}
"#;
        let prog = parse(src_ok).unwrap();
        let rep = check_program(&prog);
        assert!(rep.ok, "unexpected diags: {:?}", rep.diagnostics);
        assert!(rep.mir.arena_verified_fns.contains("arena_sum"));
        assert!(
            rep.mir
                .stack_promotable_vars
                .get("arena_sum")
                .is_some_and(|s| s.contains("p")),
            "expected local immutable scalar record `p` to be stack-promotable, got {:?}",
            rep.mir.stack_promotable_vars
        );

        // Negative test: `@mem.arena` function returning heap type `Pair` must fail with E0621
        let src_bad = r#"
import std.mem
pub record Pair {
    x Int
    y Int
}

@mem.arena
pub fn bad_arena_escape() Pair {
    Pair { x = 1, y = 2 }
}
"#;
        let rep_bad = check_program(&parse(src_bad).unwrap());
        assert!(!rep_bad.ok);
        assert!(
            rep_bad.diagnostics.iter().any(|d| d.code == "E0621"),
            "expected E0621 for @mem.arena returning heap type, got {:?}",
            rep_bad.diagnostics
        );

        // Signature-level Early Cutoff in IncrementalDb: edit function body only, keep signature identical!
        let db = IncrementalDb::new();
        let v1 = "pub pure fn add1(x Int) Int { x + 1 }\npub pure fn add2(x Int) Int { x + 2 }\n";
        let v2 = "pub pure fn add1(x Int) Int { x + 1 }\npub pure fn add2(x Int) Int { x + 1 + 1 }\n";
        db.set_file("inc.taut", v1);
        let r1 = db.check_file("inc.taut").unwrap();
        assert!(r1.ok);
        assert_eq!(program_signature_hash(&parse(v1).unwrap()), program_signature_hash(&parse(v2).unwrap()));
        db.set_file("inc.taut", v2);
        let r2 = db.check_file("inc.taut").unwrap();
        assert!(r2.ok);
        let st = db.stats();
        assert!(
            st.early_cutoffs >= 1 && st.fn_cache_hits >= 1,
            "expected early cutoff and unchanged fn cache hit, got {:?}",
            st
        );

        // Parallel Z3 VC batch solver
        let mut qs = Vec::new();
        for k in 1..=4 {
            let mut q = smt::SmtQuery::new(std::collections::BTreeMap::new());
            q.vars.insert("x".into(), smt::SmtSort::Int);
            q.premises.push(format!("(> x {})", k));
            q.goal = format!("(>= x {})", k + 1);
            qs.push(q);
        }
        let outcomes = solve_batch_parallel(&qs);
        assert_eq!(outcomes.len(), 4);
        assert!(outcomes.iter().all(|o| *o == smt::SmtOutcome::Proved));
    }


    #[test]
    fn verifies_effect_polymorphism_z3_adt_sets_proof_audit_repro_test_and_l2_liveness() {
        // 1. Effect Polymorphism (ADR-0001 D04): `[T, U, effect E] / E` works in both pure & impure callers!
        let eff_ok = r#"
pub fn apply_eff[T, U, effect E](x T, f fn(T) U / E) U / E {
    f(x)
}

pub fn log_val(x Int) Int / io {
    discard print(x)
    x
}

pub pure fn pure_caller(v Int) Int {
    apply_eff(v, |n| n + 1)
}

pub fn impure_caller(v Int) Int / io {
    apply_eff(v, |n| log_val(n))
}
"#;
        let rep_eff = check_program(&parse(eff_ok).unwrap());
        assert!(rep_eff.ok, "effect polymorphism failed: {:?}", rep_eff.diagnostics);

        // Negative control: calling `/ io` inside `pure fn` MUST fail with E0610
        let eff_bad = r#"
pub fn log_val(x Int) Int / io {
    discard print(x)
    x
}

pub pure fn illegal_pure(v Int) Int {
    log_val(v)
}
"#;
        let rep_bad = check_program(&parse(eff_bad).unwrap());
        assert!(!rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0610"));

        // 2. Z3 Algebraic Datatype (`Option[Int]`) & Set (`(Array Int Bool)`) SMT Theories!
        let mut q_adt = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_adt.vars.insert("x".into(), smt::SmtSort::Int);
        q_adt.vars.insert("opt".into(), smt::SmtSort::OptionInt);
        q_adt.premises.push("(> x 5)".into());
        q_adt.premises.push("(= opt (TN_Some x))".into());
        q_adt.goal = "(and ((_ is TN_Some) opt) (> (tn_some_val opt) 5))".into();
        assert_eq!(q_adt.solve(), smt::SmtOutcome::Proved);

        let mut q_set = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_set.vars.insert("k".into(), smt::SmtSort::Int);
        q_set.vars.insert("__set__s".into(), smt::SmtSort::IntSet);
        q_set.vars.insert("__set__s2".into(), smt::SmtSort::IntSet);
        q_set.premises.push("(= __set__s2 (store __set__s k true))".into());
        q_set.goal = "(select __set__s2 k)".into();
        assert_eq!(q_set.solve(), smt::SmtOutcome::Proved);

        // 3. Independent Multi-Solver Proof Certificate Auditor (`verify_proof_certificates_dir`)
        let cert_dir = std::env::temp_dir().join(format!("taut_audit_p2_{}", std::process::id()));
        begin_proof_recording();
        let _ = q_adt.solve();
        let _ = q_set.solve();
        let certs = end_proof_recording();
        assert!(!certs.is_empty());
        let _ = export_proof_certificates(&cert_dir, &certs).unwrap();
        let audit = verify_proof_certificates_dir(&cert_dir, "auto").unwrap();
        let first = &certs[0];
        let path = cert_dir.join(format!("vc_{:04}_{}.smt2", first.index, &first.sha256[..12]));
        std::fs::write(&path, format!("{}\n; replay annotation\n", first.smtlib2)).unwrap();
        let changed = verify_proof_certificates_dir(&cert_dir, "auto").unwrap();
        assert!(!changed.ok && changed.failed.iter().any(|s| s.contains("SHA-256 mismatch")));
        let _ = std::fs::remove_dir_all(&cert_dir);
        assert!(audit.ok && audit.verified == audit.total && audit.total >= 2, "audit failed: {:?}", audit);

        // 4. Counterexample-to-Test synthesis
        let bad_prog = parse("pub pure fn bad_inc(x Int) Int ensures result > 10 { x + 1 }").unwrap();
        let bad_rep = check_program(&bad_prog);
        assert!(!bad_rep.ok);
        let repro_src = emit_repro_test_from_diagnostics("bad.taut", Some(&bad_prog), &bad_rep.diagnostics);
        assert!(
            repro_src.contains("@test fn repro_bad_inc_1()")
                && repro_src.contains("bad_inc(ce_x)")
                && !repro_src.contains("TODO"),
            "expected concrete runnable repro test without TODO, got:\n{}",
            repro_src
        );

        // 5. L2 Temporal Liveness (`eventually` / `leads_to`) & JSONL Trace Replay
        let live_results = check_builtin_liveness();
        assert!(!live_results.is_empty() && live_results.iter().all(|r| r.passed));
        let trace_path = std::env::temp_dir().join(format!("taut_trace_p2_{}.jsonl", std::process::id()));
        let trace_lines = [
            serde_json::to_string(&TraceEvent::ClaimSlice {
                session_id: "s1".into(),
                worker_id: "w1".into(),
                branch_id: 1,
                exec_epoch: 1,
            }).unwrap(),
            serde_json::to_string(&TraceEvent::ProxyEmit {
                session_id: "s1".into(),
                branch_id: 1,
                exec_epoch: 1,
                run_id: "r1".into(),
                seq: 1,
            }).unwrap(),
        ];
        std::fs::write(&trace_path, trace_lines.join("\n")).unwrap();
        let tr = replay_trace_jsonl_file(&trace_path).unwrap();
        let _ = std::fs::remove_file(&trace_path);
        assert!(tr.ok && tr.events_checked == 2);
    }


    #[test]
    fn verifies_r2_checkfree_linear_tokens_exclusivity_no_await_in_locks_and_repro() {
        // 1. `@verify.checkfree` positive control: all indices proved safe & all ops proved overflow-free + nonzero div
        let cf_ok = parse(
            r#"
import std.verify
@verify.checkfree
pub pure fn safe_kernel(a Int where 0 <= self && self <= 100, b Int where 1 <= self && self <= 100) Int {
    let xs = list_filled(4, 1)
    var s = a + b
    var i = 0
    while i < 4 invariant 0 <= i && i <= 4 && 0 <= s && s <= 200 + 10 * i {
        let v = xs[i]
        if 0 <= v && v <= 10 {
            s = s + v
        }
        i = i + 1
    }
    s / b
}
"#,
        )
        .unwrap();
        let cf_ok_rep = check_program(&cf_ok);
        assert!(cf_ok_rep.ok, "@verify.checkfree positive failed: {:?}", cf_ok_rep.diagnostics);
        assert!(cf_ok_rep.mir.checkfree_verified_fns.contains("safe_kernel"));

        // 2. `@verify.checkfree` negative control: unproved bounds & unproved overflow -> E0622
        let cf_bad = parse(
            r#"
import std.verify
@verify.checkfree
pub pure fn unsafe_kernel(xs List[Int], i Int, x Int, y Int) Int {
    let v = xs[i]
    v + x + y
}
"#,
        )
        .unwrap();
        let cf_bad_rep = check_program(&cf_bad);
        assert!(!cf_bad_rep.ok);
        assert!(
            cf_bad_rep.diagnostics.iter().any(|d| d.code == "E0622"),
            "expected E0622 for unproved @verify.checkfree ops, got {:?}",
            cf_bad_rep.diagnostics
        );

        // 3. `@linear` / `@must_use` resource tokens: positive (consumed) vs negative (dropped / double-consumed -> E0821)
        let lin_ok = parse(
            r#"
import std.mem

@linear
pub record TxToken {
    id Int
}

@mem.consume
pub fn commit(t TxToken) Int {
    t.id
}

pub fn good_tx() Int {
    let tx = TxToken { id = 7 }
    let id_peek = tx.id
    commit(tx) + id_peek
}
"#,
        )
        .unwrap();
        let lin_ok_rep = check_program(&lin_ok);
        assert!(lin_ok_rep.ok, "linear positive failed: {:?}", lin_ok_rep.diagnostics);

        let lin_drop = parse(
            r#"
@linear
pub record TxToken {
    id Int
}

pub fn leak_tx() Int {
    let tx = TxToken { id = 7 }
    tx.id
}
"#,
        )
        .unwrap();
        let lin_drop_rep = check_program(&lin_drop);
        assert!(
            lin_drop_rep.diagnostics.iter().any(|d| d.code == "E0821" && d.message.contains("dropped without being consumed")),
            "expected E0821 dropped linear token, got {:?}",
            lin_drop_rep.diagnostics
        );

        let lin_double = parse(
            r#"
import std.mem

@linear
pub record TxToken {
    id Int
}

@mem.consume
pub fn commit(t TxToken) Int { t.id }

pub fn double_tx() Int {
    let tx = TxToken { id = 7 }
    let a = commit(tx)
    let b = commit(tx)
    a + b
}
"#,
        )
        .unwrap();
        let lin_double_rep = check_program(&lin_double);
        assert!(
            lin_double_rep.diagnostics.iter().any(|d| d.code == "E0821" && d.message.contains("use-after-consume")),
            "expected E0821 double-consume, got {:?}",
            lin_double_rep.diagnostics
        );

        // 4. Law of Exclusivity (`E0820`): disjoint fields ok, overlapping `inout` projections & `inout`+read rejected
        let excl_prog = parse(
            r#"
pub record Pair {
    a Int
    b Int
}

pub fn bump_both(inout x Int, inout y Int) {
    x += 1
    y += 1
}

pub fn bump_pair_and_field(inout p Pair, inout x Int) {
    p.a += 1
    x += 1
}

pub fn bump_pair_and_read(inout p Pair, q Pair) Int {
    p.a += 1
    q.a
}

pub fn ok_disjoint() {
    var p = Pair { a = 1, b = 2 }
    bump_both(p.a, p.b)
}

pub fn bad_overlap() Int {
    var p = Pair { a = 1, b = 2 }
    bump_pair_and_field(p, p.a)
    bump_pair_and_read(p, p)
}
"#,
        )
        .unwrap();
        let excl_rep = check_program(&excl_prog);
        let e0820_count = excl_rep.diagnostics.iter().filter(|d| d.code == "E0820").count();
        assert!(
            e0820_count >= 2,
            "expected >=2 E0820 exclusivity errors (projection overlap + read alias), got {:?}",
            excl_rep.diagnostics
        );

        // 5. No-`await` inside `mutate` / `mutex_lock` critical sections (`E0603`)
        let crit_prog = parse(
            r#"
pub record Counter {
    n Int where self >= 0
}

pub async fn bad_await_in_mutate_and_lock() Int {
    var c = Counter { n = 1 }
    mutate c {
        let v = await yield_val(1)
        c.n = c.n + v
    }
    let m = mutex_new(10)
    mutex_lock(m)
    let w = await yield_val(2)
    mutex_unlock(m)
    c.n + w
}
"#,
        )
        .unwrap();
        let crit_rep = check_program(&crit_prog);
        let e0603_count = crit_rep.diagnostics.iter().filter(|d| d.code == "E0603").count();
        assert!(
            e0603_count >= 2,
            "expected >=2 E0603 errors (mutate + mutex_lock), got {:?}",
            crit_rep.diagnostics
        );
    }


    #[test]
    fn verifies_g0_contextual_keywords_linear_borrow_match_2d_bounds_and_auto_invariants() {
        // 1. De-reserved domain keywords work cleanly as ordinary variable/field/param/pattern names
        let kw_prog = parse(
            r#"
pub record LayoutBox {
    bounds Int
    output Int
    view Int
    stream Int
    protocol Int
    reactive Int
    subscriber Int
    policy Int
    from Int
    bind Int
}

pub pure fn use_domain_names(protocol Int, view Int, bounds Int, output Int, stream Int) Int {
    let reactive = protocol + view
    let subscriber = bounds + output
    let policy = stream + reactive
    let box = LayoutBox {
        bounds = bounds,
        output = output,
        view = view,
        stream = stream,
        protocol = protocol,
        reactive = reactive,
        subscriber = subscriber,
        policy = policy,
        from = 1,
        bind = 2,
    }
    match Some(box.view) {
        Some(from) => from + box.protocol + box.bounds + box.output + box.stream + box.bind,
        None => 0,
    }
}
"#,
        )
        .unwrap();
        let kw_rep = check_program(&kw_prog);
        assert!(kw_rep.ok, "contextual keywords failed: {:?}", kw_rep.diagnostics);

        // 2. `@linear` borrow (`inout self` / `@mem.borrow`) vs consume (by-value) + `Result[LinearT, E]` in `match`
        let lin_borrow_ok = parse(
            r#"
import std.mem

@linear
pub record RenderPass {
    draws Int
}

impl RenderPass {
    pub fn draw(inout self, count Int) {
        self.draws = self.draws + count
    }

    pub fn end_pass(self) Int {
        self.draws
    }
}

@mem.borrow
pub fn inspect_pass(p RenderPass) Int {
    p.draws
}

pub fn open_pass(ok Bool) Result[RenderPass, Int] {
    if ok {
        Ok(RenderPass { draws = 0 })
    } else {
        Err(1)
    }
}

pub fn good_render(ok Bool) Int {
    let res = open_pass(ok)
    match res {
        Ok(p) => {
            var pass = p
            pass.draw(3)
            let d = inspect_pass(pass)
            pass.draw(2)
            pass.end_pass() + d
        },
        Err(e) => e,
    }
}
"#,
        )
        .unwrap();
        let lin_borrow_rep = check_program(&lin_borrow_ok);
        assert!(
            lin_borrow_rep.ok,
            "linear borrow + match Result[LinearT, E] positive failed: {:?}",
            lin_borrow_rep.diagnostics
        );

        // Negative control: dropping linear payload inside `match Result.Ok(p)` OR using after `end_pass()` -> E0821
        let lin_borrow_bad = parse(
            r#"
@linear
pub record RenderPass {
    draws Int
}

impl RenderPass {
    pub fn draw(inout self, count Int) {
        self.draws = self.draws + count
    }

    pub fn end_pass(self) Int {
        self.draws
    }
}

pub fn open_pass() Result[RenderPass, Int] {
    Ok(RenderPass { draws = 0 })
}

pub fn bad_drop_in_match() Int {
    match open_pass() {
        Ok(p) => {
            var pass = p
            pass.draw(1)
            42
        },
        Err(e) => e,
    }
}

pub fn bad_use_after_end() Int {
    var pass = RenderPass { draws = 0 }
    let n = pass.end_pass()
    pass.draw(1)
    n
}
"#,
        )
        .unwrap();
        let lin_bad_rep = check_program(&lin_borrow_bad);
        let e0821_count = lin_bad_rep.diagnostics.iter().filter(|d| d.code == "E0821").count();
        assert!(
            e0821_count >= 2,
            "expected >=2 E0821 errors (dropped in match + use after consume), got {:?}",
            lin_bad_rep.diagnostics
        );

        // 3. 2D grid bounds (`0 <= y < h && 0 <= x < w => 0 <= y * w + x < len(grid)`) + canonical loop auto-invariants + `List[RefinedT]`
        let grid_prog = parse(
            r#"
pub type PosInt = Int where self > 0

pub record Grid2D {
    width Int where self > 0
    height Int where self > 0
    cells List[PosInt]
}

pub pure fn grid_read_and_div(
    grid List[PosInt],
    w Int where 1 <= self && self <= 1024,
    h Int where 1 <= self && self <= 1024,
) Int
    requires len(grid) == w * h
{
    var acc = 0
    var y = 0
    while y < h {
        var x = 0
        while x < w {
            let cell = grid[y * w + x]
            acc = acc + 1000 / cell
            x += 1
        }
        y += 1
    }
    acc
}

pub pure fn sum_auto_inv(xs List[Int]) Int {
    var total = 0
    var i = 0
    while i < len(xs) {
        total = total + xs[i]
        i += 1
    }
    total
}
"#,
        )
        .unwrap();
        let grid_rep = check_program(&grid_prog);
        assert!(
            grid_rep.ok,
            "2D grid + List[PosInt] + auto-invariants failed: {:?}",
            grid_rep.diagnostics
        );
        // Both `grid[y * w + x]` AND `xs[i]` must be proved safe without manual `invariant` annotations!
        assert!(
            grid_rep.mir.proved_safe_indices.len() >= 2,
            "expected >=2 proved safe indices (2D grid + auto-inv loop), got {:?}",
            grid_rep.mir.proved_safe_indices
        );
        // `1000 / cell` must also be proved nonzero from `List[PosInt]` (no E0401)!
        assert!(
            grid_rep.proofs.iter().any(|p| p.obligation.contains("!= 0") || p.obligation.contains("div")),
            "expected `1000 / cell` nonzero divisor proof via List[PosInt], proofs={:?}",
            grid_rep.proofs
        );
    }
