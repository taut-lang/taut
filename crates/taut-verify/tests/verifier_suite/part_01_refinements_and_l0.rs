use super::*;


    #[test]
    fn proves_odd_plus_odd_and_date_in_l0_without_z3() {
        let src = r#"
pub alias Odd  = Int64 where self % 2 != 0
pub alias Even = Int64 where self % 2 == 0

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
    d.year -= 1
    if d.month == 2 && d.day == 29 && !is_leap_year(d.year) {
        d.day = 28
    }
}
"#;
        let rep = check_program(&parse(safe_src).unwrap());
        assert!(rep.ok, "safe mutate should verify cleanly: {:?}", rep.diagnostics);

        let buggy_src = safe_src.replace(
            "if d.month == 2 && d.day == 29 && !is_leap_year(d.year) {\n        d.day = 28\n    }",
            "",
        );
        let bad_rep = check_program(&parse(&buggy_src).unwrap());
        assert!(!bad_rep.ok, "buggy mutate without Feb-29 clamp MUST be rejected by Z3!");
        assert!(bad_rep.diagnostics.iter().any(|d| d.code == "E0421"));
    }


    #[test]
    fn incremental_db_memoizes_and_invalidates_on_change() {
        let db = IncrementalDb::new();
        let src = "pub alias Odd = Int64 where self % 2 != 0\npub pure fn id_odd(x Odd) Odd { x }\n";
        assert!(db.set_file("a.taut", src));
        let r1 = db.check_file("a.taut").unwrap();
        assert!(r1.ok);
        let r2 = db.check_file("a.taut").unwrap();
        assert!(r2.ok);
        let st = db.stats();
        assert_eq!(st.check_misses, 1);
        assert_eq!(st.check_hits, 1);
        assert!(!db.set_file("a.taut", src)); // unchanged -> early cutoff
        assert!(db.set_file("a.taut", "pub alias Even = Int64 where self % 2 == 0\n"));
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
pub async fn a(v Int) Int { yield_val(v).await }
pub fn bad_sync(v Int) Int { a(v).await }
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
pub alias NonNegative = Int where self >= 0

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
pub alias NonNegative = Int where self >= 0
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
pub alias NonNegative = Int where self >= 0
pub alias HexNibble   = Int where 0 <= self && self <= 15
pub alias MaxBytes    = Int where self >= 64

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
pub alias NonNegative = Int where self >= 0

pub trait Scorer {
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
pub trait Scorer {
    pure fn score(self, x Int) Int
        ensures result >= 0
}

pub trait Factory {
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
pub trait Tool {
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
pub trait Item {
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
pub trait Eq {
    pure fn eq(self, other Self) Bool
}

pub trait Hash {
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
pub alias NonNegative = Int where self >= 0

pub trait Display {
    pure fn display(self) Text
}
pub trait PartialEq {
    pure fn eq(self, other Self) Bool
}
pub trait Eq: PartialEq {}
pub trait Hash {
    pure fn hash(self) NonNegative[Int]
}

impl Display for Int {
    pub pure fn display(self) Text { "int" }
}
impl Display for Text {
    pub pure fn display(self) Text { self }
}
impl PartialEq for Int {
    pub pure fn eq(self, other Int) Bool { self == other }
}
impl Eq for Int {}
impl Hash for Int {
    pub pure fn hash(self) NonNegative[Int] { self & 9223372036854775807 }
}
impl PartialEq for Text {
    pub pure fn eq(self, other Text) Bool { self == other }
}
impl Eq for Text {}
impl Hash for Text {
    pub pure fn hash(self) NonNegative[Int] { len(self) }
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
pub alias UnitFloat = Float where 0.0 <= self && self <= 1.0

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
        volatile_write(p1, 42.as(Int32))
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
pub alias UnitFloat = Float where 0.0 <= self && self <= 1.0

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
    over.as!(Int)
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

