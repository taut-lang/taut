/* Verified Taut Playground Presets spanning all orthogonal language pillars. */
window.TAUT_PRESETS = [
  {
    id: "refinements",
    title: "Refinements & L0 Proofs",
    pillar: "Refinements",
    defaultAction: "run",
    description: "Subtype predicates proved instantaneously in L0 with zero Z3 spawn. Change 42 to 120 to trigger compile-time E0410.",
    source: `// Pillar 1: Refinement Types & L0 Fast-Path Verification
// Try changing \`remaining(42)\` to \`remaining(120)\` and click Check!

pub alias Percent = Int where 0 <= self && self <= 100

pub pure fn clamp_percent(x Int) Percent {
    if x < 0 { 0 } else if x > 100 { 100 } else { x }
}

pub pure fn remaining(used Percent) Percent {
    100 - used
}

pub fn main() Int {
    let used Percent = clamp_percent(42)
    let left Percent = remaining(used)
    print(left)
    left
}
`
  },
  {
    id: "date-record",
    title: "Dependent Date Record",
    pillar: "Refinements",
    defaultAction: "check",
    description: "Dependent record fields (`day <= days_in_month(year, month)`) + parity algebra (`Odd + Odd -> Even`) proved in L0.",
    source: `// Dependent Record Invariants & Parity Algebra (100% L0 in-browser!)
// Try changing \`year = 2024\` to \`year = 2023\` (non-leap Feb 29) and click Check!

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

pub fn main() Int {
    let d Date = valid_leap()
    let sum Even = add_odds(3, 5)
    print(d.day)
    print(sum)
    d.day + sum
}
`
  },
  {
    id: "state-machine",
    title: "Code-as-Verification + ghost",
    pillar: "Code-as-Verification",
    defaultAction: "modelcheck",
    description: "Executable `impl StateMachine` with `ghost` history field, exhaustive Shared-MIR BFS, paired negative control (`fault_traversed`), and zero runtime overhead.",
    source: `// Pillar 2: Code-as-Verification (impl StateMachine + @verify.model_check + ghost)
// The EXACT SAME step MIR runs in production AND in the exhaustive model checker.
// ghost ever_revoked Bool exists only for proof invariants and is ERASED in Cranelift & LLVM!

import std.verify

pub enum LeaseEvent {
    Acquire
    Revoke
}

pub enum LeaseReject {
    Disabled
}

pub record Lease {
    owner Int
    epoch Int
    allow_reopen_bug Bool
    ghost ever_revoked Bool
}

pub pure fn init_safe() Lease {
    Lease { owner = 0, epoch = 0, allow_reopen_bug = false, ever_revoked = false }
}

pub pure fn init_buggy() Lease {
    Lease { owner = 0, epoch = 0, allow_reopen_bug = true, ever_revoked = false }
}

pub pure fn lease_events(s Lease) List[LeaseEvent] {
    [Acquire, Revoke]
}

impl StateMachine for Lease {
    type Event = LeaseEvent
    type Rejection = LeaseReject

    pub pure fn step(self, event LeaseEvent) Result[Lease, LeaseReject] {
        match event {
            Acquire => {
                if self.owner == 0 && self.epoch < 2 && (self.allow_reopen_bug || self.epoch == 0) {
                    Ok(Lease { ..self, owner = 1, epoch = self.epoch + 1 })
                } else {
                    Err(Disabled)
                }
            }
            Revoke => {
                if self.owner == 1 {
                    Ok(Lease { ..self, owner = 0, ever_revoked = true })
                } else {
                    Err(Disabled)
                }
            }
        }
    }
}

pub pure fn revoked_never_reacquires(s Lease) Bool {
    !(s.ever_revoked && s.owner == 1)
}

// Safe baseline: exhaustively explores every reachable state
@verify.model_check(
    init = init_safe,
    events = lease_events,
    invariants = [revoked_never_reacquires],
    max_states = 128
)
pub pure fn verify_lease_safe() Bool { true }

// Paired negative control: proves the invariant is NOT vacuous (fault_traversed = true)
@verify.model_check(
    baseline = verify_lease_safe,
    init = init_buggy,
    events = lease_events,
    invariants = [revoked_never_reacquires],
    expect_violation = "revoked_never_reacquires",
    max_states = 128
)
pub pure fn verify_lease_reopen_bug_caught() Bool { true }
`
  },
  {
    id: "ghost-leak",
    title: "Ghost Non-Interference (E0703)",
    pillar: "Code-as-Verification",
    defaultAction: "check",
    description: "Compile-time non-interference rejects any production branch or write depending on a `ghost` field before runtime layout erasure.",
    source: `// Ghost Non-Interference (E0703):
// ghost fields are erased from runtime structs (notice the Ghost Erasure panel!).
// Therefore production code may UPDATE ghost fields, but may NEVER branch on or return them.
// Click Check to see E0703 reject bad_branch, then fix it to return l.balance!

pub record Ledger {
    balance Int
    ghost ever_overdrawn Bool
}

// Valid: production update can maintain ghost history
pub pure fn withdraw(l Ledger, amount Int) Ledger {
    let next_bal = l.balance - amount
    Ledger {
        balance = next_bal,
        ever_overdrawn = l.ever_overdrawn || (next_bal < 0)
    }
}

// Invalid (E0703): production control flow depends on erased ghost field!
pub pure fn bad_branch(l Ledger) Int {
    if l.ever_overdrawn { 0 } else { l.balance }
}
`
  },
  {
    id: "liveness-fairness",
    title: "WF vs SF Liveness (Tarjan SCC)",
    pillar: "Code-as-Verification",
    defaultAction: "modelcheck",
    description: "Demonstrates TLA+-grade temporal liveness (`leads_to`): Strong Fairness (`SF`) proves termination across crash cutpoints; Weak Fairness (`WF`) catches the crash-loop lasso.",
    source: `// Temporal Liveness & Fairness (leads_to + weak_fair vs strong_fair):
// A two-phase settlement can suffer a crash before marking settled.
// Under Strong Fairness (SF), MarkSettled eventually fires despite crash interruptions.
// Under Weak Fairness (WF) alone, Taut's Tarjan-SCC checker finds the exact crash-loop lasso!

import std.verify

pub enum OutboxEvent {
    Enqueue
    Settle
    CrashBeforeMark
    MarkSettled
}

pub enum OutboxReject { Disabled }

pub record Outbox {
    pending Bool
    settled_unmarked Bool
    done Bool
}

pub pure fn init_outbox() Outbox {
    Outbox { pending = true, settled_unmarked = false, done = false }
}

pub pure fn outbox_events(s Outbox) List[OutboxEvent] {
    [Enqueue, Settle, CrashBeforeMark, MarkSettled]
}

impl StateMachine for Outbox {
    type Event = OutboxEvent
    type Rejection = OutboxReject

    pub pure fn step(self, ev OutboxEvent) Result[Outbox, OutboxReject] {
        match ev {
            Enqueue => Err(Disabled)
            Settle => {
                if self.pending && !self.settled_unmarked && !self.done {
                    Ok(Outbox { ..self, settled_unmarked = true })
                } else {
                    Err(Disabled)
                }
            }
            CrashBeforeMark => {
                if self.settled_unmarked {
                    Ok(Outbox { ..self, settled_unmarked = false })
                } else {
                    Err(Disabled)
                }
            }
            MarkSettled => {
                if self.settled_unmarked {
                    Ok(Outbox { ..self, pending = false, settled_unmarked = false, done = true })
                } else {
                    Err(Disabled)
                }
            }
        }
    }
}

pub pure fn is_pending(s Outbox) Bool { s.pending }
pub pure fn is_done(s Outbox) Bool { s.done }
pub pure fn consistent(s Outbox) Bool { !(s.done && s.pending) }

// PASS: Strong fairness on MarkSettled proves pending ~> done
@verify.model_check(
    init = init_outbox,
    events = outbox_events,
    invariants = [consistent],
    leads_to = [(is_pending, is_done)],
    weak_fair = [Settle],
    strong_fair = [MarkSettled],
    max_states = 64
)
pub pure fn verify_liveness_with_sf() Bool { true }

// NEGATIVE CONTROL: Weak fairness alone fails via Settle -> CrashBeforeMark lasso!
@verify.model_check(
    init = init_outbox,
    events = outbox_events,
    invariants = [consistent],
    leads_to = [(is_pending, is_done)],
    weak_fair = [Settle, MarkSettled],
    expect_violation = "leads_to::is_pending~>is_done",
    max_states = 64
)
pub pure fn verify_wf_catches_crash_loop() Bool { true }
`
  },
  {
    id: "protocol-desugar",
    title: "Lock Lattice & Fenced Lease + TLA+",
    pillar: "Code-as-Verification",
    defaultAction: "modelcheck",
    description: "Deadlock-free `@lock.lattice` enum + executable `impl StateMachine` with `@verify.model_check` + instant TLA+ export.",
    source: `// Deadlock-Free @lock.lattice (pure-Taut std.lock) + Executable StateMachine + TLA+ Export
// Click "Model Check" to run Shared-MIR BFS, or click "TLA+" to view generated TLA+!

import std.lock
import std.verify

@lock.lattice
pub enum KernelLocks {
    SessionLock
    StorageTxnLock
    ReceiptLock
}

@lock.acquires(KernelLocks.SessionLock, KernelLocks.StorageTxnLock, KernelLocks.ReceiptLock)
pub fn commit_turn_safely(epoch Int) Int {
    epoch + 1
}

pub enum FenceEvent {
    Worker2Takeover
    Worker1FencedCommit
    DropStorageFence
}

pub enum FenceReject { Disabled }

pub record FencedLease {
    auth_epoch   Int
    w1_epoch     Int
    w2_epoch     Int
    stale_commit Bool
    ghost ever_fenced Bool
}

pub pure fn init_fence() FencedLease {
    FencedLease { auth_epoch = 1, w1_epoch = 1, w2_epoch = 0, stale_commit = false, ever_fenced = false }
}

pub pure fn fence_safe_events(s FencedLease) List[FenceEvent] {
    [Worker2Takeover, Worker1FencedCommit]
}

pub pure fn fence_fault_events(s FencedLease) List[FenceEvent] {
    [Worker2Takeover, Worker1FencedCommit, DropStorageFence]
}

pub pure fn no_stale_commit(s FencedLease) Bool { !s.stale_commit }
pub pure fn epoch_positive(s FencedLease) Bool { s.auth_epoch >= 1 }

@verify.model_check(
    name = "safe_fence",
    init = init_fence,
    events = fence_safe_events,
    invariants = [no_stale_commit, epoch_positive],
    max_states = 128
)
@verify.model_check(
    name = "fault_drop_fence",
    baseline = safe_fence,
    fault_action = DropStorageFence,
    init = init_fence,
    events = fence_fault_events,
    invariants = [no_stale_commit, epoch_positive],
    expect_violation = "no_stale_commit",
    max_states = 128
)
impl StateMachine for FencedLease {
    type Event = FenceEvent
    type Rejection = FenceReject

    pub pure fn step(self, ev FenceEvent) Result[FencedLease, FenceReject] {
        match ev {
            Worker2Takeover => if self.auth_epoch < 3 {
                let ne = self.auth_epoch + 1
                Ok(FencedLease { ..self, auth_epoch = ne, w2_epoch = ne + 1, ever_fenced = true })
            } else { Err(Disabled) }
            Worker1FencedCommit => if self.w1_epoch == self.auth_epoch {
                Ok(FencedLease { ..self, stale_commit = false })
            } else { Err(Disabled) }
            DropStorageFence => if self.w1_epoch < self.auth_epoch {
                Ok(FencedLease { ..self, stale_commit = true })
            } else { Err(Disabled) }
        }
    }
}
`
  },
  {
    id: "zero-gc-systems",
    title: "Zero-GC Systems (@ffi.repr(C))",
    pillar: "Systems & Perceus",
    defaultAction: "run",
    description: "Deterministic `@ffi.repr(C)` layout, `@mem.no_heap` zero-GC numeric loop, and value semantics verified and executed in Shared-MIR.",
    source: `// Pillar 3: Zero-GC Perceus Systems & Deterministic C-ABI Layout
// Click "Run" to execute in Shared-MIR, or "MIR" to inspect typed SSA blocks!

import std.ffi
import std.mem

@ffi.repr(C)
pub record PacketHeader {
    magic Int
    length Int
    checksum Int
}

@mem.no_heap
pub pure fn checksum_series(n Int where 0 <= self && self <= 1000) Int {
    var acc Int = 0
    var i Int = 1
    while i <= n {
        acc = acc + (i * 31)
        i = i + 1
    }
    acc
}

pub fn main() Int {
    let c = checksum_series(10)
    let hdr = PacketHeader { magic = 2026, length = 64, checksum = c }
    print(hdr.checksum)
    hdr.checksum
}
`
  },
  {
    id: "ordinary-taut",
    title: "Zero-Boilerplate Ordinary Taut",
    pillar: "Ergonomics",
    defaultAction: "run",
    description: "Everyday Taut requires ZERO proof annotations: clean records, enums, exhaustive `match`, direct field mutation, and collections.",
    source: `// Progressive Formalism: Zero Extra Syntax for Everyday Code
// Write ordinary, readable code — add \`where\`, \`ghost\`, or \`@verify.model_check\` only where invariants matter.

pub enum OrderEvent {
    AddItem(Int)
    ApplyCoupon(Int)
    Close
}

pub record Cart {
    subtotal Int
    discount Int
    closed Bool
}

pub pure fn apply_event(cart Cart, ev OrderEvent) Cart {
    if cart.closed {
        return cart
    }
    match ev {
        AddItem(price) => Cart { ..cart, subtotal = cart.subtotal + price }
        ApplyCoupon(off) => Cart { ..cart, discount = cart.discount + off }
        Close => Cart { ..cart, closed = true }
    }
}

pub fn main() Int {
    var c = Cart { subtotal = 0, discount = 0, closed = false }
    c = apply_event(c, AddItem(120))
    c = apply_event(c, AddItem(80))
    c = apply_event(c, ApplyCoupon(25))
    c = apply_event(c, Close)
    let total = c.subtotal - c.discount
    print(total)
    total
}
`
  },
  {
    id: "zero-annot-safety",
    title: "Zero-Annotation Auto Bounds & NSW",
    pillar: "Zero-Annotation Formal",
    defaultAction: "run",
    description: "Ordinary loops with ZERO proof annotations: Taut automatically proves countdown & forward bounds elision and overflow-free (nsw) arithmetic before codegen.",
    source: `// Zero-Annotation Automatic Formal Verification
// ZERO where / requires / invariant clauses written — click Check or Run to inspect
// automatic bounds-check elision and overflow-free (nsw) proofs!

pub pure fn sum_forward(xs List[Int]) Int {
    var acc = 0
    for i in 0..len(xs) {
        acc += xs[i]
    }
    acc
}

pub pure fn sum_countdown(xs List[Int]) Int {
    var acc = 0
    var i = len(xs)
    while i > 0 {
        i -= 1
        acc += xs[i]
    }
    acc
}

pub fn main() Int {
    let data = [10, 20, 30, 40]
    let f = sum_forward(data)
    let r = sum_countdown(data)
    print(f)
    print(r)
    f + r
}
`
  },
  {
    id: "modern-ergonomics",
    title: "Modern Ergonomics & Bytes",
    pillar: "Systems & Comptime",
    defaultAction: "run",
    description: "Zero-import `@derive(Eq, Default, Display)`, immortal `.rodata` `const` lookup tables, record shorthand (`Record { tag, label }`), `match` range (`b'0'..=b'9'`) & `@` binding patterns (`p @ Packet { tag = t, .. }`), labeled `'find: while true` breaks, nested in-place mutation (`mat[0].push(5)`, `mat[0][1] += 10`), `let ... else`, `??`, zero-import `Option`/`Result`/`List` combinators, `for (i, v) in xs.enumerate()` & `for` `invariant` contracts, bidirectional `Float32` literals, byte literals `b'A'`, `Bytes.{push,read}_u32_le`, open-ended slicing (`s[..5]`/`s[7..]`/`xs[1..]`), and `f\"{v:.2f}\"` live in-browser.",
    source: `// Modern Taut Ergonomics & Portable Systems Builtins (Zero Imports!)
// Runs identically in Playground Shared-MIR, Cranelift JIT, LLVM AOT, and Wasm32!

// Immortal zero-alloc .rodata lookup table (Perceus COW-safe if mutated)
const PRIME_LUT List[Int] = [2, 3, 5, 7, 11]

@derive(Eq, Default, Display)
pub record Packet {
    tag   Int = 7
    label Text = "ok"
}

pub pure fn triangle_sum(n Int where self >= 0) Int
    ensures result >= 0
{
    var acc = 0
    for i in 0..n
        invariant acc >= 0
    {
        acc += i
    }
    acc
}

pub fn main() Int {
    // Record field shorthand + structural equality on records, tuples, Option & List
    let tag = 7
    let label = "ok"
    let p1 = Packet.default()
    let p2 = Packet { tag, label }
    assert p1 == p2
    assert (p1.tag, p1.label, Some([1, 2])) == (7, "ok", Some([1, 2]))

    // Functional record update spread + \`let\` & \`match\` record patterns + \`let ... else\` + \`??\`
    let updated = Packet { ..p1, tag = 42 }
    let Packet { tag = ptag, label = plabel } = updated
    assert ptag == 42 && plabel == "ok"
    let matched_bonus = match updated {
        whole @ Packet { tag = t, .. } if t > 40 => whole.tag - 40
        _ => 0
    }
    assert matched_bonus == 2
    // Range & \`@\` patterns + labeled \`'find: while true\` + nested in-place mutation
    let cls = match b'7' as Int {
        b'0'..=b'9' => 1
        n @ 100..=110 => n - 90
        _ => 0
    }
    assert cls == 1
    var mat List[List[Int]] = [[1, 2], [3, 4]]
    mat[0].push(5)
    mat[0][1] += 10
    assert mat[0] == [1, 12, 5]
    var row_i = 0
    var hit = -1
    'find: while true {
        for j in 0..mat[row_i].len() {
            if mat[row_i][j] == 12 { hit = row_i * 10 + j; break 'find }
        }
        row_i += 1
        if row_i >= mat.len() { break 'find }
    }
    assert hit == 1
    let opt Option[Text] = Some(plabel)
    let Some(picked) = opt else { return -1 }
    let as_res = opt.ok_or("missing")
    assert as_res.ok() == Some("ok")
    let missing Option[Text] = None
    assert missing.ok_or("nope").err() == Some("nope")
    let fallback = missing ?? "default"

    // Zero-import Option/Result/List combinators + zero-cost \`.enumerate()\` + \`for invariant\`
    let comb_opt = Some(20).filter(|x| x > 10).map(|x| x * 2).and_then(|x| Some(x + 2)).unwrap_or_else(|| 0)
    assert comb_opt == 42
    let comb_list = [1, 2, 3, 4, 5].filter(|x| x % 2 == 1).map(|x| x * 10).fold(0, |a, b| a + b)
    assert comb_list == 90 && [2, 4, 6].all(|x| x % 2 == 0) && [1, 4, 5].any(|x| x == 4)
    var enum_sum = 0
    for (idx, p) in PRIME_LUT.enumerate() {
        enum_sum += idx * p
    }
    assert enum_sum == 78 && triangle_sum(5) == 10

    // Zero-import List methods (\`push\`, \`extend\`, \`pop\`, \`clear\`) + open-ended slicing \`xs[1..]\`
    var stack = [10, 20]
    stack.push(30)
    stack.extend([40, 50])
    assert stack[1..4] == [20, 30, 40]
    assert stack[3..] == [40, 50]
    var pop_sum = 0
    while let Some(v) = stack.pop() {
        pop_sum += v
    }
    stack.push(99)
    stack.clear()
    assert stack.is_empty()

    // Byte literals \`b'...'\`, first-class \`Bytes\` indexing/methods, \`Text.{byte_at,to_bytes}\`, open slicing
    var buf = Bytes.new(16)
    buf.push(b'H')
    buf.push_text("ello, Taut!")
    buf[0] = b'h'
    assert buf[0] == b'h' && "Hello".byte_at(0) == b'H'
    let head_bytes = buf[..5]
    let tail_name = "Hello, Taut!"[7..]
    assert tail_name.to_bytes().len() == 5
    var cloned = Bytes.new(8)
    cloned.append_range(buf, 0, 5)
    let cloned_text = cloned.to_text()
    cloned.clear()
    assert cloned.is_empty()

    // Bidirectional narrow-float \`Float32\` literals + binary endian append/read + f-string specs
    var f32_acc Float32 = 0.0
    f32_acc += 1.5
    assert f32_acc == 1.5
    var raw = Bytes.new(8)
    raw.push_u32_le(1069547520) // 1.5f32
    let bits = raw.read_u32_le(0) as Int
    let f = Float32.from_bits(bits) as Float
    let sum_f = f + Float.parse_lossy("2.5")
    let total = (sum_f as Int) + PRIME_LUT[2] // 4 + 5 = 9

    print(f"{updated.display()} hex=0x{ptag:04x} picked={picked}/{fallback} comb={comb_opt}/{comb_list} enum={enum_sum} pop={pop_sum} slice={head_bytes.to_text()}/{cloned_text}/{tail_name} sum={sum_f:.2f}")
    total
}
`
  },
  {
    id: "inventory-conservation",
    title: "Inventory Conservation & Linear Tx",
    pillar: "Business Contracts",
    defaultAction: "run",
    description: "Full multi-field conservation invariant (`avail + reserved == total`) + `inout self` `old(...)` postcondition + `@linear pub record Tx` rollback proved 100% in-browser in pure-Rust L0 (zero Z3!).",
    source: `// Business Correctness: Multi-Field Conservation Law + Linear Transaction Typestate (100% In-Browser L0!)
// Try changing \`self.reserved += qty\` to \`self.reserved += qty + 1\`, or deleting \`ft.rollback()\`:
// both are caught at compile time inside WebAssembly with ZERO Z3!

pub record Inventory {
    avail    Int
    reserved Int
    total    Int
    where avail >= 0 && reserved >= 0 && avail + reserved == total
}

impl Inventory {
    pub fn reserve(inout self, qty Int)
        requires qty > 0 && qty <= self.avail
        ensures self.reserved == old(self.reserved) + qty
        ensures self.avail == old(self.avail) - qty
    {
        self.avail -= qty
        self.reserved += qty
    }

    pub fn try_reserve(inout self, qty Int) Bool
        requires qty > 0
    {
        if qty <= self.avail {
            self.avail -= qty
            self.reserved += qty
            true
        } else {
            false
        }
    }
}

@linear pub record Tx { id Int }
@linear pub record FailedTx { id Int }
pub enum TxStep { Continue(Tx), Failed(FailedTx) }

impl Tx {
    pub fn begin(id Int) Tx { Tx { id } }
    pub fn exec(self, ok Bool) TxStep {
        if ok { TxStep.Continue(self) } else { TxStep.Failed(FailedTx { id = self.id }) }
    }
    pub fn commit(self) Int { self.id }
}

impl FailedTx {
    pub fn rollback(self) Int { -1 }
}

pub fn run_tx(ok Bool) Int {
    let tx = Tx.begin(7)
    match tx.exec(ok) {
        TxStep.Continue(next) => next.commit()
        TxStep.Failed(ft) => ft.rollback()
    }
}

pub fn main() Int {
    var inv = Inventory { avail = 500, reserved = 0, total = 500 }
    inv.reserve(120)
    let ok2 = inv.try_reserve(80)
    let ok_id = run_tx(ok2)
    let rolled = run_tx(false)
    print(inv.avail)
    print(inv.reserved)
    print(ok_id)
    print(rolled)
    inv.avail + inv.reserved + ok_id + rolled
}
`
  },
  {
    id: "layer3-peano-proof",
    title: "Layer-3 Kernel Proof (std.proof)",
    pillar: "Formal Proofs",
    defaultAction: "check",
    description: "Zero-Z3 De Bruijn dependent kernel proof (`import std.proof`) with LCF tactics (`intro`, `induction`, `rewrite`, `refl`) — 0 runtime bytes, 0-sorry Lean 4 export.",
    source: `// Layer-3 Zero-Z3 Dependent Kernel Proof (0 runtime bytes, exports to Lean 4 with 0 sorry!)
import std.proof

pub fn add_zero_right(n Int)
    ensures n + 0 == n
{
    by {
        intro n
        induction n
        refl
        rewrite ih
        refl
    }
}

pub fn add_succ_right(a Int, b Int)
    ensures a + (b + 1) == (a + b) + 1
{
    by {
        intro a
        intro b
        induction a
        refl
        rewrite ih
        refl
    }
}
`
  },
  {
    id: "pack-bits-comptime",
    title: "pack_bits & Comptime Match (v0.6)",
    pillar: "Systems & Metaprogramming",
    defaultAction: "run",
    description: "v0.6.1 systems showcase: zero-alloc `@ffi.repr(UInt8)` unit enum + `@derive(FromRepr, Name)` + `pack_bits[UInt32]` 100% L0Fast mutual-inverse proofs + `comptime for` exhaustive match arms.",
    source: `// v0.6.1 Systems & Metaprogramming Showcase (100% L0Fast in-browser — ZERO Z3!)
// Try overlapping two bitfields (e.g. 12..10: flag) or dropping an entry from OP_CYCLES!

import std.ffi
import std.verify

@ffi.repr(UInt8)
@derive(FromRepr, Name)
pub enum RvOp {
    Load = 3
    OpImm = 19
    Op = 51
}

pub alias Reg5 = Int where 0 <= self && self <= 31
pub alias Imm12 = Int where -2048 <= self && self <= 2047

pub pure fn encode_rv_i(imm Imm12, rs1 Reg5, rd Reg5, flag Bool, op RvOp) UInt32
    ensures (((result as Int) >> 20) & 4095) == (imm & 4095)
    ensures (((result as Int) >> 15) & 31) == rs1
    ensures (((result as Int) >> 12) & 1) == (flag as Int)
    ensures (((result as Int) >> 7) & 31) == rd
    ensures ((result as Int) & 127) == (op as Int)
{
    pack_bits[UInt32](
        31..20: imm,
        19..15: rs1,
        12: flag,
        11..7: rd,
        6..0: op,
    )
}

const OP_CYCLES List[(Text, Int)] = [
    ("Load", 3),
    ("OpImm", 1),
    ("Op", 1),
]

@verify.strict_match
pub pure fn op_latency(op RvOp) Int
    ensures result >= 1 && result <= 3
{
    match op {
        comptime for (nm, c) in OP_CYCLES {
            RvOp.unquote_ident(nm) => unquote(c)
        }
    }
}

pub fn main() Int {
    let Some(op) = RvOp.from_int(19) else { return -1 }
    let w = encode_rv_i(-12, 2, 3, true, op)
    let lat = op_latency(op)
    print(f"op={op.name()} latency={lat} rd={((w as Int) >> 7) & 31} rs1={((w as Int) >> 15) & 31}")
    lat + (((w as Int) >> 7) & 31)
}
`
  }
];
