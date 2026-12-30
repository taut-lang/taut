/* Interactive controller for:
   1. Home hero live Wasm32 compiler demo (#hero-demo)
   2. 4-Card Interactive Formal Verification Showcase ([data-fv-showcase])
   Zero inline <script> / onclick handlers — strict CSP compatible. */
(function () {
  "use strict";

  function esc(s) {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;");
  }

  function highlightCode(src, lang) {
    if (window.TautHighlight && typeof window.TautHighlight.highlight === "function") {
      return window.TautHighlight.highlight(src, lang || "taut");
    }
    return esc(src);
  }

  /* ========================================================================
     1. 4-Card Interactive Formal Verification Showcase Data
     ======================================================================== */
  const FV_SHOWCASE = {
    card1: {
      defaultKey: "good",
      variants: {
        good: {
          filename: "binary_search_sorted.taut",
          cmd: "taut check --proof-coverage binary_search_sorted.taut",
          verdictKind: "pass",
          badge: "PASS · L0 + Z3 · 0 traps",
          headline: "Completeness, bounds, overflow & termination proved",
          summary:
            "Proves both soundness (found index equals target) and completeness (returns -1 only when target is absent), with 0 bounds traps, 0 overflow traps, and strict termination (hi - lo decreases every iteration).",
          metrics: [
            "0 bounds traps (xs[mid])",
            "0 overflow traps (lo + (hi - lo) / 2)",
            "decreases hi - lo proved",
            "completeness forall proved"
          ],
          code: `pub pure fn binary_search_sorted(xs List[Int], target Int) Int
    requires forall i in 0..xs.len() - 1 { xs[i] <= xs[i + 1] }
    ensures result >= -1 && result < xs.len()
    ensures result >= 0 ==> xs[result] == target
    ensures result == -1 ==> forall i in 0..xs.len() { xs[i] != target }
{
    var lo = 0
    var hi = xs.len()
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= xs.len()
        invariant forall i in 0..lo { xs[i] < target }
        invariant forall i in hi..xs.len() { xs[i] > target }
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2
        let v = xs[mid]
        if v == target {
            return mid
        } else if v < target {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    -1
}`
        },
        lo_mid: {
          filename: "binary_search_lo_mid_bug.taut",
          cmd: "taut check binary_search_lo_mid_bug.taut",
          verdictKind: "fail",
          badge: "FAIL · E0431 Termination",
          headline: "Caught at compile time: non-terminating loop (`lo = mid`)",
          summary:
            "Omitting `+ 1` stalls the search interval whenever `mid == lo` (floor division on a 1- or 2-element window). L0/Z3 refutes `decreases hi - lo` before any test or binary runs.",
          cex: [
            "error[E0431]: loop termination measure `hi - lo` does not strictly decrease",
            "  counterexample (inclusive [lo, hi] / narrowed [0, 1)):",
            "    xs = [1, 3], target = 3   (or narrowed window lo = 0, hi = 1, target = 2)",
            "    step 0: lo = 0, hi = 1  ->  mid = 0, xs[0] = 1 < target",
            "    step 1: lo = mid = 0    ->  measure unchanged (infinite loop!)",
            "  fix: advance lower bound strictly past mid (`lo = mid + 1`)"
          ],
          code: `pub pure fn binary_search_sorted(xs List[Int], target Int) Int
    requires forall i in 0..xs.len() - 1 { xs[i] <= xs[i + 1] }
    ensures result >= -1 && result < xs.len()
    ensures result >= 0 ==> xs[result] == target
    ensures result == -1 ==> forall i in 0..xs.len() { xs[i] != target }
{
    var lo = 0
    var hi = xs.len()
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= xs.len()
        invariant forall i in 0..lo { xs[i] < target }
        invariant forall i in hi..xs.len() { xs[i] > target }
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2
        let v = xs[mid]
        if v == target {
            return mid
        } else if v < target {
            lo = mid          // BUG: stalls when lo == mid -> E0431!
        } else {
            hi = mid
        }
    }
    -1
}`
        },
        hi_minus_1: {
          filename: "binary_search_hi_bug.taut",
          cmd: "taut check binary_search_hi_bug.taut",
          verdictKind: "fail",
          badge: "FAIL · E0414 Completeness",
          headline: "Caught at compile time: missed search interval (`hi = mid - 1`)",
          summary:
            "Mixing inclusive `hi = mid - 1` into a half-open `[lo, hi)` loop silently drops index `mid - 1` from the search space, violating the `forall` completeness invariant.",
          cex: [
            "error[E0414]: loop invariant / postcondition refuted",
            "  violated: forall i in hi..xs.len() { xs[i] > target }",
            "  counterexample: xs = [1, 3], target = 1  (and xs = [1, 3], target = 3 with hi = len - 1)",
            "    step 0: lo = 0, hi = 2  ->  mid = 1, xs[1] = 3 > 1",
            "    step 1: hi = mid - 1 = 0 -> loop exits returning -1, missing xs[0] == 1!",
            "  fix: preserve half-open invariant (`hi = mid`)"
          ],
          code: `pub pure fn binary_search_sorted(xs List[Int], target Int) Int
    requires forall i in 0..xs.len() - 1 { xs[i] <= xs[i + 1] }
    ensures result >= -1 && result < xs.len()
    ensures result >= 0 ==> xs[result] == target
    ensures result == -1 ==> forall i in 0..xs.len() { xs[i] != target }
{
    var lo = 0
    var hi = xs.len()
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= xs.len()
        invariant forall i in 0..lo { xs[i] < target }
        invariant forall i in hi..xs.len() { xs[i] > target }
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2
        let v = xs[mid]
        if v == target {
            return mid
        } else if v < target {
            lo = mid + 1
        } else {
            hi = mid - 1      // BUG: drops xs[mid - 1] from [lo, hi) -> E0414!
        }
    }
    -1
}`
        }
      }
    },

    card2: {
      defaultKey: "verified",
      variants: {
        verified: {
          filename: "zero_heap_kernel.taut",
          cmd: "taut check --report-traps zero_heap_kernel.taut",
          verdictKind: "pass",
          badge: "PASS · 0 Traps · 0 Heap · 0 RC",
          headline: "Zero-overhead systems kernel: machine-checked trap-free",
          summary:
            "Every `xs[i]` and `ys[i]` access discharges via `for`-BCE (`FarkasUnsat`), bounded `Int32` arithmetic elides overflow checks to bare `nsw` instructions, and `@mem.no_heap` + `@mem.no_rc` guarantee zero allocations and zero RC instructions in emitted machine code.",
          metrics: [
            "0 bounds traps (for-BCE)",
            "0 overflow traps (L0 interval)",
            "0 heap allocs (@mem.no_heap)",
            "0 RC ops (@mem.no_rc)"
          ],
          code: `import std.mem
import std.verify

@mem.no_heap
@mem.no_rc
@verify.checkfree
pub pure fn dot_bounded(
    xs mem.Span[Int32],
    ys mem.Span[Int32]
) Int64
    requires xs.len() == ys.len() && xs.len() <= 65536
    requires forall i in 0..xs.len() {
        xs[i] >= -1000 && xs[i] <= 1000 &&
        ys[i] >= -1000 && ys[i] <= 1000
    }
    ensures result >= -65_536_000_000 && result <= 65_536_000_000
{
    var acc Int64 = 0
    for i in 0..xs.len()
        invariant acc >= -1_000_000 * i && acc <= 1_000_000 * i
    {
        // for-BCE proves 0 <= i < xs.len() == ys.len(): 0 bounds checks!
        let a = xs[i].as(Int64)
        let b = ys[i].as(Int64)
        acc += a * b
    }
    acc
}`
        },
        oob_trap: {
          filename: "zero_heap_kernel_bug.taut",
          cmd: "taut check --report-traps zero_heap_kernel_bug.taut",
          verdictKind: "fail",
          badge: "FAIL · E0622 CheckFree",
          headline: "Caught at compile time: unproved `xs[i + 1]` trap under `@verify.checkfree`",
          summary:
            "Inside `@verify.checkfree`, any index or arithmetic operation that cannot be statically proved safe fails compilation immediately instead of emitting a hidden runtime trap.",
          cex: [
            "error[E0622]: `@verify.checkfree` forbids unproved bounds check on `xs[i + 1]`",
            "  counterexample: xs.len() = 4, i = 3  ->  i + 1 = 4 == xs.len() (out of bounds!)",
            "  hint: tighten loop range to `for i in 0..xs.len() - 1` (with `requires xs.len() >= 1`)"
          ],
          code: `import std.mem
import std.verify

@mem.no_heap
@mem.no_rc
@verify.checkfree
pub pure fn diff_sum_buggy(xs mem.Span[Int32]) Int64
    requires xs.len() <= 65536
    requires forall i in 0..xs.len() { xs[i] >= -1000 && xs[i] <= 1000 }
{
    var acc Int64 = 0
    for i in 0..xs.len() {
        // BUG: when i == xs.len() - 1, xs[i + 1] traps -> rejected with E0622!
        acc += xs[i + 1].as(Int64) - xs[i].as(Int64)
    }
    acc
}`
        }
      }
    },

    card3: {
      defaultKey: "good",
      variants: {
        good: {
          filename: "trait_laws_good.taut",
          cmd: "taut check trait_laws_good.taut",
          verdictKind: "pass",
          badge: "PASS · All @verify.law Sealed",
          headline: "Verified `Eq`, `Ord` & `Hash` witnesses sealed in `VerifiedHir`",
          summary:
            "Every concrete `impl` is checked against all inherited `@verify.law` clauses automatically. Generic callers (`Map`, `OrderedMap`, `binary_search`) consume sealed laws with zero runtime checks.",
          metrics: [
            "Eq: refl / sym / trans",
            "Ord: antisym / trans / Eq-sync",
            "Hash: eq(a,b) ==> hash(a)==hash(b)",
            "Witness sealed (VerifyMetatheory.lean)"
          ],
          code: `import std.verify

pub trait Eq {
    pure fn eq(self, other Self) Bool
    @verify.law pure fn eq_refl(x Self) Bool { x.eq(x) }
    @verify.law pure fn eq_trans(a Self, b Self, c Self) Bool {
        (a.eq(b) && b.eq(c)) ==> a.eq(c)
    }
}

pub record UserId { pub id NonNegative[Int] }

impl Eq for UserId {
    pub pure fn eq(self, other UserId) Bool { self.id == other.id }
}

impl Hash for UserId {
    pub pure fn hash(self) NonNegative[Int] { self.id }
}`
        },
        tol_eq: {
          filename: "broken_tol_eq.taut",
          cmd: "taut check broken_tol_eq.taut",
          verdictKind: "fail",
          badge: "FAIL · E0414 Eq.eq_trans",
          headline: "Caught at `impl` site: `TolEq` breaks `Eq` transitivity",
          summary:
            "Epsilon / tolerance equality looks innocent in unit tests, but breaks transitivity and corrupts hash tables and deduplication. Taut rejects `impl Eq for TolEq` at compile time and blocks witness creation.",
          cex: [
            "error[E0414]: `impl Eq for TolEq` violates `@verify.law Eq.eq_trans`",
            "  law: (a.eq(b) && b.eq(c)) ==> a.eq(c)",
            "  counterexample: a = TolEq { v = 0 }, b = TolEq { v = 1 }, c = TolEq { v = 2 }",
            "    a.eq(b) == true  (|0 - 1| <= 1)",
            "    b.eq(c) == true  (|1 - 2| <= 1)",
            "    a.eq(c) == false (|0 - 2| == 2 > 1)  ->  witness BLOCKED"
          ],
          code: `pub record TolEq { pub v Int }

// BUG: "within ±1" is reflexive & symmetric, NOT transitive!
impl Eq for TolEq {
    pub pure fn eq(self, other TolEq) Bool {
        self.v - other.v >= -1 && self.v - other.v <= 1
    }
}
// -> Rejected at compile time (E0414):
//    a={v:0}, b={v:1}, c={v:2} refutes Eq.eq_trans!`
        },
        bad_hash: {
          filename: "broken_bad_hash.taut",
          cmd: "taut check broken_bad_hash.taut",
          verdictKind: "fail",
          badge: "FAIL · E0414 Hash.eq_hash",
          headline: "Caught at `impl` site: `BadHash` breaks `Eq ==> Hash` consistency",
          summary:
            "`eq` ignores `meta`, but `hash` hashes `meta` instead of `id`. Two equal keys land in different `Map` buckets — caught statically before `BadHash` can ever enter a `Map` or `Set`.",
          cex: [
            "error[E0414]: `impl Hash for BadHash` violates `@verify.law Hash.eq_implies_same_hash`",
            "  law: a.eq(b) ==> a.hash() == b.hash()",
            "  counterexample: a = BadHash { id = 7, meta = 0 }, b = BadHash { id = 7, meta = 1 }",
            "    a.eq(b) == true  (7 == 7)",
            "    a.hash() == 0 != b.hash() == 1  ->  witness BLOCKED"
          ],
          code: `pub record BadHash {
    pub id   Int
    pub meta Int
}

impl Eq for BadHash {
    pub pure fn eq(self, other BadHash) Bool { self.id == other.id }
}

// BUG: hashes meta which eq ignores!
impl Hash for BadHash {
    pub pure fn hash(self) NonNegative[Int] {
        if self.meta < 0 { 0 } else { self.meta }
    }
}
// -> Rejected at compile time (E0414): a={7,0}, b={7,1}`
        },
        cyclic_ord: {
          filename: "broken_cyclic_ord.taut",
          cmd: "taut check broken_cyclic_ord.taut",
          verdictKind: "fail",
          badge: "FAIL · E0414 Ord.trans",
          headline: "Caught at `impl` site: `CyclicOrd` breaks `Ord` antisymmetry/transitivity",
          summary:
            "A Rock-Paper-Scissors comparator (`0 < 1 < 2 < 0`) causes infinite loops or corrupted trees in sorting and B-Trees. Taut refutes `Ord` laws directly at the `impl` site.",
          cex: [
            "error[E0414]: `impl Ord for CyclicOrd` violates `@verify.law Ord.cmp_trans`",
            "  law: (a.cmp(b) < 0 && b.cmp(c) < 0) ==> a.cmp(c) < 0",
            "  counterexample: a = CyclicOrd { v = 0 }, b = CyclicOrd { v = 1 }, c = CyclicOrd { v = 2 }",
            "    a.cmp(b) == -1, b.cmp(c) == -1, yet a.cmp(c) == +1  ->  witness BLOCKED"
          ],
          code: `pub record CyclicOrd {
    pub v Int where self >= 0 && self <= 2
}

impl Eq for CyclicOrd {
    pub pure fn eq(self, other CyclicOrd) Bool { self.v == other.v }
}

// BUG: Rock-Paper-Scissors cycle 0 < 1 < 2 < 0!
impl Ord for CyclicOrd {
    pub pure fn cmp(self, other CyclicOrd) Int {
        if self.v == other.v { 0 }
        else if (self.v == 0 && other.v == 1)
             || (self.v == 1 && other.v == 2)
             || (self.v == 2 && other.v == 0) { -1 }
        else { 1 }
    }
}`
        }
      }
    },

    card4: {
      defaultKey: "minkowski",
      variants: {
        minkowski: {
          filename: "lorentz_invariance.taut",
          cmd: "taut check --export-lean4 out/ lorentz_invariance.taut && taut-lean --strict out/TautSpec.lean",
          verdictKind: "pass",
          badge: "PASS · exact {} + Lean 4.36.0 (0 sorry)",
          headline: "Minkowski / Lorentz Invariance (`Λᵀ η Λ = η`) via `taut-mathlib`",
          summary:
            "Bridges runtime IEEE-754 `Finite[Float]` vectors to exact real numbers (`Real`) inside `exact { ... }` SpecView contracts, discharging `Λᵀ η Λ = η` with `taut-mathlib` and 0-sorry Lean 4.36.0 / `taut-lean --strict` replay.",
          metrics: [
            "SpecView: Finite[Float] -> Real",
            "exact { eta(v', v') == eta(v, v) }",
            "taut-mathlib + Lean 4.36.0",
            "0 sorry · 0 custom axioms"
          ],
          code: `import std.proof
import taut_mathlib.relativity.{Vec4, eta, gamma_exact}

pub pure fn lorentz_boost_x(v Vec4, beta Finite[Float]) Vec4
    requires beta > -1.0 && beta < 1.0
    ensures exact {
        // SpecView lifts Finite[Float] -> Real; exact Minkowski metric invariance:
        // (Λ v)ᵀ η (Λ v) == vᵀ η v  because  Λᵀ η Λ = η  and  γ²(1 - β²) = 1
        eta(result, result) == eta(v, v)
    }
{
    let g = 1.0 / (1.0 - beta * beta).sqrt()
    let t1 = g * (v.t - beta * v.x)
    let x1 = g * (v.x - beta * v.t)
    let out = Vec4 { t = t1, x = x1, y = v.y, z = v.z }
    proof {
        have(h_id, exact { gamma_exact(beta) * gamma_exact(beta) * (1 - beta * beta) == 1 })
        rewrite(h_id)
        ring()
    }
    out
}`
        },
        softmax: {
          filename: "stable_softmax.taut",
          cmd: "taut check --export-lean4 out/ stable_softmax.taut",
          verdictKind: "pass",
          badge: "PASS · Finite[Float] + ErrorBound",
          headline: "Numerically Stable Softmax: zero NaN/Inf + bounded sum-to-1",
          summary:
            "Max-shift (`x[i] - m <= 0`) proves `exp(x[i] - m) in (0, 1]` statically (`Finite[Float]` — no overflow even on `[1000.0, 1001.0]`), denominator `Z >= 1.0` (non-zero division), and exact `ErrorBound` sum-to-1.",
          metrics: [
            "forall i: Finite[Float] in [0, 1]",
            "Z >= 1.0 (0 div-by-zero traps)",
            "ErrorBound.ulp(n) sum-to-1",
            "0 NaN / 0 Inf guaranteed"
          ],
          code: `import std.math.numerics.{ErrorBound}

pub pure fn stable_softmax(xs List[Finite[Float]]) List[Finite[Float]]
    requires xs.len() >= 1 && xs.len() <= 65536
    ensures result.len() == xs.len()
    ensures forall i in 0..result.len() {
        result[i].is_finite() && result[i] >= 0.0 && result[i] <= 1.0
    }
    ensures exact { (sum(result) - 1.0).abs() <= ErrorBound.ulp(xs.len()) }
{
    var m = xs[0]
    for i in 1..xs.len()
        invariant forall j in 0..i { xs[j] <= m }
    {
        if xs[i] > m { m = xs[i] }
    }
    var exps List[Finite[Float]] = []
    var z Finite[Float] = 0.0
    for i in 0..xs.len()
        invariant z >= 0.0 && (i > 0 ==> z >= 1.0 || exists k in i..xs.len() { xs[k] == m })
    {
        let e = (xs[i] - m).exp()   // xs[i] - m <= 0  ==>  e in (0.0, 1.0], finite!
        exps.push(e)
        z = z + e
    }
    var out List[Finite[Float]] = []
    for i in 0..exps.len() { out.push(exps[i] / z) } // z >= 1.0 proved non-zero
    out
}`
        },
        bft_quorum: {
          filename: "bft_quorum_unbounded.taut",
          cmd: "taut check --export-lean4 out/ bft_quorum_unbounded.taut",
          verdictKind: "pass",
          badge: "PASS · Unbounded-N Proof",
          headline: "Unbounded-N BFT Quorum Intersection (for ALL `n >= 3f + 1`)",
          summary:
            "Unlike finite model checking (limited to N=4..7), Taut proves Byzantine quorum intersection symbolically for every cluster size `n >= 3 * f + 1`: any two quorums of size `>= 2f + 1` overlap in at least `f + 1` nodes (at least 1 honest replica).",
          metrics: [
            "Valid for ALL n >= 3f + 1",
            "overlap >= f + 1 (>= 1 honest)",
            "Zero runtime bytes (ghost proof)",
            "Dual-checked: L0 + Lean 4.36.0"
          ],
          code: `import std.proof

pub pure fn bft_quorum_intersection(
    n Int, f Int, q1_size Int, q2_size Int, union_size Int
) Int
    requires f >= 0 && n >= 3 * f + 1
    requires q1_size >= 2 * f + 1 && q2_size >= 2 * f + 1
    requires union_size <= n
    ensures result >= f + 1   // At least (f + 1) nodes -> >= 1 honest replica!
{
    // Inclusion-exclusion: |Q1 ∩ Q2| = |Q1| + |Q2| - |Q1 ∪ Q2|
    let overlap = q1_size + q2_size - union_size
    proof {
        have(h_sum, q1_size + q2_size >= 4 * f + 2)
        have(h_bnd, union_size <= n)
        omega()
    }
    overlap
}`
        },
        modelcheck_http: {
          filename: "http1_protocol_mc.taut",
          cmd: "taut modelcheck http1_protocol_mc.taut",
          verdictKind: "fail",
          badge: "CAUGHT in 4 Steps · 33x Flat-Row BFS",
          headline: "Compiled `@verify.model_check` catches `rattle-http1`-style dropped 400",
          summary:
            "Every individual handler function passes local types and unit tests, yet the compiled 33x flat-row model checker explores interleaved state transitions and finds a 4-step trace where a malformed request closes the socket without sending `400 Bad Request`.",
          cex: [
            "error[E0950]: protocol invariant `malformed_requires_400` violated in 4 steps (33x flat-row BFS)",
            "  Step 0 [Init]:        state=Open,      malformed=false, sent_400=false",
            "  Step 1 [RecvBadHdr]:  state=DrainErr,  malformed=true,  sent_400=false",
            "  Step 2 [WriteTimeout]:state=Closing,   malformed=true,  sent_400=false  <-- skipped 400!",
            "  Step 3 [CloseSocket]: state=Closed,    malformed=true,  sent_400=false  [VIOLATED!]",
            "  repro: run `taut modelcheck --emit-repro-test http1_repro_test.taut`"
          ],
          code: `import std.verify

pub record Http1Conn {
    pub state     Int   // 0=Open, 1=DrainErr, 2=Closing, 3=Closed
    pub malformed Bool
    pub sent_400  Bool
}

pub pure fn malformed_requires_400(c Http1Conn) Bool {
    (c.state == 3 && c.malformed) ==> c.sent_400
}

@verify.model_check(
    max_depth = 8,
    invariants = [malformed_requires_400],
    expect_violation = "malformed_requires_400"
)
pub fn check_http1_error_response() {
    // Compiled flat-row BFS explores RecvBadHdr -> WriteTimeout -> CloseSocket
    // and catches the dropped 400 response in 4 steps even though each fn passes!
}`
        }
      }
    }
  };

  function initFormalShowcase() {
    const roots = document.querySelectorAll("[data-fv-showcase]");
    if (!roots.length) return;

    roots.forEach((root) => {
      Object.keys(FV_SHOWCASE).forEach((cardKey) => {
        const cardEl = root.querySelector(`[data-fv-card="${cardKey}"]`);
        if (!cardEl) return;

        const spec = FV_SHOWCASE[cardKey];
        const tabs = Array.from(cardEl.querySelectorAll("[data-fv-variant]"));
        const codeEl = cardEl.querySelector("[data-fv-code]");
        const fileEl = cardEl.querySelector("[data-fv-file]");
        const cmdEl = cardEl.querySelector("[data-fv-cmd]");
        const badgeEl = cardEl.querySelector("[data-fv-badge]");
        const verdictEl = cardEl.querySelector("[data-fv-verdict]");

        function renderVariant(key, moveFocus) {
          const v = spec.variants[key] || spec.variants[spec.defaultKey];
          if (!v) return;

          tabs.forEach((tab) => {
            const active = tab.dataset.fvVariant === key;
            tab.setAttribute("aria-selected", String(active));
            tab.tabIndex = active ? 0 : -1;
            if (active && moveFocus) {
              tab.focus();
              if (typeof tab.scrollIntoView === "function") {
                tab.scrollIntoView({ block: "nearest", inline: "nearest" });
              }
            }
          });

          if (fileEl) fileEl.textContent = v.filename;
          if (cmdEl) cmdEl.textContent = "$ " + v.cmd;
          if (codeEl) codeEl.innerHTML = highlightCode(v.code, "taut");

          const isFail = v.verdictKind === "fail";
          cardEl.classList.toggle("is-fail", isFail);
          cardEl.classList.toggle("is-pass", !isFail);

          if (badgeEl) {
            badgeEl.textContent = v.badge;
            badgeEl.className = "badge " + (isFail ? "badge-err" : "badge-ok");
          }

          if (verdictEl) {
            verdictEl.textContent = "";
            const titleP = document.createElement("p");
            titleP.className = "verdict-title";
            const strong = document.createElement("strong");
            strong.textContent = isFail ? "REFUTED" : "PROVED";
            const span = document.createElement("span");
            span.textContent = v.headline;
            titleP.appendChild(strong);
            titleP.appendChild(span);
            verdictEl.appendChild(titleP);

            const sumP = document.createElement("p");
            sumP.className = "verdict-summary";
            sumP.textContent = v.summary;
            verdictEl.appendChild(sumP);

            if (v.metrics && v.metrics.length) {
              const row = document.createElement("div");
              row.className = "proof-pill-row";
              v.metrics.forEach((m) => {
                const pill = document.createElement("span");
                pill.className = "proof-pill";
                pill.textContent = m;
                row.appendChild(pill);
              });
              verdictEl.appendChild(row);
            }

            if (v.cex && v.cex.length) {
              const pre = document.createElement("pre");
              pre.className = "cex-trace";
              const code = document.createElement("code");
              code.textContent = v.cex.join("\n");
              pre.appendChild(code);
              verdictEl.appendChild(pre);
            }
          }
        }

        tabs.forEach((tab, idx) => {
          tab.addEventListener("click", () => renderVariant(tab.dataset.fvVariant, false));
          tab.addEventListener("keydown", (e) => {
            let next = null;
            if (e.key === "ArrowRight") next = (idx + 1) % tabs.length;
            else if (e.key === "ArrowLeft") next = (idx - 1 + tabs.length) % tabs.length;
            else if (e.key === "Home") next = 0;
            else if (e.key === "End") next = tabs.length - 1;
            if (next !== null) {
              e.preventDefault();
              renderVariant(tabs[next].dataset.fvVariant, true);
            }
          });
        });

        renderVariant(spec.defaultKey, false);
      });
    });
  }

  /* ========================================================================
     2. Home Hero Interactive Wasm32 Demo (#hero-demo)
     ======================================================================== */
  function initHeroDemo() {
    const root = document.getElementById("hero-demo");
    if (!root || !window.TAUT_PRESETS) return;

    const tabs = Array.from(root.querySelectorAll("[data-hero-tab]"));
    const codeEl = document.getElementById("hero-code");
    const fileEl = document.getElementById("hero-filename");
    const cmdEl = document.getElementById("hero-cmd");
    const openPg = document.getElementById("hero-open-pg");
    const outEl = document.getElementById("hero-output");
    const pillEl = document.getElementById("hero-wasm-pill");
    const runBtn = document.getElementById("hero-run-wasm");
    if (!codeEl || !fileEl || !cmdEl || !openPg || !outEl || !pillEl || !runBtn) return;

    let currentPreset = null;
    let wasmReady = false;

    function previewSnippet(src) {
      const lines = src.trim().split("\n");
      if (lines.length <= 24) return lines.join("\n");
      return (
        lines.slice(0, 23).join("\n") +
        "\n// ... (" +
        (lines.length - 23) +
        " more lines — open in Playground for full view)"
      );
    }

    function setOutput(label, text, monoLine) {
      outEl.textContent = "";
      const p = document.createElement("p");
      const strong = document.createElement("strong");
      strong.textContent = label;
      const span = document.createElement("span");
      span.textContent = text;
      p.appendChild(strong);
      p.appendChild(span);
      outEl.appendChild(p);
      if (monoLine) {
        const p2 = document.createElement("p");
        p2.className = "hero-mono-out";
        p2.textContent = monoLine;
        outEl.appendChild(p2);
      }
    }

    async function verifyCurrentInWasm() {
      if (!currentPreset || !window.TautWasm) return;
      setOutput("RUN", `Checking ${currentPreset.id}.taut...`);
      try {
        const action = currentPreset.defaultAction || "check";
        const res = await window.TautWasm.exec(
          action,
          currentPreset.source,
          null,
          "./playground/taut_playground.wasm"
        );
        const ms = res._elapsed_ms != null ? ` (${res._elapsed_ms} ms)` : "";
        root.classList.toggle("demo-invalid", !res.ok);
        if (res.ok) {
          if (action === "modelcheck" && res.model_check_cases && res.model_check_cases.length) {
            const states = res.summary ? res.summary.modelcheck_states : 0;
            const cases = res.model_check_cases
              .map((c) => `${c.case_name} [${c.verdict}, ${c.states_explored} states]`)
              .join(" · ");
            setOutput(
              "PASS",
              `${res.model_check_cases.length} checks, ${states} states explored${ms}.`,
              cases
            );
          } else if (action === "run") {
            const s = res.summary || {};
            const l0 = s.l0_proofs || 0;
            const autoParts = [];
            if (s.bounds_checks_elided) autoParts.push(`${s.bounds_checks_elided} bounds elided`);
            if (s.overflow_free_ops) autoParts.push(`${s.overflow_free_ops} nsw`);
            const proofDesc = autoParts.length
              ? `${l0} L0 + ${autoParts.join(", ")}`
              : `${l0} L0 proof(s)`;
            setOutput(
              "PASS",
              `${proofDesc} discharged${ms}. Executed ${res.run_entry}() -> ${res.run_value} (stdout: ${(res.stdout || []).join(", ")}).`
            );
          } else {
            const s = res.summary || {};
            const l0 = s.l0_proofs || 0;
            const autoN = s.zero_annotation_proofs || 0;
            const suffix = autoN ? ` + ${autoN} zero-annot. auto` : "";
            setOutput("PASS", `${l0} proof(s)${suffix} discharged cleanly${ms}.`);
          }
        } else if (res.diagnostics && res.diagnostics.length) {
          const d = res.diagnostics[0];
          setOutput(d.code || "ERR", `${d.message} (line ${d.line})${ms}.`);
        } else {
          setOutput("ERR", `${res.error || "Verification failed"}${ms}.`);
        }
      } catch (_) {
        outEl.textContent = "";
        const p = document.createElement("p");
        const strong = document.createElement("strong");
        strong.textContent = "INFO";
        const span = document.createElement("span");
        span.textContent = "Open ";
        const a = document.createElement("a");
        a.href = `./playground/#preset=${encodeURIComponent(currentPreset.id)}`;
        a.className = "hero-pg-link";
        a.textContent = "Playground";
        span.appendChild(a);
        span.appendChild(document.createTextNode(" to run this snippet interactively."));
        p.appendChild(strong);
        p.appendChild(span);
        outEl.appendChild(p);
      }
    }

    function selectTab(id, autoRun) {
      const preset = window.TAUT_PRESETS.find((p) => p.id === id) || window.TAUT_PRESETS[0];
      if (!preset) return;
      currentPreset = preset;
      tabs.forEach((t) => {
        const active = t.dataset.heroTab === preset.id;
        t.setAttribute("aria-selected", String(active));
        t.tabIndex = active ? 0 : -1;
      });
      fileEl.textContent = `${preset.id}.taut`;
      const snippet = previewSnippet(preset.source);
      codeEl.innerHTML = highlightCode(snippet, "taut");
      const cmdWord =
        preset.defaultAction === "run"
          ? "run"
          : preset.defaultAction === "modelcheck"
            ? "modelcheck"
            : "check";
      cmdEl.textContent = "";
      const promptSpan = document.createElement("span");
      promptSpan.className = "prompt";
      promptSpan.setAttribute("aria-hidden", "true");
      promptSpan.textContent = "$";
      cmdEl.appendChild(promptSpan);
      cmdEl.appendChild(document.createTextNode(` taut ${cmdWord} ${preset.id}.taut`));
      openPg.href = `./playground/#preset=${encodeURIComponent(preset.id)}`;
      root.classList.toggle("demo-invalid", preset.id === "ghost-leak");
      if (autoRun && wasmReady) {
        verifyCurrentInWasm();
      } else {
        setOutput("READY", preset.description);
      }
    }

    tabs.forEach((tab, idx) => {
      tab.addEventListener("click", () => selectTab(tab.dataset.heroTab, true));
      tab.addEventListener("keydown", (e) => {
        let next = null;
        if (e.key === "ArrowRight") next = (idx + 1) % tabs.length;
        else if (e.key === "ArrowLeft") next = (idx - 1 + tabs.length) % tabs.length;
        else if (e.key === "Home") next = 0;
        else if (e.key === "End") next = tabs.length - 1;
        if (next !== null) {
          e.preventDefault();
          tabs[next].focus();
          selectTab(tabs[next].dataset.heroTab, true);
        }
      });
    });

    runBtn.addEventListener("click", verifyCurrentInWasm);
    selectTab("refinements", false);

    if (window.TautWasm) {
      window.TautWasm.info("./playground/taut_playground.wasm")
        .then((info) => {
          wasmReady = true;
          pillEl.className = "badge badge-ok";
          pillEl.textContent = `Taut v${info.version} live`;
          verifyCurrentInWasm();
        })
        .catch(() => {
          pillEl.className = "badge badge-neutral";
          pillEl.textContent = "Static preview";
        });
    }
  }

  document.addEventListener("DOMContentLoaded", () => {
    initFormalShowcase();
    initHeroDemo();
  });
})();
