# Formal Verification Benchmark Corpus — License & Provenance Ledger

All `.taut` benchmark files under `benchmarks/verification/` are **original clean-room Taut implementations** written under the repository's **MIT License** (Copyright (c) 2026 cpunion), derived exclusively from publicly published mathematical specifications and permissively licensed benchmark suites (**Apache-2.0** / **MIT** / public algorithmic literature). **Zero GPL, LGPL, AGPL, or proprietary code is copied or derived.**

## Source Tracks & License Audit

| Track | Directory | Upstream Reference | Upstream License | Adaptation Basis |
|---|---|---|---|---|
| **A. VerifyThis & VSTTE** | `verifythis/` | ETAPS VerifyThis (2010–2024) & VSTTE (2008–2012) published algorithmic verification challenges | Public academic problem specifications | Clean-room Taut specifications, loop invariants, termination measures, and paired single-fault mutants |
| **B. SV-COMP Safety & Overflow** | `svcomp/` | `sosy-lab/sv-benchmarks` (`NoOverflows`, `ReachSafety-Loops`, `ReachSafety-Arrays`, `Termination`, `BitVectors`, `Recursive`) | **Apache-2.0** (strictly permissive categories only; zero GPL tasks) | Clean-room Taut ports of canonical SAFE/UNSAFE safety & overflow patterns across all 8 integer widths |
| **C. Systems & Protocol Verification** | `systems/` | Rust Verification Challenge (Verus / Kani / Creusot / Flux) & TLA+ state-machine idioms | **MIT / Apache-2.0** | Clean-room Taut ports covering checked slices, linear typestates, `pack_bits` ISA codecs, comptime dispatch tables, double-entry conservation ledgers, and `let ... else` protocol parsing |
| **D. Advanced Algorithms, Graphs, Concurrency & IEEE-754** | `advanced/` | VerifyThis sorting/graph problems, Loom/TLA+ concurrency protocols, Berkeley TestFloat / IEEE-754-2019 special-value specs | **MIT / BSD-3 / Public Standards** | Clean-room Taut ports covering insertion/selection/merge sort conservation & bounds, Union-Find, binary heap, BFS, Dijkstra relaxation, SPSC/CAS/lock-lattice/epoch concurrency protocols, and IEEE-754 finite/NaN/±0/±Inf/subnormal conformance |
| **E. Industry Security, Consensus, Crypto & Weak-Memory Standards (`D-30`–`D-33`)** | `standards/` | SEI CERT-C (INT30/32/33-C), NIST Juliet / CWE-125/190/191/369/404/415, IEEE-754-2019 (Sec 6.3/7.2 & Sterbenz Lemma), Ongaro & Ousterhout Raft (TLA+, Election + Multi-Term Log Matching / Leader Completeness), Peterson (1981) & Sewell et al. (2010) x86-TSO FIFO Store-Buffer Weak Memory, Alglave et al. (2014) ARMv8/C11 Message-Passing (Relaxed vs STLR/LDAR Release-Acquire), Choi et al. (PACT 2018) Biased Reference Counting, Linux Kernel Seqlock, RFC 8439 ChaCha20 Quarter-Round, CLRS AVL/RB-Tree, Tarjan SCC, FIX settlement & HACL*/BearSSL constant-time idioms | **Public Domain / IETF RFC / NIST / MIT / BSD / Published Specs** | Clean-room Taut specifications and paired single-fault mutants covering balanced trees, global multiset sorting, multi-term Raft safety, x86-TSO & ARMv8/C11 acquire-release weak memory, Biased-RC promotion safety, RFC 8439 ChaCha20 check-free state, Seqlock/MPSC concurrency, CERT-C/CWE safety, IEEE-754 rounding/signed-zero/NaN, FIX fee conservation, and branchless constant-time masking |

## Evaluation Methodology References

- **SV-COMP Scoring Scheme** (Beyer, TACAS / ETAPS):
  - `Correct True` (`SAFE` verified): **+2**
  - `Correct False` (`UNSAFE` rejected): **+1**
  - `Unknown` (verifier inconclusive): **0**
  - `Wrong False` (`SAFE` falsely rejected): **-16**
  - `Wrong True` (`UNSAFE` falsely accepted — **soundness violation**): **-32** (hard CI gate requires `Wrong True == 0`)
- **Mariposa Verification Stability** (Zhou et al., SOSP 2023, MIT methodology):
  - Clean-room Python harness (`scripts/audit_mariposa_stability.py`) applying semantic-preserving perturbations (alpha-renaming, clause/item reordering, Z3 `:smt.random_seed` sweeps via `TAUT_SMT_SEED`).
- **Differential, Random-AST & Malformed-Input Fuzzing** (Csmith / YARPGen / YinYang / TypeFuzz methodology):
  - Clean-room grammar-based generator (`scripts/fuzz_verify_soundness.py`) checking every `Verify=PASS` program against MIR & LLVM AOT execution on boundary + random inputs matching `requires`.
  - Deep 5-way multi-feature differential compiler fuzzer (`scripts/fuzz_deep_compiler_5way.py`) and recursive grammar-driven random AST 5-way fuzzer (`scripts/fuzz_random_ast_5way.py`) checking AST verifier, exact 2's-complement MIR verifier (`--mir-verify`), MIR Eval, Cranelift JIT (`live_objects=0`), and LLVM AOT `-O0`/`-O2` (`live_objects=0`).
  - Malformed, mutated & deeply-nested robustness fuzzer (`crates/taut-verify/tests/fuzz_malformed_robustness.rs`) enforcing zero panics, zero stack overflows, and bounded latency across 1,000+ adversarial inputs.
