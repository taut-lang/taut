# AArch64 6-Encoder × 122-Mutation Verification Benchmark

Pure-text specification sensitivity and bitvector refutation benchmark extracted from the 2026-12-13 empirical study ([`docs/research/2026-12-13-taut-verification-study/`](../../../docs/research/2026-12-13-taut-verification-study/), Section 09).

## Contents

- `original/` — 6 AArch64 arithmetic encoder baselines (`a64_{add,sub}_{imm,reg}`, `a64_{madd,msub}`) and 122 single-fault mutations (`66 fixed_bit`, `40 reg`, `16 bool`) under the original 5-clause contracts.
- `strengthened/` — The same 6 baselines + 122 single-fault mutations with the 8 strengthened fixed-opcode-mask and flag-bit contracts.
- `cases.csv` — Mutation catalog, expected witness inputs, reference hex encodings (verified against LLVM `llvm-mc`), and violated clauses.
- `meta.json` / `summary.json` — Original study snapshot baseline (`taut 0.6.1 @ ad1b6cfb`).
- `run_mutations.py` — Standalone Python 3 runner invoking `taut check --json --strict-overflow --mir-verify`.

## Historical vs Current Results (`strengthened`, `--strict-overflow --mir-verify`)

| Mutation Kind | Count | Baseline (`ad1b6cfb`) Pass / Refuted / Unknown | Current (PR #239) Pass / Refuted / Unknown | Concrete Counterexamples |
|---|---:|---|---|---|
| `fixed_bit` | 66 | `0 / 66 / 0` | `0 / 66 / 0` | 66/66 universal L0 static contradiction |
| `reg` | 40 | `0 / 0 / 40` | `0 / 40 / 0` | 40/40 exact `QF_BV` counterexamples |
| `bool` | 16 | `0 / 0 / 16` | `0 / 16 / 0` | 16/16 exact `QF_BV` counterexamples |
| **Total** | **122** | **`0 / 66 / 56`** | **`0 / 122 / 0`** | **6/6 baselines PASS, 0 Unknown** |

## Running Locally

```bash
cargo build --release -p taut-cli --bin taut
python3 benchmarks/verification/arm64_enc_mutations/run_mutations.py --taut target/release/taut --suite strengthened --jobs 4
python3 benchmarks/verification/arm64_enc_mutations/run_mutations.py --taut target/release/taut --suite original --jobs 4
```
