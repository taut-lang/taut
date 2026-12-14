# Taut

**Write ordinary systems code. Prove the invariants that matter — before runtime.**

[![CI](https://github.com/taut-lang/taut/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/taut/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/taut-lang/taut?label=release&color=a9441d)](https://github.com/taut-lang/taut/releases/tag/v0.6.1)
[![Playground](https://img.shields.io/badge/playground-try%20online-266037)](https://taut-lang.github.io/playground/)
[![License: MIT](https://img.shields.io/badge/license-MIT-50574a)](LICENSE)

Taut is a compiled, zero-GC systems, GPU, and AI programming language. Everyday code looks clean and familiar with **no garbage collector, no lifetime annotations, and no proof ceremony**. When correctness matters, you add refinement types, executable state-machine model checking, erased `ghost` fields, or verified GPU kernels directly in the same file — checked and compiled from one shared IR.

> **Why *Taut*?** **Taut** means *tight, with zero slack* (zero GC, 33 KB binaries, C-class speed) — and echoes **tautology** (invariants proved true in every reachable state). Its Chinese name is **饕餮** (*Tāotiè*, echoing the sound of *Taut*; English **Taut** remains the default primary name everywhere).

**[Try Playground](https://taut-lang.github.io/playground/)** · **[Live AI Demo](https://taut-lang.github.io/ai-demo/)** · **[Guide](https://taut-lang.github.io/guide/)** · **[Spec](https://taut-lang.github.io/spec/)** · **[Cookbook](https://taut-lang.github.io/cookbook/)** · **[Stdlib](https://taut-lang.github.io/stdlib/)** · **[References](https://taut-lang.github.io/references/)**

---

## Taut by Example

### 1. Everyday code: clean, value-semantic, zero boilerplate

You don't write proof annotations or borrow-checker lifetimes to get memory safety. Records and enums use value semantics backed by deterministic Perceus reference counting with automatic in-place reuse (`mutate`), and `match` is statically exhaustive.

```taut
pub enum CartEvent {
    AddItem(Int)
    ApplyCoupon(Int)
    Close
}

pub record Cart {
    subtotal Int
    discount Int
    closed Bool
}

pub pure fn apply(cart Cart, ev CartEvent) Cart {
    if cart.closed { return cart }
    match ev {
        AddItem(price) => {
            var next = cart
            mutate next { next.subtotal = cart.subtotal + price }
            next
        }
        ApplyCoupon(off) => {
            var next = cart
            mutate next { next.discount = cart.discount + off }
            next
        }
        Close => {
            var next = cart
            mutate next { next.closed = true }
            next
        }
    }
}

pub fn main() Int {
    var c = Cart { subtotal = 0, discount = 0, closed = false }
    c = apply(c, AddItem(200))
    c = apply(c, ApplyCoupon(25))
    c = apply(c, Close)
    print(c.subtotal - c.discount) // prints 175, zero GC pauses, 0 leaks
    0
}
```

[Run this in the browser Playground →](https://taut-lang.github.io/playground/#preset=ordinary-taut)

---

### 2. Catch domain bugs in types — before runtime (`where`, `requires`, `ensures`)

Attach invariants directly to types and fields. Simple algebraic proofs finish in milliseconds in **L0** (no solver spawn); harder obligations escalate automatically to **Z3/cvc5** and eliminate runtime bounds checks in native code.

```taut
pub type Percent = Int where 0 <= self && self <= 100

pub pure fn remaining(used Percent) Percent {
    100 - used
}

pub fn main() Int {
    let left = remaining(42)   // PASS: 2 L0-fast proofs, prints 58
    print(left)
    0
}
```

Change `42` to `120`, and `taut check` refuses to compile:

```text
error[E0410]: argument `used` of `remaining` violates refinement type `Percent`
  --> percent.taut:8:26
   | 120 <= 100 is false
```

Fields can even depend on other fields in the same record:

```taut
pub record Date {
    year  Int where 1 <= self && self <= 9999
    month Int where 1 <= self && self <= 12
    day   Int where 1 <= self && self <= days_in_month(year, month)
}

// Date { year = 2024, month = 2, day = 29 }  -> PASS (leap year, proved in L0)
// Date { year = 2023, month = 2, day = 29 }  -> REJECTED at compile time
```

[Try `Percent` in Playground →](https://taut-lang.github.io/playground/#preset=refinements) · [Try `Date` in Playground →](https://taut-lang.github.io/playground/#preset=date-record)

---

### 3. Code-as-Verification: model-check real code, erase `ghost` history

External TLA+ models easily drift from production code. In Taut, `@verify.model_check` exhaustively explores the **exact `impl StateMachine` MIR** that compiles to Cranelift and LLVM. History variables needed only for invariants are marked `ghost`: the compiler forbids production branches from reading them (`E0703`) and **erases them to 0 bytes** in native binaries.

```taut
import std.core as ops
import std.verify

pub enum LeaseEvent { Acquire, Revoke }
pub enum LeaseReject { Disabled }

pub record Lease {
    owner Int
    epoch Int
    ghost ever_revoked Bool    // proof-only: 0 bytes in Cranelift & LLVM binaries
}

impl ops.StateMachine for Lease {
    type Event = LeaseEvent
    type Rejection = LeaseReject

    pub pure fn step(self, ev LeaseEvent) Result[Lease, LeaseReject] {
        match ev {
            Acquire => {
                if self.owner == 0 && self.epoch == 0 {
                    var next = self
                    mutate next {
                        next.owner = 1
                        next.epoch = 1
                    }
                    Ok(next)
                } else { Err(Disabled) }
            }
            Revoke => {
                if self.owner == 1 {
                    var next = self
                    mutate next {
                        next.owner = 0
                        next.ever_revoked = true
                    }
                    Ok(next)
                } else { Err(Disabled) }
            }
        }
    }
}

pub pure fn init_lease() Lease { Lease { owner = 0, epoch = 0, ever_revoked = false } }
pub pure fn lease_events(s Lease) List[LeaseEvent] { [Acquire, Revoke] }
pub pure fn revoked_never_reacquires(s Lease) Bool { !(s.ever_revoked && s.owner == 1) }

@verify.model_check(init = init_lease, events = lease_events, invariants = [revoked_never_reacquires], max_states = 64)
pub pure fn verify_lease() Bool { true }
```

If production code ever branches on `s.ever_revoked` (e.g. `if s.ever_revoked { ... }`), `taut check` rejects it with **`E0703`**. You can also verify temporal liveness (`leads_to` under Weak / Strong Fairness via Tarjan SCC) and attach paired negative controls (`baseline = ...`, `expect_violation = ...`) to prove invariants catch real faults.

[Model-check in browser Playground →](https://taut-lang.github.io/playground/#preset=state-machine) · [Trigger `E0703` →](https://taut-lang.github.io/playground/#preset=ghost-leak) · [WF vs SF Liveness →](https://taut-lang.github.io/playground/#preset=liveness-fairness)

---

### 4. Single-source GPU kernels & zero-allocation systems (`@gpu.kernel`, `@ffi.repr(C)`)

Write a GPU kernel once with static bounds and cross-thread write-disjointness checks, and emit **Metal, CUDA, Vulkan SPIR-V, WGSL, and ROCm HIP** from the same source:

```taut
import std.nn.gpu

@gpu.kernel(grid_x = 8, grid_y = 1, grid_z = 1, group_x = 4, group_y = 1, group_z = 1)
pub fn saxpy(x List[Float32], y List[Float32], inout out List[Float32], alpha Float32) {
    let i = gpu_global_id_x()
    out[i] = alpha * x[i] + y[i]
}
```

For low-level CPU systems code, combine deterministic C-ABI structs with statically verified zero-allocation functions:

```taut
import std.ffi
import std.mem

@ffi.repr(C)
pub record PacketHeader { magic Int, length Int, checksum Int }

@mem.no_heap
pub pure fn checksum_series(n Int where 0 <= self && self <= 1000) Int {
    var acc = 0
    var i = 1
    while i <= n { acc = acc + i * 31; i = i + 1 }
    acc
}
```

[Run Zero-GC example in Playground →](https://taut-lang.github.io/playground/#preset=zero-gc-systems)

---

### 5. PyTorch-style ML & Transformer training (`std/nn`) — with compile-time shape checks

If you know PyTorch, `std/nn` feels immediately familiar — except tensor shape mismatches are caught **at compile time** instead of crashing hours into a training run:

| PyTorch (Runtime) | Taut `std/nn` (Static + Zero-GC) |
|---|---|
| `nn.Linear(4, 2)` | `nn.Linear(4, 2, seed=71)` (tracks `in_features`, `out_features` statically) |
| `nn.TransformerEncoderLayer(4, 1, 8)` | `nn.TransformerEncoderLayer(d_model=4, dim_feedforward=8, seed=17)` |
| `opt = AdamW(params, lr=0.05)` | `var opt = nn.AdamW(blk.parameters() + head.parameters(), lr=0.05, weight_decay=0.001)` |
| `loss = cross_entropy(head(blk(x)), y)` | `let loss = nn.cross_entropy(head(blk(x)), targets)` — **shape-proved at compile time** |
| `loss.backward(); opt.step()` | `loss.backward(); opt.step()` |
| `x @ w` / `head(blk(x))` → runtime `RuntimeError` | `x @ w` & `head(blk(x))` → **compile-time `E0440`** on `Matrix[R, C]` & `nn.Tensor[R, C]` |

```taut
import std.gpu.tensor
import std.nn as nn

// 1. Compile-time shape verification: Matrix[4, 8] @ Matrix[8, 2] -> Matrix[4, 2]
//    Changing Matrix[8, 2] -> Matrix[6, 2] is rejected statically before runtime (E0440)!
pub pure fn verified_proj(x tensor.Matrix[4, 8], w tensor.Matrix[8, 2]) tensor.Matrix[4, 2] {
    x @ w
}

// 2. PyTorch-style TransformerEncoderLayer + callable modules + reverse-mode autograd + AdamW
//    Every layer tracks rows/cols statically: plugging nn.Linear(6, 2) after d_model=4 fails with E0440!
pub fn train_transformer() Float {
    let seq = nn.tensor(3, 4, [
        1.0,  0.2, -0.5,  0.3,
       -0.4,  1.1,  0.2, -0.8,
        0.5, -0.6,  1.2,  0.4,
    ])
    let targets List[Int] = [0, 1, 0]
    let blk  = nn.TransformerEncoderLayer(d_model=4, dim_feedforward=8, seed=17)
    let head = nn.Linear(4, 2, seed=71)
    var opt  = nn.AdamW(blk.parameters() + head.parameters(), lr=0.05, weight_decay=0.001)

    var loss_val = 0.0
    var ep = 0
    while ep < 25 {
        opt.zero_grad()
        let loss = nn.cross_entropy(head(blk(seq)), targets)
        loss_val = loss.item()
        loss.backward()
        opt.step()
        ep += 1
    }
    loss_val
}
```

Pass a mismatched `Matrix[6, 2]` or wire `nn.Linear(6, 2)` after a `d_model=4` `TransformerEncoderLayer` ([`examples/showcase/bad_nn_shape.taut`](examples/showcase/bad_nn_shape.taut)) and `taut check` fails immediately at compile time:

```text
error[E0440]: precondition `requires` of `Matrix[4, 8].matmul` violated
  --> examples/showcase/bad_nn_shape.taut:13:5
   = verdict: refuted (static contradiction proved by L0)
   = note: disjoint intervals `[8..=8] == [6..=6]`

error[E0440]: precondition `requires` of `Linear.call` may be violated
  --> examples/showcase/bad_nn_shape.taut:20:5
   = verdict: refuted (concrete counterexample found)
   = note: counterexample found by L1 SMT (Z3)
```

Full finite-difference gradient checks, XOR MLP convergence, Transformer training, and FP16 AMP (`MixedPrecisionLinear` + `GradScaler`) live in [`std/nn/nn_test.taut`](std/nn/nn_test.taut).

---

### 6. LLM: 100% Pure-Taut GPU inference (`std/ai/llm`) & training (`std/nn/train`)

Taut's built-in `std/ai/llm` runs quantized GGUF LLMs (Q4_0 / Q4_1 / Q6_K / Q8_0) in **100% Pure Taut** across Metal and CUDA — surpassing our legacy 20,283-line Objective-C engine on every metric (**415+ tok/s Q4_0 decode**, **5.4 ms TTFT**, **157 ms load**, **290 tok/s Q8_0 decode** on Apple M4 Max `Llama-3.2-1B`, zero AI C/ObjC shims; [`std/ai/llm.taut`](std/ai/llm.taut), [`std/ai/kernels.taut`](std/ai/kernels.taut)):

```taut,no_run
import std.ai.llm
import std.os.io

// 100% Pure-Taut GPU LLM inference (Metal / CUDA, zero AI C/ObjC code):
pub fn run_local_llm(gguf_path Text, prompt Text) Result[Int, Text] {
    let model = llm.LLM.load(gguf_path, max_ctx=2048)?
    let out   = model.generate(prompt, max_tokens=64, temperature=0.7, top_p=0.9)
    io.println(out.text)
    model.free()
    Ok(len(out.tokens))
}
```

For LLM **training & fine-tuning**, Taut pairs declarative `@gpu.graph` optimizer/cross-entropy graphs (master-weight-free FP16 AdamW with Philox stochastic rounding & auto-padded vocab) with verified analytical reverse-mode VJP, stateless RNG activation recomputation, overflow-skip, and multi-rank AllReduce in [`std/nn/train.taut`](std/nn/train.taut) and [`examples/showcase/taut_stage5_llmc_bench.taut`](examples/showcase/taut_stage5_llmc_bench.taut):

```taut
import std.core as types
import std.gpu.tensor
import std.nn as nn
import std.nn.gpu

// Declarative GPU training op: master-weight-free FP16 AdamW (zero hand-written GPU kernels)
@gpu.graph("tensor_dataflow")
pub pure fn llm_adamw_fp16(
    p tensor.Matrix[1024, 4096, DType = Float16],
    g tensor.Matrix[1024, 4096, DType = Float16],
    m tensor.Matrix[1024, 4096, DType = Float16],
    v tensor.Matrix[1024, 4096, DType = Float16],
) tensor.Matrix[1024, 4096, DType = Float16] {
    tensor.tg_adamw_step(p, g, m, v)
}

// Verified RMSNorm AMP training step: stateless RNG recomputation + analytical VJP + AdamW
pub pure fn run_rmsnorm_train_step() Result[nn.TrainStepReceipt, Text] {
    let x      = [1.0, -0.5, 0.25, 0.75]
    let target = [0.5, -0.5, 0.5,  0.5]
    var weight = [1.0, 1.0, 1.0, 1.0]
    var adam   = nn.adamw_state_new(4)
    var scale  = 1024.0
    var batches types.NonNegative = 0
    var steps   types.NonNegative = 0
    nn.rmsnorm_amp_train_step(
        x, target, 1, 4, 0.00001,
        weight, adam, scale, batches, steps,
        nn.rng_key_new(42), 0.9, 0.01, false,
    )
}
```

<!-- BEGIN AUTO-GENERATED:README_AI_DEMO -->Want to try a **100% Taut-written & Taut-compiled** quantized LLM engine (`83 KB` Wasm32 SIMD + `25 KB` WebGPU WGSL, 12 kernels, 1322 proofs verified, zero ONNX/Transformers.js) running `Qwen2.5-0.5B` & `SmolLM2` GGUF models right in your browser? Open the **[Live AI Demo →](https://taut-lang.github.io/ai-demo/)**.<!-- END AUTO-GENERATED:README_AI_DEMO -->

---

### 7. Bidirectional Python Interop — Zero-Header, Zero-Copy & Direct `.taut` Import (`packages/taut-python`)

Interoperate bidirectionally with **CPython 3.10–3.14** without `Python.h` or `-lpython` link flags (`packages/taut-python` resolves CPython symbols dynamically at runtime, wraps handles with Perceus RAII `ops.Drop`, and shares `bytes`/`bytearray`/`memoryview`/`array.array`/NumPy buffers **zero-copy** via PEP 3118 `PyBufferView`). Python scripts can also `import` `.taut` modules directly via [`taut_importer.py`](packages/taut-python/python/taut_importer.py) (see [`packages/taut-python/README.md`](packages/taut-python/README.md), [`examples/taut_calls_python/main.taut`](packages/taut-python/examples/taut_calls_python/main.taut), and [`examples/fast_kernels/fast_kernels.taut`](packages/taut-python/examples/fast_kernels/fast_kernels.taut)); for a standalone Python 3.14t no-GIL runtime on Taut + Kova, see [`taut-lang/spindle`](https://github.com/taut-lang/spindle):

```taut,ignore
import taut_python as py

fn main() {
    let _rt = match py.Python.init() { Ok(r) => r, Err(_) => { return } }
    let _gil = py.Python.gil()

    // 1. Call any Python module (`math`, `json`, `numpy`, `torch`...) — zero link flags
    let math_mod = match py.Python.import_module("math") { Ok(m) => m, Err(_) => { return } }
    let sqrt_fn  = match math_mod.attr("sqrt") { Ok(f) => f, Err(_) => { return } }
    let res      = match sqrt_fn.call1(py.PyObject.from_float(144.0)) { Ok(r) => r, Err(_) => { return } }
    assert res.to_float() == Ok(12.0)

    // 2. Zero-copy PEP 3118 `PyBufferView`: mutate a Python bytearray in place (RAII Drop)
    let ba = match py.Python.eval("bytearray(b'taut')") { Ok(v) => v, Err(_) => { return } }
    {
        let view = match ba.buffer(true) { Ok(v) => v, Err(_) => { return } }
        let n = view.len_u8()
        if !view.is_readonly() {
            var i = 0
            while i < n
                invariant 0 <= i && i <= n
            {
                let b = view.get_u8(i) as Int
                view.set_u8(i, ((b - 32) & 255) as UInt8)
                i += 1
            }
        }
    }
}
```

[See Python interop recipes in the Cookbook →](https://taut-lang.github.io/taut/cookbook/#python-interop) · [Apple Objective-C showcase →](examples/showcase/objc_interop.taut)

---

## Capabilities

### Progressive Formal Verification (Zero-Annotation Safety First, Pay Only for What You Prove)
- **Zero-Annotation Automatic Safety + Tier L0/L1 Contracts**: Automatically proves forward/countdown/offset bounds elision, `nsw` overflow-free arithmetic, non-zero divisors, and `pack_bits[UInt32]` mutual-inverse bitfield codecs on ordinary code (`0.00%` annotations), audited in-process by a zero-dependency minimal-TCB **`FarkasUnsat` / `BvBoundsUnsat` proof kernel** + Fail-Closed **Z3 / cvc5** SMT solving with live **cvc5 Alethe 2.0** replay (`taut verify-proofs`), SHA-256-sealed **Two-Surface Verification Receipts** (`taut check --receipt-out` / `taut receipt diff`, [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md)), and sanitized counterexample-to-test synthesis (`--emit-repro-test`).
- **Live Lean 4 Export, Mechanized Metatheory & Industry Evaluation**: `taut check --export-lean4` synthesizes 0-`sorry` Lean 4 proofs for runtime kernels, N-field bitpacks, and Hoare `while` loop invariants (8/8 VerifyThis loops), backed by an **11-theorem 0-`sorry` Lean 4 Core Taut soundness metatheory** ([`proofs/lean4/CoreTautSoundness.lean`](proofs/lean4/CoreTautSoundness.lean), including `StateMachine` ghost-erasure bisimulation & Biased-RC ownership/promotion soundness). Validated on **150 industry verification tasks** (**253/253 = 100% SV-COMP score**, `0 WrongTrue`, [`SCOREBOARD.md`](benchmarks/verification/SCOREBOARD.md)), **2,027 Official SV-COMP tasks** (**+254 score, 100.00% precision**, [`SVCOMP_OFFICIAL_REPORT.md`](benchmarks/verification/SVCOMP_OFFICIAL_REPORT.md)), and **11-family 5/6-way deep differential & `abi-cafe` C-ABI fuzzing**.
- **Executable Model Checking & Quint/TLA+ Export**: Exhaustive Shared-MIR BFS safety, **Tarjan-SCC temporal liveness** (`leads_to`, `weak_fair`, `strong_fair`), non-vacuous negative controls (`fault_traversed = true`), unified `ghost` proof-only fields/functions/blocks (`E0703` non-interference + 0-byte runtime erasure), and **TLA+ & Quint (`.qnt`) export** (`--export-tla`, `--export-quint`, `--replay`) via `impl StateMachine` + `@verify.model_check`. Verified 1:1 against TLC 2.19 on the 1,846-state industrial [`EffectBudgetProtocol`](examples/protocols/effect_budget_protocol.taut).
- **Effects, Concurrency & Schema Safety**: Fine-grained capability effects (`io[Cap]`), lexical `phase(store)` blocks, static deadlock freedom via `@lock.lattice` + `@lock.acquires`; SMT-verified lossless bidirectional schema migrations (`@evolve.schema` + `@evolve.migration` + expand/contract SQL) and SemVer evolution gate (`taut pkg verify`).

### Zero-GC Systems, Pure-Taut Verified Runtime & Multi-Backend Codegen
- **Verified Pure-Taut Runtime & Zero-GC Memory (`D-32`–`D-40`)**: **211 verified Pure-Taut runtime C-ABI functions** (24 zero-trap ThinLTO microkernel ops + 52 cross-OS macOS/Linux/Windows PAL exports + 135 required / 141 total core ABI exports for `AtomicInt`, Perceus RC/FIP reuse, stackless `AsyncFrame`, `Text`, `Bytes`, `List`, `TautBuf`, Bitops, zero-heap formatting, and GPU host codecs — shared identically across LLVM AOT and Kova) verified with ASan+UBSan+TSan and Lean 4 at **0.90×–1.06× latency** vs legacy C11. Deterministic Perceus Biased-RC with `@mem.fip` in-place reuse, `@mem.no_heap`, `@mem.arena`, `@ffi.repr(C|UIntN)` zero-alloc unit enums & bitfields, `@derive(FromRepr, Name)`, `quote match_arms`, Go-style **Directory-as-Package (`D-26`)**, and portable SIMD (`Float32x4`..`UInt8x16`) across LLVM AOT, Cranelift JIT, and Wasm32 `v128`.
- **Single-Source MIR Backends & Shared Global Cache**: Unified single-source `taut-mir` (with O(1)-stack tail-call trampoline & width-typed raw memory MIR `D-37`) targeting **Cranelift JIT** (`taut run`), optimizing **LLVM 22 AOT** (`taut build --opt O3`), **Standalone Wasm32 Direct** (`taut build-wasm`), optional **Kova Native Backend** (`--backend kova` / `--emit-kir` with compile-time KIR MVS/RC soundness validation), **Go-style unified global cache** (`taut cache dir|status|gc|clean|warmup-std`), plus **Stage-3 → Stage-4 bit-exact self-hosting compiler bootstrap (0% Rust)** and **k3s Jepsen-verified Raft persistence**.
<!-- BEGIN AUTO-GENERATED:README_PERF -->
- **Zero-Annotation Automatic Safety + Faster-than-C Performance ([`benchmarks/PERFORMANCE.md`](benchmarks/PERFORMANCE.md) · [Issue #86](https://github.com/taut-lang/taut/issues/86))**: Geometric mean **1.06× faster than C (`clang -O3`, 0.94× runtime)**, **1.07× faster than Rust (`-O3`)**, and **1.81× faster than Go** across **all 16 CPU, stdlib container (`1.20×` faster than C), and zero-GC cyclic-graph workloads** on Apple M4 Max with **32.8–68.6 KB** native binaries (median `34.7 KB`), `live_objects = 0`, and **10,781 automatic safety proofs at `0.00%` annotations** (3336 bounds checks elided, 6575 `nsw` overflow-free ops, plus 8285 in-process `FarkasUnsat` kernel-audited stdlib bounds).
- **Low-Concurrency RSS & C10K+ Concurrency / Tail-Latency vs Go ([`benchmarks/concurrency/`](benchmarks/concurrency/README.md))**: **4.6× lower Idle RSS** (`2.23 MB` vs Go `10.20 MB`), **44.5× lower C10K Peak RSS** across 10,000 live Keep-Alive TCP sockets (`6.11 MB` vs Go `272.14 MB`) at **1.07× higher QPS** (`119,676` vs `112,161 req/s`) and **1.2× lower P99**, **25.8× lower live-heap P99.99** & **23.0× lower worst-case GC spike** (`15.9 µs` vs `366.0 µs` over 500k live objs), and **2.05× faster C50K parallel tasks** (`6.26 ms` vs `12.80 ms`).
- **Hardware-Ceiling GPU Tile-IR & PEP 703 Free-Threaded Python 3.14t**: Compiler-generated Metal Tile-IR achieves **14.70 TFLOPS FP16 GEMM (98.4% of Apple MPS)**, **10.02 TFLOPS Causal FlashAttention-2**, and **464.1 GB/s fused RMSNorm (85.0% BW)** alongside CUDA SM89/SM90/SM120 codegen & persistent hardware autotune cache; `taut build --export python` builds self-contained **PEP 517 wheels** and **PEP 703 No-GIL** extensions (**219.7×** 1T vs Pure Python, **7.76×** 8-thread scaling, **44.8×** zero-copy dot).
<!-- END AUTO-GENERATED:README_PERF -->

![Taut vs C, Rust, and Go CPU benchmark runtime and binary size comparison](site/charts/bench_cpu_languages.svg)

### Verified GPU & Pure-Taut Multimodal AI
- **Single-Source GPU + Tile-IR Autotuner**: `@gpu.kernel` (`E0842` barrier uniformity + `E0843` disjoint-write proofs) + `@gpu.struct` + `@gpu.graph` targeting **Metal (MSL), CUDA (SM89/SM90/SM120), Vulkan SPIR-V, WebGPU (WGSL), AMD ROCm (HIPRTC), StableHLO, and MLIR Linalg+GPU** with compiler-generated Tile-IR headers and persistent hardware autotune cache.
- **Real-World Proof Point (`apps/taut-ai-bench/`)**: One **1.16 MiB** Pure-Taut Metal native binary (`Perceus live_objects = 0`, zero Python/PyTorch/ONNX runtime) running LLM serving, Whisper ASR, Kokoro-82M TTS, and SmolVLM2-500M VLM on Apple M4 Max:

![Pure-Taut Metal AI benchmarks across LLM serving, Whisper ASR, Kokoro TTS, and SmolVLM2 VLM](site/charts/bench_ai_multimodal.svg)

| Workload | Model | Parity vs Reference | Cold Start | Warm Speed | Peak RSS |
|---|---|---|---:|---:|---:|
| **LLM Serving (`B=16`)** | `Llama-3.2-1B-Q8` | 100% char-identical | 574 ms | **612.9 tok/s** *(1.47× llama.cpp)* | **315 MiB** *(5.5× lower than llama.cpp)* |
| **Multimodal VLM** | `SmolVLM2-500M` | **64/64 exact tokens (100%)**, cos `0.999998` | 556 ms | **260 tok/s** (`39.5 ms` TTFT) | **103.4 MiB** *(14× lower than MLX, 32× lower than PyTorch)* |
| **Speech Synthesis (TTS)** | `Kokoro-82M` (24 kHz) | **100% duration**, Mel cos `0.999981` | 286.5 ms | **87.6× RT** *(4.0× faster than PyTorch MPS)* | 485.9 MiB |
| **Speech Recognition (ASR)** | `Whisper-Tiny` | **28/28 & 91/91 exact tokens (0% WER)** | 275 ms | **102.4× RT** *(3.2× faster than whisper.cpp)* | 147.6 MiB |

### Standard Library, Tooling & Polyglot Interop
<!-- BEGIN AUTO-GENERATED:README_STDLIB -->- **32 Pure-Taut `std/` Namespaces (144 modules)**: `core`, `freestanding`, `collections`, `text`, `math`, `encoding`, `regex`, `time`, `io`, `random`, `testing`, `verify`, `proof`, `lock`, `evolve`, `mem`, `ffi`, `ai`, `nn`, `gpu`, `simd`, `os`, `net`, `db`, `sync`, `context`, `crypto`, `log`, `web`, `ui`, `interop`, `codegen`.<!-- END AUTO-GENERATED:README_STDLIB -->
- **Polyglot Exports & Tooling**: Export C headers (`--emit-header`), ABI JSON (`--emit-abi-json`), self-contained **PEP 517 Python 3.14t No-GIL wheels** + zero-copy N-D DLPack, Node N-API, Swift, Java/Kotlin, C++17, Safe Rust, Zig, and Go via `taut build --export <lang>`; import C headers into Taut via `taut bindgen <header.h>`; first-class **Literate Markdown** (`.md` / `.taut.md`) & `taut doctest`; per-function proof-hover/inlay/codelens LSP (`taut lsp`), canonical formatter (`taut fmt`), and VS Code extension (`editors/vscode/`).

---

## Install & Use

### Option 1: Try Instantly in Your Browser (Zero Install)
Open the **[Taut Playground](https://taut-lang.github.io/playground/)** — checks, executes, and model-checks Taut code right in your browser with no setup required.

### Option 2: Install Release (`v0.6.1`)

Pre-built binaries with `std/` included are published across **9 targets**: **macOS (Apple Silicon & Intel)**, **Linux (x86_64, ARM64, i686, ARMv7 + `.deb`/`.rpm` via Gemfury)**, and **Windows (x64, ARM64, x86 MSVC)**:

```bash
# macOS & Linux (SHA-256 verified -> ~/.taut/bin)
curl -fsSL https://raw.githubusercontent.com/taut-lang/taut/main/packaging/install.sh | sh

# Homebrew (macOS & Linux)
brew tap taut-lang/tap && brew install taut
```

```powershell
# Windows PowerShell (x64 / ARM64 / x86 MSVC, SHA-256 verified)
irm https://raw.githubusercontent.com/taut-lang/taut/main/packaging/install.ps1 | iex

# WinGet
winget install TautLang.Taut
```

Optional system tools for full L1 SMT solving and LLVM AOT builds:
- **macOS**: `brew install z3 llvm`
- **Ubuntu / Debian**: `sudo apt-get install -y z3 clang llvm`
- **APT / YUM (Gemfury)**: `https://apt.fury.io/taut-lang/` (`.deb`) and `https://yum.fury.io/taut-lang/` (`.rpm`) — plus all 9 release archives & `SHA256SUMS.txt` on [GitHub Releases (`v0.6.1`)](https://github.com/taut-lang/taut/releases/tag/v0.6.1), Homebrew tap [`taut-lang/homebrew-tap`](https://github.com/taut-lang/homebrew-tap), Scoop (`packaging/scoop/taut.json`), AUR (`packaging/aur/PKGBUILD`), and WinGet [`microsoft/winget-pkgs`](https://github.com/microsoft/winget-pkgs) (release notes in [`CHANGELOG.md`](CHANGELOG.md), packaging details in [`docs/org-migration-and-release.md`](docs/org-migration-and-release.md)).

### First Commands

```bash
taut --version                                             # Verify installation
taut check examples/refinements/percent.taut                 # Static L0/L1 verification
taut run examples/refinements/percent.taut                   # Cranelift JIT execution
taut build --opt O3 -o percent examples/refinements/percent.taut  # Native LLVM AOT binary
taut modelcheck examples/protocols/effect_budget_protocol.taut --export-quint out_qnt/  # Shared-MIR BFS + Quint export
taut build --export python --export-dir dist/ pkg.taut     # Self-contained PEP 517 Python 3.14t No-GIL wheel
taut cache status                                          # Inspect shared global build/verify/SMT/GPU cache
taut test std/testing/stdlib_phase1_test.taut              # Run tests with Perceus leak check
taut run examples/literate/verified_wallet.md                # Run Literate Markdown directly!
taut doctest README.md docs/ site/                           # Compile-verify all doc & website code blocks
taut fmt src/main.taut                                       # Format source
taut lsp                                                   # Start Language Server over stdio
```

### GitHub Actions (`setup-taut`)

```yaml
steps:
  - uses: actions/checkout@v4
  - uses: taut-lang/setup-taut@v1
    with:
      version: v0.6.1
      install-z3: "true"
  - run: taut check src/main.taut
  - run: taut test .
```

### Build from Source

Requires Rust 1.85+ (Edition 2024), `z3`, and LLVM/Clang:

```bash
git clone https://github.com/taut-lang/taut.git
cd taut
cargo build --release --bin taut
./target/release/taut check examples/refinements/percent.taut
```

---

## Documentation & Links

- **Website**: [Overview](https://taut-lang.github.io/) · [Getting Started Guide](https://taut-lang.github.io/guide/) · [Language Specification](https://taut-lang.github.io/spec/) · [Cookbook](https://taut-lang.github.io/cookbook/) · [Stdlib Reference](https://taut-lang.github.io/stdlib/) · [References (CLI / Errors / Attributes / ADRs)](https://taut-lang.github.io/references/)
- **Formal Verification, Systems Guide & Benchmarks**: [`docs/formal-verification-best-practices.md`](docs/formal-verification-best-practices.md) · [`docs/guides/systems-and-runtime-best-practices.md`](docs/guides/systems-and-runtime-best-practices.md) · [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md) · [`benchmarks/verification/SCOREBOARD.md`](benchmarks/verification/SCOREBOARD.md) · [`benchmarks/verification/SVCOMP_OFFICIAL_REPORT.md`](benchmarks/verification/SVCOMP_OFFICIAL_REPORT.md) · [`proofs/lean4/CoreTautSoundness.lean`](proofs/lean4/CoreTautSoundness.lean)
- **Design & Architecture**: [`docs/DECISIONS.md`](docs/DECISIONS.md) (`D-01`–`D-56`) · [`docs/completeness-matrix.md`](docs/completeness-matrix.md) · [`docs/adr/`](docs/adr/) (`ADR-0001`–`ADR-0008`)
- **Releases & Org Migration**: [`docs/org-migration-and-release.md`](docs/org-migration-and-release.md) · [`packaging/`](packaging/)

## License

MIT — see [LICENSE](LICENSE).
