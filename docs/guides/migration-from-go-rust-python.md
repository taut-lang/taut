# Migrating to Taut from Go, Rust, or Python

> **Target audience**: Experienced Go, Rust, or Python engineers who want to become productive in **Taut** in 15 minutes — without reading a formal-methods textbook first.
>
> Every Taut code block in this guide is continuously verified and executed by `taut doctest docs/guides/migration-from-go-rust-python.md`.

---

## 1. Quick Mental Model Map

| Concept | Go | Rust | Python | **Taut** |
| --- | --- | --- | --- | --- |
| Memory management | Tracing GC (STW / live-heap scans) | Ownership + Lifetimes (`'a`) | Refcount + cycle GC | **Perceus RC + In-Place Reuse** (0 GC pauses, 0 lifetime annotations) |
| Mutability | Pointers `*T` | `&mut T` | Everything mutable by default | `let` (immutable value) / `var` (mutable local) / `inout` (explicit mutation) |
| Error handling | `(T, error)` + `if err != nil` | `Result<T, E>` + `?` | `try` / `except` | `Result[T, E]` + `?` + exhaustive `match` |
| Strings / formatting | `fmt.Sprintf(...)` | `format!("{x}")` | `f"{x:.2f}"` | `f"val={x}, pi={3.14159:.2f}"` (single-buffer zero-alloc `Int` fusion) |
| Concurrency | goroutines + `chan T` | `tokio` / `std::thread` | `asyncio` | `async fn` / `await` + `Channel[T]` + `http_serve_sharded` (`kqueue`/`epoll` + `SO_REUSEPORT`) |
| Serialization | `encoding/json` struct tags | `serde::Serialize` | `dataclasses` / `pydantic` | `@derive(Serialize, Deserialize)` (`std.encoding.json`) |
| Safety guarantees | Runtime nil/bounds panics | Borrow checker + runtime bounds panics | Runtime errors | **Opt-in compile-time contracts** (`where`, `requires`, `ensures`, `invariant`) that erase bounds & overflow checks |

---

## 2. Coming from Go

### Go `if err != nil` & structs -> Taut `Result[T, E]` + `?` + value records

In Go, structs are copied or shared via `*T` pointers and errors are checked manually on every call. In Taut, records have **value semantics** (Copy-on-Write when shared, O(1) in-place mutation when unique via Perceus), and errors propagate cleanly with `?`.

```taut
import std.core as types

pub record Order {
    id    Int
    cents Int
}

pub pure fn parse_order(id Int, cents Int) Result[Order, Text] {
    if id <= 0 {
        return Err("invalid order id")
    }
    if cents <= 0 {
        return Err("amount must be positive")
    }
    Ok(Order { id, cents })
}

pub pure fn total_with_fee(id Int, cents Int) Result[Int, Text] {
    let ord = parse_order(id, cents)?
    Ok(ord.cents + 50)
}

@test
fn test_go_style_result_propagation() {
    assert total_with_fee(1, 1000) == Ok(1050)
    assert total_with_fee(0, 1000) == Err("invalid order id")
}
```

### Go goroutines + channels -> Taut OS threads / `async` + typed `Channel[T]`

Because Taut has **no tracing GC**, holding 500,000 live session records in memory never causes P99.9 tail-latency spikes during concurrent channel traffic (`23×` lower max latency spikes and `44×` lower C10K RSS than Go).

```taut
import std.sync as sync

pub fn fan_in_sum(n Int) Int {
    let ch Channel[Int] = Channel.new()
    let t1 = sync.thread_start(|| {
        var acc = 0
        var i = 1
        while i <= n {
            acc += i
            i += 1
        }
        ch.send(acc)
        0
    })
    let t2 = sync.thread_start(|| {
        ch.send(100)
        0
    })
    let a = match ch.recv() { Some(v) => v, None => 0 }
    let b = match ch.recv() { Some(v) => v, None => 0 }
    t1.join()
    t2.join()
    a + b
}

@test
fn test_channel_fan_in() {
    assert fan_in_sum(10) == 155
}
```

---

## 3. Coming from Rust

### Rust `&mut self` & lifetimes -> Taut `inout self` & Perceus value semantics

You never fight lifetime parameters (`'a`, `Rc<RefCell<T>>`, `Arc<Mutex<T>>`) just to hold references or build graphs/trees. When a value has reference count `1` (the common case), Perceus mutates it **in place at C `-O3` speed**. When you want Rust-style must-consume typestate safety (e.g., mandatory transaction commit/rollback), mark a record `@linear pub record`.

```taut
@linear pub record DbTx {
    tx_id Int
}

@linear pub record FailedTx {
    tx_id Int
}

pub enum Step {
    Ready(DbTx)
    Aborted(FailedTx)
}

impl DbTx {
    pub fn begin(tx_id Int) DbTx {
        DbTx { tx_id }
    }

    pub fn exec(self, ok Bool) Step {
        if ok {
            Step.Ready(self)
        } else {
            Step.Aborted(FailedTx { tx_id = self.tx_id })
        }
    }

    pub fn commit(self) Int { self.tx_id }
}

impl FailedTx {
    pub fn rollback(self) Int { -self.tx_id }
}

pub fn run_transaction(ok Bool) Int {
    let tx = DbTx.begin(42)
    match tx.exec(ok) {
        Step.Ready(live) => live.commit()
        Step.Aborted(failed) => failed.rollback()
    }
}

@test
fn test_rust_typestate_linear_tx() {
    assert run_transaction(true) == 42
    assert run_transaction(false) == -42
}
```

### Rust runtime bounds checks -> Taut compile-time proved zero-overhead indexing

In Rust, `xs[i]` emits a runtime bounds check unless LLVM can prove it away locally. In Taut, a single `where` or loop `invariant` lets the verifier eliminate bounds checks **and** prove conservation invariants at compile time.

```taut
pub record AccountPair {
    from_bal Int
    to_bal   Int
    total    Int
    where from_bal >= 0 && to_bal >= 0 && from_bal + to_bal == total
}

impl AccountPair {
    pub fn transfer(inout self, amount Int)
        requires amount > 0 && amount <= self.from_bal
        ensures self.to_bal == old(self.to_bal) + amount
    {
        self.from_bal -= amount
        self.to_bal += amount
    }
}

@test
fn test_conservation_law() {
    var pair = AccountPair { from_bal = 500, to_bal = 100, total = 600 }
    pair.transfer(150)
    assert pair.from_bal == 350
    assert pair.to_bal == 250
}
```

---

## 4. Coming from Python

### Python f-strings, list comprehensions & `@dataclass` -> Native compiled Taut

Taut keeps Python's clean expression syntax — `f"..."` formatting, named & default arguments, slices `xs[1..4]`, `for` loops, and `@derive(Eq, Display, Serialize, Deserialize)` — while compiling to a standalone native binary that runs at C `-O3` speed.

```taut
import std.encoding.serde
import std.encoding.json as json

@derive(Eq, Serialize, Deserialize)
pub record User {
    name  Text
    score Int
}

pub pure fn greet(name Text, role Text = "engineer") Text {
    f"Hello {name} ({role})"
}

@test
fn test_pythonic_ergonomics_and_json() {
    assert greet("Ada") == "Hello Ada (engineer)"
    assert greet(role = "architect", name = "Linus") == "Hello Linus (architect)"

    let u = User { name = "Grace", score = 99 }
    let raw = json.to_json_string(u)
    match json.from_json_string[User](raw) {
        Ok(decoded) => {
            assert decoded == u
        }
        Err(_) => {
            assert false
        }
    }
}
```

### Python NumPy / PyTorch -> Single-source Taut `taut_nn` (`@` matmul, autograd, Metal/Vulkan/WebGPU)

Instead of gluing Python to C++/CUDA extensions, Taut compiles the same high-level tensor code natively to CPU SIMD, Apple Silicon Metal, Vulkan/SPIR-V, and browser WebGPU:

- `let y = x @ w` — native matrix multiplication operator
- `taut_nn.autograd` — reverse-mode VJP autograd with AdamW & cosine LR schedule
- `taut_nn.gguf` — zero-copy `mmap` Q4_K / Q8_0 / F16 quantized LLM inference (SmolLM2, Whisper, Kokoro TTS, SmolVLM2)

---

## 5. Next Steps

- **Cookbook**: Browse copy-pasteable everyday recipes in the [Taut Cookbook](../../site/cookbook/index.html).
- **Progressive Verification**: Add safety contracts gradually (Level 0 plain code -> Level 1 `where` types -> Level 2 `requires`/`ensures` -> Level 3 zero-Z3 kernel proofs) in [Formal Verification Best Practices](../formal-verification-best-practices.md).
- **Project Scaffolding**: Start immediately with `taut new my_app --template cli|web|gpui|game|gpu|tui`.
