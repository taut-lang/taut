# Distributed Systems & High-Concurrency Hero Cases

| Scenario | File | What It Proves / Demonstrates |
| --- | --- | --- |
| **Assume-Guarantee + Seeded DST Replay** | [`multirepo_order_sim.taut`](multirepo_order_sim.taut) | Shared `InventoryRole` Liskov contract + idempotent conservation under packet drop/dup/reorder/partition via `std.testing.sim` |
| **Industrial Protocol Model Checking** | [`../protocols/effect_budget_protocol.taut`](../protocols/effect_budget_protocol.taut) | 1,846/1,846 states 1:1 with TLC 2.19, 7 invariants + Tarjan-SCC `WF`/`SF` liveness + erased `ghost` |
| **Deadlock-Free Lock Lattice** | [`../protocols/bad_lock_order.taut`](../protocols/bad_lock_order.taut) | Pure-Taut `@comptime.check` `@lock.lattice` catching lock-order inversion (`E0953`) at compile time |
| **Zero-Downtime Schema Evolution** | [`../evolution/order_v2.taut`](../evolution/order_v2.taut) | SMT-proved bidirectional `@evolve.migration` lens + Expand/Contract SQL (`taut evolve check`) |
| **Taut vs Go Low-RSS & C10K+ Benchmarks** | [`../../benchmarks/concurrency/`](../../benchmarks/concurrency/README.md) | 4.6× lower Idle RSS, 43.9× lower C10K Peak RSS (`6.3 MB` vs `277 MB`), 4.1× lower C10K P99, 31.5× lower live-heap GC max spike, 2.02× faster C50K tasks |
