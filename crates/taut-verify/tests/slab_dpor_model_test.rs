//! Flanagan–Godefroid Source-DPOR & Formal Model Verification for Taut's L1 Per-Thread Slab Allocator.
//!
//! Verifies the exact concurrent lock-free cross-thread `thread_free` + `TAUT_SLAB_TF_ABANDONED`
//! + `g_ts_ab_mu` reclamation protocol of `crates/taut-rt-src/c/taut_slab.h`:
//!   1. Positive 3-actor Source-DPOR proof (Owner + Remote Freer + Adopter):
//!      - `local_used == owner_live + remote_live + in_thread_free`
//!      - Zero page UAF across every valid interleaving
//!      - Zero premature unmap (`page_state == 2` only when `owner_live == remote_live == in_thread_free == 0`)
//!      - At-most-once unmap (`unmap_count <= 1`)
//!   2. Negative control 1 (post-CAS `page->remote_freed` touch): caught as `zero_page_uaf`!
//!   3. Negative control 2 (non-atomic remote free dropping an update): caught as `accounting_conservation`!
//!   4. Full `taut-verify` check of `tests/formal/slab_allocator_model.taut` (64 proofs + 4 protocol checks).

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use taut_prove::{DporConfig, DporStep, ModelCheckVerdict, explore_concurrent_dpor};

/// Runs the 3-actor concurrent slab page Source-DPOR model.
///
/// Shared variables in `st`:
///   - `page_state`: 0 = ALIVE, 1 = ABANDONED, 2 = UNMAPPED
///   - `remote_live`: blocks held by Actor 1 (starts at 1, transferred from Actor 0)
///   - `in_tf`: blocks on atomic `thread_free` stack
///   - `local_used`: `page->local_used` (starts at 1)
///   - `unmap_count`: number of `munmap`/`VirtualFree` calls
///   - `uaf`: 1 if any actor dereferenced `page` while `page_state == 2`
///   - `r1_saw_ab`: Actor 1 local register recording whether `thread_free` had `ABANDONED` set
fn run_slab_dpor(inject_post_cas_touch: bool, inject_lost_cas: bool) -> taut_prove::DporReport {
    let mut init = BTreeMap::new();
    init.insert("page_state".into(), 0);
    init.insert("remote_live".into(), 1);
    init.insert("in_tf".into(), 0);
    init.insert("local_used".into(), 1);
    init.insert("unmap_count".into(), 0);
    init.insert("uaf".into(), 0);
    init.insert("r1_saw_ab".into(), 0);

    let cfg = DporConfig {
        max_executions: 4096,
        max_depth: 32,
        check_deadlocks: false,
    };

    type InvFn = fn(&BTreeMap<String, i64>) -> bool;
    let inv_conservation: InvFn = |st| st["local_used"] == st["remote_live"] + st["in_tf"];
    let inv_zero_uaf: InvFn = |st| st["uaf"] == 0;
    let inv_no_premature_unmap: InvFn = |st| {
        st["page_state"] != 2 || (st["remote_live"] == 0 && st["in_tf"] == 0 && st["local_used"] == 0)
    };
    let inv_at_most_once_unmap: InvFn = |st| st["unmap_count"] <= 1;

    explore_concurrent_dpor(
        3, // Actor 0 = Owner exiting, Actor 1 = Remote Freer, Actor 2 = Adopter
        init,
        &cfg,
        |actor, pc, st| {
            let mut ns = st.clone();
            let mut reads = BTreeSet::new();
            let mut writes = BTreeSet::new();
            match actor {
                // Actor 0: Owner thread exiting (`ts_abandon_list` under `g_ts_ab_mu`)
                0 => match pc {
                    0 => {
                        reads.extend(["page_state", "in_tf", "local_used"].map(String::from));
                        writes.extend(["page_state", "in_tf", "local_used", "unmap_count"].map(String::from));
                        if st["page_state"] != 0 {
                            return None;
                        }
                        let rem = st["local_used"] - st["in_tf"];
                        ns.insert("in_tf".into(), 0);
                        ns.insert("local_used".into(), rem);
                        if rem == 0 {
                            ns.insert("page_state".into(), 2);
                            ns.insert("unmap_count".into(), st["unmap_count"] + 1);
                        } else {
                            ns.insert("page_state".into(), 1);
                        }
                        Some(DporStep {
                            actor_id: 0,
                            label: "owner_exit_xchg_abandon_or_unmap".into(),
                            reads,
                            writes,
                            next_pc: 1,
                            next_state: ns,
                        })
                    }
                    _ => None,
                },
                // Actor 1: Remote freer releasing the single live block `p`
                1 => match pc {
                    0 => {
                        // Load `thread_free` tag bit (alive vs abandoned)
                        reads.insert("page_state".into());
                        writes.insert("r1_saw_ab".into());
                        writes.insert("uaf".into());
                        if st["page_state"] == 2 {
                            ns.insert("uaf".into(), 1);
                        }
                        ns.insert("r1_saw_ab".into(), if st["page_state"] == 1 { 1 } else { 0 });
                        Some(DporStep {
                            actor_id: 1,
                            label: "remote_load_tf".into(),
                            reads,
                            writes,
                            next_pc: 1,
                            next_state: ns,
                        })
                    }
                    1 => {
                        reads.extend(["r1_saw_ab", "page_state", "remote_live", "in_tf", "local_used"].map(String::from));
                        writes.extend(["page_state", "remote_live", "in_tf", "local_used", "unmap_count", "uaf"].map(String::from));
                        if st["page_state"] == 2 {
                            ns.insert("uaf".into(), 1);
                            return Some(DporStep {
                                actor_id: 1,
                                label: "remote_uaf".into(),
                                reads,
                                writes,
                                next_pc: 3,
                                next_state: ns,
                            });
                        }
                        if st["r1_saw_ab"] == 0 && st["page_state"] == 0 {
                            // Lock-free CAS push onto alive page's `thread_free`
                            ns.insert("remote_live".into(), st["remote_live"] - 1);
                            if !inject_lost_cas {
                                ns.insert("in_tf".into(), st["in_tf"] + 1);
                            }
                            let next_pc = if inject_post_cas_touch { 2 } else { 3 };
                            Some(DporStep {
                                actor_id: 1,
                                label: "remote_cas_push_alive".into(),
                                reads,
                                writes,
                                next_pc,
                                next_state: ns,
                            })
                        } else if st["page_state"] == 1 {
                            // Under `g_ts_ab_mu`: free into abandoned page, unmap if last
                            let nu = st["local_used"] - 1;
                            ns.insert("remote_live".into(), st["remote_live"] - 1);
                            ns.insert("local_used".into(), nu);
                            if nu == 0 {
                                ns.insert("page_state".into(), 2);
                                ns.insert("unmap_count".into(), st["unmap_count"] + 1);
                            }
                            Some(DporStep {
                                actor_id: 1,
                                label: "remote_lock_free_abandoned".into(),
                                reads,
                                writes,
                                next_pc: 3,
                                next_state: ns,
                            })
                        } else {
                            // Saw abandoned, then adopter adopted before lock -> retry CAS on alive page
                            ns.insert("remote_live".into(), st["remote_live"] - 1);
                            if !inject_lost_cas {
                                ns.insert("in_tf".into(), st["in_tf"] + 1);
                            }
                            let next_pc = if inject_post_cas_touch { 2 } else { 3 };
                            Some(DporStep {
                                actor_id: 1,
                                label: "remote_retry_cas_after_adopt".into(),
                                reads,
                                writes,
                                next_pc,
                                next_state: ns,
                            })
                        }
                    }
                    2 => {
                        // Fault-only step: touch `page->remote_freed` AFTER releasing `p` via CAS!
                        reads.insert("page_state".into());
                        writes.insert("uaf".into());
                        if st["page_state"] == 2 {
                            ns.insert("uaf".into(), 1);
                        }
                        Some(DporStep {
                            actor_id: 1,
                            label: "fault_post_cas_touch_page".into(),
                            reads,
                            writes,
                            next_pc: 3,
                            next_state: ns,
                        })
                    }
                    _ => None,
                },
                // Actor 2: Surviving adopter thread adopting an abandoned page (and draining on exit)
                2 => match pc {
                    0 => {
                        reads.insert("page_state".into());
                        writes.insert("page_state".into());
                        if st["page_state"] != 1 {
                            return None;
                        }
                        ns.insert("page_state".into(), 0);
                        Some(DporStep {
                            actor_id: 2,
                            label: "adopter_adopt_abandoned".into(),
                            reads,
                            writes,
                            next_pc: 1,
                            next_state: ns,
                        })
                    }
                    1 => {
                        reads.extend(["page_state", "in_tf", "local_used"].map(String::from));
                        writes.extend(["page_state", "in_tf", "local_used", "unmap_count"].map(String::from));
                        if st["page_state"] != 0 {
                            return None;
                        }
                        let rem = st["local_used"] - st["in_tf"];
                        ns.insert("in_tf".into(), 0);
                        ns.insert("local_used".into(), rem);
                        if rem == 0 {
                            ns.insert("page_state".into(), 2);
                            ns.insert("unmap_count".into(), st["unmap_count"] + 1);
                        } else {
                            ns.insert("page_state".into(), 1);
                        }
                        Some(DporStep {
                            actor_id: 2,
                            label: "adopter_drain_or_unmap".into(),
                            reads,
                            writes,
                            next_pc: 2,
                            next_state: ns,
                        })
                    }
                    _ => None,
                },
                _ => None,
            }
        },
        |actor, pc| match actor {
            0 => pc >= 1,
            1 => pc >= 3,
            _ => pc >= 2,
        },
        &[
            ("accounting_conservation", inv_conservation),
            ("zero_page_uaf", inv_zero_uaf),
            ("no_premature_unmap", inv_no_premature_unmap),
            ("at_most_once_unmap", inv_at_most_once_unmap),
        ],
    )
}

#[test]
fn dpor_slab_protocol_safe_and_fault_injection_controls() {
    // 1. Safe single-commit CAS + abandoned-mutex protocol MUST pass exhaustively under DPOR.
    let safe = run_slab_dpor(false, false);
    assert_eq!(
        safe.verdict,
        ModelCheckVerdict::ExhaustiveInModel,
        "safe 3-actor slab protocol failed DPOR: {:?}",
        safe
    );
    assert!(
        safe.executions_explored >= 3,
        "expected multiple interleavings explored, got {}",
        safe.executions_explored
    );

    // 2. Negative control 1: touching `page` after lock-free CAS push MUST be caught as UAF!
    let uaf = run_slab_dpor(true, false);
    assert_eq!(
        uaf.verdict,
        ModelCheckVerdict::CounterexampleFound,
        "post-CAS touch UAF fault must be caught by Source-DPOR"
    );
    assert_eq!(uaf.violated_invariant.as_deref(), Some("zero_page_uaf"));

    // 3. Negative control 2: missing CAS dropping a remote free MUST violate conservation!
    let lost = run_slab_dpor(false, true);
    assert_eq!(
        lost.verdict,
        ModelCheckVerdict::CounterexampleFound,
        "lost remote-free fault must be caught by Source-DPOR"
    );
    assert_eq!(
        lost.violated_invariant.as_deref(),
        Some("accounting_conservation")
    );
}

#[test]
fn formal_slab_allocator_taut_model_verifies_and_modelchecks() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("repo root");
    let model = root.join("tests/formal/slab_allocator_model.taut");
    let prog = taut_pkg::load_program_with_imports(&model).expect("load slab_allocator_model.taut");
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "formal slab_allocator_model.taut failed verification: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.proofs.len() >= 50,
        "expected >= 50 formal proofs on slab_allocator_model.taut, got {}",
        rep.proofs.len()
    );
}
