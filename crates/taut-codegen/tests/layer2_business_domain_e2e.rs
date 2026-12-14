//! End-to-End Business Domain Verification + 0-Byte Runtime Erasure Integration Test (Milestone F).
//!
//! Models an Order + Inventory anti-oversell fulfillment subsystem combining ALL 5 Layer-2 formal
//! primitives plus executable `@verify.model_check`:
//!   1. `assert ... by { reveal(...) }` + `@verify.opaque` fee calculation
//!   2. `GhostMap[Int, Int]` mathematical inventory ledger conservation (mapped to Z3 Array theory)
//!   3. Unbounded typed quantifier `forall ... @verify.trigger(...)`
//!   4. `ghost linear record ReservationToken` statically enforced single-consumption token
//!   5. Automatic precise `modifies` frame inference (preserving `warehouse_id` with zero frame `ensures`)
//!      + `@verify.induct` summation lemma
//!   6. Executable `@verify.model_check(deadlock_free = true)` state-machine protocol check
//!
//! Then compiles the EXACT SAME verified program to BOTH Cranelift JIT and native LLVM AOT,
//! verifying:
//!   - 0-byte runtime erasure in emitted LLVM IR (zero `ReservationToken`, `GhostMap`, `ledger`, `reveal`)
//!   - Exact runtime return values & stdout parity
//!   - Zero Perceus memory leaks (`live_objects == 0`).

use taut_codegen::JitProgram;
use taut_llvm::llvm_aot::{BuildOptions, compile_with_options, emit_llvm_ir_with_build_options};
use taut_syntax::parse;
use taut_verify::{ModelCheckVerdict, check_program, check_program_protocols};

#[test]
fn verified_order_inventory_fulfillment_e2e_jit_and_aot_zero_byte_ghost_erasure() {
    let src = r#"
import std.verify

pub record Inventory {
    warehouse_id Int
    available Int
    reserved Int
    ghost ledger GhostMap[Int, Int]
    where available >= 0 && reserved >= 0
}

@linear pub ghost record ReservationToken {
    sku Int
    qty Int
}

impl ReservationToken {
    pub fn settle_token(self) {}
}

@verify.opaque
pub pure fn shipping_fee(qty Int) Int {
    qty * 5 + 10
}

pub pure fn total_units(n Int) Int {
    if n <= 0 { 0 } else { n + total_units(n - 1) }
}

@verify.induct
pub ghost fn lemma_total_units(n Int)
    requires n >= 0
    ensures 2 * total_units(n) == n * (n + 1)
{}

pub fn reserve_stock(inout inv Inventory, sku Int, qty Int) ReservationToken
    requires qty > 0 && inv.available >= qty
    ensures inv.available == old(inv.available) - qty
    ensures inv.reserved == old(inv.reserved) + qty
    ensures inv.available + inv.reserved == old(inv.available) + old(inv.reserved)
    ensures inv.ledger.get(sku) == old(inv.ledger).get(sku) + qty
{
    mutate inv {
        inv.available = inv.available - qty
        inv.reserved = inv.reserved + qty
        ghost {
            let prev = inv.ledger.get(sku)
            inv.ledger = inv.ledger.insert(sku, prev + qty)
        }
    }
    ReservationToken { sku = sku, qty = qty }
}

pub fn settle_order(inout inv Inventory, qty Int, tok ReservationToken)
    requires qty > 0 && inv.reserved >= qty
    ensures inv.reserved == old(inv.reserved) - qty
{
    mutate inv {
        inv.reserved = inv.reserved - qty
    }
    tok.settle_token()
}

pub fn fulfill_order_flow() Int
    ensures result == 135
{
    var inv = Inventory {
        warehouse_id = 7,
        available = 100,
        reserved = 0,
        ledger = GhostMap[Int, Int].empty(),
    }
    let tok = reserve_stock(inv, 1001, 5)
    // Automatic `modifies` frame preserves `inv.warehouse_id == 7` with zero frame annotations!
    assert inv.warehouse_id == 7 && inv.available == 95 && inv.reserved == 5 by {
        assert inv.ledger.get(1001) == 5
    }
    // Scoped `assert ... by { reveal(...) }` discharges opaque `shipping_fee(5) == 35`!
    assert shipping_fee(5) == 35 by {
        reveal(shipping_fee)
    }
    settle_order(inv, 5, tok)
    // Unbounded typed quantifier sanity check in ghost proof scope
    ghost {
        assert forall x Int @verify.trigger(total_units(x)) { x >= 0 || x < 0 }
        lemma_total_units(5)
    }
    inv.available + shipping_fee(5) + inv.warehouse_id - 2
}

// Executable StateMachine protocol for anti-oversell + deadlock freedom
pub record OrderFsm {
    stock Int
    reserved Int
    settled Int
}

pub enum OrderEv {
    Reserve
    Settle
    Cancel
    Restock
}

pub pure fn order_init() OrderFsm {
    OrderFsm { stock = 2, reserved = 0, settled = 0 }
}

pub pure fn order_events() List[OrderEv] {
    [OrderEv.Reserve, OrderEv.Settle, OrderEv.Cancel, OrderEv.Restock]
}

pub pure fn order_step(s OrderFsm, ev OrderEv) Result[OrderFsm, Text] {
    match ev {
        Reserve => {
            if s.stock > 0 {
                Ok(OrderFsm { stock = s.stock - 1, reserved = s.reserved + 1, settled = s.settled })
            } else {
                Err("out_of_stock")
            }
        }
        Settle => {
            if s.reserved > 0 && s.settled < 3 {
                Ok(OrderFsm { stock = s.stock, reserved = s.reserved - 1, settled = s.settled + 1 })
            } else {
                Err("nothing_reserved")
            }
        }
        Cancel => {
            if s.reserved > 0 {
                Ok(OrderFsm { stock = s.stock + 1, reserved = s.reserved - 1, settled = s.settled })
            } else {
                Err("nothing_to_cancel")
            }
        }
        Restock => {
            if s.stock + s.reserved < 2 {
                Ok(OrderFsm { stock = s.stock + 1, reserved = s.reserved, settled = s.settled })
            } else {
                Err("warehouse_full")
            }
        }
    }
}

pub pure fn inv_no_oversell(s OrderFsm) Bool {
    s.stock >= 0 && s.reserved >= 0 && s.stock + s.reserved <= 2
}

@verify.model_check(
    name = "order_anti_oversell_deadlock_free",
    init = order_init,
    events = order_events,
    step = order_step,
    invariants = [inv_no_oversell],
    deadlock_free = true
)
pub fn main() {
    print(fulfill_order_flow())
}
"#;

    let prog = parse(src).expect("parse E2E business domain program");

    // 1. Full formal verification (L0 + L1 Z3 + ghost non-interference + linear tokens + modifies + induct)
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "E2E order/inventory verification failed: {:?}",
        rep.diagnostics
    );
    let hir = rep.verified_hir().expect("verified_hir must be Some");
    assert!(
        hir.ghost_plan
            .as_ref()
            .is_some_and(|gp| gp.ghost_records.contains("ReservationToken")),
        "GhostErasurePlan must record `ReservationToken` as 0-byte erased ghost record"
    );

    // 2. Executable model checker (anti-oversell + deadlock_free)
    let mc = check_program_protocols(&prog);
    assert!(mc.ok, "model checking failed: {:?}", mc.cases);
    let case = mc
        .cases
        .iter()
        .find(|c| c.case_name == "order_anti_oversell_deadlock_free")
        .expect("missing model check case");
    assert_eq!(case.verdict, ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(case.deadlock_states, 0);
    assert!(case.states_explored > 1 && case.transitions_explored > 1);

    // 3. Emit LLVM IR and assert TRUE 0-byte ghost erasure!
    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&rep.mir);
    let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit LLVM IR");
    assert!(
        !ir.contains("ReservationToken") && !ir.contains("GhostMap") && !ir.contains("lemma_total_units"),
        "ghost linear records, GhostMap views, and ghost lemmas MUST be 0-byte erased from LLVM IR!"
    );

    // 4. Execute via Cranelift JIT (0 Perceus leaks)
    taut_rt::perceus::reset_stats();
    let jit = JitProgram::compile_with_hir(&prog, Some(&rep.mir.infallible_casts), Some(hir))
        .expect("JIT compile");
    let jit_val = jit.call_0("fulfill_order_flow").expect("JIT exec");
    assert_eq!(jit_val, 135, "JIT result mismatch");
    assert_eq!(
        taut_rt::perceus::snapshot_stats().live_objects,
        0,
        "JIT execution must have 0 Perceus leaks"
    );

    // 5. Compile & execute native LLVM AOT binary
    let tmp_bin = std::env::temp_dir().join(format!(
        "taut_e2e_order_inventory_{}",
        std::process::id()
    ));
    let _ = compile_with_options(&prog, &tmp_bin, &opts).expect("LLVM AOT compile");
    let out = std::process::Command::new(&tmp_bin)
        .output()
        .expect("run native LLVM binary");
    let _ = std::fs::remove_file(&tmp_bin);
    assert!(
        out.status.success(),
        "LLVM AOT binary failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.lines().any(|l| l.trim() == "135"),
        "expected native AOT stdout to contain `135`, got:\n{}",
        stdout
    );
}
