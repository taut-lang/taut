//! Unified backend-agnostic Ownership & POD Optimization Plan.
//!
//! Combines `taut-mir` SSA/CFG liveness (Last-Use Move `NodeId`s), verifier escape analysis
//! (non-escaping & stack-promotable locals), and [`LayoutTable`] POD classification into a
//! single immutable plan consumed by Cranelift JIT and LLVM AOT/WASM backends without coupling
//! `taut-lower` to `taut-verify`.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::NodeId;

use crate::layout::LayoutTable;

#[derive(Debug, Clone, Default)]
pub struct OwnershipPlan {
    /// Per-function `NodeId`s of owned RC local reads proved to be Last-Use Moves.
    pub last_use_move_nodes: BTreeMap<String, BTreeSet<NodeId>>,
    /// Per-function locals proved non-escaping (eliminates COW uniqueness checks).
    pub non_escaping_vars: BTreeMap<String, BTreeSet<String>>,
    /// Per-function immutable scalar-only locals eligible for zero-malloc stack `alloca` promotion.
    pub stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    /// Record names classified as scalar-only POD values (no RC fields, no `Drop`, no C layout).
    pub pod_records: BTreeSet<String>,
    /// Record names classified as small POD values (`1..=8` scalar fields) eligible for flat/sret lowering.
    pub small_pod_records: BTreeSet<String>,
}

impl OwnershipPlan {
    /// Builds a unified ownership plan from pre-extracted analysis maps and [`LayoutTable`].
    pub fn from_parts(
        non_escaping_vars: BTreeMap<String, BTreeSet<String>>,
        stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
        last_use_move_nodes: BTreeMap<String, BTreeSet<NodeId>>,
        layouts: &LayoutTable,
    ) -> Self {
        let mut pod_records = BTreeSet::new();
        let mut small_pod_records = BTreeSet::new();
        for (name, rec) in &layouts.records {
            if rec.is_pod() {
                pod_records.insert(name.clone());
            }
            if rec.is_small_pod() {
                small_pod_records.insert(name.clone());
            }
        }
        Self {
            last_use_move_nodes,
            non_escaping_vars,
            stack_promotable_vars,
            pod_records,
            small_pod_records,
        }
    }

    #[inline]
    pub fn is_last_use_move(&self, fn_name: &str, node_id: NodeId) -> bool {
        if !node_id.is_valid() {
            return false;
        }
        self.last_use_move_nodes
            .get(fn_name)
            .is_some_and(|s| s.contains(&node_id))
    }

    #[inline]
    pub fn is_non_escaping(&self, fn_name: &str, var_name: &str) -> bool {
        self.non_escaping_vars
            .get(fn_name)
            .is_some_and(|s| s.contains(var_name))
    }

    #[inline]
    pub fn is_stack_promotable(&self, fn_name: &str, var_name: &str) -> bool {
        self.stack_promotable_vars
            .get(fn_name)
            .is_some_and(|s| s.contains(var_name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_interfaces::prepare_program_for_codegen;
    use taut_mir::{collect_last_use_move_nodes, lower_program_to_ssa_mir};
    use taut_syntax::parse;

    #[test]
    fn ownership_plan_unifies_pod_and_node_id_last_use_moves() {
        let src = r#"
pub record Point { x Int, y Int }
pub record Named { label Text, value Int }

pub fn sum_point(a Int, b Int) Int {
    let p = Point { x = a, y = b }
    p.x + p.y
}

pub fn forward_label(s Text) Int {
    let t = s
    len(t)
}
"#;
        let prog = parse(src).unwrap();
        let ssa = lower_program_to_ssa_mir(&prog, &taut_mir::MirProofHints::default());
        let prep = prepare_program_for_codegen(&prog).unwrap();
        let layouts = LayoutTable::compute(&prep);
        let mut stack_promotable = BTreeMap::new();
        stack_promotable.insert("sum_point".to_string(), BTreeSet::from(["p".to_string()]));
        let plan = OwnershipPlan::from_parts(
            BTreeMap::new(),
            stack_promotable,
            collect_last_use_move_nodes(&ssa),
            &layouts,
        );

        assert!(plan.pod_records.contains("Point"));
        assert!(plan.small_pod_records.contains("Point"));
        assert!(!plan.pod_records.contains("Named"));
        assert!(plan.is_stack_promotable("sum_point", "p"));
        assert!(!plan.is_last_use_move("forward_label", NodeId::DUMMY));
        let fwd_moves = plan.last_use_move_nodes.get("forward_label").unwrap();
        assert!(!fwd_moves.is_empty());
        for &nid in fwd_moves {
            assert!(plan.is_last_use_move("forward_label", nid));
        }
    }
}
