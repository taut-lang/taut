use super::*;

// ============================================================================
// Milestone M4: Compositional Distributed Assume-Guarantee & Mixed-Version DPOR
// ============================================================================
// Enables independent-repository distributed systems to verify protocol composition
// under realistic network faults (drop, duplicate, reorder) and catch rolling-upgrade
// mixed-version bugs (`RoleA(v2) || RoleB(v1)` and `RoleA(v1) || RoleB(v2)`) before deploy.

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NetworkFaultModel {
    pub allow_drop: bool,
    pub allow_duplicate: bool,
    pub allow_reorder: bool,
    /// Maximum number of injected faults per execution (keeps DPOR exploration bounded).
    pub max_faults: usize,
}

impl Default for NetworkFaultModel {
    fn default() -> Self {
        Self {
            allow_drop: true,
            allow_duplicate: true,
            allow_reorder: true,
            max_faults: 2,
        }
    }
}

/// A single role transition inside a compositional distributed protocol model.
/// Channels are represented cleanly as integer keys (`msg:<channel>` = pending message count/seq)
/// in the shared state map so our Source-DPOR independence relation automatically prunes
/// commuting non-conflicting role steps while exploring every racing delivery/fault order.
pub struct DistributedRoleSpec<'a> {
    pub role_name: String,
    pub version: String,
    pub step_fn: &'a dyn Fn(usize, &BTreeMap<String, i64>) -> Option<DporStep>,
    pub done_fn: &'a dyn Fn(usize) -> bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MixedVersionReport {
    /// `(combination_label, dpor_report)` across homogeneous and mixed-version pairs.
    pub matrix: Vec<(String, DporReport)>,
    pub all_safe: bool,
    /// `(combination_label, violated_invariant, counterexample_trace)` for first failure if any.
    pub first_failure: Option<(String, String, Vec<String>)>,
}

/// Composes `roles` with an optional adversarial network-fault actor (`drop` / `duplicate` on
/// named `fault_channels`) and explores all non-equivalent interleavings using Source-DPOR.
pub fn verify_distributed_composition<FInv>(
    roles: &[DistributedRoleSpec<'_>],
    fault_channels: &[&str],
    faults: &NetworkFaultModel,
    initial_state: BTreeMap<String, i64>,
    config: &DporConfig,
    invariants: &[(&str, FInv)],
) -> DporReport
where
    FInv: Fn(&BTreeMap<String, i64>) -> bool,
{
    let mut init = initial_state;
    init.entry("__faults_used".into()).or_insert(0);

    // One optional fault-injection actor per (channel, fault_kind) so DPOR explores
    // clean delivery, dropped delivery, and duplicated delivery in every conflict order.
    let mut fault_actors: Vec<(&str, &'static str)> = Vec::new();
    if faults.max_faults > 0 {
        for &ch in fault_channels {
            if faults.allow_duplicate {
                fault_actors.push((ch, "dup"));
            }
            if faults.allow_drop {
                fault_actors.push((ch, "drop"));
            }
        }
    }
    let n_roles = roles.len();
    let total_actors = n_roles + fault_actors.len();
    let max_faults = faults.max_faults as i64;

    explore_concurrent_dpor(
        total_actors,
        init,
        config,
        |actor, pc, st| {
            if actor < n_roles {
                let mut step = (roles[actor].step_fn)(pc, st)?;
                step.actor_id = actor;
                step.label = format!(
                    "{}[{}]:{}",
                    roles[actor].role_name, roles[actor].version, step.label
                );
                Some(step)
            } else {
                let (ch, kind) = fault_actors[actor - n_roles];
                if pc >= 1 {
                    return None;
                }
                let used = *st.get("__faults_used").unwrap_or(&0);
                let pending = *st.get(ch).unwrap_or(&0);
                if used >= max_faults || pending <= 0 {
                    return None;
                }
                let mut ns = st.clone();
                let mut rw = BTreeSet::new();
                rw.insert(ch.to_string());
                rw.insert("__faults_used".to_string());
                ns.insert("__faults_used".into(), used + 1);
                if kind == "dup" {
                    ns.insert(ch.to_string(), pending + 1);
                } else {
                    ns.insert(ch.to_string(), pending - 1);
                }
                Some(DporStep {
                    actor_id: actor,
                    label: format!("net_{}({})", kind, ch),
                    reads: rw.clone(),
                    writes: rw,
                    next_pc: pc + 1,
                    next_state: ns,
                })
            }
        },
        |actor, pc| {
            if actor < n_roles {
                (roles[actor].done_fn)(pc)
            } else {
                // Fault actors are optional adversaries and never cause deadlock when idle.
                true
            }
        },
        invariants,
    )
}

/// Automatically verifies a 2-role distributed protocol across ALL 4 rolling-upgrade deployment
/// combinations: `(A_v1, B_v1)`, `(A_v2, B_v2)`, `(A_v2, B_v1)`, and `(A_v1, B_v2)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_mixed_version_upgrade<FInv>(
    role_a_v1: DistributedRoleSpec<'_>,
    role_b_v1: DistributedRoleSpec<'_>,
    role_a_v2: DistributedRoleSpec<'_>,
    role_b_v2: DistributedRoleSpec<'_>,
    fault_channels: &[&str],
    faults: &NetworkFaultModel,
    initial_state: BTreeMap<String, i64>,
    config: &DporConfig,
    invariants: &[(&str, FInv)],
) -> MixedVersionReport
where
    FInv: Fn(&BTreeMap<String, i64>) -> bool,
{
    let combos: [(&str, &DistributedRoleSpec<'_>, &DistributedRoleSpec<'_>); 4] = [
        ("v1||v1", &role_a_v1, &role_b_v1),
        ("v2||v2", &role_a_v2, &role_b_v2),
        ("A(v2)||B(v1)", &role_a_v2, &role_b_v1),
        ("A(v1)||B(v2)", &role_a_v1, &role_b_v2),
    ];
    let mut matrix = Vec::with_capacity(4);
    let mut all_safe = true;
    let mut first_failure = None;

    for (label, ra, rb) in combos {
        let pair = [
            DistributedRoleSpec {
                role_name: ra.role_name.clone(),
                version: ra.version.clone(),
                step_fn: ra.step_fn,
                done_fn: ra.done_fn,
            },
            DistributedRoleSpec {
                role_name: rb.role_name.clone(),
                version: rb.version.clone(),
                step_fn: rb.step_fn,
                done_fn: rb.done_fn,
            },
        ];
        let rep = verify_distributed_composition(
            &pair,
            fault_channels,
            faults,
            initial_state.clone(),
            config,
            invariants,
        );
        if rep.verdict != ModelCheckVerdict::ExhaustiveInModel {
            all_safe = false;
            if first_failure.is_none() {
                first_failure = Some((
                    label.to_string(),
                    rep.violated_invariant
                        .clone()
                        .unwrap_or_else(|| format!("{:?}", rep.verdict)),
                    rep.counterexample_trace.clone(),
                ));
            }
        }
        matrix.push((label.to_string(), rep));
    }

    MixedVersionReport {
        matrix,
        all_safe,
        first_failure,
    }
}

#[cfg(test)]
mod distributed_dpor_tests {
    use super::*;

    #[test]
    fn mixed_version_dpor_proves_idempotent_saga_and_catches_rolling_upgrade_bug() {
        let mut init = BTreeMap::new();
        init.insert("avail".into(), 10);
        init.insert("reserved".into(), 0);
        init.insert("total".into(), 10);
        init.insert("cmd_reserve".into(), 0);
        init.insert("seen_req1".into(), 0);

        let invs: [(&str, fn(&BTreeMap<String, i64>) -> bool); 2] = [
            ("stock_conservation", |st| {
                st["avail"] >= 0 && st["reserved"] >= 0 && st["avail"] + st["reserved"] == st["total"]
            }),
            ("no_double_reserve", |st| st["reserved"] <= 3),
        ];

        // Order v1 sends 1 reserve command (qty=3).
        let order_v1_step = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc != 0 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] + 1);
            let mut rw = BTreeSet::new();
            rw.insert("cmd_reserve".into());
            Some(DporStep {
                actor_id: 0,
                label: "send_reserve(qty=3)".into(),
                reads: rw.clone(),
                writes: rw,
                next_pc: 1,
                next_state: ns,
            })
        };

        // Order v2 adds an explicit client retry (at-least-once delivery: sends 2 copies of req1!).
        let order_v2_step = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc >= 2 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] + 1);
            let mut rw = BTreeSet::new();
            rw.insert("cmd_reserve".into());
            Some(DporStep {
                actor_id: 0,
                label: format!("send_reserve_attempt_{}", pc + 1),
                reads: rw.clone(),
                writes: rw,
                next_pc: pc + 1,
                next_state: ns,
            })
        };

        // Inventory v1 (NON-idempotent!): safe under v1 (1 message, no dup), FAILS when Order v2 retries!
        let inv_v1_non_idempotent = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc >= 2 || st["cmd_reserve"] <= 0 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] - 1);
            ns.insert("avail".into(), st["avail"] - 3);
            ns.insert("reserved".into(), st["reserved"] + 3);
            let mut rw = BTreeSet::new();
            for k in ["cmd_reserve", "avail", "reserved"] {
                rw.insert(k.into());
            }
            Some(DporStep {
                actor_id: 1,
                label: "apply_reserve_non_idempotent".into(),
                reads: rw.clone(),
                writes: rw,
                next_pc: pc + 1,
                next_state: ns,
            })
        };

        // Inventory v2 (IDEMPOTENT via `seen_req1` key!): safe under BOTH retries AND network duplicates!
        let inv_v2_idempotent = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc >= 3 || st["cmd_reserve"] <= 0 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] - 1);
            if st["seen_req1"] == 0 {
                ns.insert("seen_req1".into(), 1);
                ns.insert("avail".into(), st["avail"] - 3);
                ns.insert("reserved".into(), st["reserved"] + 3);
            }
            let mut rw = BTreeSet::new();
            for k in ["cmd_reserve", "seen_req1", "avail", "reserved"] {
                rw.insert(k.into());
            }
            Some(DporStep {
                actor_id: 1,
                label: "apply_reserve_idempotent".into(),
                reads: rw.clone(),
                writes: rw,
                next_pc: pc + 1,
                next_state: ns,
            })
        };

        // 1. Mixed-version rolling upgrade check with no extra net faults:
        //    `v1||v1` PASSES, `v2||v2` PASSES, `A(v1)||B(v2)` PASSES —
        //    YET `A(v2)||B(v1)` (upgraded Order retries against old Inventory!) FAILS `no_double_reserve`!
        let no_net_faults = NetworkFaultModel {
            allow_drop: false,
            allow_duplicate: false,
            allow_reorder: false,
            max_faults: 0,
        };
        let cfg = DporConfig {
            check_deadlocks: false,
            ..DporConfig::default()
        };
        let mixed = verify_mixed_version_upgrade(
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v1".into(),
                step_fn: &order_v1_step,
                done_fn: &|pc| pc >= 1,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v1".into(),
                step_fn: &inv_v1_non_idempotent,
                done_fn: &|_| true,
            },
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v2".into(),
                step_fn: &order_v2_step,
                done_fn: &|pc| pc >= 2,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v2".into(),
                step_fn: &inv_v2_idempotent,
                done_fn: &|_| true,
            },
            &["cmd_reserve"],
            &no_net_faults,
            init.clone(),
            &cfg,
            &invs,
        );
        assert_eq!(mixed.matrix[0].1.verdict, ModelCheckVerdict::ExhaustiveInModel, "v1||v1 safe");
        assert_eq!(mixed.matrix[1].1.verdict, ModelCheckVerdict::ExhaustiveInModel, "v2||v2 safe");
        assert!(!mixed.all_safe, "rolling upgrade A(v2)||B(v1) MUST catch double-reserve bug");
        let (combo, viol, trace) = mixed.first_failure.expect("expected mixed-version counterexample");
        assert_eq!(combo, "A(v2)||B(v1)");
        assert_eq!(viol, "no_double_reserve");
        assert!(!trace.is_empty());

        // 2. Upgrading Inventory FIRST (both v1 and v2 Inventory idempotent) under FULL adversarial
        //    network fault model (drop + duplicate, max_faults=2): ALL 4 combinations PROVED SAFE!
        let full_faults = NetworkFaultModel::default();
        let safe_upgrade = verify_mixed_version_upgrade(
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v1".into(),
                step_fn: &order_v1_step,
                done_fn: &|pc| pc >= 1,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v1_idemp".into(),
                step_fn: &inv_v2_idempotent,
                done_fn: &|_| true,
            },
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v2".into(),
                step_fn: &order_v2_step,
                done_fn: &|pc| pc >= 2,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v2_idemp".into(),
                step_fn: &inv_v2_idempotent,
                done_fn: &|_| true,
            },
            &["cmd_reserve"],
            &full_faults,
            init,
            &cfg,
            &invs,
        );
        assert!(
            safe_upgrade.all_safe,
            "idempotent upgrade under drop+duplicate network faults must prove all 4 combinations safe: {:?}",
            safe_upgrade.first_failure
        );
    }
}

