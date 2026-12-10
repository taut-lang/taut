//! Pluggable Multi-Node Raft-KV Authority Substrate (docs/07 & ADR-0001 D07).
//!
//! Provides a deterministic, quorum-replicated Raft consensus KV substrate with:
//! - Monotonic Raft terms and leader election (strict majority quorum `> N / 2`)
//! - Dual-end `(term, exec_epoch)` hard fencing preventing split-brain stale-leader writes
//! - Network partition simulation (isolating a minority old leader while majority elects a new leader)
//! - Crash recovery, log compaction via snapshots, and linearizable quorum reads/writes

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum RaftRole {
    Follower,
    Candidate,
    Leader,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RaftLogEntry {
    pub index: u64,
    pub term: u64,
    pub session_id: String,
    pub exec_epoch: i64,
    pub key: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RaftSnapshot {
    pub last_included_index: u64,
    pub last_included_term: u64,
    pub kv: BTreeMap<String, String>,
    pub session_epochs: BTreeMap<String, i64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RaftFenceError {
    NotLeader {
        node_id: usize,
        known_leader: Option<usize>,
    },
    NoQuorum {
        term: u64,
        reachable: usize,
        needed: usize,
    },
    StaleExecEpoch {
        session_id: String,
        expected: i64,
        got: i64,
    },
    StaleTerm {
        leader_term: u64,
        observed_higher_term: u64,
    },
    PersistenceFailed(String),
}

#[derive(Debug, Clone)]
pub struct RaftNode {
    pub id: usize,
    pub role: RaftRole,
    pub current_term: u64,
    pub voted_for: Option<usize>,
    pub known_leader: Option<usize>,
    pub log: Vec<RaftLogEntry>,
    pub commit_index: u64,
    pub last_applied: u64,
    pub snapshot: RaftSnapshot,
    pub kv: BTreeMap<String, String>,
    pub session_epochs: BTreeMap<String, i64>,
    pub alive: bool,
    /// Per-follower next log index to replicate (`O(1)` incremental AppendEntries).
    pub next_index: BTreeMap<usize, u64>,
    /// Per-follower highest known replicated log index.
    pub match_index: BTreeMap<usize, u64>,
}

impl RaftNode {
    pub fn new(id: usize) -> Self {
        Self {
            id,
            role: RaftRole::Follower,
            current_term: 0,
            voted_for: None,
            known_leader: None,
            log: Vec::new(),
            commit_index: 0,
            last_applied: 0,
            snapshot: RaftSnapshot {
                last_included_index: 0,
                last_included_term: 0,
                kv: BTreeMap::new(),
                session_epochs: BTreeMap::new(),
            },
            kv: BTreeMap::new(),
            session_epochs: BTreeMap::new(),
            alive: true,
            next_index: BTreeMap::new(),
            match_index: BTreeMap::new(),
        }
    }

    pub fn last_log_index(&self) -> u64 {
        self.log
            .last()
            .map(|e| e.index)
            .unwrap_or(self.snapshot.last_included_index)
    }

    pub fn last_log_term(&self) -> u64 {
        self.log
            .last()
            .map(|e| e.term)
            .unwrap_or(self.snapshot.last_included_term)
    }

    /// O(1) lookup of log term at `index` (using contiguous index math relative to `snapshot.last_included_index`).
    pub fn term_at(&self, index: u64) -> Option<u64> {
        if index == 0 {
            return Some(0);
        }
        if index == self.snapshot.last_included_index {
            return Some(self.snapshot.last_included_term);
        }
        if index < self.snapshot.last_included_index {
            return None;
        }
        let offset = (index - self.snapshot.last_included_index - 1) as usize;
        self.log.get(offset).and_then(|e| {
            if e.index == index {
                Some(e.term)
            } else {
                self.log.iter().find(|x| x.index == index).map(|x| x.term)
            }
        })
    }

    /// O(1) entry lookup by index.
    pub fn entry_at(&self, index: u64) -> Option<&RaftLogEntry> {
        if index <= self.snapshot.last_included_index {
            return None;
        }
        let offset = (index - self.snapshot.last_included_index - 1) as usize;
        self.log.get(offset).filter(|e| e.index == index)
    }

    pub fn apply_committed(&mut self) {
        let snap_idx = self.snapshot.last_included_index;
        while self.last_applied < self.commit_index {
            let next_idx = self.last_applied + 1;
            if next_idx <= snap_idx {
                self.last_applied = snap_idx;
                continue;
            }
            if let Some(entry) = self.entry_at(next_idx).cloned() {
                self.kv.insert(entry.key, entry.value);
                let cur_ep = self.session_epochs.entry(entry.session_id).or_insert(0);
                if entry.exec_epoch > *cur_ep {
                    *cur_ep = entry.exec_epoch;
                }
                self.last_applied = next_idx;
            } else {
                break;
            }
        }
    }

    /// Compacts committed log prefix into a deterministic snapshot for fast crash recovery.
    pub fn compact_snapshot(&mut self) {
        if self.last_applied <= self.snapshot.last_included_index {
            return;
        }
        let term = self
            .log
            .iter()
            .find(|e| e.index == self.last_applied)
            .map(|e| e.term)
            .unwrap_or(self.current_term);
        self.snapshot = RaftSnapshot {
            last_included_index: self.last_applied,
            last_included_term: term,
            kv: self.kv.clone(),
            session_epochs: self.session_epochs.clone(),
        };
        let cut = self.last_applied;
        self.log.retain(|e| e.index > cut);
    }
}

/// Deterministic Multi-Node Raft-KV Cluster supporting partitions, crash recovery,
/// leader election, quorum log replication, and dual-end `(term, exec_epoch)` fencing.
#[derive(Debug, Clone)]
pub struct RaftKvCluster {
    pub nodes: Vec<RaftNode>,
    /// Blocked directional links `(from, to)` modeling asymmetric/symmetric network partitions.
    pub blocked_links: BTreeSet<(usize, usize)>,
}

impl RaftKvCluster {
    pub fn new(node_count: usize) -> Self {
        assert!(node_count >= 3 && node_count % 2 == 1, "Raft cluster requires odd N >= 3");
        let nodes = (0..node_count).map(RaftNode::new).collect();
        Self {
            nodes,
            blocked_links: BTreeSet::new(),
        }
    }

    pub fn quorum(&self) -> usize {
        self.nodes.len() / 2 + 1
    }

    pub fn can_communicate(&self, a: usize, b: usize) -> bool {
        if a == b {
            return self.nodes[a].alive;
        }
        self.nodes[a].alive
            && self.nodes[b].alive
            && !self.blocked_links.contains(&(a, b))
            && !self.blocked_links.contains(&(b, a))
    }

    /// Partitions `isolated_node` from all other peers (models split-brain minority leader).
    pub fn partition_isolate(&mut self, isolated_node: usize) {
        for peer in 0..self.nodes.len() {
            if peer != isolated_node {
                self.blocked_links.insert((isolated_node, peer));
                self.blocked_links.insert((peer, isolated_node));
            }
        }
    }

    pub fn heal_partitions(&mut self) {
        self.blocked_links.clear();
    }

    pub fn crash_node(&mut self, node_id: usize) {
        self.nodes[node_id].alive = false;
        self.nodes[node_id].role = RaftRole::Follower;
    }

    pub fn restart_node(&mut self, node_id: usize) {
        let n = &mut self.nodes[node_id];
        n.alive = true;
        n.role = RaftRole::Follower;
        // Rebuild in-memory KV state strictly from durable snapshot + committed log replay.
        n.kv = n.snapshot.kv.clone();
        n.session_epochs = n.snapshot.session_epochs.clone();
        n.last_applied = n.snapshot.last_included_index;
        n.apply_committed();
    }

    /// Runs a Raft election initiated by `candidate_id`.
    /// Succeeds iff `candidate_id` reaches a strict majority with an up-to-date log.
    pub fn elect_leader(&mut self, candidate_id: usize) -> Result<u64, RaftFenceError> {
        if !self.nodes[candidate_id].alive {
            return Err(RaftFenceError::NoQuorum {
                term: self.nodes[candidate_id].current_term,
                reachable: 0,
                needed: self.quorum(),
            });
        }
        let new_term = self.nodes[candidate_id].current_term + 1;
        let cand_last_idx = self.nodes[candidate_id].last_log_index();
        let cand_last_term = self.nodes[candidate_id].last_log_term();

        self.nodes[candidate_id].current_term = new_term;
        self.nodes[candidate_id].role = RaftRole::Candidate;
        self.nodes[candidate_id].voted_for = Some(candidate_id);

        let mut votes = 1usize;
        let mut higher_term = 0u64;
        for peer in 0..self.nodes.len() {
            if peer == candidate_id || !self.can_communicate(candidate_id, peer) {
                continue;
            }
            let p = &mut self.nodes[peer];
            if p.current_term > new_term {
                higher_term = higher_term.max(p.current_term);
                continue;
            }
            if p.current_term < new_term {
                p.current_term = new_term;
                p.role = RaftRole::Follower;
                p.voted_for = None;
            }
            let log_ok = cand_last_term > p.last_log_term()
                || (cand_last_term == p.last_log_term() && cand_last_idx >= p.last_log_index());
            if log_ok && (p.voted_for.is_none() || p.voted_for == Some(candidate_id)) {
                p.voted_for = Some(candidate_id);
                votes += 1;
            }
        }

        if higher_term > new_term {
            let c = &mut self.nodes[candidate_id];
            c.current_term = higher_term;
            c.role = RaftRole::Follower;
            c.voted_for = None;
            return Err(RaftFenceError::StaleTerm {
                leader_term: new_term,
                observed_higher_term: higher_term,
            });
        }

        let needed = self.quorum();
        if votes >= needed {
            let next_idx = self.nodes[candidate_id].last_log_index() + 1;
            let n_nodes = self.nodes.len();
            self.nodes[candidate_id].role = RaftRole::Leader;
            self.nodes[candidate_id].known_leader = Some(candidate_id);
            self.nodes[candidate_id].next_index.clear();
            self.nodes[candidate_id].match_index.clear();
            for peer in 0..n_nodes {
                if peer != candidate_id {
                    self.nodes[candidate_id].next_index.insert(peer, next_idx);
                    self.nodes[candidate_id].match_index.insert(peer, 0);
                }
            }
            for peer in 0..n_nodes {
                if peer != candidate_id && self.can_communicate(candidate_id, peer) {
                    self.nodes[peer].known_leader = Some(candidate_id);
                }
            }
            Ok(new_term)
        } else {
            self.nodes[candidate_id].role = RaftRole::Follower;
            Err(RaftFenceError::NoQuorum {
                term: new_term,
                reachable: votes,
                needed,
            })
        }
    }

    /// Fenced quorum write: requires `leader_id` to be an active Raft Leader, checks
    /// `exec_epoch` monotonicity for `session_id`, and replicates to a strict majority quorum.
    /// Split-brain deposed leaders automatically fail closed (`NoQuorum` or `StaleTerm`).
    pub fn fenced_put(
        &mut self,
        leader_id: usize,
        session_id: &str,
        exec_epoch: i64,
        key: &str,
        value: &str,
    ) -> Result<u64, RaftFenceError> {
        if !self.nodes[leader_id].alive || self.nodes[leader_id].role != RaftRole::Leader {
            return Err(RaftFenceError::NotLeader {
                node_id: leader_id,
                known_leader: self.nodes[leader_id].known_leader,
            });
        }
        let term = self.nodes[leader_id].current_term;
        let cur_epoch = self.nodes[leader_id]
            .session_epochs
            .get(session_id)
            .copied()
            .unwrap_or(0);
        if exec_epoch < cur_epoch {
            return Err(RaftFenceError::StaleExecEpoch {
                session_id: session_id.to_string(),
                expected: cur_epoch,
                got: exec_epoch,
            });
        }

        let next_idx = self.nodes[leader_id].last_log_index() + 1;
        let entry = RaftLogEntry {
            index: next_idx,
            term,
            session_id: session_id.to_string(),
            exec_epoch,
            key: key.to_string(),
            value: value.to_string(),
        };

        // Check reachable peers for higher terms BEFORE committing (strict leader lease check).
        let mut acks = 1usize;
        let mut reachable_peers = Vec::new();
        for peer in 0..self.nodes.len() {
            if peer == leader_id || !self.can_communicate(leader_id, peer) {
                continue;
            }
            if self.nodes[peer].current_term > term {
                let higher = self.nodes[peer].current_term;
                self.nodes[leader_id].current_term = higher;
                self.nodes[leader_id].role = RaftRole::Follower;
                self.nodes[leader_id].voted_for = None;
                return Err(RaftFenceError::StaleTerm {
                    leader_term: term,
                    observed_higher_term: higher,
                });
            }
            reachable_peers.push(peer);
        }

        let needed = self.quorum();
        if 1 + reachable_peers.len() < needed {
            return Err(RaftFenceError::NoQuorum {
                term,
                reachable: 1 + reachable_peers.len(),
                needed,
            });
        }

        self.nodes[leader_id].log.push(entry);

        // Incremental AppendEntries with Raft log-matching & conflict truncation (O(delta), zero full-log clone!).
        for &peer in &reachable_peers {
            if self.replicate_incremental_to_follower(leader_id, peer)? {
                acks += 1;
            }
        }

        if acks < needed {
            return Err(RaftFenceError::NoQuorum {
                term,
                reachable: acks,
                needed,
            });
        }
        self.nodes[leader_id].commit_index = next_idx;
        self.nodes[leader_id].apply_committed();
        for &peer in &reachable_peers {
            let p = &mut self.nodes[peer];
            let matched = p.last_log_index();
            if matched >= next_idx {
                p.commit_index = p.commit_index.max(next_idx);
                p.apply_committed();
            }
        }
        Ok(next_idx)
    }

    /// Replicates ONLY missing entries from `leader_id` to `follower_id` using standard Raft
    /// `(prev_log_index, prev_log_term)` matching, truncating divergent uncommitted follower suffixes
    /// and falling back to InstallSnapshot ONLY when `next_index <= leader.snapshot.last_included_index`.
    fn replicate_incremental_to_follower(
        &mut self,
        leader_id: usize,
        follower_id: usize,
    ) -> Result<bool, RaftFenceError> {
        let term = self.nodes[leader_id].current_term;
        let leader_snap_idx = self.nodes[leader_id].snapshot.last_included_index;
        let leader_last_idx = self.nodes[leader_id].last_log_index();
        let mut next_idx = self.nodes[leader_id]
            .next_index
            .get(&follower_id)
            .copied()
            .unwrap_or(leader_last_idx + 1)
            .min(leader_last_idx + 1)
            .max(1);

        loop {
            if self.nodes[follower_id].current_term > term {
                let higher = self.nodes[follower_id].current_term;
                self.nodes[leader_id].current_term = higher;
                self.nodes[leader_id].role = RaftRole::Follower;
                self.nodes[leader_id].voted_for = None;
                return Err(RaftFenceError::StaleTerm {
                    leader_term: term,
                    observed_higher_term: higher,
                });
            }

            // InstallSnapshot path ONLY when follower lags behind compacted snapshot prefix.
            if next_idx <= leader_snap_idx {
                let snap = self.nodes[leader_id].snapshot.clone();
                let tail_entries = self.nodes[leader_id].log.clone();
                let leader_commit = self.nodes[leader_id].commit_index;
                let f = &mut self.nodes[follower_id];
                f.current_term = term;
                f.role = RaftRole::Follower;
                f.known_leader = Some(leader_id);
                f.snapshot = snap;
                f.log = tail_entries;
                f.kv = f.snapshot.kv.clone();
                f.session_epochs = f.snapshot.session_epochs.clone();
                f.last_applied = f.snapshot.last_included_index;
                f.commit_index = leader_commit.min(f.last_log_index());
                f.apply_committed();
                let matched = f.last_log_index();
                self.nodes[leader_id].match_index.insert(follower_id, matched);
                self.nodes[leader_id]
                    .next_index
                    .insert(follower_id, matched + 1);
                return Ok(true);
            }

            let prev_idx = next_idx - 1;
            let Some(prev_term) = self.nodes[leader_id].term_at(prev_idx) else {
                next_idx = leader_snap_idx;
                continue;
            };

            // Log-matching check on follower: does follower have `(prev_idx, prev_term)`?
            let matches_prev = self.nodes[follower_id].term_at(prev_idx) == Some(prev_term);
            if !matches_prev {
                if next_idx > 1 {
                    // Step back cleanly (jump directly to follower's last_log_index + 1 if ahead).
                    let f_last = self.nodes[follower_id].last_log_index();
                    next_idx = if f_last + 1 < next_idx {
                        (f_last + 1).max(1)
                    } else {
                        next_idx - 1
                    };
                    continue;
                }
                return Ok(false);
            }

            // Collect ONLY the incremental delta slice `[next_idx..=leader_last_idx]`.
            let start_off = (next_idx - leader_snap_idx - 1) as usize;
            let delta: Vec<RaftLogEntry> = self.nodes[leader_id]
                .log
                .get(start_off..)
                .unwrap_or(&[])
                .to_vec();
            let leader_commit = self.nodes[leader_id].commit_index;

            let f = &mut self.nodes[follower_id];
            f.current_term = term;
            f.role = RaftRole::Follower;
            f.known_leader = Some(leader_id);
            // Truncate any conflicting uncommitted suffix after `prev_idx`, then append delta.
            f.log.retain(|e| e.index <= prev_idx);
            f.log.extend(delta);
            let matched = f.last_log_index();
            f.commit_index = f.commit_index.max(leader_commit.min(matched));
            f.apply_committed();

            self.nodes[leader_id].match_index.insert(follower_id, matched);
            self.nodes[leader_id]
                .next_index
                .insert(follower_id, matched + 1);
            return Ok(true);
        }
    }

    /// Synchronizes a recovered/rejoined follower with the current leader incrementally
    /// (falling back to InstallSnapshot only when behind the leader's compacted prefix).
    pub fn sync_follower(&mut self, leader_id: usize, follower_id: usize) -> Result<(), RaftFenceError> {
        if !self.nodes[leader_id].alive || self.nodes[leader_id].role != RaftRole::Leader {
            return Err(RaftFenceError::NotLeader {
                node_id: leader_id,
                known_leader: self.nodes[leader_id].known_leader,
            });
        }
        if !self.can_communicate(leader_id, follower_id) {
            return Err(RaftFenceError::NoQuorum {
                term: self.nodes[leader_id].current_term,
                reachable: 1,
                needed: 2,
            });
        }
        self.replicate_incremental_to_follower(leader_id, follower_id)?;
        Ok(())
    }

    pub fn linearizable_get(&self, leader_id: usize, key: &str) -> Result<Option<String>, RaftFenceError> {
        if !self.nodes[leader_id].alive || self.nodes[leader_id].role != RaftRole::Leader {
            return Err(RaftFenceError::NotLeader {
                node_id: leader_id,
                known_leader: self.nodes[leader_id].known_leader,
            });
        }
        let term = self.nodes[leader_id].current_term;
        let mut reachable = 1usize;
        for peer in 0..self.nodes.len() {
            if peer != leader_id && self.can_communicate(leader_id, peer) {
                if self.nodes[peer].current_term > term {
                    return Err(RaftFenceError::StaleTerm {
                        leader_term: term,
                        observed_higher_term: self.nodes[peer].current_term,
                    });
                }
                reachable += 1;
            }
        }
        if reachable < self.quorum() {
            return Err(RaftFenceError::NoQuorum {
                term,
                reachable,
                needed: self.quorum(),
            });
        }
        Ok(self.nodes[leader_id].kv.get(key).cloned())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raft_cluster_split_brain_fencing_quorum_and_snapshot_recovery() {
        let mut cluster = RaftKvCluster::new(5);
        let term1 = cluster.elect_leader(0).expect("node 0 elected leader");
        assert_eq!(term1, 1);

        // Normal fenced write succeeds on quorum.
        cluster
            .fenced_put(0, "sess-1", 1, "turn/1", "hello")
            .expect("quorum put succeeds");
        assert_eq!(
            cluster.linearizable_get(0, "turn/1").unwrap().as_deref(),
            Some("hello")
        );

        // Stale exec_epoch write is strictly rejected even on valid leader!
        assert!(matches!(
            cluster.fenced_put(0, "sess-1", 0, "turn/1", "stale"),
            Err(RaftFenceError::StaleExecEpoch { expected: 1, got: 0, .. })
        ));

        // Partition old leader (node 0) away from majority {1,2,3,4}.
        cluster.partition_isolate(0);
        // Old leader CANNOT commit or serve linearizable reads while isolated!
        assert!(matches!(
            cluster.fenced_put(0, "sess-1", 2, "turn/2", "split-brain"),
            Err(RaftFenceError::NoQuorum { .. })
        ));
        assert!(matches!(
            cluster.linearizable_get(0, "turn/1"),
            Err(RaftFenceError::NoQuorum { .. })
        ));

        // Majority elects node 2 in term 2 and commits epoch 2.
        let term2 = cluster.elect_leader(2).expect("node 2 elected in term 2");
        assert_eq!(term2, 2);
        cluster
            .fenced_put(2, "sess-1", 2, "turn/2", "authoritative")
            .expect("new leader quorum commit");

        // Compact snapshot on leader 2 and crash node 4.
        cluster.nodes[2].compact_snapshot();
        cluster.crash_node(4);

        // Heal partition: old leader node 0 attempting a write immediately steps down (`StaleTerm`)!
        cluster.heal_partitions();
        assert!(matches!(
            cluster.fenced_put(0, "sess-1", 2, "turn/3", "zombie"),
            Err(RaftFenceError::StaleTerm {
                leader_term: 1,
                observed_higher_term: 2
            })
        ));
        assert_eq!(cluster.nodes[0].role, RaftRole::Follower);

        // Restart crashed node 4 and sync from leader 2's snapshot.
        cluster.restart_node(4);
        cluster.sync_follower(2, 4).expect("sync recovered follower");
        assert_eq!(cluster.nodes[4].kv.get("turn/1").map(String::as_str), Some("hello"));
        assert_eq!(
            cluster.nodes[4].kv.get("turn/2").map(String::as_str),
            Some("authoritative")
        );
        assert_eq!(cluster.nodes[4].session_epochs.get("sess-1"), Some(&2));
    }

    #[test]
    fn raft_incremental_append_entries_conflict_truncation_and_throughput() {
        let mut cluster = RaftKvCluster::new(5);
        let t1 = cluster.elect_leader(0).unwrap();
        assert_eq!(t1, 1);

        // Commit 5 entries across all 5 nodes.
        for i in 1..=5i64 {
            cluster
                .fenced_put(0, "s1", i, &format!("k{}", i), &format!("v{}", i))
                .unwrap();
        }

        // Isolate follower 4 and inject a conflicting uncommitted entry on follower 4 (stale term).
        cluster.partition_isolate(4);
        cluster.nodes[4].log.push(RaftLogEntry {
            index: 6,
            term: 1,
            session_id: "s1".into(),
            exec_epoch: 6,
            key: "k6".into(),
            value: "divergent-uncommitted".into(),
        });

        // Elect new leader 1 in term 2 on majority {0,1,2,3} and commit 300 entries incrementally.
        let t2 = cluster.elect_leader(1).unwrap();
        assert_eq!(t2, 2);
        for i in 6..=305i64 {
            cluster
                .fenced_put(1, "s1", i, &format!("k{}", i), &format!("v{}", i))
                .unwrap();
        }
        assert_eq!(cluster.nodes[1].commit_index, 305);

        // Heal partition & incrementally sync follower 4: conflicting entry at index 6 MUST be truncated!
        cluster.heal_partitions();
        cluster.sync_follower(1, 4).unwrap();
        assert_eq!(cluster.nodes[4].last_log_index(), 305);
        assert_eq!(cluster.nodes[4].commit_index, 305);
        assert_eq!(
            cluster.nodes[4].kv.get("k6").map(String::as_str),
            Some("v6"),
            "divergent follower entry at index 6 must be overwritten by authoritative leader term 2 entry"
        );
        assert_eq!(
            cluster.nodes[4].kv.get("k305").map(String::as_str),
            Some("v305")
        );
        assert_eq!(cluster.nodes[1].match_index.get(&4), Some(&305));
    }
}
