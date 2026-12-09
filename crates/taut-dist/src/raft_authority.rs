//! Pluggable Quorum-Replicated Raft Authority (`RaftAuthority`).
//!
//! Bridges `raft_substrate::RaftKvCluster` directly to the Authority state machine
//! (`send_message`, `claim_slice`, `interrupt`, `commit_turn_fenced`, linearizable reads)
//! so every `(term, exec_epoch, branch_id)` transition is gated by a strict Raft majority
//! quorum and survives minority split-brain partitions, leader failover, and node crashes.

use crate::authority::ExecSlice;
use crate::raft_substrate::{RaftFenceError, RaftKvCluster};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplicatedSessionState {
    pub session_id: String,
    pub conv_gen: i64,
    pub active_branch: i64,
    pub exec_epoch: i64,
    pub phase: String, // "idle" | "runnable" | "executing"
    pub active_run_id: Option<String>,
    pub active_worker: Option<String>,
    pub last_prompt: String,
    pub committed_turns: Vec<(i64, String, String)>, // (branch_id, run_id, assistant_text)
}

impl ReplicatedSessionState {
    fn new(session_id: &str) -> Self {
        Self {
            session_id: session_id.to_string(),
            conv_gen: 1,
            active_branch: 1,
            exec_epoch: 0,
            phase: "idle".to_string(),
            active_run_id: None,
            active_worker: None,
            last_prompt: String::new(),
            committed_turns: Vec::new(),
        }
    }
}

/// Quorum-replicated Authority backed by `RaftKvCluster`:
/// every mutation commits through Raft majority replication with dual `(term, exec_epoch)` fencing.
#[derive(Debug, Clone)]
pub struct RaftAuthority {
    pub cluster: RaftKvCluster,
}

impl RaftAuthority {
    pub fn new(node_count: usize) -> Self {
        Self {
            cluster: RaftKvCluster::new(node_count),
        }
    }

    pub fn elect_leader(&mut self, candidate_id: usize) -> Result<u64, RaftFenceError> {
        self.cluster.elect_leader(candidate_id)
    }

    fn session_key(session_id: &str) -> String {
        format!("session/{}", session_id)
    }

    pub fn read_linearizable_session(
        &self,
        leader_id: usize,
        session_id: &str,
    ) -> Result<ReplicatedSessionState, RaftFenceError> {
        let key = Self::session_key(session_id);
        match self.cluster.linearizable_get(leader_id, &key)? {
            Some(json) => Ok(serde_json::from_str(&json)
                .unwrap_or_else(|_| ReplicatedSessionState::new(session_id))),
            None => Ok(ReplicatedSessionState::new(session_id)),
        }
    }

    pub fn send_message(
        &mut self,
        leader_id: usize,
        session_id: &str,
        client_msg_id: &str,
        text: &str,
    ) -> Result<(String, u64), RaftFenceError> {
        let mut st = self.read_linearizable_session(leader_id, session_id)?;
        let run_id = format!("run_{}", client_msg_id);
        st.phase = "runnable".to_string();
        st.active_run_id = Some(run_id.clone());
        st.last_prompt = text.to_string();
        let val = serde_json::to_string(&st).unwrap();
        let log_idx = self.cluster.fenced_put(
            leader_id,
            session_id,
            st.exec_epoch,
            &Self::session_key(session_id),
            &val,
        )?;
        Ok((run_id, log_idx))
    }

    pub fn claim_slice(
        &mut self,
        leader_id: usize,
        session_id: &str,
        worker_id: &str,
        force_takeover: bool,
    ) -> Result<Option<ExecSlice>, RaftFenceError> {
        let mut st = self.read_linearizable_session(leader_id, session_id)?;
        if st.phase != "runnable" && !(force_takeover && st.phase == "executing") {
            return Ok(None);
        }
        st.exec_epoch += 1;
        st.phase = "executing".to_string();
        st.active_worker = Some(worker_id.to_string());
        let run_id = st
            .active_run_id
            .clone()
            .unwrap_or_else(|| format!("run_e{}", st.exec_epoch));
        let stream_id = format!("stream_{}_b{}_e{}", run_id, st.active_branch, st.exec_epoch);
        let val = serde_json::to_string(&st).unwrap();
        self.cluster.fenced_put(
            leader_id,
            session_id,
            st.exec_epoch,
            &Self::session_key(session_id),
            &val,
        )?;
        Ok(Some(ExecSlice {
            session_id: session_id.to_string(),
            worker_id: worker_id.to_string(),
            conv_gen: st.conv_gen,
            branch_id: st.active_branch,
            run_id,
            stream_id,
            exec_epoch: st.exec_epoch,
            prompt: st.last_prompt,
        }))
    }

    pub fn interrupt(
        &mut self,
        leader_id: usize,
        session_id: &str,
        cmd_id: &str,
        new_msg: &str,
    ) -> Result<(i64, i64), RaftFenceError> {
        let mut st = self.read_linearizable_session(leader_id, session_id)?;
        st.active_branch += 1;
        st.exec_epoch += 1;
        st.phase = "runnable".to_string();
        st.active_run_id = Some(format!("run_int_{}", cmd_id));
        st.active_worker = None;
        st.last_prompt = new_msg.to_string();
        let new_branch = st.active_branch;
        let new_epoch = st.exec_epoch;
        let val = serde_json::to_string(&st).unwrap();
        self.cluster.fenced_put(
            leader_id,
            session_id,
            new_epoch,
            &Self::session_key(session_id),
            &val,
        )?;
        Ok((new_branch, new_epoch))
    }

    pub fn commit_turn_fenced(
        &mut self,
        leader_id: usize,
        slice: &ExecSlice,
        assistant_text: &str,
    ) -> Result<u64, RaftFenceError> {
        let mut st = self.read_linearizable_session(leader_id, &slice.session_id)?;
        if st.exec_epoch != slice.exec_epoch || st.active_branch != slice.branch_id {
            return Err(RaftFenceError::StaleExecEpoch {
                session_id: slice.session_id.clone(),
                expected: st.exec_epoch,
                got: slice.exec_epoch,
            });
        }
        st.phase = "idle".to_string();
        st.active_run_id = None;
        st.active_worker = None;
        st.committed_turns.push((
            slice.branch_id,
            slice.run_id.clone(),
            assistant_text.to_string(),
        ));
        let val = serde_json::to_string(&st).unwrap();
        self.cluster.fenced_put(
            leader_id,
            &slice.session_id,
            slice.exec_epoch,
            &Self::session_key(&slice.session_id),
            &val,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raft_authority_quorum_fencing_split_brain_failover_and_catchup() {
        let mut auth = RaftAuthority::new(5);
        auth.elect_leader(0).expect("node 0 elected term 1");

        // 1. Submit and claim slice on leader 0.
        auth.send_message(0, "sess-r", "m1", "initial").unwrap();
        let s1 = auth.claim_slice(0, "sess-r", "w1", false).unwrap().unwrap();
        assert_eq!(s1.exec_epoch, 1);
        assert_eq!(s1.branch_id, 1);

        // 2. Network partition isolates old leader 0 from majority {1,2,3,4}.
        auth.cluster.partition_isolate(0);
        // Deposed leader 0 CANNOT commit w1's turn!
        assert!(matches!(
            auth.commit_turn_fenced(0, &s1, "split-brain write"),
            Err(RaftFenceError::NoQuorum { .. })
        ));

        // 3. Majority elects node 2 in term 2, interrupts to branch 2 (epoch 2), and commits cleanly.
        let t2 = auth.elect_leader(2).expect("node 2 elected term 2");
        assert_eq!(t2, 2);
        let (b2, ep2) = auth.interrupt(2, "sess-r", "int1", "failover topic").unwrap();
        assert_eq!((b2, ep2), (2, 2));
        let s2 = auth.claim_slice(2, "sess-r", "w2", false).unwrap().unwrap();
        assert_eq!((s2.branch_id, s2.exec_epoch), (2, 3));

        // Stale w1 (epoch 1) rejected even if routed to new leader 2!
        assert!(matches!(
            auth.commit_turn_fenced(2, &s1, "stale w1"),
            Err(RaftFenceError::StaleExecEpoch { expected: 3, got: 1, .. })
        ));
        auth.commit_turn_fenced(2, &s2, "authoritative branch 2 reply")
            .unwrap();

        // 4. Heal partition: old leader 0 steps down on first write attempt, catches up incrementally!
        auth.cluster.heal_partitions();
        assert!(matches!(
            auth.commit_turn_fenced(0, &s1, "zombie"),
            Err(RaftFenceError::StaleTerm { leader_term: 1, observed_higher_term: 2 })
        ));
        auth.cluster.sync_follower(2, 0).unwrap();

        let state_on_new_leader = auth.read_linearizable_session(2, "sess-r").unwrap();
        assert_eq!(state_on_new_leader.active_branch, 2);
        assert_eq!(state_on_new_leader.exec_epoch, 3);
        assert_eq!(state_on_new_leader.committed_turns.len(), 1);
        assert_eq!(
            state_on_new_leader.committed_turns[0].2,
            "authoritative branch 2 reply"
        );
        // Node 0's replicated KV state matches node 2 byte-for-byte after incremental sync!
        assert_eq!(
            auth.cluster.nodes[0].kv.get("session/sess-r"),
            auth.cluster.nodes[2].kv.get("session/sess-r")
        );
    }
}
