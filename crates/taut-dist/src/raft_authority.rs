//! Pluggable Quorum-Replicated Raft Authority (`RaftAuthority`).
//!
//! Bridges `raft_substrate::RaftKvCluster` directly to the Authority state machine
//! (`send_message`, `claim_slice`, `interrupt`, `commit_turn_fenced`, linearizable reads)
//! so every `(term, exec_epoch, branch_id)` transition is gated by a strict Raft majority
//! quorum and survives minority split-brain partitions, leader failover, and node crashes.

use crate::authority::ExecSlice;
use crate::raft_substrate::{
    RaftFenceError, RaftKvCluster, RaftLogEntry, RaftNode, RaftRole, RaftSnapshot,
};
use rusqlite::{Connection, OpenFlags, params};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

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

/// Durable SQLite WAL (`PRAGMA synchronous = FULL`) persistence store for a single `RaftNode`.
///
/// Atomically persists `(current_term, voted_for, commit_index)`, the latest compacted
/// `RaftSnapshot`, and the active WAL `RaftLogEntry` suffix so a node or entire cluster
/// recovers cleanly from cold crash/restart without losing committed turns or safety invariants.
#[derive(Debug, Clone)]
pub struct RaftDiskStore {
    db_path: PathBuf,
}

impl RaftDiskStore {
    pub fn open(db_path: &Path) -> Result<Self, String> {
        if let Some(parent) = db_path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("create raft store dir failed: {}", e))?;
        }
        let conn = Connection::open_with_flags(
            db_path,
            OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE,
        )
        .map_err(|e| format!("open raft sqlite failed: {}", e))?;
        conn.execute_batch(
            "PRAGMA journal_mode = WAL;
             PRAGMA synchronous = FULL;
             PRAGMA busy_timeout = 5000;
             CREATE TABLE IF NOT EXISTS raft_meta (
                 id INTEGER PRIMARY KEY CHECK (id = 1),
                 current_term INTEGER NOT NULL,
                 voted_for INTEGER,
                 commit_index INTEGER NOT NULL
             );
             CREATE TABLE IF NOT EXISTS raft_snapshot (
                 id INTEGER PRIMARY KEY CHECK (id = 1),
                 last_included_index INTEGER NOT NULL,
                 last_included_term INTEGER NOT NULL,
                 kv_json TEXT NOT NULL,
                 epochs_json TEXT NOT NULL
             );
             CREATE TABLE IF NOT EXISTS raft_log (
                 log_index INTEGER PRIMARY KEY,
                 term INTEGER NOT NULL,
                 session_id TEXT NOT NULL,
                 exec_epoch INTEGER NOT NULL,
                 k TEXT NOT NULL,
                 v TEXT NOT NULL
             );",
        )
        .map_err(|e| format!("init raft sqlite schema failed: {}", e))?;
        Ok(Self {
            db_path: db_path.to_path_buf(),
        })
    }

    pub fn persist_node(&self, node: &RaftNode) -> Result<(), String> {
        let mut conn = Connection::open_with_flags(
            &self.db_path,
            OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE,
        )
        .map_err(|e| format!("open raft sqlite for persist failed: {}", e))?;
        conn.execute_batch("PRAGMA synchronous = FULL; PRAGMA busy_timeout = 5000;")
            .map_err(|e| format!("raft sqlite pragma failed: {}", e))?;
        let tx = conn
            .transaction()
            .map_err(|e| format!("begin raft persist tx failed: {}", e))?;
        tx.execute(
            "INSERT INTO raft_meta(id, current_term, voted_for, commit_index)
             VALUES (1, ?1, ?2, ?3)
             ON CONFLICT(id) DO UPDATE SET
               current_term = excluded.current_term,
               voted_for = excluded.voted_for,
               commit_index = excluded.commit_index",
            params![
                node.current_term as i64,
                node.voted_for.map(|v| v as i64),
                node.commit_index as i64,
            ],
        )
        .map_err(|e| format!("persist raft_meta failed: {}", e))?;

        let kv_json = serde_json::to_string(&node.snapshot.kv)
            .map_err(|e| format!("serialize raft snapshot kv failed: {}", e))?;
        let epochs_json = serde_json::to_string(&node.snapshot.session_epochs)
            .map_err(|e| format!("serialize raft snapshot epochs failed: {}", e))?;
        tx.execute(
            "INSERT INTO raft_snapshot(id, last_included_index, last_included_term, kv_json, epochs_json)
             VALUES (1, ?1, ?2, ?3, ?4)
             ON CONFLICT(id) DO UPDATE SET
               last_included_index = excluded.last_included_index,
               last_included_term = excluded.last_included_term,
               kv_json = excluded.kv_json,
               epochs_json = excluded.epochs_json",
            params![
                node.snapshot.last_included_index as i64,
                node.snapshot.last_included_term as i64,
                kv_json,
                epochs_json,
            ],
        )
        .map_err(|e| format!("persist raft_snapshot failed: {}", e))?;

        let snap_idx = node.snapshot.last_included_index as i64;
        let last_idx = node.last_log_index() as i64;
        tx.execute(
            "DELETE FROM raft_log WHERE log_index <= ?1 OR log_index > ?2",
            params![snap_idx, last_idx],
        )
        .map_err(|e| format!("prune raft_log failed: {}", e))?;

        {
            let mut stmt = tx
                .prepare(
                    "INSERT INTO raft_log(log_index, term, session_id, exec_epoch, k, v)
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6)
                     ON CONFLICT(log_index) DO UPDATE SET
                       term = excluded.term,
                       session_id = excluded.session_id,
                       exec_epoch = excluded.exec_epoch,
                       k = excluded.k,
                       v = excluded.v",
                )
                .map_err(|e| format!("prepare raft_log upsert failed: {}", e))?;
            for e in &node.log {
                stmt.execute(params![
                    e.index as i64,
                    e.term as i64,
                    &e.session_id,
                    e.exec_epoch,
                    &e.key,
                    &e.value,
                ])
                .map_err(|err| format!("persist raft_log entry {} failed: {}", e.index, err))?;
            }
        }
        tx.commit()
            .map_err(|e| format!("commit raft persist tx failed: {}", e))?;
        Ok(())
    }

    pub fn load_node(&self, node_id: usize) -> Result<RaftNode, String> {
        let conn = Connection::open_with_flags(
            &self.db_path,
            OpenFlags::SQLITE_OPEN_READ_ONLY,
        )
        .map_err(|e| format!("open raft sqlite for load failed: {}", e))?;
        let mut node = RaftNode::new(node_id);
        let meta: Option<(i64, Option<i64>, i64)> = conn
            .query_row(
                "SELECT current_term, voted_for, commit_index FROM raft_meta WHERE id = 1",
                [],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .ok();
        if let Some((term, voted, commit_idx)) = meta {
            node.current_term = term.max(0) as u64;
            node.voted_for = voted.map(|v| v.max(0) as usize);
            node.commit_index = commit_idx.max(0) as u64;
        }
        let snap: Option<(i64, i64, String, String)> = conn
            .query_row(
                "SELECT last_included_index, last_included_term, kv_json, epochs_json FROM raft_snapshot WHERE id = 1",
                [],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)),
            )
            .ok();
        if let Some((sidx, sterm, kv_json, ep_json)) = snap {
            let kv: BTreeMap<String, String> = serde_json::from_str(&kv_json)
                .map_err(|e| format!("decode raft snapshot kv failed: {}", e))?;
            let session_epochs: BTreeMap<String, i64> = serde_json::from_str(&ep_json)
                .map_err(|e| format!("decode raft snapshot epochs failed: {}", e))?;
            node.snapshot = RaftSnapshot {
                last_included_index: sidx.max(0) as u64,
                last_included_term: sterm.max(0) as u64,
                kv: kv.clone(),
                session_epochs: session_epochs.clone(),
            };
            node.kv = kv;
            node.session_epochs = session_epochs;
            node.last_applied = node.snapshot.last_included_index;
        }
        let mut stmt = conn
            .prepare(
                "SELECT log_index, term, session_id, exec_epoch, k, v
                 FROM raft_log ORDER BY log_index ASC",
            )
            .map_err(|e| format!("prepare raft_log load failed: {}", e))?;
        let rows = stmt
            .query_map([], |r| {
                Ok(RaftLogEntry {
                    index: r.get::<_, i64>(0)?.max(0) as u64,
                    term: r.get::<_, i64>(1)?.max(0) as u64,
                    session_id: r.get(2)?,
                    exec_epoch: r.get(3)?,
                    key: r.get(4)?,
                    value: r.get(5)?,
                })
            })
            .map_err(|e| format!("query raft_log failed: {}", e))?;
        for row in rows {
            node.log
                .push(row.map_err(|e| format!("read raft_log row failed: {}", e))?);
        }
        // Replay committed WAL entries above the snapshot into the state machine.
        let effective_commit = node.commit_index.min(node.last_log_index());
        node.commit_index = effective_commit;
        for e in &node.log {
            if e.index > node.last_applied && e.index <= effective_commit {
                node.kv.insert(e.key.clone(), e.value.clone());
                let ep = node.session_epochs.entry(e.session_id.clone()).or_insert(0);
                if e.exec_epoch > *ep {
                    *ep = e.exec_epoch;
                }
                node.last_applied = e.index;
            }
        }
        // Recovered nodes always rejoin as Followers until a quorum elects a leader.
        node.role = RaftRole::Follower;
        node.known_leader = None;
        node.alive = true;
        Ok(node)
    }
}

/// Quorum-replicated Authority backed by `RaftKvCluster`:
/// every mutation commits through Raft majority replication with dual `(term, exec_epoch)` fencing,
/// and optionally flushes durable per-node SQLite WAL logs & snapshots to disk.
#[derive(Debug, Clone)]
pub struct RaftAuthority {
    pub cluster: RaftKvCluster,
    disk_stores: Vec<RaftDiskStore>,
}

impl RaftAuthority {
    pub fn new(node_count: usize) -> Self {
        Self {
            cluster: RaftKvCluster::new(node_count),
            disk_stores: Vec::new(),
        }
    }

    /// Opens or recovers a durable disk-backed `RaftAuthority` cluster in `data_dir`
    /// (one `PRAGMA synchronous = FULL` SQLite WAL database per node).
    pub fn open_persistent(node_count: usize, data_dir: &Path) -> Result<Self, String> {
        let mut cluster = RaftKvCluster::new(node_count);
        let mut disk_stores = Vec::with_capacity(node_count);
        for id in 0..node_count {
            let db_path = data_dir.join(format!("raft_node_{}.sqlite", id));
            let store = RaftDiskStore::open(&db_path)?;
            let loaded = store.load_node(id)?;
            cluster.nodes[id] = loaded;
            disk_stores.push(store);
        }
        Ok(Self {
            cluster,
            disk_stores,
        })
    }

    pub fn persist_all(&self) -> Result<(), String> {
        for (node, store) in self.cluster.nodes.iter().zip(self.disk_stores.iter()) {
            if node.alive {
                store.persist_node(node)?;
            }
        }
        Ok(())
    }

    pub fn compact_node_snapshot(&mut self, node_id: usize) -> Result<(), String> {
        if let Some(node) = self.cluster.nodes.get_mut(node_id) {
            node.compact_snapshot();
            if let Some(store) = self.disk_stores.get(node_id) {
                store.persist_node(node)?;
            }
        }
        Ok(())
    }

    pub fn elect_leader(&mut self, candidate_id: usize) -> Result<u64, RaftFenceError> {
        let term = self.cluster.elect_leader(candidate_id)?;
        self.persist_all()
            .map_err(RaftFenceError::PersistenceFailed)?;
        Ok(term)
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
        self.persist_all()
            .map_err(RaftFenceError::PersistenceFailed)?;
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
        self.persist_all()
            .map_err(RaftFenceError::PersistenceFailed)?;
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
        self.persist_all()
            .map_err(RaftFenceError::PersistenceFailed)?;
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
        let idx = self.cluster.fenced_put(
            leader_id,
            &slice.session_id,
            slice.exec_epoch,
            &Self::session_key(&slice.session_id),
            &val,
        )?;
        self.persist_all()
            .map_err(RaftFenceError::PersistenceFailed)?;
        Ok(idx)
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

    #[test]
    fn raft_authority_disk_wal_snapshot_compaction_and_full_cluster_restart_recovery() {
        let dir = std::env::temp_dir().join(format!(
            "taut_raft_disk_recovery_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let stale_slice_before_crash;
        {
            let mut auth =
                RaftAuthority::open_persistent(3, &dir).expect("open 3-node persistent raft");
            let t1 = auth.elect_leader(0).expect("elect node 0 in term 1");
            assert_eq!(t1, 1);

            // Turn 1 committed on branch 1, epoch 1.
            auth.send_message(0, "sess-disk", "m1", "turn one").unwrap();
            let s1 = auth
                .claim_slice(0, "sess-disk", "w1", false)
                .unwrap()
                .unwrap();
            stale_slice_before_crash = s1.clone();
            auth.commit_turn_fenced(0, &s1, "reply one").unwrap();

            // Interrupt to branch 2, commit Turn 2.
            let (b2, ep2) = auth
                .interrupt(0, "sess-disk", "int1", "turn two")
                .unwrap();
            assert_eq!((b2, ep2), (2, 2));
            let s2 = auth
                .claim_slice(0, "sess-disk", "w2", false)
                .unwrap()
                .unwrap();
            assert_eq!(s2.exec_epoch, 3);
            auth.commit_turn_fenced(0, &s2, "reply two").unwrap();

            // Compact snapshot on leader 0 & follower 1 so committed prefix is persisted as a snapshot
            // and pruned from `raft_log`!
            auth.compact_node_snapshot(0).unwrap();
            auth.compact_node_snapshot(1).unwrap();
            assert!(
                auth.cluster.nodes[0].snapshot.last_included_index >= 6,
                "expected compacted snapshot index >= 6"
            );
            assert!(
                auth.cluster.nodes[0].log.is_empty(),
                "expected compacted log prefix pruned on node 0"
            );

            // Commit Turn 3 AFTER snapshot compaction -> lives in durable WAL suffix!
            auth.send_message(0, "sess-disk", "m3", "turn three").unwrap();
            let s3 = auth
                .claim_slice(0, "sess-disk", "w3", false)
                .unwrap()
                .unwrap();
            assert_eq!(s3.exec_epoch, 4);
            auth.commit_turn_fenced(0, &s3, "reply three").unwrap();
            assert_eq!(auth.cluster.nodes[0].log.len(), 3);
        }

        // Full cold cluster restart: 100% of in-memory state dropped, recover solely from SQLite WALs!
        {
            let mut recovered =
                RaftAuthority::open_persistent(3, &dir).expect("recover 3-node cluster from disk");
            assert!(recovered.cluster.nodes[0].snapshot.last_included_index >= 6);
            assert_eq!(recovered.cluster.nodes[0].log.len(), 3);
            assert_eq!(recovered.cluster.nodes[0].current_term, 1);

            // Elect a DIFFERENT leader (node 2 -> term 2) and verify full linearizable recovery.
            let t2 = recovered.elect_leader(2).expect("elect node 2 in term 2");
            assert_eq!(t2, 2);

            let st = recovered
                .read_linearizable_session(2, "sess-disk")
                .expect("linearizable read after full restart");
            assert_eq!(st.active_branch, 2);
            assert_eq!(st.exec_epoch, 4);
            assert_eq!(st.committed_turns.len(), 3);
            assert_eq!(st.committed_turns[0].2, "reply one");
            assert_eq!(st.committed_turns[1].2, "reply two");
            assert_eq!(st.committed_turns[2].2, "reply three");

            // Fencing invariant MUST survive cold restart: pre-crash epoch-1 slice rejected!
            assert!(matches!(
                recovered.commit_turn_fenced(2, &stale_slice_before_crash, "zombie post-restart"),
                Err(RaftFenceError::StaleExecEpoch { expected: 4, got: 1, .. })
            ));

            // Continue live progress after recovery (Turn 4) and verify durability across a 2nd restart.
            recovered
                .send_message(2, "sess-disk", "m4", "turn four post-restart")
                .unwrap();
            let s4 = recovered
                .claim_slice(2, "sess-disk", "w4", false)
                .unwrap()
                .unwrap();
            assert_eq!(s4.exec_epoch, 5);
            recovered
                .commit_turn_fenced(2, &s4, "reply four post-restart")
                .unwrap();
        }

        // Second cold restart confirms Turn 4 persisted cleanly on top of term-2 WAL.
        {
            let mut recovered2 =
                RaftAuthority::open_persistent(3, &dir).expect("second recovery from disk");
            let t3 = recovered2.elect_leader(1).expect("elect node 1 in term 3");
            assert_eq!(t3, 3);
            let st = recovered2
                .read_linearizable_session(1, "sess-disk")
                .expect("linearizable read after 2nd restart");
            assert_eq!(st.exec_epoch, 5);
            assert_eq!(st.committed_turns.len(), 4);
            assert_eq!(st.committed_turns[3].2, "reply four post-restart");
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn raft_authority_persistence_failure_fails_closed() {
        let dir = std::env::temp_dir().join(format!(
            "taut_raft_persist_fail_closed_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let mut auth = RaftAuthority::open_persistent(3, &dir).expect("open persistent raft");
        auth.elect_leader(0).expect("elect leader 0");

        // Sabotage node 0's SQLite path by replacing the DB file with a directory (cross-platform
        // unwritable target on Linux, macOS, and Windows).
        let node0_db = dir.join("raft_node_0.sqlite");
        let _ = std::fs::remove_file(&node0_db);
        let _ = std::fs::remove_file(dir.join("raft_node_0.sqlite-wal"));
        let _ = std::fs::remove_file(dir.join("raft_node_0.sqlite-shm"));
        std::fs::create_dir_all(&node0_db).expect("replace db file with dir");

        let res = auth.send_message(0, "sess-fail", "m1", "must fail closed");
        assert!(
            matches!(res, Err(RaftFenceError::PersistenceFailed(_))),
            "disk persistence error MUST fail closed, got: {:?}",
            res
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}
