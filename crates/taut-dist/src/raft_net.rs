//! Real TCP/HTTP Networked Raft Consensus Node (`taut-dist raft-node`).
//!
//! Runs `raft_substrate::RaftNode` backed by durable SQLite WAL (`raft_authority::RaftDiskStore`,
//! `PRAGMA synchronous = FULL`) over live HTTP/JSON RPCs across real multi-node networks (e.g. k3s
//! clusters under real kernel `iptables` network partitions & SIGKILL crash-recovery chaos):
//!   - `POST /raft/vote`     (RequestVote RPC)
//!   - `POST /raft/append`   (AppendEntries / heartbeat RPC)
//!   - `POST /raft/snapshot` (InstallSnapshot RPC)
//!   - `POST /raft/propose`  (Quorum-replicated `(term, exec_epoch)` fenced write)
//!   - `POST /raft/read`     (Linearizable quorum ReadIndex read)
//!   - `POST /raft/compact`  (Compact committed log prefix into durable SQLite snapshot)
//!   - `GET  /raft/status`   (Node consensus & KV diagnostic state)
//!   - `GET  /healthz`       (Readiness probe)

use crate::raft_authority::RaftDiskStore;
use crate::raft_substrate::{RaftLogEntry, RaftNode, RaftRole, RaftSnapshot};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::Mutex;

#[derive(Debug, Clone)]
pub struct RaftNetConfig {
    pub node_id: usize,
    pub listen_addr: String,
    pub peers: BTreeMap<usize, String>,
    pub db_path: PathBuf,
    pub election_timeout_ms: u64,
    pub heartbeat_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RequestVoteReq {
    pub term: u64,
    pub candidate_id: usize,
    pub last_log_index: u64,
    pub last_log_term: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RequestVoteResp {
    pub term: u64,
    pub vote_granted: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AppendEntriesReq {
    pub term: u64,
    pub leader_id: usize,
    pub prev_log_index: u64,
    pub prev_log_term: u64,
    pub entries: Vec<RaftLogEntry>,
    pub leader_commit: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AppendEntriesResp {
    pub term: u64,
    pub success: bool,
    pub match_index: u64,
    pub last_log_index: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InstallSnapshotReq {
    pub term: u64,
    pub leader_id: usize,
    pub snapshot: RaftSnapshot,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InstallSnapshotResp {
    pub term: u64,
    pub success: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProposeReq {
    pub session_id: String,
    pub exec_epoch: i64,
    pub key: String,
    pub value: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProposeResp {
    pub ok: bool,
    pub leader_id: Option<usize>,
    pub term: u64,
    pub index: u64,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReadReq {
    pub key: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReadResp {
    pub ok: bool,
    pub value: Option<String>,
    pub term: u64,
    pub commit_index: u64,
    pub leader_id: Option<usize>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StatusResp {
    pub id: usize,
    pub role: RaftRole,
    pub current_term: u64,
    pub voted_for: Option<usize>,
    pub known_leader: Option<usize>,
    pub commit_index: u64,
    pub last_applied: u64,
    pub last_log_index: u64,
    pub last_log_term: u64,
    pub snapshot_index: u64,
    pub kv: BTreeMap<String, String>,
    pub session_epochs: BTreeMap<String, i64>,
}

struct SharedInner {
    node: RaftNode,
    store: RaftDiskStore,
    election_deadline: Instant,
    jitter_counter: u64,
}

impl SharedInner {
    fn persist(&self) -> Result<(), String> {
        self.store.persist_node(&self.node)
    }

    fn reset_deadline(&mut self, base_ms: u64, node_id: usize) {
        self.jitter_counter = self.jitter_counter.wrapping_add(1);
        let h = self
            .jitter_counter
            .wrapping_mul(6364136223846793005)
            .wrapping_add((node_id as u64 + 1).wrapping_mul(1442695040888963407));
        let jitter = (h >> 33) % 220;
        let dur = Duration::from_millis(base_ms + ((node_id as u64) * 110) + jitter);
        self.election_deadline = Instant::now() + dur;
    }
}

pub struct NetworkedRaftServer {
    cfg: RaftNetConfig,
    inner: Mutex<SharedInner>,
    client: reqwest::Client,
}

impl NetworkedRaftServer {
    pub fn open(cfg: RaftNetConfig) -> Result<Arc<Self>, String> {
        let store = RaftDiskStore::open(&cfg.db_path)?;
        let mut node = store.load_node(cfg.node_id)?;
        // Always start as Follower after restart/cold boot (standard Raft safety).
        node.role = RaftRole::Follower;
        node.known_leader = None;
        node.alive = true;
        store.persist_node(&node)?;

        let client = reqwest::Client::builder()
            .no_proxy()
            .timeout(Duration::from_millis(350))
            .connect_timeout(Duration::from_millis(250))
            .build()
            .map_err(|e| format!("build raft http client failed: {}", e))?;

        let mut inner = SharedInner {
            node,
            store,
            election_deadline: Instant::now(),
            jitter_counter: 0,
        };
        inner.reset_deadline(cfg.election_timeout_ms, cfg.node_id);

        Ok(Arc::new(Self {
            cfg,
            inner: Mutex::new(inner),
            client,
        }))
    }

    fn quorum(&self) -> usize {
        (self.cfg.peers.len() / 2) + 1
    }

    fn remote_peers(&self) -> Vec<(usize, String)> {
        self.cfg
            .peers
            .iter()
            .filter(|&(&id, _)| id != self.cfg.node_id)
            .map(|(&id, url)| (id, url.trim_end_matches('/').to_string()))
            .collect()
    }

    pub async fn handle_request_vote(&self, req: RequestVoteReq) -> RequestVoteResp {
        let mut st = self.inner.lock().await;
        if req.term < st.node.current_term {
            return RequestVoteResp {
                term: st.node.current_term,
                vote_granted: false,
            };
        }
        if req.term > st.node.current_term {
            st.node.current_term = req.term;
            st.node.role = RaftRole::Follower;
            st.node.voted_for = None;
            st.node.known_leader = None;
        }
        let my_last_term = st.node.last_log_term();
        let my_last_idx = st.node.last_log_index();
        let log_ok = req.last_log_term > my_last_term
            || (req.last_log_term == my_last_term && req.last_log_index >= my_last_idx);
        let can_vote =
            st.node.voted_for.is_none() || st.node.voted_for == Some(req.candidate_id);
        let granted = if log_ok && can_vote {
            st.node.voted_for = Some(req.candidate_id);
            st.reset_deadline(self.cfg.election_timeout_ms, self.cfg.node_id);
            true
        } else {
            false
        };
        let _ = st.persist();
        RequestVoteResp {
            term: st.node.current_term,
            vote_granted: granted,
        }
    }

    pub async fn handle_append_entries(&self, req: AppendEntriesReq) -> AppendEntriesResp {
        let mut st = self.inner.lock().await;
        if req.term < st.node.current_term {
            return AppendEntriesResp {
                term: st.node.current_term,
                success: false,
                match_index: st.node.last_log_index(),
                last_log_index: st.node.last_log_index(),
            };
        }
        if req.term > st.node.current_term {
            st.node.current_term = req.term;
            st.node.voted_for = None;
        }
        st.node.role = RaftRole::Follower;
        st.node.known_leader = Some(req.leader_id);
        st.reset_deadline(self.cfg.election_timeout_ms, self.cfg.node_id);

        // Check prev_log_index/term consistency against snapshot + active log.
        let prev_matches = if req.prev_log_index < st.node.snapshot.last_included_index {
            // Leader sent entries older than our snapshot; reject so leader fast-forwards or installs snapshot.
            false
        } else {
            st.node.term_at(req.prev_log_index) == Some(req.prev_log_term)
        };
        if !prev_matches {
            let _ = st.persist();
            let last_idx = st.node.last_log_index();
            return AppendEntriesResp {
                term: st.node.current_term,
                success: false,
                match_index: st.node.snapshot.last_included_index,
                last_log_index: last_idx,
            };
        }

        // Merge incoming entries: truncate conflicting suffix, append new entries.
        for entry in req.entries {
            if entry.index <= st.node.snapshot.last_included_index {
                continue;
            }
            if let Some(existing_term) = st.node.term_at(entry.index) {
                if existing_term != entry.term {
                    st.node.log.retain(|e| e.index < entry.index);
                    st.node.log.push(entry);
                }
            } else {
                st.node.log.push(entry);
            }
        }
        st.node.log.sort_by_key(|e| e.index);

        let last_idx = st.node.last_log_index();
        if req.leader_commit > st.node.commit_index {
            st.node.commit_index = req.leader_commit.min(last_idx);
            st.node.apply_committed();
        }
        let _ = st.persist();
        AppendEntriesResp {
            term: st.node.current_term,
            success: true,
            match_index: last_idx,
            last_log_index: last_idx,
        }
    }

    pub async fn handle_install_snapshot(&self, req: InstallSnapshotReq) -> InstallSnapshotResp {
        let mut st = self.inner.lock().await;
        if req.term < st.node.current_term {
            return InstallSnapshotResp {
                term: st.node.current_term,
                success: false,
            };
        }
        if req.term > st.node.current_term {
            st.node.current_term = req.term;
            st.node.voted_for = None;
        }
        st.node.role = RaftRole::Follower;
        st.node.known_leader = Some(req.leader_id);
        st.reset_deadline(self.cfg.election_timeout_ms, self.cfg.node_id);

        if req.snapshot.last_included_index > st.node.snapshot.last_included_index {
            let snap_idx = req.snapshot.last_included_index;
            st.node.log.retain(|e| e.index > snap_idx);
            st.node.kv = req.snapshot.kv.clone();
            st.node.session_epochs = req.snapshot.session_epochs.clone();
            st.node.snapshot = req.snapshot;
            if st.node.commit_index < snap_idx {
                st.node.commit_index = snap_idx;
            }
            st.node.last_applied = snap_idx;
            st.node.apply_committed();
        }
        let _ = st.persist();
        InstallSnapshotResp {
            term: st.node.current_term,
            success: true,
        }
    }

    async fn replicate_to_peer(
        self: &Arc<Self>,
        peer_id: usize,
        peer_url: String,
        expected_term: u64,
    ) -> Result<(bool, u64), ()> {
        enum RpcPayload {
            Append(AppendEntriesReq, u64),
            Snapshot(InstallSnapshotReq, u64),
        }

        let payload = {
            let st = self.inner.lock().await;
            if st.node.role != RaftRole::Leader || st.node.current_term != expected_term {
                return Err(());
            }
            let snap_idx = st.node.snapshot.last_included_index;
            let next_idx = st
                .node
                .next_index
                .get(&peer_id)
                .copied()
                .unwrap_or(st.node.last_log_index() + 1);
            if next_idx <= snap_idx {
                RpcPayload::Snapshot(
                    InstallSnapshotReq {
                        term: expected_term,
                        leader_id: self.cfg.node_id,
                        snapshot: st.node.snapshot.clone(),
                    },
                    snap_idx,
                )
            } else {
                let prev_idx = next_idx.saturating_sub(1);
                let prev_term = st.node.term_at(prev_idx).unwrap_or(0);
                let entries: Vec<RaftLogEntry> = st
                    .node
                    .log
                    .iter()
                    .filter(|e| e.index >= next_idx)
                    .cloned()
                    .collect();
                let sent_last = entries.last().map(|e| e.index).unwrap_or(prev_idx);
                RpcPayload::Append(
                    AppendEntriesReq {
                        term: expected_term,
                        leader_id: self.cfg.node_id,
                        prev_log_index: prev_idx,
                        prev_log_term: prev_term,
                        entries,
                        leader_commit: st.node.commit_index,
                    },
                    sent_last,
                )
            }
        };

        match payload {
            RpcPayload::Snapshot(req, snap_idx) => {
                let url = format!("{}/raft/snapshot", peer_url);
                let resp = self
                    .client
                    .post(&url)
                    .json(&req)
                    .send()
                    .await
                    .map_err(|_| ())?
                    .json::<InstallSnapshotResp>()
                    .await
                    .map_err(|_| ())?;
                let mut st = self.inner.lock().await;
                if resp.term > st.node.current_term {
                    st.node.current_term = resp.term;
                    st.node.role = RaftRole::Follower;
                    st.node.voted_for = None;
                    st.node.known_leader = None;
                    st.reset_deadline(self.cfg.election_timeout_ms, self.cfg.node_id);
                    let _ = st.persist();
                    return Ok((false, resp.term));
                }
                if resp.success && st.node.role == RaftRole::Leader && st.node.current_term == expected_term {
                    st.node.match_index.insert(peer_id, snap_idx);
                    st.node.next_index.insert(peer_id, snap_idx + 1);
                }
                Ok((resp.success, resp.term))
            }
            RpcPayload::Append(req, sent_last) => {
                let url = format!("{}/raft/append", peer_url);
                let resp = self
                    .client
                    .post(&url)
                    .json(&req)
                    .send()
                    .await
                    .map_err(|_| ())?
                    .json::<AppendEntriesResp>()
                    .await
                    .map_err(|_| ())?;
                let mut st = self.inner.lock().await;
                if resp.term > st.node.current_term {
                    st.node.current_term = resp.term;
                    st.node.role = RaftRole::Follower;
                    st.node.voted_for = None;
                    st.node.known_leader = None;
                    st.reset_deadline(self.cfg.election_timeout_ms, self.cfg.node_id);
                    let _ = st.persist();
                    return Ok((false, resp.term));
                }
                if st.node.role == RaftRole::Leader && st.node.current_term == expected_term {
                    if resp.success {
                        let new_match = resp.match_index.min(sent_last).max(
                            st.node.match_index.get(&peer_id).copied().unwrap_or(0),
                        );
                        st.node.match_index.insert(peer_id, new_match);
                        st.node.next_index.insert(peer_id, new_match + 1);
                    } else {
                        let cur_next = st.node.next_index.get(&peer_id).copied().unwrap_or(1);
                        let back = resp
                            .last_log_index
                            .saturating_add(1)
                            .min(cur_next.saturating_sub(1))
                            .max(1);
                        st.node.next_index.insert(peer_id, back);
                    }
                }
                Ok((resp.success, resp.term))
            }
        }
    }

    async fn replicate_round(self: &Arc<Self>, expected_term: u64) -> (usize, Option<u64>) {
        let peers = self.remote_peers();
        let mut futs = Vec::with_capacity(peers.len());
        for (pid, url) in peers {
            let me = Arc::clone(self);
            futs.push(tokio::spawn(async move {
                me.replicate_to_peer(pid, url, expected_term).await
            }));
        }
        let mut acks = 1usize; // self
        let mut higher_term: Option<u64> = None;
        for f in futs {
            if let Ok(Ok((ok, rterm))) = f.await {
                if rterm > expected_term {
                    higher_term = Some(higher_term.map_or(rterm, |h| h.max(rterm)));
                } else if ok {
                    acks += 1;
                }
            }
        }
        // Advance commit_index if a majority has replicated an entry in `expected_term` (§5.4.2).
        if higher_term.is_none() {
            let mut st = self.inner.lock().await;
            if st.node.role == RaftRole::Leader && st.node.current_term == expected_term {
                let mut indices: Vec<u64> = vec![st.node.last_log_index()];
                for (&pid, _) in &self.cfg.peers {
                    if pid != self.cfg.node_id {
                        indices.push(st.node.match_index.get(&pid).copied().unwrap_or(0));
                    }
                }
                indices.sort_unstable_by(|a, b| b.cmp(a));
                let q_idx = self.quorum().saturating_sub(1);
                if let Some(&n) = indices.get(q_idx) {
                    if n > st.node.commit_index && st.node.term_at(n) == Some(expected_term) {
                        st.node.commit_index = n;
                        st.node.apply_committed();
                        let _ = st.persist();
                    }
                }
            }
        }
        (acks, higher_term)
    }

    pub async fn handle_propose(self: &Arc<Self>, req: ProposeReq) -> ProposeResp {
        let (term, idx) = {
            let mut st = self.inner.lock().await;
            if st.node.role != RaftRole::Leader {
                return ProposeResp {
                    ok: false,
                    leader_id: st.node.known_leader,
                    term: st.node.current_term,
                    index: 0,
                    error: Some(format!("NotLeader(known={:?})", st.node.known_leader)),
                };
            }
            let cur_ep = st
                .node
                .session_epochs
                .get(&req.session_id)
                .copied()
                .unwrap_or(0);
            if req.exec_epoch < cur_ep {
                return ProposeResp {
                    ok: false,
                    leader_id: Some(self.cfg.node_id),
                    term: st.node.current_term,
                    index: 0,
                    error: Some(format!(
                        "StaleExecEpoch(expected>={}, got={})",
                        cur_ep, req.exec_epoch
                    )),
                };
            }
            let next_index = st.node.last_log_index() + 1;
            let term = st.node.current_term;
            st.node.log.push(RaftLogEntry {
                index: next_index,
                term,
                session_id: req.session_id,
                exec_epoch: req.exec_epoch,
                key: req.key,
                value: req.value,
            });
            if let Err(e) = st.persist() {
                return ProposeResp {
                    ok: false,
                    leader_id: Some(self.cfg.node_id),
                    term,
                    index: 0,
                    error: Some(format!("PersistenceFailed({})", e)),
                };
            }
            (term, next_index)
        };

        // Replicate up to 2 rounds (allows immediate backtrack recovery if follower was lagging).
        for _ in 0..2 {
            let (_acks, higher) = self.replicate_round(term).await;
            if let Some(ht) = higher {
                return ProposeResp {
                    ok: false,
                    leader_id: None,
                    term: ht,
                    index: 0,
                    error: Some(format!("StaleTerm(observed={})", ht)),
                };
            }
            let st = self.inner.lock().await;
            if st.node.role != RaftRole::Leader || st.node.current_term != term {
                return ProposeResp {
                    ok: false,
                    leader_id: st.node.known_leader,
                    term: st.node.current_term,
                    index: 0,
                    error: Some("LostLeadership".into()),
                };
            }
            if st.node.commit_index >= idx {
                return ProposeResp {
                    ok: true,
                    leader_id: Some(self.cfg.node_id),
                    term,
                    index: idx,
                    error: None,
                };
            }
        }

        ProposeResp {
            ok: false,
            leader_id: Some(self.cfg.node_id),
            term,
            index: 0,
            error: Some(format!("NoQuorum(term={})", term)),
        }
    }

    pub async fn handle_read(self: &Arc<Self>, req: ReadReq) -> ReadResp {
        let term = {
            let st = self.inner.lock().await;
            if st.node.role != RaftRole::Leader {
                return ReadResp {
                    ok: false,
                    value: None,
                    term: st.node.current_term,
                    commit_index: st.node.commit_index,
                    leader_id: st.node.known_leader,
                    error: Some(format!("NotLeader(known={:?})", st.node.known_leader)),
                };
            }
            st.node.current_term
        };
        // Linearizable ReadIndex: confirm majority quorum in `term` BEFORE serving KV value!
        let (acks, higher) = self.replicate_round(term).await;
        if let Some(ht) = higher {
            return ReadResp {
                ok: false,
                value: None,
                term: ht,
                commit_index: 0,
                leader_id: None,
                error: Some(format!("StaleTerm(observed={})", ht)),
            };
        }
        if acks < self.quorum() {
            return ReadResp {
                ok: false,
                value: None,
                term,
                commit_index: 0,
                leader_id: Some(self.cfg.node_id),
                error: Some(format!("NoQuorum(acks={}, need={})", acks, self.quorum())),
            };
        }
        let st = self.inner.lock().await;
        if st.node.role != RaftRole::Leader || st.node.current_term != term {
            return ReadResp {
                ok: false,
                value: None,
                term: st.node.current_term,
                commit_index: st.node.commit_index,
                leader_id: st.node.known_leader,
                error: Some("LostLeadership".into()),
            };
        }
        ReadResp {
            ok: true,
            value: st.node.kv.get(&req.key).cloned(),
            term,
            commit_index: st.node.commit_index,
            leader_id: Some(self.cfg.node_id),
            error: None,
        }
    }

    pub async fn handle_compact(&self) -> StatusResp {
        let mut st = self.inner.lock().await;
        st.node.compact_snapshot();
        let _ = st.persist();
        self.status_locked(&st.node)
    }

    pub async fn handle_status(&self) -> StatusResp {
        let st = self.inner.lock().await;
        self.status_locked(&st.node)
    }

    fn status_locked(&self, n: &RaftNode) -> StatusResp {
        StatusResp {
            id: n.id,
            role: n.role,
            current_term: n.current_term,
            voted_for: n.voted_for,
            known_leader: n.known_leader,
            commit_index: n.commit_index,
            last_applied: n.last_applied,
            last_log_index: n.last_log_index(),
            last_log_term: n.last_log_term(),
            snapshot_index: n.snapshot.last_included_index,
            kv: n.kv.clone(),
            session_epochs: n.session_epochs.clone(),
        }
    }

    async fn run_election_once(self: &Arc<Self>) {
        let req = {
            let mut st = self.inner.lock().await;
            if st.node.role == RaftRole::Leader {
                return;
            }
            st.node.current_term += 1;
            st.node.role = RaftRole::Candidate;
            st.node.voted_for = Some(self.cfg.node_id);
            st.node.known_leader = None;
            st.reset_deadline(self.cfg.election_timeout_ms, self.cfg.node_id);
            let _ = st.persist();
            RequestVoteReq {
                term: st.node.current_term,
                candidate_id: self.cfg.node_id,
                last_log_index: st.node.last_log_index(),
                last_log_term: st.node.last_log_term(),
            }
        };

        let peers = self.remote_peers();
        let mut futs = Vec::with_capacity(peers.len());
        for (_, url) in peers {
            let cli = self.client.clone();
            let rq = req.clone();
            futs.push(tokio::spawn(async move {
                cli.post(format!("{}/raft/vote", url))
                    .json(&rq)
                    .send()
                    .await
                    .ok()?
                    .json::<RequestVoteResp>()
                    .await
                    .ok()
            }));
        }

        let mut votes = 1usize;
        let mut higher_term = 0u64;
        for f in futs {
            if let Ok(Some(resp)) = f.await {
                if resp.term > req.term {
                    higher_term = higher_term.max(resp.term);
                } else if resp.vote_granted && resp.term == req.term {
                    votes += 1;
                }
            }
        }

        let won = {
            let mut st = self.inner.lock().await;
            if higher_term > st.node.current_term {
                st.node.current_term = higher_term;
                st.node.role = RaftRole::Follower;
                st.node.voted_for = None;
                st.node.known_leader = None;
                st.reset_deadline(self.cfg.election_timeout_ms, self.cfg.node_id);
                let _ = st.persist();
                false
            } else if st.node.role == RaftRole::Candidate
                && st.node.current_term == req.term
                && votes >= self.quorum()
            {
                st.node.role = RaftRole::Leader;
                st.node.known_leader = Some(self.cfg.node_id);
                let next_i = st.node.last_log_index() + 1;
                for &pid in self.cfg.peers.keys() {
                    if pid != self.cfg.node_id {
                        st.node.next_index.insert(pid, next_i);
                        st.node.match_index.insert(pid, 0);
                    }
                }
                let _ = st.persist();
                true
            } else {
                false
            }
        };

        if won {
            let _ = self.replicate_round(req.term).await;
        }
    }

    pub fn spawn_background_loops(self: &Arc<Self>) -> Vec<tokio::task::JoinHandle<()>> {
        let me_elec = Arc::clone(self);
        let h_elec = tokio::spawn(async move {
            loop {
                tokio::time::sleep(Duration::from_millis(60)).await;
                let should_elect = {
                    let st = me_elec.inner.lock().await;
                    st.node.role != RaftRole::Leader && Instant::now() >= st.election_deadline
                };
                if should_elect {
                    me_elec.run_election_once().await;
                }
            }
        });

        let me_hb = Arc::clone(self);
        let h_hb = tokio::spawn(async move {
            let iv = Duration::from_millis(me_hb.cfg.heartbeat_ms.max(40));
            loop {
                tokio::time::sleep(iv).await;
                let leader_term = {
                    let st = me_hb.inner.lock().await;
                    if st.node.role == RaftRole::Leader {
                        Some(st.node.current_term)
                    } else {
                        None
                    }
                };
                if let Some(t) = leader_term {
                    let _ = me_hb.replicate_round(t).await;
                }
            }
        });
        vec![h_elec, h_hb]
    }
}

async fn read_http_request(stream: &mut TcpStream) -> Option<(String, String, Vec<u8>)> {
    let mut buf = Vec::with_capacity(4096);
    let mut tmp = [0u8; 4096];
    let header_end;
    loop {
        let n = stream.read(&mut tmp).await.ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            header_end = pos + 4;
            break;
        }
        if buf.len() > 2 * 1024 * 1024 {
            return None;
        }
    }
    let hdr_str = std::str::from_utf8(&buf[..header_end]).ok()?;
    let mut lines = hdr_str.lines();
    let req_line = lines.next()?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next()?.to_string();
    let path = parts.next()?.to_string();
    let mut content_len = 0usize;
    for ln in lines {
        if let Some((k, v)) = ln.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse::<usize>().unwrap_or(0);
            }
        }
    }
    while buf.len() < header_end + content_len {
        let n = stream.read(&mut tmp).await.ok()?;
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&tmp[..n]);
    }
    let body = buf[header_end..(header_end + content_len).min(buf.len())].to_vec();
    Some((method, path, body))
}

async fn write_json_response(stream: &mut TcpStream, status: &str, body: &str) {
    let resp = format!(
        "HTTP/1.1 {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
        status,
        body.len(),
        body
    );
    let _ = stream.write_all(resp.as_bytes()).await;
}

async fn handle_http_conn(server: Arc<NetworkedRaftServer>, mut stream: TcpStream) {
    let Some((method, path, body)) = read_http_request(&mut stream).await else {
        return;
    };
    let clean_path = path.split('?').next().unwrap_or(path.as_str());
    match (method.as_str(), clean_path) {
        ("GET", "/healthz") => {
            write_json_response(&mut stream, "200 OK", r#"{"ok":true}"#).await;
        }
        ("GET", "/raft/status") => {
            let st = server.handle_status().await;
            let js = serde_json::to_string(&st).unwrap_or_else(|_| "{}".into());
            write_json_response(&mut stream, "200 OK", &js).await;
        }
        ("POST", "/raft/vote") => match serde_json::from_slice::<RequestVoteReq>(&body) {
            Ok(req) => {
                let resp = server.handle_request_vote(req).await;
                let js = serde_json::to_string(&resp).unwrap_or_else(|_| "{}".into());
                write_json_response(&mut stream, "200 OK", &js).await;
            }
            Err(e) => {
                write_json_response(&mut stream, "400 Bad Request", &format!(r#"{{"error":"{}"}}"#, e)).await;
            }
        },
        ("POST", "/raft/append") => match serde_json::from_slice::<AppendEntriesReq>(&body) {
            Ok(req) => {
                let resp = server.handle_append_entries(req).await;
                let js = serde_json::to_string(&resp).unwrap_or_else(|_| "{}".into());
                write_json_response(&mut stream, "200 OK", &js).await;
            }
            Err(e) => {
                write_json_response(&mut stream, "400 Bad Request", &format!(r#"{{"error":"{}"}}"#, e)).await;
            }
        },
        ("POST", "/raft/snapshot") => match serde_json::from_slice::<InstallSnapshotReq>(&body) {
            Ok(req) => {
                let resp = server.handle_install_snapshot(req).await;
                let js = serde_json::to_string(&resp).unwrap_or_else(|_| "{}".into());
                write_json_response(&mut stream, "200 OK", &js).await;
            }
            Err(e) => {
                write_json_response(&mut stream, "400 Bad Request", &format!(r#"{{"error":"{}"}}"#, e)).await;
            }
        },
        ("POST", "/raft/propose") => match serde_json::from_slice::<ProposeReq>(&body) {
            Ok(req) => {
                let resp = server.handle_propose(req).await;
                let status = if resp.ok { "200 OK" } else { "503 Service Unavailable" };
                let js = serde_json::to_string(&resp).unwrap_or_else(|_| "{}".into());
                write_json_response(&mut stream, status, &js).await;
            }
            Err(e) => {
                write_json_response(&mut stream, "400 Bad Request", &format!(r#"{{"error":"{}"}}"#, e)).await;
            }
        },
        ("POST", "/raft/read") => match serde_json::from_slice::<ReadReq>(&body) {
            Ok(req) => {
                let resp = server.handle_read(req).await;
                let status = if resp.ok { "200 OK" } else { "503 Service Unavailable" };
                let js = serde_json::to_string(&resp).unwrap_or_else(|_| "{}".into());
                write_json_response(&mut stream, status, &js).await;
            }
            Err(e) => {
                write_json_response(&mut stream, "400 Bad Request", &format!(r#"{{"error":"{}"}}"#, e)).await;
            }
        },
        ("POST", "/raft/compact") => {
            let st = server.handle_compact().await;
            let js = serde_json::to_string(&st).unwrap_or_else(|_| "{}".into());
            write_json_response(&mut stream, "200 OK", &js).await;
        }
        _ => {
            write_json_response(&mut stream, "404 Not Found", r#"{"error":"not_found"}"#).await;
        }
    }
}

/// Starts the live TCP/HTTP Raft node server and background consensus loops.
pub async fn serve_raft_node(cfg: RaftNetConfig) -> Result<(), String> {
    let listener = TcpListener::bind(&cfg.listen_addr)
        .await
        .map_err(|e| format!("bind {} failed: {}", cfg.listen_addr, e))?;
    let local = listener
        .local_addr()
        .map_err(|e| format!("local_addr failed: {}", e))?;
    let server = NetworkedRaftServer::open(cfg.clone())?;
    let _bg = server.spawn_background_loops();
    println!(
        "taut-dist raft-node id={} listening={} peers={} db={}",
        cfg.node_id,
        local,
        cfg.peers.len(),
        cfg.db_path.display()
    );
    loop {
        let (stream, _) = listener
            .accept()
            .await
            .map_err(|e| format!("accept failed: {}", e))?;
        let srv = Arc::clone(&server);
        tokio::spawn(async move {
            handle_http_conn(srv, stream).await;
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn live_tcp_3node_raft_election_propose_fencing_and_disk_recovery() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_raft_net_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        // Bind 3 ephemeral loopback ports first
        let mut listeners = Vec::new();
        let mut peers = BTreeMap::new();
        for id in 0..3 {
            let l = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = l.local_addr().unwrap();
            peers.insert(id, format!("http://{}", addr));
            listeners.push((id, l, addr));
        }

        let mut handles = Vec::new();
        for (id, listener, addr) in listeners {
            let cfg = RaftNetConfig {
                node_id: id,
                listen_addr: addr.to_string(),
                peers: peers.clone(),
                db_path: tmp.join(format!("node_{}.sqlite", id)),
                election_timeout_ms: 250,
                heartbeat_ms: 70,
            };
            let srv = NetworkedRaftServer::open(cfg).unwrap();
            let bg = srv.spawn_background_loops();
            handles.extend(bg);
            let h = tokio::spawn(async move {
                loop {
                    if let Ok((stream, _)) = listener.accept().await {
                        let s = Arc::clone(&srv);
                        tokio::spawn(async move { handle_http_conn(s, stream).await });
                    }
                }
            });
            handles.push(h);
        }

        let cli = reqwest::Client::builder().no_proxy().build().unwrap();
        // Wait for a leader to be elected
        let mut leader_url = None;
        for _ in 0..40 {
            for (_, url) in &peers {
                if let Ok(resp) = cli.get(format!("{}/raft/status", url)).send().await {
                    if let Ok(st) = resp.json::<StatusResp>().await {
                        if st.role == RaftRole::Leader {
                            leader_url = Some(url.clone());
                            break;
                        }
                    }
                }
            }
            if leader_url.is_some() {
                break;
            }
            tokio::time::sleep(Duration::from_millis(80)).await;
        }
        let lurl = leader_url.expect("3-node TCP cluster must elect a leader");

        // Propose quorum write at epoch 2
        let p1 = cli
            .post(format!("{}/raft/propose", lurl))
            .json(&ProposeReq {
                session_id: "s1".into(),
                exec_epoch: 2,
                key: "k1".into(),
                value: "v1".into(),
            })
            .send()
            .await
            .unwrap()
            .json::<ProposeResp>()
            .await
            .unwrap();
        assert!(p1.ok, "quorum write failed: {:?}", p1);

        // Stale epoch 1 write MUST be rejected by fencing!
        let p_stale = cli
            .post(format!("{}/raft/propose", lurl))
            .json(&ProposeReq {
                session_id: "s1".into(),
                exec_epoch: 1,
                key: "k1".into(),
                value: "stale".into(),
            })
            .send()
            .await
            .unwrap()
            .json::<ProposeResp>()
            .await
            .unwrap();
        assert!(!p_stale.ok);
        assert!(p_stale.error.unwrap_or_default().contains("StaleExecEpoch"));

        // Linearizable quorum read MUST return v1
        let r1 = cli
            .post(format!("{}/raft/read", lurl))
            .json(&ReadReq { key: "k1".into() })
            .send()
            .await
            .unwrap()
            .json::<ReadResp>()
            .await
            .unwrap();
        assert!(r1.ok);
        assert_eq!(r1.value.as_deref(), Some("v1"));

        // Verify disk persistence on SQLite WAL
        tokio::time::sleep(Duration::from_millis(200)).await;
        for id in 0..3 {
            let store = RaftDiskStore::open(&tmp.join(format!("node_{}.sqlite", id))).unwrap();
            let recovered = store.load_node(id).unwrap();
            assert_eq!(recovered.kv.get("k1").map(|s| s.as_str()), Some("v1"));
        }

        for h in handles {
            h.abort();
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
