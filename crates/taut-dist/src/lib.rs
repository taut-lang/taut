pub mod agent;
pub mod agent_tools;
pub mod authority;
pub mod channels;
pub mod llm;
pub mod openai_responses;
pub mod raft_authority;
pub mod raft_net;
pub mod raft_substrate;
pub mod sandbox;
pub mod server;
pub mod sync_kernel;
pub mod worker;

use authority::{AuthorityStore, FencingError};
use serde::{Deserialize, Serialize};
use std::path::Path;
use std::sync::Arc;
use sync_kernel::{ChannelDeliveryStats, MuxFrame, UniversalSyncKernel};
use taut_verify::{DistributedAppManifest, TraceEvent, verify_runtime_trace};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QualificationSummary {
    pub single_executor_hard_fenced: bool,
    pub stale_proxy_rejections: usize,
    pub stale_storage_commit_rejected: bool,
    pub interrupt_opened_new_branch: i64,
    pub zero_cross_branch_pollution: bool,
    pub late_receipt_preserved_for_audit: usize,
    pub steer_applied_safely: bool,
    pub followup_promoted_and_completed: bool,
    pub zero_db_writes_per_token: bool,
    pub anti_join_zero_duplicate_bubbles: bool,
    pub trace_refinement_passed: bool,
    pub trace_events_verified: usize,
    pub web_coalesce_ms: u64,
    pub channel_stats: Vec<ChannelDeliveryStats>,
}

/// End-to-End Automated Distributed Qualification Suite:
/// Proves ALL core guarantees live on real SQLite + Async Multi-Worker + Fenced Proxy + MuxStream!
pub async fn run_distributed_qualification(
    manifest: DistributedAppManifest,
) -> Result<QualificationSummary, String> {
    let store = AuthorityStore::open(Path::new(":memory:"))?;
    let kernel = Arc::new(UniversalSyncKernel::new(store, manifest));
    let mut mux_rx = kernel.mux_tx.subscribe();

    // 1. Send initial message -> Worker 1 claims Epoch 1 on Branch 1
    kernel.authority.send_message("main", "m1", "initial task")?;
    let slice_w1 = kernel
        .authority
        .claim_slice("main", "worker-1", false)?
        .expect("worker-1 should claim slice");
    kernel.record_trace(TraceEvent::ClaimSlice {
        session_id: slice_w1.session_id.clone(),
        worker_id: slice_w1.worker_id.clone(),
        branch_id: slice_w1.branch_id,
        exec_epoch: slice_w1.exec_epoch,
    });
    assert_eq!(slice_w1.exec_epoch, 1);
    assert_eq!(slice_w1.branch_id, 1);

    // Worker 1 emits first token safely on Epoch 1 (0 DB writes!)
    kernel
        .proxy_emit_token(&slice_w1, 1, "Part1 ")
        .map_err(|e| e.to_string())?;

    // 2. Competing Worker 2 takes over (Epoch advances 1 -> 2)!
    let slice_w2 = kernel
        .authority
        .claim_slice("main", "worker-2", true)?
        .expect("worker-2 takeover");
    kernel.record_trace(TraceEvent::ClaimSlice {
        session_id: slice_w2.session_id.clone(),
        worker_id: slice_w2.worker_id.clone(),
        branch_id: slice_w2.branch_id,
        exec_epoch: slice_w2.exec_epoch,
    });
    assert_eq!(slice_w2.exec_epoch, 2);

    // 3. Stale Worker 1 tries BOTH Proxy emission AND Storage commit -> BOTH MUST BE HARD FENCED!
    let proxy_err = kernel.proxy_emit_token(&slice_w1, 2, "stale token");
    assert!(matches!(proxy_err, Err(FencingError::StaleEpoch { expected: 1, actual: 2 })));
    let commit_err = kernel.authority.commit_turn_fenced(&slice_w1, "stale commit");
    let stale_storage_commit_rejected =
        matches!(commit_err, Err(FencingError::StaleEpoch { expected: 1, actual: 2 }));
    assert!(stale_storage_commit_rejected);
    kernel.record_trace(TraceEvent::StorageCommitRejectedStale {
        session_id: "main".into(),
        worker_epoch: slice_w1.exec_epoch,
        auth_epoch: 2,
    });

    // Late receipt from stale Worker 1 is still preserved in ReceiptPort for audit!
    kernel.authority.append_late_receipt(
        "att_stale_w1",
        "main",
        slice_w1.branch_id,
        slice_w1.exec_epoch,
        "fenced_late_fact",
        "usage=12tok",
    )?;
    kernel.record_trace(TraceEvent::LateReceiptAudit {
        session_id: "main".into(),
        branch_id: slice_w1.branch_id,
        exec_epoch: slice_w1.exec_epoch,
    });

    // 4. Enqueue P0 Steer AND P1 Followup while Worker 2 is executing, then trigger Branch-Aware INTERRUPT!
    kernel.authority.enqueue_steer("main", "old_steer", "old steer to supersede")?;
    kernel.authority.enqueue_followup("main", "keep_follow", "follow up after interrupt")?;

    let int_out = kernel
        .authority
        .interrupt("main", "cmd_int_1", "switched topic")
        .map_err(|e| e.to_string())?;
    kernel.record_trace(TraceEvent::Interrupt {
        session_id: "main".into(),
        new_branch: int_out.new_branch,
        new_epoch: int_out.new_epoch,
    });
    assert_eq!(int_out.new_branch, 2);
    assert_eq!(int_out.superseded_steers, 1);
    assert_eq!(int_out.preserved_followups, 1);

    // Stale Worker 2 (Epoch 2, Branch 1) is now ALSO hard-fenced by Interrupt (Epoch 3, Branch 2)!
    assert!(matches!(
        kernel.proxy_emit_token(&slice_w2, 1, "old branch token"),
        Err(FencingError::StaleEpoch { expected: 2, actual: 3 })
    ));

    // 5. New Worker 3 claims Branch 2, receives a NEW P0 Steer mid-run, finishes, AND promotes P1 Followup!
    let slice_w3 = kernel
        .authority
        .claim_slice("main", "worker-3", false)?
        .expect("worker-3 claims branch 2");
    kernel.record_trace(TraceEvent::ClaimSlice {
        session_id: slice_w3.session_id.clone(),
        worker_id: slice_w3.worker_id.clone(),
        branch_id: slice_w3.branch_id,
        exec_epoch: slice_w3.exec_epoch,
    });
    assert_eq!(slice_w3.branch_id, 2);
    assert_eq!(slice_w3.exec_epoch, 4);

    kernel.authority.enqueue_steer("main", "new_steer", "stay concise")?;
    let committed = kernel.drive_claimed_slice(slice_w3, 1).await?;
    assert!(committed);

    // Run promoted P1 Followup to completion!
    let ran_followup = kernel.run_worker_once("main", "worker-3", 1).await?;
    assert!(ran_followup);

    // 6. Inspect final authoritative view & Anti-Join invariant & channel stats
    let snap_frame = kernel.build_snapshot_frame("main")?;
    let (view, anti_join_ok) = match snap_frame {
        MuxFrame::Snapshot {
            view, live_bubble, ..
        } => (view, live_bubble.is_none()),
        _ => unreachable!(),
    };

    // Check zero cross-branch pollution: NO turn from branch 1 ("initial task") appears in branch 2 history!
    let zero_cross_branch_pollution = view.history.iter().all(|t| t.branch_id == 2)
        && !view.history.iter().any(|t| t.content.contains("initial task"));
    let steer_applied_safely = view
        .history
        .iter()
        .any(|t| t.role == "assistant" && t.content.contains("[STEERED: stay concise]"));
    let followup_promoted_and_completed = view
        .history
        .iter()
        .any(|t| t.role == "assistant" && t.content.contains("follow up after interrupt"));

    // Drain mux frames to confirm streaming worked
    let mut saw_delta = false;
    while let Ok(f) = mux_rx.try_recv() {
        if matches!(f, MuxFrame::Delta { .. }) {
            saw_delta = true;
        }
    }
    assert!(saw_delta);

    let channel_stats: Vec<ChannelDeliveryStats> = kernel
        .channel_stats
        .lock()
        .unwrap()
        .values()
        .cloned()
        .collect();

    // Verify Dead-Stream Elimination for non-editable channel (Email)
    for cs in &channel_stats {
        if cs.dead_stream_eliminated {
            assert_eq!(
                cs.token_events_received, 0,
                "dead-stream-eliminated channel `{}` must receive 0 token events!",
                cs.channel_id
            );
        }
    }

    // Verify Runtime Trace Refinement against formal protocol invariants!
    let trace_rep = verify_runtime_trace(&kernel.snapshot_trace());
    if !trace_rep.ok {
        return Err(format!(
            "runtime trace refinement failed: {:?}",
            trace_rep.violations
        ));
    }

    Ok(QualificationSummary {
        single_executor_hard_fenced: true,
        stale_proxy_rejections: *kernel.fenced_proxy_rejections.lock().unwrap(),
        stale_storage_commit_rejected,
        interrupt_opened_new_branch: int_out.new_branch,
        zero_cross_branch_pollution,
        late_receipt_preserved_for_audit: view.late_audit_receipts,
        steer_applied_safely,
        followup_promoted_and_completed,
        zero_db_writes_per_token: *kernel.db_token_writes.lock().unwrap() == 0,
        anti_join_zero_duplicate_bubbles: anti_join_ok,
        trace_refinement_passed: trace_rep.ok,
        trace_events_verified: trace_rep.events_checked,
        web_coalesce_ms: kernel.web_coalesce_ms(),
        channel_stats,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_verify::{
        ResolvedStreamSpec, ResolvedSubscriberSpec, ResolvedViewSpec, SyncArchetypeKind,
    };

    #[tokio::test]
    async fn full_distributed_qualification_passes() {
        let manifest = DistributedAppManifest {
            partitioned_entities: vec!["AgentSession".into()],
            streams: vec![ResolvedStreamSpec {
                name: "ActiveTurnStream".into(),
                durability: "Volatile".into(),
                db_writes_per_delta: 0,
                slow_consumer_policy: "DropAndResync".into(),
            }],
            views: vec![ResolvedViewSpec {
                name: "SessionMsgList".into(),
                sync_id: "session.msg_list".into(),
                archetype: SyncArchetypeKind::FencedIncremental,
                max_items: 50,
                max_payload_bytes: 16 * 1024 * 1024,
                max_frame_bytes: 4 * 1024 * 1024,
                journal_budget_bytes: Some(16 * 1024 * 1024),
                bounded_reset: true,
                uses_anti_join_overlay: true,
            }],
            subscribers: vec![
                ResolvedSubscriberSpec {
                    name: "SessionChatStore".into(),
                    kind: "client".into(),
                    channel_id: None,
                    bound_view: "SessionMsgList".into(),
                    coalesce_ms: Some(33),
                    throttle_ms: None,
                    split_bytes: None,
                    debounce_cards_ms: Some(100),
                    dead_stream_eliminated: false,
                    persist_overlay_forbidden: true,
                },
                ResolvedSubscriberSpec {
                    name: "OutboundChannelSink_telegram".into(),
                    kind: "channel".into(),
                    channel_id: Some("telegram".into()),
                    bound_view: "SessionMsgList".into(),
                    coalesce_ms: None,
                    throttle_ms: Some(1200),
                    split_bytes: Some(4096),
                    debounce_cards_ms: None,
                    dead_stream_eliminated: false,
                    persist_overlay_forbidden: true,
                },
                ResolvedSubscriberSpec {
                    name: "OutboundChannelSink_email".into(),
                    kind: "channel".into(),
                    channel_id: Some("email".into()),
                    bound_view: "SessionMsgList".into(),
                    coalesce_ms: None,
                    throttle_ms: None,
                    split_bytes: None,
                    debounce_cards_ms: None,
                    dead_stream_eliminated: true,
                    persist_overlay_forbidden: true,
                },
            ],
        };
        let summary = run_distributed_qualification(manifest).await.unwrap();
        assert!(summary.single_executor_hard_fenced);
        assert!(summary.stale_proxy_rejections >= 2);
        assert!(summary.zero_cross_branch_pollution);
        assert!(summary.steer_applied_safely);
        assert!(summary.followup_promoted_and_completed);
        assert!(summary.zero_db_writes_per_token);
        assert!(summary.anti_join_zero_duplicate_bubbles);
        assert!(summary.trace_refinement_passed);
        assert!(summary.trace_events_verified >= 10);
    }

    #[test]
    fn fabric_sandbox_and_journal_410_reset_work() {
        let sb = sandbox::run_fenced_sandbox(
            "main",
            2,
            "check sandbox",
            std::time::Duration::from_secs(3),
        )
        .unwrap();
        assert_eq!(sb.exit_code, 0);
        assert!(sb.stdout.contains("epoch=2"));
        assert!(sb.child_pid > 0);

        let store = AuthorityStore::open(Path::new(":memory:")).unwrap();
        store.send_message("main", "m1", "first").unwrap();
        let s1 = store.claim_slice("main", "w1", false).unwrap().unwrap();
        store.commit_turn_fenced(&s1, "reply1").unwrap();
        store.send_message("main", "m2", "second").unwrap();
        let s2 = store.claim_slice("main", "w1", false).unwrap().unwrap();
        store.commit_turn_fenced(&s2, "reply2").unwrap();

        let (floor, head) = store.gc_journal_floor("main", 1).unwrap();
        assert!(floor >= 2 && head >= floor);
        match store.sync_since("main", 0).unwrap() {
            authority::SyncSinceResult::ResetRequired { floor_seq, .. } => {
                assert_eq!(floor_seq, floor);
            }
            other => panic!("expected 410 ResetRequired, got {:?}", other),
        }
        match store.sync_since("main", floor).unwrap() {
            authority::SyncSinceResult::Incremental { .. } => {}
            other => panic!("expected Incremental catchup, got {:?}", other),
        }
    }

    #[tokio::test]
    async fn live_openai_sse_stream_and_webhook_channels_work_end_to_end() {
        let llm_addr = llm::spawn_mock_openai_sse_server(vec![
            "Taut ".into(),
            "streams ".into(),
            "verified ".into(),
            "tokens ".into(),
            "safely!!".into(),
        ])
        .await
        .unwrap();
        let (wh_addr, wh_events) = channels::spawn_mock_webhook_receiver().await.unwrap();

        let manifest = DistributedAppManifest {
            partitioned_entities: vec!["AgentSession".into()],
            streams: vec![],
            views: vec![ResolvedViewSpec {
                name: "SessionMsgList".into(),
                sync_id: "session.msg_list".into(),
                archetype: SyncArchetypeKind::FencedIncremental,
                max_items: 50,
                max_payload_bytes: 16 * 1024 * 1024,
                max_frame_bytes: 4 * 1024 * 1024,
                journal_budget_bytes: Some(16 * 1024 * 1024),
                bounded_reset: true,
                uses_anti_join_overlay: true,
            }],
            subscribers: vec![
                ResolvedSubscriberSpec {
                    name: "OutboundChannelSink_telegram".into(),
                    kind: "channel".into(),
                    channel_id: Some("telegram".into()),
                    bound_view: "SessionMsgList".into(),
                    coalesce_ms: None,
                    throttle_ms: Some(1200),
                    split_bytes: Some(18), // Force multi-chunk split verification!
                    debounce_cards_ms: None,
                    dead_stream_eliminated: false,
                    persist_overlay_forbidden: true,
                },
                ResolvedSubscriberSpec {
                    name: "OutboundChannelSink_email".into(),
                    kind: "channel".into(),
                    channel_id: Some("email".into()),
                    bound_view: "SessionMsgList".into(),
                    coalesce_ms: None,
                    throttle_ms: None,
                    split_bytes: None,
                    debounce_cards_ms: None,
                    dead_stream_eliminated: true,
                    persist_overlay_forbidden: true,
                },
            ],
        };

        let wh = channels::ChannelWebhookAdapter::new(&wh_addr, manifest.subscribers.clone());
        let store = AuthorityStore::open(Path::new(":memory:")).unwrap();
        let kernel = UniversalSyncKernel::new(store, manifest);
        kernel.authority.send_message("main", "llm_1", "hello llm").unwrap();
        let slice = kernel.authority.claim_slice("main", "w-llm", false).unwrap().unwrap();
        kernel.record_trace(TraceEvent::ClaimSlice {
            session_id: slice.session_id.clone(),
            worker_id: slice.worker_id.clone(),
            branch_id: slice.branch_id,
            exec_epoch: slice.exec_epoch,
        });

        let llm_cfg = llm::LlmConfig {
            base_addr: llm_addr,
            path: "/v1/chat/completions".into(),
            api_key: None,
            model: "taut-mock".into(),
        };
        let committed = kernel
            .drive_claimed_slice_with_llm(slice, Some(&llm_cfg), Some(&wh), 0)
            .await
            .unwrap();
        assert!(committed);
        assert_eq!(*kernel.db_token_writes.lock().unwrap(), 0);
        assert!(verify_runtime_trace(&kernel.snapshot_trace()).ok);

        let evs = wh_events.lock().unwrap().clone();
        // Email dead-stream elimination: 0 draft_edit events, 1 final_send event!
        let email_drafts = evs
            .iter()
            .filter(|e| e.channel_id == "email" && e.mode == "draft_edit")
            .count();
        let email_finals = evs
            .iter()
            .filter(|e| e.channel_id == "email" && e.mode == "final_send")
            .count();
        assert_eq!(email_drafts, 0);
        assert_eq!(email_finals, 1);
        // Telegram: throttled to 1 draft_edit + chunk-split final_send (37 bytes / 18 = 3 chunks)!
        let tg_drafts = evs
            .iter()
            .filter(|e| e.channel_id == "telegram" && e.mode == "draft_edit")
            .count();
        let tg_final_chunks = evs
            .iter()
            .filter(|e| e.channel_id == "telegram" && e.mode == "final_send")
            .count();
        assert_eq!(tg_drafts, 1);
        assert_eq!(tg_final_chunks, 3);
    }

    #[tokio::test]
    async fn agent_toolkit_shell_file_ops_and_workspace_guard_work() {
        let tmp = std::env::temp_dir().join(format!("taut_agent_tools_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let tk = agent_tools::AgentToolkit::new(tmp.clone(), false);

        // 1. write_file
        let w = tk
            .execute(
                "write_file",
                r#"{"path":"hello.txt","content":"line1\nhello taut\nline3\n"}"#,
            )
            .await;
        assert!(w.ok, "write_file failed: {:?}", w);

        // 2. edit_file
        let e = tk
            .execute(
                "edit_file",
                r#"{"path":"hello.txt","target":"hello taut","replacement":"verified taut"}"#,
            )
            .await;
        assert!(e.ok, "edit_file failed: {:?}", e);

        // 3. read_file
        let r = tk.execute("read_file", r#"{"path":"hello.txt"}"#).await;
        assert!(r.ok && r.output_json.contains("verified taut"));

        // 4. grep_search & list_dir
        let g = tk.execute("grep_search", r#"{"query":"verified taut"}"#).await;
        assert!(g.ok && g.output_json.contains("hello.txt:2:"));
        let l = tk.execute("list_dir", r#"{}"#).await;
        assert!(l.ok && l.output_json.contains("hello.txt"));

        // 5. shell
        let shell_cmd = if cfg!(windows) {
            r#"{"command":"type hello.txt"}"#
        } else {
            r#"{"command":"wc -l < hello.txt"}"#
        };
        let s = tk.execute("shell", shell_cmd).await;
        assert!(s.ok && s.output_json.contains("3"), "shell failed: {:?}", s);

        // 6. Workspace escape guard MUST reject `../` traversal!
        let esc = tk.execute("read_file", r#"{"path":"../../etc/passwd"}"#).await;
        assert!(!esc.ok && esc.output_json.contains("escapes workspace root"));

        // 7. Dotenv parser handles unquoted `Name <email>` safely
        let mut map = std::collections::BTreeMap::new();
        openai_responses::parse_dotenv_into(
            "OPENAI_API_KEY=sk-test-123\nDAST_AUTH_EMAIL_FROM=DastAI <login@auth.dast.ai>\n",
            &mut map,
        );
        assert_eq!(map.get("OPENAI_API_KEY").map(|s| s.as_str()), Some("sk-test-123"));

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn journal_monotonicity_across_interrupt_and_followup_promotion() {
        let store = AuthorityStore::open(Path::new(":memory:")).unwrap();
        // 1. send_message -> journal seq 1
        store.send_message("sess-j", "m1", "first task").unwrap();
        let _s1 = store.claim_slice("sess-j", "w1", false).unwrap().unwrap();
        // Enqueue followup while executing, then interrupt!
        store
            .enqueue_followup("sess-j", "f1", "queued followup")
            .unwrap();
        // 2. interrupt -> MUST advance journal seq to 2 and record 'interrupt' entry
        store.interrupt("sess-j", "int1", "new topic").unwrap();

        let s2 = store.claim_slice("sess-j", "w2", false).unwrap().unwrap();
        assert_eq!(s2.branch_id, 2);
        // 3. commit_turn_fenced with promoted followup -> MUST advance journal seq to 3 (not overwrite 2!)
        let promoted = store.commit_turn_fenced(&s2, "reply on branch 2").unwrap();
        assert!(promoted.is_some());

        // 4. Complete promoted followup -> journal seq 4
        let s3 = store.claim_slice("sess-j", "w2", false).unwrap().unwrap();
        let promoted2 = store.commit_turn_fenced(&s3, "followup reply").unwrap();
        assert!(promoted2.is_none());

        match store.sync_since("sess-j", 0).unwrap() {
            authority::SyncSinceResult::Incremental {
                head_seq, entries, ..
            } => {
                assert_eq!(head_seq, 4);
                let kinds: Vec<&str> = entries.iter().map(|e| e.event_kind.as_str()).collect();
                let seqs: Vec<i64> = entries.iter().map(|e| e.seq).collect();
                assert_eq!(seqs, vec![1, 2, 3, 4], "journal seqs must be strictly contiguous");
                assert_eq!(
                    kinds,
                    vec!["send_message", "interrupt", "commit_turn", "commit_turn"],
                    "every state transition including interrupt and followup-promoting commit must be journaled"
                );
            }
            other => panic!("expected Incremental journal, got {:?}", other),
        }
    }

    #[test]
    fn worker_lease_expiry_auto_takeover_and_fenced_heartbeat() {
        let store = AuthorityStore::open(Path::new(":memory:")).unwrap();
        store.send_message("sess-l", "m1", "long task").unwrap();

        // Worker 1 claims at t=1000 with TTL=5000 (expires at 6000).
        let s1 = store
            .claim_slice_with_lease("sess-l", "w1", false, 5_000, 1_000)
            .unwrap()
            .expect("w1 claims");
        assert_eq!(s1.exec_epoch, 1);

        // At t=3000 (lease active), Worker 2 cannot take over without force.
        assert!(
            store
                .claim_slice_with_lease("sess-l", "w2", false, 5_000, 3_000)
                .unwrap()
                .is_none()
        );

        // Worker 1 renews lease at t=4000 -> new expiry 9000.
        let exp = store.renew_lease_fenced_at(&s1, 5_000, 4_000).unwrap();
        assert_eq!(exp, 9_000);
        assert!(
            store
                .claim_slice_with_lease("sess-l", "w2", false, 5_000, 7_000)
                .unwrap()
                .is_none()
        );

        // Worker 1 crashes -> at t=9500 (>= 9000), Worker 2 automatically takes over WITHOUT force!
        let s2 = store
            .claim_slice_with_lease("sess-l", "w2", false, 5_000, 9_500)
            .unwrap()
            .expect("w2 should auto-takeover expired lease");
        assert_eq!(s2.exec_epoch, 2);

        // Zombie Worker 1 is hard-fenced on BOTH heartbeat renewal and commit!
        assert!(matches!(
            store.renew_lease_fenced_at(&s1, 5_000, 9_600),
            Err(FencingError::StaleEpoch { expected: 1, actual: 2 })
        ));
        assert!(matches!(
            store.commit_turn_fenced(&s1, "zombie commit"),
            Err(FencingError::StaleEpoch { expected: 1, actual: 2 })
        ));
    }

    #[tokio::test]
    async fn bounded_trace_per_session_mux_auth_payload_limit_and_keepalive_pooling() {
        let manifest = DistributedAppManifest {
            partitioned_entities: vec!["AgentSession".into()],
            streams: vec![],
            views: vec![],
            subscribers: vec![],
        };
        let store = AuthorityStore::open(Path::new(":memory:")).unwrap();
        let kernel = Arc::new(UniversalSyncKernel::with_max_trace_events(
            store, manifest, 16,
        ));

        // 1. Bounded trace ring buffer prevents unbounded memory growth.
        for i in 0..50u64 {
            kernel.record_trace(TraceEvent::ProxyEmit {
                session_id: "alpha".into(),
                branch_id: 1,
                exec_epoch: 1,
                run_id: "r1".into(),
                seq: i,
            });
        }
        assert_eq!(kernel.snapshot_trace().len(), 16);

        // 2. Per-session broadcast isolation: traffic on `alpha` never leaks into `beta`.
        let mut rx_alpha = kernel.subscribe_session("alpha");
        let mut rx_beta = kernel.subscribe_session("beta");
        kernel.authority.send_message("alpha", "m1", "hi alpha").unwrap();
        kernel.publish_snapshot("alpha", None);
        assert!(rx_alpha.try_recv().is_ok());
        assert!(rx_beta.try_recv().is_err());

        // 3. HTTP server with Bearer token auth, 413 payload limit, multi-session routes & Keep-Alive RPC pooling.
        let addr = server::serve_http_with_config(
            kernel.clone(),
            "127.0.0.1:0",
            server::ServerConfig {
                enable_builtin_worker: false,
                auth_token: Some("wave1-secret".into()),
                max_connections: server::DEFAULT_MAX_CONNECTIONS,
            },
        )
        .await
        .unwrap();

        // Unauthenticated /rpc/claim -> 401
        let mut unauth = worker::HttpRpcClient::new(&addr, None);
        let (code, _) = unauth
            .call("POST", "/rpc/claim", r#"{"session_id":"alpha","worker_id":"w1"}"#)
            .await
            .unwrap();
        assert_eq!(code, 401);

        // Oversized Content-Length -> 413 without OOM allocation
        {
            use tokio::io::{AsyncReadExt, AsyncWriteExt};
            let mut raw = tokio::net::TcpStream::connect(&addr).await.unwrap();
            raw.write_all(
                b"POST /api/sessions/alpha/send HTTP/1.1\r\nHost: localhost\r\nContent-Length: 99999999\r\nConnection: close\r\n\r\n",
            )
            .await
            .unwrap();
            let mut resp = Vec::new();
            raw.read_to_end(&mut resp).await.unwrap();
            let resp_s = String::from_utf8_lossy(&resp);
            assert!(resp_s.starts_with("HTTP/1.1 413 "), "expected 413, got {}", resp_s);
        }

        // Authenticated Keep-Alive RPC client reuses a SINGLE TCP socket across 40+ RPCs!
        let mut rpc = worker::HttpRpcClient::new(&addr, Some("wave1-secret".into()));
        let (sc, _) = rpc
            .call(
                "POST",
                "/api/sessions/beta/send",
                r#"{"client_msg_id":"b1","text":"hello beta"}"#,
            )
            .await
            .unwrap();
        assert_eq!(sc, 200);

        let (cc, cbody) = rpc
            .call(
                "POST",
                "/rpc/claim",
                r#"{"session_id":"beta","worker_id":"w-pooled","lease_ttl_ms":10000}"#,
            )
            .await
            .unwrap();
        assert_eq!(cc, 200);
        let slice: authority::ExecSlice = serde_json::from_str(&cbody).unwrap();

        let (hbc, _) = rpc
            .call(
                "POST",
                "/rpc/heartbeat",
                &serde_json::json!({"slice": slice, "lease_ttl_ms": 10000}).to_string(),
            )
            .await
            .unwrap();
        assert_eq!(hbc, 200);

        for seq in 1..=40u64 {
            let req = serde_json::json!({"slice": slice, "seq": seq, "delta": "tok "}).to_string();
            let (pc, _) = rpc.call("POST", "/rpc/proxy/token", &req).await.unwrap();
            assert_eq!(pc, 200);
        }

        let (cmc, _) = rpc
            .call(
                "POST",
                "/rpc/commit",
                &serde_json::json!({"slice": slice, "assistant_text": "done beta"}).to_string(),
            )
            .await
            .unwrap();
        assert_eq!(cmc, 200);
        assert_eq!(
            rpc.connects, 1,
            "expected all {} RPCs to reuse 1 persistent keep-alive TCP connection, got {} connects",
            rpc.requests, rpc.connects
        );
        assert!(rpc.requests >= 44);
    }

    #[tokio::test]
    async fn wal_file_concurrent_multi_session_throughput_and_zero_contention() {
        let tmp_db = std::env::temp_dir().join(format!(
            "taut_dist_wal_concurrent_{}.sqlite",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&tmp_db);
        let _ = std::fs::remove_file(tmp_db.with_extension("sqlite-wal"));
        let _ = std::fs::remove_file(tmp_db.with_extension("sqlite-shm"));

        let store = AuthorityStore::open(&tmp_db).unwrap();
        assert!(
            store.has_dedicated_wal_reader(),
            "file-backed WAL store must open dedicated read-only connection"
        );
        let manifest = DistributedAppManifest {
            partitioned_entities: vec!["AgentSession".into()],
            streams: vec![],
            views: vec![],
            subscribers: vec![],
        };
        let kernel = Arc::new(UniversalSyncKernel::new(store, manifest));
        let addr = server::serve_http_with_config(
            kernel.clone(),
            "127.0.0.1:0",
            server::ServerConfig {
                enable_builtin_worker: false,
                auth_token: None,
                max_connections: server::DEFAULT_MAX_CONNECTIONS,
            },
        )
        .await
        .unwrap();

        let started = std::time::Instant::now();
        let mut handles = Vec::new();
        for s_idx in 0..8usize {
            let addr_c = addr.clone();
            handles.push(tokio::spawn(async move {
                let sid = format!("sess_{}", s_idx);
                let mut rpc = worker::HttpRpcClient::new(&addr_c, None);
                let (c1, _) = rpc
                    .call(
                        "POST",
                        &format!("/api/sessions/{}/send", sid),
                        &serde_json::json!({"client_msg_id": format!("m_{}", s_idx), "text": format!("job {}", s_idx)}).to_string(),
                    )
                    .await
                    .unwrap();
                assert_eq!(c1, 200);

                let (c2, claim_body) = rpc
                    .call(
                        "POST",
                        "/rpc/claim",
                        &serde_json::json!({"session_id": sid, "worker_id": format!("w_{}", s_idx)}).to_string(),
                    )
                    .await
                    .unwrap();
                assert_eq!(c2, 200);
                let slice: authority::ExecSlice = serde_json::from_str(&claim_body).unwrap();

                for seq in 1..=20u64 {
                    let (cp, _) = rpc
                        .call(
                            "POST",
                            "/rpc/proxy/token",
                            &serde_json::json!({"slice": slice, "seq": seq, "delta": "x"}).to_string(),
                        )
                        .await
                        .unwrap();
                    assert_eq!(cp, 200);
                }

                let (cc, _) = rpc
                    .call(
                        "POST",
                        "/rpc/commit",
                        &serde_json::json!({"slice": slice, "assistant_text": format!("ok_{}", s_idx)}).to_string(),
                    )
                    .await
                    .unwrap();
                assert_eq!(cc, 200);

                let (cs, sync_body) = rpc
                    .call("GET", &format!("/api/sessions/{}/sync?since_seq=0", sid), "")
                    .await
                    .unwrap();
                assert_eq!(cs, 200);
                assert!(sync_body.contains(&format!("ok_{}", s_idx)));
                assert_eq!(rpc.connects, 1, "client {} must reuse 1 keep-alive connection", s_idx);
                rpc.requests
            }));
        }

        let mut total_rpcs = 0usize;
        for h in handles {
            total_rpcs += h.await.unwrap();
        }
        let elapsed_ms = started.elapsed().as_millis().max(1);
        assert!(total_rpcs >= 8 * 24);
        assert!(
            elapsed_ms < 5_000,
            "8 concurrent WAL sessions ({} RPCs) took too long: {}ms",
            total_rpcs,
            elapsed_ms
        );

        let _ = std::fs::remove_file(&tmp_db);
        let _ = std::fs::remove_file(tmp_db.with_extension("sqlite-wal"));
        let _ = std::fs::remove_file(tmp_db.with_extension("sqlite-shm"));
    }

    #[tokio::test]
    async fn background_heartbeat_guard_keeps_long_lease_alive_and_detects_fencing() {
        let store = AuthorityStore::open(std::path::Path::new(":memory:")).unwrap();
        let manifest = DistributedAppManifest {
            partitioned_entities: vec!["AgentSession".into()],
            streams: vec![],
            views: vec![],
            subscribers: vec![],
        };
        let kernel = Arc::new(sync_kernel::UniversalSyncKernel::new(store.clone(), manifest));
        let addr = server::serve_http_with_config(
            kernel.clone(),
            "127.0.0.1:0",
            server::ServerConfig {
                enable_builtin_worker: false,
                auth_token: None,
                max_connections: 32,
            },
        )
        .await
        .unwrap();

        store.send_message("sess-hb", "m1", "long llm turn").unwrap();
        let slice = store
            .claim_slice_with_lease("sess-hb", "worker-long", false, 300, authority::now_unix_ms())
            .unwrap()
            .expect("claim short-TTL slice");

        // Start background heartbeat renewing every 70ms (for a 300ms TTL).
        let guard = worker::LeaseHeartbeatGuard::start_http(
            &addr,
            None,
            slice.clone(),
            300,
            std::time::Duration::from_millis(70),
        );

        // Sleep 520ms (> 1.7x the initial 300ms TTL): lease MUST stay alive so peer cannot steal!
        tokio::time::sleep(std::time::Duration::from_millis(520)).await;
        assert!(!guard.is_fenced(), "active worker must not be fenced");
        let stolen = store
            .claim_slice_with_lease("sess-hb", "worker-peer", false, 300, authority::now_unix_ms())
            .unwrap();
        assert!(
            stolen.is_none(),
            "peer worker MUST NOT steal lease kept alive by background heartbeat"
        );

        // Interrupt session (bumps exec_epoch) -> background heartbeat MUST detect 409 fencing!
        store
            .interrupt("sess-hb", "int-hb", "cancel long turn")
            .unwrap();
        for _ in 0..20 {
            if guard.is_fenced() {
                break;
            }
            tokio::time::sleep(std::time::Duration::from_millis(40)).await;
        }
        assert!(
            guard.is_fenced(),
            "background heartbeat guard must observe 409 fencing after interrupt"
        );
        drop(guard);
    }

    #[tokio::test]
    async fn server_enforces_max_connections_limit_with_503_and_releases_permits() {
        use tokio::io::AsyncReadExt;
        let store = AuthorityStore::open(std::path::Path::new(":memory:")).unwrap();
        let manifest = DistributedAppManifest {
            partitioned_entities: vec!["AgentSession".into()],
            streams: vec![],
            views: vec![],
            subscribers: vec![],
        };
        let kernel = Arc::new(sync_kernel::UniversalSyncKernel::new(store, manifest));
        let addr = server::serve_http_with_config(
            kernel,
            "127.0.0.1:0",
            server::ServerConfig {
                enable_builtin_worker: false,
                auth_token: None,
                max_connections: 2,
            },
        )
        .await
        .unwrap();

        // Hold both permits with 2 live keep-alive HTTP connections.
        let mut c1 = worker::HttpRpcClient::new(&addr, None);
        let mut c2 = worker::HttpRpcClient::new(&addr, None);
        assert_eq!(
            c1.call("GET", "/api/sessions/s1/sync?since_seq=0", "")
                .await
                .unwrap()
                .0,
            200
        );
        assert_eq!(
            c2.call("GET", "/api/sessions/s2/sync?since_seq=0", "")
                .await
                .unwrap()
                .0,
            200
        );

        // 3rd concurrent connection MUST immediately receive 503 Service Unavailable!
        let mut c3 = tokio::net::TcpStream::connect(&addr).await.unwrap();
        let mut resp = String::new();
        c3.read_to_string(&mut resp).await.unwrap();
        assert!(
            resp.starts_with("HTTP/1.1 503") && resp.contains("too many concurrent connections"),
            "expected 503 overload response, got: {}",
            resp
        );

        // Close c1 -> EOF exits handle_conn immediately -> permit is released -> next request succeeds!
        drop(c1);
        let mut ok_after_release = false;
        for _ in 0..20 {
            let mut rpc = worker::HttpRpcClient::new(&addr, None);
            if let Ok((200, _)) = rpc.call("GET", "/api/sessions/s1/sync?since_seq=0", "").await {
                ok_after_release = true;
                break;
            }
            tokio::time::sleep(std::time::Duration::from_millis(25)).await;
        }
        assert!(ok_after_release, "server must accept requests once a connection closes");
        drop(c2);
    }
}
