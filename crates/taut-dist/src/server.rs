use crate::authority::{DEFAULT_LEASE_TTL_MS, ExecSlice, SyncSinceResult};
use crate::sync_kernel::{MuxFrame, UniversalSyncKernel};
use std::sync::Arc;
use std::time::Duration;
use taut_verify::{TraceEvent, verify_runtime_trace};
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};
use tokio::net::{TcpListener, TcpStream};

/// Hard cap on incoming HTTP request bodies to prevent single-header OOM DoS.
pub const MAX_HTTP_BODY_BYTES: usize = 4 * 1024 * 1024;
/// Default maximum concurrent HTTP/SSE connections accepted by the gateway.
pub const DEFAULT_MAX_CONNECTIONS: usize = 512;
/// Per-request read timeout on idle/slow keep-alive connections.
const HTTP_READ_TIMEOUT: Duration = Duration::from_secs(15);
/// Per-frame write timeout on SSE connections so wedged peers cannot leak tasks forever.
const SSE_WRITE_TIMEOUT: Duration = Duration::from_secs(10);

#[derive(Debug, Clone)]
pub struct ServerConfig {
    pub enable_builtin_worker: bool,
    /// Optional Bearer token required for `/rpc/*` and `/api/admin/*` endpoints.
    /// Defaults to `TAUT_DIST_AUTH_TOKEN` environment variable when non-empty.
    pub auth_token: Option<String>,
    /// Maximum concurrent HTTP/SSE connections; excess connections receive `503 Service Unavailable`.
    pub max_connections: usize,
}

impl ServerConfig {
    pub fn from_env(enable_builtin_worker: bool) -> Self {
        let auth_token = std::env::var("TAUT_DIST_AUTH_TOKEN")
            .ok()
            .filter(|s| !s.is_empty());
        let max_connections = std::env::var("TAUT_DIST_MAX_CONNECTIONS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or(DEFAULT_MAX_CONNECTIONS);
        Self {
            enable_builtin_worker,
            auth_token,
            max_connections,
        }
    }
}

async fn run_blocking<T, F>(f: F) -> Result<T, Box<dyn std::error::Error + Send + Sync>>
where
    T: Send + 'static,
    F: FnOnce() -> T + Send + 'static,
{
    tokio::task::spawn_blocking(f)
        .await
        .map_err(|e| format!("blocking sqlite task failed: {}", e).into())
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn parse_session_route(path: &str) -> Option<(&str, &str)> {
    let rest = path.strip_prefix("/api/sessions/")?;
    let path_only = rest.split('?').next().unwrap_or(rest);
    let (sid, action) = path_only.split_once('/')?;
    if sid.is_empty() || sid.len() > 128 {
        return None;
    }
    Some((sid, action))
}

fn query_param<'a>(path: &'a str, key: &str) -> Option<&'a str> {
    let (_, query) = path.split_once('?')?;
    for pair in query.split('&') {
        if let Some((k, v)) = pair.split_once('=')
            && k == key
        {
            return Some(v);
        }
    }
    None
}

/// Minimal HTTP/1.1 (Keep-Alive) + Unified Multiplexed SSE Gateway (`GET /api/client/stream`)
/// + live Web UI demonstrating compiled `coalesce_window(33ms)` frame batching & Anti-Join overlay!
pub async fn serve_http(kernel: Arc<UniversalSyncKernel>, addr: &str) -> Result<String, String> {
    serve_http_with_options(kernel, addr, true).await
}

/// Start Authority HTTP/SSE/RPC server, optionally disabling the built-in in-process worker
/// so external `taut worker` OS processes drive execution via `/rpc/*`!
pub async fn serve_http_with_options(
    kernel: Arc<UniversalSyncKernel>,
    addr: &str,
    enable_builtin_worker: bool,
) -> Result<String, String> {
    serve_http_with_config(kernel, addr, ServerConfig::from_env(enable_builtin_worker)).await
}

pub async fn serve_http_with_config(
    kernel: Arc<UniversalSyncKernel>,
    addr: &str,
    config: ServerConfig,
) -> Result<String, String> {
    let listener = TcpListener::bind(addr).await.map_err(|e| e.to_string())?;
    let bound = listener.local_addr().map_err(|e| e.to_string())?.to_string();

    if config.enable_builtin_worker {
        let wk = kernel.clone();
        tokio::spawn(async move {
            loop {
                let target_sid = wk
                    .authority
                    .find_runnable_session(crate::authority::now_unix_ms())
                    .unwrap_or_else(|| "main".to_string());
                match wk.run_worker_once(&target_sid, "worker-auto-1", 40).await {
                    Ok(true) => continue,
                    _ => {
                        tokio::select! {
                            _ = wk.work_notify.notified() => {}
                            _ = tokio::time::sleep(Duration::from_millis(200)) => {}
                        }
                    }
                }
            }
        });
    }

    let auth_token = Arc::new(config.auth_token);
    let conn_sem = Arc::new(tokio::sync::Semaphore::new(config.max_connections.max(1)));
    tokio::spawn(async move {
        loop {
            if let Ok((mut stream, _)) = listener.accept().await {
                let _ = stream.set_nodelay(true);
                match conn_sem.clone().try_acquire_owned() {
                    Ok(permit) => {
                        let k = kernel.clone();
                        let tok = auth_token.clone();
                        tokio::spawn(async move {
                            let _permit = permit;
                            let _ = handle_conn(stream, k, tok).await;
                        });
                    }
                    Err(_) => {
                        tokio::spawn(async move {
                            let _ = tokio::time::timeout(
                                Duration::from_secs(2),
                                write_http(
                                    &mut stream,
                                    503,
                                    "application/json",
                                    r#"{"ok":false,"error":"too many concurrent connections"}"#,
                                    false,
                                ),
                            )
                            .await;
                        });
                    }
                }
            }
        }
    });

    Ok(bound)
}

async fn handle_conn(
    stream: TcpStream,
    kernel: Arc<UniversalSyncKernel>,
    auth_token: Arc<Option<String>>,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let mut reader = BufReader::new(stream);
    loop {
        let mut req_line = String::new();
        match tokio::time::timeout(HTTP_READ_TIMEOUT, reader.read_line(&mut req_line)).await {
            Ok(Ok(0)) | Err(_) => return Ok(()),
            Ok(Ok(_)) => {}
            Ok(Err(e)) => return Err(e.into()),
        }
        let parts: Vec<&str> = req_line.split_whitespace().collect();
        if parts.len() < 2 {
            return Ok(());
        }
        let method = parts[0].to_string();
        let path = parts[1].to_string();
        let http_ver = parts.get(2).copied().unwrap_or("HTTP/1.1");

        let mut content_len = 0usize;
        let mut auth_header: Option<String> = None;
        let mut keep_alive = http_ver.eq_ignore_ascii_case("HTTP/1.1");
        let mut header_count = 0usize;
        loop {
            let mut h = String::new();
            let n = tokio::time::timeout(HTTP_READ_TIMEOUT, reader.read_line(&mut h))
                .await
                .map_err(|_| "header read timeout")??;
            if n == 0 {
                return Ok(());
            }
            let trimmed = h.trim();
            if trimmed.is_empty() {
                break;
            }
            header_count += 1;
            if header_count > 128 {
                let sock = reader.get_mut();
                write_http(sock, 431, "text/plain", "too many headers", false).await?;
                return Ok(());
            }
            if let Some((k, v)) = trimmed.split_once(':') {
                let v = v.trim();
                if k.eq_ignore_ascii_case("content-length") {
                    content_len = v.parse().unwrap_or(usize::MAX);
                } else if k.eq_ignore_ascii_case("authorization") {
                    auth_header = Some(v.to_string());
                } else if k.eq_ignore_ascii_case("connection") {
                    if v.eq_ignore_ascii_case("close") {
                        keep_alive = false;
                    } else if v.eq_ignore_ascii_case("keep-alive") {
                        keep_alive = true;
                    }
                }
            }
        }

        if content_len > MAX_HTTP_BODY_BYTES {
            let sock = reader.get_mut();
            write_http(
                sock,
                413,
                "application/json",
                r#"{"ok":false,"error":"payload too large"}"#,
                false,
            )
            .await?;
            return Ok(());
        }

        let mut body = vec![0u8; content_len];
        if content_len > 0 {
            tokio::time::timeout(HTTP_READ_TIMEOUT, reader.read_exact(&mut body))
                .await
                .map_err(|_| "body read timeout")??;
        }
        let body_str = String::from_utf8_lossy(&body).to_string();

        // Enforce optional Bearer token authentication on privileged `/rpc/*` & `/api/admin/*` routes.
        if let Some(expected) = auth_token.as_deref()
            && (path.starts_with("/rpc/") || path.starts_with("/api/admin/"))
        {
            let provided = auth_header
                .as_deref()
                .and_then(|h| h.strip_prefix("Bearer ").or_else(|| h.strip_prefix("bearer ")))
                .unwrap_or("");
            if !constant_time_eq(provided.as_bytes(), expected.as_bytes()) {
                let sock = reader.get_mut();
                write_http(
                    sock,
                    401,
                    "application/json",
                    r#"{"ok":false,"error":"unauthorized"}"#,
                    keep_alive,
                )
                .await?;
                if !keep_alive {
                    return Ok(());
                }
                continue;
            }
        }

        if method == "GET" && path.starts_with("/api/client/stream") {
            let sid = query_param(&path, "session").unwrap_or("main").to_string();
            let mut sock = reader.into_inner();
            // Unified Multiplexed SSE: Subscribe BEFORE first authoritative read!
            let mut rx = kernel.subscribe_session(&sid);
            let k_init = kernel.clone();
            let sid_init = sid.clone();
            let initial = run_blocking(move || k_init.build_snapshot_frame(&sid_init)).await??;
            let hello = MuxFrame::Hello {
                conn_id: format!("conn_{}", std::process::id()),
                coalesce_ms: kernel.web_coalesce_ms(),
            };

            sock.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nCache-Control: no-cache\r\nConnection: keep-alive\r\n\r\n",
            )
            .await?;
            write_sse(&mut sock, &hello).await?;
            write_sse(&mut sock, &initial).await?;

            let mut hb = tokio::time::interval(Duration::from_secs(15));
            loop {
                tokio::select! {
                    msg = rx.recv() => {
                        match msg {
                            Ok(frame) => {
                                if write_sse(&mut sock, &frame).await.is_err() {
                                    break;
                                }
                            }
                            Err(tokio::sync::broadcast::error::RecvError::Lagged(_)) => {
                                let k_lag = kernel.clone();
                                let sid_lag = sid.clone();
                                if let Ok(Ok(snap)) = run_blocking(move || k_lag.build_snapshot_frame(&sid_lag)).await {
                                    if write_sse(&mut sock, &snap).await.is_err() { break; }
                                }
                            }
                            Err(_) => break,
                        }
                    }
                    _ = hb.tick() => {
                        let frame = MuxFrame::Heartbeat {
                            session_id: sid.clone(),
                            stream_id: None,
                            high_water_seq: 0,
                        };
                        if write_sse(&mut sock, &frame).await.is_err() { break; }
                    }
                }
            }
            return Ok(());
        }

        let sock = reader.get_mut();
        dispatch_http_request(sock, &kernel, &method, &path, &body_str, keep_alive).await?;
        if !keep_alive {
            return Ok(());
        }
    }
}

async fn dispatch_http_request(
    sock: &mut TcpStream,
    kernel: &Arc<UniversalSyncKernel>,
    method: &str,
    path: &str,
    body_str: &str,
    keep_alive: bool,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    if method == "GET" && path == "/" {
        let html = render_web_ui(kernel.web_coalesce_ms());
        write_http(sock, 200, "text/html; charset=utf-8", &html, keep_alive).await?;
        return Ok(());
    }

    if method == "GET" && path == "/taut_client_store.wasm" {
        let wasm_bytes = taut_wasm_client::compile_wasm_client_store(
            taut_wasm_client::WasmClientConfig {
                coalesce_ms: kernel.web_coalesce_ms() as u32,
                anti_join: kernel.uses_anti_join(),
                debounce_cards_ms: kernel.web_debounce_cards_ms() as u32,
            },
        );
        let conn_hdr = if keep_alive { "keep-alive" } else { "close" };
        let header = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/wasm\r\nContent-Length: {}\r\nConnection: {}\r\n\r\n",
            wasm_bytes.len(),
            conn_hdr
        );
        sock.write_all(header.as_bytes()).await?;
        sock.write_all(&wasm_bytes).await?;
        return Ok(());
    }

    if method == "GET" && path == "/api/manifest" {
        let json = serde_json::to_string_pretty(&kernel.manifest)?;
        write_http(sock, 200, "application/json", &json, keep_alive).await?;
        return Ok(());
    }

    if method == "GET" && path == "/api/channels" {
        let stats = kernel.channel_stats.lock().unwrap().clone();
        let json = serde_json::to_string_pretty(&stats)?;
        write_http(sock, 200, "application/json", &json, keep_alive).await?;
        return Ok(());
    }

    if method == "GET" && (path == "/api/state" || path.starts_with("/api/state?")) {
        let sid = query_param(path, "session").unwrap_or("main").to_string();
        let auth = kernel.authority.clone();
        let view = run_blocking(move || auth.read_session_view(&sid)).await??;
        let json = serde_json::to_string_pretty(&view)?;
        write_http(sock, 200, "application/json", &json, keep_alive).await?;
        return Ok(());
    }

    if method == "GET" && path == "/api/trace" {
        let report = verify_runtime_trace(&kernel.snapshot_trace());
        let json = serde_json::to_string_pretty(&report)?;
        write_http(sock, 200, "application/json", &json, keep_alive).await?;
        return Ok(());
    }

    if method == "POST" && path == "/api/admin/gc_floor" {
        let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
        let sid = v["session_id"].as_str().unwrap_or("main").to_string();
        let retain = v["retain_last"].as_i64().unwrap_or(1);
        let auth = kernel.authority.clone();
        let sid_q = sid.clone();
        let (floor, head) = run_blocking(move || auth.gc_journal_floor(&sid_q, retain)).await??;
        let resp =
            serde_json::json!({ "ok": true, "session_id": sid, "floor_seq": floor, "head_seq": head })
                .to_string();
        write_http(sock, 200, "application/json", &resp, keep_alive).await?;
        return Ok(());
    }

    // --- External Worker OS Process RPCs (Hard-Fenced, Keep-Alive Pooled, Non-Blocking SQLite!) ---
    if method == "POST" && path == "/rpc/claim" {
        let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
        let sid = v["session_id"].as_str().unwrap_or("main").to_string();
        let wid = v["worker_id"].as_str().unwrap_or("worker-ext").to_string();
        let force = v["force_takeover"].as_bool().unwrap_or(false);
        let lease_ttl_ms = v["lease_ttl_ms"].as_i64().unwrap_or(DEFAULT_LEASE_TTL_MS);
        let auth = kernel.authority.clone();
        let sid_q = sid.clone();
        let claimed = run_blocking(move || -> Result<Option<ExecSlice>, String> {
            auth.ensure_session(&sid_q)?;
            auth.claim_slice_with_lease(
                &sid_q,
                &wid,
                force,
                lease_ttl_ms,
                crate::authority::now_unix_ms(),
            )
        })
        .await??;
        if let Some(slice) = claimed {
            kernel.record_trace(TraceEvent::ClaimSlice {
                session_id: slice.session_id.clone(),
                worker_id: slice.worker_id.clone(),
                branch_id: slice.branch_id,
                exec_epoch: slice.exec_epoch,
            });
            let k_pub = kernel.clone();
            let sid_pub = sid.clone();
            let _ = run_blocking(move || k_pub.publish_snapshot(&sid_pub, None)).await;
            write_http(sock, 200, "application/json", &serde_json::to_string(&slice)?, keep_alive).await?;
        } else {
            write_http(sock, 204, "application/json", "", keep_alive).await?;
        }
        return Ok(());
    }

    if method == "POST" && path == "/rpc/heartbeat" {
        let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
        let slice: ExecSlice = serde_json::from_value(v["slice"].clone())?;
        let lease_ttl_ms = v["lease_ttl_ms"].as_i64().unwrap_or(DEFAULT_LEASE_TTL_MS);
        let auth = kernel.authority.clone();
        match run_blocking(move || auth.renew_lease_fenced(&slice, lease_ttl_ms)).await? {
            Ok(exp) => {
                let resp = serde_json::json!({ "ok": true, "lease_expires_at_ms": exp }).to_string();
                write_http(sock, 200, "application/json", &resp, keep_alive).await?;
            }
            Err(e) => {
                let err = serde_json::json!({ "ok": false, "error": e.to_string() }).to_string();
                write_http(sock, 409, "application/json", &err, keep_alive).await?;
            }
        }
        return Ok(());
    }

    if method == "POST" && path == "/rpc/proxy/token" {
        let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
        let slice: ExecSlice = serde_json::from_value(v["slice"].clone())?;
        let seq = v["seq"].as_u64().unwrap_or(1);
        let delta = v["delta"].as_str().unwrap_or("").to_string();
        let k = kernel.clone();
        match run_blocking(move || k.proxy_emit_token(&slice, seq, &delta)).await? {
            Ok(()) => write_http(sock, 200, "application/json", r#"{"ok":true}"#, keep_alive).await?,
            Err(e) => {
                let err = serde_json::json!({ "ok": false, "error": e.to_string() }).to_string();
                write_http(sock, 409, "application/json", &err, keep_alive).await?;
            }
        }
        return Ok(());
    }

    if method == "POST" && path == "/rpc/steer/drain" {
        let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
        let slice: ExecSlice = serde_json::from_value(v["slice"].clone())?;
        let auth = kernel.authority.clone();
        match run_blocking(move || auth.drain_steering_fenced(&slice)).await? {
            Ok(items) => {
                write_http(sock, 200, "application/json", &serde_json::to_string(&items)?, keep_alive).await?;
            }
            Err(e) => {
                let err = serde_json::json!({ "ok": false, "error": e.to_string() }).to_string();
                write_http(sock, 409, "application/json", &err, keep_alive).await?;
            }
        }
        return Ok(());
    }

    if method == "POST" && path == "/rpc/commit" {
        let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
        let slice: ExecSlice = serde_json::from_value(v["slice"].clone())?;
        let text = v["assistant_text"].as_str().unwrap_or("").to_string();
        let auth = kernel.authority.clone();
        let slice_q = slice.clone();
        let text_q = text.clone();
        match run_blocking(move || auth.commit_turn_fenced(&slice_q, &text_q)).await? {
            Ok(promoted) => {
                kernel.record_trace(TraceEvent::CommitTurn {
                    session_id: slice.session_id.clone(),
                    branch_id: slice.branch_id,
                    exec_epoch: slice.exec_epoch,
                    run_id: slice.run_id.clone(),
                });
                let k_pub = kernel.clone();
                let sid_pub = slice.session_id.clone();
                let _ = run_blocking(move || k_pub.publish_snapshot(&sid_pub, Some(&text))).await;
                if promoted.is_some() {
                    kernel.notify_work();
                }
                let resp = serde_json::json!({ "ok": true, "promoted_run": promoted }).to_string();
                write_http(sock, 200, "application/json", &resp, keep_alive).await?;
            }
            Err(e) => {
                let auth_ep = kernel.authority.clone();
                let sid_ep = slice.session_id.clone();
                let auth_epoch = run_blocking(move || auth_ep.current_epoch(&sid_ep)).await?;
                kernel.record_trace(TraceEvent::StorageCommitRejectedStale {
                    session_id: slice.session_id.clone(),
                    worker_epoch: slice.exec_epoch,
                    auth_epoch,
                });
                let err = serde_json::json!({ "ok": false, "error": e.to_string() }).to_string();
                write_http(sock, 409, "application/json", &err, keep_alive).await?;
            }
        }
        return Ok(());
    }

    if method == "POST" && path == "/rpc/receipt" {
        let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
        let attempt_id = v["attempt_id"].as_str().unwrap_or("att_ext").to_string();
        let session_id = v["session_id"].as_str().unwrap_or("main").to_string();
        let branch_id = v["branch_id"].as_i64().unwrap_or(1);
        let exec_epoch = v["exec_epoch"].as_i64().unwrap_or(0);
        let outcome = v["outcome"].as_str().unwrap_or("late").to_string();
        let payload = v["payload"].as_str().unwrap_or("").to_string();
        let auth = kernel.authority.clone();
        let sid_q = session_id.clone();
        run_blocking(move || {
            auth.append_late_receipt(&attempt_id, &sid_q, branch_id, exec_epoch, &outcome, &payload)
        })
        .await??;
        kernel.record_trace(TraceEvent::LateReceiptAudit {
            session_id,
            branch_id,
            exec_epoch,
        });
        write_http(sock, 200, "application/json", r#"{"ok":true}"#, keep_alive).await?;
        return Ok(());
    }

    // --- Multi-Session Client API (`/api/sessions/<sid>/{state,sync,send,steer,followup,interrupt}`) ---
    if let Some((sid_raw, action)) = parse_session_route(path) {
        let sid = sid_raw.to_string();
        if method == "GET" && action == "state" {
            let auth = kernel.authority.clone();
            let view = run_blocking(move || auth.read_session_view(&sid)).await??;
            let json = serde_json::to_string_pretty(&view)?;
            write_http(sock, 200, "application/json", &json, keep_alive).await?;
            return Ok(());
        }
        if method == "GET" && action == "sync" {
            let since_seq: i64 = query_param(path, "since_seq")
                .and_then(|v| v.parse().ok())
                .unwrap_or(0);
            let auth = kernel.authority.clone();
            let sid_q = sid.clone();
            match run_blocking(move || auth.sync_since(&sid_q, since_seq)).await?? {
                SyncSinceResult::ResetRequired {
                    floor_seq,
                    head_seq,
                } => {
                    kernel.record_trace(TraceEvent::SyncGapReset410 {
                        session_id: sid,
                        since_seq: since_seq.max(0) as u64,
                        floor_seq: floor_seq.max(0) as u64,
                    });
                    let body = serde_json::json!({
                        "error": "reset_required",
                        "floor_seq": floor_seq,
                        "head_seq": head_seq
                    })
                    .to_string();
                    write_http(sock, 410, "application/json", &body, keep_alive).await?;
                }
                inc => {
                    write_http(sock, 200, "application/json", &serde_json::to_string(&inc)?, keep_alive).await?;
                }
            }
            return Ok(());
        }
        if method == "POST" && action == "send" {
            let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
            let text = v["text"].as_str().unwrap_or("hello").to_string();
            let cid = v["client_msg_id"].as_str().unwrap_or("c1").to_string();
            let auth = kernel.authority.clone();
            let sid_q = sid.clone();
            let (id, started) =
                run_blocking(move || auth.send_message(&sid_q, &cid, &text)).await??;
            let k_pub = kernel.clone();
            let _ = run_blocking(move || k_pub.publish_snapshot(&sid, None)).await;
            kernel.notify_work();
            let resp = serde_json::json!({ "ok": true, "id": id, "started": started }).to_string();
            write_http(sock, 200, "application/json", &resp, keep_alive).await?;
            return Ok(());
        }
        if method == "POST" && action == "steer" {
            let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
            let text = v["text"].as_str().unwrap_or("be concise").to_string();
            let cid = v["client_msg_id"].as_str().unwrap_or("s1").to_string();
            let auth = kernel.authority.clone();
            let sid_q = sid.clone();
            run_blocking(move || auth.enqueue_steer(&sid_q, &cid, &text)).await??;
            let k_pub = kernel.clone();
            let _ = run_blocking(move || k_pub.publish_snapshot(&sid, None)).await;
            write_http(sock, 200, "application/json", r#"{"ok":true}"#, keep_alive).await?;
            return Ok(());
        }
        if method == "POST" && action == "followup" {
            let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
            let text = v["text"].as_str().unwrap_or("next task").to_string();
            let cid = v["client_msg_id"].as_str().unwrap_or("f1").to_string();
            let auth = kernel.authority.clone();
            let sid_q = sid.clone();
            run_blocking(move || auth.enqueue_followup(&sid_q, &cid, &text)).await??;
            let k_pub = kernel.clone();
            let _ = run_blocking(move || k_pub.publish_snapshot(&sid, None)).await;
            write_http(sock, 200, "application/json", r#"{"ok":true}"#, keep_alive).await?;
            return Ok(());
        }
        if method == "POST" && action == "interrupt" {
            let v: serde_json::Value = serde_json::from_str(body_str).unwrap_or_default();
            let text = v["text"]
                .as_str()
                .unwrap_or("stop and switch topic")
                .to_string();
            let cid = v["cmd_id"].as_str().unwrap_or("int1").to_string();
            let auth = kernel.authority.clone();
            let sid_q = sid.clone();
            match run_blocking(move || auth.interrupt(&sid_q, &cid, &text)).await? {
                Ok(out) => {
                    kernel.record_trace(TraceEvent::Interrupt {
                        session_id: sid.clone(),
                        new_branch: out.new_branch,
                        new_epoch: out.new_epoch,
                    });
                    let k_pub = kernel.clone();
                    let _ = run_blocking(move || k_pub.publish_snapshot(&sid, None)).await;
                    kernel.notify_work();
                    write_http(sock, 200, "application/json", &serde_json::to_string(&out)?, keep_alive).await?;
                }
                Err(e) => {
                    let err = serde_json::json!({ "ok": false, "error": e.to_string() }).to_string();
                    write_http(sock, 409, "application/json", &err, keep_alive).await?;
                }
            }
            return Ok(());
        }
    }

    write_http(sock, 404, "text/plain", "not found", keep_alive).await?;
    Ok(())
}

async fn write_http(
    sock: &mut TcpStream,
    status: u16,
    ctype: &str,
    body: &str,
    keep_alive: bool,
) -> std::io::Result<()> {
    let reason = match status {
        200 => "OK",
        204 => "No Content",
        401 => "Unauthorized",
        404 => "Not Found",
        409 => "Conflict",
        410 => "Gone",
        413 => "Payload Too Large",
        431 => "Request Header Fields Too Large",
        _ => "Status",
    };
    let conn_hdr = if keep_alive { "keep-alive" } else { "close" };
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nConnection: {}\r\n\r\n",
        status,
        reason,
        ctype,
        body.len(),
        conn_hdr
    );
    sock.write_all(header.as_bytes()).await?;
    sock.write_all(body.as_bytes()).await?;
    sock.flush().await?;
    Ok(())
}

async fn write_sse(sock: &mut TcpStream, frame: &MuxFrame) -> std::io::Result<()> {
    let json = serde_json::to_string(frame).unwrap_or_default();
    let msg = format!("data: {}\n\n", json);
    tokio::time::timeout(SSE_WRITE_TIMEOUT, async {
        sock.write_all(msg.as_bytes()).await?;
        sock.flush().await
    })
    .await
    .map_err(|_| std::io::Error::new(std::io::ErrorKind::TimedOut, "sse write timeout"))?
}

fn render_web_ui(coalesce_ms: u64) -> String {
    format!(
        r#"<!doctype html>
<html>
<head>
<meta charset="utf-8" />
<title>Taut Distributed Prototype (SessionMsgList + 33ms Coalesce)</title>
<style>
  body {{ font-family: -apple-system, BlinkMacSystemFont, sans-serif; max-width: 820px; margin: 24px auto; padding: 0 16px; background: #0f172a; color: #e2e8f0; }}
  .bar {{ display: flex; gap: 12px; font-size: 13px; background: #1e293b; padding: 10px 14px; border-radius: 8px; margin-bottom: 14px; }}
  .msg {{ padding: 10px 14px; margin: 8px 0; border-radius: 8px; }}
  .user {{ background: #1d4ed8; }}
  .assistant {{ background: #1e293b; border: 1px solid #334155; }}
  .live {{ background: #172554; border: 1px dashed #38bdf8; }}
  .controls {{ display: flex; gap: 8px; margin-top: 14px; }}
  input {{ flex: 1; padding: 10px; border-radius: 6px; border: 1px solid #475569; background: #0f172a; color: #fff; }}
  button {{ padding: 10px 14px; border-radius: 6px; border: none; cursor: pointer; font-weight: 600; }}
  .b-send {{ background: #22c55e; color: #052e16; }}
  .b-int {{ background: #ef4444; color: #fff; }}
  .b-steer {{ background: #f59e0b; color: #451a03; }}
  .b-follow {{ background: #38bdf8; color: #082f49; }}
</style>
</head>
<body>
  <h2>Taut — Compiled Distributed Prototype</h2>
  <div class="bar" id="status">Connecting to unified /api/client/stream (coalesce={coalesce_ms}ms)...</div>
  <div id="timeline"></div>
  <div class="controls">
    <input id="inp" placeholder="Type message / steer / interrupt..." value="Explain Taut fencing" />
    <button class="b-send" onclick="post('/api/sessions/main/send', 'c')">Send</button>
    <button class="b-int" onclick="post('/api/sessions/main/interrupt', 'i')">Interrupt (New Branch)</button>
    <button class="b-steer" onclick="post('/api/sessions/main/steer', 's')">Steer (P0)</button>
    <button class="b-follow" onclick="post('/api/sessions/main/followup', 'f')">Followup (P1)</button>
  </div>
<script>
const COALESCE_MS = {coalesce_ms};
let wasmStore = null;
let state = {{ history: [], queued: [], live: null, phase: 'idle', branch: 1, epoch: 0, renders: 0, deltas: 0, antiJoins: 0 }};
let pendingDelta = '';
let coalesceTimer = null;

function hashRun(s) {{
  let h = 0;
  if (!s) return 0;
  for (let i = 0; i < s.length; i++) h = ((h * 31) + s.charCodeAt(i)) | 0;
  return h === 0 ? 1 : h;
}}

(async () => {{
  try {{
    const resp = await fetch('/taut_client_store.wasm');
    const bytes = await resp.arrayBuffer();
    const {{ instance }} = await WebAssembly.instantiate(bytes);
    wasmStore = instance.exports;
  }} catch (e) {{
    console.warn('Wasm store fallback:', e);
  }}
}})();

function render() {{
  state.renders++;
  const mode = wasmStore ? `WASM(${{wasmStore.coalesce_window_ms()}}ms, anti_joins=${{wasmStore.anti_join_handoffs()}})` : `JS(${{COALESCE_MS}}ms)`;
  document.getElementById('status').textContent =
    `branch=#${{state.branch}} | exec_epoch=${{state.epoch}} | phase=${{state.phase}} | deltas=${{state.deltas}} | renders=${{state.renders}} | engine=${{mode}}`;
  const el = document.getElementById('timeline');
  el.innerHTML = '';
  for (const t of state.history) {{
    const d = document.createElement('div');
    d.className = 'msg ' + t.role;
    d.textContent = `[${{t.role}} b#${{t.branch_id}}] ${{t.content}}`;
    el.appendChild(d);
  }}
  if (state.live) {{
    const d = document.createElement('div');
    d.className = 'msg live';
    d.textContent = `[streaming b#${{state.live.branch_id}} seq=${{state.live.through_seq}}] ${{state.live.text}}`;
    el.appendChild(d);
  }}
  for (const q of state.queued) {{
    const d = document.createElement('div');
    d.className = 'msg';
    d.textContent = `[queued:${{q.kind}}] ${{q.text}}`;
    el.appendChild(d);
  }}
}}

function flushCoalesced() {{
  coalesceTimer = null;
  if (wasmStore) wasmStore.flush_due(Math.floor(performance.now()));
  if (pendingDelta && state.live) {{
    state.live.text += pendingDelta;
    pendingDelta = '';
    render();
  }}
}}

const es = new EventSource('/api/client/stream');
es.onmessage = (ev) => {{
  const f = JSON.parse(ev.data);
  if (f.event === 'session.snapshot') {{
    pendingDelta = '';
    if (coalesceTimer) {{ clearTimeout(coalesceTimer); coalesceTimer = null; }}
    state.history = f.view.history;
    state.queued = f.view.queued;
    state.phase = f.view.phase;
    state.branch = f.view.active_branch;
    state.epoch = f.view.exec_epoch;
    const lastAsst = [...state.history].reverse().find(t => t.role === 'assistant');
    if (wasmStore) {{
      wasmStore.on_snapshot(state.branch, state.epoch, lastAsst ? hashRun(lastAsst.run_id) : 0);
    }}
    state.live = f.live_bubble;
    render(); // immediate bypass of debounce!
  }} else if (f.event === 'session.delta') {{
    state.deltas++;
    if (!state.live || state.live.stream_id !== f.stream_id) {{
      state.live = {{ branch_id: f.branch_id, run_id: f.run_id, stream_id: f.stream_id, through_seq: f.seq, text: '' }};
    }}
    state.live.through_seq = f.seq;
    pendingDelta += f.delta;
    const nowMs = Math.floor(performance.now());
    const shouldRenderNow = wasmStore
      ? wasmStore.on_delta(f.branch_id, hashRun(f.run_id), f.seq, f.delta.length, nowMs) === 1
      : false;
    if (shouldRenderNow) {{
      if (coalesceTimer) {{ clearTimeout(coalesceTimer); coalesceTimer = null; }}
      state.live.text += pendingDelta;
      pendingDelta = '';
      render();
    }} else if (!coalesceTimer) {{
      const win = wasmStore ? wasmStore.coalesce_window_ms() : COALESCE_MS;
      coalesceTimer = setTimeout(flushCoalesced, win);
    }}
  }}
}};

let seqId = 1;
async function post(url, prefix) {{
  const text = document.getElementById('inp').value;
  const id = prefix + '_' + Date.now() + '_' + (seqId++);
  const body = prefix === 'i' ? {{ cmd_id: id, text }} : {{ client_msg_id: id, text }};
  await fetch(url, {{ method: 'POST', headers: {{ 'Content-Type': 'application/json' }}, body: JSON.stringify(body) }});
}}
</script>
</body>
</html>
"#
    )
}
