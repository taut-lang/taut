use crate::authority::{AuthorityStore, DEFAULT_LEASE_TTL_MS, ExecSlice};
use crate::sandbox::run_fenced_sandbox;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};
use tokio::net::TcpStream;

/// RAII background lease-heartbeat guard that periodically renews a claimed execution slice's
/// lease (`lease_ttl_ms / 3`) so long-running LLM/tool/sandbox turns are never falsely stolen,
/// flips `is_fenced()` on `409` / `FencedOut`, and aborts automatically on drop.
pub struct LeaseHeartbeatGuard {
    handle: tokio::task::JoinHandle<()>,
    fenced: Arc<AtomicBool>,
}

impl LeaseHeartbeatGuard {
    pub fn start_http(
        authority_addr: impl Into<String>,
        auth_token: Option<String>,
        slice: ExecSlice,
        lease_ttl_ms: i64,
        interval: Duration,
    ) -> Self {
        let addr = authority_addr.into();
        let fenced = Arc::new(AtomicBool::new(false));
        let fenced_bg = fenced.clone();
        let handle = tokio::spawn(async move {
            let mut rpc = HttpRpcClient::new(addr, auth_token);
            let hb_req = serde_json::json!({
                "slice": slice,
                "lease_ttl_ms": lease_ttl_ms
            })
            .to_string();
            let mut ticker = tokio::time::interval(interval);
            ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
            ticker.tick().await; // consume immediate first tick
            loop {
                ticker.tick().await;
                match rpc.call("POST", "/rpc/heartbeat", &hb_req).await {
                    Ok((409, _)) => {
                        fenced_bg.store(true, Ordering::SeqCst);
                        break;
                    }
                    Ok((200, _)) => {}
                    _ => {
                        // Transient transport error: keep retrying on subsequent ticks until lease expires or succeeds.
                    }
                }
            }
        });
        Self { handle, fenced }
    }

    pub fn start_local(
        authority: AuthorityStore,
        slice: ExecSlice,
        lease_ttl_ms: i64,
        interval: Duration,
    ) -> Self {
        let fenced = Arc::new(AtomicBool::new(false));
        let fenced_bg = fenced.clone();
        let handle = tokio::spawn(async move {
            let mut ticker = tokio::time::interval(interval);
            ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
            ticker.tick().await;
            loop {
                ticker.tick().await;
                let auth_c = authority.clone();
                let sl_c = slice.clone();
                let res = tokio::task::spawn_blocking(move || {
                    auth_c.renew_lease_fenced(&sl_c, lease_ttl_ms)
                })
                .await;
                match res {
                    Ok(Ok(_)) => {}
                    Ok(Err(crate::authority::FencingError::Storage(_))) => {}
                    Ok(Err(_)) => {
                        fenced_bg.store(true, Ordering::SeqCst);
                        break;
                    }
                    Err(_) => break,
                }
            }
        });
        Self { handle, fenced }
    }

    pub fn is_fenced(&self) -> bool {
        self.fenced.load(Ordering::SeqCst)
    }
}

impl Drop for LeaseHeartbeatGuard {
    fn drop(&mut self) {
        self.handle.abort();
    }
}

/// Persistent HTTP/1.1 Keep-Alive RPC client reusing a single TCP connection across
/// claim, heartbeat, token streaming, steering drain, and fenced commit RPCs.
pub struct HttpRpcClient {
    host_port: String,
    auth_token: Option<String>,
    conn: Option<BufReader<TcpStream>>,
    pub connects: usize,
    pub requests: usize,
}

impl HttpRpcClient {
    pub fn new(host_port: impl Into<String>, auth_token: Option<String>) -> Self {
        let hp = host_port
            .into()
            .trim_start_matches("http://")
            .trim_end_matches('/')
            .to_string();
        Self {
            host_port: hp,
            auth_token,
            conn: None,
            connects: 0,
            requests: 0,
        }
    }

    pub async fn call(
        &mut self,
        method: &str,
        path: &str,
        body: &str,
    ) -> Result<(u16, String), String> {
        // Retry once on stale keep-alive EOF/reset by reconnecting cleanly.
        for attempt in 0..2 {
            if self.conn.is_none() {
                let sock = TcpStream::connect(&self.host_port)
                    .await
                    .map_err(|e| format!("connect {} failed: {}", self.host_port, e))?;
                let _ = sock.set_nodelay(true);
                self.conn = Some(BufReader::new(sock));
                self.connects += 1;
            }
            match self.call_once(method, path, body).await {
                Ok(res) => {
                    self.requests += 1;
                    return Ok(res);
                }
                Err(e) => {
                    self.conn = None;
                    if attempt == 1 {
                        return Err(e);
                    }
                }
            }
        }
        Err("unreachable rpc retry".into())
    }

    async fn call_once(
        &mut self,
        method: &str,
        path: &str,
        body: &str,
    ) -> Result<(u16, String), String> {
        let reader = self.conn.as_mut().ok_or("no active rpc connection")?;
        let auth_line = match &self.auth_token {
            Some(tok) if !tok.is_empty() => format!("Authorization: Bearer {}\r\n", tok),
            _ => String::new(),
        };
        let req = format!(
            "{} {} HTTP/1.1\r\nHost: {}\r\n{}Content-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
            method,
            path,
            self.host_port,
            auth_line,
            body.len(),
            body
        );
        reader
            .get_mut()
            .write_all(req.as_bytes())
            .await
            .map_err(|e| e.to_string())?;
        reader
            .get_mut()
            .flush()
            .await
            .map_err(|e| e.to_string())?;

        let mut status_line = String::new();
        let n = reader
            .read_line(&mut status_line)
            .await
            .map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("connection closed by peer".into());
        }
        let status = status_line
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.parse::<u16>().ok())
            .unwrap_or(500);

        let mut content_len = 0usize;
        let mut server_closes = false;
        loop {
            let mut h = String::new();
            let hn = reader.read_line(&mut h).await.map_err(|e| e.to_string())?;
            if hn == 0 {
                return Err("eof in response headers".into());
            }
            let trimmed = h.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':') {
                let v = v.trim();
                if k.eq_ignore_ascii_case("content-length") {
                    content_len = v.parse().unwrap_or(0);
                } else if k.eq_ignore_ascii_case("connection") && v.eq_ignore_ascii_case("close") {
                    server_closes = true;
                }
            }
        }

        let mut buf = vec![0u8; content_len];
        if content_len > 0 {
            reader
                .read_exact(&mut buf)
                .await
                .map_err(|e| e.to_string())?;
        }
        if server_closes {
            self.conn = None;
        }
        Ok((status, String::from_utf8_lossy(&buf).to_string()))
    }
}

/// Standalone External Worker OS Process loop communicating with Authority over persistent
/// keep-alive HTTP/1.1 RPC (zero per-token TCP handshake overhead) with periodic lease heartbeats!
pub async fn run_external_worker(
    authority_addr: &str,
    worker_id: &str,
    session_id: &str,
    token_delay_ms: u64,
    force_takeover: bool,
    once: bool,
) -> Result<(), String> {
    let auth_token = std::env::var("TAUT_DIST_AUTH_TOKEN")
        .ok()
        .filter(|s| !s.is_empty());
    let mut rpc = HttpRpcClient::new(authority_addr, auth_token.clone());
    let mut takeover_flag = force_takeover;

    loop {
        let claim_body = serde_json::json!({
            "session_id": session_id,
            "worker_id": worker_id,
            "force_takeover": takeover_flag,
            "lease_ttl_ms": DEFAULT_LEASE_TTL_MS
        })
        .to_string();
        let (status, resp_body) = rpc.call("POST", "/rpc/claim", &claim_body).await?;
        if status == 200 {
            takeover_flag = false;
            let slice: ExecSlice =
                serde_json::from_str(&resp_body).map_err(|e| format!("bad slice json: {}", e))?;
            // Spawn background periodic lease heartbeat for the full duration of sandbox + streaming.
            let hb_interval = Duration::from_millis(((DEFAULT_LEASE_TTL_MS / 3).max(50)) as u64);
            let hb_guard = LeaseHeartbeatGuard::start_http(
                authority_addr,
                auth_token.clone(),
                slice.clone(),
                DEFAULT_LEASE_TTL_MS,
                hb_interval,
            );
            println!(
                "[worker {} pid={}] claimed session={} branch={} epoch={} run={}",
                worker_id,
                std::process::id(),
                slice.session_id,
                slice.branch_id,
                slice.exec_epoch,
                slice.run_id
            );

            // Step 1: Execute isolated Fabric Sandbox child process!
            let sb = run_fenced_sandbox(
                &slice.session_id,
                slice.exec_epoch,
                &slice.prompt,
                Duration::from_secs(3),
            )?;
            println!(
                "[worker {} pid={}] fabric sandbox child_pid={} exited={} ({})",
                worker_id,
                std::process::id(),
                sb.child_pid,
                sb.exit_code,
                sb.stdout
            );

            // Step 2: Stream tokens through Authority's Hard-Fenced EffectProxy over keep-alive TCP!
            let tokens = [
                format!("[worker:{} pid={}] ", worker_id, std::process::id()),
                format!("[{}] ", sb.stdout),
                format!("answering [{}] ", slice.prompt),
                format!("on branch#{} (epoch {})... ", slice.branch_id, slice.exec_epoch),
                "verified ".into(),
                "and ".into(),
                "complete.".into(),
            ];
            let mut full = String::new();
            let mut seq = 0u64;
            let mut fenced_out = false;

            for (idx, tok) in tokens.iter().enumerate() {
                if hb_guard.is_fenced() {
                    fenced_out = true;
                    break;
                }
                if token_delay_ms > 0 {
                    tokio::time::sleep(Duration::from_millis(token_delay_ms)).await;
                }
                if idx == 3 {
                    // Check P0 Steering at mid-run safe point (lease renewal runs in background)!
                    let steer_req = serde_json::json!({ "slice": slice }).to_string();
                    let (st_code, st_body) = rpc.call("POST", "/rpc/steer/drain", &steer_req).await?;
                    if st_code == 409 {
                        fenced_out = true;
                        break;
                    }
                    if st_code == 200 {
                        if let Ok(steers) = serde_json::from_str::<Vec<String>>(&st_body) {
                            for s in steers {
                                seq += 1;
                                let note = format!(" [STEERED: {}] ", s);
                                let req = serde_json::json!({
                                    "slice": slice,
                                    "seq": seq,
                                    "delta": note
                                })
                                .to_string();
                                let (pcode, _) = rpc.call("POST", "/rpc/proxy/token", &req).await?;
                                if pcode == 409 {
                                    fenced_out = true;
                                    break;
                                }
                                full.push_str(&note);
                            }
                        }
                    }
                    if fenced_out {
                        break;
                    }
                }
                seq += 1;
                let req = serde_json::json!({
                    "slice": slice,
                    "seq": seq,
                    "delta": tok
                })
                .to_string();
                let (pcode, _) = rpc.call("POST", "/rpc/proxy/token", &req).await?;
                if pcode == 409 {
                    fenced_out = true;
                    break;
                }
                full.push_str(tok);
            }

            if fenced_out {
                println!(
                    "[worker {} pid={}] HARD-FENCED out on epoch={}; recording late audit receipt",
                    worker_id,
                    std::process::id(),
                    slice.exec_epoch
                );
                let rec = serde_json::json!({
                    "attempt_id": format!("att_{}_e{}", slice.run_id, slice.exec_epoch),
                    "session_id": slice.session_id,
                    "branch_id": slice.branch_id,
                    "exec_epoch": slice.exec_epoch,
                    "outcome": "aborted_by_proxy_fence",
                    "payload": format!("partial_seq={}", seq)
                })
                .to_string();
                let _ = rpc.call("POST", "/rpc/receipt", &rec).await;
            } else {
                let commit_req = serde_json::json!({
                    "slice": slice,
                    "assistant_text": full
                })
                .to_string();
                let (ccode, cbody) = rpc.call("POST", "/rpc/commit", &commit_req).await?;
                println!(
                    "[worker {} pid={}] commit HTTP {} ({})",
                    worker_id,
                    std::process::id(),
                    ccode,
                    cbody.trim()
                );
            }

            if once {
                return Ok(());
            }
        } else {
            tokio::time::sleep(Duration::from_millis(30)).await;
        }
    }
}

pub async fn http_rpc(
    host_port: &str,
    method: &str,
    path: &str,
    body: &str,
) -> Result<(u16, String), String> {
    let auth_token = std::env::var("TAUT_DIST_AUTH_TOKEN")
        .ok()
        .filter(|s| !s.is_empty());
    let mut client = HttpRpcClient::new(host_port, auth_token);
    client.call(method, path, body).await
}
