//! Minimal Taut Core Byte, Buffer & OS/HTTP Syscall Primitives (24 primitives total).
//!
//! By design, this module contains ZERO high-level stdlib or vendor logic:
//! - NO JSON parsing/serialization/schema (written in pure Taut in `std/encoding/json.taut` + `@derive`)
//! - NO string utilities like trim/find/replace/parse_int (written in `std/text/text.taut` & `std/text/builder.taut`)
//! - NO `.env` parsing (written in `std/encoding/dotenv.taut`)
//! - NO file edit/workspace-guard/tool logic (written in `std/os/{path,fs}.taut` & `examples/agent/lib/tools.taut`)
//! - NO OpenAI protocol or agent ReAct loop logic (written in `std/os/http.taut`, `examples/agent/lib/llm.taut` & `examples/agent/cli_agent.taut`)

use crate::perceus::{make_text, read_text, read_text_bytes};
use std::collections::BTreeMap;
#[cfg(all(unix, target_pointer_width = "64"))]
use std::ffi::{CString, c_char, c_int, c_long, c_void};
#[cfg(not(all(unix, target_pointer_width = "64")))]
use std::io::{BufRead, Write};
#[cfg(not(all(unix, target_pointer_width = "64")))]
use std::process::Command;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Mutex, OnceLock, mpsc};

struct SseStreamHandle {
    rx: mpsc::Receiver<String>,
    eof: bool,
    err: Arc<Mutex<Option<String>>>,
}

static NEXT_SSE_HANDLE: AtomicI64 = AtomicI64::new(1);

fn sse_table() -> &'static Mutex<BTreeMap<i64, SseStreamHandle>> {
    static TABLE: OnceLock<Mutex<BTreeMap<i64, SseStreamHandle>>> = OnceLock::new();
    TABLE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

// =========================================================================
// 1. Unified Portable Core (Text, Float64 & O(n) TautBuf)
//    Implemented once in `crates/taut-rt/c/taut_portable_core.c`
//    and shared bit-for-bit across JIT, Native AOT, Wasm32 & Freestanding.
// =========================================================================

unsafe extern "C" {
    pub safe fn taut_buf_new() -> i64;
    pub safe fn taut_buf_push_str(handle: i64, s: i64) -> i64;
    pub safe fn taut_buf_push_slice(handle: i64, s: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_buf_push_bytes_range(handle: i64, bytes_obj: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_buf_push_byte(handle: i64, b: i64) -> i64;
    pub safe fn taut_buf_finish(handle: i64) -> i64;

    pub safe fn taut_byte_at(s: i64, idx: i64) -> i64;
    pub safe fn taut_str_slice(s: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_byte_to_text(b: i64) -> i64;
    pub safe fn taut_str_concat(a: i64, b: i64) -> i64;
    pub safe fn taut_int_to_float(v: i64) -> i64;
    pub safe fn taut_float_to_int(bits: i64) -> i64;
    pub safe fn taut_int_to_text(v: i64) -> i64;
    pub safe fn taut_float_to_text(bits: i64) -> i64;
    pub safe fn taut_float_fmt_fixed(bits: i64, prec: i64) -> i64;
    pub safe fn taut_int_fmt_radix(v: i64, radix: i64, uppercase: i64, min_width: i64) -> i64;
    pub safe fn taut_parse_float(s: i64) -> i64;
    pub safe fn taut_float_is_nan(bits: i64) -> i64;
    pub safe fn taut_float_is_finite(bits: i64) -> i64;
    pub safe fn taut_float_bits(bits: i64) -> i64;
}

// =========================================================================
// 2. Unified Cross-OS I/O, Filesystem & Process Syscalls (32)
//    Implemented once in `crates/taut-rt/c/taut_os.c` (shared with LLVM AOT).
// =========================================================================

unsafe extern "C" {
    pub safe fn taut_sys_write_stdout(s: i64) -> i64;
    pub safe fn taut_sys_write_stderr(s: i64) -> i64;
    pub safe fn taut_sys_set_env(key: i64, val: i64) -> i64;
    pub safe fn taut_sys_read_line() -> i64;
    pub safe fn taut_sys_is_eof() -> i64;
    pub safe fn taut_sys_env(key: i64) -> i64;
    pub safe fn taut_sys_cwd() -> i64;
    pub safe fn taut_sys_read_file(path: i64) -> i64;
    pub safe fn taut_sys_file_ok() -> i64;
    pub safe fn taut_sys_write_file(path: i64, content: i64) -> i64;
    pub safe fn taut_sys_exec(cmd: i64) -> i64;
    pub safe fn taut_sys_exec_exit_code() -> i64;
    pub safe fn taut_sys_exec_stderr() -> i64;
    pub safe fn taut_sys_exec_args(prog: i64, args_list: i64) -> i64;
    pub safe fn taut_sys_fs_open(path: i64, mode: i64) -> i64;
    pub safe fn taut_sys_fs_read_bytes(fd: i64, max_bytes: i64) -> i64;
    pub safe fn taut_sys_fs_write_bytes(fd: i64, data_obj: i64) -> i64;
    pub safe fn taut_sys_fs_seek(fd: i64, offset: i64, whence: i64) -> i64;
    pub safe fn taut_sys_fs_flush(fd: i64) -> i64;
    pub safe fn taut_sys_fs_close(fd: i64) -> i64;
    pub safe fn taut_sys_fs_read_file_bytes(path: i64) -> i64;
    pub safe fn taut_sys_fs_write_file_bytes(path: i64, data_obj: i64) -> i64;
    pub safe fn taut_sys_fs_exists(path: i64) -> i64;
    pub safe fn taut_sys_fs_is_dir(path: i64) -> i64;
    pub safe fn taut_sys_fs_is_file(path: i64) -> i64;
    pub safe fn taut_sys_fs_file_size(path: i64) -> i64;
    pub safe fn taut_sys_fs_mtime_ms(path: i64) -> i64;
    pub safe fn taut_sys_fs_mkdir_all(path: i64) -> i64;
    pub safe fn taut_sys_fs_remove_file(path: i64) -> i64;
    pub safe fn taut_sys_fs_remove_dir_all(path: i64) -> i64;
    pub safe fn taut_sys_fs_rename(src: i64, dst: i64) -> i64;
    pub safe fn taut_sys_fs_read_dir(path: i64) -> i64;
}

// =========================================================================
// 3. Minimal Raw HTTPS Line-Stream Transport Syscalls (6)
//    Pure transport ONLY — zero JSON, zero OpenAI protocol logic!
// =========================================================================

/// Generic HTTP/SSE stream opener: accepts HTTP method, URL, newline-separated `Key: Value` headers,
/// and raw body bytes. Zero vendor/OpenAI specifics inside `taut-rt`.
#[unsafe(no_mangle)]
pub extern "C" fn taut_sys_http_open(method: i64, url: i64, headers: i64, body: i64) -> i64 {
    let method_s = read_text(method).trim().to_uppercase();
    let url_s = read_text(url);
    let headers_s = read_text(headers);
    let body_bytes = read_text_bytes(body).to_vec();
    spawn_http_line_stream(method_s, url_s, headers_s, body_bytes)
}

#[cfg(all(unix, target_pointer_width = "64"))]
#[link(name = "curl")]
unsafe extern "C" {
    fn curl_easy_init() -> *mut c_void;
    fn curl_easy_setopt(curl: *mut c_void, option: c_int, ...) -> c_int;
    fn curl_easy_perform(curl: *mut c_void) -> c_int;
    fn curl_easy_getinfo(curl: *mut c_void, info: c_int, ...) -> c_int;
    fn curl_easy_strerror(code: c_int) -> *const c_char;
    fn curl_easy_cleanup(curl: *mut c_void);
    fn curl_slist_append(list: *mut c_void, string: *const c_char) -> *mut c_void;
    fn curl_slist_free_all(list: *mut c_void);
}

#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_WRITEDATA: c_int = 10001;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_URL: c_int = 10002;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_WRITEFUNCTION: c_int = 20011;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_TIMEOUT: c_int = 13;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_POSTFIELDS: c_int = 10015;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_HTTPHEADER: c_int = 10023;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_CUSTOMREQUEST: c_int = 10036;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_FOLLOWLOCATION: c_int = 52;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLOPT_POSTFIELDSIZE: c_int = 60;
#[cfg(all(unix, target_pointer_width = "64"))]
const CURLINFO_RESPONSE_CODE: c_int = 0x200002;

#[cfg(all(unix, target_pointer_width = "64"))]
struct CurlStreamCtx {
    tx: mpsc::Sender<String>,
    buf: Vec<u8>,
    err_preview: Vec<u8>,
    closed: bool,
}

#[cfg(all(unix, target_pointer_width = "64"))]
unsafe extern "C" fn curl_write_cb(
    ptr: *const c_char,
    size: usize,
    nmemb: usize,
    userdata: *mut c_void,
) -> usize {
    let total = size.saturating_mul(nmemb);
    if total == 0 || ptr.is_null() || userdata.is_null() {
        return total;
    }
    let ctx = unsafe { &mut *(userdata as *mut CurlStreamCtx) };
    let chunk = unsafe { std::slice::from_raw_parts(ptr as *const u8, total) };
    if ctx.err_preview.len() < 4096 {
        let take = (4096 - ctx.err_preview.len()).min(chunk.len());
        ctx.err_preview.extend_from_slice(&chunk[..take]);
    }
    ctx.buf.extend_from_slice(chunk);
    while let Some(nl_pos) = ctx.buf.iter().position(|&b| b == b'\n') {
        let mut line_bytes: Vec<u8> = ctx.buf.drain(..=nl_pos).collect();
        if line_bytes.ends_with(b"\n") {
            line_bytes.pop();
        }
        if line_bytes.ends_with(b"\r") {
            line_bytes.pop();
        }
        let line = String::from_utf8_lossy(&line_bytes).into_owned();
        if ctx.tx.send(line).is_err() {
            ctx.closed = true;
            return 0;
        }
    }
    total
}

fn spawn_http_line_stream(
    method_s: String,
    url_s: String,
    headers_s: String,
    body_bytes: Vec<u8>,
) -> i64 {
    let (tx, rx) = mpsc::channel::<String>();
    let err_slot: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let err_bg = err_slot.clone();

    #[cfg(all(unix, target_pointer_width = "64"))]
    std::thread::spawn(move || {
        let Ok(c_url) = CString::new(url_s) else {
            *err_bg.lock().unwrap() = Some("invalid URL (interior NUL)".into());
            return;
        };
        let Ok(c_method) = CString::new(if method_s.is_empty() { "POST".to_string() } else { method_s }) else {
            *err_bg.lock().unwrap() = Some("invalid HTTP method".into());
            return;
        };
        unsafe {
            let curl = curl_easy_init();
            if curl.is_null() {
                *err_bg.lock().unwrap() = Some("curl_easy_init failed".into());
                return;
            }
            let mut slist: *mut c_void = std::ptr::null_mut();
            let mut header_cstrs = Vec::new();
            for line in headers_s.lines() {
                let trimmed = line.trim();
                if !trimmed.is_empty() && trimmed.contains(':') {
                    if let Ok(ch) = CString::new(trimmed) {
                        slist = curl_slist_append(slist, ch.as_ptr());
                        header_cstrs.push(ch);
                    }
                }
            }
            let mut ctx = Box::new(CurlStreamCtx {
                tx,
                buf: Vec::new(),
                err_preview: Vec::new(),
                closed: false,
            });
            let cb: unsafe extern "C" fn(*const c_char, usize, usize, *mut c_void) -> usize = curl_write_cb;
            curl_easy_setopt(curl, CURLOPT_URL, c_url.as_ptr());
            curl_easy_setopt(curl, CURLOPT_CUSTOMREQUEST, c_method.as_ptr());
            if !slist.is_null() {
                curl_easy_setopt(curl, CURLOPT_HTTPHEADER, slist);
            }
            if !body_bytes.is_empty() {
                curl_easy_setopt(curl, CURLOPT_POSTFIELDS, body_bytes.as_ptr() as *const c_char);
                curl_easy_setopt(curl, CURLOPT_POSTFIELDSIZE, body_bytes.len() as c_long);
            }
            curl_easy_setopt(curl, CURLOPT_TIMEOUT, 300 as c_long);
            curl_easy_setopt(curl, CURLOPT_FOLLOWLOCATION, 1 as c_long);
            curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, cb);
            curl_easy_setopt(curl, CURLOPT_WRITEDATA, &mut *ctx as *mut CurlStreamCtx as *mut c_void);

            let res = curl_easy_perform(curl);
            let mut http_code: c_long = 0;
            curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &mut http_code as *mut c_long);

            if !ctx.buf.is_empty() && !ctx.closed {
                if ctx.buf.ends_with(b"\r") {
                    ctx.buf.pop();
                }
                let line = String::from_utf8_lossy(&ctx.buf).into_owned();
                let _ = ctx.tx.send(line);
            }

            if res != 0 && !ctx.closed {
                let msg = std::ffi::CStr::from_ptr(curl_easy_strerror(res))
                    .to_string_lossy()
                    .into_owned();
                *err_bg.lock().unwrap() = Some(format!("http request failed: {}", msg));
            } else if http_code >= 400 {
                let preview = String::from_utf8_lossy(&ctx.err_preview).into_owned();
                *err_bg.lock().unwrap() = Some(format!("HTTP {}: {}", http_code, preview));
            }

            if !slist.is_null() {
                curl_slist_free_all(slist);
            }
            drop(header_cstrs);
            curl_easy_cleanup(curl);
        }
    });

    #[cfg(not(all(unix, target_pointer_width = "64")))]
    std::thread::spawn(move || {
        use std::io::BufReader;
        use std::process::Stdio;

        let method = if method_s.is_empty() { "POST".to_string() } else { method_s };
        let curl_bin = if cfg!(windows) { "curl.exe" } else { "curl" };
        let mut cmd = Command::new(curl_bin);
        cmd.args(["-sS", "-N", "-L", "--max-time", "300", "-X", &method]);
        for line in headers_s.lines() {
            let trimmed = line.trim();
            if !trimmed.is_empty() && trimmed.contains(':') {
                cmd.args(["-H", trimmed]);
            }
        }
        if !body_bytes.is_empty() {
            cmd.args(["--data-binary", "@-"]);
        }
        cmd.arg(&url_s)
            .stdin(if body_bytes.is_empty() { Stdio::null() } else { Stdio::piped() })
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());

        let mut child = match cmd.spawn() {
            Ok(c) => c,
            Err(e) => {
                *err_bg.lock().unwrap() = Some(format!("failed to invoke curl.exe: {}", e));
                return;
            }
        };
        if !body_bytes.is_empty() {
            if let Some(mut stdin) = child.stdin.take() {
                let _ = stdin.write_all(&body_bytes);
            }
        }
        if let Some(stdout) = child.stdout.take() {
            let mut reader = BufReader::new(stdout);
            let mut line = String::new();
            loop {
                line.clear();
                match reader.read_line(&mut line) {
                    Ok(0) | Err(_) => break,
                    Ok(_) => {
                        while line.ends_with('\n') || line.ends_with('\r') {
                            line.pop();
                        }
                        if tx.send(line.clone()).is_err() {
                            let _ = child.kill();
                            break;
                        }
                    }
                }
            }
        }
        if let Ok(out) = child.wait_with_output() {
            if !out.status.success() {
                let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
                *err_bg.lock().unwrap() = Some(format!("http request failed: {}", stderr));
            }
        }
    });

    let id = NEXT_SSE_HANDLE.fetch_add(1, Ordering::SeqCst);
    sse_table().lock().unwrap().insert(
        id,
        SseStreamHandle {
            rx,
            eof: false,
            err: err_slot,
        },
    );
    id
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_sys_http_sse_open(url: i64, bearer: i64, body: i64) -> i64 {
    let url_s = read_text(url);
    let bearer_s = read_text(bearer);
    let body_bytes = read_text_bytes(body).to_vec();
    let mut headers = String::from("Content-Type: application/json\nAccept: text/event-stream\n");
    if !bearer_s.is_empty() {
        headers.push_str(&format!("Authorization: Bearer {}\n", bearer_s));
    }
    spawn_http_line_stream("POST".to_string(), url_s, headers, body_bytes)
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_sys_http_sse_next_line(handle: i64) -> i64 {
    let recv_res = {
        let mut tbl = sse_table().lock().unwrap();
        let Some(h) = tbl.get_mut(&handle) else {
            return make_text("");
        };
        if h.eof {
            return make_text("");
        }
        // Release mutex only if we want concurrent handles; here each handle is polled sequentially.
        // Using std::sync::mpsc::Receiver::recv while holding lock is safe because background thread
        // never acquires `sse_table()`.
        match h.rx.recv() {
            Ok(line) => Some(line),
            Err(_) => {
                h.eof = true;
                None
            }
        }
    };
    match recv_res {
        Some(line) => make_text(&line),
        None => make_text(""),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_sys_http_sse_eof(handle: i64) -> i64 {
    let tbl = sse_table().lock().unwrap();
    match tbl.get(&handle) {
        Some(h) if !h.eof => 0,
        _ => 1,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_sys_http_sse_error(handle: i64) -> i64 {
    let tbl = sse_table().lock().unwrap();
    if let Some(h) = tbl.get(&handle) {
        if let Some(e) = h.err.lock().unwrap().as_deref() {
            return make_text(e);
        }
    }
    make_text("")
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_sys_http_sse_close(handle: i64) -> i64 {
    sse_table().lock().unwrap().remove(&handle);
    0
}
