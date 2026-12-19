use super::*;

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn collect_z3_errors<'a>(lines: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    lines
        .into_iter()
        .map(str::trim)
        .filter(|l| l.starts_with("(error") || l.contains("(error "))
        .map(ToString::to_string)
        .collect()
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) struct PersistentZ3 {
    pub(super) child: Child,
    pub(super) stdin: ChildStdin,
    pub(super) stdout: BufReader<ChildStdout>,
    pub(super) query_count: usize,
}

#[cfg(not(target_arch = "wasm32"))]
impl PersistentZ3 {
    pub(super) fn spawn() -> Result<Self, String> {
        let mut child = Command::new("z3")
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("failed to launch persistent z3: {}", e))?;
        let stdin = child.stdin.take().ok_or_else(|| "missing z3 stdin".to_string())?;
        let stdout = BufReader::new(child.stdout.take().ok_or_else(|| "missing z3 stdout".to_string())?);
        Ok(Self {
            child,
            stdin,
            stdout,
            query_count: 0,
        })
    }

    pub(super) fn query(
        &mut self,
        script: &str,
        vars: &BTreeMap<String, SmtSort>,
        fetch_model: bool,
        shrink: bool,
    ) -> Result<SmtOutcome, String> {
        // Strip trailing `(get-model)` so UNSAT queries finish in 1 roundtrip with zero model overhead!
        let core_script = script.trim_end().trim_end_matches("(get-model)").trim_end();
        let seed = super::effective_smt_random_seed();
        writeln!(self.stdin, "(reset)\n(set-option :smt.random_seed {})", seed)
            .map_err(|e| e.to_string())?;
        self.stdin.write_all(core_script.as_bytes()).map_err(|e| e.to_string())?;
        writeln!(self.stdin, "\n(echo \"__TAUT_Z3_STATUS_END__\")").map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        Z3_RESET_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Z3_CHECK_SAT_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(test)]
        {
            bump_thread_z3_reset();
            bump_thread_z3_check_sat();
        }
        self.query_count = self.query_count.saturating_add(1);

        let mut status_lines = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("persistent z3 EOF".into());
            }
            let t = line.trim();
            if t == "__TAUT_Z3_STATUS_END__" || t == "\"__TAUT_Z3_STATUS_END__\"" {
                break;
            }
            if !t.is_empty() {
                status_lines.push(t.to_string());
            }
        }
        // Fail-Closed: ANY `(error ...)` emitted by Z3 invalidates subsequent `sat`/`unsat` lines!
        let z3_errors = collect_z3_errors(status_lines.iter().map(String::as_str));
        if !z3_errors.is_empty() {
            return Ok(SmtOutcome::Unknown(format!(
                "z3 solver error (Fail-Closed): {}",
                z3_errors.join("; ")
            )));
        }
        let first = status_lines.last().map(|s| s.as_str()).unwrap_or("");
        match first {
            "unsat" => Ok(SmtOutcome::Proved),
            "sat" => {
                if !fetch_model {
                    return Ok(SmtOutcome::Counterexample(BTreeMap::new()));
                }
                writeln!(self.stdin, "(get-model)\n(echo \"__TAUT_Z3_MODEL_END__\")")
                    .map_err(|e| e.to_string())?;
                self.stdin.flush().map_err(|e| e.to_string())?;
                let mut model_buf = String::new();
                loop {
                    line.clear();
                    let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
                    if n == 0 {
                        break;
                    }
                    let t = line.trim();
                    if t == "__TAUT_Z3_MODEL_END__" || t == "\"__TAUT_Z3_MODEL_END__\"" {
                        break;
                    }
                    model_buf.push_str(&line);
                }
                let model_errors = collect_z3_errors(model_buf.lines());
                if !model_errors.is_empty() {
                    return Ok(SmtOutcome::Unknown(format!(
                        "z3 model error (Fail-Closed): {}",
                        model_errors.join("; ")
                    )));
                }
                let mut model = parse_z3_model(&model_buf, vars);
                if shrink && !model.is_empty() {
                    if let Ok(shrunk) = self.shrink_sat_model(core_script, vars, model.clone()) {
                        model = shrunk;
                    }
                }
                Ok(SmtOutcome::Counterexample(model))
            }
            other => Ok(SmtOutcome::Unknown(format!("z3 returned `{}` (Fail-Closed)", other))),
        }
    }

    /// Resets the persistent Z3 session once and loads a shared SMT-LIB2 preamble
    /// (`(set-logic ...)`, options, datatypes, pure functions, declarations, and shared premises)
    /// at assertion stack depth 0 for subsequent incremental `(push 1)` / `(pop 1)` checks.
    pub(super) fn load_context(&mut self, preamble: &str) -> Result<(), String> {
        let seed = super::effective_smt_random_seed();
        writeln!(self.stdin, "(reset)\n(set-option :smt.random_seed {})", seed)
            .map_err(|e| e.to_string())?;
        self.stdin
            .write_all(preamble.as_bytes())
            .map_err(|e| e.to_string())?;
        writeln!(self.stdin, "\n(echo \"__TAUT_Z3_CTX_END__\")").map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        Z3_RESET_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(test)]
        bump_thread_z3_reset();
        self.query_count = self.query_count.saturating_add(1);

        let mut lines = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("persistent z3 EOF during load_context".into());
            }
            let t = line.trim();
            if t == "__TAUT_Z3_CTX_END__" || t == "\"__TAUT_Z3_CTX_END__\"" {
                break;
            }
            if !t.is_empty() {
                lines.push(t.to_string());
            }
        }
        let errs = collect_z3_errors(lines.iter().map(String::as_str));
        if !errs.is_empty() {
            return Err(format!("z3 context error: {}", errs.join("; ")));
        }
        Ok(())
    }

    /// Appends incremental declarations or assertions to the currently loaded session context
    /// without issuing `(reset)`.
    pub(super) fn assert_incremental(&mut self, stmts: &str) -> Result<(), String> {
        if stmts.trim().is_empty() {
            return Ok(());
        }
        self.stdin
            .write_all(stmts.as_bytes())
            .map_err(|e| e.to_string())?;
        writeln!(self.stdin, "\n(echo \"__TAUT_Z3_CTX_END__\")").map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;

        let mut lines = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("persistent z3 EOF during assert_incremental".into());
            }
            let t = line.trim();
            if t == "__TAUT_Z3_CTX_END__" || t == "\"__TAUT_Z3_CTX_END__\"" {
                break;
            }
            if !t.is_empty() {
                lines.push(t.to_string());
            }
        }
        let errs = collect_z3_errors(lines.iter().map(String::as_str));
        if !errs.is_empty() {
            return Err(format!("z3 incremental error: {}", errs.join("; ")));
        }
        Ok(())
    }

    /// Evaluates `(assert (not <goal_smt>))` inside a balanced `(push 1)` / `(pop 1)` frame
    /// against the already-loaded session context. Any solver/IO error returns `Err(...)` so the
    /// caller discards the daemon instead of returning a dirty session to `Z3_POOL`.
    pub(super) fn check_scoped_goal(
        &mut self,
        preamble: &str,
        goal_smt: &str,
        vars: &BTreeMap<String, SmtSort>,
        fetch_model: bool,
        shrink: bool,
    ) -> Result<SmtOutcome, String> {
        writeln!(
            self.stdin,
            "(push 1)\n(assert (not {}))\n(check-sat)\n(echo \"__TAUT_Z3_STATUS_END__\")",
            goal_smt
        )
        .map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        Z3_PUSH_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Z3_CHECK_SAT_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(test)]
        bump_thread_z3_check_sat();
        self.query_count = self.query_count.saturating_add(1);

        let mut status_lines = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("persistent z3 EOF during scoped check".into());
            }
            let t = line.trim();
            if t == "__TAUT_Z3_STATUS_END__" || t == "\"__TAUT_Z3_STATUS_END__\"" {
                break;
            }
            if !t.is_empty() {
                status_lines.push(t.to_string());
            }
        }

        let z3_errors = collect_z3_errors(status_lines.iter().map(String::as_str));
        let outcome = if !z3_errors.is_empty() {
            SmtOutcome::Unknown(format!(
                "z3 solver error (Fail-Closed): {}",
                z3_errors.join("; ")
            ))
        } else {
            let first = status_lines.last().map(|s| s.as_str()).unwrap_or("");
            match first {
                "unsat" => SmtOutcome::Proved,
                "sat" => {
                    if !fetch_model {
                        SmtOutcome::Counterexample(BTreeMap::new())
                    } else {
                        writeln!(self.stdin, "(get-model)\n(echo \"__TAUT_Z3_MODEL_END__\")")
                            .map_err(|e| e.to_string())?;
                        self.stdin.flush().map_err(|e| e.to_string())?;
                        let mut model_buf = String::new();
                        loop {
                            line.clear();
                            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
                            if n == 0 {
                                return Err("persistent z3 EOF during scoped get-model".into());
                            }
                            let t = line.trim();
                            if t == "__TAUT_Z3_MODEL_END__" || t == "\"__TAUT_Z3_MODEL_END__\"" {
                                break;
                            }
                            model_buf.push_str(&line);
                        }
                        let model_errors = collect_z3_errors(model_buf.lines());
                        if !model_errors.is_empty() {
                            SmtOutcome::Unknown(format!(
                                "z3 model error (Fail-Closed): {}",
                                model_errors.join("; ")
                            ))
                        } else {
                            let mut model = parse_z3_model(&model_buf, vars);
                            if shrink && !model.is_empty() {
                                if let Ok(shrunk) =
                                    self.shrink_sat_model(preamble, vars, model.clone())
                                {
                                    model = shrunk;
                                }
                            }
                            SmtOutcome::Counterexample(model)
                        }
                    }
                }
                other => SmtOutcome::Unknown(format!("z3 returned `{}` (Fail-Closed)", other)),
            }
        };

        writeln!(self.stdin, "(pop 1)\n(echo \"__TAUT_Z3_POP_END__\")")
            .map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        let mut pop_lines = Vec::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("persistent z3 EOF during scoped pop".into());
            }
            let t = line.trim();
            if t == "__TAUT_Z3_POP_END__" || t == "\"__TAUT_Z3_POP_END__\"" {
                break;
            }
            if !t.is_empty() {
                pop_lines.push(t.to_string());
            }
        }
        let pop_errors = collect_z3_errors(pop_lines.iter().map(String::as_str));
        if !pop_errors.is_empty() {
            return Err(format!("z3 pop error: {}", pop_errors.join("; ")));
        }
        if !z3_errors.is_empty() {
            return Err(format!("z3 solver error: {}", z3_errors.join("; ")));
        }
        Ok(outcome)
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for PersistentZ3 {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "(exit)");
        let _ = self.stdin.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[cfg(not(target_arch = "wasm32"))]
const MAX_Z3_QUERIES_PER_DAEMON: usize = 512;

#[cfg(not(target_arch = "wasm32"))]
static Z3_POOL: std::sync::OnceLock<std::sync::Mutex<Vec<PersistentZ3>>> =
    std::sync::OnceLock::new();

#[cfg(not(target_arch = "wasm32"))]
static Z3_ATEXIT_ONCE: std::sync::Once = std::sync::Once::new();

#[cfg(not(target_arch = "wasm32"))]
static Z3_POOL_SPAWNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[cfg(not(target_arch = "wasm32"))]
static Z3_POOL_REUSES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[cfg(not(target_arch = "wasm32"))]
pub(super) static Z3_RESET_COUNT: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[cfg(not(target_arch = "wasm32"))]
pub(super) static Z3_CHECK_SAT_COUNT: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[cfg(not(target_arch = "wasm32"))]
pub(super) static Z3_PUSH_COUNT: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[cfg(not(target_arch = "wasm32"))]
pub(super) static Z3_BATCH_CONJ_PROVED: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[cfg(not(target_arch = "wasm32"))]
fn z3_pool() -> &'static std::sync::Mutex<Vec<PersistentZ3>> {
    Z3_POOL.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}

#[cfg(not(target_arch = "wasm32"))]
fn z3_pool_capacity() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2)
        .clamp(2, 16)
}

#[cfg(not(target_arch = "wasm32"))]
extern "C" fn atexit_shutdown_z3_pool() {
    shutdown_z3_pool();
}

#[cfg(not(target_arch = "wasm32"))]
fn register_z3_pool_atexit() {
    Z3_ATEXIT_ONCE.call_once(|| {
        unsafe extern "C" {
            fn atexit(cb: extern "C" fn()) -> std::ffi::c_int;
        }
        unsafe {
            let _ = atexit(atexit_shutdown_z3_pool);
        }
    });
}

/// Drains and terminates all idle `PersistentZ3` daemons currently cached in the global `Z3_POOL`.
/// Registered automatically via `atexit` on first spawn so no stray `z3` processes linger on exit.
#[cfg(not(target_arch = "wasm32"))]
pub fn shutdown_z3_pool() {
    if let Some(pool) = Z3_POOL.get() {
        let drained: Vec<PersistentZ3> = {
            let mut guard = pool.lock().unwrap_or_else(|e| e.into_inner());
            std::mem::take(&mut *guard)
        };
        drop(drained);
    }
}

#[cfg(target_arch = "wasm32")]
pub fn shutdown_z3_pool() {}

/// Returns `(spawns, reuses)` counters for the process-global persistent `Z3_POOL`.
#[cfg(not(target_arch = "wasm32"))]
pub fn z3_pool_stats() -> (usize, usize) {
    (
        Z3_POOL_SPAWNS.load(std::sync::atomic::Ordering::Relaxed),
        Z3_POOL_REUSES.load(std::sync::atomic::Ordering::Relaxed),
    )
}

#[cfg(target_arch = "wasm32")]
pub fn z3_pool_stats() -> (usize, usize) {
    (0, 0)
}

#[cfg(all(test, not(target_arch = "wasm32")))]
thread_local! {
    static THREAD_Z3_RESETS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static THREAD_Z3_CHECK_SATS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(all(test, not(target_arch = "wasm32")))]
fn bump_thread_z3_reset() {
    THREAD_Z3_RESETS.with(|c| c.set(c.get() + 1));
}

#[cfg(all(test, not(target_arch = "wasm32")))]
fn bump_thread_z3_check_sat() {
    THREAD_Z3_CHECK_SATS.with(|c| c.set(c.get() + 1));
}

/// Thread-local `(resets, check_sats)` counters for flake-free parallel unit tests.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(super) fn thread_z3_query_stats() -> (usize, usize) {
    (
        THREAD_Z3_RESETS.with(|c| c.get()),
        THREAD_Z3_CHECK_SATS.with(|c| c.get()),
    )
}

/// Returns `(resets, check_sats, pushes, batch_conj_proved)` counters for Z3 query telemetry.
#[cfg(not(target_arch = "wasm32"))]
pub fn z3_query_stats() -> (usize, usize, usize, usize) {
    (
        Z3_RESET_COUNT.load(std::sync::atomic::Ordering::Relaxed),
        Z3_CHECK_SAT_COUNT.load(std::sync::atomic::Ordering::Relaxed),
        Z3_PUSH_COUNT.load(std::sync::atomic::Ordering::Relaxed),
        Z3_BATCH_CONJ_PROVED.load(std::sync::atomic::Ordering::Relaxed),
    )
}

#[cfg(target_arch = "wasm32")]
pub fn z3_query_stats() -> (usize, usize, usize, usize) {
    (0, 0, 0, 0)
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) struct Z3Checkout {
    inner: Option<PersistentZ3>,
    pub(super) from_pool: bool,
}

#[cfg(not(target_arch = "wasm32"))]
impl Z3Checkout {
    pub(super) fn checkout() -> Result<Self, String> {
        let pooled = {
            let mut guard = z3_pool().lock().unwrap_or_else(|e| e.into_inner());
            guard.pop()
        };
        if let Some(z) = pooled {
            Z3_POOL_REUSES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return Ok(Self {
                inner: Some(z),
                from_pool: true,
            });
        }
        Self::spawn_fresh()
    }

    pub(super) fn spawn_fresh() -> Result<Self, String> {
        register_z3_pool_atexit();
        let z = PersistentZ3::spawn()?;
        Z3_POOL_SPAWNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Ok(Self {
            inner: Some(z),
            from_pool: false,
        })
    }

    pub(super) fn query(
        &mut self,
        script: &str,
        vars: &BTreeMap<String, SmtSort>,
        fetch_model: bool,
        shrink: bool,
    ) -> Result<SmtOutcome, String> {
        match self.inner.as_mut() {
            Some(z) => z.query(script, vars, fetch_model, shrink),
            None => Err("z3 checkout already discarded".into()),
        }
    }

    pub(super) fn load_context(&mut self, preamble: &str) -> Result<(), String> {
        match self.inner.as_mut() {
            Some(z) => z.load_context(preamble),
            None => Err("z3 checkout already discarded".into()),
        }
    }

    pub(super) fn assert_incremental(&mut self, stmts: &str) -> Result<(), String> {
        match self.inner.as_mut() {
            Some(z) => z.assert_incremental(stmts),
            None => Err("z3 checkout already discarded".into()),
        }
    }

    pub(super) fn check_scoped_goal(
        &mut self,
        preamble: &str,
        goal_smt: &str,
        vars: &BTreeMap<String, SmtSort>,
        fetch_model: bool,
        shrink: bool,
    ) -> Result<SmtOutcome, String> {
        match self.inner.as_mut() {
            Some(z) => z.check_scoped_goal(preamble, goal_smt, vars, fetch_model, shrink),
            None => Err("z3 checkout already discarded".into()),
        }
    }

    pub(super) fn discard(&mut self) {
        drop(self.inner.take());
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for Z3Checkout {
    fn drop(&mut self) {
        if let Some(z) = self.inner.take() {
            if z.query_count < MAX_Z3_QUERIES_PER_DAEMON {
                let cap = z3_pool_capacity();
                let overflow = {
                    let mut guard = z3_pool().lock().unwrap_or_else(|e| e.into_inner());
                    if guard.len() < cap {
                        guard.push(z);
                        None
                    } else {
                        Some(z)
                    }
                };
                drop(overflow);
            }
        }
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn run_z3_with_options_timed(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
) -> (SmtOutcome, u64, u64) {
    (run_z3_with_options(script, vars, fetch_model, shrink), 0, 0)
}

#[cfg(target_arch = "wasm32")]
pub(super) fn run_z3_with_options(
    _script: &str,
    _vars: &BTreeMap<String, SmtSort>,
    _fetch_model: bool,
    _shrink: bool,
) -> SmtOutcome {
    SmtOutcome::Unknown(
        "L1 SMT solver (z3) is unavailable in browser WASM (Fail-Closed); L0 proofs, ghost E0703, and Shared-MIR model checking ran natively — run `taut check` locally for full Z3/cvc5 discharge"
            .into(),
    )
}

#[cfg(target_arch = "wasm32")]
pub(super) fn run_z3(script: &str, vars: &BTreeMap<String, SmtSort>) -> SmtOutcome {
    run_z3_with_options(script, vars, true, true)
}

#[cfg(target_arch = "wasm32")]
pub fn run_z3_oneshot(script: &str, vars: &BTreeMap<String, SmtSort>) -> SmtOutcome {
    run_z3(script, vars)
}

#[cfg(all(test, not(target_arch = "wasm32")))]
pub(super) fn run_z3(script: &str, vars: &BTreeMap<String, SmtSort>) -> SmtOutcome {
    run_z3_with_options(script, vars, true, true)
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn run_z3_with_options_timed(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
) -> (SmtOutcome, u64, u64) {
    if !telemetry::is_telemetry_enabled() {
        return (run_z3_with_options(script, vars, fetch_model, shrink), 0, 0);
    }
    let t_chk = std::time::Instant::now();
    let mut ipc_wait_us = 0u64;
    let mut z3_solve_us = 0u64;
    if let Ok(mut guard) = Z3Checkout::checkout() {
        ipc_wait_us = ipc_wait_us.saturating_add(t_chk.elapsed().as_micros() as u64);
        let t_q = std::time::Instant::now();
        match guard.query(script, vars, fetch_model, shrink) {
            Ok(outcome) => {
                z3_solve_us = z3_solve_us.saturating_add(t_q.elapsed().as_micros() as u64);
                return (outcome, ipc_wait_us, z3_solve_us);
            }
            Err(_) => {
                z3_solve_us = z3_solve_us.saturating_add(t_q.elapsed().as_micros() as u64);
                let was_pooled = guard.from_pool;
                guard.discard();
                if was_pooled {
                    let t_sp = std::time::Instant::now();
                    if let Ok(mut fresh) = Z3Checkout::spawn_fresh() {
                        ipc_wait_us =
                            ipc_wait_us.saturating_add(t_sp.elapsed().as_micros() as u64);
                        let t_q2 = std::time::Instant::now();
                        match fresh.query(script, vars, fetch_model, shrink) {
                            Ok(outcome) => {
                                z3_solve_us =
                                    z3_solve_us.saturating_add(t_q2.elapsed().as_micros() as u64);
                                return (outcome, ipc_wait_us, z3_solve_us);
                            }
                            Err(_) => {
                                z3_solve_us =
                                    z3_solve_us.saturating_add(t_q2.elapsed().as_micros() as u64);
                                fresh.discard();
                            }
                        }
                    }
                }
            }
        }
    } else {
        ipc_wait_us = ipc_wait_us.saturating_add(t_chk.elapsed().as_micros() as u64);
    }
    let t_one = std::time::Instant::now();
    let out = run_z3_oneshot(script, vars);
    z3_solve_us = z3_solve_us.saturating_add(t_one.elapsed().as_micros() as u64);
    (out, ipc_wait_us, z3_solve_us)
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn run_z3_with_options(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
) -> SmtOutcome {
    // Fast path: check out a warm `PersistentZ3` from the process-global bounded `Z3_POOL`
    // (survives `std::thread::scope` wave boundaries across Phase-1 & Phase-2 verification!).
    if let Ok(mut guard) = Z3Checkout::checkout() {
        match guard.query(script, vars, fetch_model, shrink) {
            Ok(outcome) => return outcome,
            Err(_) => {
                let was_pooled = guard.from_pool;
                guard.discard();
                if was_pooled {
                    if let Ok(mut fresh) = Z3Checkout::spawn_fresh() {
                        match fresh.query(script, vars, fetch_model, shrink) {
                            Ok(outcome) => return outcome,
                            Err(_) => fresh.discard(),
                        }
                    }
                }
            }
        }
    }

    // Fallback one-shot invocation (preserves strict Fail-Closed diagnostics if z3 missing or crashed,
    // and ONLY requests `(get-model)` after receiving `sat` so `unsat` never triggers `model is not available`).
    run_z3_oneshot(script, vars)
}

/// Runs Z3 on `script` with deterministic fallback retries on `Unknown`:
/// 1. `(check-sat-using (then simplify solve-eqs smt))` on nonlinear/product queries;
/// 2. `(set-logic ALL)` (+ simplified retry) for mandatory non-`ALL` queries (`DEF-184`,
///    protecting older Z3 4.8.12 ARM64 builds from narrowed-logic tactic timeouts);
/// 3. `(check-sat-using (then snf smt))` on quantified `int2bv` queries.
/// Returns `(outcome, winning_script_if_proved)`.
pub(super) fn run_z3_with_fallback_retries(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
    speculative: bool,
    goal: &str,
    initial_outcome: SmtOutcome,
) -> (SmtOutcome, String) {
    if taut_lean_smt::active_smt_engine() == taut_lean_smt::SmtEngineMode::TautLean {
        return (initial_outcome, script.to_string());
    }
    let mut proved_script = script.to_string();
    let mut outcome = initial_outcome;
    let is_nia_logic = script.starts_with("(set-logic QF_NIA)\n")
        || script.starts_with("(set-logic QF_UFNIA)\n");
    if matches!(outcome, SmtOutcome::Unknown(_))
        && (script.contains("(* ") || is_nia_logic)
        && (!speculative || goal.contains("(* ") || is_nia_logic)
        && let Some(retry) = super::simplified_z3_check(script)
    {
        taut_lean_smt::record_z3_call();
        let (retry_out, ipc_us, z3_us) = run_z3_with_options_timed(&retry, vars, fetch_model, shrink);
        taut_lean_smt::record_direct_z3_telemetry(&retry, "z3_retry", speculative, fetch_model, "z3_simplified_retry", 0, ipc_us, z3_us, &retry_out);
        outcome = retry_out;
        if outcome == SmtOutcome::Proved {
            proved_script = retry;
        }
    }
    if matches!(outcome, SmtOutcome::Unknown(_))
        && !speculative
        && !script.starts_with("(set-logic ALL)\n")
        && let Some(rest) = script.find('\n').map(|idx| &script[idx + 1..])
    {
        let all_script = format!("(set-logic ALL)\n{}", rest);
        taut_lean_smt::record_z3_call();
        let (all_out, ipc_us, z3_us) =
            run_z3_with_options_timed(&all_script, vars, fetch_model, shrink);
        taut_lean_smt::record_direct_z3_telemetry(&all_script, "z3_retry", speculative, fetch_model, "z3_all_logic_retry", 0, ipc_us, z3_us, &all_out);
        if all_out == SmtOutcome::Proved {
            outcome = all_out;
            proved_script = all_script;
        } else if matches!(all_out, SmtOutcome::Unknown(_))
            && (script.contains("(* ") || is_nia_logic)
            && let Some(retry_all) = super::simplified_z3_check(&all_script)
        {
            taut_lean_smt::record_z3_call();
            let (retry_out, ipc2_us, z3_2_us) =
                run_z3_with_options_timed(&retry_all, vars, fetch_model, shrink);
            taut_lean_smt::record_direct_z3_telemetry(&retry_all, "z3_retry", speculative, fetch_model, "z3_all_simplified_retry", 0, ipc2_us, z3_2_us, &retry_out);
            if retry_out == SmtOutcome::Proved {
                outcome = retry_out;
                proved_script = retry_all;
            }
        }
    }
    if matches!(outcome, SmtOutcome::Unknown(_))
        && script.contains("int2bv")
        && (script.contains("(forall ") || script.contains("(exists "))
        && let Some(retry) = super::snf_z3_check(script)
    {
        taut_lean_smt::record_z3_call();
        let (retry_out, ipc_us, z3_us) = run_z3_with_options_timed(&retry, vars, fetch_model, shrink);
        taut_lean_smt::record_direct_z3_telemetry(&retry, "z3_retry", speculative, fetch_model, "z3_snf_retry", 0, ipc_us, z3_us, &retry_out);
        outcome = retry_out;
        if outcome == SmtOutcome::Proved {
            proved_script = retry;
        }
    }
    (outcome, proved_script)
}

/// Public one-shot Z3 invocation helper (also directly unit-tested as the fallback when the
/// persistent Z3 session exits). Never sends `(get-model)` unless Z3 answers `sat`.
#[cfg(not(target_arch = "wasm32"))]
pub fn run_z3_oneshot(script: &str, vars: &BTreeMap<String, SmtSort>) -> SmtOutcome {
    let mut child = match Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            return SmtOutcome::Unknown(format!(
                "failed to launch z3 (Fail-Closed: solver required for L1 obligations): {}",
                e
            ));
        }
    };

    let Some(mut stdin) = child.stdin.take() else {
        let _ = child.kill();
        let _ = child.wait();
        return SmtOutcome::Unknown("missing one-shot z3 stdin (Fail-Closed)".into());
    };
    let Some(stdout_raw) = child.stdout.take() else {
        let _ = child.kill();
        let _ = child.wait();
        return SmtOutcome::Unknown("missing one-shot z3 stdout (Fail-Closed)".into());
    };
    let mut stdout = BufReader::new(stdout_raw);

    let core_script = script.trim_end().trim_end_matches("(get-model)").trim_end();
    if let Err(e) = stdin
        .write_all(core_script.as_bytes())
        .and_then(|_| writeln!(stdin, "\n(echo \"__TAUT_Z3_STATUS_END__\")"))
        .and_then(|_| stdin.flush())
    {
        let _ = child.kill();
        let _ = child.wait();
        return SmtOutcome::Unknown(format!("one-shot z3 write failed (Fail-Closed): {}", e));
    }

    let mut status_lines = Vec::new();
    let mut line = String::new();
    loop {
        line.clear();
        match stdout.read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {
                let t = line.trim();
                if t == "__TAUT_Z3_STATUS_END__" || t == "\"__TAUT_Z3_STATUS_END__\"" {
                    break;
                }
                if !t.is_empty() {
                    status_lines.push(t.to_string());
                }
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return SmtOutcome::Unknown(format!("one-shot z3 read failed (Fail-Closed): {}", e));
            }
        }
    }

    let z3_errors = collect_z3_errors(status_lines.iter().map(String::as_str));
    if !z3_errors.is_empty() {
        let _ = writeln!(stdin, "(exit)");
        let _ = stdin.flush();
        let _ = child.wait();
        return SmtOutcome::Unknown(format!(
            "z3 solver error (Fail-Closed): {}",
            z3_errors.join("; ")
        ));
    }

    let status = status_lines.last().map(|s| s.as_str()).unwrap_or("");
    let outcome = match status {
        "unsat" => SmtOutcome::Proved,
        "sat" => {
            if writeln!(stdin, "(get-model)\n(echo \"__TAUT_Z3_MODEL_END__\")").is_ok()
                && stdin.flush().is_ok()
            {
                let mut model_buf = String::new();
                loop {
                    line.clear();
                    match stdout.read_line(&mut line) {
                        Ok(0) | Err(_) => break,
                        Ok(_) => {
                            let t = line.trim();
                            if t == "__TAUT_Z3_MODEL_END__" || t == "\"__TAUT_Z3_MODEL_END__\"" {
                                break;
                            }
                            model_buf.push_str(&line);
                        }
                    }
                }
                let model_errors = collect_z3_errors(model_buf.lines());
                if !model_errors.is_empty() {
                    SmtOutcome::Unknown(format!(
                        "z3 model error (Fail-Closed): {}",
                        model_errors.join("; ")
                    ))
                } else {
                    SmtOutcome::Counterexample(parse_z3_model(&model_buf, vars))
                }
            } else {
                SmtOutcome::Unknown("one-shot z3 failed to request model (Fail-Closed)".into())
            }
        }
        other => SmtOutcome::Unknown(format!("z3 returned `{}` (Fail-Closed)", other)),
    };

    let _ = writeln!(stdin, "(exit)");
    let _ = stdin.flush();
    drop(stdin);
    let _ = child.wait();
    outcome
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn parse_smt_bitvec_u64(tok: &str) -> Option<u64> {
    if let Some(b) = tok.strip_prefix("#b") {
        u64::from_str_radix(b, 2).ok()
    } else if let Some(h) = tok.strip_prefix("#x") {
        u64::from_str_radix(h, 16).ok()
    } else {
        None
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn format_z3_fp_value(raw: &str, sort: SmtSort) -> Option<String> {
    let t = raw.trim();
    if t.contains("NaN") {
        return Some("NaN".into());
    }
    if t.contains("+oo") {
        return Some("+Inf".into());
    }
    if t.contains("-oo") {
        return Some("-Inf".into());
    }
    if t.contains("+zero") {
        return Some("0.0".into());
    }
    if t.contains("-zero") {
        return Some("-0.0".into());
    }
    if let Some(inner) = t.strip_prefix("(fp ").and_then(|s| s.strip_suffix(')')) {
        let parts: Vec<&str> = inner.split_whitespace().collect();
        if parts.len() == 3 {
            let sign = parse_smt_bitvec_u64(parts[0])?;
            let exp = parse_smt_bitvec_u64(parts[1])?;
            let sig = parse_smt_bitvec_u64(parts[2])?;
            if sort == SmtSort::Float32 {
                let bits = (((sign & 1) as u32) << 31)
                    | (((exp & 0xFF) as u32) << 23)
                    | ((sig & 0x7FFFFF) as u32);
                return Some(format!("{}", f32::from_bits(bits)));
            } else {
                let bits = ((sign & 1) << 63) | ((exp & 0x7FF) << 52) | (sig & 0x000F_FFFF_FFFF_FFFF);
                return Some(format!("{}", f64::from_bits(bits)));
            }
        }
    }
    None
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn parse_z3_model(stdout: &str, vars: &BTreeMap<String, SmtSort>) -> BTreeMap<String, String> {
    let mut result = BTreeMap::new();
    let lines: Vec<&str> = stdout.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("(define-fun ") {
            let mut parts = rest.split_whitespace();
            let Some(sym) = parts.next() else {
                continue;
            };
            let (orig, sort): (String, SmtSort) =
                if let Some((k, &s)) = vars.iter().find(|(k, _)| smt_ident(k) == sym) {
                    // Filter compiler-internal SSA / temporary symbols so diagnostics focus on user vars.
                    if k.starts_with("__ssa_")
                        || k.starts_with("__up_")
                        || k.starts_with("__uc_")
                        || k.starts_with("__sh_")
                        || k.starts_with("__dec_entry")
                        || k.starts_with("__call_ret_")
                    {
                        continue;
                    }
                    if let Some(rest) = k.strip_prefix("__len__") {
                        (format!("len({})", rest.replace("__", ".")), s)
                    } else {
                        (k.clone(), s)
                    }
                } else if let Some(rest) = sym.strip_prefix("__len__") {
                    // Auto-declared list/text/bytes lengths (`__len__xs`, `__len__self__buf`) -> readable `len(...)`.
                    (format!("len({})", rest.replace("__", ".")), SmtSort::Int)
                } else {
                    continue;
                };
            // Handle both single-line `(define-fun x () Int 1900)`,
            // indexed sorts `(define-fun x () (_ BitVec 64) #x0000000000000001)`,
            // and multi-line `(define-fun x () (_ BitVec 64)\n  #x0000000000000001)` / Float64!
            let _params = parts.next();
            let sort_tok = parts.next();
            let inline_val: Vec<&str> = if sort_tok == Some("(_") {
                // Skip indexed sort tokens until the closing `)` (e.g. `BitVec 64)` or `FloatingPoint 11 53)`).
                let mut rest_after_sort: Vec<&str> = Vec::new();
                let mut closed = false;
                for tok in parts {
                    if closed {
                        rest_after_sort.push(tok);
                    } else if tok.ends_with(')') {
                        closed = true;
                    }
                }
                rest_after_sort
            } else {
                parts.collect()
            };
            let val_raw = if !inline_val.is_empty() && !inline_val[0].starts_with("(_") {
                inline_val.join(" ")
            } else if let Some(next_line) = lines.get(idx + 1) {
                next_line.trim().to_string()
            } else {
                continue;
            };
            let trimmed_val = val_raw.trim();
            // Strip only the single closing paren of `(define-fun ...)` when present on the same line
            let unclosed = if trimmed_val.ends_with("))") {
                &trimmed_val[..trimmed_val.len() - 1]
            } else {
                trimmed_val.trim_end_matches(')')
            };
            if sort.is_fp() {
                if let Some(fp_str) = format_z3_fp_value(unclosed, sort) {
                    result.insert(orig.clone(), fp_str);
                    continue;
                }
            }
            let stripped = trimmed_val.trim_end_matches(')').trim();
            let val = if sort == SmtSort::Int
                && let Some(bits) = parse_smt_bitvec_u64(stripped)
            {
                (bits as i64).to_string()
            } else if let Some(neg) = stripped.strip_prefix("(- ") {
                format!("-{}", neg.trim())
            } else {
                stripped.to_string()
            };
            result.insert(orig.clone(), val);
        }
    }
    result
}



/// Executes a standalone SMT-LIB2 script with explicit model/shrink controls and strict
/// `nm:{hash}` cache segregation so `!fetch_model` speculative SAT results never poison
/// later `fetch_model == true` counterexample queries (`DEF-188` perf fix).
pub(super) fn solve_raw_smtlib_with_options(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
) -> SmtOutcome {
    solve_raw_smtlib_with_ctx(script, vars, fetch_model, shrink, false, "raw", 0)
}

pub(super) fn solve_raw_smtlib_with_ctx(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
    speculative: bool,
    kind: &'static str,
    encode_us: u64,
) -> SmtOutcome {
    let mut hasher = Sha256::new();
    hasher.update(script.as_bytes());
    let hash = format!("{:x}", hasher.finalize());
    let mode = taut_lean_smt::active_smt_engine();
    let cache_key = taut_lean_smt::vc_cache_key_for_mode(&hash, mode);
    let nm_hash = cache_key
        .as_ref()
        .filter(|_| !fetch_model)
        .map(|ck| format!("nm:{}", ck));

    if let Some(ref ck) = cache_key {
        let guard = cache().lock().unwrap();
        if let Some(hit) = guard
            .get(ck)
            .cloned()
            .or_else(|| nm_hash.as_ref().and_then(|k| guard.get(k).cloned()))
        {
            drop(guard);
            if hit == SmtOutcome::Proved {
                maybe_record_proved_cert(&hash, script);
            }
            return hit;
        }
    }
    let outcome = taut_lean_smt::solve_smt_script_with_ctx(
        script,
        vars,
        fetch_model,
        shrink,
        speculative,
        false,
        telemetry::TelemetryQueryCtx::new(kind, speculative, fetch_model, encode_us),
    );
    if outcome == SmtOutcome::Proved {
        maybe_record_proved_cert(&hash, script);
    }
    if let Some(ck) = cache_key {
        match &outcome {
            SmtOutcome::Proved => insert_vc_cache(ck, outcome.clone()),
            SmtOutcome::Counterexample(_) => {
                let key = nm_hash.unwrap_or(ck);
                insert_vc_cache(key, outcome.clone());
            }
            SmtOutcome::Unknown(_) => {}
        }
    }
    outcome
}

/// Executes a standalone SMT-LIB2 script (used for strictly sound IEEE-754 RNE Real-abstraction
/// fallbacks when `QF_FP` bit-blasting hits `rlimit` on bounded finite nonlinear expressions).
pub fn solve_raw_smtlib(script: &str, vars: &BTreeMap<String, SmtSort>) -> SmtOutcome {
    solve_raw_smtlib_with_options(script, vars, true, true)
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod z3_pool_tests {
    use super::*;

    #[test]
    fn wave6a_z3_pool_reuses_daemons_across_thread_scopes_and_cleans_up() {
        shutdown_z3_pool();
        let (spawns_before, reuses_before) = z3_pool_stats();
        let vars = BTreeMap::from([("x".to_string(), SmtSort::Int)]);
        // Simulate 3 separate verifier waves that spawn & destroy scoped threads.
        for wave in 0..3i64 {
            let results: Vec<SmtOutcome> = std::thread::scope(|s| {
                let mut handles = Vec::new();
                for lane in 0..2i64 {
                    let vars_ref = &vars;
                    handles.push(s.spawn(move || {
                        let c = wave * 100 + lane + 1;
                        let script = if lane == 0 {
                            format!(
                                "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (>= x {}))\n(assert (not (>= (+ x 1) {})))\n(check-sat)\n",
                                c,
                                c + 1
                            )
                        } else {
                            format!(
                                "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x {}))\n(assert (not (= x {})))\n(check-sat)\n",
                                c,
                                c + 1
                            )
                        };
                        run_z3(&script, vars_ref)
                    }));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            });
            assert_eq!(results[0], SmtOutcome::Proved, "wave {} lane 0 UNSAT", wave);
            assert!(
                matches!(results[1], SmtOutcome::Counterexample(_)),
                "wave {} lane 1 SAT expected counterexample, got {:?}",
                wave,
                results[1]
            );
        }
        let (spawns_after, reuses_after) = z3_pool_stats();
        let spawns_delta = spawns_after - spawns_before;
        let reuses_delta = reuses_after - reuses_before;
        assert!(
            reuses_delta >= 2,
            "expected Z3_POOL to reuse warm daemons across thread scopes (spawns={}, reuses={})",
            spawns_delta,
            reuses_delta
        );
        assert!(
            spawns_delta <= 4,
            "expected bounded Z3_POOL spawns across 6 queries in 3 waves (spawns={}, reuses={})",
            spawns_delta,
            reuses_delta
        );
        shutdown_z3_pool();
    }
}

