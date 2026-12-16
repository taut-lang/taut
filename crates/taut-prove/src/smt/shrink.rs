#[cfg(not(target_arch = "wasm32"))]
use super::*;

#[cfg(not(target_arch = "wasm32"))]
const MAX_SHRINK_VARS: usize = 8;
#[cfg(not(target_arch = "wasm32"))]
const MAX_SHRINK_CHECKS: usize = 24;

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone)]
struct ShrinkVar {
    model_key: String,
    smt_sym: String,
    is_bv64: bool,
}

#[cfg(not(target_arch = "wasm32"))]
fn smt_int_lit(v: i128) -> String {
    if v < 0 {
        format!("(- {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn smt_bv64_lit(v: i128) -> Option<String> {
    let v64 = i64::try_from(v).ok()?;
    Some(format!("#x{:016x}", v64 as u64))
}

#[cfg(not(target_arch = "wasm32"))]
fn assert_var_eq(var: &ShrinkVar, val: i128) -> Option<String> {
    if var.is_bv64 {
        let lit = smt_bv64_lit(val)?;
        Some(format!("(assert (= {} {}))", var.smt_sym, lit))
    } else {
        Some(format!("(assert (= {} {}))", var.smt_sym, smt_int_lit(val)))
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn assert_var_abs_le(var: &ShrinkVar, bound: i128) -> Option<String> {
    if bound < 0 {
        return None;
    }
    if var.is_bv64 {
        let hi = smt_bv64_lit(bound)?;
        let lo = smt_bv64_lit(-bound)?;
        Some(format!(
            "(assert (and (bvsle {} {}) (bvsle {} {})))",
            lo, var.smt_sym, var.smt_sym, hi
        ))
    } else {
        Some(format!(
            "(assert (and (<= {} {}) (<= {} {})))",
            smt_int_lit(-bound),
            var.smt_sym,
            var.smt_sym,
            smt_int_lit(bound)
        ))
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn is_pinned_const_in_script(script: &str, smt_sym: &str, is_bv64: bool) -> bool {
    let prefix = format!("(assert (= {} ", smt_sym);
    for line in script.lines() {
        let Some(rest) = line.trim().strip_prefix(&prefix) else {
            continue;
        };
        let Some(rhs) = rest.strip_suffix("))") else {
            continue;
        };
        let rhs = rhs.trim();
        if is_bv64 {
            if rhs.starts_with("#x") || rhs.starts_with("#b") {
                return true;
            }
        } else if rhs.bytes().all(|b| b.is_ascii_digit())
            || rhs
                .strip_prefix("(- ")
                .and_then(|s| s.strip_suffix(')'))
                .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        {
            return true;
        }
    }
    false
}

#[cfg(not(target_arch = "wasm32"))]
fn collect_shrink_vars(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    model: &BTreeMap<String, String>,
) -> Vec<ShrinkVar> {
    let is_qfbv_large = vars.len() > 16 && script.contains("(set-logic QF_BV)");
    let max_vars = if is_qfbv_large { 4 } else { MAX_SHRINK_VARS };
    let mut out = Vec::new();
    let mut seen_syms = BTreeSet::new();
    for (k, v_str) in model {
        if out.len() >= max_vars {
            break;
        }
        if v_str.parse::<i128>().is_err() {
            continue;
        }
        if k.starts_with("old__") || k.starts_with("__") {
            continue;
        }
        let smt_sym = if let Some(inner) = k.strip_prefix("len(").and_then(|s| s.strip_suffix(')')) {
            format!("__len__{}", inner.replace('.', "__"))
        } else if let Some((orig_k, sort)) = vars.iter().find(|(vk, _)| vk.as_str() == k.as_str()) {
            if *sort != SmtSort::Int {
                continue;
            }
            smt_ident(orig_k)
        } else {
            continue;
        };
        if !seen_syms.insert(smt_sym.clone()) {
            continue;
        }
        let decl_int = format!("(declare-const {} Int)", smt_sym);
        let decl_bv = format!("(declare-const {} (_ BitVec 64))", smt_sym);
        let is_bv64 = if script.contains(&decl_bv) {
            true
        } else if script.contains(&decl_int) {
            false
        } else {
            continue;
        };
        if is_pinned_const_in_script(script, &smt_sym, is_bv64) {
            continue;
        }
        out.push(ShrinkVar {
            model_key: k.clone(),
            smt_sym,
            is_bv64,
        });
    }
    out
}

#[cfg(not(target_arch = "wasm32"))]
impl PersistentZ3 {
    /// Runs a single incremental `(push 1) ... (check-sat)` probe; if `sat`, reads the model
    /// and pops the frame before returning `Ok(Some(model))`. Never leaves an unbalanced push.
    fn probe_shrunk_model(
        &mut self,
        assertions: &str,
        vars: &BTreeMap<String, SmtSort>,
    ) -> Result<Option<BTreeMap<String, String>>, String> {
        writeln!(
            self.stdin,
            "(push 1)\n{}\n(check-sat)\n(echo \"__TAUT_Z3_STATUS_END__\")",
            assertions
        )
        .map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        Z3_PUSH_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Z3_CHECK_SAT_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);

        let mut status_lines = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("persistent z3 EOF during shrink".into());
            }
            let t = line.trim();
            if t == "__TAUT_Z3_STATUS_END__" || t == "\"__TAUT_Z3_STATUS_END__\"" {
                break;
            }
            if !t.is_empty() {
                status_lines.push(t.to_string());
            }
        }
        let errors = collect_z3_errors(status_lines.iter().map(String::as_str));
        let is_sat = errors.is_empty() && status_lines.last().map(String::as_str) == Some("sat");
        let shrunk = if is_sat {
            writeln!(self.stdin, "(get-model)\n(echo \"__TAUT_Z3_MODEL_END__\")")
                .map_err(|e| e.to_string())?;
            self.stdin.flush().map_err(|e| e.to_string())?;
            let mut model_buf = String::new();
            loop {
                line.clear();
                let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
                if n == 0 {
                    return Err("persistent z3 EOF during shrink get-model".into());
                }
                let t = line.trim();
                if t == "__TAUT_Z3_MODEL_END__" || t == "\"__TAUT_Z3_MODEL_END__\"" {
                    break;
                }
                model_buf.push_str(&line);
            }
            let model_errors = collect_z3_errors(model_buf.lines());
            if model_errors.is_empty() {
                let parsed = parse_z3_model(&model_buf, vars);
                if parsed.is_empty() { None } else { Some(parsed) }
            } else {
                None
            }
        } else {
            None
        };
        writeln!(self.stdin, "(pop 1)\n(echo \"__TAUT_Z3_POP_END__\")")
            .map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                return Err("persistent z3 EOF during shrink pop".into());
            }
            let t = line.trim();
            if t == "__TAUT_Z3_POP_END__" || t == "\"__TAUT_Z3_POP_END__\"" {
                break;
            }
        }
        Ok(shrunk)
    }

    /// Fast 2-step incremental counterexample shrinking pass on an active `sat` solver context:
    ///   Step 1: global magnitude tightening (`|v| <= B` for `B in [1, 16, 256]`)
    ///   Step 2: per-variable minimization toward `0`, `±1`, and smaller boundary magnitudes.
    /// Every accepted assignment is re-confirmed `sat` by Z3 against the full original query.
    pub(super) fn shrink_sat_model(
        &mut self,
        script: &str,
        vars: &BTreeMap<String, SmtSort>,
        initial_model: BTreeMap<String, String>,
    ) -> Result<BTreeMap<String, String>, String> {
        if initial_model.is_empty() || script.contains("(check-sat-using") {
            return Ok(initial_model);
        }
        let shrink_vars = collect_shrink_vars(script, vars, &initial_model);
        if shrink_vars.is_empty() {
            return Ok(initial_model);
        }
        let mut best_model = initial_model;
        let max_abs = shrink_vars
            .iter()
            .filter_map(|v| best_model.get(&v.model_key)?.parse::<i128>().ok())
            .map(i128::unsigned_abs)
            .max()
            .unwrap_or(0);
        if max_abs == 0 {
            return Ok(best_model);
        }

        // Tighten rlimit slightly for fast shrinking; next query always runs `(reset)`.
        let _ = writeln!(self.stdin, "(set-option :rlimit 50000)");
        let mut checks = 0usize;
        let mut pinned_prefix = String::new();

        // Step 1: Global box shrinking (`|v| <= 1`, `16`, `256`).
        for &box_bound in &[1i128, 16, 256] {
            if max_abs <= box_bound as u128 || checks >= MAX_SHRINK_CHECKS {
                break;
            }
            let mut box_asserts = String::new();
            let mut all_ok = true;
            for sv in &shrink_vars {
                if let Some(a) = assert_var_abs_le(sv, box_bound) {
                    box_asserts.push_str(&a);
                    box_asserts.push('\n');
                } else {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok || box_asserts.is_empty() {
                continue;
            }
            checks += 1;
            if let Some(m) = self.probe_shrunk_model(&box_asserts, vars)? {
                best_model = m;
                pinned_prefix = box_asserts;
                break;
            }
        }

        // Step 2: Per-variable greedy shrinking toward `0`, `1`, `-1`, and halved boundaries.
        for sv in &shrink_vars {
            if checks >= MAX_SHRINK_CHECKS {
                break;
            }
            let Some(mut cur_val) = best_model
                .get(&sv.model_key)
                .and_then(|s| s.parse::<i128>().ok())
            else {
                continue;
            };
            if cur_val != 0 {
                // 2a. Try small canonical values `0`, `1`, `-1` with strictly smaller magnitude.
                let mut exact_cands: Vec<i128> = vec![0];
                if cur_val.unsigned_abs() > 1 {
                    exact_cands.push(1);
                    exact_cands.push(-1);
                } else if cur_val == -1 {
                    exact_cands.push(1);
                }
                let mut shrunk_exact = false;
                for cand in exact_cands {
                    if checks >= MAX_SHRINK_CHECKS {
                        break;
                    }
                    let Some(eq_a) = assert_var_eq(sv, cand) else {
                        continue;
                    };
                    let combined = format!("{}{}\n", pinned_prefix, eq_a);
                    checks += 1;
                    if let Some(m) = self.probe_shrunk_model(&combined, vars)? {
                        best_model = m;
                        cur_val = cand;
                        shrunk_exact = true;
                        break;
                    }
                }
                // 2b. If still `|cur_val| > 2`, run up to 3 binary-halving magnitude shrinks toward boundary.
                if !shrunk_exact && cur_val.unsigned_abs() > 2 {
                    let mut lo_unsat: i128 = 1;
                    let mut hi_sat: i128 = cur_val.unsigned_abs().min(i64::MAX as u128) as i128;
                    for _ in 0..3 {
                        if checks >= MAX_SHRINK_CHECKS || hi_sat <= lo_unsat + 1 {
                            break;
                        }
                        let mid = lo_unsat + (hi_sat - lo_unsat) / 2;
                        let Some(box_a) = assert_var_abs_le(sv, mid) else {
                            break;
                        };
                        let combined = format!("{}{}\n", pinned_prefix, box_a);
                        checks += 1;
                        if let Some(m) = self.probe_shrunk_model(&combined, vars)? {
                            best_model = m;
                            if let Some(nv) = best_model
                                .get(&sv.model_key)
                                .and_then(|s| s.parse::<i128>().ok())
                            {
                                cur_val = nv;
                                hi_sat = nv.unsigned_abs().min(mid as u128) as i128;
                            } else {
                                hi_sat = mid;
                            }
                        } else {
                            lo_unsat = mid;
                        }
                    }
                }
            }
            // Pin this variable's shrunk value while shrinking subsequent variables.
            if let Some(eq_pin) = assert_var_eq(sv, cur_val) {
                pinned_prefix.push_str(&eq_pin);
                pinned_prefix.push('\n');
            }
        }

        Ok(best_model)
    }
}
