//! Multi-Package Split KIR Compilation & Capability-Gated Parallel Scheduling (`FPD-009`).
//!
//! Decomposed from `driver.rs` (`H15`) to keep split-unit scheduling, lock-free reentrant
//! `.kbc` compilation, and legacy RSS-bounded fallbacks modular and cleanly unit-tested.

use super::driver::{
    KovaTarget, invoke_kova_compile_wire, kova_opt_flag, unique_temp_path,
    write_kir_or_kbc_wire_owned,
};
use super::ffi_bridge::{
    MAX_KOVA_KBC_MEM_INPUT_BYTES, can_use_kbc_mem_in_process,
    can_use_kbc_mem_reentrant_in_process, check_static_libkova_abi, explicit_kova_lib_override,
    find_libkova_path, try_compile_kbc_mem_in_process, try_compile_kbc_mem_reentrant_in_process,
};
use super::kbc::encode_kir_text_to_kbc;
use super::split::{for_each_split_kir_unit, plan_split_kir_units};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Outcome of attempting per-package split KIR compilation.
pub(crate) enum SplitCompileOutcome {
    Compiled {
        objs: Vec<(PathBuf, bool)>,
        hits: usize,
        total: usize,
    },
    /// Monolithic KIR text returned untouched when fewer than 2 split units exist.
    FallbackSingle(String),
}

/// Streams a multi-package KIR module into per-package split units, resolves content-addressed
/// `.o` cache hits, drops the monolithic `kir_text` BEFORE compiling any missing unit, and
/// schedules compilation with capability-gated bounded concurrency (`TAUT_KOVA_JOBS`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_split_kir_units_to_objs(
    kir_text: String,
    module_name: &str,
    kir_fn_to_pkg: &BTreeMap<String, u32>,
    pkg_buckets: &BTreeMap<u32, String>,
    inline_leaf_max_insts: usize,
    kova_bin: Option<&Path>,
    target: &KovaTarget,
    opt_level: &str,
    debug_info: bool,
    build_cache_dir: Option<&Path>,
    no_cache: bool,
    kova_fp: &str,
    sanitize_env: &str,
) -> Result<SplitCompileOutcome, String> {
    struct PendingSplitJob {
        idx: usize,
        bucket: String,
        kir_bytes: usize,
        kbc_bytes_len: usize,
        kbc_bytes: Option<Vec<u8>>,
        wire_path: Option<PathBuf>,
        remove_wire: bool,
        tmp_obj_path: PathBuf,
        cache_path: Option<PathBuf>,
    }
    impl Drop for PendingSplitJob {
        fn drop(&mut self) {
            if self.remove_wire
                && let Some(wp) = &self.wire_path
            {
                let _ = fs::remove_file(wp);
            }
        }
    }
    let has_explicit_kova_lib = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && explicit_kova_lib_override().is_some();
    let has_static_libkova = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && !has_explicit_kova_lib
        && check_static_libkova_abi().is_some_and(|r| r.is_ok());
    let has_inproc_libkova =
        has_explicit_kova_lib || has_static_libkova || find_libkova_path(kova_bin).is_some();
    let force_subproc = env::var("TAUT_KOVA_SUBPROC").ok().as_deref() == Some("1");
    let use_isolated_subproc = force_subproc || (!has_inproc_libkova && kova_bin.is_some());
    let has_reentrant_kbc_mem = !use_isolated_subproc
        && has_inproc_libkova
        && !debug_info
        && can_use_kbc_mem_reentrant_in_process(kova_bin);
    let exec_mode = if use_isolated_subproc {
        KovaSplitExecMode::IsolatedSubproc
    } else if has_reentrant_kbc_mem {
        KovaSplitExecMode::InProcReentrant
    } else if has_static_libkova {
        KovaSplitExecMode::InProcStaticLegacy
    } else {
        KovaSplitExecMode::InProcDynamicLegacy
    };
    let use_inproc_kbc_mem = !use_isolated_subproc
        && has_inproc_libkova
        && !debug_info
        && (has_reentrant_kbc_mem || can_use_kbc_mem_in_process(kova_bin));

    let pkg_cache_dir = if no_cache {
        None
    } else {
        build_cache_dir.map(|d| {
            let sub = d.join("kova_pkg_v1");
            let _ = fs::create_dir_all(&sub);
            sub
        })
    };
    let opt_tag = opt_level.trim().trim_start_matches('-').to_ascii_lowercase();

    // FPD-009 Fast Path: When either (a) in-process `libkova` exports lock-free
    // `kova_compile_kbc_mem_reentrant` (zero mutable globals, zero temp `.kbc` files), or
    // (b) `IsolatedSubproc` (`TAUT_KOVA_SUBPROC=1` / CLI-only) uses isolated `kova` processes,
    // run per-unit KIR assembly + SHA-256 cache lookup + `.kbc` encoding + compilation fused
    // inside parallel LPT-ordered worker threads, dropping `unit.kir_text`, `kbc`, and
    // `obj_bytes` immediately after each stage to keep peak RSS low.
    if matches!(
        exec_mode,
        KovaSplitExecMode::InProcReentrant | KovaSplitExecMode::IsolatedSubproc
    ) {
        let Some(plan) = plan_split_kir_units(
            &kir_text,
            module_name,
            kir_fn_to_pkg,
            pkg_buckets,
            inline_leaf_max_insts,
        ) else {
            return Ok(SplitCompileOutcome::FallbackSingle(kir_text));
        };
        let total_units = plan.unit_count();
        let mut lpt_order: Vec<usize> = (0..total_units).collect();
        lpt_order.sort_by(|&a, &b| {
            plan.units[b]
                .est_kir_bytes
                .cmp(&plan.units[a].est_kir_bytes)
                .then_with(|| a.cmp(&b))
        });

        let max_workers = resolve_kova_split_workers(exec_mode, total_units);
        let compile_planned_unit =
            |unit_idx: usize| -> Result<(usize, PathBuf, bool, bool), String> {
                let unit = plan.assemble_unit(unit_idx);
                let unit_cache_path = pkg_cache_dir.as_ref().map(|pcd| {
                    let mut h = Sha256::new();
                    h.update(b"kova-pkg-obj-v3-def149-perceus-live0-r12\0");
                    h.update(kova_fp.as_bytes());
                    h.update(b"\0");
                    h.update(sanitize_env.as_bytes());
                    h.update(b"\0");
                    h.update(target.kova_name.as_bytes());
                    h.update(b"\0");
                    h.update(opt_level.as_bytes());
                    h.update([debug_info as u8]);
                    h.update(unit.kir_text.as_bytes());
                    let digest = h.finalize();
                    let hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
                    pcd.join(format!(
                        "pkg_{}_{}__{}.{}",
                        unit.bucket, opt_tag, hex, target.obj_ext
                    ))
                });
                if let Some(cp) = &unit_cache_path
                    && cp.is_file()
                {
                    taut_syntax::cache::touch_if_stale(cp);
                    drop(unit);
                    return Ok((unit_idx, cp.clone(), false, true));
                }

                let unit_tag = unit.unit_tag;
                let bucket = unit.bucket;
                let tmp_obj_path = unique_cache_tmp_obj_path(
                    pkg_cache_dir.as_deref(),
                    &unit_tag,
                    unit_idx,
                    target.obj_ext,
                );

                if exec_mode == KovaSplitExecMode::IsolatedSubproc {
                    let bin_ref = kova_bin.ok_or_else(|| {
                        "Kova CLI binary unavailable for subprocess build".to_string()
                    })?;
                    let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
                    let mut cmd = Command::new(bin_ref);
                    cmd.arg("compile")
                        .arg(&wp)
                        .arg(target.kova_name)
                        .arg(&tmp_obj_path);
                    if let Some(fl) = kova_opt_flag(opt_level) {
                        cmd.arg(fl);
                    }
                    if debug_info {
                        cmd.arg("-g");
                    }
                    let out = cmd.output();
                    if rm {
                        let _ = fs::remove_file(&wp);
                    }
                    match out {
                        Ok(o) if o.status.success() => {}
                        Ok(o) => {
                            let _ = fs::remove_file(&tmp_obj_path);
                            return Err(format!(
                                "split unit `{}` failed: `kova compile` exit {:?}:\n{}\n{}",
                                bucket,
                                o.status.code(),
                                String::from_utf8_lossy(&o.stdout),
                                String::from_utf8_lossy(&o.stderr)
                            ));
                        }
                        Err(e) => {
                            let _ = fs::remove_file(&tmp_obj_path);
                            return Err(format!(
                                "split unit `{}` failed: failed to execute `{}`: {e}",
                                bucket,
                                bin_ref.display()
                            ));
                        }
                    }
                } else {
                    let wire_bytes: Option<Vec<u8>> = match encode_kir_text_to_kbc(&unit.kir_text) {
                        Ok(kbc) => {
                            drop(unit.kir_text);
                            if kbc.len() <= MAX_KOVA_KBC_MEM_INPUT_BYTES {
                                Some(kbc)
                            } else {
                                let wp = unique_temp_path(&unit_tag, "kbc");
                                fs::write(&wp, &kbc)
                                    .map_err(|e| format!("failed to write temp KBC: {e}"))?;
                                drop(kbc);
                                let r = invoke_kova_compile_wire(
                                    kova_bin,
                                    &wp,
                                    target,
                                    opt_level,
                                    debug_info,
                                    None,
                                    false,
                                    false,
                                    &tmp_obj_path,
                                );
                                let _ = fs::remove_file(&wp);
                                r.map_err(|e| format!("split unit `{}` failed: {}", bucket, e))?;
                                None
                            }
                        }
                        Err(_) if unit.kir_text.len() <= MAX_KOVA_KBC_MEM_INPUT_BYTES => {
                            Some(unit.kir_text.into_bytes())
                        }
                        Err(_) => {
                            let (wp, rm) =
                                write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
                            let r = invoke_kova_compile_wire(
                                kova_bin,
                                &wp,
                                target,
                                opt_level,
                                debug_info,
                                None,
                                false,
                                false,
                                &tmp_obj_path,
                            );
                            if rm {
                                let _ = fs::remove_file(&wp);
                            }
                            r.map_err(|e| format!("split unit `{}` failed: {}", bucket, e))?;
                            None
                        }
                    };

                    if let Some(in_bytes) = wire_bytes {
                        let mem_res = try_compile_kbc_mem_reentrant_in_process(
                            kova_bin,
                            &in_bytes,
                            target.kova_name,
                            opt_level,
                            false,
                            None,
                        );
                        match mem_res {
                            Some(Ok(obj_bytes)) => {
                                drop(in_bytes);
                                let wr = fs::write(&tmp_obj_path, &obj_bytes).map_err(|e| {
                                    format!(
                                        "split unit `{}` failed to write in-memory Kova output `{}`: {e}",
                                        bucket,
                                        tmp_obj_path.display()
                                    )
                                });
                                drop(obj_bytes);
                                if let Err(err) = wr {
                                    let _ = fs::remove_file(&tmp_obj_path);
                                    return Err(err);
                                }
                            }
                            Some(Err(err)) => {
                                drop(in_bytes);
                                let _ = fs::remove_file(&tmp_obj_path);
                                return Err(format!("split unit `{}` failed: {}", bucket, err));
                            }
                            None => {
                                let wp = unique_temp_path(&unit_tag, "kbc");
                                fs::write(&wp, &in_bytes)
                                    .map_err(|e| format!("failed to write temp KBC: {e}"))?;
                                drop(in_bytes);
                                let r = invoke_kova_compile_wire(
                                    kova_bin,
                                    &wp,
                                    target,
                                    opt_level,
                                    debug_info,
                                    None,
                                    false,
                                    false,
                                    &tmp_obj_path,
                                );
                                let _ = fs::remove_file(&wp);
                                if let Err(err) = r {
                                    let _ = fs::remove_file(&tmp_obj_path);
                                    return Err(format!("split unit `{}` failed: {}", bucket, err));
                                }
                            }
                        }
                    }
                }

                if let Some(cp) = unit_cache_path {
                    let (final_path, is_tmp) = publish_cached_obj(tmp_obj_path, cp);
                    Ok((unit_idx, final_path, is_tmp, false))
                } else {
                    Ok((unit_idx, tmp_obj_path, true, false))
                }
            };

        let mut obj_slots: Vec<Option<(PathBuf, bool)>> = vec![None; total_units];
        let mut cache_hits = 0usize;
        let mut unit_errors: Vec<(usize, String)> = Vec::new();

        if max_workers <= 1 {
            for unit_idx in lpt_order {
                match compile_planned_unit(unit_idx) {
                    Ok((idx, p, is_tmp, hit)) => {
                        obj_slots[idx] = Some((p, is_tmp));
                        if hit {
                            cache_hits += 1;
                        }
                    }
                    Err(e) => {
                        unit_errors.push((unit_idx, e));
                        break;
                    }
                }
            }
        } else {
            let next_pos = std::sync::atomic::AtomicUsize::new(0);
            let abort = std::sync::atomic::AtomicBool::new(false);
            let results: std::sync::Mutex<Vec<(usize, Result<(PathBuf, bool, bool), String>)>> =
                std::sync::Mutex::new(Vec::with_capacity(total_units));
            std::thread::scope(|s| {
                let order_ref = &lpt_order;
                let pos_ref = &next_pos;
                let abort_ref = &abort;
                let res_ref = &results;
                let compile_ref = &compile_planned_unit;
                for _ in 0..max_workers {
                    s.spawn(move || loop {
                        if abort_ref.load(std::sync::atomic::Ordering::Acquire) {
                            break;
                        }
                        let pos = pos_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if pos >= order_ref.len() {
                            break;
                        }
                        let unit_idx = order_ref[pos];
                        let out = match compile_ref(unit_idx) {
                            Ok((_, p, is_tmp, hit)) => Ok((p, is_tmp, hit)),
                            Err(e) => {
                                abort_ref.store(true, std::sync::atomic::Ordering::Release);
                                Err(e)
                            }
                        };
                        res_ref
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .push((unit_idx, out));
                    });
                }
            });
            for (unit_idx, item) in results.into_inner().unwrap_or_else(|e| e.into_inner()) {
                match item {
                    Ok((p, is_tmp, hit)) => {
                        obj_slots[unit_idx] = Some((p, is_tmp));
                        if hit {
                            cache_hits += 1;
                        }
                    }
                    Err(e) => unit_errors.push((unit_idx, e)),
                }
            }
        }

        drop(plan);
        drop(kir_text);

        if !unit_errors.is_empty() {
            unit_errors.sort_by_key(|(idx, _)| *idx);
            for slot in obj_slots.into_iter().flatten() {
                if slot.1 {
                    let _ = fs::remove_file(&slot.0);
                }
            }
            return Err(unit_errors.into_iter().next().unwrap().1);
        }

        let objs: Vec<(PathBuf, bool)> = obj_slots.into_iter().flatten().collect();
        return Ok(SplitCompileOutcome::Compiled {
            objs,
            hits: cache_hits,
            total: total_units,
        });
    }

    let mut obj_slots: Vec<Option<(PathBuf, bool)>> = Vec::new();
    let mut pending_jobs: Vec<PendingSplitJob> = Vec::new();
    let mut inmem_kbc_bytes = 0usize;
    let mut cache_hits = 0usize;

    let streamed_total = for_each_split_kir_unit(
        &kir_text,
        module_name,
        kir_fn_to_pkg,
        pkg_buckets,
        inline_leaf_max_insts,
        |idx, total, unit| {
            if obj_slots.len() < total {
                obj_slots.resize(total, None);
            }
            let unit_cache_path = pkg_cache_dir.as_ref().map(|pcd| {
                let mut h = Sha256::new();
                h.update(b"kova-pkg-obj-v3-def149-perceus-live0-r12\0");
                h.update(kova_fp.as_bytes());
                h.update(b"\0");
                h.update(sanitize_env.as_bytes());
                h.update(b"\0");
                h.update(target.kova_name.as_bytes());
                h.update(b"\0");
                h.update(opt_level.as_bytes());
                h.update([debug_info as u8]);
                h.update(unit.kir_text.as_bytes());
                let digest = h.finalize();
                let hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
                pcd.join(format!(
                    "pkg_{}_{}__{}.{}",
                    unit.bucket, opt_tag, hex, target.obj_ext
                ))
            });

            if let Some(cp) = &unit_cache_path
                && cp.is_file()
            {
                taut_syntax::cache::touch_if_stale(cp);
                obj_slots[idx] = Some((cp.clone(), false));
                cache_hits += 1;
                drop(unit);
                return Ok(());
            }

            let unit_tag = unit.unit_tag;
            let kir_len = unit.kir_text.len();
            let (kbc_bytes_len, kbc_bytes, wire_path, remove_wire) = if use_inproc_kbc_mem {
                match encode_kir_text_to_kbc(&unit.kir_text) {
                    Ok(kbc) => {
                        drop(unit.kir_text);
                        let kbc_len = kbc.len();
                        // Keep small/medium unit KBC buffers in RAM up to `MAX_INMEM_KBC_BUDGET_BYTES`;
                        // immediately spill giant or over-budget units to temp `.kbc` wire files and
                        // free the buffer so 45–76 MB KIR builds never retain large KBC queues in RAM.
                        if should_keep_kbc_in_memory(kir_len, kbc_len, inmem_kbc_bytes) {
                            inmem_kbc_bytes += kbc_len;
                            (kbc_len, Some(kbc), None, false)
                        } else {
                            let wp = unique_temp_path(&unit_tag, "kbc");
                            fs::write(&wp, &kbc)
                                .map_err(|e| format!("failed to write temp KBC: {e}"))?;
                            drop(kbc);
                            (kbc_len, None, Some(wp), true)
                        }
                    }
                    Err(_) => {
                        let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
                        (0, None, Some(wp), rm)
                    }
                }
            } else {
                let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
                (0, None, Some(wp), rm)
            };
            let tmp_obj_path = unique_cache_tmp_obj_path(
                pkg_cache_dir.as_deref(),
                &unit_tag,
                idx,
                target.obj_ext,
            );
            pending_jobs.push(PendingSplitJob {
                idx,
                bucket: unit.bucket,
                kir_bytes: kir_len,
                kbc_bytes_len,
                kbc_bytes,
                wire_path,
                remove_wire,
                tmp_obj_path,
                cache_path: unit_cache_path,
            });
            Ok(())
        },
    )?;

    let Some(total_units) = streamed_total else {
        return Ok(SplitCompileOutcome::FallbackSingle(kir_text));
    };
    drop(kir_text);

    let compile_one_job = |mut job: PendingSplitJob| -> Result<(usize, PathBuf, bool), String> {
        let res: Result<(), String> = if use_isolated_subproc {
            let bin_ref = kova_bin
                .ok_or_else(|| "Kova CLI binary unavailable for subprocess build".to_string())?;
            let wp = job
                .wire_path
                .as_deref()
                .ok_or_else(|| format!("split unit `{}` missing wire file", job.bucket))?;
            let mut cmd = Command::new(bin_ref);
            cmd.arg("compile")
                .arg(wp)
                .arg(target.kova_name)
                .arg(&job.tmp_obj_path);
            if let Some(fl) = kova_opt_flag(opt_level) {
                cmd.arg(fl);
            }
            let out = cmd.output();
            if job.remove_wire {
                let _ = fs::remove_file(wp);
                job.remove_wire = false;
            }
            match out {
                Ok(o) if o.status.success() => Ok(()),
                Ok(o) => Err(format!(
                    "`kova compile` exit {:?}:\n{}\n{}",
                    o.status.code(),
                    String::from_utf8_lossy(&o.stdout),
                    String::from_utf8_lossy(&o.stderr)
                )),
                Err(e) => Err(format!("failed to execute `{}`: {e}", bin_ref.display())),
            }
        } else if let Some(kbc) = job.kbc_bytes.take() {
            let mem_res = try_compile_kbc_mem_in_process(
                kova_bin,
                &kbc,
                target.kova_name,
                opt_level,
                debug_info,
                None,
            );
            match mem_res {
                Some(Ok(obj_bytes)) => {
                    drop(kbc);
                    let wr = fs::write(&job.tmp_obj_path, &obj_bytes).map_err(|e| {
                        format!(
                            "failed to write in-memory Kova output `{}`: {e}",
                            job.tmp_obj_path.display()
                        )
                    });
                    drop(obj_bytes);
                    wr
                }
                Some(Err(err)) => {
                    drop(kbc);
                    Err(err)
                }
                None => {
                    let wp = unique_temp_path(&job.bucket, "kbc");
                    fs::write(&wp, &kbc).map_err(|e| format!("failed to write temp KBC: {e}"))?;
                    drop(kbc);
                    let r = invoke_kova_compile_wire(
                        kova_bin,
                        &wp,
                        target,
                        opt_level,
                        debug_info,
                        None,
                        false,
                        false,
                        &job.tmp_obj_path,
                    );
                    let _ = fs::remove_file(&wp);
                    r
                }
            }
        } else {
            let wp = job
                .wire_path
                .as_deref()
                .ok_or_else(|| format!("split unit `{}` missing wire file", job.bucket))?;
            let r = invoke_kova_compile_wire(
                kova_bin,
                wp,
                target,
                opt_level,
                debug_info,
                None,
                false,
                false,
                &job.tmp_obj_path,
            );
            if job.remove_wire {
                let _ = fs::remove_file(wp);
                job.remove_wire = false;
            }
            r
        };

        if let Err(err) = res {
            let _ = fs::remove_file(&job.tmp_obj_path);
            return Err(format!("split unit `{}` failed: {}", job.bucket, err));
        }
        if let Some(cp) = job.cache_path.take() {
            let (final_path, is_tmp) =
                publish_cached_obj(std::mem::take(&mut job.tmp_obj_path), cp);
            Ok((job.idx, final_path, is_tmp))
        } else {
            Ok((job.idx, std::mem::take(&mut job.tmp_obj_path), true))
        }
    };

    let mut giant_jobs: Vec<PendingSplitJob> = Vec::new();
    let mut normal_jobs: Vec<PendingSplitJob> = Vec::new();
    for job in pending_jobs {
        if is_giant_kova_split_unit(job.kir_bytes, job.kbc_bytes_len) {
            giant_jobs.push(job);
        } else {
            normal_jobs.push(job);
        }
    }

    let mut first_err: Option<String> = None;
    for job in giant_jobs {
        match compile_one_job(job) {
            Ok((idx, p, is_tmp)) => obj_slots[idx] = Some((p, is_tmp)),
            Err(e) => {
                first_err = Some(e);
                break;
            }
        }
    }

    if first_err.is_none() && !normal_jobs.is_empty() {
        let max_workers = resolve_kova_split_workers(exec_mode, normal_jobs.len());
        if max_workers <= 1 {
            for job in normal_jobs {
                match compile_one_job(job) {
                    Ok((idx, p, is_tmp)) => obj_slots[idx] = Some((p, is_tmp)),
                    Err(e) => {
                        first_err = Some(e);
                        break;
                    }
                }
            }
        } else {
            let queue = std::sync::Mutex::new(normal_jobs);
            let results: std::sync::Mutex<Vec<Result<(usize, PathBuf, bool), String>>> =
                std::sync::Mutex::new(Vec::new());
            std::thread::scope(|s| {
                let q_ref = &queue;
                let res_ref = &results;
                let compile_ref = &compile_one_job;
                for _ in 0..max_workers {
                    s.spawn(move || loop {
                        let next = q_ref.lock().unwrap_or_else(|e| e.into_inner()).pop();
                        let Some(job) = next else {
                            break;
                        };
                        let item = compile_ref(job);
                        res_ref.lock().unwrap_or_else(|e| e.into_inner()).push(item);
                    });
                }
            });
            for item in results.into_inner().unwrap_or_else(|e| e.into_inner()) {
                match item {
                    Ok((idx, p, is_tmp)) => obj_slots[idx] = Some((p, is_tmp)),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    }
                }
            }
        }
    }

    if let Some(err) = first_err {
        for slot in obj_slots.into_iter().flatten() {
            if slot.1 {
                let _ = fs::remove_file(&slot.0);
            }
        }
        return Err(err);
    }

    let objs: Vec<(PathBuf, bool)> = obj_slots.into_iter().flatten().collect();
    Ok(SplitCompileOutcome::Compiled {
        objs,
        hits: cache_hits,
        total: total_units,
    })
}

/// Generate a globally unique temporary object path inside `pkg_cache_dir` (same filesystem as
/// the content-addressed cache destination for atomic `fs::rename`) using a monotonic process-wide
/// `AtomicU64` sequence counter so concurrent in-process builds sharing a cache directory NEVER
/// collide on the same temp `.o` file (`FPD-009` R1 P1-2).
pub(crate) fn unique_cache_tmp_obj_path(
    pkg_cache_dir: Option<&Path>,
    unit_tag: &str,
    unit_idx: usize,
    obj_ext: &str,
) -> PathBuf {
    static TMP_OBJ_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = TMP_OBJ_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    if let Some(pcd) = pkg_cache_dir {
        pcd.join(format!(
            "tmp_{}_{}_{}_{}.{}",
            unit_tag,
            std::process::id(),
            unit_idx,
            seq,
            obj_ext
        ))
    } else {
        unique_temp_path(unit_tag, obj_ext)
    }
}

/// Atomically publish `tmp_obj_path` to content-addressed cache destination `cp`, tolerating
/// concurrent publication of the identical immutable cache entry without clobbering it.
fn publish_cached_obj(tmp_obj_path: PathBuf, cp: PathBuf) -> (PathBuf, bool) {
    if fs::rename(&tmp_obj_path, &cp).is_ok() {
        (cp, false)
    } else if cp.is_file() {
        let _ = fs::remove_file(&tmp_obj_path);
        (cp, false)
    } else if fs::copy(&tmp_obj_path, &cp).is_ok() {
        let _ = fs::remove_file(&tmp_obj_path);
        (cp, false)
    } else {
        (tmp_obj_path, true)
    }
}

/// Threshold above which a legacy Kova split unit is scheduled sequentially so two giant compiler
/// heaps never overlap in peak RSS (`1 MiB` KIR text or `256 KiB` encoded KBC).
pub(crate) const GIANT_KOVA_SPLIT_KIR_BYTES: usize = 1_048_576;
pub(crate) const GIANT_KOVA_SPLIT_KBC_BYTES: usize = 262_144;
/// Maximum cumulative in-memory KBC bytes retained across pending split units before spilling
/// subsequent units to temp `.kbc` wire files and freeing their buffers immediately (`DEF-147`).
pub(crate) const MAX_INMEM_KBC_BUDGET_BYTES: usize = 4 * 1024 * 1024;

pub(crate) fn is_giant_kova_split_unit(kir_bytes: usize, kbc_bytes: usize) -> bool {
    kir_bytes >= GIANT_KOVA_SPLIT_KIR_BYTES || kbc_bytes >= GIANT_KOVA_SPLIT_KBC_BYTES
}

pub(crate) fn should_keep_kbc_in_memory(
    kir_bytes: usize,
    kbc_bytes: usize,
    used_budget: usize,
) -> bool {
    !is_giant_kova_split_unit(kir_bytes, kbc_bytes)
        && used_budget.saturating_add(kbc_bytes) <= MAX_INMEM_KBC_BUDGET_BYTES
}

/// Execution mode governing Kova split-unit concurrency invariants (`FPD-009`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum KovaSplitExecMode {
    /// External `kova` CLI subprocesses (isolated address spaces).
    IsolatedSubproc,
    /// In-process `libkova` exporting lock-free `kova_compile_kbc_mem_reentrant` (`!debug`).
    InProcReentrant,
    /// Statically linked legacy `libkova.a` without `kova_compile_kbc_mem_reentrant` (or `-g`).
    InProcStaticLegacy,
    /// Dynamically loaded legacy `libkova.{dylib,so,dll}` without `kova_compile_kbc_mem_reentrant`
    /// (or `-g`). ALWAYS fails closed to `1` worker regardless of `TAUT_KOVA_JOBS`.
    InProcDynamicLegacy,
}

/// Formal capability-gated split-unit concurrency policy (`FPD-009`):
/// - `InProcDynamicLegacy`: ALWAYS clamped to `1` (fail-closed; legacy `dlopen` `libkova` touches
///   global error state and MUST NOT run concurrently even if `TAUT_KOVA_JOBS > 1`).
/// - `InProcReentrant`: unlocks lock-free parallel compilation (`min(cpus, 8)` by default),
///   always honoring explicit `TAUT_KOVA_JOBS=N`.
/// - `InProcStaticLegacy`: defaults to `1` for minimal peak RSS, honoring explicit `TAUT_KOVA_JOBS=N`.
/// - `IsolatedSubproc`: defaults to `min(cpus, 2)`, honoring explicit `TAUT_KOVA_JOBS=N`.
pub(crate) fn resolve_kova_split_workers_for_mode(
    mode: KovaSplitExecMode,
    num_jobs: usize,
    env_override: Option<usize>,
    available_cpus: usize,
) -> usize {
    if num_jobs <= 1 {
        return num_jobs.max(1);
    }
    if mode == KovaSplitExecMode::InProcDynamicLegacy {
        return 1;
    }
    let default_workers = match mode {
        KovaSplitExecMode::InProcReentrant => available_cpus.clamp(1, 8),
        KovaSplitExecMode::IsolatedSubproc => available_cpus.clamp(1, 2),
        KovaSplitExecMode::InProcStaticLegacy | KovaSplitExecMode::InProcDynamicLegacy => 1,
    };
    let desired = env_override.filter(|&n| n >= 1).unwrap_or(default_workers);
    desired.min(num_jobs).max(1)
}

#[cfg(test)]
pub(crate) fn resolve_kova_split_workers_with_override(
    has_static_libkova: bool,
    use_isolated_subproc: bool,
    num_jobs: usize,
    env_override: Option<usize>,
    available_cpus: usize,
) -> usize {
    let mode = if use_isolated_subproc {
        KovaSplitExecMode::IsolatedSubproc
    } else if has_static_libkova {
        KovaSplitExecMode::InProcStaticLegacy
    } else {
        KovaSplitExecMode::InProcDynamicLegacy
    };
    resolve_kova_split_workers_for_mode(mode, num_jobs, env_override, available_cpus)
}

pub(crate) fn resolve_kova_split_workers(mode: KovaSplitExecMode, num_jobs: usize) -> usize {
    let env_override = env::var("TAUT_KOVA_JOBS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n >= 1);
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2);
    resolve_kova_split_workers_for_mode(mode, num_jobs, env_override, cpus)
}

/// One pre-assembled dirty `KirUnit` job for incremental per-unit compilation (`T3`).
pub(crate) struct PreparedKirUnitJob {
    pub(crate) unit: super::split::KirUnit,
    /// Optional pre-emit MIR-hash `.o` destination in `kova_pkg_v1/` (`munit_*.o`).
    pub(crate) mir_cache_obj_path: Option<PathBuf>,
}

/// Compiles a batch of pre-assembled dirty `KirUnit`s (or shared helper unit) using the exact
/// capability-gated concurrency and two-level `kova_pkg_v1` caching (`pkg_*.o` KIR-content hit +
/// `munit_*.o` MIR-key publish) used by `compile_split_kir_units_to_objs`.
///
/// Returns `Vec<(obj_path, is_temp, kir_cache_hit)>` in the exact input order.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_prepared_kir_units(
    jobs: Vec<PreparedKirUnitJob>,
    kova_bin: Option<&Path>,
    target: &KovaTarget,
    opt_level: &str,
    debug_info: bool,
    pkg_cache_dir: Option<&Path>,
    kova_fp: &str,
    sanitize_env: &str,
) -> Result<Vec<(PathBuf, bool, bool)>, String> {
    if jobs.is_empty() {
        return Ok(Vec::new());
    }
    let has_explicit_kova_lib = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && explicit_kova_lib_override().is_some();
    let has_static_libkova = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && !has_explicit_kova_lib
        && check_static_libkova_abi().is_some_and(|r| r.is_ok());
    let has_inproc_libkova =
        has_explicit_kova_lib || has_static_libkova || find_libkova_path(kova_bin).is_some();
    let force_subproc = env::var("TAUT_KOVA_SUBPROC").ok().as_deref() == Some("1");
    let use_isolated_subproc = force_subproc || (!has_inproc_libkova && kova_bin.is_some());
    let has_reentrant_kbc_mem = !use_isolated_subproc
        && has_inproc_libkova
        && !debug_info
        && can_use_kbc_mem_reentrant_in_process(kova_bin);
    let exec_mode = if use_isolated_subproc {
        KovaSplitExecMode::IsolatedSubproc
    } else if has_reentrant_kbc_mem {
        KovaSplitExecMode::InProcReentrant
    } else if has_static_libkova {
        KovaSplitExecMode::InProcStaticLegacy
    } else {
        KovaSplitExecMode::InProcDynamicLegacy
    };
    let use_inproc_kbc_mem = !use_isolated_subproc
        && has_inproc_libkova
        && !debug_info
        && (has_reentrant_kbc_mem || can_use_kbc_mem_in_process(kova_bin));
    let opt_tag = opt_level.trim().trim_start_matches('-').to_ascii_lowercase();
    let total = jobs.len();
    let mut lpt_order: Vec<usize> = (0..total).collect();
    lpt_order.sort_by(|&a, &b| {
        jobs[b]
            .unit
            .kir_text
            .len()
            .cmp(&jobs[a].unit.kir_text.len())
            .then_with(|| a.cmp(&b))
    });
    let max_workers = resolve_kova_split_workers(exec_mode, total);

    let compile_one = |job_idx: usize,
                       job: PreparedKirUnitJob|
     -> Result<(PathBuf, bool, bool), String> {
        let PreparedKirUnitJob {
            unit,
            mir_cache_obj_path,
        } = job;
        let kir_cache_path = pkg_cache_dir.map(|pcd| {
            let mut h = Sha256::new();
            h.update(b"kova-pkg-obj-v3-def149-perceus-live0-r12\0");
            h.update(kova_fp.as_bytes());
            h.update(b"\0");
            h.update(sanitize_env.as_bytes());
            h.update(b"\0");
            h.update(target.kova_name.as_bytes());
            h.update(b"\0");
            h.update(opt_level.as_bytes());
            h.update([debug_info as u8]);
            h.update(unit.kir_text.as_bytes());
            let digest = h.finalize();
            let hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
            pcd.join(format!(
                "pkg_{}_{}__{}.{}",
                unit.bucket, opt_tag, hex, target.obj_ext
            ))
        });

        let publish_to_mir_cache = |src_obj: &Path, dst_mir: &Path| {
            if src_obj == dst_mir || dst_mir.is_file() {
                return;
            }
            let tmp_link = unique_cache_tmp_obj_path(
                dst_mir.parent(),
                &format!("ml_{}", job_idx),
                job_idx,
                target.obj_ext,
            );
            if fs::hard_link(src_obj, &tmp_link).is_ok() || fs::copy(src_obj, &tmp_link).is_ok() {
                let _ = publish_cached_obj(tmp_link, dst_mir.to_path_buf());
            } else {
                let _ = fs::remove_file(&tmp_link);
            }
        };

        if let Some(kp) = &kir_cache_path
            && kp.is_file()
        {
            if let Some(mp) = &mir_cache_obj_path {
                publish_to_mir_cache(kp, mp);
                if mp.is_file() {
                    return Ok((mp.clone(), false, true));
                }
            }
            return Ok((kp.clone(), false, true));
        }

        let unit_tag = unit.unit_tag;
        let bucket = unit.bucket;
        let tmp_obj_path =
            unique_cache_tmp_obj_path(pkg_cache_dir, &unit_tag, job_idx, target.obj_ext);

        if exec_mode == KovaSplitExecMode::IsolatedSubproc {
            let bin_ref = kova_bin
                .ok_or_else(|| "Kova CLI binary unavailable for subprocess build".to_string())?;
            let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
            let mut cmd = Command::new(bin_ref);
            cmd.arg("compile")
                .arg(&wp)
                .arg(target.kova_name)
                .arg(&tmp_obj_path);
            if let Some(fl) = kova_opt_flag(opt_level) {
                cmd.arg(fl);
            }
            if debug_info {
                cmd.arg("-g");
            }
            let out = cmd.output();
            if rm {
                let _ = fs::remove_file(&wp);
            }
            match out {
                Ok(o) if o.status.success() => {}
                Ok(o) => {
                    let _ = fs::remove_file(&tmp_obj_path);
                    return Err(format!(
                        "split unit `{}` failed: `kova compile` exit {:?}:\n{}\n{}",
                        bucket,
                        o.status.code(),
                        String::from_utf8_lossy(&o.stdout),
                        String::from_utf8_lossy(&o.stderr)
                    ));
                }
                Err(e) => {
                    let _ = fs::remove_file(&tmp_obj_path);
                    return Err(format!(
                        "split unit `{}` failed: failed to execute `{}`: {e}",
                        bucket,
                        bin_ref.display()
                    ));
                }
            }
        } else if use_inproc_kbc_mem {
            let wire_bytes: Option<Vec<u8>> = match encode_kir_text_to_kbc(&unit.kir_text) {
                Ok(kbc) => {
                    drop(unit.kir_text);
                    if kbc.len() <= MAX_KOVA_KBC_MEM_INPUT_BYTES {
                        Some(kbc)
                    } else {
                        let wp = unique_temp_path(&unit_tag, "kbc");
                        fs::write(&wp, &kbc)
                            .map_err(|e| format!("failed to write temp KBC: {e}"))?;
                        drop(kbc);
                        let r = invoke_kova_compile_wire(
                            kova_bin,
                            &wp,
                            target,
                            opt_level,
                            debug_info,
                            None,
                            false,
                            false,
                            &tmp_obj_path,
                        );
                        let _ = fs::remove_file(&wp);
                        r.map_err(|e| format!("split unit `{}` failed: {}", bucket, e))?;
                        None
                    }
                }
                Err(_) if unit.kir_text.len() <= MAX_KOVA_KBC_MEM_INPUT_BYTES => {
                    Some(unit.kir_text.into_bytes())
                }
                Err(_) => {
                    let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
                    let r = invoke_kova_compile_wire(
                        kova_bin,
                        &wp,
                        target,
                        opt_level,
                        debug_info,
                        None,
                        false,
                        false,
                        &tmp_obj_path,
                    );
                    if rm {
                        let _ = fs::remove_file(&wp);
                    }
                    r.map_err(|e| format!("split unit `{}` failed: {}", bucket, e))?;
                    None
                }
            };
            if let Some(in_bytes) = wire_bytes {
                let mem_res = if has_reentrant_kbc_mem {
                    try_compile_kbc_mem_reentrant_in_process(
                        kova_bin,
                        &in_bytes,
                        target.kova_name,
                        opt_level,
                        false,
                        None,
                    )
                } else {
                    try_compile_kbc_mem_in_process(
                        kova_bin,
                        &in_bytes,
                        target.kova_name,
                        opt_level,
                        false,
                        None,
                    )
                };
                match mem_res {
                    Some(Ok(obj_bytes)) => {
                        drop(in_bytes);
                        let wr = fs::write(&tmp_obj_path, &obj_bytes).map_err(|e| {
                            format!(
                                "split unit `{}` failed to write in-memory Kova output `{}`: {e}",
                                bucket,
                                tmp_obj_path.display()
                            )
                        });
                        drop(obj_bytes);
                        if let Err(err) = wr {
                            let _ = fs::remove_file(&tmp_obj_path);
                            return Err(err);
                        }
                    }
                    Some(Err(err)) => {
                        drop(in_bytes);
                        let _ = fs::remove_file(&tmp_obj_path);
                        return Err(format!("split unit `{}` failed: {}", bucket, err));
                    }
                    None => {
                        let wp = unique_temp_path(&unit_tag, "kbc");
                        fs::write(&wp, &in_bytes)
                            .map_err(|e| format!("failed to write temp KBC: {e}"))?;
                        drop(in_bytes);
                        let r = invoke_kova_compile_wire(
                            kova_bin,
                            &wp,
                            target,
                            opt_level,
                            debug_info,
                            None,
                            false,
                            false,
                            &tmp_obj_path,
                        );
                        let _ = fs::remove_file(&wp);
                        if let Err(err) = r {
                            let _ = fs::remove_file(&tmp_obj_path);
                            return Err(format!("split unit `{}` failed: {}", bucket, err));
                        }
                    }
                }
            }
        } else {
            let (wp, rm) = write_kir_or_kbc_wire_owned(unit.kir_text, &unit_tag, None)?;
            let r = invoke_kova_compile_wire(
                kova_bin,
                &wp,
                target,
                opt_level,
                debug_info,
                None,
                false,
                false,
                &tmp_obj_path,
            );
            if rm {
                let _ = fs::remove_file(&wp);
            }
            if let Err(err) = r {
                let _ = fs::remove_file(&tmp_obj_path);
                return Err(format!("split unit `{}` failed: {}", bucket, err));
            }
        }

        if let Some(kp) = kir_cache_path {
            let (final_path, is_tmp) = publish_cached_obj(tmp_obj_path, kp);
            if !is_tmp
                && let Some(mp) = &mir_cache_obj_path
            {
                publish_to_mir_cache(&final_path, mp);
                if mp.is_file() {
                    return Ok((mp.clone(), false, false));
                }
            }
            Ok((final_path, is_tmp, false))
        } else if let Some(mp) = mir_cache_obj_path {
            let (final_path, is_tmp) = publish_cached_obj(tmp_obj_path, mp);
            Ok((final_path, is_tmp, false))
        } else {
            Ok((tmp_obj_path, true, false))
        }
    };

    let mut slots: Vec<Option<(PathBuf, bool, bool)>> = vec![None; total];
    let mut errors: Vec<(usize, String)> = Vec::new();
    if max_workers <= 1 || !matches!(exec_mode, KovaSplitExecMode::InProcReentrant | KovaSplitExecMode::IsolatedSubproc) {
        let mut job_opts: Vec<Option<PreparedKirUnitJob>> = jobs.into_iter().map(Some).collect();
        for idx in lpt_order {
            let job = job_opts[idx].take().unwrap();
            match compile_one(idx, job) {
                Ok(res) => slots[idx] = Some(res),
                Err(e) => {
                    errors.push((idx, e));
                    break;
                }
            }
        }
    } else {
        let in_slots: Vec<std::sync::Mutex<Option<PreparedKirUnitJob>>> = jobs
            .into_iter()
            .map(|j| std::sync::Mutex::new(Some(j)))
            .collect();
        let out_slots: Vec<std::sync::Mutex<Option<Result<(PathBuf, bool, bool), String>>>> =
            (0..total).map(|_| std::sync::Mutex::new(None)).collect();
        let next_pos = std::sync::atomic::AtomicUsize::new(0);
        let abort = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|s| {
            let order_ref = &lpt_order;
            let in_ref = &in_slots;
            let out_ref = &out_slots;
            let pos_ref = &next_pos;
            let abort_ref = &abort;
            let compile_ref = &compile_one;
            for _ in 0..max_workers {
                s.spawn(move || loop {
                    if abort_ref.load(std::sync::atomic::Ordering::Acquire) {
                        break;
                    }
                    let pos = pos_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= order_ref.len() {
                        break;
                    }
                    let idx = order_ref[pos];
                    let Some(job) = in_ref[idx]
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .take()
                    else {
                        continue;
                    };
                    let res = compile_ref(idx, job);
                    if res.is_err() {
                        abort_ref.store(true, std::sync::atomic::Ordering::Release);
                    }
                    *out_ref[idx].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
                });
            }
        });
        for (idx, sl) in out_slots.into_iter().enumerate() {
            match sl.into_inner().unwrap_or_else(|e| e.into_inner()) {
                Some(Ok(v)) => slots[idx] = Some(v),
                Some(Err(e)) => errors.push((idx, e)),
                None => {}
            }
        }
    }

    if !errors.is_empty() {
        errors.sort_by_key(|(idx, _)| *idx);
        for item in slots.into_iter().flatten() {
            if item.1 {
                let _ = fs::remove_file(&item.0);
            }
        }
        return Err(errors.into_iter().next().unwrap().1);
    }
    Ok(slots.into_iter().flatten().collect())
}
