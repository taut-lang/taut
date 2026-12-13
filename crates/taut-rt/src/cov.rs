//! Thin host FFI adapter for the single-source C11 dynamic coverage runtime
//! (`crates/taut-rt-src/c/taut_cov.c`), used by Cranelift JIT `taut test --coverage`.

use std::collections::BTreeMap;

unsafe extern "C" {
    pub safe fn taut_cov_hit(site_id: i64);
    pub safe fn taut_cov_reset();
    pub safe fn taut_cov_max_site() -> i64;
    pub safe fn taut_cov_get(site_id: i64) -> u64;
}

/// Zero all live coverage counters before executing a JIT test run.
pub fn reset() {
    taut_cov_reset();
}

/// Snapshot all non-zero coverage site hit counts recorded in the host process.
pub fn snapshot() -> BTreeMap<i64, u64> {
    let max_site = taut_cov_max_site();
    let mut out = BTreeMap::new();
    for sid in 0..max_site {
        let cnt = taut_cov_get(sid);
        if cnt > 0 {
            out.insert(sid, cnt);
        }
    }
    out
}
