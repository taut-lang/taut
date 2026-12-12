//! Per-Package Public-Interface Digest Isolation for `taut-verify::db`.
//!
//! Splits per-package verification cache dependencies into:
//! - Same-package full signatures (`user_pkg_sig_hashes[own_pkg]`): includes private items.
//! - Downstream-visible public interface (`user_pkg_pub_interface_hashes[dep_pkg]`):
//!   strictly captures `pub` / `pub(pkg)` declarations, signatures, `requires`/`ensures`/
//!   `modifies`/purity/`attrs`, trait `impl`s, and non-`@verify.opaque` `pub pure` bodies
//!   (plus transitively unfolded pure helpers referenced from public surface), while
//!   strictly excluding private function bodies, private helpers, comments, whitespace,
//!   spans, and `NodeId`s.

use crate::db::{
    FN_VERIFY_CACHE_VERSION, PureDepEntry, Sha256FmtWriter, collect_transitive_pure_hashes,
    write_span_agnostic_debug,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_syntax::{Attr, Item};

pub(crate) fn is_verify_opaque_attrs(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        let n = a.name.as_str();
        n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
    })
}

pub(crate) fn item_is_pub_visible(item: &Item) -> bool {
    match item {
        Item::Fn(d) => d.is_pub || d.is_pub_pkg,
        Item::Record(d) => d.is_pub || d.is_pub_pkg,
        Item::Enum(d) => d.is_pub || d.is_pub_pkg,
        Item::TypeAlias(d) => d.is_pub || d.is_pub_pkg,
        Item::Union(d) => d.is_pub || d.is_pub_pkg,
        Item::Bitfield(d) => d.is_pub || d.is_pub_pkg,
        Item::Const(d) => d.is_pub || d.is_pub_pkg,
        Item::ExternFn(d) => d.is_pub || d.is_pub_pkg,
        Item::Interface(d) => d.is_pub || d.is_pub_pkg,
        Item::Macro(d) => d.is_pub || d.is_pub_pkg,
        Item::AttrDecl(d) => d.is_pub || d.is_pub_pkg,
        _ => false,
    }
}

pub(crate) fn item_stable_key(item: &Item) -> String {
    match item {
        Item::Fn(d) => format!("fn:{}", d.name),
        Item::Record(d) => format!("record:{}", d.name),
        Item::Enum(d) => format!("enum:{}", d.name),
        Item::TypeAlias(d) => format!("type:{}", d.name),
        Item::Union(d) => format!("union:{}", d.name),
        Item::Bitfield(d) => format!("bitfield:{}", d.name),
        Item::Const(d) => format!("const:{}", d.name),
        Item::ExternFn(d) => format!("extern:{}", d.name),
        Item::Interface(d) => format!("iface:{}", d.name),
        Item::Macro(d) => format!("macro:{}", d.name),
        Item::AttrDecl(d) => format!("attr:{}", d.name),
        _ => "other".to_string(),
    }
}

/// Deterministic per-package accumulator for downstream-visible public interface digests.
#[derive(Default)]
pub(crate) struct PkgPubInterfaceAcc {
    entries: BTreeMap<u32, Vec<(String, String)>>,
    pub_pure_roots: BTreeMap<u32, BTreeSet<String>>,
}

impl PkgPubInterfaceAcc {
    pub(crate) fn ensure_pkg(&mut self, pkg_id: u32) {
        self.entries.entry(pkg_id).or_default();
        self.pub_pure_roots.entry(pkg_id).or_default();
    }

    pub(crate) fn push_entry(&mut self, pkg_id: u32, key: String, payload: String) {
        self.entries.entry(pkg_id).or_default().push((key, payload));
    }

    pub(crate) fn extend_pure_roots(&mut self, pkg_id: u32, refs: &BTreeSet<String>) {
        if !refs.is_empty() {
            self.pub_pure_roots
                .entry(pkg_id)
                .or_default()
                .extend(refs.iter().cloned());
        }
    }

    pub(crate) fn finish(
        self,
        pure_by_sym: &BTreeMap<String, Vec<PureDepEntry>>,
        fn_sig_refs: &BTreeMap<String, BTreeSet<String>>,
    ) -> BTreeMap<u32, String> {
        let mut out = BTreeMap::new();
        for (pid, list) in self.entries {
            let mut hashed_entries: Vec<(String, String)> = list
                .into_iter()
                .map(|(k, line)| {
                    let mut ew = Sha256FmtWriter::new();
                    write_span_agnostic_debug(&mut ew, &line);
                    (k, ew.finish_hex())
                })
                .collect();
            hashed_entries.sort();
            let mut w = Sha256FmtWriter::new();
            let _ = writeln!(w, "pkg_pub_iface:{}:{}", FN_VERIFY_CACHE_VERSION, pid);
            for (k, eh) in hashed_entries {
                let _ = writeln!(w, "e:{}:{}", k, eh);
            }
            if let Some(roots) = self.pub_pure_roots.get(&pid) {
                let unfolded = collect_transitive_pure_hashes(roots, pure_by_sym, fn_sig_refs);
                for (cid, bh) in unfolded {
                    let _ = writeln!(w, "pub_unfolded_pure:{}:{}", cid, bh);
                }
            }
            out.insert(pid, w.finish_hex());
        }
        out
    }
}
