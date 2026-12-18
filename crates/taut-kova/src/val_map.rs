//! Dense `Vec`-backed `MirVal` map and bitset containers for hot `taut-kova` analysis/lowering
//! passes (`T3`).
//!
//! `MirVal(pub u32)` values are dense 0-based SSA value indices within each `MirFunction`
//! (typically `0..500`, max `~10,000` in very large interpreter loops). Replacing `BTreeMap<MirVal, T>`
//! and `BTreeSet<MirVal>` with `Vec`-indexed storage eliminates `O(log V)` tree pointer chasing on
//! every instruction lookup while preserving 100% deterministic ascending `MirVal` iteration order
//! and failing safe via a sparse `BTreeMap`/`BTreeSet` overflow bucket if any synthetic ID `>= 65_536`.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::MirVal;

/// Maximum dense inline `MirVal.0` index; values `>= DENSE_LIMIT` spill cleanly to `BTreeMap`/`BTreeSet`.
const DENSE_LIMIT: usize = 65_536;

/// Dense `Vec`-indexed map keyed by `MirVal`, with O(1) `get`/`insert`/`remove` for dense IDs
/// and strictly deterministic ascending `MirVal` iteration order.
#[derive(Debug, Clone)]
pub(crate) struct MirValMap<T> {
    dense: Vec<Option<T>>,
    overflow: Option<Box<BTreeMap<MirVal, T>>>,
    len: usize,
    edits: u64,
}

impl<T> Default for MirValMap<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[allow(dead_code)]
impl<T> MirValMap<T> {
    #[inline]
    pub(crate) fn new() -> Self {
        Self {
            dense: Vec::new(),
            overflow: None,
            len: 0,
            edits: 0,
        }
    }

    #[inline]
    pub(crate) fn with_capacity(cap: usize) -> Self {
        Self {
            dense: Vec::with_capacity(cap.min(DENSE_LIMIT)),
            overflow: None,
            len: 0,
            edits: 0,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Monotonic counter incremented on every value change (used for exact fixed-point early exit).
    #[inline]
    pub(crate) fn edit_count(&self) -> u64 {
        self.edits
    }

    #[inline]
    pub(crate) fn get(&self, key: &MirVal) -> Option<&T> {
        let idx = key.0 as usize;
        if idx < DENSE_LIMIT {
            self.dense.get(idx).and_then(Option::as_ref)
        } else {
            self.overflow.as_deref().and_then(|m| m.get(key))
        }
    }

    #[inline]
    pub(crate) fn get_mut(&mut self, key: &MirVal) -> Option<&mut T> {
        let idx = key.0 as usize;
        if idx < DENSE_LIMIT {
            self.dense.get_mut(idx).and_then(Option::as_mut)
        } else {
            self.overflow.as_deref_mut().and_then(|m| m.get_mut(key))
        }
    }

    #[inline]
    pub(crate) fn contains_key(&self, key: &MirVal) -> bool {
        self.get(key).is_some()
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: MirVal, val: T) -> Option<T>
    where
        T: PartialEq,
    {
        let idx = key.0 as usize;
        if idx < DENSE_LIMIT {
            if idx >= self.dense.len() {
                self.dense.resize_with(idx + 1, || None);
            }
            let changed = self.dense[idx].as_ref() != Some(&val);
            let prev = self.dense[idx].replace(val);
            if prev.is_none() {
                self.len += 1;
            }
            if changed {
                self.edits = self.edits.wrapping_add(1);
            }
            prev
        } else {
            let map = self.overflow.get_or_insert_with(|| Box::new(BTreeMap::new()));
            let changed = map.get(&key) != Some(&val);
            let prev = map.insert(key, val);
            if prev.is_none() {
                self.len += 1;
            }
            if changed {
                self.edits = self.edits.wrapping_add(1);
            }
            prev
        }
    }

    /// Inserts `val` only if `key` is currently absent; returns `&mut T`.
    #[inline]
    pub(crate) fn or_insert(&mut self, key: MirVal, val: T) -> &mut T {
        let idx = key.0 as usize;
        if idx < DENSE_LIMIT {
            if idx >= self.dense.len() {
                self.dense.resize_with(idx + 1, || None);
            }
            if self.dense[idx].is_none() {
                self.dense[idx] = Some(val);
                self.len += 1;
                self.edits = self.edits.wrapping_add(1);
            }
            self.dense[idx].as_mut().unwrap()
        } else {
            let map = self.overflow.get_or_insert_with(|| Box::new(BTreeMap::new()));
            if !map.contains_key(&key) {
                map.insert(key, val);
                self.len += 1;
                self.edits = self.edits.wrapping_add(1);
            }
            map.get_mut(&key).unwrap()
        }
    }

    /// Entry API matching `BTreeMap::entry` (`and_modify` / `or_insert` / `or_insert_with` / `or_default`).
    #[inline]
    pub(crate) fn entry(&mut self, key: MirVal) -> MirValEntry<'_, T> {
        MirValEntry { map: self, key }
    }

    #[inline]
    pub(crate) fn remove(&mut self, key: &MirVal) -> Option<T> {
        let idx = key.0 as usize;
        if idx < DENSE_LIMIT {
            let prev = self.dense.get_mut(idx).and_then(Option::take);
            if prev.is_some() {
                self.len -= 1;
                self.edits = self.edits.wrapping_add(1);
            }
            prev
        } else {
            let prev = self.overflow.as_deref_mut().and_then(|m| m.remove(key));
            if prev.is_some() {
                self.len -= 1;
                self.edits = self.edits.wrapping_add(1);
            }
            prev
        }
    }

    pub(crate) fn into_btree_map(self) -> BTreeMap<MirVal, T> {
        let mut out = BTreeMap::new();
        for (idx, slot) in self.dense.into_iter().enumerate() {
            if let Some(v) = slot {
                out.insert(MirVal(idx as u32), v);
            }
        }
        if let Some(ov) = self.overflow {
            out.extend(*ov);
        }
        out
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (MirVal, &T)> {
        let dense_iter = self
            .dense
            .iter()
            .enumerate()
            .filter_map(|(idx, slot)| slot.as_ref().map(|v| (MirVal(idx as u32), v)));
        let ov_iter = self
            .overflow
            .as_deref()
            .into_iter()
            .flat_map(|m| m.iter().map(|(&k, v)| (k, v)));
        dense_iter.chain(ov_iter)
    }
}

/// Minimal entry handle for `MirValMap::entry`.
pub(crate) struct MirValEntry<'a, T> {
    map: &'a mut MirValMap<T>,
    key: MirVal,
}

impl<'a, T> MirValEntry<'a, T> {
    #[inline]
    pub(crate) fn or_insert(self, val: T) -> &'a mut T {
        self.map.or_insert(self.key, val)
    }

    #[inline]
    pub(crate) fn or_insert_with<F: FnOnce() -> T>(self, f: F) -> &'a mut T {
        if self.map.contains_key(&self.key) {
            self.map.get_mut(&self.key).unwrap()
        } else {
            let v = f();
            self.map.or_insert(self.key, v)
        }
    }

    #[inline]
    pub(crate) fn or_default(self) -> &'a mut T
    where
        T: Default,
    {
        self.or_insert_with(T::default)
    }

    #[inline]
    pub(crate) fn and_modify<F: FnOnce(&mut T)>(self, f: F) -> Self {
        if let Some(v) = self.map.get_mut(&self.key) {
            f(v);
        }
        self
    }
}

/// Dense `Vec<u64>` bitset keyed by `MirVal`, with O(1) membership/insert and deterministic order.
#[derive(Debug, Clone, Default)]
pub(crate) struct MirValSet {
    words: Vec<u64>,
    overflow: Option<Box<BTreeSet<MirVal>>>,
    len: usize,
}

#[allow(dead_code)]
impl MirValSet {
    #[inline]
    pub(crate) fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub(crate) fn contains(&self, key: &MirVal) -> bool {
        let idx = key.0 as usize;
        if idx < DENSE_LIMIT {
            let w = idx >> 6;
            self.words
                .get(w)
                .is_some_and(|&word| (word & (1u64 << (idx & 63))) != 0)
        } else {
            self.overflow.as_deref().is_some_and(|s| s.contains(key))
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: MirVal) -> bool {
        let idx = key.0 as usize;
        if idx < DENSE_LIMIT {
            let w = idx >> 6;
            if w >= self.words.len() {
                self.words.resize(w + 1, 0);
            }
            let mask = 1u64 << (idx & 63);
            if (self.words[w] & mask) != 0 {
                return false;
            }
            self.words[w] |= mask;
            self.len += 1;
            true
        } else {
            let set = self.overflow.get_or_insert_with(|| Box::new(BTreeSet::new()));
            let added = set.insert(key);
            if added {
                self.len += 1;
            }
            added
        }
    }

    pub(crate) fn into_btree_set(self) -> BTreeSet<MirVal> {
        let mut out = BTreeSet::new();
        for (wi, mut word) in self.words.into_iter().enumerate() {
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                out.insert(MirVal(((wi << 6) + tz) as u32));
                word &= word - 1;
            }
        }
        if let Some(ov) = self.overflow {
            out.extend(*ov);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mir_val_map_and_set_match_btree_deterministically_including_overflow() {
        let mut m = MirValMap::new();
        m.insert(MirVal(5), 50);
        let e1 = m.edit_count();
        m.insert(MirVal(5), 50);
        assert_eq!(m.edit_count(), e1);
        m.insert(MirVal(5), 51);
        assert!(m.edit_count() > e1);
        m.insert(MirVal(0), 10);
        m.insert(MirVal(70_000), 99);
        assert_eq!(m.len(), 3);
        assert_eq!(m.get(&MirVal(0)), Some(&10));
        assert_eq!(m.get(&MirVal(5)), Some(&51));
        assert_eq!(m.get(&MirVal(70_000)), Some(&99));
        let keys: Vec<MirVal> = m.iter().map(|(k, _)| k).collect();
        assert_eq!(keys, vec![MirVal(0), MirVal(5), MirVal(70_000)]);
        assert_eq!(m.remove(&MirVal(5)), Some(51));
        assert_eq!(m.len(), 2);

        let mut s = MirValSet::new();
        assert!(s.insert(MirVal(0)));
        assert!(!s.insert(MirVal(0)));
        assert!(s.insert(MirVal(63)));
        assert!(s.insert(MirVal(64)));
        assert!(s.insert(MirVal(100_000)));
        assert_eq!(s.len(), 4);
        assert!(s.contains(&MirVal(63)) && s.contains(&MirVal(64)) && s.contains(&MirVal(100_000)));
        assert!(!s.contains(&MirVal(62)));
        let bs = s.into_btree_set();
        let sv: Vec<MirVal> = bs.into_iter().collect();
        assert_eq!(sv, vec![MirVal(0), MirVal(63), MirVal(64), MirVal(100_000)]);
    }
}
