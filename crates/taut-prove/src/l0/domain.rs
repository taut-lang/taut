//! Abstract integer domains (`Interval`, `Congruence`, `AbsInt`) over mathematical integers
//! ($\mathbb{Z}$) with explicit `-∞` / `+∞` sentinels (`ExtI128`) and truncating remainder
//! soundness (`implies_trunc_rem_eq`).

/// Extended `i128` endpoint with explicit `-∞` / `+∞` sentinels for sound interval arithmetic
/// over mathematical integers $\mathbb{Z}$ (prevents `i128` overflow from ever saturating into
/// a false finite endpoint!).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ExtI128 {
    NegInf,
    Fin(i128),
    PosInf,
}

impl ExtI128 {
    #[inline]
    fn from_lo(v: i128) -> Self {
        if v == i128::MIN {
            ExtI128::NegInf
        } else if v == i128::MAX {
            ExtI128::PosInf
        } else {
            ExtI128::Fin(v)
        }
    }

    #[inline]
    fn from_hi(v: i128) -> Self {
        if v == i128::MAX {
            ExtI128::PosInf
        } else if v == i128::MIN {
            ExtI128::NegInf
        } else {
            ExtI128::Fin(v)
        }
    }

    /// Soundly converts an extended lower bound back into `Interval.min` (`i128::MIN` = `-∞`).
    /// Never returns `i128::MAX` (which is reserved as the `+∞` upper sentinel).
    #[inline]
    fn to_lo(self) -> i128 {
        match self {
            ExtI128::NegInf => i128::MIN,
            ExtI128::Fin(v) => v,
            ExtI128::PosInf => i128::MAX - 1,
        }
    }

    /// Soundly converts an extended upper bound back into `Interval.max` (`i128::MAX` = `+∞`).
    /// Never returns `i128::MIN` (which is reserved as the `-∞` lower sentinel).
    #[inline]
    fn to_hi(self) -> i128 {
        match self {
            ExtI128::NegInf => i128::MIN + 1,
            ExtI128::Fin(v) => v,
            ExtI128::PosInf => i128::MAX,
        }
    }

    #[inline]
    fn from_finite_checked(v: i128) -> Self {
        if v == i128::MIN {
            ExtI128::NegInf
        } else if v == i128::MAX {
            ExtI128::PosInf
        } else {
            ExtI128::Fin(v)
        }
    }

    #[inline]
    fn neg(self) -> Self {
        match self {
            ExtI128::NegInf => ExtI128::PosInf,
            ExtI128::PosInf => ExtI128::NegInf,
            ExtI128::Fin(v) => match v.checked_neg() {
                Some(n) => Self::from_finite_checked(n),
                None => ExtI128::PosInf,
            },
        }
    }

    #[inline]
    fn add_lo(self, other: Self) -> Self {
        match (self, other) {
            (ExtI128::NegInf, _) | (_, ExtI128::NegInf) => ExtI128::NegInf,
            (ExtI128::PosInf, _) | (_, ExtI128::PosInf) => ExtI128::PosInf,
            (ExtI128::Fin(a), ExtI128::Fin(b)) => match a.checked_add(b) {
                Some(v) => Self::from_finite_checked(v),
                None => {
                    if a >= 0 {
                        ExtI128::PosInf
                    } else {
                        ExtI128::NegInf
                    }
                }
            },
        }
    }

    #[inline]
    fn add_hi(self, other: Self) -> Self {
        match (self, other) {
            (ExtI128::PosInf, _) | (_, ExtI128::PosInf) => ExtI128::PosInf,
            (ExtI128::NegInf, _) | (_, ExtI128::NegInf) => ExtI128::NegInf,
            (ExtI128::Fin(a), ExtI128::Fin(b)) => match a.checked_add(b) {
                Some(v) => Self::from_finite_checked(v),
                None => {
                    if a >= 0 {
                        ExtI128::PosInf
                    } else {
                        ExtI128::NegInf
                    }
                }
            },
        }
    }

    #[inline]
    fn sub_lo(self, other_hi: Self) -> Self {
        match (self, other_hi) {
            (ExtI128::NegInf, _) | (_, ExtI128::PosInf) => ExtI128::NegInf,
            (ExtI128::PosInf, _) | (_, ExtI128::NegInf) => ExtI128::PosInf,
            (ExtI128::Fin(a), ExtI128::Fin(b)) => match a.checked_sub(b) {
                Some(v) => Self::from_finite_checked(v),
                None => {
                    if a >= 0 {
                        ExtI128::PosInf
                    } else {
                        ExtI128::NegInf
                    }
                }
            },
        }
    }

    #[inline]
    fn sub_hi(self, other_lo: Self) -> Self {
        match (self, other_lo) {
            (ExtI128::PosInf, _) | (_, ExtI128::NegInf) => ExtI128::PosInf,
            (ExtI128::NegInf, _) | (_, ExtI128::PosInf) => ExtI128::NegInf,
            (ExtI128::Fin(a), ExtI128::Fin(b)) => match a.checked_sub(b) {
                Some(v) => Self::from_finite_checked(v),
                None => {
                    if a >= 0 {
                        ExtI128::PosInf
                    } else {
                        ExtI128::NegInf
                    }
                }
            },
        }
    }

    #[inline]
    fn mul(self, other: Self) -> Self {
        match (self, other) {
            (ExtI128::Fin(0), _) | (_, ExtI128::Fin(0)) => ExtI128::Fin(0),
            (ExtI128::Fin(a), ExtI128::Fin(b)) => match a.checked_mul(b) {
                Some(v) => Self::from_finite_checked(v),
                None => {
                    if (a > 0) == (b > 0) {
                        ExtI128::PosInf
                    } else {
                        ExtI128::NegInf
                    }
                }
            },
            (ExtI128::PosInf, ExtI128::PosInf) | (ExtI128::NegInf, ExtI128::NegInf) => {
                ExtI128::PosInf
            }
            (ExtI128::PosInf, ExtI128::NegInf) | (ExtI128::NegInf, ExtI128::PosInf) => {
                ExtI128::NegInf
            }
            (ExtI128::PosInf, ExtI128::Fin(b)) | (ExtI128::Fin(b), ExtI128::PosInf) => {
                if b > 0 {
                    ExtI128::PosInf
                } else {
                    ExtI128::NegInf
                }
            }
            (ExtI128::NegInf, ExtI128::Fin(b)) | (ExtI128::Fin(b), ExtI128::NegInf) => {
                if b > 0 {
                    ExtI128::NegInf
                } else {
                    ExtI128::PosInf
                }
            }
        }
    }

    #[inline]
    fn div_const(self, d: i128) -> Self {
        debug_assert!(d != 0);
        match self {
            ExtI128::PosInf => {
                if d > 0 {
                    ExtI128::PosInf
                } else {
                    ExtI128::NegInf
                }
            }
            ExtI128::NegInf => {
                if d > 0 {
                    ExtI128::NegInf
                } else {
                    ExtI128::PosInf
                }
            }
            ExtI128::Fin(v) => match v.checked_div(d) {
                Some(q) => Self::from_finite_checked(q),
                None => ExtI128::PosInf,
            },
        }
    }
}

/// Closed integer interval `[min, max]` in mathematical integers ($\mathbb{Z}$).
/// `min == i128::MIN` represents `-∞` (unbounded below) and `max == i128::MAX` represents `+∞`
/// (unbounded above); finite endpoints strictly satisfy `i128::MIN < v < i128::MAX`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub min: i128,
    pub max: i128,
}

impl Interval {
    pub const TOP: Interval = Interval {
        min: i128::MIN,
        max: i128::MAX,
    };

    pub const FULL_I64: Interval = Interval {
        min: i64::MIN as i128,
        max: i64::MAX as i128,
    };

    #[inline]
    pub fn is_unbounded_min(&self) -> bool {
        self.min == i128::MIN
    }

    #[inline]
    pub fn is_unbounded_max(&self) -> bool {
        self.max == i128::MAX
    }

    #[inline]
    pub fn is_bounded(&self) -> bool {
        !self.is_unbounded_min() && !self.is_unbounded_max()
    }

    #[inline]
    pub fn is_exact(&self) -> Option<i128> {
        if self.min == self.max && self.is_bounded() {
            Some(self.min)
        } else {
            None
        }
    }

    pub fn exact(v: i128) -> Self {
        if v == i128::MIN || v == i128::MAX {
            Self::TOP
        } else {
            Self { min: v, max: v }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.min > self.max
    }

    pub fn intersect(self, other: Interval) -> Interval {
        Interval {
            min: self.min.max(other.min),
            max: self.max.min(other.max),
        }
    }

    pub fn join(self, other: Interval) -> Interval {
        Interval {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
        }
    }

    pub fn fits_i64(&self) -> bool {
        self.min >= i64::MIN as i128 && self.max <= i64::MAX as i128
    }

    pub fn neg(self) -> Interval {
        if self.is_empty() {
            return Interval::TOP;
        }
        let lo = ExtI128::from_hi(self.max).neg();
        let hi = ExtI128::from_lo(self.min).neg();
        Interval {
            min: lo.to_lo(),
            max: hi.to_hi(),
        }
    }

    pub fn add(self, other: Interval) -> Interval {
        if self.is_empty() || other.is_empty() {
            return Interval::TOP;
        }
        let lo = ExtI128::from_lo(self.min).add_lo(ExtI128::from_lo(other.min));
        let hi = ExtI128::from_hi(self.max).add_hi(ExtI128::from_hi(other.max));
        Interval {
            min: lo.to_lo(),
            max: hi.to_hi(),
        }
    }

    pub fn sub(self, other: Interval) -> Interval {
        if self.is_empty() || other.is_empty() {
            return Interval::TOP;
        }
        let lo = ExtI128::from_lo(self.min).sub_lo(ExtI128::from_hi(other.max));
        let hi = ExtI128::from_hi(self.max).sub_hi(ExtI128::from_lo(other.min));
        Interval {
            min: lo.to_lo(),
            max: hi.to_hi(),
        }
    }

    pub fn mul(self, other: Interval) -> Interval {
        if self.is_empty() || other.is_empty() {
            return Interval::TOP;
        }
        let a_lo = ExtI128::from_lo(self.min);
        let a_hi = ExtI128::from_hi(self.max);
        let b_lo = ExtI128::from_lo(other.min);
        let b_hi = ExtI128::from_hi(other.max);
        let products = [
            a_lo.mul(b_lo),
            a_lo.mul(b_hi),
            a_hi.mul(b_lo),
            a_hi.mul(b_hi),
        ];
        let lo = *products.iter().min().unwrap();
        let hi = *products.iter().max().unwrap();
        Interval {
            min: lo.to_lo(),
            max: hi.to_hi(),
        }
    }

    pub fn div_const(self, d: i128) -> Interval {
        if self.is_empty() || d == 0 {
            return Interval::TOP;
        }
        let q1 = ExtI128::from_lo(self.min).div_const(d);
        let q2 = ExtI128::from_hi(self.max).div_const(d);
        let lo = q1.min(q2);
        let hi = q1.max(q2);
        Interval {
            min: lo.to_lo(),
            max: hi.to_hi(),
        }
    }
}

/// Congruence domain: `x ≡ rem (mod modulus)`. `modulus == 1` means TOP (unknown).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Congruence {
    pub modulus: i128,
    pub rem: i128,
}

impl Congruence {
    pub const TOP: Congruence = Congruence { modulus: 1, rem: 0 };

    pub fn new(modulus: i128, rem: i128) -> Self {
        let Some(m) = modulus.checked_abs() else {
            return Self::TOP;
        };
        let m = m.max(1);
        let r = rem.rem_euclid(m);
        Self { modulus: m, rem: r }
    }

    pub fn exact(v: i128) -> Self {
        Self {
            modulus: 0, // 0 denotes exact constant `rem`
            rem: v,
        }
    }

    pub fn gcd(a: i128, b: i128) -> i128 {
        let mut x = a.unsigned_abs();
        let mut y = b.unsigned_abs();
        while y != 0 {
            let t = x % y;
            x = y;
            y = t;
        }
        i128::try_from(x).unwrap_or(0)
    }

    pub fn add(self, other: Congruence) -> Congruence {
        if self.modulus == 0 && other.modulus == 0 {
            return match self.rem.checked_add(other.rem) {
                Some(v) => Congruence::exact(v),
                None => Congruence::TOP,
            };
        }
        let m = Self::gcd(self.modulus, other.modulus);
        if m <= 1 {
            Congruence::TOP
        } else {
            let mu = m as u128;
            let r1 = self.rem.rem_euclid(m) as u128;
            let r2 = other.rem.rem_euclid(m) as u128;
            Congruence {
                modulus: m,
                rem: ((r1 + r2) % mu) as i128,
            }
        }
    }

    pub fn sub(self, other: Congruence) -> Congruence {
        if self.modulus == 0 && other.modulus == 0 {
            return match self.rem.checked_sub(other.rem) {
                Some(v) => Congruence::exact(v),
                None => Congruence::TOP,
            };
        }
        let m = Self::gcd(self.modulus, other.modulus);
        if m <= 1 {
            Congruence::TOP
        } else {
            let mu = m as u128;
            let r1 = self.rem.rem_euclid(m) as u128;
            let r2 = other.rem.rem_euclid(m) as u128;
            Congruence {
                modulus: m,
                rem: ((r1 + mu - r2) % mu) as i128,
            }
        }
    }

    pub fn mul(self, other: Congruence) -> Congruence {
        if self.modulus == 0 && other.modulus == 0 {
            return match self.rem.checked_mul(other.rem) {
                Some(v) => Congruence::exact(v),
                None => Congruence::TOP,
            };
        }
        if self.modulus == 0 {
            let c = self.rem;
            if c == 0 {
                return Congruence::exact(0);
            }
            let Some(new_m) = c.checked_abs().and_then(|ca| ca.checked_mul(other.modulus)) else {
                return Congruence::TOP;
            };
            let Some(new_r) = c.checked_mul(other.rem) else {
                return Congruence::TOP;
            };
            return Congruence::new(new_m.max(1), new_r);
        }
        if other.modulus == 0 {
            let c = other.rem;
            if c == 0 {
                return Congruence::exact(0);
            }
            let Some(new_m) = c.checked_abs().and_then(|ca| ca.checked_mul(self.modulus)) else {
                return Congruence::TOP;
            };
            let Some(new_r) = c.checked_mul(self.rem) else {
                return Congruence::TOP;
            };
            return Congruence::new(new_m.max(1), new_r);
        }
        let Some(p1) = self.modulus.checked_mul(other.modulus) else {
            return Congruence::TOP;
        };
        let Some(p2) = self.modulus.checked_mul(other.rem) else {
            return Congruence::TOP;
        };
        let Some(p3) = other.modulus.checked_mul(self.rem) else {
            return Congruence::TOP;
        };
        let g = Self::gcd(Self::gcd(p1, p2), p3);
        if g <= 1 {
            Congruence::TOP
        } else {
            match self.rem.checked_mul(other.rem) {
                Some(pr) => Congruence::new(g, pr),
                None => Congruence::TOP,
            }
        }
    }

    /// Checks whether this congruence implies Taut's truncating remainder equality `x % m == r`
    /// without sign bounds on `x`:
    /// - Rejects out-of-range remainders (`r <= -m || r >= m`) as always `false` (`Some(false)`).
    /// - Uses exact truncating `%` for constants (`modulus == 0`).
    /// - For non-constants with `m | modulus`, proves `Some(true)` only when `r == 0` (sign-independent)
    ///   and returns `None` for non-zero `r` unless caller supplies sign bounds via
    ///   `AbsInt::implies_trunc_rem_eq`.
    pub fn implies_mod_eq(self, m: i128, r: i128) -> Option<bool> {
        if m <= 0 {
            return None;
        }
        if r <= -m || r >= m {
            return Some(false);
        }
        if self.modulus == 0 {
            return Some(self.rem % m == r);
        }
        if self.modulus % m == 0 {
            let rem_euc = self.rem.rem_euclid(m);
            let target_euc = r.rem_euclid(m);
            if rem_euc != target_euc {
                Some(false)
            } else if r == 0 {
                Some(true)
            } else {
                None
            }
        } else {
            None
        }
    }

    pub fn meet(self, other: Congruence) -> Congruence {
        if self.modulus == 0 {
            return self;
        }
        if other.modulus == 0 {
            return other;
        }
        if self.modulus >= other.modulus {
            self
        } else {
            other
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbsInt {
    pub interval: Interval,
    pub cong: Congruence,
    pub non_zero: bool,
}

impl AbsInt {
    pub fn top() -> Self {
        Self {
            interval: Interval::FULL_I64,
            cong: Congruence::TOP,
            non_zero: false,
        }
    }

    /// Genuinely unbounded abstract integer (`[-∞, +∞]` in $\mathbb{Z}$).
    /// MUST be used whenever an expression's integer width/signedness is unknown so that
    /// `UInt64` or arbitrary-width values are never unsoundly bounded by `Interval::FULL_I64`.
    pub fn unbounded() -> Self {
        Self {
            interval: Interval::TOP,
            cong: Congruence::TOP,
            non_zero: false,
        }
    }

    pub fn exact(v: i128) -> Self {
        Self {
            interval: Interval::exact(v),
            cong: Congruence::exact(v),
            non_zero: v != 0,
        }
    }

    /// Construct an abstract integer directly from an exact `Interval` without clamping to
    /// `Interval::FULL_I64` (essential for `UInt64`, whose domain `[0, u64::MAX]` exceeds `i64::MAX`).
    pub fn from_interval(iv: Interval) -> Self {
        Self {
            interval: iv,
            cong: match iv.is_exact() {
                Some(v) => Congruence::exact(v),
                None => Congruence::TOP,
            },
            non_zero: iv.min > 0 || iv.max < 0,
        }
    }

    /// Soundly checks whether this abstract integer implies Taut's truncating remainder equality
    /// `self % m == r` (matching MIR / Cranelift / LLVM `srem` semantics):
    /// - Rejects out-of-range remainders (`r <= -m || r >= m`) as `Some(false)` (e.g. `x % 1 == 1`).
    /// - Uses exact truncating `%` for exact constants (`(-1) % 2 == -1 != 1`).
    /// - Requires sign compatibility before proving non-zero remainders (`0 < r < m` requires
    ///   `self >= 0`; `-m < r < 0` requires `self <= 0`).
    pub fn implies_trunc_rem_eq(self, m: i128, r: i128) -> Option<bool> {
        if m <= 0 {
            return None;
        }
        if r <= -m || r >= m {
            return Some(false);
        }
        if self.cong.modulus == 0 {
            return Some(self.cong.rem % m == r);
        }
        if let Some(exact_v) = self.interval.is_exact() {
            return Some(exact_v % m == r);
        }
        // Sign contradictions hold regardless of modulus divisibility.
        if r > 0 && self.interval.max < 0 {
            return Some(false);
        }
        if r < 0 && self.interval.min >= 0 {
            return Some(false);
        }
        if self.cong.modulus > 0 && self.cong.modulus % m == 0 {
            let rem_euc = self.cong.rem.rem_euclid(m);
            let target_euc = r.rem_euclid(m);
            if rem_euc != target_euc {
                return Some(false);
            }
            if r == 0 {
                return Some(true);
            }
            if r > 0 {
                return if self.interval.min >= 0 {
                    Some(true)
                } else {
                    None
                };
            }
            // -m < r < 0 and rem_euc == r + m != 0 (so x != 0; if x <= 0 then x < 0 and x % m == r).
            return if self.interval.max <= 0 {
                Some(true)
            } else {
                None
            };
        }
        None
    }

    /// Meet two abstract integers while never letting an unknown `Interval::FULL_I64` fallback
    /// (`AbsInt::top()`) unsoundly clamp a wider `UInt64` interval (`max > i64::MAX`) down to `i64::MAX`.
    pub fn meet_preserving_wide(self, other: Self) -> Self {
        let interval = if other.interval == Interval::FULL_I64 && self.interval.max > i64::MAX as i128 {
            self.interval
        } else if self.interval == Interval::FULL_I64 && other.interval.max > i64::MAX as i128 {
            other.interval
        } else {
            self.interval.intersect(other.interval)
        };
        Self {
            interval,
            cong: self.cong.meet(other.cong),
            non_zero: self.non_zero || other.non_zero || interval.min > 0 || interval.max < 0,
        }
    }

    pub fn refine_interval(mut self, iv: Interval) -> Self {
        self.interval = self.interval.intersect(iv);
        if self.interval.min > 0 || self.interval.max < 0 {
            self.non_zero = true;
        }
        if let Some(v) = self.interval.is_exact() {
            self.cong = Congruence::exact(v);
        }
        self
    }

    pub fn refine_cong(mut self, c: Congruence) -> Self {
        self.cong = self.cong.meet(c);
        if c.modulus > 1 && c.rem != 0 {
            self.non_zero = true;
        }
        self
    }

    pub fn join(self, other: Self) -> Self {
        let interval = self.interval.join(other.interval);
        let cong = if self.cong == other.cong {
            self.cong
        } else {
            Congruence::TOP
        };
        let non_zero = (self.non_zero && other.non_zero)
            || interval.min > 0
            || interval.max < 0;
        Self {
            interval,
            cong,
            non_zero,
        }
    }
}
