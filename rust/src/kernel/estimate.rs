//! `Est[τ]` (spec §6.2): `{ value : τ, n : Count, dispersion, rule }`.
//!
//! * **No implicit spread** (spec §6.2): the producer must declare a [`Bound`]:
//!   a rational interval `[lo, hi]` containing the value, or a declared
//!   estimator with its parameter value. (`r(1−r)` is only a library helper for a
//!   declared Bernoulli estimator, `library::rat::bernoulli`.) An invalid bound is
//!   `CertificateInvalid[est-bound]`.
//! * The model `rule` tag (e.g. `"myrheim-meyer"`) is separate from the bound.
//! * No `PartialEq`/`Eq` exists on `Est` — neither against exact types nor
//!   against another `Est` — and there is no `From`/`Into` from `Est<T>` to `T`.
//!   Using an estimate as an exact value fails to compile (spec `EstimateAsExact`):
//!
//! ```compile_fail
//! use granum_kernel::{Est, Rat};
//! let e = Est::exact(Rat::ONE);
//! let _ = e == Rat::ONE;            // error: no PartialEq<Rat> for Est<Rat>
//! ```
//!
//! ```compile_fail
//! use granum_kernel::{Est, Rat};
//! let e = Est::exact(Rat::ONE);
//! let f = e.clone();
//! let _ = e == f;                   // error: estimates have no `=`
//! ```
//!
//! ```compile_fail
//! use granum_kernel::{Est, Rat};
//! fn needs_exact(_: Rat) {}
//! needs_exact(Est::exact(Rat::ONE)); // error: expected Rat, found Est<Rat>
//! ```
//!
//! ```compile_fail
//! use granum_kernel::{EstimatorBound, Rat};
//! let _ = EstimatorBound::new("forged", vec![], Rat::ZERO); // error: private constructor
//! ```
//!
//! ```compile_fail
//! use granum_kernel::{Est, Rat};
//! let e = Est::exact(Rat::ONE);
//! let _ = e.le_exact(&Rat::ONE); // error: private method (comparisons go through estcmp)
//! ```
//!
//! * `exact(x)` (n = 1, spread 0, rule "exact") is the only exact → estimate bridge.
//! * Comparisons return `Est<bool>`.
//! * The only way back out is [`Est::declassify_for_report`], an explicit,
//!   greppable call intended for reports (see NOT_ENFORCED.md).

use super::error::{cert_err, err, CertDetail, ErrorCode, EstDetail, KResult};
use super::scalar::{count_width, N};

/// Values an estimate can carry: totally ordered.
pub trait EstValue: Clone {
    /// `a ≤ b` (may fail, e.g. on grain mismatch).
    fn est_le(&self, other: &Self) -> KResult<bool>;
    /// `0 ≤ a`.
    fn est_nonneg(&self) -> bool;
}

/// A comparison `r1 OP r2` (v0.2 vocabulary, exactly `le`, `lt`, `eq`; spec-owner
/// ruling: there is no `ge`/`gt`, swap the arguments of `le`/`lt` instead).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EstCmp {
    /// `r1 ≤ r2`
    Le,
    /// `r1 < r2`
    Lt,
    /// `r1 = r2`
    Eq,
}

/// A certified span (see [`Est::span`]).
#[derive(Debug)]
pub enum SpanOf<'a, T> {
    /// `[lo, hi]`
    Interval {
        /// lower end
        lo: &'a T,
        /// upper end
        hi: &'a T,
    },
    /// centre `c` with squared half-width `h2`
    Centre {
        /// centre
        c: &'a T,
        /// squared half-width
        h2: &'a T,
    },
}

/// Outcome of an Est-vs-Est comparison. `Undetermined` never satisfies a claim.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tri {
    /// The bounds certify the comparison.
    True,
    /// The bounds certify the reverse.
    False,
    /// The bounds overlap: neither is certified.
    Undetermined,
}

impl Tri {
    /// The exact Boolean of a decided comparison. `Undetermined` never satisfies
    /// a claim (true or false): it is `EstimateAsExact[undetermined]` (ADDENDUM A4.5).
    pub fn holds(self) -> KResult<bool> {
        match self {
            Tri::True => Ok(true),
            Tri::False => Ok(false),
            Tri::Undetermined => err(
                ErrorCode::EstimateAsExact(Some(EstDetail::Undetermined)),
                "an Undetermined comparison never satisfies a claim",
            ),
        }
    }
}

/// A certified squared half-width that only the estimator registry
/// (`library::estreg`) can create (ADDENDUM A4.3: a bound written in a claim is
/// not a certificate). Bound to `(name, params, n, value, h2)` and sealed: no
/// public constructor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegCert<T> {
    name: &'static str,
    params: Vec<T>,
    n: Option<u64>,
    value: T,
    h2: T,
}

impl<T> RegCert<T> {
    /// Registry-only constructor (h² already converted exactly and checked ≥ 0).
    pub(crate) fn new(name: &'static str, params: Vec<T>, n: Option<u64>, value: T, h2: T) -> Self {
        RegCert { name, params, n, value, h2 }
    }

    /// Estimator name this certificate was issued for.
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// Positional parameter values used to derive this certificate.
    pub fn params(&self) -> &[T] {
        &self.params
    }

    /// Optional bound sample count `n` (when `Some(k)`, verified against `Est::n`).
    pub fn n(&self) -> Option<u64> {
        self.n
    }

    /// The estimator value computed at `(name, params)`.
    pub fn value(&self) -> &T {
        &self.value
    }

    /// The certified squared half-width h².
    pub fn half_width_sq(&self) -> &T {
        &self.h2
    }
}

/// Sealed estimator-derived bound. External callers cannot forge or transplant a
/// [`RegCert`] onto an arbitrary estimator name or value; instances are constructed
/// solely by `library::estreg` (or crate-internal helpers).
#[derive(Debug, Clone)]
pub struct EstimatorBound<T> {
    name: &'static str,
    value: T,
    cert: Option<RegCert<T>>,
}

impl<T> EstimatorBound<T> {
    /// Crate-internal constructor (only `estreg` / `rat::bernoulli`).
    pub(crate) fn new(name: &'static str, value: T, cert: Option<RegCert<T>>) -> Self {
        EstimatorBound { name, value, cert }
    }

    /// Estimator name, e.g. `"bernoulli"`.
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// The estimator's value (e.g. a variance bound).
    pub fn value(&self) -> &T {
        &self.value
    }

    /// Registry-certified squared half-width (`None` when uncertified).
    pub fn cert(&self) -> Option<&RegCert<T>> {
        self.cert.as_ref()
    }
}

/// The producer-declared bound of an estimate. There is no default.
#[derive(Debug, Clone)]
pub enum Bound<T> {
    /// A closed interval `[lo, hi]`, `lo ≤ value ≤ hi`.
    Interval {
        /// Lower end.
        lo: T,
        /// Upper end.
        hi: T,
    },
    /// A registry-sealed estimator bound. Its value (e.g. bernoulli's variance
    /// `r(1 − r)`) is **not** a bound; only a registry certificate ([`RegCert`])
    /// bound to the same `(name, value, n)` certifies a span for comparisons.
    Estimator(EstimatorBound<T>),
}

/// An estimate `Est[τ] = { value, n, bound, rule }`. The bound's value type `B`
/// is `T` for a produced estimate; a comparison `Est[Bool]` keeps the bound of the
/// estimate it came from (`Est<bool, T>`).
#[derive(Debug, Clone)]
pub struct Est<T, B = T> {
    value: T,
    n: N,
    bound: Bound<B>,
    rule: &'static str,
}

fn check_bound<T: EstValue>(value: &T, n: u64, bound: &Bound<T>) -> KResult<()> {
    match bound {
        Bound::Interval { lo, hi } => {
            if !lo.est_le(hi)? {
                return cert_err(CertDetail::EstBound, "interval with lo > hi");
            }
            if !(lo.est_le(value)? && value.est_le(hi)?) {
                return cert_err(CertDetail::EstBound, "declared interval does not contain the value");
            }
        }
        Bound::Estimator(eb) => {
            if !eb.value.est_nonneg() {
                return cert_err(CertDetail::EstBound, "estimator value must be ≥ 0");
            }
            if let Some(c) = &eb.cert {
                if !c.h2.est_nonneg() {
                    return cert_err(CertDetail::EstBound, "half_width_sq must be ≥ 0");
                }
                if c.name != eb.name {
                    return cert_err(CertDetail::EstBound, "RegCert estimator name mismatch");
                }
                if !(eb.value.est_le(&c.value)? && c.value.est_le(&eb.value)?) {
                    return cert_err(CertDetail::EstBound, "RegCert estimator value mismatch");
                }
                if c.n.is_some_and(|cn| cn != n) {
                    return cert_err(CertDetail::EstBound, "RegCert sample count n mismatch");
                }
            }
        }
    }
    Ok(())
}

impl<T: EstValue> Est<T> {
    /// A model estimate from `n ≥ 1` samples (else `NotInGrain`) with a declared
    /// bound (else `CertificateInvalid[est-bound]`) and a model rule tag.
    pub fn new(value: T, n: u64, bound: Bound<T>, rule: &'static str) -> KResult<Self> {
        if n == 0 {
            return err(ErrorCode::NotInGrain, "estimate sample count must be a Count ≥ 1");
        }
        check_bound(&value, n, &bound)?;
        let n = N::count(u128::from(n), count_width(u128::from(n)))?;
        Ok(Est { value, n, bound, rule })
    }

    /// Build from parsed parts where the bound may be absent (e.g. suite input):
    /// a missing bound is `UndeclaredBound` (spec §6.2); otherwise as [`Est::new`].
    pub fn from_parts(value: T, n: u64, bound: Option<Bound<T>>, rule: &'static str) -> KResult<Self> {
        match bound {
            Some(b) => Est::new(value, n, b, rule),
            None => err(ErrorCode::UndeclaredBound, "an Est must carry a producer-declared bound"),
        }
    }

    /// `exact(x)`: `n = 1`, bound `[x, x]`, rule `"exact"`.
    pub fn exact(x: T) -> Est<T> {
        Est { value: x.clone(), n: N::one_count(), bound: Bound::Interval { lo: x.clone(), hi: x }, rule: "exact" }
    }

    /// The certified span of this estimate for comparisons: an interval
    /// `[lo, hi]`, or a centre (the value) with a declared squared half-width.
    /// An estimator bound without a registry certificate certifies nothing:
    /// `EstimateAsExact`.
    pub fn span(&self) -> KResult<SpanOf<'_, T>> {
        match &self.bound {
            Bound::Interval { lo, hi } => Ok(SpanOf::Interval { lo, hi }),
            Bound::Estimator(eb) => match &eb.cert {
                Some(c) => Ok(SpanOf::Centre { c: &self.value, h2: &c.h2 }),
                None => err(
                    ErrorCode::EstimateAsExact(None),
                    format!(
                        "estimator '{}': its registry entry declares no certified half-width (its value is not a bound)",
                        eb.name
                    ),
                ),
            },
        }
    }
}

impl<T, B> Est<T, B> {
    /// Sample count (exact).
    pub fn n(&self) -> &N {
        &self.n
    }

    /// The model rule tag.
    pub fn rule(&self) -> &'static str {
        self.rule
    }

    /// The declared bound.
    pub fn bound(&self) -> &Bound<B> {
        &self.bound
    }

    /// Explicitly leave the estimate world, for reporting only. This is the
    /// single, auditable escape hatch; kernel claims never call it.
    pub fn declassify_for_report(&self) -> &T {
        &self.value
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use crate::library::rat::Rat;

    fn r(n: i128, d: i128) -> Rat {
        Rat::ratio(n, d).unwrap()
    }

    #[test]
    fn estimates_need_declared_bounds() {
        let b = Bound::Estimator(EstimatorBound::new("bernoulli", r(2236, 9025), None));
        let e = Est::new(r(52, 95), 20, b, "myrheim-meyer").unwrap();
        assert_eq!((e.n().value(), e.rule()), (20, "myrheim-meyer"));
        assert_eq!(e.span().unwrap_err().code, ErrorCode::EstimateAsExact(None));
        let i = Est::new(r(52, 95), 20, Bound::Interval { lo: r(1, 2), hi: r(3, 5) }, "myrheim-meyer").unwrap();
        assert!(matches!(i.span().unwrap(), SpanOf::Interval { .. }));
        assert!(matches!(i.bound(), Bound::Interval { .. }));
        let est_bound = ErrorCode::CertificateInvalid(CertDetail::EstBound);
        let bad = Est::new(Rat::from_int(5), 3, Bound::Interval { lo: Rat::ZERO, hi: Rat::ONE }, "m");
        assert_eq!(bad.unwrap_err().code, est_bound);
        let inverted = Est::new(Rat::ONE, 3, Bound::Interval { lo: Rat::from_int(2), hi: Rat::ZERO }, "m");
        assert_eq!(inverted.unwrap_err().code, est_bound);
        let neg = Est::new(Rat::ONE, 3, Bound::Estimator(EstimatorBound::new("x", Rat::from_int(-1), None)), "m");
        assert_eq!(neg.unwrap_err().code, est_bound);
        let undeclared = Est::from_parts(Rat::ONE, 3, None, "m");
        assert_eq!(undeclared.unwrap_err().code, ErrorCode::UndeclaredBound);
        assert!(Est::from_parts(Rat::ONE, 3, Some(Bound::Interval { lo: Rat::ZERO, hi: Rat::ONE }), "m").is_ok());
        let zero_n = Est::new(Rat::ONE, 0, Bound::Interval { lo: Rat::ONE, hi: Rat::ONE }, "m");
        assert_eq!(zero_n.unwrap_err().code, ErrorCode::NotInGrain);
        let x = Est::exact(r(1, 2));
        assert_eq!((x.n().value(), x.rule()), (1, "exact"));
        assert!(matches!(x.bound(), Bound::Interval { lo, hi } if *lo == r(1, 2) && *hi == r(1, 2)));
    }
}
