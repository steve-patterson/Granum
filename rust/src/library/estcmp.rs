//! Est comparisons: one comparison path for exact values and estimates. Each
//! side is a centre `c` and a squared half-width `h²` (both exact rationals);
//! an exact value has `h² = 0`; an interval `[lo, hi]` has `c = (lo+hi)/2`,
//! `h² = ((hi−lo)/2)²`.
//!
//! With `d = c2 − c1` and `a = d² − h1² − h2²`, `r1 ≤ r2` over the whole spans
//! (`c1 + h1 ≤ c2 − h2`) is certified iff `d ≥ 0`, `a ≥ 0` and `a² ≥ 4·h1²·h2²`
//! (squared form of `d ≥ h1 + h2`, no square roots). Results are three-valued
//! ([`Tri`]); `Undetermined` never satisfies an expected value.
//!
//! The comparison vocabulary is exactly `le`, `lt`, `eq` (`docs/SPEC.md` §1):
//! `ge`/`gt` are not provided (see `docs/NOT_ENFORCED.md`).

use crate::kernel::error::{cert_err, CertDetail, KResult};
use crate::kernel::estimate::{Est, EstCmp, SpanOf, Tri};
use crate::library::rat::Rat;

/// A comparison operand: centre and squared half-width. The fields are private:
/// every constructor checks `h² ≥ 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    c: Rat,
    h2: Rat,
}

impl Span {
    /// Centre `c` with squared half-width `h2` (`CertificateInvalid[est-bound]`
    /// if `h2 < 0`).
    pub fn new(c: Rat, h2: Rat) -> KResult<Span> {
        if h2 < Rat::ZERO {
            return cert_err(CertDetail::EstBound, format!("squared half-width {h2} < 0"));
        }
        Ok(Span { c, h2 })
    }

    /// Centre `c` with half-width `h ≥ 0`, converted exactly to `h² = h·h`
    /// (`CertificateInvalid[est-bound]` if `h < 0`).
    pub fn from_half_width(c: Rat, h: Rat) -> KResult<Span> {
        if h < Rat::ZERO {
            return cert_err(CertDetail::EstBound, format!("half-width {h} < 0"));
        }
        Span::new(c, h.mul(h)?)
    }

    /// An interval `[lo, hi]`: centre (lo+hi)/2, half-width (hi−lo)/2 (A4.2:
    /// the reported estimate is never the centre). `lo > hi` is
    /// `CertificateInvalid[est-bound]`.
    pub fn interval(lo: Rat, hi: Rat) -> KResult<Span> {
        if lo > hi {
            return cert_err(CertDetail::EstBound, "interval with lo > hi");
        }
        let half = Rat::ratio(1, 2)?;
        Span::from_half_width(lo.add(hi)?.mul(half)?, hi.sub(lo)?.mul(half)?)
    }

    /// An exact value: half-width 0.
    pub fn exact(x: Rat) -> Span {
        Span { c: x, h2: Rat::ZERO }
    }

    /// Centre.
    pub fn c(&self) -> Rat {
        self.c
    }

    /// Squared half-width (≥ 0).
    pub fn h2(&self) -> Rat {
        self.h2
    }

    /// The certified span of an estimate: an interval bound, or the value with a
    /// registry-certified h² (`EstimateAsExact` for an uncertified estimator bound).
    pub fn of_est(e: &Est<Rat>) -> KResult<Span> {
        match e.span()? {
            SpanOf::Interval { lo, hi } => Span::interval(*lo, *hi),
            SpanOf::Centre { c, h2 } => Span::new(*c, *h2),
        }
    }
}

fn parts(a: &Span, b: &Span) -> KResult<(Rat, Rat, Rat)> {
    let d = b.c.sub(a.c)?;
    let aa = d.mul(d)?.sub(a.h2)?.sub(b.h2)?;
    let four = Rat::from_int(4).mul(a.h2)?.mul(b.h2)?;
    Ok((d, aa, four))
}

/// `a ≤ b` certified over both spans.
fn le_cert(a: &Span, b: &Span) -> KResult<bool> {
    if a.h2 == Rat::ZERO && b.h2 == Rat::ZERO {
        return Ok(a.c <= b.c);
    }
    let (d, aa, four) = parts(a, b)?;
    Ok(d >= Rat::ZERO && aa >= Rat::ZERO && aa.mul(aa)? >= four)
}

/// `a < b` certified over both spans.
fn lt_cert(a: &Span, b: &Span) -> KResult<bool> {
    if a.h2 == Rat::ZERO && b.h2 == Rat::ZERO {
        return Ok(a.c < b.c);
    }
    let (d, aa, four) = parts(a, b)?;
    Ok(d > Rat::ZERO && aa > Rat::ZERO && aa.mul(aa)? > four)
}

fn tri(yes: bool, no: bool) -> Tri {
    if yes {
        Tri::True
    } else if no {
        Tri::False
    } else {
        Tri::Undetermined
    }
}

/// `le(r1, r2)`: True iff certified; False iff `lt(r2, r1)` is certified.
pub fn le(a: &Span, b: &Span) -> KResult<Tri> {
    Ok(tri(le_cert(a, b)?, lt_cert(b, a)?))
}

/// `lt(r1, r2)`: True iff certified; False iff `le(r2, r1)` is certified.
pub fn lt(a: &Span, b: &Span) -> KResult<Tri> {
    Ok(tri(lt_cert(a, b)?, le_cert(b, a)?))
}

/// `eq`: True only for two zero half-widths with equal centres; False when
/// `lt` is certified in either direction.
pub fn eq(a: &Span, b: &Span) -> KResult<Tri> {
    let yes = a.h2 == Rat::ZERO && b.h2 == Rat::ZERO && a.c == b.c;
    Ok(tri(yes, lt_cert(a, b)? || lt_cert(b, a)?))
}

/// Dispatch on [`EstCmp`] (`r1 OP r2`). The vocabulary is exactly `le`, `lt`,
/// `eq`: there is no `ge`/`gt`; write `le(r2, r1)` / `lt(r2, r1)` instead.
pub fn cmp(op: EstCmp, a: &Span, b: &Span) -> KResult<Tri> {
    match op {
        EstCmp::Le => le(a, b),
        EstCmp::Lt => lt(a, b),
        EstCmp::Eq => eq(a, b),
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use crate::kernel::estimate::{Bound, RegCert};
    use crate::kernel::error::ErrorCode;
    use Tri::{False, True, Undetermined};

    fn r(n: i128, d: i128) -> Rat {
        Rat::ratio(n, d).unwrap()
    }
    fn iv(lo: Rat, hi: Rat) -> Span {
        Span::of_est(&Est::new(lo, 4, Bound::Interval { lo, hi }, "m").unwrap()).unwrap()
    }
    fn x(n: i128, d: i128) -> Span {
        Span::exact(r(n, d))
    }

    #[test]
    fn interval_to_centre_and_squared_half_width() {
        let s = iv(r(1, 2), r(3, 5));
        assert_eq!((s.c(), s.h2()), (r(11, 20), r(1, 400)));
        assert_eq!(Span::of_est(&Est::exact(r(1, 3))).unwrap(), x(1, 3));
    }

    #[test]
    fn le_three_outcomes() {
        let (a, b, c) = (iv(r(1, 4), r(1, 2)), iv(r(1, 2), r(3, 4)), iv(r(1, 3), r(2, 3)));
        assert_eq!(le(&a, &b).unwrap(), True); // touching: a.hi = b.lo
        assert_eq!(le(&iv(r(4, 5), r(1, 1)), &a).unwrap(), False); // a.hi < 4/5 certifies the reverse
        assert_eq!(le(&a, &c).unwrap(), Undetermined);
        assert_eq!(le(&b, &a).unwrap(), Undetermined); // reverse touches, not strict
        assert_eq!(le(&x(1, 2), &x(1, 2)).unwrap(), True);
        assert_eq!(le(&a, &b).unwrap(), True); // (was ge(b, a): swap the arguments)
    }

    #[test]
    fn lt_three_outcomes() {
        let (a, b, c) = (iv(r(1, 4), r(1, 2)), iv(r(1, 2), r(3, 4)), iv(r(1, 3), r(2, 3)));
        assert_eq!(lt(&a, &iv(r(3, 5), r(1, 1))).unwrap(), True);
        assert_eq!(lt(&b, &a).unwrap(), False); // le(a, b) certified
        assert_eq!(lt(&a, &b).unwrap(), Undetermined); // touching
        assert_eq!(lt(&a, &c).unwrap(), Undetermined);
        assert_eq!(lt(&x(1, 2), &x(1, 2)).unwrap(), False);
        assert_eq!(lt(&iv(r(0, 1), r(1, 3)), &b).unwrap(), True); // (was gt(b, ·))
    }

    #[test]
    fn eq_three_outcomes() {
        assert_eq!(eq(&x(1, 3), &x(1, 3)).unwrap(), True);
        assert_eq!(eq(&x(1, 3), &x(1, 2)).unwrap(), False);
        let a = iv(r(1, 4), r(1, 2));
        assert_eq!(eq(&a, &x(3, 8)).unwrap(), Undetermined); // inside, half-width > 0
        assert_eq!(eq(&a, &a).unwrap(), Undetermined);
        assert_eq!(eq(&a, &x(1, 1)).unwrap(), False);
    }

    #[test]
    fn fail_rules_both_ways_a4_1() {
        // A4.1: le(r1, r2) Fails iff lt(r2, r1) Holds; lt(r1, r2) Fails iff le(r2, r1) Holds
        assert_eq!(lt(&x(1, 2), &x(1, 2)).unwrap(), False); // exact lt(1/2, 1/2) Fails
        assert_eq!(le(&x(1, 2), &x(1, 2)).unwrap(), True);
        let spans = [x(1, 2), x(3, 5), iv(r(1, 2), r(7, 10)), iv(r(7, 10), r(4, 5)), iv(r(3, 5), r(7, 10)), iv(r(3, 5), r(3, 5))];
        for a in &spans {
            for b in &spans {
                assert_eq!(le(a, b).unwrap() == False, lt(b, a).unwrap() == True);
                assert_eq!(lt(a, b).unwrap() == False, le(b, a).unwrap() == True);
            }
        }
    }

    #[test]
    fn span_constructors_check_h2_and_forms() {
        assert_eq!(Span::new(r(1, 2), r(-1, 100)).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::EstBound));
        assert_eq!(Span::from_half_width(r(1, 2), r(-1, 10)).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::EstBound));
        assert_eq!(Span::interval(r(1, 2), r(1, 4)).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::EstBound));
        // half_width h -> h² exactly; interval -> centre (lo+hi)/2, h (hi-lo)/2; all three agree
        let a = Span::from_half_width(r(3, 5), r(1, 10)).unwrap();
        let b = Span::new(r(3, 5), r(1, 100)).unwrap();
        let c = Span::interval(r(1, 2), r(7, 10)).unwrap();
        assert!(a == b && b == c);
        // the reported estimate is not the centre: est 13/20 inside [1/2, 7/10] still centres at 3/5
        let e = Est::new(r(13, 20), 10, Bound::Interval { lo: r(1, 2), hi: r(7, 10) }, "m").unwrap();
        assert_eq!(Span::of_est(&e).unwrap(), c);
        assert_eq!(le(&x(3, 5), &Span::of_est(&e).unwrap()).unwrap(), Undetermined);
        // Tri::holds: Undetermined is EstimateAsExact[undetermined]
        let u = Undetermined.holds().unwrap_err();
        assert_eq!(u.code.to_string(), "EstimateAsExact[undetermined]");
        assert!(True.holds().unwrap() && !False.holds().unwrap());
    }

    #[test]
    fn cmp_dispatch_is_le_lt_eq_only() {
        let (a, b) = (iv(r(1, 4), r(1, 2)), iv(r(1, 2), r(3, 4)));
        assert_eq!(cmp(EstCmp::Le, &a, &b).unwrap(), True);
        assert_eq!(cmp(EstCmp::Lt, &a, &b).unwrap(), Undetermined);
        assert_eq!(cmp(EstCmp::Lt, &b, &a).unwrap(), False);
        assert_eq!(cmp(EstCmp::Eq, &x(1, 3), &x(1, 3)).unwrap(), True);
        assert_eq!(cmp(EstCmp::Eq, &a, &x(1, 1)).unwrap(), False);
        // no ge/gt in the library: the source has no such functions or variants
        let src = include_str!("estcmp.rs");
        let (g1, g2) = (["pub fn ", "ge("].concat(), ["pub fn ", "gt("].concat());
        assert!(!src.contains(&g1) && !src.contains(&g2));
        let est = include_str!("../kernel/estimate.rs");
        assert!(!est.contains(&["    G", "e,"].concat()) && !est.contains(&["    G", "t,"].concat()));
    }

    #[test]
    fn exact_vs_est_straddle_is_undetermined() {
        // ES-01's dI = [1/2, 3/5] against mm_f(2) = 1/2 and mm_f(1) = 1
        let di = iv(r(1, 2), r(3, 5));
        assert_eq!(le(&x(1, 2), &di).unwrap(), True);
        assert_eq!(le(&di, &x(1, 1)).unwrap(), True);
        // a threshold inside the span: Undetermined both ways (was `false`)
        assert_eq!(le(&di, &x(11, 20)).unwrap(), Undetermined);
        assert_eq!(le(&x(11, 20), &di).unwrap(), Undetermined);
        assert_eq!(lt(&di, &x(11, 20)).unwrap(), Undetermined);
        assert_eq!(le(&di, &x(1, 3)).unwrap(), False);
    }

    #[test]
    fn centre_half_width_and_estimator_only() {
        use crate::kernel::estimate::EstimatorBound;
        // half_width_sq declared: centre 1/2, h = 1/10
        let b = Bound::Estimator(EstimatorBound::new(
            "t",
            r(1, 4),
            Some(RegCert::new("t", vec![r(1, 4)], Some(20), r(1, 4), r(1, 100))),
        ));
        let e = Span::of_est(&Est::new(r(1, 2), 20, b, "mm").unwrap()).unwrap();
        assert_eq!(le(&x(2, 5), &e).unwrap(), True);
        assert_eq!(le(&x(9, 20), &e).unwrap(), Undetermined);
        assert_eq!(lt(&e, &x(3, 5)).unwrap(), Undetermined); // touches 0.6
        assert_eq!(lt(&e, &x(7, 10)).unwrap(), True);
        // estimator-only (bernoulli variance) is not a bound
        let v = Bound::Estimator(EstimatorBound::new("bernoulli", r(2236, 9025), None));
        let ve = Est::new(r(52, 95), 20, v, "mm").unwrap();
        assert_eq!(Span::of_est(&ve).unwrap_err().code, ErrorCode::EstimateAsExact(None));
    }
}
