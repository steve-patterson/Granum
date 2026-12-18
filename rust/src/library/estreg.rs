//! The estimator registry (`docs/SPEC.md` §1, `docs/NOT_ENFORCED.md` §3).
//!
//! An `Est` bound `{estimator: name, params}` names a registry entry. Only the
//! registry certifies a half-width (A4.3: a bound written in a claim is not a
//! certificate): an entry declares either nothing (uncertified: any comparison
//! on the estimate is `EstimateAsExact`), a `half_width` h (converted exactly to
//! h² = h·h, A4.2), or a `half_width_sq` h². The certificate is a sealed
//! [`RegCert`] that only this module can create.
//!
//! Neither schema nor suite carries a machine-readable registry; the only entry
//! the suites and `verify_v02.py` know is `bernoulli` (param `r`), which has no
//! certified half-width until the post-freeze registry change (A3). Its value
//! r(1−r) is a variance, not a bound.

use crate::kernel::error::{cert_err, err, CertDetail, ErrorCode, KResult};
use crate::kernel::estimate::{Bound, EstimatorBound, RegCert};
use crate::library::rat::{self, Rat};

/// A parameter function of an entry (positional, in [`Entry::params`] order).
pub type ParamFn = fn(&[Rat]) -> KResult<Rat>;

/// What an entry declares about its half-width.
#[derive(Clone, Copy)]
pub enum HalfWidthDecl {
    /// Nothing certified: the bound is uncertified (`EstimateAsExact` in comparisons).
    None,
    /// A half-width h ≥ 0 (converted exactly to h² = h·h).
    HalfWidth(ParamFn),
    /// A squared half-width h² ≥ 0.
    HalfWidthSq(ParamFn),
}

/// One registry entry.
pub struct Entry {
    name: &'static str,
    params: &'static [&'static str],
    value: ParamFn,
    half_width: HalfWidthDecl,
}

impl Entry {
    /// Registry-only constructor (entries are not user-extensible).
    pub(crate) const fn new(name: &'static str, params: &'static [&'static str], value: ParamFn, half_width: HalfWidthDecl) -> Entry {
        Entry { name, params, value, half_width }
    }

    /// Estimator name.
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// Parameter names, in positional order.
    pub fn params(&self) -> &'static [&'static str] {
        self.params
    }

    /// Does this entry certify a half-width?
    pub fn certified(&self) -> bool {
        !matches!(self.half_width, HalfWidthDecl::None)
    }

    /// The bound this entry gives for the parameter values `args` (positional).
    /// A wrong parameter count is `NotInGrain`; a negative half-width is
    /// `CertificateInvalid[est-bound]`.
    pub fn bound(&self, args: &[Rat]) -> KResult<Bound<Rat>> {
        self.build_bound(args, None)
    }

    /// The bound this entry gives for `(args, n)`, binding the sample count `n`
    /// inside any certified [`RegCert`].
    pub fn bound_for_n(&self, args: &[Rat], n: u64) -> KResult<Bound<Rat>> {
        self.build_bound(args, Some(n))
    }

    fn build_bound(&self, args: &[Rat], n: Option<u64>) -> KResult<Bound<Rat>> {
        if args.len() != self.params.len() {
            return err(ErrorCode::NotInGrain, format!("estimator '{}' takes params {:?}", self.name, self.params));
        }
        let value = (self.value)(args)?;
        let cert = match self.half_width {
            HalfWidthDecl::None => None,
            HalfWidthDecl::HalfWidth(f) => {
                let h = f(args)?;
                if h < Rat::ZERO {
                    return cert_err(CertDetail::EstBound, "registry half_width must be ≥ 0");
                }
                Some(RegCert::new(self.name, args.to_vec(), n, value, h.mul(h)?))
            }
            HalfWidthDecl::HalfWidthSq(f) => {
                let h2 = f(args)?;
                if h2 < Rat::ZERO {
                    return cert_err(CertDetail::EstBound, "registry half_width_sq must be ≥ 0");
                }
                Some(RegCert::new(self.name, args.to_vec(), n, value, h2))
            }
        };
        Ok(Bound::Estimator(EstimatorBound::new(self.name, value, cert)))
    }
}

fn bernoulli_value(a: &[Rat]) -> KResult<Rat> {
    match rat::bernoulli(a.first().copied().unwrap_or(Rat::ZERO))? {
        Bound::Estimator(eb) => Ok(*eb.value()),
        Bound::Interval { .. } => err(ErrorCode::NotInGrain, "bernoulli"),
    }
}

/// The registry. `bernoulli` (param `r`, value r(1−r)) declares no half-width.
pub static REGISTRY: [Entry; 1] = [Entry::new("bernoulli", &["r"], bernoulli_value, HalfWidthDecl::None)];

/// Look an estimator up by name.
pub fn lookup(name: &str) -> Option<&'static Entry> {
    REGISTRY.iter().find(|e| e.name == name)
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use crate::kernel::estimate::Est;
    use crate::library::estcmp::{self, Span};
    use crate::Tri;

    fn r(n: i128, d: i128) -> Rat {
        Rat::ratio(n, d).unwrap()
    }
    fn tenth(_: &[Rat]) -> KResult<Rat> {
        Rat::ratio(1, 10)
    }
    fn hundredth(_: &[Rat]) -> KResult<Rat> {
        Rat::ratio(1, 100)
    }
    fn minus(_: &[Rat]) -> KResult<Rat> {
        Rat::ratio(-1, 10)
    }

    #[test]
    fn bernoulli_is_registered_and_uncertified() {
        let e = lookup("bernoulli").unwrap();
        assert!(!e.certified());
        assert_eq!(e.params(), &["r"]);
        let b = e.bound(&[r(52, 95)]).unwrap();
        assert!(matches!(&b, Bound::Estimator(eb) if *eb.value() == r(2236, 9025) && eb.cert().is_none()));
        let est = Est::new(r(52, 95), 20, b, "myrheim-meyer").unwrap();
        let x = Span::of_est(&est).unwrap_err();
        assert_eq!(x.code, ErrorCode::EstimateAsExact(None));
        assert!(lookup("gaussian").is_none());
        assert_eq!(e.bound(&[]).unwrap_err().code, ErrorCode::NotInGrain);
    }

    #[test]
    fn half_width_and_half_width_sq_entries_certify_the_same_span() {
        // A4.2: half_width h is converted exactly to h² = h·h
        let hw = Entry::new("hw", &["r"], |a| Ok(a.first().copied().unwrap_or(Rat::ZERO)), HalfWidthDecl::HalfWidth(tenth));
        let hs = Entry::new("hs", &["r"], |a| Ok(a.first().copied().unwrap_or(Rat::ZERO)), HalfWidthDecl::HalfWidthSq(hundredth));
        let (a, b) = (hw.bound(&[r(1, 4)]).unwrap(), hs.bound(&[r(1, 4)]).unwrap());
        let sa = Span::of_est(&Est::new(r(1, 2), 10, a, "m").unwrap()).unwrap();
        let sb = Span::of_est(&Est::new(r(1, 2), 10, b, "m").unwrap()).unwrap();
        assert_eq!(sa, sb);
        assert_eq!((sa.c(), sa.h2()), (r(1, 2), r(1, 100))); // centre = the estimate's value
        assert_eq!(estcmp::le(&Span::exact(r(2, 5)), &sa).unwrap(), Tri::True);
        assert_eq!(estcmp::lt(&Span::exact(r(2, 5)), &sa).unwrap(), Tri::Undetermined); // touches 0.4
        let neg = Entry::new("neg", &[], |_| Ok(Rat::ZERO), HalfWidthDecl::HalfWidth(minus));
        assert_eq!(neg.bound(&[]).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::EstBound));
        let negsq = Entry::new("neg", &[], |_| Ok(Rat::ZERO), HalfWidthDecl::HalfWidthSq(minus));
        assert_eq!(negsq.bound(&[]).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::EstBound));
    }
}
