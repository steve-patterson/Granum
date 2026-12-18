//! The exact-field interface shared by library algorithms (chromogeometry,
//! polynumbers). Implemented by [`Rat`] and by the kernel's
//! [`Fp`]; external code (e.g. a closed-width checking domain) may implement it
//! too. Division only accepts a [`NonZero`] divisor.

use crate::kernel::error::KResult;
use crate::kernel::fp::{Field, Fp};
use crate::kernel::scalar::{IsZero, NonZero};

use super::rat::Rat;

/// An exact field with checked operations.
pub trait ExactField: Clone + IsZero {
    /// Context needed to build constants (e.g. the modulus for `F[p]`).
    type Ctx: Clone + PartialEq;
    /// The context of this element.
    fn ctx(&self) -> Self::Ctx;
    /// The integer `n` in this field (reduced mod p for `F[p]`; range-checked
    /// for bounded domains).
    fn from_int(ctx: &Self::Ctx, n: i128) -> KResult<Self>;
    /// `a + b`.
    fn add(&self, o: &Self) -> KResult<Self>;
    /// `a − b`.
    fn sub(&self, o: &Self) -> KResult<Self>;
    /// `a × b`.
    fn mul(&self, o: &Self) -> KResult<Self>;
    /// `−a`.
    fn neg(&self) -> KResult<Self>;
    /// `a / d`, `d` proven nonzero.
    fn div(&self, d: &NonZero<Self>) -> KResult<Self>;
    /// Fallible exact equality of canonical forms (`Err(Overflow)` if verification
    /// exceeds exact backing capacity).
    fn eq_exact(&self, o: &Self) -> KResult<bool>;
    /// True iff this constant is a unit (invertible) modulo `m` (used for `NzDomain::ZMod(m)`).
    fn is_unit_mod(&self, _m: u64) -> bool {
        false
    }
}

impl ExactField for Rat {
    type Ctx = ();
    fn ctx(&self) {}
    fn from_int(_: &(), n: i128) -> KResult<Rat> {
        Ok(Rat::from_int(n))
    }
    fn add(&self, o: &Rat) -> KResult<Rat> {
        Rat::add(*self, *o)
    }
    fn sub(&self, o: &Rat) -> KResult<Rat> {
        Rat::sub(*self, *o)
    }
    fn mul(&self, o: &Rat) -> KResult<Rat> {
        Rat::mul(*self, *o)
    }
    fn neg(&self) -> KResult<Rat> {
        Rat::neg(*self)
    }
    fn div(&self, d: &NonZero<Rat>) -> KResult<Rat> {
        Rat::div(*self, d)
    }
    fn eq_exact(&self, o: &Rat) -> KResult<bool> {
        Ok(self == o)
    }
    fn is_unit_mod(&self, m: u64) -> bool {
        if m < 2 || self.is_zero() {
            return false;
        }
        let mb = crate::kernel::bigint::BigInt::from_u128(u128::from(m));
        crate::kernel::bigint::BigInt::gcd(self.num_big(), mb).is_one()
            && crate::kernel::bigint::BigInt::gcd(self.den_big(), mb).is_one()
    }
}

impl ExactField for Fp {
    type Ctx = Field;
    fn ctx(&self) -> Field {
        self.field()
    }
    fn from_int(f: &Field, n: i128) -> KResult<Fp> {
        Ok(f.reduce(n))
    }
    fn add(&self, o: &Fp) -> KResult<Fp> {
        Fp::add(*self, *o)
    }
    fn sub(&self, o: &Fp) -> KResult<Fp> {
        Fp::sub(*self, *o)
    }
    fn mul(&self, o: &Fp) -> KResult<Fp> {
        Fp::mul(*self, *o)
    }
    fn neg(&self) -> KResult<Fp> {
        Ok(Fp::neg(*self))
    }
    fn div(&self, d: &NonZero<Fp>) -> KResult<Fp> {
        Fp::div(*self, d)
    }
    fn eq_exact(&self, o: &Fp) -> KResult<bool> {
        Ok(self == o)
    }
    fn is_unit_mod(&self, m: u64) -> bool {
        m >= 2 && m == self.field().p() && !self.is_zero()
    }
}
