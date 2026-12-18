//! Bounded integer scalars with width, grain and kind (spec §2.1, §3.1).
//!
//! * [`N`] = `N[w]@g`, range `0 … 2^w − 1`.
//! * [`Z`] = `Z[w]@g`, range `−(2^(w−1)−1) … 2^(w−1)−1` (symmetric, so negation is total).
//!
//! Result widths follow the spec's conservative syntactic rules
//! (`+`/`−`: `max(w1,w2)+1`, `×`: `w1+w2`, `^k`: `k·w`), so arithmetic is exact by
//! construction and never needs a range check. The only ways to lose width are
//! explicit: [`Z::narrow`] / [`N::narrow`] return `Overflow` when the value does
//! not fit. v0 backs values with `i128`/`u128`, so an inferred width above 128 is
//! reported as `Overflow` (representation limit; a bigint backing would remove it).
//!
//! Operands of `+`, `−` and comparisons must have equal sites (`UndeclaredSymmetry`,
//! checked first), equal kinds (`KindMismatch`), and equal grains (`GrainMismatch`).
//! `×` multiplies grains and drops the kind.
//!
//! Site anchors and measure kinds are earned only through sealed operations (`with_site`
//! and `with_kind` are crate-internal):
//!
//! ```compile_fail
//! use granum_kernel::{Grain, SiteId, Z};
//! let z = Z::lit(1, 8, Grain::unit("px").unwrap()).unwrap();
//! let _ = z.with_site(Some(SiteId(0))); // error: private method
//! ```

use core::cmp::Ordering;
use core::fmt;

use super::error::{err, overflow, ErrorCode, KResult};
use super::grain::{Grain, Kind, SiteId};

/// Largest width the v0 backing supports.
pub const MAX_WIDTH: u32 = 128;

/// `⌈log₂ n⌉`, with `clog2(0) = clog2(1) = 0`.
pub fn clog2(n: u128) -> u32 {
    if n <= 1 {
        0
    } else {
        // n ≥ 2: ⌈log₂ n⌉ = bit length of (n − 1).
        let m = n.saturating_sub(1);
        MAX_WIDTH.saturating_sub(m.leading_zeros())
    }
}

/// `L(n) = clog2(n + 1)`: the width of a count of at most `n`.
pub fn count_width(n: u128) -> u32 {
    clog2(n.saturating_add(1)).max(1)
}

fn check_width(w: u32) -> KResult<()> {
    if w == 0 || w > MAX_WIDTH {
        return err(ErrorCode::WidthMismatch, format!("width {w} outside 1..={MAX_WIDTH}"));
    }
    Ok(())
}

fn result_width(w: Option<u32>, what: &str) -> KResult<u32> {
    match w {
        Some(w) if w <= MAX_WIDTH => Ok(w),
        _ => Err(overflow(&format!("{what}: inferred width exceeds the {MAX_WIDTH}-bit backing (bigint needed)"))),
    }
}

/// Largest magnitude of `Z[w]`: `2^(w−1) − 1`.
pub fn z_limit(w: u32) -> KResult<i128> {
    check_width(w)?;
    let shift = w.saturating_sub(1);
    if shift >= 127 {
        return Ok(i128::MAX);
    }
    1i128.checked_shl(shift).and_then(|x| x.checked_sub(1)).ok_or_else(|| overflow("z_limit"))
}

/// Largest value of `N[w]`: `2^w − 1`.
pub fn n_limit(w: u32) -> KResult<u128> {
    check_width(w)?;
    u128::MAX.checked_shr(MAX_WIDTH.saturating_sub(w)).ok_or_else(|| overflow("n_limit"))
}

/// Minimal width of `Z` holding `|v|`.
fn z_width_for(v: i128) -> u32 {
    let mag = v.unsigned_abs();
    MAX_WIDTH.saturating_sub(mag.leading_zeros()).saturating_add(1)
}

/// Types with a decidable zero test; used to build [`NonZero`] witnesses.
pub trait IsZero {
    /// Is this value zero?
    fn is_zero(&self) -> bool;
}

/// A value together with the (checked) fact that it is nonzero: spec `NZ(τ)`.
/// Division operations accept only `NonZero` divisors, so "divide by zero" cannot
/// be written; the zero test happens once, when the witness is built.
#[derive(Debug, Clone)]
pub struct NonZero<T>(T);

impl<T: IsZero> NonZero<T> {
    /// `nz?(x)`: `Some` iff `x ≠ 0`.
    pub fn new(x: T) -> Option<NonZero<T>> {
        if x.is_zero() {
            None
        } else {
            Some(NonZero(x))
        }
    }
}

impl<T> NonZero<T> {
    /// The underlying value.
    pub fn get(&self) -> &T {
        &self.0
    }
    /// Unwrap the value.
    pub fn into_inner(self) -> T {
        self.0
    }
}

/// `Tern = {−1, 0, 1}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Tern {
    /// −1
    Neg,
    /// 0
    Zero,
    /// +1
    Pos,
}

/// A signed scalar `Z[w]@g` with kind `k` (spec `Len<k>[w]@g` when `k ≠ None`).
///
/// No `PartialEq` is derived: `=` is only defined between values of the same
/// grain and kind, so it is the fallible [`Z::eq_value`].
#[derive(Debug, Clone, Hash)]
pub struct Z {
    v: i128,
    w: u32,
    grain: Grain,
    kind: Kind,
    site: Option<SiteId>,
}

impl IsZero for Z {
    fn is_zero(&self) -> bool {
        self.v == 0
    }
}

impl Z {
    /// `v : Z[w]@g` (unkinded). Out of range → `Overflow`.
    pub fn new(v: i128, w: u32, grain: Grain) -> KResult<Z> {
        let lim = z_limit(w)?;
        if v.unsigned_abs() > lim.unsigned_abs() {
            return err(ErrorCode::Overflow, format!("{v} does not fit Z[{w}] (|v| ≤ {lim})"));
        }
        Ok(Z { v, w, grain, kind: Kind::None, site: None })
    }

    /// A dimensionless literal at its minimal width.
    pub fn lit(v: i128) -> KResult<Z> {
        Z::lit_in(v, Grain::one())
    }

    /// A literal with grain `g` at its minimal width.
    pub fn lit_in(v: i128, grain: Grain) -> KResult<Z> {
        let w = result_width(Some(z_width_for(v)), "literal")?;
        Z::new(v, w, grain)
    }

    /// The value.
    pub fn value(&self) -> i128 {
        self.v
    }
    /// The declared width.
    pub fn width(&self) -> u32 {
        self.w
    }
    /// The grain.
    pub fn grain(&self) -> &Grain {
        &self.grain
    }
    /// The measure kind.
    pub fn kind(&self) -> Kind {
        self.kind
    }
    /// The spatial site anchor, if any.
    pub fn site(&self) -> Option<SiteId> {
        self.site
    }

    /// Tag with a measure kind (crate-internal: external callers earn kinds only via sealed measures).
    pub(crate) fn with_kind(mut self, kind: Kind) -> Z {
        self.kind = kind;
        self
    }

    /// Tag with a spatial site anchor (crate-internal: cross-site moves require `TransportCert`).
    pub(crate) fn with_site(mut self, site: Option<SiteId>) -> Z {
        self.site = site;
        self
    }

    /// Retag site, kind, and grain (callable only by `library::symmetry::TransportCert`).
    pub(crate) fn retag_site_and_form(mut self, site: Option<SiteId>, kind: Kind, grain: Grain) -> Z {
        self.site = site;
        self.kind = kind;
        self.grain = grain;
        self
    }

    /// Global precedence: site (`UndeclaredSymmetry`) -> kind (`KindMismatch`)
    /// -> grain (`GrainMismatch`).
    fn same_type_family(&self, o: &Z, op: &str) -> KResult<()> {
        if let (Some(s1), Some(s2)) = (self.site, o.site) {
            if s1 != s2 {
                return err(
                    ErrorCode::UndeclaredSymmetry,
                    format!("{op}: cross-site operation {s1} vs {s2} requires TransportCert"),
                );
            }
        }
        if self.kind != o.kind {
            return err(ErrorCode::KindMismatch, format!("{op}: kind {:?} vs {:?}", self.kind, o.kind));
        }
        if self.grain != o.grain {
            return err(ErrorCode::GrainMismatch, format!("{op}: grain {} vs {}", self.grain, o.grain));
        }
        Ok(())
    }

    /// `a + b : Z[max(w1,w2)+1]@g`.
    pub fn add(&self, o: &Z) -> KResult<Z> {
        self.same_type_family(o, "add")?;
        let w = result_width(self.w.max(o.w).checked_add(1), "add")?;
        let v = self.v.checked_add(o.v).ok_or_else(|| overflow("add"))?;
        Ok(Z { v, w, grain: self.grain.clone(), kind: self.kind, site: self.site.or(o.site) })
    }

    /// `a − b : Z[max(w1,w2)+1]@g`.
    pub fn sub(&self, o: &Z) -> KResult<Z> {
        self.same_type_family(o, "sub")?;
        let w = result_width(self.w.max(o.w).checked_add(1), "sub")?;
        let v = self.v.checked_sub(o.v).ok_or_else(|| overflow("sub"))?;
        Ok(Z { v, w, grain: self.grain.clone(), kind: self.kind, site: self.site.or(o.site) })
    }

    /// `−a : Z[w]@g` (total, since ranges are symmetric).
    pub fn neg(&self) -> Z {
        // |v| ≤ 2^(w−1)−1 ≤ i128::MAX, so negation cannot overflow.
        Z { v: self.v.checked_neg().unwrap_or(0), w: self.w, grain: self.grain.clone(), kind: self.kind, site: self.site }
    }

    /// `a × b : Z[w1+w2]@(g1·g2)`; preserves `Kind` when scaling by a dimensionless
    /// (`Grain::one()`), unkinded, site-free scalar and drops `Kind` otherwise.
    /// Site locality is preserved (cross-site products fail with `UndeclaredSymmetry`).
    pub fn mul(&self, o: &Z) -> KResult<Z> {
        if let (Some(s1), Some(s2)) = (self.site, o.site) {
            if s1 != s2 {
                return err(
                    ErrorCode::UndeclaredSymmetry,
                    format!("mul: cross-site operation {s1} vs {s2} requires TransportCert"),
                );
            }
        }
        let w = result_width(self.w.checked_add(o.w), "mul")?;
        let v = self.v.checked_mul(o.v).ok_or_else(|| overflow("mul"))?;
        let unit = Grain::one();
        let kind = if self.kind == Kind::None && self.grain == unit && self.site.is_none() {
            o.kind
        } else if o.kind == Kind::None && o.grain == unit && o.site.is_none() {
            self.kind
        } else {
            Kind::None
        };
        Ok(Z { v, w, grain: self.grain.mul(&o.grain)?, kind, site: self.site.or(o.site) })
    }

    /// `t × a : Z[w]@g`.
    pub fn tern_mul(&self, t: Tern) -> Z {
        match t {
            Tern::Pos => self.clone(),
            Tern::Neg => self.neg(),
            Tern::Zero => Z { v: 0, ..self.clone() },
        }
    }

    /// `a ^ k : Z[k·w]@g^k` (`k ≥ 1`); `a ^ 0 = 1 : Z[2]@1`; `a ^ 1 = a` (preserving kind).
    pub fn pow(&self, k: u32) -> KResult<Z> {
        if k == 0 {
            return Z::new(1, 2, Grain::one());
        }
        if k == 1 {
            return Ok(self.clone());
        }
        let mut acc = self.clone().with_kind(Kind::None);
        for _ in 1..k {
            acc = acc.mul(self)?;
        }
        Ok(acc)
    }

    /// `narrow[w'](a) : Z[w'] + Overflow` — the only way to shrink a width.
    pub fn narrow(&self, w: u32) -> KResult<Z> {
        let lim = z_limit(w)?;
        if self.v.unsigned_abs() > lim.unsigned_abs() {
            return err(ErrorCode::Overflow, format!("narrow[{w}]({}): exceeds {lim}", self.v));
        }
        Ok(Z { w, ..self.clone() })
    }

    /// `regrain[m](a) : Z[w+clog2(m+1)]@(g/m)` — exact refinement `k ↦ k·m`.
    pub fn regrain(&self, m: u64) -> KResult<Z> {
        if m == 0 {
            return err(ErrorCode::DivisionByZero, "regrain[0]");
        }
        let w = result_width(self.w.checked_add(clog2(u128::from(m).saturating_add(1))), "regrain")?;
        let v = self.v.checked_mul(i128::from(m)).ok_or_else(|| overflow("regrain"))?;
        Ok(Z { v, w, grain: self.grain.per(m)?, kind: self.kind, site: self.site })
    }

    /// `divmod[m](a) : Z[w]@(g·m) × Z[clog2(m)+1]@g` — explicit coarsening,
    /// Euclidean (remainder in `0..m`).
    pub fn divmod(&self, m: u64) -> KResult<(Z, Z)> {
        if m == 0 {
            return err(ErrorCode::DivisionByZero, "divmod[0]");
        }
        let mi = i128::from(m);
        let q = self.v.checked_div_euclid(mi).ok_or_else(|| overflow("divmod"))?;
        let r = self.v.checked_rem_euclid(mi).ok_or_else(|| overflow("divmod"))?;
        let rw = result_width(clog2(u128::from(m)).checked_add(1), "divmod")?;
        Ok((
            Z { v: q, w: self.w, grain: self.grain.times(m)?, kind: self.kind, site: self.site },
            Z { v: r, w: rw.max(2), grain: self.grain.clone(), kind: self.kind, site: self.site },
        ))
    }

    /// Exact comparison; grains and kinds must agree (widths may differ).
    pub fn cmp_value(&self, o: &Z) -> KResult<Ordering> {
        self.same_type_family(o, "compare")?;
        Ok(self.v.cmp(&o.v))
    }

    /// Exact equality; grains and kinds must agree (widths may differ).
    pub fn eq_value(&self, o: &Z) -> KResult<bool> {
        Ok(self.cmp_value(o)? == Ordering::Equal)
    }

    /// `nz?(a)`.
    pub fn nz(self) -> Option<NonZero<Z>> {
        NonZero::new(self)
    }
}

impl fmt::Display for Z {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} : Z[{}]@{}", self.v, self.w, self.grain)?;
        if self.kind != Kind::None {
            write!(f, " <{:?}>", self.kind)?;
        }
        Ok(())
    }
}

/// A natural scalar `N[w]@g`. Exact counts (`Count[w]`) are `N` with grain `1`.
#[derive(Debug, Clone, Hash)]
pub struct N {
    v: u128,
    w: u32,
    grain: Grain,
}

impl IsZero for N {
    fn is_zero(&self) -> bool {
        self.v == 0
    }
}

impl N {
    /// `v : N[w]@g`; out of range → `Overflow`.
    pub fn new(v: u128, w: u32, grain: Grain) -> KResult<N> {
        let lim = n_limit(w)?;
        if v > lim {
            return err(ErrorCode::Overflow, format!("{v} does not fit N[{w}] (≤ {lim})"));
        }
        Ok(N { v, w, grain })
    }

    /// A count (`Count[w]`, grain 1).
    pub fn count(v: u128, w: u32) -> KResult<N> {
        N::new(v, w, Grain::one())
    }

    /// The count `1 : Count[1]` (infallible).
    pub(crate) fn one_count() -> N {
        N { v: 1, w: 1, grain: Grain::one() }
    }

    /// The value.
    pub fn value(&self) -> u128 {
        self.v
    }
    /// The declared width.
    pub fn width(&self) -> u32 {
        self.w
    }
    /// The grain.
    pub fn grain(&self) -> &Grain {
        &self.grain
    }

    fn same_grain(&self, o: &N, op: &str) -> KResult<()> {
        if self.grain != o.grain {
            return err(ErrorCode::GrainMismatch, format!("{op}: grain {} vs {}", self.grain, o.grain));
        }
        Ok(())
    }

    /// `a + b : N[max(w1,w2)+1]@g`.
    pub fn add(&self, o: &N) -> KResult<N> {
        self.same_grain(o, "add")?;
        let w = result_width(self.w.max(o.w).checked_add(1), "add")?;
        let v = self.v.checked_add(o.v).ok_or_else(|| overflow("add"))?;
        Ok(N { v, w, grain: self.grain.clone() })
    }

    /// `a − b : Z[max(w1,w2)+1]@g` (no monus).
    pub fn sub(&self, o: &N) -> KResult<Z> {
        self.same_grain(o, "sub")?;
        let w = result_width(self.w.max(o.w).checked_add(1), "sub")?;
        let a = i128::try_from(self.v).map_err(|_| overflow("sub"))?;
        let b = i128::try_from(o.v).map_err(|_| overflow("sub"))?;
        let v = a.checked_sub(b).ok_or_else(|| overflow("sub"))?;
        Z::new(v, w, self.grain.clone())
    }

    /// `a × b : N[w1+w2]@(g1·g2)`.
    pub fn mul(&self, o: &N) -> KResult<N> {
        let w = result_width(self.w.checked_add(o.w), "mul")?;
        let v = self.v.checked_mul(o.v).ok_or_else(|| overflow("mul"))?;
        Ok(N { v, w, grain: self.grain.mul(&o.grain)? })
    }

    /// `narrow[w'](a) : N[w'] + Overflow`.
    pub fn narrow(&self, w: u32) -> KResult<N> {
        N::new(self.v, w, self.grain.clone())
    }

    /// Embed in `Z[w+1]@g`.
    pub fn to_z(&self) -> KResult<Z> {
        let w = result_width(self.w.checked_add(1), "to_z")?;
        let v = i128::try_from(self.v).map_err(|_| overflow("to_z"))?;
        Z::new(v, w, self.grain.clone())
    }

    /// Exact comparison; grains must agree.
    pub fn cmp_value(&self, o: &N) -> KResult<Ordering> {
        self.same_grain(o, "compare")?;
        Ok(self.v.cmp(&o.v))
    }

    /// `nz?(a)`.
    pub fn nz(self) -> Option<NonZero<N>> {
        NonZero::new(self)
    }
}

impl fmt::Display for N {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} : N[{}]@{}", self.v, self.w, self.grain)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    fn px() -> Grain {
        Grain::unit("px").unwrap()
    }

    #[test]
    fn ranges() {
        assert_eq!(z_limit(8).unwrap(), 127);
        assert_eq!(z_limit(128).unwrap(), i128::MAX);
        assert_eq!(n_limit(8).unwrap(), 255);
        assert_eq!(n_limit(128).unwrap(), u128::MAX);
        assert_eq!(Z::new(128, 8, px()).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Z::new(-128, 8, px()).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Z::new(-127, 8, px()).unwrap().neg().value(), 127);
        assert_eq!(Z::new(0, 0, px()).unwrap_err().code, ErrorCode::WidthMismatch);
        assert_eq!(Z::lit(127).unwrap().width(), 8);
        assert_eq!(Z::lit(0).unwrap().width(), 1);
        assert_eq!(Z::lit(i128::MIN).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!((clog2(1), clog2(2), clog2(3), clog2(4), clog2(4096)), (0, 1, 2, 2, 12));
    }

    #[test]
    fn width_rules_are_syntactic() {
        let a = Z::new(100, 8, px()).unwrap();
        let b = Z::new(100, 8, px()).unwrap();
        let s = a.add(&b).unwrap();
        assert_eq!((s.value(), s.width()), (200, 9));
        // Spec example 7: `within 8 { 100 + 100 }` → Overflow, via explicit narrow.
        assert_eq!(s.narrow(8).unwrap_err().code, ErrorCode::Overflow);
        let p = a.mul(&b).unwrap();
        assert_eq!((p.value(), p.width()), (10000, 16));
        assert_eq!(p.grain().to_string(), "px^2");
        // Width growth past the backing is an explicit Overflow, never a wrap.
        let big = Z::new(1, 100, px()).unwrap();
        assert_eq!(big.mul(&big).unwrap_err().code, ErrorCode::Overflow);
        let n = N::new(3, 4, px()).unwrap();
        let m = N::new(5, 4, px()).unwrap();
        let d = n.sub(&m).unwrap();
        assert_eq!((d.value(), d.width()), (-2, 5));
        assert_eq!(n.add(&m).unwrap().width(), 5);
        assert_eq!(n.mul(&m).unwrap().width(), 8);
        assert_eq!(N::new(16, 4, px()).unwrap_err().code, ErrorCode::Overflow);
    }

    #[test]
    fn grain_and_kind_discipline() {
        let a = Z::new(3, 8, px()).unwrap();
        let b = Z::new(3, 8, px().per(2).unwrap()).unwrap();
        assert_eq!(a.add(&b).unwrap_err().code, ErrorCode::GrainMismatch);
        // regrain[2](a) + b is accepted (spec example 7).
        let a2 = a.regrain(2).unwrap();
        assert_eq!((a2.value(), a2.width()), (6, 10));
        assert_eq!(a2.add(&b).unwrap().value(), 9);
        let (q, r) = Z::new(-7, 8, px().per(2).unwrap()).unwrap().divmod(2).unwrap();
        assert_eq!((q.value(), r.value()), (-4, 1));
        assert_eq!(q.grain(), &px());
        let fid = crate::kernel::grain::FormId::from_bytes([1u8; 32]);
        let k = a.clone().with_kind(Kind::Quad(fid)).with_site(Some(SiteId(0)));
        assert_eq!(k.add(&a).unwrap_err().code, ErrorCode::KindMismatch);
        // Kind before grain: different kind AND different grain reports KindMismatch.
        let kb = b.clone().with_kind(Kind::Quad(fid)).with_site(Some(SiteId(0)));
        assert_eq!(kb.add(&a).unwrap_err().code, ErrorCode::KindMismatch);
        assert_eq!(a.sub(&kb).unwrap_err().code, ErrorCode::KindMismatch);
        // Site before kind/grain, and preserved through mul (closing Q(p)^2 + Q(q)^2 leak).
        let k_q = a.clone().with_kind(Kind::Quad(fid)).with_site(Some(SiteId(1)));
        assert_eq!(k.add(&k_q).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
        assert_eq!(k.mul(&k_q).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
        let sq_p = k.mul(&k).unwrap();
        let sq_q = k_q.mul(&k_q).unwrap();
        assert_eq!(sq_p.kind(), Kind::None);
        assert_eq!(sq_p.site(), Some(SiteId(0)));
        assert_eq!(sq_p.add(&sq_q).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
        assert!(Z::lit(0).unwrap().nz().is_none());
        assert_eq!(Z::lit(-3).unwrap().nz().unwrap().get().value(), -3);
        assert_eq!(a.pow(3).unwrap().width(), 24);
        assert_eq!(a.tern_mul(Tern::Neg).value(), -3);
    }
}
