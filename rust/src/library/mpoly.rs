//! Sparse multivariate polynomials and rational functions over an exact field,
//! plus the three certificate checkers that use them: `identity`, `sos` and
//! `grid` (spec §4.1–4.2). Library layer: the spec lists "sparse polynomials over
//! Q and F_p" in the trusted base, but this crate keeps the kernel minimal and puts
//! them here; the checkers are small enough to audit.
//!
//! * Monomials are dense exponent vectors with trailing zeros trimmed, ordered
//!   lexicographically (`x0 > x1 > …`), which is a monomial order, so exact
//!   division by the leading term terminates.
//! * A [`RatFn`] is `num/den` with `den ≢ 0`; equality is cross-multiplication
//!   (`a·d = c·b`), exactly the spec's identity rule. No gcd is taken.
//! * Failures: a false identity is `IdentityFails`; inside an SOS certificate
//!   bad weights / multiplier are `CertificateInvalid[sos]` and a false
//!   certificate identity is `CertificateInvalid[ident]`; a grid counterexample
//!   or count mismatch is `CertificateInvalid[grid]`.

use std::collections::BTreeMap;
use std::fmt;

use crate::kernel::error::{cert_err, err, CertDetail, ErrorCode, KResult, KernelError};
use crate::kernel::scalar::{IsZero, NonZero};

use super::field::ExactField;

fn nz<T: IsZero>(x: T) -> KResult<NonZero<T>> {
    NonZero::new(x).ok_or_else(|| KernelError::new(ErrorCode::DivisionByZero, "zero divisor"))
}

/// A monomial: exponent of variable `i` at index `i`, trailing zeros trimmed.
pub type Mono = Vec<u32>;

fn mono_mul(a: &Mono, b: &Mono) -> KResult<Mono> {
    let n = a.len().max(b.len());
    let mut m = Vec::with_capacity(n);
    for i in 0..n {
        let x = a.get(i).copied().unwrap_or(0);
        let y = b.get(i).copied().unwrap_or(0);
        m.push(x.checked_add(y).ok_or_else(|| KernelError::new(ErrorCode::Overflow, "monomial degree"))?);
    }
    Ok(m)
}

/// `a / b` if `b` divides `a`.
fn mono_div(a: &Mono, b: &Mono) -> Option<Mono> {
    if b.len() > a.len() {
        return None;
    }
    let mut m: Mono = Vec::with_capacity(a.len());
    for (i, &x) in a.iter().enumerate() {
        m.push(x.checked_sub(b.get(i).copied().unwrap_or(0))?);
    }
    while m.last() == Some(&0) {
        m.pop();
    }
    Some(m)
}

/// A sparse polynomial: nonzero coefficients only.
#[derive(Clone)]
pub struct Poly<F: ExactField> {
    ctx: F::Ctx,
    terms: BTreeMap<Mono, F>,
}

impl<F: ExactField> Poly<F> {
    /// The zero polynomial.
    pub fn zero(ctx: &F::Ctx) -> Self {
        Poly { ctx: ctx.clone(), terms: BTreeMap::new() }
    }

    /// A constant.
    pub fn constant(c: F) -> Self {
        let mut p = Poly::zero(&c.ctx());
        if !c.is_zero() {
            p.terms.insert(Vec::new(), c);
        }
        p
    }

    /// The variable `x_i`.
    pub fn var(ctx: &F::Ctx, i: usize) -> KResult<Self> {
        let mut m = vec![0u32; i];
        m.push(1);
        let mut p = Poly::zero(ctx);
        p.terms.insert(m, F::from_int(ctx, 1)?);
        Ok(p)
    }

    /// Is this the zero polynomial?
    pub fn is_zero_poly(&self) -> bool {
        self.terms.is_empty()
    }

    /// The constant value, if the polynomial is constant.
    pub fn as_constant(&self) -> Option<F> {
        match self.terms.len() {
            0 => F::from_int(&self.ctx, 0).ok(),
            1 => self.terms.get(&Vec::new()).cloned(),
            _ => None,
        }
    }

    /// Terms (monomial, coefficient), in increasing monomial order.
    pub fn terms(&self) -> impl Iterator<Item = (&Mono, &F)> {
        self.terms.iter()
    }

    fn add_term(&mut self, m: Mono, c: F) -> KResult<()> {
        let v = match self.terms.remove(&m) {
            Some(old) => old.add(&c)?,
            None => c,
        };
        if !v.is_zero() {
            self.terms.insert(m, v);
        }
        Ok(())
    }

    fn same_ctx(&self, o: &Self) -> KResult<()> {
        if self.ctx != o.ctx {
            return err(ErrorCode::WidthMismatch, "polynomials over different fields");
        }
        Ok(())
    }

    /// `a + b`.
    pub fn add(&self, o: &Self) -> KResult<Self> {
        self.same_ctx(o)?;
        let mut r = self.clone();
        for (m, c) in &o.terms {
            r.add_term(m.clone(), c.clone())?;
        }
        Ok(r)
    }

    /// `−a`.
    pub fn neg(&self) -> KResult<Self> {
        let mut r = Poly::zero(&self.ctx);
        for (m, c) in &self.terms {
            r.terms.insert(m.clone(), c.neg()?);
        }
        Ok(r)
    }

    /// `a − b`.
    pub fn sub(&self, o: &Self) -> KResult<Self> {
        self.same_ctx(o)?;
        self.add(&o.neg()?)
    }

    /// `a × b`.
    pub fn mul(&self, o: &Self) -> KResult<Self> {
        self.same_ctx(o)?;
        let mut r = Poly::zero(&self.ctx);
        for (m1, c1) in &self.terms {
            for (m2, c2) in &o.terms {
                r.add_term(mono_mul(m1, m2)?, c1.mul(c2)?)?;
            }
        }
        Ok(r)
    }

    /// Multiply by a scalar.
    pub fn scale(&self, c: &F) -> KResult<Self> {
        self.mul(&Poly::constant(c.clone()))
    }

    /// Exact quotient `self / d` if `d` divides `self` (lex leading-term division),
    /// `None` otherwise. `d` must be nonzero (else `None`).
    pub fn exact_div(&self, d: &Self) -> KResult<Option<Self>> {
        self.same_ctx(d)?;
        let Some((dm, dc)) = d.terms.iter().next_back() else { return Ok(None) };
        let dc_nz = nz(dc.clone())?;
        let mut rem = self.clone();
        let mut q = Poly::zero(&self.ctx);
        while let Some((rm, rc)) = rem.terms.iter().next_back() {
            let Some(m) = mono_div(rm, dm) else { return Ok(None) };
            let c = rc.div(&dc_nz)?;
            let mut t = Poly::zero(&self.ctx);
            t.terms.insert(m.clone(), c.clone());
            rem = rem.sub(&t.mul(d)?)?;
            q.add_term(m, c)?;
        }
        Ok(Some(q))
    }

    /// Exact equality.
    pub fn eq_poly(&self, o: &Self) -> KResult<bool> {
        Ok(self.sub(o)?.is_zero_poly())
    }

    /// Keep only monomials whose weighted degree `Σ w_i e_i` is `< below`.
    pub fn truncate_weighted(&self, weights: &[(usize, u32)], below: u64) -> Self {
        let mut r = Poly::zero(&self.ctx);
        for (m, c) in &self.terms {
            let deg: u64 = weights
                .iter()
                .map(|&(i, w)| u64::from(m.get(i).copied().unwrap_or(0)).saturating_mul(u64::from(w)))
                .fold(0u64, u64::saturating_add);
            if deg < below {
                r.terms.insert(m.clone(), c.clone());
            }
        }
        r
    }
}

impl<F: ExactField + fmt::Display> fmt::Display for Poly<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return f.write_str("0");
        }
        let mut first = true;
        for (m, c) in self.terms.iter().rev() {
            if !first {
                f.write_str(" + ")?;
            }
            first = false;
            write!(f, "({c})")?;
            for (i, e) in m.iter().enumerate() {
                if *e > 0 {
                    write!(f, "·x{i}^{e}")?;
                }
            }
        }
        Ok(())
    }
}

/// A rational function `num/den`, `den ≢ 0`.
#[derive(Clone)]
pub struct RatFn<F: ExactField> {
    num: Poly<F>,
    den: Poly<F>,
}

impl<F: ExactField> RatFn<F> {
    /// A polynomial as a rational function.
    pub fn poly(p: Poly<F>) -> KResult<Self> {
        let one = F::from_int(&p.ctx, 1)?;
        Ok(RatFn { den: Poly::constant(one), num: p })
    }

    /// `num/den`, `den ≢ 0` (else `DivisionByZero`).
    pub fn ratio(num: Poly<F>, den: Poly<F>) -> KResult<Self> {
        if den.is_zero_poly() {
            return err(ErrorCode::DivisionByZero, "rational function with zero denominator");
        }
        RatFn { num, den }.tidy()
    }

    /// Numerator.
    pub fn num(&self) -> &Poly<F> {
        &self.num
    }

    /// Denominator.
    pub fn den(&self) -> &Poly<F> {
        &self.den
    }

    /// Fold a constant denominator into the numerator; cancel when one side
    /// divides the other exactly.
    fn tidy(self) -> KResult<Self> {
        if self.num.is_zero_poly() {
            return RatFn::poly(self.num);
        }
        if let Some(c) = self.den.as_constant() {
            let inv = F::from_int(&self.num.ctx, 1)?.div(&nz(c)?)?;
            return RatFn::poly(self.num.scale(&inv)?);
        }
        if let Some(q) = self.num.exact_div(&self.den)? {
            return RatFn::poly(q);
        }
        Ok(self)
    }

    /// The polynomial, if the denominator is 1.
    pub fn as_poly(&self) -> Option<&Poly<F>> {
        self.den.as_constant().map(|_| &self.num)
    }
}

impl<F: ExactField> IsZero for RatFn<F> {
    fn is_zero(&self) -> bool {
        self.num.is_zero_poly()
    }
}

impl<F: ExactField> ExactField for RatFn<F> {
    type Ctx = F::Ctx;
    fn ctx(&self) -> F::Ctx {
        self.num.ctx.clone()
    }
    fn from_int(ctx: &F::Ctx, n: i128) -> KResult<Self> {
        RatFn::poly(Poly::constant(F::from_int(ctx, n)?))
    }
    fn add(&self, o: &Self) -> KResult<Self> {
        if self.den.eq_poly(&o.den)? {
            return RatFn { num: self.num.add(&o.num)?, den: self.den.clone() }.tidy();
        }
        let num = self.num.mul(&o.den)?.add(&o.num.mul(&self.den)?)?;
        RatFn { num, den: self.den.mul(&o.den)? }.tidy()
    }
    fn sub(&self, o: &Self) -> KResult<Self> {
        self.add(&o.neg()?)
    }
    fn mul(&self, o: &Self) -> KResult<Self> {
        RatFn { num: self.num.mul(&o.num)?, den: self.den.mul(&o.den)? }.tidy()
    }
    fn neg(&self) -> KResult<Self> {
        Ok(RatFn { num: self.num.neg()?, den: self.den.clone() })
    }
    fn div(&self, d: &NonZero<Self>) -> KResult<Self> {
        let d = d.get();
        RatFn { num: self.num.mul(&d.den)?, den: self.den.mul(&d.num)? }.tidy()
    }
    fn eq_exact(&self, o: &Self) -> KResult<bool> {
        if self.num.eq_poly(&o.num)? && self.den.eq_poly(&o.den)? {
            return Ok(true);
        }
        let a = self.num.mul(&o.den)?;
        let b = o.num.mul(&self.den)?;
        a.eq_poly(&b)
    }
}

impl<F: ExactField + fmt::Display> fmt::Display for RatFn<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.as_poly() {
            Some(p) => write!(f, "{p}"),
            None => write!(f, "({}) / ({})", self.num, self.den),
        }
    }
}

/// The cross-multiplied residue `num(a − b)` (zero iff `a ≡ b`).
pub fn residue<F: ExactField>(a: &RatFn<F>, b: &RatFn<F>) -> KResult<Poly<F>> {
    a.num.mul(&b.den)?.sub(&b.num.mul(&a.den)?)
}

/// `identity`: `lhs ≡ rhs` as rational functions, else `IdentityFails`.
pub fn identity<F: ExactField + fmt::Display>(lhs: &RatFn<F>, rhs: &RatFn<F>) -> KResult<()> {
    let r = residue(lhs, rhs)?;
    if r.is_zero_poly() {
        Ok(())
    } else {
        err(ErrorCode::IdentityFails, format!("non-zero numerator {r}"))
    }
}

/// The ring a nonzero derivation is made in (spec §3.3). Rules 3 (products) and
/// 6 (factors of a declared nonzero value) are sound only without zero divisors:
/// Z, Q, F_p and polynomial rings over them. In `Z/m` with `m` composite they are
/// refused (e.g. `2·3 = 0` in Z/6), and only rules 1–2 apply.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NzDomain {
    /// The integers (or `Z[vars]`).
    Z,
    /// The rationals (or `Q[vars]` / `Q(vars)`).
    Q,
    /// A prime field `F_p` (or `F_p[vars]`); the modulus must be prime.
    Fp(u64),
    /// Z/m for a composite m: has zero divisors.
    ZMod(u64),
}

impl NzDomain {
    /// No zero divisors? (`Fp(p)` re-checks primality; `ZMod(m)` is integral only if m is prime.)
    pub fn integral(self) -> bool {
        match self {
            NzDomain::Z | NzDomain::Q => true,
            NzDomain::Fp(p) | NzDomain::ZMod(p) => crate::kernel::fp::is_prime(p),
        }
    }
}

/// A factorization certificate `h = c · f_1 · … · f_k` for a declared nonzero
/// `h` (rule 6; suite `certificate.factorization = [{of, c, factors}]`, a
/// repeated factor listed again). The checker multiplies it out exactly.
pub struct FactorCert<F: ExactField> {
    /// The declared nonzero hypothesis (`of`).
    pub hyp: Poly<F>,
    /// The constant `c` (nonzero).
    pub c: F,
    /// Its claimed factors.
    pub factors: Vec<Poly<F>>,
}

/// Derive `e ≠ 0` from (1) nonzero constants, (2) declared hypotheses (up to a
/// nonzero constant factor), (3) products, by exact trial division by
/// hypotheses, and (6) factors listed in a checked [`FactorCert`]. Rules 3 and 6
/// need an integral domain (`dom.integral()`); otherwise they are not used.
/// No derivation is `DivisionByZero`; a factor certificate that does not multiply
/// out to its hypothesis is `CertificateInvalid[witness]` (the factorization is
/// the supplied witness of an existential claim).
pub fn nz_derive<F: ExactField>(e: &Poly<F>, dom: NzDomain, hyps: &[Poly<F>], certs: &[FactorCert<F>]) -> KResult<()> {
    if e.is_zero_poly() {
        return err(ErrorCode::DivisionByZero, "divisor is identically zero");
    }
    if hyps.iter().any(Poly::is_zero_poly) {
        return err(ErrorCode::DivisionByZero, "nonzero hypothesis is identically zero");
    }
    let integral = dom.integral();
    let mut known: Vec<Poly<F>> = hyps.to_vec();
    if integral {
        for c in certs {
            let mut found = false;
            for h in hyps {
                if h.eq_poly(&c.hyp)? {
                    found = true;
                    break;
                }
            }
            if !found {
                return err(ErrorCode::DivisionByZero, "factor certificate for an undeclared hypothesis");
            }
            let prod = c.factors.iter().try_fold(Poly::constant(c.c.clone()), |a, f| a.mul(f))?;
            if !prod.eq_poly(&c.hyp)? {
                return cert_err(CertDetail::Witness, "factorization does not multiply out to the hypothesis");
            }
            known.extend(c.factors.iter().cloned());
        }
    }
    let const_unit = |c: F| -> bool {
        match dom {
            NzDomain::ZMod(m) => c.is_unit_mod(m),
            _ => !c.is_zero(),
        }
    };
    let mut cur = e.clone();
    // Each pass divides out one known nonzero factor, so degree strictly drops
    // (or we stop): at most `terms·degree` passes; bounded by a fuel counter.
    let mut fuel: u32 = 4096;
    loop {
        if cur.as_constant().is_some_and(const_unit) {
            return Ok(());
        }
        // rule 2: cur is a unit-constant multiple of a known nonzero value
        for h in &known {
            if let Some(q) = cur.exact_div(h)? {
                if q.as_constant().is_some_and(const_unit) {
                    return Ok(());
                }
            }
        }
        if !integral {
            break;
        }
        // rule 6 with a computed (untrusted) factorization: cur divides a known
        // nonzero h, h = cur · q; trusted only after multiplying it out.
        for h in &known {
            if let Some(q) = h.exact_div(&cur)? {
                if cur.mul(&q)?.eq_poly(h)? {
                    return Ok(());
                }
            }
        }
        // rule 3: cur = h · q with h known nonzero; continue with q
        let mut next = None;
        for h in &known {
            if h.as_constant().is_some() {
                continue;
            }
            if let Some(q) = cur.exact_div(h)? {
                next = Some(q);
                break;
            }
        }
        match (next, fuel.checked_sub(1)) {
            (Some(q), Some(f)) => {
                cur = q;
                fuel = f;
            }
            _ => break,
        }
    }
    err(ErrorCode::DivisionByZero, "divisor has no nonzero derivation from the declared hypotheses")
}

/// Is `x > 0`? (For SOS weights; the caller supplies the order of its field.)
pub trait Positive {
    /// `x > 0`.
    fn positive(&self) -> bool;
}

impl Positive for super::rat::Rat {
    fn positive(&self) -> bool {
        self.is_pos()
    }
}

/// A weighted sum of squares `Σ c_i s_i²`, every `c_i > 0`.
pub struct Sos<F: ExactField> {
    /// `(c_i, s_i)` pairs.
    pub terms: Vec<(F, RatFn<F>)>,
}

impl<F: ExactField + Positive> Sos<F> {
    /// Its value; a weight `≤ 0` is `CertificateInvalid[sos]`.
    pub fn value(&self, ctx: &F::Ctx) -> KResult<RatFn<F>> {
        let mut tot = RatFn::from_int(ctx, 0)?;
        for (c, s) in &self.terms {
            if !c.positive() {
                return cert_err(CertDetail::Sos, "non-positive SOS weight");
            }
            tot = tot.add(&RatFn::poly(Poly::constant(c.clone()))?.mul(&s.mul(s)?)?)?;
        }
        Ok(tot)
    }
}

/// An SOS certificate for `f ≥ 0` (on `{g_j ≥ 0}`):
/// `m·f ≡ Σ c_i s_i² + Σ_j g_j·σ_j`.
pub struct SosCert<F: ExactField> {
    /// The multiplier `m` (`1` if none).
    pub multiplier: RatFn<F>,
    /// The SOS form of `m`, required unless `m` is a positive constant.
    pub multiplier_sos: Option<Sos<F>>,
    /// The squares.
    pub squares: Sos<F>,
    /// Constraints `(g_j, σ_j)`.
    pub constraints: Vec<(RatFn<F>, Sos<F>)>,
    /// The declared `nonzero` hypotheses the certificate depends on (spec §4.1
    /// `uses_hypotheses`). Required (non-empty) when the multiplier has no positive
    /// constant term; each entry must be one of the claim's `nonzero` hypotheses.
    pub uses_hypotheses: Vec<RatFn<F>>,
}

/// Does `cert` certify `m ≥ c > 0` unconditionally via an explicit positive constant
/// square in `multiplier_sos` (or `m` itself being a positive constant when `multiplier_sos`
/// is `None`)? Checking only the expanded constant coefficient of `m` is unsound because
/// `(x - 1)² = x² - 2x + 1` has constant term `+1` yet vanishes at `x = 1`.
fn has_explicit_positive_constant<F: ExactField + Positive>(cert: &SosCert<F>) -> bool {
    match &cert.multiplier_sos {
        Some(ms) => ms.terms.iter().any(|(c, s)| {
            c.positive() && s.as_poly().and_then(Poly::as_constant).is_some_and(|k| !k.is_zero())
        }),
        None => cert.multiplier.as_poly().and_then(Poly::as_constant).is_some_and(|c| c.positive()),
    }
}

/// `sos`: check `cert` proves `target ≥ 0` under `declared_nonzero` and `declared_nonneg`.
/// Weights / multiplier / undeclared constraint / undeclared pole problems are
/// `CertificateInvalid[sos]`; a false certificate identity is `CertificateInvalid[ident]`.
///
/// * Every entry of `cert.uses_hypotheses` must appear in `declared_nonzero`, and
///   when the multiplier has no explicit positive constant square, `uses_hypotheses`
///   must derive `m ≠ 0` (and justify `m`'s denominator).
/// * Every constraint `g` in `cert.constraints` must appear in `declared_nonneg`.
/// * Every rational denominator in `target`, `multiplier`, `multiplier_sos`,
///   `squares`, and `constraints` must be derivable nonzero from `declared_nonzero`.
pub fn sos_check<F: ExactField + Positive + fmt::Display>(
    target: &RatFn<F>,
    cert: &SosCert<F>,
    declared_nonzero: &[RatFn<F>],
    declared_nonneg: &[RatFn<F>],
) -> KResult<()> {
    let ctx = target.ctx();
    let m = &cert.multiplier;
    let declared_nz_polys: Vec<Poly<F>> = declared_nonzero.iter().map(|h| h.num().clone()).collect();
    let check_den = |rf: &RatFn<F>, hyps: &[Poly<F>], what: &str| -> KResult<()> {
        if rf.den().as_constant().is_some_and(|c| !c.is_zero()) {
            return Ok(());
        }
        if nz_derive(rf.den(), NzDomain::Q, hyps, &[]).is_err() {
            return cert_err(CertDetail::Sos, format!("{what} has undeclared rational denominator {}", rf.den()));
        }
        Ok(())
    };
    for u in &cert.uses_hypotheses {
        let mut found = false;
        for h in declared_nonzero {
            if h.eq_exact(u)? {
                found = true;
                break;
            }
        }
        if !found {
            return cert_err(CertDetail::Sos, format!("uses_hypotheses entry {u} is not a declared nonzero hypothesis"));
        }
    }
    check_den(target, &declared_nz_polys, "target")?;
    check_den(m, &declared_nz_polys, "multiplier")?;
    match &cert.multiplier_sos {
        Some(ms) => {
            for (_, s) in &ms.terms {
                check_den(s, &declared_nz_polys, "multiplier_sos term")?;
            }
            if !m.eq_exact(&ms.value(&ctx)?)? {
                return cert_err(CertDetail::Sos, "multiplier is not the stated SOS");
            }
        }
        None => match m.as_poly().and_then(Poly::as_constant) {
            Some(c) if c.positive() => {}
            _ => return cert_err(CertDetail::Sos, "multiplier positivity not certified"),
        },
    }
    if !has_explicit_positive_constant(cert) {
        if cert.uses_hypotheses.is_empty() {
            return cert_err(CertDetail::Sos, "multiplier has no explicit positive constant square: uses_hypotheses is required");
        }
        let used_polys: Vec<Poly<F>> = cert.uses_hypotheses.iter().map(|u| u.num().clone()).collect();
        check_den(m, &used_polys, "multiplier")?;
        let m_derived = nz_derive(m.num(), NzDomain::Q, &used_polys, &[]).is_ok();
        let sq_derived = cert.multiplier_sos.as_ref().is_some_and(|ms| {
            ms.terms
                .iter()
                .any(|(c, s)| c.positive() && check_den(s, &used_polys, "multiplier_sos").is_ok() && nz_derive(s.num(), NzDomain::Q, &used_polys, &[]).is_ok())
        });
        if !m_derived && !sq_derived {
            return cert_err(CertDetail::Sos, "uses_hypotheses does not derive multiplier ≠ 0");
        }
    }
    if m.is_zero() {
        return cert_err(CertDetail::Sos, "multiplier identically zero");
    }
    for (_, s) in &cert.squares.terms {
        check_den(s, &declared_nz_polys, "square term")?;
    }
    let mut rhs = cert.squares.value(&ctx)?;
    for (g, s) in &cert.constraints {
        let mut found = false;
        for h in declared_nonneg {
            if h.eq_exact(g)? {
                found = true;
                break;
            }
        }
        if !found {
            return cert_err(CertDetail::Sos, format!("constraint {g} is not a declared non-negative assumption"));
        }
        check_den(g, &declared_nz_polys, "constraint")?;
        for (_, sq_t) in &s.terms {
            check_den(sq_t, &declared_nz_polys, "constraint square term")?;
        }
        rhs = rhs.add(&g.mul(&s.value(&ctx)?)?)?;
    }
    let r = residue(&m.mul(target)?, &rhs)?;
    if !r.is_zero_poly() {
        return cert_err(CertDetail::Ident, format!("certificate identity fails: residue {r}"));
    }
    Ok(())
}

/// Result counts of a grid check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GridCounts {
    /// Points where every claim was checked.
    pub checked: u128,
    /// Points skipped by a `skip_if_zero` guard.
    pub skipped: u128,
}

/// What a grid point yields: skipped (null) or the claims' `≥ 0` verdicts.
pub enum GridPoint {
    /// A `skip_if_zero` guard was zero.
    Skip,
    /// Every claim's value is `≥ 0` (`true`), or some claim is negative (`false`).
    Checked(bool),
}

/// `grid`: enumerate the integer box `∏[lo_i, hi_i]` (last coordinate fastest),
/// evaluate `f` at each point, and compare the counts with `expect`.
/// A negative point or a count mismatch is `CertificateInvalid[grid]`; an empty
/// range (`lo > hi`) is an empty box. A counterexample error carries the first
/// failing point (`KernelError::counterexample`).
pub fn grid_check(
    ranges: &[(i128, i128)],
    expect: GridCounts,
    mut f: impl FnMut(&[i128]) -> KResult<GridPoint>,
) -> KResult<GridCounts> {
    let mut got = GridCounts { checked: 0, skipped: 0 };
    let bump = |x: u128| x.checked_add(1).ok_or_else(|| KernelError::new(ErrorCode::Overflow, "grid count"));
    if ranges.iter().all(|(lo, hi)| lo <= hi) {
        let mut pt: Vec<i128> = ranges.iter().map(|r| r.0).collect();
        'outer: loop {
            match f(&pt)? {
                GridPoint::Skip => got.skipped = bump(got.skipped)?,
                GridPoint::Checked(true) => got.checked = bump(got.checked)?,
                GridPoint::Checked(false) => {
                    // The first failing point in declared range order is reported.
                    return Err(KernelError::new(ErrorCode::CertificateInvalid(CertDetail::Grid), format!("grid counterexample at {pt:?}"))
                        .with_point(pt));
                }
            }
            let mut i = ranges.len();
            loop {
                let Some(j) = i.checked_sub(1) else { break 'outer };
                i = j;
                match (pt.get_mut(i), ranges.get(i)) {
                    (Some(x), Some(&(lo, hi))) => {
                        if *x < hi {
                            *x = x.saturating_add(1); // x < hi
                            break;
                        }
                        *x = lo;
                    }
                    _ => break 'outer,
                }
            }
        }
    }
    if got != expect {
        return cert_err(
            CertDetail::Grid,
            format!("grid counts checked={}, skipped={} differ from the declared {expect:?}", got.checked, got.skipped),
        );
    }
    Ok(got)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::arithmetic_side_effects)]
mod tests {
    use super::*;
    use crate::library::rat::Rat;

    type P = RatFn<Rat>;
    fn v(i: usize) -> P {
        RatFn::poly(Poly::var(&(), i).unwrap()).unwrap()
    }
    fn k(n: i128) -> P {
        P::from_int(&(), n).unwrap()
    }
    fn sq(p: &P) -> P {
        p.mul(p).unwrap()
    }

    #[test]
    fn polynomial_identities() {
        let (x, y) = (v(0), v(1));
        // (x+y)^2 = x^2 + 2xy + y^2
        let l = sq(&x.add(&y).unwrap());
        let r = sq(&x).add(&k(2).mul(&x).unwrap().mul(&y).unwrap()).unwrap().add(&sq(&y)).unwrap();
        identity(&l, &r).unwrap();
        // blue² = red² + green²
        let b = sq(&x).add(&sq(&y)).unwrap();
        let rd = sq(&x).sub(&sq(&y)).unwrap();
        let g = k(2).mul(&x).unwrap().mul(&y).unwrap();
        identity(&sq(&b), &sq(&rd).add(&sq(&g)).unwrap()).unwrap();
        // x/y + 1 = (x+y)/y, via cross-multiplication
        let q = x.div(&NonZero::new(y.clone()).unwrap()).unwrap();
        identity(&q.add(&k(1)).unwrap(), &x.add(&y).unwrap().div(&NonZero::new(y.clone()).unwrap()).unwrap()).unwrap();
        assert_eq!(identity(&sq(&x), &sq(&y)).unwrap_err().code, ErrorCode::IdentityFails);
        // exact division and its failure
        let xy = x.mul(&y).unwrap();
        assert!(xy.num().exact_div(x.num()).unwrap().unwrap().eq_poly(y.num()).unwrap());
        assert!(x.num().exact_div(y.num()).unwrap().is_none());
    }

    fn qb(a: &P, b: &P) -> P {
        sq(a).add(&sq(b)).unwrap()
    }

    fn declared() -> Vec<P> {
        vec![qb(&v(0), &v(1)), qb(&v(2), &v(3))]
    }

    fn blue_spread_cert(weight: i128, wrong: bool) -> (P, SosCert<Rat>) {
        // m·s = (u1v2 − u2v1)², m = (u1v1)²+(u1v2)²+(u2v1)²+(u2v2)²
        let (u1, u2, v1, v2) = (v(0), v(1), v(2), v(3));
        let m_parts = [u1.mul(&v1).unwrap(), u1.mul(&v2).unwrap(), u2.mul(&v1).unwrap(), u2.mul(&v2).unwrap()];
        let m = m_parts.iter().fold(k(0), |a, p| a.add(&sq(p)).unwrap());
        let dot = u1.mul(&v1).unwrap().add(&u2.mul(&v2).unwrap()).unwrap();
        let s = k(1).sub(&sq(&dot).div(&NonZero::new(m.clone()).unwrap()).unwrap()).unwrap();
        let cross = if wrong { u1.mul(&v2).unwrap().add(&u2.mul(&v1).unwrap()).unwrap() } else { u1.mul(&v2).unwrap().sub(&u2.mul(&v1).unwrap()).unwrap() };
        let one = Rat::ONE;
        let cert = SosCert {
            multiplier: m,
            multiplier_sos: Some(Sos { terms: m_parts.iter().map(|p| (one, p.clone())).collect() }),
            squares: Sos { terms: vec![(Rat::from_int(weight), cross)] },
            constraints: vec![],
            uses_hypotheses: vec![qb(&u1, &u2), qb(&v1, &v2)],
        };
        (s, cert)
    }

    #[test]
    fn sos_accepts_blue_spread() {
        let (s, cert) = blue_spread_cert(1, false);
        sos_check(&s, &cert, &declared(), &[]).unwrap();
    }

    #[test]
    fn sos_tag_on_bad_weight_or_multiplier() {
        let sos = ErrorCode::CertificateInvalid(CertDetail::Sos);
        let (s, cert) = blue_spread_cert(-1, false);
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.multiplier_sos = None; // non-constant multiplier with no SOS form
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.multiplier = cert.multiplier.add(&k(1)).unwrap(); // m ≠ stated SOS
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        assert_eq!(sos.to_string(), "CertificateInvalid[sos]");
    }

    #[test]
    fn sos_uses_hypotheses_rule() {
        let sos = ErrorCode::CertificateInvalid(CertDetail::Sos);
        // m = Q_b(u)·Q_b(v) has no constant term: uses_hypotheses is required ...
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.uses_hypotheses.clear();
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        // ... and every entry must be a declared nonzero hypothesis.
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.uses_hypotheses = vec![v(0)];
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        // A multiplier with a positive constant term needs none: x² + 1 ≥ 0 via m = 1.
        let x = v(0);
        let cert = SosCert {
            multiplier: k(1),
            multiplier_sos: None,
            squares: Sos { terms: vec![(Rat::ONE, x.clone()), (Rat::ONE, k(1))] },
            constraints: vec![],
            uses_hypotheses: vec![],
        };
        sos_check(&sq(&x).add(&k(1)).unwrap(), &cert, &[], &[]).unwrap();
    }

    #[test]
    fn nonzero_derivations_and_zero_divisors() {
        let p = |r: P| r.num().clone();
        let (x, y) = (v(0), v(1));
        let hx = p(sq(&x).add(&k(1)).unwrap()); // x²+1
        let hy = p(sq(&y).add(&k(1)).unwrap()); // y²+1
        let hyps = vec![hx.clone(), hy.clone()];
        // rule 2 (up to a constant) and rule 3 (product) over Q
        nz_derive(&hx.scale(&Rat::from_int(-3)).unwrap(), NzDomain::Q, &hyps, &[]).unwrap();
        nz_derive(&hx.mul(&hy).unwrap(), NzDomain::Q, &hyps, &[]).unwrap();
        assert_eq!(nz_derive(&p(x.clone()), NzDomain::Q, &hyps, &[]).unwrap_err().code, ErrorCode::DivisionByZero);
        // rule 6: h = x·y declared nonzero, certificate h = x · y multiplied out
        let h = p(x.mul(&y).unwrap());
        let cert = FactorCert { hyp: h.clone(), c: Rat::ONE, factors: vec![p(x.clone()), p(y.clone())] };
        nz_derive(&p(x.clone()), NzDomain::Z, std::slice::from_ref(&h), &[cert]).unwrap();
        let bad = FactorCert { hyp: h.clone(), c: Rat::ONE, factors: vec![p(x.clone()), p(x.clone())] };
        // with a constant: 2·x·y declared, certificate c = 2, factors [x, y]
        let h2 = h.scale(&Rat::from_int(2)).unwrap();
        let c2 = FactorCert { hyp: h2.clone(), c: Rat::from_int(2), factors: vec![p(x.clone()), p(y.clone())] };
        nz_derive(&p(y.clone()), NzDomain::Q, std::slice::from_ref(&h2), &[c2]).unwrap();
        assert_eq!(nz_derive(&p(x.clone()), NzDomain::Z, std::slice::from_ref(&h), &[bad]).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Witness));
        // In Z/6 (zero divisors: 2·3 = 0) neither the factor rule nor the product
        // rule licenses division, and zero-divisor multiples (2, 2·hx, 6) are refused.
        let cert6 = FactorCert { hyp: h.clone(), c: Rat::ONE, factors: vec![p(x.clone()), p(y.clone())] };
        assert_eq!(nz_derive(&p(x.clone()), NzDomain::ZMod(6), std::slice::from_ref(&h), &[cert6]).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(nz_derive(&hx.mul(&hy).unwrap(), NzDomain::ZMod(6), &hyps, &[]).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(nz_derive(&Poly::constant(Rat::from_int(2)), NzDomain::ZMod(6), &[], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(nz_derive(&Poly::constant(Rat::from_int(6)), NzDomain::ZMod(6), &[], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(nz_derive(&hx.scale(&Rat::from_int(2)).unwrap(), NzDomain::ZMod(6), &hyps, &[]).unwrap_err().code, ErrorCode::DivisionByZero);
        nz_derive(&hx, NzDomain::ZMod(6), &hyps, &[]).unwrap(); // unit multiple (1) still applies
        nz_derive(&hx.scale(&Rat::from_int(5)).unwrap(), NzDomain::ZMod(6), &hyps, &[]).unwrap(); // 5 is a unit mod 6
        // rule 6 with a computed factorization (no certificate): x | x·y, multiplied out
        nz_derive(&p(x.clone()), NzDomain::Q, std::slice::from_ref(&h), &[]).unwrap();
        assert_eq!(nz_derive(&p(x.clone()), NzDomain::ZMod(6), std::slice::from_ref(&h), &[]).unwrap_err().code, ErrorCode::DivisionByZero);
        assert!(NzDomain::Fp(7).integral() && !NzDomain::ZMod(6).integral() && !NzDomain::Fp(6).integral());
    }

    #[test]
    fn ident_tag_on_false_certificate_identity() {
        let (s, cert) = blue_spread_cert(1, true);
        let e = sos_check(&s, &cert, &declared(), &[]).unwrap_err();
        assert_eq!(e.code, ErrorCode::CertificateInvalid(CertDetail::Ident));
        assert_eq!(e.code.to_string(), "CertificateInvalid[ident]");
    }

    #[test]
    fn grid_counts_and_grid_tag() {
        // IN-04-style: 0 ≤ s_b(u,v) ≤ 1 for u, v ∈ [-1,1]², skipping null vectors.
        let f = |p: &[i128]| -> KResult<GridPoint> {
            let (a, b, c, d) = (p[0], p[1], p[2], p[3]);
            let (qu, qv) = (a * a + b * b, c * c + d * d);
            if qu == 0 || qv == 0 {
                return Ok(GridPoint::Skip);
            }
            let cross = a * d - b * c;
            let s = Rat::ratio(cross * cross, qu * qv)?;
            Ok(GridPoint::Checked(s >= Rat::ZERO && s <= Rat::ONE))
        };
        let box4 = [(-1, 1); 4];
        let got = grid_check(&box4, GridCounts { checked: 64, skipped: 17 }, f).unwrap();
        assert_eq!(got.checked + got.skipped, 81);
        let grid = ErrorCode::CertificateInvalid(CertDetail::Grid);
        assert_eq!(grid_check(&box4, GridCounts { checked: 63, skipped: 18 }, f).unwrap_err().code, grid);
        // First failing point, in declared range order (last coordinate fastest).
        let neg = |p: &[i128]| Ok(GridPoint::Checked(p[0] + p[1] >= 0));
        let e = grid_check(&[(-2, 2), (0, 3)], GridCounts { checked: 20, skipped: 0 }, neg).unwrap_err();
        assert_eq!(e.code, grid);
        assert_eq!(e.counterexample, Some(vec![-2, 0]));
        assert_eq!(grid.to_string(), "CertificateInvalid[grid]");
    }

    #[test]
    fn nz_derive_rejects_zero_hypothesis() {
        let x = Poly::<Rat>::var(&(), 0).unwrap();
        let z = Poly::<Rat>::zero(&());
        assert_eq!(nz_derive(&x, NzDomain::Q, &[z], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
    }

    #[test]
    fn sos_rejects_vanishing_multiplier_and_unrelated_hypotheses() {
        let x = RatFn::poly(Poly::<Rat>::var(&(), 0).unwrap()).unwrap();
        let a = RatFn::poly(Poly::<Rat>::var(&(), 1).unwrap()).unwrap();
        let one = RatFn::from_int(&(), 1).unwrap();
        let xm1 = x.sub(&one).unwrap();
        let m = xm1.mul(&xm1).unwrap(); // (x - 1)^2 = x^2 - 2x + 1 (constant term +1, but vanishes at x = 1)
        let target = one.div(&NonZero::new(m.clone()).unwrap()).unwrap();

        let cert_uncond = SosCert {
            multiplier: m.clone(),
            multiplier_sos: Some(Sos { terms: vec![(Rat::from_int(1), xm1.clone())] }),
            squares: Sos { terms: vec![(Rat::from_int(1), one.clone())] },
            constraints: vec![],
            uses_hypotheses: vec![],
        };
        assert_eq!(sos_check(&target, &cert_uncond, &[], &[]).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Sos));

        let cert_unrel = SosCert {
            multiplier: m.clone(),
            multiplier_sos: Some(Sos { terms: vec![(Rat::from_int(1), xm1.clone())] }),
            squares: Sos { terms: vec![(Rat::from_int(1), one.clone())] },
            constraints: vec![],
            uses_hypotheses: vec![a.clone()],
        };
        assert_eq!(sos_check(&target, &cert_unrel, &[a], &[]).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Sos));

        let cert_ok = SosCert {
            multiplier: m,
            multiplier_sos: Some(Sos { terms: vec![(Rat::from_int(1), xm1.clone())] }),
            squares: Sos { terms: vec![(Rat::from_int(1), one)] },
            constraints: vec![],
            uses_hypotheses: vec![xm1.clone()],
        };
        assert!(sos_check(&target, &cert_ok, &[xm1], &[]).is_ok());
    }
}
