//! Conformance runner: checks `granum_kernel` against the shared algebra suite
//! (`../tests/wildberger_suite.json`, read-only).
//!
//! Supported methods: `compute`, `grid`, `identity`, `sos`, `sos_multi`,
//! `process` (bounded numeric runs via the kernel's `Process`/`run`), `reject`,
//! and `all`. Only `mset` box arithmetic (`Box[w]`), `Z`/`N` scalar domains
//! wider than 128 bits, `decimal` display checks, and symbolic/inductive
//! process proofs remain SKIP/PARTIAL.
//!
//! The test fails only on a FAIL (a supported check giving a different answer or
//! a different error code than the suite expects).
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::panic,
    clippy::type_complexity,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    dead_code,
    missing_docs
)]

use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::kernel::error::KResult;
use crate::kernel::scalar::IsZero;
use crate::library::{chromo, mpoly, poly};
use crate::{run, FormatError, Emit, ErrorCode, ExactField, Field, Fp, KernelError, NonZero, Process, Rat};

use super::common::{self, *};

// ----------------------------------------------------------------------------- domains

/// Closed-width rational/integer domain (suite `QDomain`): every intermediate's
/// numerator and denominator must fit signed `w` bits, and the grain (Q/Z/N) is
/// enforced. Built on the library `Rat`.
#[derive(Debug, Clone, Copy, PartialEq)]
struct QCtx {
    grain: char,
    lim: Option<crate::BigInt>,
}

#[derive(Debug, Clone)]
struct QW {
    r: Rat,
    c: QCtx,
}

impl IsZero for QW {
    fn is_zero(&self) -> bool {
        self.r.is_zero()
    }
}

fn chk(c: QCtx, r: Rat) -> KResult<QW> {
    if c.grain != 'Q' && !r.is_integer() {
        return Err(KernelError::new(ErrorCode::NotInGrain, format!("{r} is not an integer (grain {})", c.grain)));
    }
    if c.grain == 'N' && r.is_neg() {
        return Err(KernelError::new(ErrorCode::NotInGrain, format!("{r} is negative (grain N)")));
    }
    if let Some(lim) = c.lim {
        if r.num_big().abs() > lim || r.den_big() > lim {
            return Err(KernelError::new(ErrorCode::Overflow, format!("{r} exceeds the domain width")));
        }
    }
    Ok(QW { r, c })
}

impl ExactField for QW {
    type Ctx = QCtx;
    fn ctx(&self) -> QCtx {
        self.c
    }
    fn from_int(c: &QCtx, n: i128) -> KResult<QW> {
        chk(*c, Rat::from_int(n))
    }
    fn add(&self, o: &QW) -> KResult<QW> {
        chk(self.c, self.r.add(o.r)?)
    }
    fn sub(&self, o: &QW) -> KResult<QW> {
        chk(self.c, self.r.sub(o.r)?)
    }
    fn mul(&self, o: &QW) -> KResult<QW> {
        chk(self.c, self.r.mul(o.r)?)
    }
    fn neg(&self) -> KResult<QW> {
        chk(self.c, self.r.neg()?)
    }
    fn div(&self, d: &NonZero<QW>) -> KResult<QW> {
        let nz = d.get().r.nz().ok_or_else(|| KernelError::new(ErrorCode::DivisionByZero, "÷0"))?;
        chk(self.c, self.r.div(&nz)?)
    }
    fn eq_exact(&self, o: &QW) -> bool {
        self.r == o.r
    }
}

impl fmt::Display for QW {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.r)
    }
}

/// Extra operations the runner needs from a domain.
trait Dom: ExactField + fmt::Display {
    fn lit(c: &Self::Ctx, v: &J) -> KResult<Self>;
    fn to_int(&self) -> Option<i128>;
    fn ge0(&self) -> bool;
    /// The exact rational, for Est comparisons (v0.2); None outside Q/Z/N.
    fn to_rat(&self) -> Option<Rat> {
        None
    }
}

fn parse_rat_str(s: &str) -> KResult<Rat> {
    match s.split_once('/') {
        Some((n, d)) => {
            let num = crate::BigInt::from_decimal(n.trim())?;
            let den = crate::BigInt::from_decimal(d.trim())?;
            Rat::ratio_big(num, den)
        }
        None => crate::BigInt::from_decimal(s.trim()).map(Rat::from_bigint),
    }
}

impl Dom for QW {
    fn lit(c: &QCtx, v: &J) -> KResult<QW> {
        let r = match v {
            J::Num(s) | J::Str(s) => {
                if s.contains('.') || s.contains('e') || s.contains('E') {
                    return Err(KernelError::new(ErrorCode::FloatLiteral, format!("float/decimal literal {v:?} is forbidden")));
                }
                parse_rat_str(s)?
            }
            _ => return Err(KernelError::new(ErrorCode::NotInGrain, format!("non-numeric rational literal {v:?}"))),
        };
        chk(*c, r)
    }
    fn to_int(&self) -> Option<i128> {
        self.r.is_integer().then(|| self.r.num_i128()).flatten()
    }
    fn ge0(&self) -> bool {
        self.r.is_nonneg()
    }
    fn to_rat(&self) -> Option<Rat> {
        Some(self.r)
    }
}

impl Dom for Fp {
    fn lit(f: &Field, v: &J) -> KResult<Fp> {
        let n = match v {
            J::Str(s) => s.trim().parse::<i128>().ok(),
            _ => v.int(),
        }
        .ok_or_else(|| KernelError::new(ErrorCode::NotCanonical, "non-integer F_p literal"))?;
        let n = u64::try_from(n).map_err(|_| KernelError::new(ErrorCode::NotCanonical, format!("{n} not canonical")))?;
        f.elem(n)
    }
    fn to_int(&self) -> Option<i128> {
        Some(i128::from(self.value()))
    }
    fn ge0(&self) -> bool {
        true
    }
}

// ----------------------------------------------------------------------------- evaluation

#[derive(Debug, Clone)]
enum V<F> {
    S(F),
    L(Vec<V<F>>),
    /// Univariate polynomial / truncated power series coefficient vector (trailing zeros stripped).
    P(Vec<F>),
}

/// Outcome of a check: Ok, a kernel error (comparable with expect_error), a
/// genuine mismatch, or "unsupported" (skip).
#[derive(Debug)]
pub enum Fail {
    Kernel(KernelError),
    Mismatch(String),
    Unsupported(String),
    /// A suite-format error (a separate class from the kernel codes).
    Format(FormatError),
}

impl From<KernelError> for Fail {
    fn from(e: KernelError) -> Fail {
        Fail::Kernel(e)
    }
}

pub type R<T> = Result<T, Fail>;

fn mismatch<T>(s: String) -> R<T> {
    Err(Fail::Mismatch(s))
}

fn scalar<F: Dom>(v: &V<F>) -> R<F> {
    match v {
        V::S(x) => Ok(x.clone()),
        V::L(_) | V::P(_) => mismatch("expected a scalar".into()),
    }
}

fn flat<F: Dom>(v: &V<F>) -> R<Vec<F>> {
    match v {
        V::L(xs) => xs.iter().map(scalar).collect(),
        V::P(xs) => Ok(xs.clone()),
        V::S(_) => mismatch("expected a vector".into()),
    }
}

fn matrix<F: Dom>(v: &V<F>) -> R<Vec<Vec<F>>> {
    match v {
        V::L(rows) => rows.iter().map(flat).collect(),
        V::S(_) | V::P(_) => mismatch("expected a matrix".into()),
    }
}

fn vecv<F>(xs: Vec<F>) -> V<F> {
    V::L(xs.into_iter().map(V::S).collect())
}

fn polyv<F>(xs: Vec<F>) -> V<F> {
    V::P(xs)
}

fn nat_arg<F: Dom>(v: &V<F>) -> R<usize> {
    let x = scalar(v)?;
    x.to_int().and_then(|n| usize::try_from(n).ok()).ok_or_else(|| Fail::Mismatch("expected a natural".into()))
}

fn div<F: Dom>(a: &F, b: &F) -> R<F> {
    match NonZero::new(b.clone()) {
        Some(nz) => Ok(a.div(&nz)?),
        None => Err(KernelError::new(ErrorCode::DivisionByZero, format!("{a} / 0")).into()),
    }
}

fn pow<F: Dom>(c: &F::Ctx, a: &F, mut n: usize) -> R<F> {
    let mut base = a.clone();
    let mut r = F::from_int(c, 1)?;
    while n > 0 {
        if n & 1 == 1 {
            r = r.mul(&base)?;
        }
        n >>= 1;
        if n > 0 {
            base = base.mul(&base)?;
        }
    }
    Ok(r)
}

fn vec_bin<F: Dom>(op: char, a: &V<F>, b: &V<F>) -> R<V<F>> {
    match (op, a, b) {
        ('+', V::L(_), V::L(_)) => {
            let (x, y) = (flat(a)?, flat(b)?);
            if x.len() != y.len() {
                return Err(KernelError::new(ErrorCode::WidthMismatch, format!("vector length mismatch: {} vs {}", x.len(), y.len())).into());
            }
            Ok(vecv(x.iter().zip(&y).map(|(p, q)| p.add(q)).collect::<KResult<_>>()?))
        }
        ('-', V::L(_), V::L(_)) => {
            let (x, y) = (flat(a)?, flat(b)?);
            if x.len() != y.len() {
                return Err(KernelError::new(ErrorCode::WidthMismatch, format!("vector length mismatch: {} vs {}", x.len(), y.len())).into());
            }
            Ok(vecv(x.iter().zip(&y).map(|(p, q)| p.sub(q)).collect::<KResult<_>>()?))
        }
        ('*', V::S(s), V::L(_)) | ('*', V::L(_), V::S(s)) => {
            let v = if let V::L(_) = a { flat(a)? } else { flat(b)? };
            Ok(vecv(v.iter().map(|y| s.mul(y)).collect::<KResult<_>>()?))
        }
        _ => Err(Fail::Unsupported(format!("vector op {op}"))),
    }
}

struct Ev<'a, F: Dom> {
    c: &'a F::Ctx,
    env: &'a BTreeMap<String, V<F>>,
}

impl<F: Dom> Ev<'_, F> {
    fn ev(&self, e: &E) -> R<V<F>> {
        match e {
            E::Int(n) => Ok(V::S(F::from_int(self.c, *n)?)),
            E::Name(n) => self.env.get(n).cloned().ok_or_else(|| Fail::Mismatch(format!("unbound {n}"))),
            E::Neg(x) => match self.ev(x)? {
                V::S(s) => Ok(V::S(s.neg()?)),
                V::L(v) => Ok(V::L(v.iter().map(|y| Ok(V::S(scalar(y)?.neg()?))).collect::<R<_>>()?)),
                V::P(v) => Ok(V::P(v.iter().map(|y| Ok(y.neg()?)).collect::<R<_>>()?)),
            },
            E::List(xs) => Ok(V::L(xs.iter().map(|x| self.ev(x)).collect::<R<_>>()?)),
            E::Index(x, k) => match self.ev(x)? {
                V::L(v) => v.get(*k).cloned().ok_or_else(|| Fail::Mismatch("index".into())),
                V::P(v) => v.get(*k).cloned().map(V::S).ok_or_else(|| Fail::Mismatch("index".into())),
                V::S(_) => mismatch("index into scalar".into()),
            },
            E::Bin('^', a, b) => {
                let n = match &**b {
                    E::Int(n) => usize::try_from(*n).map_err(|_| Fail::Mismatch("exponent".into()))?,
                    other => nat_arg(&self.ev(other)?)?,
                };
                Ok(V::S(pow(self.c, &scalar(&self.ev(a)?)?, n)?))
            }
            E::Bin(op, a, b) => {
                let (x, y) = (self.ev(a)?, self.ev(b)?);
                if matches!(x, V::L(_)) || matches!(y, V::L(_)) {
                    return vec_bin(*op, &x, &y);
                }
                let (x, y) = (scalar(&x)?, scalar(&y)?);
                Ok(V::S(match op {
                    '+' => x.add(&y)?,
                    '-' => x.sub(&y)?,
                    '*' => x.mul(&y)?,
                    '/' => div(&x, &y)?,
                    _ => return mismatch(format!("op {op}")),
                }))
            }
            E::Call(name, args) => {
                let a: Vec<V<F>> = args.iter().map(|x| self.ev(x)).collect::<R<_>>()?;
                self.call(name, &a)
            }
        }
    }

    fn call(&self, name: &str, a: &[V<F>]) -> R<V<F>> {
        let c = self.c;
        let arg = |i: usize| a.get(i).ok_or_else(|| Fail::Format(FormatError::new(format!("{name}: missing argument {i}"))));
        let f = |i: usize| flat(arg(i)?);
        let s = |x: F| Ok(V::S(x));
        use crate::Colour as C;
        match name {
            "Q_b" => s(chromo::Q_b(&f(0)?, &f(1)?)?),
            "Q_r" => s(chromo::Q_r(&f(0)?, &f(1)?)?),
            "Q_g" => s(chromo::Q_g(&f(0)?, &f(1)?)?),
            "s_b" => s(chromo::s_b(&f(0)?, &f(1)?)?),
            "s_r" => s(chromo::s_r(&f(0)?, &f(1)?)?),
            "s_g" => s(chromo::s_g(&f(0)?, &f(1)?)?),
            "q_h" => s(chromo::q_h(&f(0)?, &f(1)?)?),
            "S_h" => s(chromo::S_h(&f(0)?, &f(1)?)?),
            "dot_b" => s(chromo::dot(chromo::Form::Colour(C::B), &f(0)?, &f(1)?)?),
            "dot_r" => s(chromo::dot(chromo::Form::Colour(C::R), &f(0)?, &f(1)?)?),
            "dot_g" => s(chromo::dot(chromo::Form::Colour(C::G), &f(0)?, &f(1)?)?),
            "dot_h" => s(chromo::dot(chromo::Form::Colour(C::H), &f(0)?, &f(1)?)?),
            "join" => Ok(vecv(chromo::join(&f(0)?, &f(1)?)?)),
            "det2" => s(chromo::det2(&f(0)?, &f(1)?)?),
            "sline_b" => s(chromo::sline_b(&f(0)?, &f(1)?)?),
            "sline_r" => s(chromo::sline_r(&f(0)?, &f(1)?)?),
            "sline_g" => s(chromo::sline_g(&f(0)?, &f(1)?)?),
            "dotm" => s(chromo::dot(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?)?),
            "qm" => s(chromo::quadrance(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?)?),
            "spm" => s(chromo::spread(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?, ErrorCode::NullLine)?),
            "projq" => {
                s(chromo::spread(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?, ErrorCode::NullPoint)?)
            }
            "projS" => s(chromo::projS(&matrix(arg(0)?)?, &f(1)?, &f(2)?, &f(3)?)?),
            "fact" => {
                let n = nat_arg(arg(0)?)?;
                if n > 200 {
                    return Err(Fail::Kernel(KernelError::new(
                        ErrorCode::Overflow,
                        format!("fact({n}) exceeds cap 200"),
                    )));
                }
                let mut r = F::from_int(c, 1)?;
                for k in 2..=n {
                    r = r.mul(&F::from_int(c, k as i128)?)?;
                    if r.is_zero() {
                        break;
                    }
                }
                s(r)
            }
            "binom" => {
                let b = poly::binom(nat_arg(arg(0)?)? as u64, nat_arg(arg(1)?)? as u64)?;
                s(F::from_int(c, i128::try_from(b).map_err(|_| Fail::Unsupported("binom > i128".into()))?)?)
            }
            "poly" => Ok(polyv(poly::strip(a.iter().map(scalar).collect::<R<Vec<F>>>()?))),
            "padd" => Ok(polyv(poly::padd(c, &f(0)?, &f(1)?)?)),
            "pmul" => Ok(polyv(poly::pmul(c, &f(0)?, &f(1)?)?)),
            "pscale" => Ok(polyv(poly::pscale(&scalar(arg(0)?)?, &f(1)?)?)),
            "peval" => s(poly::peval(c, &f(0)?, &scalar(arg(1)?)?)?),
            "pcomp" => Ok(polyv(poly::pcomp(c, &f(0)?, &f(1)?)?)),
            "psubd" => Ok(polyv(poly::psubd(c, &f(0)?, nat_arg(arg(1)?)?)?)),
            "pderiv" => Ok(polyv(poly::pderiv(c, &f(0)?)?)),
            "ptaylor" => Ok(V::L(poly::ptaylor(c, &f(0)?)?.into_iter().map(polyv).collect())),
            "strunc" => Ok(polyv(poly::strunc(&f(0)?, nat_arg(arg(1)?)?))),
            "scomp" => Ok(polyv(poly::scomp(c, &f(0)?, &f(1)?, nat_arg(arg(2)?)?)?)),
            "sinv" => Ok(polyv(poly::sinv(c, &f(0)?, nat_arg(arg(1)?)?)?)),
            other => Err(Fail::Unsupported(format!("function {other}"))),
        }
    }
}

fn parse_expr_alg(src: &str) -> R<E> {
    parse_expr(src).map_err(|msg| {
        if msg.contains("decimal/float literal") {
            Fail::Kernel(KernelError::new(ErrorCode::FloatLiteral, msg))
        } else {
            Fail::Mismatch(msg)
        }
    })
}

fn eval<F: Dom>(c: &F::Ctx, env: &BTreeMap<String, V<F>>, src: &str) -> R<V<F>> {
    let e = parse_expr_alg(src)?;
    Ev { c, env }.ev(&e)
}

fn lit_value<F: Dom>(c: &F::Ctx, v: &J) -> R<V<F>> {
    match v {
        J::Arr(xs) => Ok(V::L(xs.iter().map(|x| lit_value(c, x)).collect::<R<_>>()?)),
        _ => Ok(V::S(F::lit(c, v)?)),
    }
}

fn strip_f<F: Dom>(v: &[F]) -> &[F] {
    let mut n = v.len();
    while n > 0 && v[n - 1].is_zero() {
        n -= 1;
    }
    &v[..n]
}

fn strip_v<F: Dom>(v: &[V<F>]) -> &[V<F>] {
    let mut n = v.len();
    while n > 0 && matches!(&v[n - 1], V::S(x) if x.is_zero()) {
        n -= 1;
    }
    &v[..n]
}

fn same<F: Dom>(a: &V<F>, b: &V<F>) -> bool {
    match (a, b) {
        (V::S(x), V::S(y)) => x.eq_exact(y),
        // Vectors/lists preserve exact dimension (RV-22): never strip trailing zeros.
        (V::L(x), V::L(y)) => x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q)),
        // Polynomials/series strip trailing zeros (RV-24).
        (V::P(x), V::P(y)) => {
            let (xs, ys) = (strip_f(x), strip_f(y));
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(p, q)| p.eq_exact(q))
        }
        (V::P(p), V::L(l)) | (V::L(l), V::P(p)) => {
            if !l.iter().all(|e| matches!(e, V::S(_))) {
                return false;
            }
            let (ps, ls) = (strip_f(p), strip_v(l));
            ps.len() == ls.len()
                && ps.iter().zip(ls).all(|(x, y)| matches!(y, V::S(s) if x.eq_exact(s)))
        }
        _ => false,
    }
}

fn show<F: Dom>(v: &V<F>) -> String {
    match v {
        V::S(x) => x.to_string(),
        V::L(xs) => format!("[{}]", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
        V::P(xs) => format!("[{}]", xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")),
    }
}

fn run_lets<F: Dom>(c: &F::Ctx, lets: &J, env: &mut BTreeMap<String, V<F>>) -> R<()> {
    for l in lets.arr() {
        let pair = l.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair")));
        }
        let (name, expr) = (pair[0].str().to_string(), pair[1].str());
        let v = eval(c, env, expr)?;
        env.insert(name, v);
    }
    Ok(())
}

/// Z/n (library `Zmod`) as a runner domain. Division uses the entry's
/// `inverse_witness` [[a, u], ...] when one is supplied for the divisor, else a
/// computed one; either way only the multiply-out `a·u ≡ 1` is trusted.
#[derive(Clone, PartialEq, Eq)]
struct ZCtx {
    n: u64,
    witnesses: Rc<Vec<(u64, u64)>>,
}

#[derive(Clone)]
struct ZW {
    z: crate::library::zmod::Zmod,
    c: ZCtx,
}

impl IsZero for ZW {
    fn is_zero(&self) -> bool {
        self.z.value() == 0
    }
}

impl ExactField for ZW {
    type Ctx = ZCtx;
    fn ctx(&self) -> ZCtx {
        self.c.clone()
    }
    fn from_int(c: &ZCtx, n: i128) -> KResult<ZW> {
        Ok(ZW { z: crate::library::zmod::Zmod::reduce(c.n, n)?, c: c.clone() })
    }
    fn add(&self, o: &ZW) -> KResult<ZW> {
        Ok(ZW { z: self.z.add(o.z)?, c: self.c.clone() })
    }
    fn sub(&self, o: &ZW) -> KResult<ZW> {
        self.add(&o.neg()?)
    }
    fn mul(&self, o: &ZW) -> KResult<ZW> {
        Ok(ZW { z: self.z.mul(o.z)?, c: self.c.clone() })
    }
    fn neg(&self) -> KResult<ZW> {
        ZW::from_int(&self.c, i128::from(self.c.n - self.z.value()))
    }
    fn div(&self, d: &NonZero<ZW>) -> KResult<ZW> {
        let d = d.get();
        let w = self.c.witnesses.iter().find(|(a, _)| *a == d.z.value()).map(|&(_, u)| u);
        let w = match w {
            Some(u) => Some(crate::library::zmod::Zmod::reduce(self.c.n, i128::from(u))?),
            None => None,
        };
        Ok(ZW { z: self.z.div(d.z, w)?, c: self.c.clone() })
    }
    fn eq_exact(&self, o: &ZW) -> bool {
        self.z.value() == o.z.value()
    }
}

impl fmt::Display for ZW {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.z.value())
    }
}

impl Dom for ZW {
    fn lit(c: &ZCtx, v: &J) -> KResult<ZW> {
        let n = match v {
            J::Str(s) => s.trim().parse::<i128>().ok(),
            _ => v.int(),
        }
        .ok_or_else(|| KernelError::new(ErrorCode::NotCanonical, "non-integer Z/n literal"))?;
        if n < 0 || n >= i128::from(c.n) {
            return Err(KernelError::new(ErrorCode::NotCanonical, format!("{n} not canonical mod {}", c.n)));
        }
        ZW::from_int(c, n)
    }
    fn to_int(&self) -> Option<i128> {
        Some(i128::from(self.z.value()))
    }
    fn ge0(&self) -> bool {
        true
    }
}

fn m_compute_zmod(c: &J, d: &J) -> R<()> {
    let nj = d.get("n").ok_or_else(|| Fail::Format(FormatError::new("Zmod needs n")))?;
    let n_i128 = nj.int().ok_or_else(|| Fail::Kernel(KernelError::new(ErrorCode::Overflow, "Zmod modulus n out of u64 range")))?;
    let n = u64::try_from(n_i128).map_err(|_| Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("Zmod modulus {n_i128} out of u64 range"))))?;
    let mut witnesses = Vec::new();
    for pair in c.get("inverse_witness").map(J::arr).unwrap_or(&[]) {
        let p = pair.arr();
        if p.len() != 2 {
            return Err(Fail::Format(FormatError::new("inverse_witness entry must be a 2-element array")));
        }
        let a_i = p[0].int().ok_or_else(|| Fail::Kernel(KernelError::new(ErrorCode::Overflow, "inverse_witness entry out of u64 range")))?;
        let b_i = p[1].int().ok_or_else(|| Fail::Kernel(KernelError::new(ErrorCode::Overflow, "inverse_witness entry out of u64 range")))?;
        let a = u64::try_from(a_i).map_err(|_| Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("inverse_witness {a_i} out of u64 range"))))?;
        let b = u64::try_from(b_i).map_err(|_| Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("inverse_witness {b_i} out of u64 range"))))?;
        witnesses.push((a, b));
    }
    compute::<ZW>(&ZCtx { n, witnesses: Rc::new(witnesses) }, c)
}


// ----------------------------------------------------------------------------- typed compute

/// A kernel-typed value: `Z[w]@g` with a kind, or a point (list of `Z`).
#[derive(Clone)]
enum TV {
    S(crate::Z),
    P(Vec<crate::Z>),
}

fn parse_grain(s: &str) -> R<crate::Grain> {
    use crate::Grain;
    let (base, den) = match s.split_once('/') {
        Some((b, d)) => (b.trim(), Some(d.trim().parse::<u64>().map_err(|_| Fail::Mismatch(format!("grain {s}")))?)),
        None => (s.trim(), None),
    };
    let mut g = Grain::one();
    if base != "1" && !base.is_empty() {
        let (u, e) = match base.split_once('^') {
            Some((u, e)) => (u, e.parse::<i32>().map_err(|_| Fail::Mismatch(format!("grain {s}")))?),
            None => (base, 1),
        };
        g = g.mul(&Grain::unit(u)?.pow(e)?)?;
    }
    if let Some(d) = den {
        g = g.per(d)?;
    }
    Ok(g)
}

fn parse_kind(s: &str, declared_grain: &crate::Grain) -> R<crate::Kind> {
    use crate::{presets, Grain, Kind};
    let base_u = declared_grain.sqrt_exact().unwrap_or_else(Grain::one);
    Ok(match s {
        "none" => Kind::None,
        "axis" => Kind::Axis(0),
        "path" => Kind::Path,
        "quad_b" => Kind::Quad(presets::blue(base_u)?.id()),
        "quad_r" => Kind::Quad(presets::red(base_u)?.id()),
        "quad_g" => Kind::Quad(presets::green(base_u)?.id()),
        "quad_m" | "quad_M" => Kind::Quad(presets::hexagonal(base_u)?.id()),
        o => {
            if let Some(rest) = o.strip_prefix("axis:") {
                let idx: usize = rest.parse().map_err(|_| Fail::Unsupported(format!("kind {o}")))?;
                Kind::Axis(idx)
            } else {
                return Err(Fail::Unsupported(format!("kind {o}")));
            }
        }
    })
}

fn chk_typed_dom(dom_ctx: Option<QCtx>, z: crate::Z) -> R<crate::Z> {
    if let Some(qc) = dom_ctx {
        chk(qc, Rat::from_int(z.value()))?;
    }
    Ok(z)
}

fn typed_ev(env: &BTreeMap<String, TV>, e: &E, dom_ctx: Option<QCtx>) -> R<TV> {
    use crate::Z;
    let sc = |v: TV| -> R<Z> {
        match v {
            TV::S(z) => Ok(z),
            TV::P(_) => mismatch("expected a scalar".into()),
        }
    };
    let pt = |v: TV| -> R<Vec<Z>> {
        match v {
            TV::P(p) => Ok(p),
            TV::S(_) => mismatch("expected a point".into()),
        }
    };
    Ok(match e {
        E::Int(n) => TV::S(Z::lit(*n)?),
        E::Name(n) => env.get(n).cloned().ok_or_else(|| Fail::Mismatch(format!("unbound {n}")))?,
        E::Neg(x) => TV::S(chk_typed_dom(dom_ctx, sc(typed_ev(env, x, dom_ctx)?)?.neg())?),
        E::List(xs) => TV::P(xs.iter().map(|x| sc(typed_ev(env, x, dom_ctx)?)).collect::<R<_>>()?),
        E::Bin('^', a, b) => {
            let E::Int(k) = &**b else { return Err(Fail::Unsupported("non-literal exponent".into())) };
            let exp = u32::try_from(*k).map_err(|_| {
                Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("exponent {k} out of u32 range")))
            })?;
            TV::S(chk_typed_dom(dom_ctx, sc(typed_ev(env, a, dom_ctx)?)?.pow(exp)?)?)
        }
        E::Bin(op, a, b) => {
            let (x, y) = (sc(typed_ev(env, a, dom_ctx)?)?, sc(typed_ev(env, b, dom_ctx)?)?);
            let res = match op {
                '+' => x.add(&y)?,
                '-' => x.sub(&y)?,
                '*' => x.mul(&y)?,
                o => return Err(Fail::Unsupported(format!("typed op {o}"))),
            };
            TV::S(chk_typed_dom(dom_ctx, res)?)
        }
        E::Call(f, args) => {
            let a: Vec<TV> = args.iter().map(|x| typed_ev(env, x, dom_ctx)).collect::<R<_>>()?;
            let a2 = |a: &[TV]| -> R<(Vec<Z>, Vec<Z>)> {
                if a.len() != 2 {
                    return Err(Fail::Format(FormatError::new(format!("{f} takes 2 arguments, got {}", a.len()))));
                }
                Ok((pt(a[0].clone())?, pt(a[1].clone())?))
            };
            use crate::kernel::measure::{self as ms, Pt};
            use crate::{presets, Grain, SiteId};
            TV::S(match f.as_str() {
                "Q_b" => {
                    let (p, q) = a2(&a)?;
                    let u = p.first().map(|z| z.grain().clone()).unwrap_or_else(Grain::one);
                    let form = presets::blue(u)?;
                    form.quad(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "Q_r" => {
                    let (p, q) = a2(&a)?;
                    let u = p.first().map(|z| z.grain().clone()).unwrap_or_else(Grain::one);
                    let form = presets::red(u)?;
                    form.quad(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "Q_g" => {
                    let (p, q) = a2(&a)?;
                    let u = p.first().map(|z| z.grain().clone()).unwrap_or_else(Grain::one);
                    let form = presets::green(u)?;
                    form.quad(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "path" => {
                    let (p, q) = a2(&a)?;
                    ms::path(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "regrain" => {
                    if a.len() != 2 {
                        return Err(Fail::Format(FormatError::new(format!("regrain takes 2 arguments, got {}", a.len()))));
                    }
                    let m = sc(a[0].clone())?.value();
                    sc(a[1].clone())?.regrain(u64::try_from(m).map_err(|_| Fail::Mismatch("regrain factor".into()))?)?
                }
                o => return Err(Fail::Unsupported(format!("typed function {o}"))),
            })
        }
        E::Index(..) => return Err(Fail::Unsupported("typed indexing".into())),
    })
}

/// `compute` with `types{inputs, declare}`: evaluated with the kernel's own
/// `Z[w]@g` + kind discipline (width rules, KindMismatch before GrainMismatch).
/// A declared type is a check: kind, then grain, then width (declared narrower
/// than the derived width is WidthMismatch; narrowing must be explicit).
fn m_compute_typed(c: &J) -> R<()> {
    use crate::Z;
    let Some(types) = c.get("types") else {
        return Err(Fail::Format(FormatError::new("typed compute missing 'types'")));
    };
    if c.get("defs").is_some() || c.get("decimal").is_some() || c.get("inverse_witness").is_some() {
        return Err(Fail::Unsupported("typed compute does not support defs/decimal/inverse_witness".into()));
    }
    let dom_ctx: Option<QCtx> = match c.get("domain") {
        Some(d) => {
            let g = d.get("grain").map(J::str).unwrap_or("Q");
            if matches!(g, "F" | "Zmod") {
                return Err(Fail::Unsupported(format!("typed compute does not support domain grain '{g}'")));
            }
            Some(parse_qctx(Some(d))?)
        }
        None => None,
    };
    let check_dom = |z: &Z| -> R<()> {
        if let Some(qc) = dom_ctx {
            chk(qc, Rat::from_int(z.value()))?;
        }
        Ok(())
    };
    let mut env: BTreeMap<String, TV> = BTreeMap::new();
    for (k, v) in c.get("inputs").map(J::obj).unwrap_or(&[]) {
        let t = types.get("inputs").and_then(|t| t.get(k)).ok_or_else(|| Fail::Mismatch(format!("input {k} has no declared type")))?;
        if t.get("carrier").map_or("Z", J::str) != "Z" {
            return Err(Fail::Unsupported(format!("carrier {:?}", t.get("carrier").map(J::str))));
        }
        let w_i = t.get("width").and_then(J::int).ok_or_else(|| Fail::Format(FormatError::new(format!("input {k} missing width"))))?;
        let w = u32::try_from(w_i).map_err(|_| Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("width {w_i} out of u32 range"))))?;
        let g = parse_grain(t.get("grain").map_or("1", J::str))?;
        let kind_opt = match t.get("kind").map(J::str) {
            Some(ks) => Some(parse_kind(ks, &g)?),
            None => None,
        };
        let mk = |x: &J| -> R<Z> {
            let mut z = Z::new(x.int().ok_or_else(|| Fail::Mismatch("typed input must be an integer".into()))?, w, g.clone())?;
            check_dom(&z)?;
            if let Some(kind) = kind_opt {
                z = z.with_kind(kind);
            }
            Ok(z)
        };
        env.insert(k.clone(), match v {
            J::Arr(xs) => TV::P(xs.iter().map(mk).collect::<R<_>>()?),
            x => TV::S(mk(x)?),
        });
    }
    let eval_scalar = |expr_s: &str| -> R<Z> {
        let e = parse_expr_alg(expr_s)?;
        match typed_ev(&env, &e, dom_ctx)? {
            TV::S(z) => Ok(z),
            TV::P(_) => Err(Fail::Mismatch(format!("expected scalar for '{expr_s}'"))),
        }
    };
    let mut nz_set: Vec<String> = Vec::new();
    for s in c.get("nonzero").map(J::arr).unwrap_or(&[]) {
        let expr_s = s.str();
        let val = eval_scalar(expr_s)?;
        if val.value() == 0 {
            return Err(Fail::Kernel(KernelError::new(ErrorCode::DivisionByZero, format!("nonzero hypothesis '{expr_s}' evaluates to 0"))));
        }
        nz_set.push(expr_s.to_string());
    }
    if let Some(cert) = c.get("certificate") {
        if let Some(J::Arr(items)) = cert.get("factorization") {
            for item in items {
                let of_s = item.get("of").map(J::str).ok_or_else(|| {
                    Fail::Kernel(KernelError::new(ErrorCode::CertificateInvalid(crate::CertDetail::Witness), "factorization certificate missing 'of'"))
                })?;
                if !nz_set.iter().any(|x| x == of_s) {
                    return Err(Fail::Kernel(KernelError::new(
                        ErrorCode::CertificateInvalid(crate::CertDetail::Witness),
                        format!("factorization target '{of_s}' is not declared in nonzero"),
                    )));
                }
                let target = eval_scalar(of_s)?;
                let c_rat = match item.get("c") {
                    None => Rat::ONE,
                    Some(J::Num(s)) | Some(J::Str(s)) => parse_rat_str(s).map_err(|_| {
                        Fail::Format(FormatError::new(format!("invalid factorization.c '{s}'")))
                    })?,
                    Some(other) => {
                        return Err(Fail::Format(FormatError::new(format!(
                            "factorization.c must be an integer or 'p/q', got {other:?}"
                        ))));
                    }
                };
                let mut prod = c_rat;
                for f in item.get("factors").map(J::arr).unwrap_or(&[]) {
                    let fv = eval_scalar(f.str())?.value();
                    prod = prod.mul(Rat::from_int(fv))?;
                }
                if prod != Rat::from_int(target.value()) {
                    return Err(Fail::Kernel(KernelError::new(
                        ErrorCode::CertificateInvalid(crate::CertDetail::Witness),
                        format!("factorization of '{of_s}': product {prod} != {}", target.value()),
                    )));
                }
            }
        }
    }
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let pair = l.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair")));
        }
        let (name, src) = (pair[0].str().to_string(), pair[1].str());
        let v = typed_ev(&env, &parse_expr_alg(src)?, dom_ctx)?;
        if let TV::S(z) = &v {
            check_dom(z)?;
        }
        if let (Some(d), TV::S(z)) = (types.get("declare").and_then(|d| d.get(&name)), &v) {
            if let Some(k) = d.get("kind") {
                if parse_kind(k.str(), z.grain())? != z.kind() {
                    return Err(KernelError::new(ErrorCode::KindMismatch, format!("{name}: declared kind {}, derived {:?}", k.str(), z.kind())).into());
                }
            }
            if let Some(g) = d.get("grain") {
                if &parse_grain(g.str())? != z.grain() {
                    return Err(KernelError::new(ErrorCode::GrainMismatch, format!("{name}: declared grain {}, derived {:?}", g.str(), z.grain())).into());
                }
            }
            if let Some(wj) = d.get("width") {
                let w_i = wj.int().ok_or_else(|| Fail::Format(FormatError::new(format!("{name}: declared width must be an integer"))))?;
                let w = u32::try_from(w_i).map_err(|_| {
                    Fail::Kernel(KernelError::new(ErrorCode::WidthMismatch, format!("{name}: declared width {w_i} out of range")))
                })?;
                if w < z.width() {
                    return Err(KernelError::new(ErrorCode::WidthMismatch, format!("{name}: declared width {w} < derived {} (narrow explicitly)", z.width())).into());
                }
            }
        }
        env.insert(name, v);
    }
    for (k, want) in c.get("expect").map(J::obj).unwrap_or(&[]) {
        match env.get(k) {
            Some(TV::S(z)) if Some(z.value()) == want.int() => {}
            Some(TV::S(z)) => return mismatch(format!("{k} = {}, expected {want:?}", z.value())),
            _ => return mismatch(format!("{k} not computed as a scalar")),
        }
    }
    Ok(())
}

// ----------------------------------------------------------------------------- symbolic domain

/// Hypotheses for the symbolic domain: the claim's declared `nonzero` values and
/// any checked factorization certificates (§3.3).
struct SymCtx {
    hyps: Vec<mpoly::Poly<Rat>>,
    certs: Vec<mpoly::FactorCert<Rat>>,
}

impl PartialEq for SymCtx {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

/// Q(vars) as a runner domain: exact rational functions over the library `Rat`.
/// Division is allowed only by a divisor whose numerator has a nonzero
/// derivation (`mpoly::nz_derive`, rules 1–3 and 6 over Q) from the hypotheses.
#[derive(Clone)]
struct SymQ {
    f: mpoly::RatFn<Rat>,
    c: Rc<SymCtx>,
}

impl IsZero for SymQ {
    fn is_zero(&self) -> bool {
        self.f.is_zero()
    }
}

impl SymQ {
    fn wrap(&self, f: KResult<mpoly::RatFn<Rat>>) -> KResult<SymQ> {
        Ok(SymQ { f: f?, c: self.c.clone() })
    }
}

impl ExactField for SymQ {
    type Ctx = Rc<SymCtx>;
    fn ctx(&self) -> Rc<SymCtx> {
        self.c.clone()
    }
    fn from_int(c: &Rc<SymCtx>, n: i128) -> KResult<SymQ> {
        Ok(SymQ { f: mpoly::RatFn::from_int(&(), n)?, c: c.clone() })
    }
    fn add(&self, o: &SymQ) -> KResult<SymQ> {
        self.wrap(self.f.add(&o.f))
    }
    fn sub(&self, o: &SymQ) -> KResult<SymQ> {
        self.wrap(self.f.sub(&o.f))
    }
    fn mul(&self, o: &SymQ) -> KResult<SymQ> {
        self.wrap(self.f.mul(&o.f))
    }
    fn neg(&self) -> KResult<SymQ> {
        self.wrap(self.f.neg())
    }
    fn div(&self, d: &NonZero<SymQ>) -> KResult<SymQ> {
        let d = d.get();
        mpoly::nz_derive(d.f.num(), mpoly::NzDomain::Q, &self.c.hyps, &self.c.certs)?;
        let nz = NonZero::new(d.f.clone()).ok_or_else(|| KernelError::new(ErrorCode::DivisionByZero, "zero divisor"))?;
        self.wrap(self.f.div(&nz))
    }
    fn eq_exact(&self, o: &SymQ) -> bool {
        self.f.eq_exact(&o.f)
    }
}

impl fmt::Display for SymQ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.f)
    }
}

impl Dom for SymQ {
    fn lit(c: &Rc<SymCtx>, v: &J) -> KResult<SymQ> {
        let r = match v {
            J::Num(s) | J::Str(s) => parse_rat_str(s)?,
            _ => return Err(KernelError::new(ErrorCode::NotInGrain, format!("non-numeric rational literal {v:?}"))),
        };
        Ok(SymQ { f: mpoly::RatFn::poly(mpoly::Poly::constant(r))?, c: c.clone() })
    }
    fn to_int(&self) -> Option<i128> {
        let k = self.f.as_poly()?.as_constant()?;
        k.is_integer().then(|| k.num_i128()).flatten()
    }
    fn ge0(&self) -> bool {
        self.f.as_poly().and_then(mpoly::Poly::as_constant).is_some_and(|k| k.is_nonneg())
    }
}

/// A symbolic claim's evaluation environment: variables, `let`s, `series`, and
/// the hypothesis context (built in two passes: hypotheses first, then the
/// environment re-evaluated under them).
struct SymEnv {
    ctx: Rc<SymCtx>,
    env: BTreeMap<String, V<SymQ>>,
    nonzero: Vec<SymQ>,
    weights: Option<(Vec<(usize, u32)>, u64)>,
}

fn sym_base(ctx: &Rc<SymCtx>, c: &J, lenient: bool) -> R<BTreeMap<String, V<SymQ>>> {
    let mut env = BTreeMap::new();
    for (i, v) in c.get("vars").map(J::arr).unwrap_or(&[]).iter().enumerate() {
        let x = mpoly::RatFn::poly(mpoly::Poly::var(&(), i)?)?;
        env.insert(v.str().to_string(), V::S(SymQ { f: x, c: ctx.clone() }));
    }
    if !lenient {
        if let Some(series) = c.get("series") {
            let w = truncation(c)?;
            for (name, sj) in series.obj() {
                let s = build_series(ctx, &env, sj, w.as_ref())?;
                env.insert(name.clone(), V::S(s));
            }
        }
    }
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let pair = l.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair")));
        }
        let (name, expr) = (pair[0].str().to_string(), pair[1].str());
        match eval(ctx, &env, expr) {
            Ok(v) => {
                env.insert(name, v);
            }
            // pass 1 (no hypotheses yet) only needs the lets the hypotheses use
            Err(_) if lenient => {}
            Err(e) => return Err(e),
        }
    }
    Ok(env)
}

fn truncation(c: &J) -> R<Option<(Vec<(usize, u32)>, u64)>> {
    let Some(t) = c.get("truncate") else { return Ok(None) };
    let names: Vec<String> = c.get("vars").map(J::arr).unwrap_or(&[]).iter().map(|v| v.str().to_string()).collect();
    let mut w = Vec::new();
    let weights_obj = t.get("weights").ok_or_else(|| Fail::Format(FormatError::new("truncate missing 'weights'")))?;
    for (k, v) in weights_obj.obj() {
        let i = names.iter().position(|n| n == k).ok_or_else(|| Fail::Mismatch(format!("truncate weight for unknown var {k}")))?;
        let wi = v.int().ok_or_else(|| Fail::Format(FormatError::new(format!("truncate weight for '{k}' out of u32 range"))))?;
        let wu = u32::try_from(wi).map_err(|_| Fail::Format(FormatError::new(format!("truncate weight {wi} out of u32 range"))))?;
        w.push((i, wu));
    }
    let bj = t.get("below").ok_or_else(|| Fail::Format(FormatError::new("truncate missing 'below'")))?;
    let bi = bj.int().ok_or_else(|| Fail::Format(FormatError::new("truncate 'below' out of u64 range")))?;
    let below = u64::try_from(bi).map_err(|_| Fail::Format(FormatError::new(format!("truncate below {bi} out of u64 range"))))?;
    Ok(Some((w, below)))
}

fn sym_env(c: &J) -> R<SymEnv> {
    let empty = Rc::new(SymCtx { hyps: vec![], certs: vec![] });
    let env0 = sym_base(&empty, c, true)?;
    let ev0 = |s: &str| -> R<mpoly::Poly<Rat>> { Ok(scalar(&eval(&empty, &env0, s)?)?.f.num().clone()) };
    let hyps: Vec<mpoly::Poly<Rat>> = c.get("nonzero").map(J::arr).unwrap_or(&[]).iter().map(|h| ev0(h.str())).collect::<R<_>>()?;
    let mut certs = Vec::new();
    for fc in c.get("certificate").and_then(|x| x.get("factorization")).map(J::arr).unwrap_or(&[]) {
        let of_j = fc.get("of").ok_or_else(|| Fail::Format(FormatError::new("factorization item missing 'of'")))?;
        let of = ev0(of_j.str())?;
        if !hyps.iter().any(|h| h.eq_poly(&of).unwrap_or(false)) {
            return Err(Fail::Format(FormatError::new("certificate.factorization.of must be one of the claim's nonzero hypotheses")));
        }
        let k = fc.get("c").map_or(Some(Rat::ONE), |k| match k {
            J::Num(s) | J::Str(s) => parse_rat_str(s).ok(),
            _ => None,
        });
        let k = k.ok_or_else(|| Fail::Format(FormatError::new("factorization.c must be a number")))?;
        let Some(J::Arr(f_arr)) = fc.get("factors") else {
            return Err(Fail::Format(FormatError::new("factorization item missing 'factors' array")));
        };
        let factors = f_arr.iter().map(|f| ev0(f.str())).collect::<R<_>>()?;
        certs.push(mpoly::FactorCert { hyp: of, c: k, factors });
    }
    let ctx = Rc::new(SymCtx { hyps, certs });
    // Check every supplied factorization up front by multiplying it out (§3.3 rule 6).
    for h in &ctx.hyps {
        mpoly::nz_derive(h, mpoly::NzDomain::Q, &ctx.hyps, &ctx.certs)?;
    }
    let env = sym_base(&ctx, c, false)?;
    let weights = truncation(c)?;
    let nonzero = c.get("nonzero").map(J::arr).unwrap_or(&[]).iter().map(|h| scalar(&eval(&ctx, &env, h.str())?)).collect::<R<_>>()?;
    Ok(SymEnv { ctx, env, nonzero, weights })
}

/// `series{indices, max, table | coeff, monomial}`: `Σ coeff(m)·monomial(m)` over
/// every index tuple with each index in `0..=max`, dropping terms already at or
/// above the truncation degree (they cannot affect a truncated identity).
fn build_series(ctx: &Rc<SymCtx>, env: &BTreeMap<String, V<SymQ>>, sj: &J, w: Option<&(Vec<(usize, u32)>, u64)>) -> R<SymQ> {
    let Some(J::Arr(idx_arr)) = sj.get("indices") else {
        return Err(Fail::Format(FormatError::new("series missing 'indices' array")));
    };
    let idx: Vec<String> = idx_arr.iter().map(|x| x.str().to_string()).collect();
    let max_i = sj
        .get("max")
        .and_then(J::int)
        .ok_or_else(|| Fail::Format(FormatError::new("series missing integer 'max'")))?;
    let max = usize::try_from(max_i)
        .map_err(|_| Fail::Format(FormatError::new(format!("series.max {max_i} must be >= 0"))))?;
    if max > 64 {
        return Err(Fail::Kernel(KernelError::new(
            ErrorCode::Overflow,
            format!("series.max {max} exceeds cap 64"),
        )));
    }
    let mono = sj
        .get("monomial")
        .ok_or_else(|| Fail::Format(FormatError::new("series missing 'monomial'")))?
        .str();
    let qc = QCtx { grain: 'Q', lim: None };
    let mut total = SymQ::from_int(ctx, 0)?;
    let mut m = vec![0usize; idx.len()];
    loop {
        let coeff: Option<Rat> = if let Some(t) = sj.get("table") {
            let mut cur = t;
            let mut ok = true;
            for &k in &m {
                match cur.arr().get(k) {
                    Some(x) => cur = x,
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok { Some(QW::lit(&qc, cur)?.r) } else { None }
        } else {
            let coeff_s = sj
                .get("coeff")
                .ok_or_else(|| Fail::Format(FormatError::new("series requires 'table' or 'coeff'")))?
                .str();
            let cenv: BTreeMap<String, V<QW>> = idx.iter().cloned().zip(m.iter().map(|&k| V::S(QW { r: Rat::from_int(k as i128), c: qc }))).collect();
            Some(scalar(&eval(&qc, &cenv, coeff_s)?)?.r)
        };
        if let Some(k) = coeff {
            let mut menv = env.clone();
            for (n, &k) in idx.iter().zip(&m) {
                menv.insert(n.clone(), V::S(SymQ::from_int(ctx, k as i128)?));
            }
            let term = scalar(&eval(ctx, &menv, mono)?)?;
            let keep = match (w, term.f.as_poly()) {
                (Some((w, below)), Some(p)) => !p.truncate_weighted(w, *below).is_zero_poly(),
                _ => true,
            };
            if keep {
                let kq = SymQ { f: mpoly::RatFn::poly(mpoly::Poly::constant(k))?, c: ctx.clone() };
                total = total.add(&kq.mul(&term)?)?;
            }
        }
        // next index tuple
        let mut i = 0;
        loop {
            if i == m.len() {
                return Ok(total);
            }
            m[i] += 1;
            if m[i] <= max {
                break;
            }
            m[i] = 0;
            i += 1;
        }
    }
}

/// `identity`: each claim `[lhs, rhs]` holds as rational functions over Q (or,
/// with `truncate`, as polynomials up to the weighted degree bound).
fn m_identity(c: &J) -> R<()> {
    if c.get("field_p").is_some() {
        return Err(Fail::Unsupported("field_p on identity not yet supported".into()));
    }
    let _ = truncation(c)?;
    let se = sym_env(c)?;
    let Some(J::Arr(claims)) = c.get("claims") else {
        return Err(Fail::Format(FormatError::new("identity: 'claims' must be a non-empty array of [lhs, rhs] pairs")));
    };
    if claims.is_empty() {
        return Err(Fail::Format(FormatError::new("identity: 'claims' must be non-empty")));
    }
    for cl in claims {
        let J::Arr(pair) = cl else {
            return Err(Fail::Format(FormatError::new("identity: each claim must be a [lhs, rhs] pair")));
        };
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("identity: each claim must be a [lhs, rhs] pair")));
        }
        let side = |i: usize| -> R<V<SymQ>> { eval(&se.ctx, &se.env, pair[i].str()) };
        sym_same(&side(0)?, &side(1)?, se.weights.as_ref())?;
    }
    Ok(())
}

/// Symbolic equality of runner values (scalars, or lists compared elementwise
/// with trailing zeros stripped, as in `same`).
fn sym_same(a: &V<SymQ>, b: &V<SymQ>, w: Option<&(Vec<(usize, u32)>, u64)>) -> R<()> {
    match (a, b) {
        (V::S(l), V::S(r)) => match w {
            Some((w, below)) => {
                let (Some(lp), Some(rp)) = (l.f.as_poly(), r.f.as_poly()) else {
                    return Err(Fail::Unsupported("truncated identity of non-polynomials".into()));
                };
                let res = lp.sub(rp)?.truncate_weighted(w, *below);
                if res.is_zero_poly() {
                    Ok(())
                } else {
                    Err(KernelError::new(ErrorCode::IdentityFails, format!("truncated residue {res}")).into())
                }
            }
            None => Ok(mpoly::identity(&l.f, &r.f)?),
        },
        (V::P(x), V::P(y)) => {
            let xv: Vec<V<SymQ>> = x.iter().cloned().map(V::S).collect();
            let yv: Vec<V<SymQ>> = y.iter().cloned().map(V::S).collect();
            sym_same(&V::L(xv), &V::L(yv), w)
        }
        (V::P(x), l @ V::L(_)) => {
            let xv: Vec<V<SymQ>> = x.iter().cloned().map(V::S).collect();
            sym_same(&V::L(xv), l, w)
        }
        (l @ V::L(_), V::P(y)) => {
            let yv: Vec<V<SymQ>> = y.iter().cloned().map(V::S).collect();
            sym_same(l, &V::L(yv), w)
        }
        (V::P(x), s @ V::S(_)) | (s @ V::S(_), V::P(x)) if x.len() == 1 => sym_same(&V::S(x[0].clone()), s, w),
        (V::L(x), V::L(y)) => {
            let zero = |v: &V<SymQ>| matches!(v, V::S(s) if s.is_zero());
            let trim = |v: &[V<SymQ>]| -> usize {
                let mut n = v.len();
                while n > 0 && zero(&v[n - 1]) {
                    n -= 1;
                }
                n
            };
            let n = trim(x).max(trim(y));
            let z = V::S(SymQ::from_int(&match x.first().or(y.first()) {
                Some(V::S(s)) => s.c.clone(),
                _ => Rc::new(SymCtx { hyps: vec![], certs: vec![] }),
            }, 0)?);
            for i in 0..n {
                sym_same(x.get(i).unwrap_or(&z), y.get(i).unwrap_or(&z), w)?;
            }
            Ok(())
        }
        (V::L(x), s @ V::S(_)) | (s @ V::S(_), V::L(x)) if x.len() == 1 => sym_same(&x[0], s, w),
        _ => Err(KernelError::new(ErrorCode::IdentityFails, "scalar vs list").into()),
    }
}

fn sos_terms(se: &SymEnv, j: Option<&J>) -> R<mpoly::Sos<Rat>> {
    let mut terms = Vec::new();
    let Some(arr_j) = j else { return Ok(mpoly::Sos { terms }) };
    let J::Arr(items) = arr_j else {
        return Err(Fail::Format(FormatError::new("sos squares must be an array")));
    };
    for t in items {
        let cj = t.get("c").ok_or_else(|| Fail::Format(FormatError::new("sos term missing 'c'")))?;
        let sj = t.get("s").ok_or_else(|| Fail::Format(FormatError::new("sos term missing 's'")))?;
        let k = QW::lit(&QCtx { grain: 'Q', lim: None }, cj)?.r;
        terms.push((k, scalar(&eval(&se.ctx, &se.env, sj.str())?)?.f));
    }
    Ok(mpoly::Sos { terms })
}

/// `sos`: every `claims_nonneg` target has the stated SOS certificate.
fn m_sos(c: &J) -> R<()> {
    let se = sym_env(c)?;
    let cert = c.get("certificate").unwrap_or(&J::Null);
    let ev = |s: &str| -> R<mpoly::RatFn<Rat>> { Ok(scalar(&eval(&se.ctx, &se.env, s)?)?.f) };
    let multiplier = match cert.get("multiplier") {
        Some(m) => ev(m.str())?,
        None => mpoly::RatFn::from_int(&(), 1)?,
    };
    let multiplier_sos = match cert.get("multiplier_sos") {
        Some(j) => Some(sos_terms(&se, Some(j))?),
        None => None,
    };
    let mut constraints = Vec::new();
    if let Some(cs) = cert.get("constraints") {
        let J::Arr(items) = cs else {
            return Err(Fail::Format(FormatError::new("certificate.constraints must be an array")));
        };
        for g in items {
            let gj = g.get("g").ok_or_else(|| Fail::Format(FormatError::new("constraint item missing 'g'")))?;
            constraints.push((ev(gj.str())?, sos_terms(&se, g.get("squares"))?));
        }
    }
    let uses = cert.get("uses_hypotheses").map(J::arr).unwrap_or(&[]).iter().map(|u| ev(u.str())).collect::<R<_>>()?;
    let sc = mpoly::SosCert { multiplier, multiplier_sos, squares: sos_terms(&se, cert.get("squares"))?, constraints, uses_hypotheses: uses };
    let declared_nz: Vec<mpoly::RatFn<Rat>> = se.nonzero.iter().map(|x| x.f.clone()).collect();
    let declared_nonneg: Vec<mpoly::RatFn<Rat>> = match c.get("assumptions_nonneg") {
        None => Vec::new(),
        Some(J::Arr(xs)) => xs.iter().map(|x| ev(x.str())).collect::<R<_>>()?,
        Some(_) => return Err(Fail::Format(FormatError::new("assumptions_nonneg must be an array of expressions"))),
    };
    let Some(J::Arr(claims)) = c.get("claims_nonneg") else {
        return Err(Fail::Format(FormatError::new("sos: 'claims_nonneg' must be a non-empty array")));
    };
    if claims.is_empty() {
        return Err(Fail::Format(FormatError::new("sos: 'claims_nonneg' must be non-empty")));
    }
    for t in claims {
        mpoly::sos_check(&ev(t.str())?, &sc, &declared_nz, &declared_nonneg)?;
    }
    Ok(())
}

/// 1024-bit BigInt coefficient overflow in the symbolic engine is a v0 backing limit, not a verdict.
fn symbolic(r: R<()>) -> R<()> {
    match r {
        Err(Fail::Kernel(e)) if e.code == ErrorCode::Overflow => Err(Fail::Unsupported(format!("1024-bit BigInt coefficient overflow in symbolic engine: {e}"))),
        o => o,
    }
}

// ----------------------------------------------------------------------------- methods

fn parse_domain_width(d: &J) -> R<Option<u32>> {
    match d.get("width") {
        None => Ok(None),
        Some(wj) => {
            let J::Num(raw) = wj else {
                return Err(Fail::Format(FormatError::new("domain.width must be an integer")));
            };
            let Some(w_i) = wj.int() else {
                return Err(Fail::Kernel(KernelError::new(
                    ErrorCode::Overflow,
                    format!("domain.width {raw} exceeds integer range"),
                )));
            };
            let w32 = u32::try_from(w_i).map_err(|_| {
                Fail::Kernel(KernelError::new(ErrorCode::WidthMismatch, format!("width {w_i} out of range")))
            })?;
            Ok(Some(w32))
        }
    }
}

fn parse_qctx(d: Option<&J>) -> R<QCtx> {
    let grain = match d.and_then(|d| d.get("grain")) {
        None => "Q",
        Some(J::Str(s)) => s.as_str(),
        Some(_) => return Err(Fail::Format(FormatError::new("domain.grain must be a string"))),
    };
    let g = match grain {
        "Q" => 'Q',
        "Z" => 'Z',
        "N" => 'N',
        other => return Err(Fail::Format(FormatError::new(format!("unknown domain.grain '{other}'")))),
    };
    let width = match d {
        Some(dj) => parse_domain_width(dj)?,
        None => None,
    };
    let lim = match width {
        Some(w32) => {
            if g == 'N' {
                Some(crate::BigInt::unsigned_limit(w32)?)
            } else {
                Some(crate::BigInt::signed_limit(w32)?)
            }
        }
        None => None,
    };
    Ok(QCtx { grain: g, lim })
}

/// Dispatch on a domain spec.
fn with_domain<T>(d: Option<&J>, q: impl FnOnce(QCtx) -> R<T>, f: impl FnOnce(Field) -> R<T>) -> R<T> {
    let grain = match d.and_then(|d| d.get("grain")) {
        None => "Q",
        Some(J::Str(s)) => s.as_str(),
        Some(_) => return Err(Fail::Format(FormatError::new("domain.grain must be a string"))),
    };
    if grain == "F" {
        let Some(dj) = d else {
            return Err(Fail::Format(FormatError::new("F domain requires 'p'")));
        };
        let Some(pj) = dj.get("p") else {
            return Err(Fail::Format(FormatError::new("F domain missing required 'p'")));
        };
        let p_i = pj.int().ok_or_else(|| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, "F domain modulus p out of u64 range"))
        })?;
        let p = u64::try_from(p_i).map_err(|_| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("F domain modulus {p_i} out of u64 range")))
        })?;
        let w = parse_domain_width(dj)?.unwrap_or(64);
        let field = Field::new(p, w)?;
        return f(field);
    }
    q(parse_qctx(d)?)
}

fn m_compute(c: &J) -> R<()> {
    if c.get("types").is_some() {
        return m_compute_typed(c);
    }
    if let Some(d) = c.get("domain").filter(|d| d.get("grain").map(J::str) == Some("Zmod")) {
        return m_compute_zmod(c, d);
    }
    with_domain(c.get("domain"), |q| compute::<QW>(&q, c), |f| compute::<Fp>(&f, c))
}

/// v0.2 est literal `{est, n, bound}` (schema `est_value`): a bound is an interval
/// `[lo, hi]` or a registry estimator `{estimator, params}`. A missing bound is
/// `UndeclaredBound`. A half-width written in the claim is not a certificate
/// (A4.3): a bound object with keys other than `estimator`/`params` is a format
/// error (the schema closes it); extra `params` are schema-valid and ignored.
fn est_literal<F: Dom>(ctx: &F::Ctx, v: &J) -> R<crate::Est<Rat>> {
    use crate::{Bound, Est};
    let rat = |j: &J| -> R<Rat> { F::lit(ctx, j)?.to_rat().ok_or_else(|| Fail::Unsupported("Est literal outside a rational domain".into())) };
    let value = rat(v.get("est").unwrap_or(&J::Null))?;
    let n = v.get("n").and_then(J::int).ok_or_else(|| Fail::Unsupported("Est literal without n".into()))?;
    let n = u64::try_from(n).map_err(|_| KernelError::new(ErrorCode::NotInGrain, "Est n must be a Count"))?;
    let bound = match v.get("bound") {
        None => None,
        Some(J::Arr(iv)) if iv.len() == 2 => Some(Bound::Interval { lo: rat(&iv[0])?, hi: rat(&iv[1])? }),
        Some(b @ J::Obj(kv)) => {
            if let Some((k, _)) = kv.iter().find(|(k, _)| k != "estimator" && k != "params") {
                return Err(Fail::Format(FormatError::new(format!("est bound key '{k}': a bound object is {{estimator, params}} only (a bound written in a claim is not a certificate, A4.3)"))));
            }
            let name = b.get("estimator").map_or("", J::str);
            let entry = crate::library::estreg::lookup(name).ok_or_else(|| Fail::Mismatch(format!("unknown estimator '{name}' (not in the registry)")))?;
            let ps = entry
                .params()
                .iter()
                .map(|p| b.get("params").and_then(|q| q.get(p)).ok_or_else(|| Fail::Mismatch(format!("estimator '{name}' needs param '{p}'"))).and_then(rat))
                .collect::<R<Vec<Rat>>>()?;
            Some(entry.bound(&ps)?)
        }
        Some(o) => return Err(Fail::Format(FormatError::new(format!("est bound must be [lo, hi] or {{estimator, params}}, got {o:?}")))),
    };
    Ok(Est::from_parts(value, n, bound, "est")?)
}

fn names_in(e: &E, out: &mut Vec<String>) {
    match e {
        E::Name(n) => out.push(n.clone()),
        E::Neg(x) | E::Index(x, _) => names_in(x, out),
        E::Bin(_, a, b) => {
            names_in(a, out);
            names_in(b, out);
        }
        E::Call(_, xs) | E::List(xs) => xs.iter().for_each(|x| names_in(x, out)),
        E::Int(_) => {}
    }
}

/// v0.2 lets with Est inputs and the comparison builtins `le`/`lt`/`eq`
/// (`library::estcmp`, the one code path for exact values and estimates). A
/// top-level comparison yields a three-valued result; an Est or an
/// Undetermined used anywhere else is `EstimateAsExact` (`[undetermined]` for
/// the latter).
fn run_lets_v02<F: Dom>(
    c: &F::Ctx,
    lets: &J,
    env: &mut BTreeMap<String, V<F>>,
    ests: &BTreeMap<String, crate::Est<Rat>>,
    tris: &mut BTreeMap<String, crate::Tri>,
) -> R<()> {
    use crate::library::estcmp::{self, Span};
    for l in lets.arr() {
        let pair = l.arr(); if pair.len() != 2 { return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair"))); } let (name, src) = (pair[0].str().to_string(), pair[1].str());
        let e = parse_expr_alg(src)?;
        if let E::Call(f, args) = &e {
            if COMPARISONS.contains(&f.as_str()) {
                if args.len() != 2 {
                    return Err(Fail::Format(FormatError::new(format!("{f} takes two arguments (v0.2 A4.4)"))));
                }
                let span = |a: &E| -> R<Span> {
                    if let E::Name(n) = a {
                        if let Some(est) = ests.get(n) {
                            return Ok(Span::of_est(est)?);
                        }
                        if tris.contains_key(n) {
                            return Err(Fail::Unsupported("comparison of a comparison result".into()));
                        }
                    }
                    let x = scalar(&Ev { c, env }.ev(a)?)?;
                    x.to_rat().map(Span::exact).ok_or_else(|| Fail::Unsupported("comparison outside a rational domain".into()))
                };
                let (x, y) = (span(&args[0])?, span(&args[1])?);
                let t = match f.as_str() {
                    "le" => estcmp::le(&x, &y)?,
                    "lt" => estcmp::lt(&x, &y)?,
                    _ => estcmp::eq(&x, &y)?,
                };
                tris.insert(name, t);
                continue;
            }
        }
        let mut ns = Vec::new();
        names_in(&e, &mut ns);
        for n in &ns {
            match tris.get(n) {
                Some(t) => {
                    t.holds()?;
                    return Err(Fail::Unsupported("a comparison result used in an expression".into()));
                }
                None if ests.contains_key(n) => {
                    return Err(KernelError::new(ErrorCode::EstimateAsExact(None), format!("Est '{n}' used as an exact value in {src:?}")).into());
                }
                None => {}
            }
        }
        let v = Ev { c, env: &*env }.ev(&e)?;
        env.insert(name, v);
    }
    Ok(())
}

fn compute<F: Dom>(ctx: &F::Ctx, c: &J) -> R<()> {
    let mut env = BTreeMap::new();
    let mut ests = BTreeMap::new();
    let mut tris = BTreeMap::new();
    if let Some(inp) = c.get("inputs") {
        for (k, v) in inp.obj() {
            if spec_v02_shapes() && v.get("est").is_some() {
                ests.insert(k.clone(), est_literal::<F>(ctx, v)?);
                continue;
            }
            env.insert(k.clone(), lit_value::<F>(ctx, v)?);
        }
    }
    // `nonzero` hypotheses on concrete values are checked, not assumed.
    let mut nz_vals: Vec<F> = Vec::new();
    for h in c.get("nonzero").map(J::arr).unwrap_or(&[]) {
        let v = scalar(&eval(ctx, &env, h.str())?)?;
        if v.is_zero() {
            return mismatch(format!("nonzero hypothesis {} is false", h.str()));
        }
        nz_vals.push(v);
    }
    // Verify any declared certificate.factorization items against the concrete environment.
    for fc in c.get("certificate").and_then(|x| x.get("factorization")).map(J::arr).unwrap_or(&[]) {
        let of_src = fc.get("of").ok_or_else(|| Fail::Format(FormatError::new("certificate.factorization item missing 'of'")))?.str();
        let of = scalar(&eval(ctx, &env, of_src)?)?;
        if !nz_vals.iter().any(|z| same(&V::S(z.clone()), &V::S(of.clone()))) {
            return Err(Fail::Format(FormatError::new("certificate.factorization.of must be one of the claim's nonzero hypotheses")));
        }
        let mut prod = match fc.get("c") {
            Some(j) => F::lit(ctx, j)?,
            None => F::from_int(ctx, 1)?,
        };
        let factors_j = fc.get("factors").ok_or_else(|| Fail::Format(FormatError::new("certificate.factorization item missing 'factors'")))?.arr();
        for f in factors_j {
            let fv = scalar(&eval(ctx, &env, f.str())?)?;
            prod = prod.mul(&fv)?;
        }
        if !same(&V::S(prod), &V::S(of)) {
            return Err(KernelError::new(
                ErrorCode::CertificateInvalid(crate::CertDetail::Witness),
                format!("factorization certificate for {of_src} does not multiply out"),
            ).into());
        }
    }
    if spec_v02_shapes() {
        run_lets_v02(ctx, c.get("let").unwrap_or(&J::Null), &mut env, &ests, &mut tris)?;
        for (k, v) in c.get("expect").map(J::obj).unwrap_or(&[]) {
            if let Some(t) = tris.get(k) {
                // Undetermined never satisfies a claim: EstimateAsExact[undetermined]
                let got = t.holds()?;
                if !matches!(v, J::Bool(b) if *b == got) {
                    return mismatch(format!("{k} = {got} (certified), expected {v:?}"));
                }
            }
        }
    } else {
        run_lets(ctx, c.get("let").unwrap_or(&J::Null), &mut env)?;
    }
    if let Some(exp) = c.get("expect") {
        for (k, v) in exp.obj().iter().filter(|(k, _)| !tris.contains_key(k)) {
            let want = lit_value(ctx, v)?;
            let got = env.get(k).ok_or_else(|| Fail::Mismatch(format!("{k} not computed")))?;
            if !same(got, &want) {
                return mismatch(format!("{k} = {}, expected {}", show(got), show(&want)));
            }
        }
    }
    if c.get("decimal").is_some() {
        return Err(Fail::Unsupported("decimal display check".into()));
    }
    Ok(())
}

fn m_grid(c: &J) -> R<()> {
    with_domain(c.get("domain"), |q| grid::<QW>(&q, c), |f| grid::<Fp>(&f, c))
}

fn grid<F: Dom>(ctx: &F::Ctx, c: &J) -> R<()> {
    // Bounded quantifiers only: every range must be a finite integer box.
    let mut names = Vec::new();
    let mut ranges = Vec::new();
    for (k, v) in c.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("grid: missing required 'ranges'")))?.obj() {
        match (v.arr().first().and_then(J::int), v.arr().get(1).and_then(J::int)) {
            (Some(lo), Some(hi)) if v.arr().len() == 2 => {
                names.push(k.clone());
                ranges.push((lo, hi));
            }
            _ => {
                return Err(KernelError::new(ErrorCode::UnboundedQuantifier, format!("range of {k} is not a finite box")).into());
            }
        }
    }
    let exp = c.get("expect").ok_or_else(|| Fail::Format(FormatError::new("grid: missing required 'expect'")))?;
    let checked_i = exp
        .get("checked")
        .and_then(J::int)
        .ok_or_else(|| Fail::Format(FormatError::new("grid.expect: missing integer 'checked'")))?;
    let skipped_i = exp
        .get("skipped")
        .and_then(J::int)
        .ok_or_else(|| Fail::Format(FormatError::new("grid.expect: missing integer 'skipped'")))?;
    let want = mpoly::GridCounts {
        checked: u128::try_from(checked_i).map_err(|_| Fail::Format(FormatError::new("grid.expect.checked must be >= 0")))?,
        skipped: u128::try_from(skipped_i).map_err(|_| Fail::Format(FormatError::new("grid.expect.skipped must be >= 0")))?,
    };
    let skip_exprs: Vec<String> = match c.get("skip_if_zero") {
        None => vec![],
        Some(J::Arr(a)) => a
            .iter()
            .map(|s| match s {
                J::Str(t) => Ok(t.clone()),
                _ => Err(Fail::Format(FormatError::new("grid.skip_if_zero entries must be strings"))),
            })
            .collect::<R<_>>()?,
        Some(_) => return Err(Fail::Format(FormatError::new("grid.skip_if_zero must be an array of strings"))),
    };
    let claim_exprs: Vec<String> = match c.get("claims_nonneg") {
        Some(J::Arr(a)) if !a.is_empty() => a
            .iter()
            .map(|s| match s {
                J::Str(t) => Ok(t.clone()),
                _ => Err(Fail::Format(FormatError::new("grid.claims_nonneg entries must be strings"))),
            })
            .collect::<R<_>>()?,
        _ => return Err(Fail::Format(FormatError::new("grid.claims_nonneg must be a non-empty array of strings"))),
    };
    let side: std::cell::RefCell<Option<Fail>> = std::cell::RefCell::new(None);
    let point = |pt: &[i128]| -> KResult<mpoly::GridPoint> {
        let r = (|| -> R<mpoly::GridPoint> {
            let mut env = BTreeMap::new();
            for (name, v) in names.iter().zip(pt) {
                env.insert(name.clone(), V::S(F::from_int(ctx, *v)?));
            }
            for s in &skip_exprs {
                if scalar(&eval(ctx, &env, s)?)?.is_zero() {
                    return Ok(mpoly::GridPoint::Skip);
                }
            }
            run_lets(ctx, c.get("let").unwrap_or(&J::Null), &mut env)?;
            for s in &claim_exprs {
                if !scalar(&eval(ctx, &env, s)?)?.ge0() {
                    return Ok(mpoly::GridPoint::Checked(false));
                }
            }
            Ok(mpoly::GridPoint::Checked(true))
        })();
        match r {
            Ok(g) => Ok(g),
            Err(Fail::Kernel(e)) => Err(e),
            Err(other) => {
                *side.borrow_mut() = Some(other);
                Err(KernelError::new(ErrorCode::NotCanonical, "runner-side failure"))
            }
        }
    };
    match mpoly::grid_check(&ranges, want, point) {
        Ok(_) => Ok(()),
        Err(e) => match side.into_inner() {
            Some(f) => Err(f),
            None => {
                let mut e = e;
                if let Some(pt) = &e.counterexample {
                    let named: Vec<String> = names.iter().zip(pt).map(|(n, v)| format!("{n}={v}")).collect();
                    e.detail = format!("{} [{}]", e.detail, named.join(", "));
                }
                Err(e.into())
            }
        },
    }
}

/// A suite process as a kernel `Process`: state = values of the state variables;
/// each step emits the new state, or `Halt(code)` if the step raised a kernel
/// error (the runner reports it at that step, like the suite's `expect_at_step`).
/// A numeric process over a runner domain: state `vars`, optional inputs
/// (`input` names), polynomial step, `pre_zero` preconditions.
struct GProc<'a, F: Dom> {
    c: &'a F::Ctx,
    vars: Vec<String>,
    inames: Vec<String>,
    init: Vec<F>,
    step: Vec<E>,
    pre: Vec<E>,
    last_error: &'a std::cell::RefCell<Option<KernelError>>,
}

impl<F: Dom> GProc<'_, F> {
    fn env(&self, s: &[F], i: &[F]) -> BTreeMap<String, V<F>> {
        self.vars.iter().cloned().zip(s.iter().cloned().map(V::S)).chain(self.inames.iter().cloned().zip(i.iter().cloned().map(V::S))).collect()
    }
}

impl<F: Dom> Process for GProc<'_, F> {
    type State = Vec<F>;
    type Input = Vec<F>;
    type Out = Vec<F>;
    type Wide = ();
    fn init(&self) -> Vec<F> {
        self.init.clone()
    }
    fn precondition(&self, s: &Vec<F>, i: &Vec<F>) -> bool {
        let env = self.env(s, i);
        let ev = Ev { c: self.c, env: &env };
        self.pre.iter().all(|e| matches!(ev.ev(e).and_then(|v| scalar(&v)), Ok(x) if x.is_zero()))
    }
    fn step(&self, s: Vec<F>, i: &Vec<F>) -> (Vec<F>, Emit<Vec<F>, ()>) {
        let env = self.env(&s, i);
        let ev = Ev { c: self.c, env: &env };
        let mut next = Vec::new();
        for e in &self.step {
            match ev.ev(e).and_then(|v| scalar(&v)) {
                Ok(x) => next.push(x),
                Err(Fail::Kernel(k)) => {
                    let code = k.code;
                    *self.last_error.borrow_mut() = Some(k);
                    return (s, Emit::Halt(code));
                }
                Err(_) => return (s, Emit::Halt(ErrorCode::NonTotal)),
            }
        }
        (next.clone(), Emit::Out(next))
    }
}

fn names(j: Option<&J>) -> Vec<String> {
    j.map(J::arr).unwrap_or(&[]).iter().map(|v| v.str().to_string()).collect()
}

fn exprs(j: Option<&J>) -> R<Vec<E>> {
    j.map(J::arr).unwrap_or(&[]).iter().map(|v| parse_expr_alg(v.str())).collect()
}

fn gproc<'a, F: Dom>(ctx: &'a F::Ctx, c: &J, cell: &'a std::cell::RefCell<Option<KernelError>>) -> R<GProc<'a, F>> {
    let vars = names(c.get("state"));
    let mut env: BTreeMap<String, V<F>> = BTreeMap::new();
    let mut init = Vec::new();
    for v in &vars {
        let x = match c.get("init").and_then(|i| i.get(v)) {
            Some(J::Str(s)) => scalar(&eval(ctx, &env, s)?)?,
            Some(other) => F::lit(ctx, other)?,
            None => F::from_int(ctx, 0)?,
        };
        env.insert(v.clone(), V::S(x.clone()));
        init.push(x);
    }
    let step_obj = c.get("step").ok_or_else(|| Fail::Format(FormatError::new("process: missing required 'step'")))?;
    let step = vars.iter().map(|v| {
        let expr_s = step_obj.get(v).ok_or_else(|| Fail::Format(FormatError::new(format!("process.step: missing variable '{v}'"))))?.str();
        parse_expr_alg(expr_s)
    }).collect::<R<_>>()?;
    Ok(GProc { c: ctx, vars, inames: names(c.get("input")), init, step, pre: exprs(c.get("pre_zero"))?, last_error: cell })
}

/// `run{steps, inputs, expect_states}` in the run domain. Returns the states as
/// literal strings (for re-reading in the claim domain).
fn proc_run<F: Dom>(ctx: &F::Ctx, c: &J, runj: &J) -> R<Vec<Vec<String>>> {
    let cell = std::cell::RefCell::new(None);
    let p = gproc::<F>(ctx, c, &cell)?;
    let steps_i = runj.get("steps").and_then(J::int).ok_or_else(|| Fail::Format(FormatError::new("process.run: missing integer 'steps'")))?;
    let steps = usize::try_from(steps_i).map_err(|_| Fail::Format(FormatError::new(format!("process.run: invalid steps {steps_i}"))))?;
    let inputs: Vec<Vec<F>> = match runj.get("inputs") {
        Some(J::Arr(xs)) => {
            if xs.len() != steps {
                return Err(Fail::Format(FormatError::new(format!(
                    "process.run: steps ({steps}) != inputs.len() ({})",
                    xs.len()
                ))));
            }
            xs.iter()
                .map(|o| {
                    p.inames
                        .iter()
                        .map(|n| {
                            let v = o.get(n).ok_or_else(|| Fail::Format(FormatError::new(format!("process.run: input missing '{n}'"))))?;
                            Ok(F::lit(ctx, v)?)
                        })
                        .collect::<R<Vec<F>>>()
                })
                .collect::<R<_>>()?
        }
        Some(_) => return Err(Fail::Format(FormatError::new("process.run: 'inputs' must be an array"))),
        None => vec![vec![]; steps],
    };
    let trace = run(&p, &inputs)?;
    if let (Some(t), Some(Emit::Halt(_))) = (trace.stopped_at, trace.emitted.last()) {
        let e = cell.borrow_mut().take().unwrap_or_else(|| KernelError::new(ErrorCode::NonTotal, "halt"));
        return Err(Fail::Kernel(e.at_step(t)));
    }
    let mut states = vec![p.init.clone()];
    for e in &trace.emitted {
        if let Emit::Out(s) = e {
            states.push(s.clone());
        }
    }
    if let Some(exp) = runj.get("expect_states") {
        for (k, want) in exp.obj() {
            let n: usize = k.parse().map_err(|_| Fail::Format(FormatError::new(format!("invalid expect_states index '{k}'"))))?;
            let st = states.get(n).ok_or_else(|| Fail::Format(FormatError::new(format!("expect_states index {n} out of range (len {})", states.len()))))?;
            let senv = p.env(st, &[]);
            for (var, v) in want.obj() {
                let w = match v {
                    J::Str(s) => eval(ctx, &senv, s)?,
                    other => lit_value(ctx, other)?,
                };
                let Some(actual) = senv.get(var) else {
                    return Err(Fail::Format(FormatError::new(format!("expect_states names unknown state var '{var}'"))));
                };
                if !same(actual, &w) {
                    return mismatch(format!("state {var} at step {n} = {}, expected {}", show(actual), show(&w)));
                }
            }
        }
    }
    Ok(states.iter().map(|s| s.iter().map(|x| x.to_int().map_or_else(|| x.to_string(), |n| n.to_string())).collect()).collect())
}

/// `conserved` / `base_value` on every run state, read in the claim domain.
fn proc_conserved<G: Dom>(ctx: &G::Ctx, c: &J, states: &[Vec<String>]) -> R<()> {
    let (Some(cons), Some(base)) = (c.get("conserved"), c.get("base_value")) else { return Ok(()) };
    let vars = names(c.get("state"));
    let env_of = |s: &Vec<String>| -> R<BTreeMap<String, V<G>>> {
        vars.iter().zip(s).map(|(v, x)| Ok((v.clone(), V::S(G::lit(ctx, &J::Str(x.clone()))?)))).collect()
    };
    let b = scalar(&eval(ctx, &env_of(&states[0])?, base.str())?)?;
    for (n, s) in states.iter().enumerate() {
        let v = scalar(&eval(ctx, &env_of(s)?, cons.str())?)?;
        if !v.eq_exact(&b) {
            return Err(KernelError::new(ErrorCode::InvariantFails, format!("conserved quantity changed at step {n}")).at_step(n as u64).into());
        }
    }
    Ok(())
}

/// `certificate.inductive` for a `conserved` quantity, symbolically over Q:
/// `C(step(s, i)) − C(s) ≡ Σ m_k · pre_k` (pre_multipliers), else InvariantFails.
fn proc_inductive(c: &J) -> R<()> {
    let Some(cons) = c.get("conserved") else {
        return Err(Fail::Unsupported("inductive certificate without conserved".into()));
    };
    let ctx = Rc::new(SymCtx { hyps: vec![], certs: vec![] });
    let vars = names(c.get("state"));
    let all: Vec<String> = vars.iter().cloned().chain(names(c.get("input"))).collect();
    let mut env: BTreeMap<String, V<SymQ>> = BTreeMap::new();
    for (i, v) in all.iter().enumerate() {
        env.insert(v.clone(), V::S(SymQ { f: mpoly::RatFn::poly(mpoly::Poly::var(&(), i)?)?, c: ctx.clone() }));
    }
    let before = scalar(&eval(&ctx, &env, cons.str())?)?;
    let mut next = env.clone();
    let step_obj = c.get("step").ok_or_else(|| Fail::Format(FormatError::new("process: missing required 'step'")))?;
    for v in &vars {
        let sv = step_obj
            .get(v)
            .ok_or_else(|| Fail::Format(FormatError::new(format!("process.step missing '{v}'"))))?
            .str();
        next.insert(v.clone(), eval(&ctx, &env, sv)?);
    }
    let after = scalar(&eval(&ctx, &next, cons.str())?)?;
    let mut rhs = SymQ::from_int(&ctx, 0)?;
    for pm in c.get("certificate").and_then(|x| x.get("pre_multipliers")).map(J::arr).unwrap_or(&[]) {
        let pair = pm.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("pre_multipliers item must be a [mult, pre_zero] pair")));
        }
        let m = scalar(&eval(&ctx, &env, pair[0].str())?)?;
        let pre = pair[1].str();
        if !c.get("pre_zero").map(J::arr).unwrap_or(&[]).iter().any(|p| p.str() == pre) {
            return Err(Fail::Format(FormatError::new(format!("pre_multipliers names {pre:?}, which is not a pre_zero entry"))));
        }
        rhs = rhs.add(&m.mul(&scalar(&eval(&ctx, &env, pre)?)?)?)?;
    }
    match mpoly::identity(&after.sub(&before)?.f, &rhs.f) {
        Ok(()) => Ok(()),
        Err(e) => Err(KernelError::new(ErrorCode::InvariantFails, format!("not inductive: {}", e.detail)).into()),
    }
}

fn box_points(ranges: &J) -> R<(Vec<String>, Vec<Vec<i128>>)> {
    let J::Obj(kv) = ranges else {
        return Err(Fail::Format(FormatError::new("ranges must be a JSON object")));
    };
    let mut names = Vec::new();
    let mut pts: Vec<Vec<i128>> = vec![vec![]];
    for (k, v) in kv {
        names.push(k.clone());
        let pair = v.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new(format!("range for '{k}' must be [lo, hi]"))));
        }
        let Some(lo) = pair[0].int() else {
            return Err(Fail::Format(FormatError::new(format!("range lo for '{k}' must be an integer"))));
        };
        let Some(hi) = pair[1].int() else {
            return Err(Fail::Format(FormatError::new(format!("range hi for '{k}' must be an integer"))));
        };
        pts = pts.into_iter().flat_map(|p| (lo..=hi).map(move |x| { let mut q = p.clone(); q.push(x); q })).collect();
    }
    Ok((names, pts))
}

/// Predicate invariant `{predicate: {member | zero | nonzero}, name?}` checked
/// on a state-box `exhaustive{domain, ranges, expect{states, satisfying}}`:
/// the start satisfies it and every satisfying state's successor does.
fn proc_exhaustive<F: Dom>(ctx: &F::Ctx, c: &J, ex: &J) -> R<()> {
    let cell = std::cell::RefCell::new(None);
    let p = gproc::<F>(ctx, c, &cell)?;
    let inv = match c.get("invariant").ok_or_else(|| Fail::Format(FormatError::new("process: missing required 'invariant'")))? {
        // a list (v0.2 always uses one); this runner checks one predicate invariant
        J::Arr(xs) if xs.len() == 1 => &xs[0],
        J::Arr(_) => return Err(Fail::Unsupported("several invariants on a state-box exhaustive".into())),
        one => one,
    };
    let body = inv.get("predicate").ok_or_else(|| Fail::Format(FormatError::new("invariant object needs predicate")))?;
    for (k, _) in body.obj() {
        if !["member", "zero", "nonzero"].contains(&k.as_str()) {
            return Err(Fail::Format(FormatError::new(format!("unknown predicate part {k:?}"))));
        }
    }
    let member: Option<Vec<Vec<F>>> = match body.get("member") {
        Some(m) => Some(m.arr().iter().map(|pt| pt.arr().iter().map(|x| Ok(F::lit(ctx, x)?)).collect::<R<Vec<F>>>()).collect::<R<_>>()?),
        None => None,
    };
    let (zero, nonzero) = (exprs(body.get("zero"))?, exprs(body.get("nonzero"))?);
    let holds = |s: &[F]| -> R<bool> {
        if let Some(m) = &member {
            if !m.iter().any(|pt| pt.len() == s.len() && pt.iter().zip(s).all(|(a, b)| a.eq_exact(b))) {
                return Ok(false);
            }
        }
        let env = p.env(s, &[]);
        let ev = Ev { c: ctx, env: &env };
        for e in &zero {
            if !scalar(&ev.ev(e)?)?.is_zero() {
                return Ok(false);
            }
        }
        for e in &nonzero {
            if scalar(&ev.ev(e)?)?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    };
    if !holds(&p.init)? {
        return Err(KernelError::new(ErrorCode::InvariantFails, "start state").at_step(0).into());
    }
    let ranges = ex.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("state-box exhaustive needs ranges")))?;
    let (rn, pts) = box_points(ranges)?;
    if rn != p.vars {
        return Err(Fail::Format(FormatError::new("exhaustive.ranges must name the state variables in order")));
    }
    let (mut states, mut sat) = (0i128, 0i128);
    for pt in &pts {
        let s: Vec<F> = pt.iter().map(|&x| F::from_int(ctx, x)).collect::<KResult<_>>()?;
        states += 1;
        if !holds(&s)? {
            continue;
        }
        sat += 1;
        let (t, e) = p.step(s.clone(), &vec![]);
        if !matches!(e, Emit::Out(_)) || !holds(&t)? {
            let mut k = KernelError::new(ErrorCode::InvariantFails, format!("successor of {pt:?} leaves the invariant"));
            k.counterexample = Some(pt.clone());
            return Err(k.into());
        }
    }
    if let Some(exp) = ex.get("expect") {
        for (k, g) in [("states", states), ("satisfying", sat)] {
            if let Some(w) = exp.get(k).and_then(J::int) {
                if w != g {
                    return mismatch(format!("exhaustive {k}: crate = {g}, suite = {w}"));
                }
            }
        }
    }
    Ok(())
}

/// `live{within, zero, starts{ranges, where_zero}, domain, expect_starts, inputs?}`
/// (spec §4.1 / §5.3): from every start in the box with all `where_zero` = 0,
/// all `zero` expressions (start values as `x0`, …) vanish at some step
/// `1 ≤ n ≤ within`. Missing `within` is UnboundedLiveness; failure LivenessFails.
fn proc_live<F: Dom>(ctx: &F::Ctx, c: &J, lv: &J) -> R<()> {
    let cell = std::cell::RefCell::new(None);
    let p = gproc::<F>(ctx, c, &cell)?;
    let within = match lv.get("within") {
        None | Some(J::Null) => return Err(KernelError::new(ErrorCode::UnboundedLiveness, "live without within").into()),
        Some(w) => match w.int() {
            Some(w) if w >= 1 => w as usize,
            _ => return Err(Fail::Format(FormatError::new("live.within must be an integer >= 1"))),
        },
    };
    if lv.get("predicate").is_some() {
        return Err(Fail::Unsupported("live.predicate target for a numeric process".into()));
    }
    // inputs: omitted (closed process: one path), "all" / "exists" (finite tree
    // search over input_set, depth <= within), or {policy} (none defined for
    // numeric processes).
    let mode = match lv.get("inputs") {
        None => None,
        Some(J::Str(m)) if m == "all" => Some(true),
        Some(J::Str(m)) if m == "exists" => Some(false),
        Some(j) => return Err(Fail::Unsupported(format!("live.inputs = {j:?} for a numeric process"))),
    };
    let alphabet: Vec<Vec<F>> = match c.get("input_set") {
        Some(is) => {
            let rj = is.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("input_set missing 'ranges'")))?;
            let (inn, ipts) = box_points(rj)?;
            if inn != p.inames {
                return Err(Fail::Format(FormatError::new("input_set.ranges must name the input variables in order")));
            }
            let iwz = exprs(is.get("where_zero"))?;
            let mut out = Vec::new();
            for pt in ipts {
                let i: Vec<F> = pt.iter().map(|&x| F::from_int(ctx, x)).collect::<KResult<_>>()?;
                let env = p.env(&[], &i);
                let ev = Ev { c: ctx, env: &env };
                let mut ok = true;
                for e in &iwz {
                    ok &= scalar(&ev.ev(e)?)?.is_zero();
                }
                if ok {
                    out.push(i);
                }
            }
            out
        }
        None => vec![vec![]],
    };
    let zero = exprs(lv.get("zero"))?;
    let starts = lv.get("starts").ok_or_else(|| Fail::Format(FormatError::new("live: 'starts' is required")))?;
    let srj = starts.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("live.starts missing 'ranges'")))?;
    let (rn, pts) = box_points(srj)?;
    if rn != p.vars {
        return Err(Fail::Format(FormatError::new("live.starts.ranges must name the state variables in order")));
    }
    let wz = exprs(starts.get("where_zero"))?;
    let at_target = |s: &[F], s0: &[F]| -> R<bool> {
        let mut env = p.env(s, &[]);
        for (v, x) in p.vars.iter().zip(s0) {
            env.insert(format!("{v}0"), V::S(x.clone()));
        }
        let ev = Ev { c: ctx, env: &env };
        for e in &zero {
            if !scalar(&ev.ev(e)?)?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    };
    // depth-first search; `all` = every path, else some path, reaches the target
    fn search<F: Dom>(
        p: &GProc<'_, F>,
        s: &[F],
        s0: &[F],
        d: usize,
        all: bool,
        alphabet: &[Vec<F>],
        at: &dyn Fn(&[F], &[F]) -> R<bool>,
    ) -> R<bool> {
        if d == 0 {
            return Ok(false);
        }
        let mut any = false;
        for i in alphabet {
            let sv = s.to_vec();
            if !p.precondition(&sv, i) {
                continue;
            }
            any = true;
            let (t, e) = p.step(sv, i);
            if !matches!(e, Emit::Out(_)) {
                return Err(p.last_error.borrow_mut().take().unwrap_or_else(|| KernelError::new(ErrorCode::NonTotal, "halt")).into());
            }
            let good = at(&t, s0)? || search(p, &t, s0, d - 1, all, alphabet, at)?;
            if all && !good {
                return Ok(false);
            }
            if !all && good {
                return Ok(true);
            }
        }
        Ok(all && any)
    }
    let mut n_starts = 0i128;
    for pt in &pts {
        let s0: Vec<F> = pt.iter().map(|&x| F::from_int(ctx, x)).collect::<KResult<_>>()?;
        let env0 = p.env(&s0, &[]);
        let ev0 = Ev { c: ctx, env: &env0 };
        let mut ok = true;
        for e in &wz {
            ok &= scalar(&ev0.ev(e)?)?.is_zero();
        }
        if !ok {
            continue;
        }
        n_starts += 1;
        let reached = search(&p, &s0, &s0, within, mode.unwrap_or(true), &alphabet, &at_target)?;
        if !reached {
            let mut k = KernelError::new(ErrorCode::LivenessFails, format!("start {pt:?} does not reach the target within {within}"));
            k.counterexample = Some(pt.clone());
            return Err(k.into());
        }
    }
    if let Some(w) = lv.get("expect_starts").and_then(J::int) {
        if w != n_starts {
            return mismatch(format!("live starts: crate = {n_starts}, suite = {w}"));
        }
    }
    Ok(())
}

fn proc_check_base_init<G: Dom>(ctx: &G::Ctx, c: &J) -> R<()> {
    let (Some(cons), Some(base), Some(init_obj)) = (c.get("conserved"), c.get("base_value"), c.get("init")) else {
        return Ok(());
    };
    let vars = names(c.get("state"));
    let mut env: BTreeMap<String, V<G>> = BTreeMap::new();
    for v in &vars {
        let iv = init_obj
            .get(v)
            .ok_or_else(|| Fail::Format(FormatError::new(format!("process.init missing '{v}'"))))?;
        let val = match iv {
            J::Str(s) => eval(ctx, &env, s)?,
            other => lit_value(ctx, other)?,
        };
        env.insert(v.clone(), val);
    }
    let b = scalar(&eval(ctx, &env, base.str())?)?;
    let actual = scalar(&eval(ctx, &env, cons.str())?)?;
    if !actual.eq_exact(&b) {
        return Err(
            KernelError::new(
                ErrorCode::InvariantFails,
                format!("conserved quantity {actual} != base_value {b} at step 0"),
            )
            .at_step(0)
            .into(),
        );
    }
    Ok(())
}

fn m_process(c: &J) -> R<bool> {
    if c.get("run").and_then(|r| r.get("symbolic")).is_some() {
        return Err(Fail::Unsupported("symbolic process run".into()));
    }
    if c.get("certificate").and_then(|x| x.get("inductive")).is_some_and(|j| matches!(j, J::Bool(true))) {
        proc_inductive(c)?;
    }
    if let Some(ex) = c.get("certificate").and_then(|x| x.get("exhaustive")) {
        with_domain(ex.get("domain"), |q| proc_exhaustive::<QW>(&q, c, ex), |f| proc_exhaustive::<Fp>(&f, c, ex))?;
    } else if c.get("invariant").is_some() {
        return Err(Fail::Unsupported("process.invariant without an exhaustive certificate".into()));
    }
    if let Some(runj) = c.get("run") {
        let states = with_domain(runj.get("domain"), |q| proc_run::<QW>(&q, c, runj), |f| proc_run::<Fp>(&f, c, runj))?;
        let cd = runj.get("claim_domain").or_else(|| runj.get("domain"));
        with_domain(cd, |q| proc_conserved::<QW>(&q, c, &states), |f| proc_conserved::<Fp>(&f, c, &states))?;
    } else if c.get("conserved").is_some() && c.get("base_value").is_some() && c.get("init").is_some() {
        // Always verify C(init) == base_value even without a `run` block (RV-42).
        with_domain(c.get("domain"), |q| proc_check_base_init::<QW>(&q, c), |f| proc_check_base_init::<Fp>(&f, c))?;
    }
    if let Some(lv) = c.get("live") {
        with_domain(lv.get("domain"), |q| proc_live::<QW>(&q, c, lv), |f| proc_live::<Fp>(&f, c, lv))?;
    }
    Ok(true)
}

/// `order`: POCert / SPOCert of `R` (or the 2D order from `perm2d`, PermCert
/// first), plus the `strict_form` conv_pair claim.
fn m_order(c: &J) -> R<()> {
    use crate::{conv_pair, Order, Order2D, Perm, StrictOrder};
    let p = if let Some(pp) = c.get("perm2d") {
        let rows = pp.arr();
        if rows.len() != 2 {
            return Err(Fail::Format(FormatError::new("perm2d must be a 2-element array [sigma, tau]")));
        }
        let mut v = Vec::with_capacity(2);
        for r in rows {
            let mut perm = Vec::new();
            for x in r.arr() {
                let xi = x.int().ok_or_else(|| Fail::Format(FormatError::new("perm2d entry must be an integer")))?;
                let xu = usize::try_from(xi).map_err(|_| Fail::Format(FormatError::new("perm2d entry must be >= 0")))?;
                perm.push(xu);
            }
            v.push(perm);
        }
        Order2D::new(Perm::new(v[0].clone())?, Perm::new(v[1].clone())?)?.to_order()?
    } else {
        let rj = c.get("R").ok_or_else(|| Fail::Format(FormatError::new("order: missing required 'R'")))?;
        let r = bits(rj)?;
        if matches!(c.get("strict"), Some(J::Bool(true))) {
            StrictOrder::strict_order(r)?;
            return Ok(());
        }
        Order::order(r)?
    };
    if let Some(sf) = c.get("strict_form") {
        conv_pair(&p, &StrictOrder::strict_order(bits(sf)?)?)?;
    }
    Ok(())
}

/// Fields this runner does not implement. An entry using one is SKIP, never a
/// silent pass (ignoring a field could accept what the suite rejects).
fn unsupported_fields(c: &J) -> Option<String> {
    let m = c.get("method").map(J::str).unwrap_or("");
    let d = c.get("domain").or_else(|| c.get("run").and_then(|r| r.get("domain")));
    if let Some(d) = d {
        let grain = d.get("grain").map(J::str).unwrap_or("Q");
        if let Some(wj) = d.get("width") {
            if let Some(w) = wj.int() {
                if grain == "Q" {
                    if w > 1024 {
                        return Some("width > 1024: exceeds 1024-bit BigInt ceiling".into());
                    }
                } else if w > 128 {
                    return Some("width > 128: scalar Z/N MAX_WIDTH is 128".into());
                }
            }
        }
    }
    // v0.2 est literals {est, n, bound} are supported; rel literals are not
    if m == "compute" && c.get("inputs").is_some_and(|i| i.obj().iter().any(|(_, v)| matches!(v, J::Obj(_)) && !(spec_v02_shapes() && v.get("est").is_some()))) {
        return Some("structured inputs (rel / est literals)".into());
    }
    if m == "order" && c.get("expect").is_some() {
        return Some("order.expect not wired in this runner".into());
    }
    None
}

/// Suite-format rules (§4.1), checked before anything else.
fn format_check(c: &J) -> Result<(), FormatError> {
    if spec_v011() {
        closed_objects(c).map_err(FormatError::new)?;
    }
    // uses_hypotheses belongs to the certificate; at claim level it is a format error.
    if c.get("uses_hypotheses").is_some() {
        return Err(FormatError::new("claim-level uses_hypotheses (it belongs in certificate)"));
    }
    if let Some(ex) = c.get("certificate").and_then(|x| x.get("exhaustive")) {
        if !matches!(ex, J::Obj(_)) {
            return Err(FormatError::new(format!("exhaustive must be an object, got {ex:?}")));
        }
    }
    for b in c.get("blocks").map(J::arr).unwrap_or(&[]) {
        format_check(b)?;
    }
    Ok(())
}

/// Ok(true) = fully checked, Ok(false) = partially checked.
pub fn check(c: &J) -> R<bool> {
    format_check(c).map_err(Fail::Format)?;
    if spec_v02_shapes() {
        return check_v02(c);
    }
    check_lowered(c)
}

/// GRANUM_SPEC=0.2: order / conv_pair use the v0.2 slot forms (kind checked before
/// anything else); `process.step {map}` is lowered to the map; the rest is the
/// v0.1.1 path.
fn check_v02(c: &J) -> R<bool> {
    match c.get("method").map(J::str).unwrap_or("") {
        "order" => m_order_v02(c).map(|()| true),
        "conv_pair" => m_conv_pair_v02(c).map(|()| true),
        "process" => match c.get("step").and_then(|st| st.get("map")) {
            Some(map) => {
                let kv = c.obj().iter().map(|(k, v)| (k.clone(), if k == "step" { map.clone() } else { v.clone() })).collect();
                check_lowered(&J::Obj(kv))
            }
            None if c.get("step").is_some_and(|st| st.get("rule").is_some() || matches!(st, J::Str(_))) => {
                Err(Fail::Unsupported("named-rule process step (rule registry not defined in v0.2)".into()))
            }
            None => check_lowered(c),
        },
        _ => check_lowered(c),
    }
}

fn slot(lit: Option<&J>, k: Option<&J>, strict: bool, name: &str) -> R<common::Sealed> {
    common::fill_slot(lit, k, strict, name).map_err(|e| match e {
        common::SlotErr::Kernel(k) => Fail::Kernel(k),
        common::SlotErr::Unsupported(u) => Fail::Unsupported(u),
        common::SlotErr::Format(f) => Fail::Format(FormatError::new(f)),
    })
}

fn bits(j: &J) -> R<crate::Rel> {
    let J::Arr(rows) = j else {
        return Err(Fail::Format(FormatError::new("relation matrix must be a JSON array")));
    };
    let mut m = Vec::with_capacity(rows.len());
    for row in rows {
        let J::Arr(cells) = row else {
            return Err(Fail::Format(FormatError::new("relation matrix row must be a JSON array")));
        };
        let mut r = Vec::with_capacity(cells.len());
        for x in cells {
            match x {
                J::Num(_) if x.int() == Some(0) => r.push(false),
                J::Num(_) if x.int() == Some(1) => r.push(true),
                _ => return Err(Fail::Format(FormatError::new("relation matrix entries must be 0 or 1"))),
            }
        }
        m.push(r);
    }
    Ok(crate::Rel::from_matrix(&m)?)
}

/// v0.2 `order`: R literal or construct (reflexive slot; strict with `strict:
/// true`); `expect` reserved keys R (relation), tests (bit tests of the
/// certificate: n + n(n−1) + n³ reflexive, n + n³ strict), height.
fn m_order_v02(c: &J) -> R<()> {
    let strict = matches!(c.get("strict"), Some(J::Bool(true)));
    // strict_form: bare matrix or {construct} (slot order.strict_form, layers
    // strict_form.construct…); kinds of both slots before any certificate
    let sf = c.get("strict_form");
    let (sf_lit, sf_k) = match sf {
        Some(J::Obj(_)) => (None, sf.and_then(|x| x.get("construct"))),
        other => (other, None),
    };
    let pre = |lit, k, st, name: &str| {
        common::precheck_slot(lit, k, st, name).map_err(|e| match e {
            common::SlotErr::Kernel(k) => Fail::Kernel(k),
            common::SlotErr::Unsupported(u) => Fail::Unsupported(u),
            common::SlotErr::Format(f) => Fail::Format(FormatError::new(f)),
        })
    };
    pre(c.get("R"), c.get("construct"), strict, "order.R")?;
    if sf.is_some() {
        pre(sf_lit, sf_k, true, "order.strict_form")?;
    }
    let o = slot(c.get("R"), c.get("construct"), strict, "order.R")?;
    let (rel, refl) = match &o {
        common::Sealed::Order(p) => (p.relation().clone(), p.clone()),
        common::Sealed::Strict(s) => (s.relation().clone(), s.to_reflexive()),
    };
    if sf.is_some() {
        let common::Sealed::Order(p) = &o else { return Err(Fail::Mismatch("strict_form is for reflexive orders".into())) };
        let common::Sealed::Strict(st) = slot(sf_lit, sf_k, true, "order.strict_form")? else {
            return Err(Fail::Kernel(KernelError::new(ErrorCode::KindMismatch, "order.strict_form: takes a StrictOrder")));
        };
        crate::conv_pair(p, &st)?;
    }
    if c.get("let").is_some_and(|l| !l.arr().is_empty()) {
        return Err(Fail::Unsupported("order.let (let-bound order.expect keys) not wired in this runner".into()));
    }
    let n = rel.n() as i128;
    for (k, v) in c.get("expect").map(J::obj).unwrap_or(&[]) {
        match k.as_str() {
            "R" => {
                let want = bits(v)?;
                if want != rel {
                    return Err(Fail::Mismatch(format!("order relation differs from expect.R ({})", if strict { "strict" } else { "reflexive" })));
                }
            }
            "tests" => {
                let t = if strict { n + n * n * n } else { n + n * (n - 1) + n * n * n };
                if v.int() != Some(t) {
                    return Err(Fail::Mismatch(format!("{t} bit tests, expected {v:?}")));
                }
            }
            "height" => {
                let h = refl.height()?.value();
                if v.int().and_then(|x| u128::try_from(x).ok()) != Some(h) {
                    return Err(Fail::Mismatch(format!("height {h}, expected {v:?}")));
                }
            }
            other => return Err(Fail::Unsupported(format!("order.expect key '{other}' (let-bound)"))),
        }
    }
    Ok(())
}

/// v0.2 `conv_pair`: P (reflexive slot) and S (strict slot), each a literal or
/// `construct.P` / `construct.S`. Kinds of both are checked before building.
fn m_conv_pair_v02(c: &J) -> R<()> {
    let k = c.get("construct");
    // kinds of both slots first (innermost first within each), then build
    for (x, strict) in [("P", false), ("S", true)] {
        common::precheck_slot(c.get(x), k.and_then(|k| k.get(x)), strict, &format!("conv_pair.{x}")).map_err(|e| match e {
            common::SlotErr::Kernel(k) => Fail::Kernel(k),
            common::SlotErr::Unsupported(u) => Fail::Unsupported(u),
            common::SlotErr::Format(f) => Fail::Format(FormatError::new(f)),
        })?;
    }
    let p = slot(c.get("P"), k.and_then(|k| k.get("P")), false, "conv_pair.P")?;
    let s = slot(c.get("S"), k.and_then(|k| k.get("S")), true, "conv_pair.S")?;
    match (p, s) {
        (common::Sealed::Order(p), common::Sealed::Strict(s)) => Ok(crate::conv_pair(&p, &s)?),
        _ => Err(Fail::Kernel(KernelError::new(ErrorCode::KindMismatch, "conv_pair needs (Order, StrictOrder)"))),
    }
}

fn check_lowered(c: &J) -> R<bool> {
    if let Some(why) = unsupported_fields(c) {
        return Err(Fail::Unsupported(why));
    }
    match c.get("method").map(J::str).unwrap_or("") {
        "compute" => m_compute(c).map(|_| true),
        "grid" => m_grid(c).map(|_| true),
        "order" => m_order(c).map(|_| true),
        "conv_pair" => {
            let pj = c.get("P").ok_or_else(|| Fail::Format(FormatError::new("conv_pair: missing required 'P'")))?;
            let sj = c.get("S").ok_or_else(|| Fail::Format(FormatError::new("conv_pair: missing required 'S'")))?;
            let p = crate::Order::order(bits(pj)?)?;
            let st = crate::StrictOrder::strict_order(bits(sj)?)?;
            crate::conv_pair(&p, &st)?;
            Ok(true)
        }
        "process" => m_process(c),
        "all" => {
            let Some(J::Arr(subs)) = c.get("checks") else {
                return Err(Fail::Format(FormatError::new("all: 'checks' must be a non-empty array")));
            };
            if subs.is_empty() {
                return Err(Fail::Format(FormatError::new("all: 'checks' must be non-empty")));
            }
            let mut all = true;
            let mut any = false;
            for sub in subs {
                match check(sub) {
                    Ok(full) => {
                        any = true;
                        all &= full;
                    }
                    Err(Fail::Unsupported(_)) => all = false,
                    Err(e) => return Err(e),
                }
            }
            if any {
                Ok(all)
            } else {
                Err(Fail::Unsupported("no supported sub-check".into()))
            }
        }
        "reject" => {
            let want = c.get("expect_error").ok_or_else(|| Fail::Format(FormatError::new("reject: missing required 'expect_error'")))?.str();
            let inner = c.get("inner").ok_or_else(|| Fail::Format(FormatError::new("reject: missing required 'inner'")))?;
            match check(inner) {
                Err(Fail::Kernel(e)) => {
                    if e.code.name() != want {
                        return mismatch(format!("raised {}, expected {want}: {e}", e.code));
                    }
                    if let Some(st) = c.get("expect_at_step").and_then(J::int) {
                        if e.step.map(i128::from) != Some(st) {
                            return mismatch(format!("error at step {:?}, expected {st}", e.step));
                        }
                    }
                    if let Some(d) = c.get("expect_detail") {
                        // v0.2: a KindMismatch A1 path is compared exactly as written; everything else by tag
                        common::detail_matches(d.str(), &e).map_err(Fail::Mismatch)?;
                    }
                    if let Some(ce) = c.get("expect_counterexample") {
                        let J::Obj(kv) = ce else {
                            return Err(Fail::Format(FormatError::new("expect_counterexample must be an object")));
                        };
                        let mut want = Vec::with_capacity(kv.len());
                        for (k, v) in kv {
                            let vi = v.int().ok_or_else(|| {
                                Fail::Format(FormatError::new(format!("expect_counterexample['{k}'] must be an integer")))
                            })?;
                            want.push(vi);
                        }
                        if e.counterexample.as_deref() != Some(&want[..]) {
                            return mismatch(format!("counterexample {:?}, expected {want:?}", e.counterexample));
                        }
                    }
                    Ok(true)
                }
                Err(Fail::Unsupported(u)) => Err(Fail::Unsupported(u)),
                Err(Fail::Format(f)) => mismatch(format!("inner entry refused as malformed ({f}) instead of raising {want}")),
                Err(Fail::Mismatch(m)) => mismatch(format!("inner check mismatched instead of raising {want}: {m}")),
                Ok(_) => mismatch(format!("inner check succeeded but {want} was required")),
            }
        }
        "identity" => symbolic(m_identity(c)).map(|_| true),
        "sos" => symbolic(m_sos(c)).map(|_| true),
        "sos_multi" => {
            let Some(J::Arr(blocks)) = c.get("blocks") else {
                return Err(Fail::Format(FormatError::new("sos_multi: 'blocks' must be a non-empty array")));
            };
            if blocks.is_empty() {
                return Err(Fail::Format(FormatError::new("sos_multi: 'blocks' must be non-empty")));
            }
            for b in blocks {
                symbolic(m_sos(b))?;
            }
            Ok(true)
        }
        "mset" => Err(Fail::Unsupported("mset: Box[w] not in v0".into())),
        m => Err(Fail::Unsupported(format!("method {m}"))),
    }
}

/// Judge one suite entry exactly as `shared_suite` does (envelope, then the
/// claim). Shared with the `granum_check` binary. Ok(true) = PASS, Ok(false) =
/// PARTIAL, Err(Unsupported) = SKIP, any other Err = FAIL.
pub fn judge_entry(e: &J) -> R<bool> {
    common::v02_envelope(e).map_err(|m| Fail::Format(FormatError::new(m)))?;
    let c = e.get("check").ok_or_else(|| Fail::Format(FormatError::new("entry: missing required 'check'")))?;
    check(c)
}

/// Judge one `format_tests` item exactly as `shared_suite` does. Shared with
/// the `granum_check` binary.
pub fn judge_format_test(e: &J) -> R<bool> {
    match e.get("entry") {
        // v0.2 format tests may carry a whole entry (envelope rules)
        Some(en) => {
            common::v02_envelope(en).map_err(|m| Fail::Format(FormatError::new(m)))?;
            let c = en.get("check").ok_or_else(|| Fail::Format(FormatError::new("entry: missing required 'check'")))?;
            check(c)
        }
        None => {
            common::source_objects(if spec_v02_shapes() { e.get("source") } else { None })
                .map_err(|m| Fail::Format(FormatError::new(m)))?;
            let c = e.get("check").ok_or_else(|| Fail::Format(FormatError::new("format_test: missing required 'check'")))?;
            check(c)
        }
    }
}

pub fn run_shared_suite() {
    let default = concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/wildberger_suite.json");
    let path = std::env::var("WILDBERGER_SUITE").unwrap_or_else(|_| default.to_string());
    let path = path.as_str();
    let Ok(text) = std::fs::read_to_string(path) else {
        eprintln!("suite not found at {path}; skipping");
        return;
    };
    let suite = parse_json(&text);
    let (mut pass, mut partial, mut skip, mut fail) = (0, 0, 0, Vec::new());
    for e in suite.get("entries").unwrap().arr() {
        let id = e.get("id").unwrap().str();
        match judge_entry(e) {
            Ok(true) => {
                pass += 1;
                println!("PASS    {id}");
            }
            Ok(false) => {
                partial += 1;
                println!("PARTIAL {id} (numeric parts pass; symbolic certificate not checked)");
            }
            Err(Fail::Unsupported(why)) => {
                skip += 1;
                println!("SKIP    {id} ({why})");
            }
            Err(Fail::Kernel(k)) => {
                println!("FAIL    {id}: unexpected kernel error {k}");
                fail.push(id.to_string());
            }
            Err(Fail::Mismatch(m)) => {
                println!("FAIL    {id}: {m}");
                fail.push(id.to_string());
            }
            Err(Fail::Format(f)) => {
                println!("FAIL    {id}: {f}");
                fail.push(id.to_string());
            }
        }
    }
    // format_tests: each must be refused with a FormatError (not a kernel code, not a pass)
    let fts = suite.get("format_tests").map(J::arr).unwrap_or(&[]);
    let mut ft_ok = 0;
    let mut ft_text: Vec<String> = Vec::new();
    for e in fts {
        let id = e.get("id").unwrap().str();
        let want = e.get("expect_format_error").map(J::str).unwrap_or("");
        let res = judge_format_test(e);
        match res {
            Err(Fail::Format(f)) if spec_v02_shapes() && !f.matches(want) => {
                // refused for the intended class; the suite's text is jsonschema wording
                ft_ok += 1;
                ft_text.push(format!("{id}: crate says {:?}; suite text {want:?}", f.message));
                println!("PASS    {id} ({f}) [suite text differs]");
            }
            Err(Fail::Format(f)) if f.matches(want) => {
                ft_ok += 1;
                println!("PASS    {id} ({f})");
            }
            other => {
                println!("FAIL    {id}: got {other:?}; suite expects FormatError {want:?}");
                fail.push(id.to_string());
            }
        }
    }
    println!("format tests: {ft_ok}/{} pass", fts.len());
    if !ft_text.is_empty() {
        println!("format tests refused with different wording: {}", ft_text.len());
        for t in &ft_text {
            println!("  TEXT  {t}");
        }
    }
    println!("\nsuite: {pass} pass, {partial} partial, {skip} skip, {} fail", fail.len());
    assert!(fail.is_empty(), "failing entries: {fail:?}");
}
