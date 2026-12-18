//! Rational trigonometry and chromogeometry (library; generic over any
//! [`ExactField`], e.g. `Rat` or `F[p]`). Names follow the shared suite.
//!
//! Bilinear forms: blue `x₁x₂+y₁y₂`, red `x₁x₂−y₁y₂`, green `x₁y₂+y₁x₂`,
//! hyperbolic `x₁x₂+y₁y₂−z₁z₂`, or an explicit symmetric matrix `M`.
//! Quadrance `Q_c(A,B) = dot_c(B−A, B−A)`; spread
//! `s_c(u,v) = 1 − dot_c(u,v)² / (dot_c(u,u)·dot_c(v,v))`, with `NullLine` when a
//! direction is null. Identity: `Q_b² = Q_r² + Q_g²`.
#![allow(non_snake_case)]

use crate::kernel::error::{err, ErrorCode, KResult};
/// Colour of a bilinear form preset (library layer: blue, red, green, hyperbolic).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Colour {
    /// Blue (Euclidean) `x₁x₂ + y₁y₂`.
    B,
    /// Red (relativistic) `x₁x₂ − y₁y₂`.
    R,
    /// Green `x₁y₂ + y₁x₂`.
    G,
    /// Hyperbolic (projective) `x₁x₂ + y₁y₂ − z₁z₂`.
    H,
}
use crate::kernel::scalar::NonZero;

use super::field::ExactField;

/// A bilinear form.
#[derive(Debug)]
pub enum Form<'a, F> {
    /// One of the named colours.
    Colour(Colour),
    /// An explicit symmetric matrix (rows).
    Matrix(&'a [Vec<F>]),
}

impl<F> Clone for Form<'_, F> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<F> Copy for Form<'_, F> {}

fn at<F>(v: &[F], i: usize) -> KResult<&F> {
    match v.get(i) {
        Some(x) => Ok(x),
        None => err(ErrorCode::WidthMismatch, format!("vector of length {} has no coordinate {i}", v.len())),
    }
}

fn ctx<F: ExactField>(v: &[F]) -> KResult<F::Ctx> {
    Ok(at(v, 0)?.ctx())
}

fn one<F: ExactField>(v: &[F]) -> KResult<F> {
    F::from_int(&ctx(v)?, 1)
}

/// A divisor the field could not justify as nonzero (`DivisionByZero` from a
/// symbolic field's divisor rule) is a null line / null point here.
fn as_null(e: crate::kernel::error::KernelError, code: ErrorCode) -> crate::kernel::error::KernelError {
    if e.code == ErrorCode::DivisionByZero {
        crate::kernel::error::KernelError::new(code, format!("divisor not provably nonzero: {}", e.detail))
    } else {
        e
    }
}

fn nonzero<F: ExactField>(x: F, code: ErrorCode, what: &str) -> KResult<NonZero<F>> {
    match NonZero::new(x) {
        Some(nz) => Ok(nz),
        None => err(code, what.to_string()),
    }
}

fn check_dim<F>(v: &[F], expected: usize, what: &str) -> KResult<()> {
    if v.len() != expected {
        return err(
            ErrorCode::WidthMismatch,
            format!("{what}: expected vector length {expected}, got {}", v.len()),
        );
    }
    Ok(())
}

fn check_symmetric_matrix<F: ExactField>(m: &[Vec<F>], dim: usize) -> KResult<()> {
    if dim == 0 || m.len() != dim {
        return err(
            ErrorCode::WidthMismatch,
            format!("matrix form shape mismatch: expected {dim}x{dim}, got {} rows", m.len()),
        );
    }
    for (i, row) in m.iter().enumerate() {
        if row.len() != dim {
            return err(
                ErrorCode::WidthMismatch,
                format!("matrix form row {i} length {}, expected {dim}", row.len()),
            );
        }
    }
    for i in 0..dim {
        for j in i.saturating_add(1)..dim {
            let Some(mij) = m.get(i).and_then(|r| r.get(j)) else {
                return err(ErrorCode::WidthMismatch, "matrix index out of range");
            };
            let Some(mji) = m.get(j).and_then(|r| r.get(i)) else {
                return err(ErrorCode::WidthMismatch, "matrix index out of range");
            };
            if !mij.eq_exact(mji)? {
                return err(
                    ErrorCode::NotCanonical,
                    format!("matrix form is not symmetric at ({i},{j})"),
                );
            }
        }
    }
    Ok(())
}

/// `dot_form(u, v)`.
pub fn dot<F: ExactField>(form: Form<'_, F>, u: &[F], v: &[F]) -> KResult<F> {
    if u.len() != v.len() {
        return err(ErrorCode::WidthMismatch, format!("dot of lengths {} and {}", u.len(), v.len()));
    }
    let p = |i: usize, j: usize| -> KResult<F> { at(u, i)?.mul(at(v, j)?) };
    match form {
        Form::Colour(Colour::B) => {
            check_dim(u, 2, "dot_b")?;
            p(0, 0)?.add(&p(1, 1)?)
        }
        Form::Colour(Colour::R) => {
            check_dim(u, 2, "dot_r")?;
            p(0, 0)?.sub(&p(1, 1)?)
        }
        Form::Colour(Colour::G) => {
            check_dim(u, 2, "dot_g")?;
            p(0, 1)?.add(&p(1, 0)?)
        }
        Form::Colour(Colour::H) => {
            check_dim(u, 3, "dot_h")?;
            p(0, 0)?.add(&p(1, 1)?)?.sub(&p(2, 2)?)
        }
        Form::Matrix(m) => {
            check_symmetric_matrix(m, u.len())?;
            let mut acc = F::from_int(&ctx(u)?, 0)?;
            for (i, row) in m.iter().enumerate() {
                for (j, mij) in row.iter().enumerate() {
                    if !mij.is_zero() {
                        acc = acc.add(&mij.mul(&p(i, j)?)?)?;
                    }
                }
            }
            Ok(acc)
        }
    }
}

fn diff<F: ExactField>(a: &[F], b: &[F]) -> KResult<Vec<F>> {
    if a.len() != b.len() {
        return err(ErrorCode::WidthMismatch, "points of different dimension");
    }
    a.iter().zip(b).map(|(x, y)| y.sub(x)).collect()
}

/// `Q_form(A, B) = dot(B−A, B−A)`.
pub fn quadrance<F: ExactField>(form: Form<'_, F>, a: &[F], b: &[F]) -> KResult<F> {
    let d = diff(a, b)?;
    dot(form, &d, &d)
}

/// Spread `1 − dot(u,v)²/(dot(u,u)·dot(v,v))`; a null vector raises `null`.
pub fn spread<F: ExactField>(form: Form<'_, F>, u: &[F], v: &[F], null: ErrorCode) -> KResult<F> {
    let uu = dot(form, u, u)?;
    let vv = dot(form, v, v)?;
    if uu.is_zero() || vv.is_zero() {
        return err(null, "spread/quadrance involving a null vector");
    }
    let uv = dot(form, u, v)?;
    let den = nonzero(uu.mul(&vv)?, null, "null product")?;
    one(u)?.sub(&uv.mul(&uv)?.div(&den).map_err(|e| as_null(e, null))?)
}

/// Blue quadrance.
pub fn Q_b<F: ExactField>(a: &[F], b: &[F]) -> KResult<F> {
    quadrance(Form::Colour(Colour::B), a, b)
}
/// Red quadrance.
pub fn Q_r<F: ExactField>(a: &[F], b: &[F]) -> KResult<F> {
    quadrance(Form::Colour(Colour::R), a, b)
}
/// Green quadrance.
pub fn Q_g<F: ExactField>(a: &[F], b: &[F]) -> KResult<F> {
    quadrance(Form::Colour(Colour::G), a, b)
}
/// Blue spread between direction vectors.
pub fn s_b<F: ExactField>(u: &[F], v: &[F]) -> KResult<F> {
    spread(Form::Colour(Colour::B), u, v, ErrorCode::NullLine)
}
/// Red spread.
pub fn s_r<F: ExactField>(u: &[F], v: &[F]) -> KResult<F> {
    spread(Form::Colour(Colour::R), u, v, ErrorCode::NullLine)
}
/// Green spread.
pub fn s_g<F: ExactField>(u: &[F], v: &[F]) -> KResult<F> {
    spread(Form::Colour(Colour::G), u, v, ErrorCode::NullLine)
}
/// Projective (hyperbolic) quadrance between points; null point → `NullPoint`.
pub fn q_h<F: ExactField>(a1: &[F], a2: &[F]) -> KResult<F> {
    spread(Form::Colour(Colour::H), a1, a2, ErrorCode::NullPoint)
}
/// Projective spread between lines; null line → `NullLine`.
pub fn S_h<F: ExactField>(l1: &[F], l2: &[F]) -> KResult<F> {
    spread(Form::Colour(Colour::H), l1, l2, ErrorCode::NullLine)
}

/// `join(a1, a2)`: the projective cross product `J` on 3-element projective vectors.
pub fn join<F: ExactField>(u: &[F], v: &[F]) -> KResult<Vec<F>> {
    check_dim(u, 3, "join")?;
    check_dim(v, 3, "join")?;
    let m = |i: usize, j: usize| -> KResult<F> { at(u, i)?.mul(at(v, j)?) };
    let c = |i: usize, j: usize| -> KResult<F> { at(v, i)?.mul(at(u, j)?) };
    Ok(vec![m(1, 2)?.sub(&c(1, 2)?)?, m(2, 0)?.sub(&c(2, 0)?)?, c(0, 1)?.sub(&m(0, 1)?)?])
}

/// `det2(u, v) = u₀v₁ − u₁v₀` on 2-vectors.
pub fn det2<F: ExactField>(u: &[F], v: &[F]) -> KResult<F> {
    check_dim(u, 2, "det2")?;
    check_dim(v, 2, "det2")?;
    at(u, 0)?.mul(at(v, 1)?)?.sub(&at(u, 1)?.mul(at(v, 0)?)?)
}

/// Spread between lines `⟨a:b:c⟩` in colour `c` (Chromogeometry Thm 7 closed forms):
/// numerator `(a₁b₂ − a₂b₁)²`; denominator blue `(a₁²+b₁²)(a₂²+b₂²)`,
/// red `−(a₁²−b₁²)(a₂²−b₂²)`, green `−4a₁a₂b₁b₂`. Zero denominator → `NullLine`.
pub fn sline<F: ExactField>(colour: Colour, l1: &[F], l2: &[F]) -> KResult<F> {
    check_dim(l1, 3, "sline")?;
    check_dim(l2, 3, "sline")?;
    let (a1, b1, a2, b2) = (at(l1, 0)?, at(l1, 1)?, at(l2, 0)?, at(l2, 1)?);
    let det = a1.mul(b2)?.sub(&a2.mul(b1)?)?;
    let det2 = det.mul(&det)?;
    let den = match colour {
        Colour::B => a2.mul(a2)?.add(&b2.mul(b2)?)?.mul(&a1.mul(a1)?.add(&b1.mul(b1)?)?)?,
        Colour::R => a2.mul(a2)?.sub(&b2.mul(b2)?)?.mul(&a1.mul(a1)?.sub(&b1.mul(b1)?)?)?.neg()?,
        Colour::G => F::from_int(&a1.ctx(), 4)?.mul(&a1.mul(a2)?.mul(&b1.mul(b2)?)?)?.neg()?,
        Colour::H => return err(ErrorCode::WidthMismatch, "sline is defined for b, r, g"),
    };
    let den = nonzero(den, ErrorCode::NullLine, "null line in coloured spread")?;
    det2.div(&den).map_err(|e| as_null(e, ErrorCode::NullLine))
}

/// `sline_b`.
pub fn sline_b<F: ExactField>(l1: &[F], l2: &[F]) -> KResult<F> {
    sline(Colour::B, l1, l2)
}
/// `sline_r`.
pub fn sline_r<F: ExactField>(l1: &[F], l2: &[F]) -> KResult<F> {
    sline(Colour::R, l1, l2)
}
/// `sline_g`.
pub fn sline_g<F: ExactField>(l1: &[F], l2: &[F]) -> KResult<F> {
    sline(Colour::G, l1, l2)
}

/// Projective spread between planes `wu` and `wv` for a symmetric form `M` (suite `projS`).
pub fn projS<F: ExactField>(m: &[Vec<F>], w: &[F], u: &[F], v: &[F]) -> KResult<F> {
    let d = |x: &[F], y: &[F]| dot(Form::Matrix(m), x, y);
    let (aw, au, av) = (d(w, w)?, d(u, u)?, d(v, v)?);
    let (buv, buw, bvw) = (d(u, v)?, d(u, w)?, d(v, w)?);
    let d1 = au.mul(&aw)?.sub(&buw.mul(&buw)?)?;
    let d2 = av.mul(&aw)?.sub(&bvw.mul(&bvw)?)?;
    if d1.is_zero() || d2.is_zero() {
        return err(ErrorCode::NullLine, "null projective line");
    }
    let n = aw.mul(&buv)?.sub(&buw.mul(&bvw)?)?;
    let den = nonzero(d1.mul(&d2)?, ErrorCode::NullLine, "null product")?;
    one(w)?.sub(&n.mul(&n)?.div(&den).map_err(|e| as_null(e, ErrorCode::NullLine))?)
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use crate::library::rat::Rat;

    fn v(xs: &[i128]) -> Vec<Rat> {
        xs.iter().map(|&x| Rat::from_int(x)).collect()
    }
    fn r(n: i128, d: i128) -> Rat {
        Rat::ratio(n, d).unwrap()
    }

    /// Suite RT-01.
    #[test]
    fn rt01_triangle() {
        let (a1, a2, a3) = (v(&[0, 0]), v(&[4, 1]), v(&[1, 3]));
        assert_eq!(Q_b(&a2, &a3).unwrap(), Rat::from_int(13));
        assert_eq!(Q_b(&a1, &a3).unwrap(), Rat::from_int(10));
        assert_eq!(Q_b(&a1, &a2).unwrap(), Rat::from_int(17));
        let d12 = v(&[4, 1]);
        let d13 = v(&[1, 3]);
        assert_eq!(s_b(&d12, &d13).unwrap(), r(121, 170));
    }

    /// Spec example 1 / suite CH-05.
    #[test]
    fn ch05_line_spreads() {
        let (l1, l2) = (v(&[1, 2, 0]), v(&[3, -1, 0]));
        let sb = sline_b(&l1, &l2).unwrap();
        let sr = sline_r(&l1, &l2).unwrap();
        let sg = sline_g(&l1, &l2).unwrap();
        assert_eq!((sb, sr, sg), (r(49, 50), r(49, 24), r(49, 24)));
        let inv = |x: Rat| Rat::recip(&x.nz().unwrap()).unwrap();
        assert_eq!(inv(sb).add(inv(sr)).unwrap().add(inv(sg)).unwrap(), Rat::from_int(2));
        // same value from direction vectors
        assert_eq!(s_b(&v(&[2, -1]), &v(&[-1, -3])).unwrap(), r(49, 50));
    }

    #[test]
    fn chromo_identity_and_nulls() {
        for (a, b) in [(v(&[0, 0]), v(&[3, 4])), (vec![r(1, 2), r(-7, 3)], vec![r(-5, 11), r(13, 17)])] {
            let (qb, qr, qg) = (Q_b(&a, &b).unwrap(), Q_r(&a, &b).unwrap(), Q_g(&a, &b).unwrap());
            assert_eq!(qb.square().unwrap(), qr.square().unwrap().add(qg.square().unwrap()).unwrap());
        }
        // RJ-01: [1,1] is null in red geometry; RJ-14: [3,4,5] is a null point.
        assert_eq!(s_r(&v(&[1, 1]), &v(&[2, 3])).unwrap_err().code, ErrorCode::NullLine);
        assert_eq!(q_h(&v(&[3, 4, 5]), &v(&[1, 2, 3])).unwrap_err().code, ErrorCode::NullPoint);
        assert_eq!(s_b(&v(&[1, 0]), &v(&[0, 1])).unwrap(), Rat::ONE);
        assert_eq!(s_b(&v(&[1, 0]), &v(&[1, 1])).unwrap(), r(1, 2));
        assert_eq!(s_b(&v(&[1, 0]), &v(&[5, 0])).unwrap(), Rat::ZERO);
    }

    /// Suite UH-01 (first values).
    #[test]
    fn uh01() {
        let (a1, a2, a3) = (v(&[1, 0, 2]), v(&[1, -1, 3]), v(&[2, 1, 5]));
        assert_eq!(q_h(&a2, &a3).unwrap(), r(-2, 5));
        assert_eq!(join(&a2, &a3).unwrap(), v(&[-8, 1, -3]));
        let (l2, l3) = (join(&a1, &a3).unwrap(), join(&a1, &a2).unwrap());
        assert_eq!(S_h(&l2, &l3).unwrap(), r(3, 4));
    }
}
