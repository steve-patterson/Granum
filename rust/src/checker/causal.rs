//! Independent runner for the Causal Set Theorist's suite
//! (`../tests/causal_sets/causal_set_suite.json`, read-only).
//!
//! Written from KERNEL_SPEC_v0 and the entry fields only (it does not call or
//! port `verify.py`). Every check goes through the crate: kernel `Rel`,
//! `Order`/`StrictOrder` (POCert/SPOCert), `Perm`/`Order2D`, `conv_pair`,
//! `AnyOrder::require_order` (UncertifiedOrder), `Est`/`Bound`; library
//! `orders`, `growth` (sequential growth as a kernel `Process`, run by
//! `kernel::process::run` / `bounded_live`) and `mpoly` (identity).
//!
//! The test fails on any disagreement and prints both outputs.
#![allow(
    clippy::result_large_err,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::panic,
    clippy::type_complexity,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    clippy::too_many_lines,
    dead_code,
    missing_docs
)]

use super::common::{self, *};

use std::collections::BTreeMap;

use crate::kernel::process::bounded_live;
use crate::library::growth::{self, Dynamics, Grow, GrowInput, GrowInvariants, GrowState};

use crate::library::mpoly::{self, Poly, RatFn};
use crate::library::{orders, poly as upoly, rat};
use crate::{
    conv_pair, run, AnyOrder, Bound, Emit, ErrorCode, Est, ExactField, KernelError, NonZero, Order, Order2D,
    Perm, Process, Rat, Rel, StrictOrder,
};

// ----------------------------------------------------------------------------- values

#[derive(Clone)]
#[allow(clippy::large_enum_variant)] // evaluator values are short-lived; boxing would add allocations on the hot path
enum CV {
    Q(Rat),
    B(bool),
    L(Vec<CV>),
    Rel(Rel),
    Ord(Order),
    Strict(StrictOrder),
    Perm(Perm),
    O2(Order2D),
    Est(Est<Rat>),
    EstB(Est<bool, Rat>),
    Bound(Bound<Rat>),
    Tag(&'static str),
    Sym(RatFn<Rat>),
    /// v0.2: an Undetermined comparison (never satisfies a claim; any use is
    /// `EstimateAsExact[undetermined]`).
    Undet,
}

fn undetermined<T>() -> R<T> {
    Err(Fail::K(crate::Tri::Undetermined.holds().err().unwrap_or_else(|| KernelError::new(ErrorCode::EstimateAsExact(None), "undetermined"))))
}

#[derive(Debug)]
pub enum Fail {
    K(KernelError),
    /// A kernel error with a growth-state counterexample.
    KS(KernelError, GrowState),
    /// A suite-format error (not a kernel code).
    F(crate::FormatError),
    U(String),
    M(String),
}

fn state_show(s: &GrowState) -> String {
    let c: Vec<Vec<usize>> = s.pasts.iter().map(|p| growth::mask_list(*p)).collect();
    format!("{{C: {c:?}, ea: {}, eb: {}}}", s.ea, s.eb)
}

fn state_matches(s: &GrowState, j: &J) -> bool {
    let c: Option<Vec<Vec<usize>>> =
        j.get("C").map(|c| c.arr().iter().map(|p| p.arr().iter().filter_map(|x| x.int().map(|v| v as usize)).collect()).collect());
    let mine: Vec<Vec<usize>> = s.pasts.iter().map(|p| growth::mask_list(*p)).collect();
    c.as_ref() == Some(&mine)
        && j.get("ea").and_then(J::int) == Some(s.ea as i128)
        && j.get("eb").and_then(J::int) == Some(s.eb as i128)
}

impl From<KernelError> for Fail {
    fn from(e: KernelError) -> Fail {
        Fail::K(e)
    }
}

pub type R<T> = Result<T, Fail>;

fn m<T>(s: impl Into<String>) -> R<T> {
    Err(Fail::M(s.into()))
}

thread_local! {
    /// Entries checked through the documented legacy `live` mapping.
    static LEGACY_LIVE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn ferr<T>(s: impl Into<String>) -> R<T> {
    Err(Fail::F(crate::FormatError::new(s)))
}

fn kerr<T>(c: ErrorCode, s: impl Into<String>) -> R<T> {
    Err(Fail::K(KernelError::new(c, s)))
}

fn show(v: &CV) -> String {
    match v {
        CV::Q(r) => r.to_string(),
        CV::B(b) => b.to_string(),
        CV::L(xs) => format!("[{}]", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
        CV::Rel(_) => "Rel".into(),
        CV::Ord(o) => format!("Order[{}]", o.n()),
        CV::Strict(_) => "StrictOrder".into(),
        CV::Perm(p) => format!("perm{:?}", p.as_slice()),
        CV::O2(_) => "Order2D".into(),
        CV::Est(e) => format!("Est{{{}, n={}, rule={}}}", e.declassify_for_report(), e.n().value(), e.rule()),
        CV::EstB(e) => format!("Est[Bool]{{{}, n={}}}", e.declassify_for_report(), e.n().value()),
        CV::Bound(_) => "Bound".into(),
        CV::Tag(t) => (*t).into(),
        CV::Sym(s) => s.to_string(),
        CV::Undet => "Undetermined".into(),
    }
}

fn q(i: i128) -> CV {
    CV::Q(Rat::from_int(i))
}

fn rat_of(v: &CV) -> R<Rat> {
    match v {
        CV::Q(r) => Ok(*r),
        CV::Est(_) | CV::EstB(_) => kerr(ErrorCode::EstimateAsExact(None), "an Est used as an exact value"),
        CV::Undet => undetermined(),
        o => m(format!("expected a number, got {}", show(o))),
    }
}

fn int_of(v: &CV) -> R<i128> {
    let r = rat_of(v)?;
    if !r.is_integer() {
        return kerr(ErrorCode::NotInGrain, format!("{r} is not an integer"));
    }
    r.num_i128().ok_or_else(|| Fail::K(KernelError::new(ErrorCode::Overflow, "int_of > i128")))
}

fn nat_of(v: &CV) -> R<usize> {
    usize::try_from(int_of(v)?).map_err(|_| Fail::K(KernelError::new(ErrorCode::NotInGrain, "expected a natural")))
}

fn list_of(v: &CV) -> R<&[CV]> {
    match v {
        CV::L(xs) => Ok(xs),
        o => m(format!("expected a list, got {}", show(o))),
    }
}

fn nats(v: &CV) -> R<Vec<usize>> {
    list_of(v)?.iter().map(nat_of).collect()
}

fn ints(v: &CV) -> R<Vec<i128>> {
    list_of(v)?.iter().map(int_of).collect()
}

fn pairs_of(v: &CV) -> R<Vec<(usize, usize)>> {
    list_of(v)?
        .iter()
        .map(|p| {
            let x = nats(p)?;
            if x.len() != 2 {
                return m("pair expected");
            }
            Ok((x[0], x[1]))
        })
        .collect()
}

fn nat_list(xs: &[usize]) -> CV {
    CV::L(xs.iter().map(|&x| q(x as i128)).collect())
}

fn pair_list(xs: &[(usize, usize)]) -> CV {
    CV::L(xs.iter().map(|&(a, b)| nat_list(&[a, b])).collect())
}

/// The order-kinds rule (spec §7): only a certified reflexive `Order` is accepted.
fn need_order(v: &CV) -> R<&Order> {
    match v {
        CV::Ord(o) => Ok(o),
        CV::Strict(s) => Err(AnyOrder::Strict(s.clone()).require_order().err().map(Fail::K).unwrap_or(Fail::M("strict accepted".into()))),
        CV::Rel(r) => Err(AnyOrder::Uncertified(r.clone()).require_order().err().map(Fail::K).unwrap_or(Fail::M("rel accepted".into()))),
        o => kerr(ErrorCode::UncertifiedOrder, format!("{} is not an Order", show(o))),
    }
}

fn rel_of(v: &CV) -> R<Rel> {
    match v {
        CV::Rel(r) => Ok(r.clone()),
        CV::Ord(o) => Ok(o.relation().clone()),
        CV::Strict(s) => Ok(s.relation().clone()),
        o => m(format!("expected a relation, got {}", show(o))),
    }
}

fn perm_of(v: &CV) -> R<Perm> {
    match v {
        CV::Perm(p) => Ok(p.clone()),
        o => m(format!("expected a perm, got {}", show(o))),
    }
}

fn sym_of(v: &CV) -> R<RatFn<Rat>> {
    match v {
        CV::Sym(s) => Ok(s.clone()),
        CV::Q(r) => Ok(RatFn::poly(Poly::constant(*r))?),
        CV::Est(_) | CV::EstB(_) => kerr(ErrorCode::EstimateAsExact(None), "an Est in an identity"),
        o => m(format!("expected a polynomial, got {}", show(o))),
    }
}

fn fact(n: usize) -> R<Rat> {
    if n > 200 {
        return kerr(ErrorCode::Overflow, format!("fact({n}) exceeds cap 200"));
    }
    let mut r = Rat::ONE;
    for k in 2..=n {
        r = r.mul(Rat::from_int(k as i128))?;
    }
    Ok(r)
}

fn binom(n: usize, k: usize) -> R<Rat> {
    if k > n {
        return Ok(Rat::ZERO);
    }
    Ok(Rat::from_int(i128::try_from(upoly::binom(n as u64, k as u64)?).map_err(|_| Fail::M("binom".into()))?))
}

fn rpow(x: Rat, e: i128) -> R<Rat> {
    let mut base = x;
    let mut exp = e.unsigned_abs();
    let mut r = Rat::ONE;
    while exp > 0 {
        if exp & 1 == 1 {
            r = r.mul(base)?;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(base)?;
        }
    }
    if e < 0 {
        let nz = r.nz().ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, "0^-k")))?;
        r = Rat::recip(&nz)?;
    }
    Ok(r)
}

fn div_rat(a: Rat, b: Rat) -> R<Rat> {
    let nz = b.nz().ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, format!("{a} / 0"))))?;
    Ok(a.div(&nz)?)
}

/// Γ(a/2)/Γ(b/2) for a, b ≥ 1 of the same parity (a finite product).
fn gamma_ratio(a: i128, b: i128) -> R<Rat> {
    if a < 1 || b < 1 || (a - b) % 2 != 0 {
        return m("gamma_ratio needs positive arguments of equal parity");
    }
    let (lo, hi, inv) = if a <= b { (a, b, true) } else { (b, a, false) };
    let mut p = Rat::ONE;
    let mut x = lo;
    while x < hi {
        p = p.mul(Rat::ratio(x, 2)?)?; // Γ(x/2 + 1) = (x/2) Γ(x/2)
        x += 2;
    }
    if inv { div_rat(Rat::ONE, p) } else { Ok(p) }
}

/// Myrheim–Meyer f(d) = d! / (2 ∏_{k=0}^{d−1} (d/2 + k)).
fn mm_f(d: usize) -> R<Rat> {
    let mut p = Rat::ONE;
    for k in 0..d {
        p = p.mul(Rat::ratio(d as i128 + 2 * k as i128, 2)?)?;
    }
    div_rat(fact(d)?, Rat::from_int(2).mul(p)?)
}

fn lightcone(u: &[i128], v: &[i128]) -> R<Order> {
    Ok(orders::lightcone(u, v)?)
}

fn ranks(u: &[i128]) -> Vec<usize> {
    u.iter().map(|x| u.iter().filter(|y| *y < x).count()).collect()
}

// ----------------------------------------------------------------------------- evaluator

fn intern_tag(s: &str) -> &'static str {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    static POOL: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let mut set = POOL.get_or_init(|| Mutex::new(HashSet::new())).lock().unwrap();
    if let Some(&existing) = set.get(s) {
        return existing;
    }
    let leaked: &'static str = Box::leak(s.to_string().into_boxed_str());
    set.insert(leaked);
    leaked
}

struct Ctx {
    env: BTreeMap<String, CV>,
    tags: BTreeMap<String, &'static str>,
    sym_nonzero: Vec<Poly<Rat>>,
    q_lim: Option<crate::BigInt>,
}

impl Ctx {
    fn chk_q(&self, r: Rat) -> R<Rat> {
        if let Some(lim) = self.q_lim {
            if r.num_big().abs() > lim || r.den_big() > lim {
                return kerr(ErrorCode::Overflow, format!("{r} exceeds the domain width"));
            }
        }
        Ok(r)
    }

    fn chk_cv(&self, v: &CV) -> R<()> {
        match v {
            CV::Q(r) => {
                self.chk_q(*r)?;
            }
            CV::L(xs) => {
                for x in xs {
                    self.chk_cv(x)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn eval_str(&self, src: &str) -> R<CV> {
        let e = parse_expr(src).map_err(|s| {
            if s.contains("float") || s.contains("decimal") {
                Fail::K(KernelError::new(ErrorCode::FloatLiteral, s))
            } else {
                Fail::M(s)
            }
        })?;
        self.ev(&e)
    }

    fn ev(&self, e: &E) -> R<CV> {
        match e {
            E::Int(n) => Ok(CV::Q(self.chk_q(Rat::from_int(*n))?)),
            E::Name(n) => {
                if let Some(t) = self.tags.get(n) {
                    return Ok(CV::Tag(t));
                }
                self.env.get(n).cloned().ok_or_else(|| Fail::M(format!("unbound {n}")))
            }
            E::Neg(x) => self.bin('-', &q(0), &self.ev(x)?),
            E::List(xs) => Ok(CV::L(xs.iter().map(|x| self.ev(x)).collect::<R<_>>()?)),
            E::Index(x, k) => list_of(&self.ev(x)?)?.get(*k).cloned().ok_or_else(|| Fail::M("index".into())),
            E::Bin(op, a, b) => {
                let (x, y) = (self.ev(a)?, self.ev(b)?);
                self.bin(*op, &x, &y)
            }
            E::Call(f, args) => {
                let a: Vec<CV> = args.iter().map(|x| self.ev(x)).collect::<R<_>>()?;
                self.call(f, &a)
            }
        }
    }

    fn bin(&self, op: char, x: &CV, y: &CV) -> R<CV> {
        if matches!(x, CV::Undet) || matches!(y, CV::Undet) {
            return undetermined();
        }
        if matches!(x, CV::Est(_) | CV::EstB(_)) || matches!(y, CV::Est(_) | CV::EstB(_)) {
            return kerr(ErrorCode::EstimateAsExact(None), format!("arithmetic `{op}` on an Est"));
        }
        match (x, y) {
            (CV::Q(a), CV::L(v)) | (CV::L(v), CV::Q(a)) if op == '*' => {
                Ok(CV::L(v.iter().map(|e| Ok(CV::Q(self.chk_q(Rat::mul(*a, rat_of(e)?)?)?))).collect::<R<_>>()?))
            }
            (CV::Q(a), CV::Q(b)) => Ok(CV::Q(self.chk_q(match op {
                '+' => Rat::add(*a, *b)?,
                '-' => Rat::sub(*a, *b)?,
                '*' => Rat::mul(*a, *b)?,
                '/' => div_rat(*a, *b)?,
                '^' => {
                    if !b.is_integer() {
                        return m("non-integer exponent");
                    }
                    rpow(*a, b.num_i128().ok_or_else(|| Fail::K(KernelError::new(ErrorCode::Overflow, "exponent > i128")))?)?
                }
                _ => return m(format!("op {op}")),
            })?)),
            (CV::Sym(_), _) | (_, CV::Sym(_)) => {
                let (a, b) = (sym_of(x)?, sym_of(y)?);
                Ok(CV::Sym(match op {
                    '+' => a.add(&b)?,
                    '-' => a.sub(&b)?,
                    '*' => a.mul(&b)?,
                    '/' => {
                        let nz = NonZero::new(b.clone()).ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, "÷ 0")))?;
                        crate::library::mpoly::nz_derive(b.num(), crate::library::mpoly::NzDomain::Q, &self.sym_nonzero, &[])?;
                        a.div(&nz)?
                    }
                    '^' => {
                        let n = int_of(y)?;
                        let exp = n.unsigned_abs();
                        if exp > 1024 {
                            return kerr(ErrorCode::Overflow, format!("symbolic exponent {n} exceeds cap 1024"));
                        }
                        let mut base = if n >= 0 {
                            a
                        } else {
                            let nz = NonZero::new(a.clone()).ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, "0^-k")))?;
                            crate::library::mpoly::nz_derive(a.num(), crate::library::mpoly::NzDomain::Q, &self.sym_nonzero, &[])?;
                            RatFn::from_int(&(), 1)?.div(&nz)?
                        };
                        let mut r = RatFn::from_int(&(), 1)?;
                        let mut e = exp;
                        while e > 0 {
                            if e & 1 == 1 {
                                r = r.mul(&base)?;
                            }
                            e >>= 1;
                            if e > 0 {
                                base = base.mul(&base)?;
                            }
                        }
                        r
                    }
                    _ => return m(format!("op {op}")),
                }))
            }
            _ => m(format!("op {op} on {} and {}", show(x), show(y))),
        }
    }

    fn tag_of(&self, v: &CV) -> R<&'static str> {
        match v {
            CV::Tag(t) => Ok(*t),
            o => m(format!("expected a tag, got {}", show(o))),
        }
    }

    fn call(&self, f: &str, a: &[CV]) -> R<CV> {
        let arg = |i: usize| a.get(i).ok_or_else(|| Fail::M(format!("{f}: missing argument {i}")));
        let ord = |i: usize| need_order(arg(i)?);
        Ok(match f {
            // relations and certified orders
            "refl_rel" | "rel" => {
                let n = nat_of(arg(0)?)?;
                let mut r = if f == "refl_rel" { Rel::identity(n) } else { Rel::empty(n) };
                for (x, y) in pairs_of(arg(1)?)? {
                    r.insert(x, y)?;
                }
                CV::Rel(r)
            }
            "rel_rows" => {
                let rows: Vec<Vec<bool>> = list_of(arg(0)?)?.iter().map(|r| Ok(ints(r)?.iter().map(|&b| b != 0).collect())).collect::<R<_>>()?;
                CV::Rel(Rel::from_matrix(&rows)?)
            }
            "closure" => CV::Rel(rel_of(arg(0)?)?.closure()),
            "order" => match arg(0)? {
                CV::Ord(o) => CV::Ord(o.clone()),
                CV::Strict(_) => return kerr(ErrorCode::UncertifiedOrder, "order() of a StrictOrder: use to_reflexive"),
                r => CV::Ord(Order::order(rel_of(r)?)?),
            },
            "strict_order" => CV::Strict(StrictOrder::strict_order(rel_of(arg(0)?)?)?),
            "to_strict" => CV::Strict(ord(0)?.to_strict()),
            "to_reflexive" => match arg(0)? {
                CV::Strict(s) => CV::Ord(s.to_reflexive()),
                o => return kerr(ErrorCode::UncertifiedOrder, format!("to_reflexive expects a StrictOrder, got {}", show(o))),
            },
            "conv_pair" => {
                let CV::Strict(s) = arg(1)? else { return kerr(ErrorCode::UncertifiedOrder, "conv_pair needs a StrictOrder") };
                conv_pair(ord(0)?, s)?;
                CV::B(true)
            }
            "rel_is_order" => CV::B(Order::order(rel_of(arg(0)?)?).is_ok()),
            "top_maximal" => {
                let r = rel_of(arg(0)?)?;
                let n = r.n();
                CV::B(n == 0 || (0..n - 1).all(|j| !r.get(n - 1, j).unwrap_or(true)))
            }
            // §4.1 (v0.1.1): the newest element n−1 is above every other element; false when n = 0.
            "newborn_is_post" => {
                let r = rel_of(arg(0)?)?;
                let n = r.n();
                CV::B(n > 0 && (0..n - 1).all(|j| r.get(j, n - 1).unwrap_or(false)))
            }
            "natural_rel" => {
                let r = rel_of(arg(0)?)?;
                let n = r.n();
                CV::B((0..n).all(|i| (0..i).all(|j| !r.get(i, j).unwrap_or(true))))
            }
            // §4.1: R has at least as many elements as R_prev, and every old element
            // keeps exactly its old past: no old relation changes and no new element
            // enters an old past.
            "pasts_unchanged" => {
                let (old, new) = (rel_of(arg(0)?)?, rel_of(arg(1)?)?);
                let (n, n2) = (old.n(), new.n());
                let old_same = (0..n).all(|i| (0..n).all(|j| old.get(i, j).ok() == new.get(i, j).ok()));
                let no_new_below_old = (n..n2).all(|i| (0..n).all(|j| !new.get(i, j).unwrap_or(true)));
                CV::B(n2 >= n && old_same && no_new_below_old)
            }
            "is_strict" => CV::B(matches!(arg(0)?, CV::Strict(_))),
            "is_order" => CV::B(matches!(arg(0)?, CV::Ord(_))),
            "eq_rel" => CV::B(rel_of(arg(0)?)? == rel_of(arg(1)?)?),
            "pairs" => match arg(0)? {
                CV::Strict(s) => {
                    let r = s.relation();
                    let n = r.n();
                    let ps: Vec<(usize, usize)> =
                        (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).filter(|&(x, y)| r.get(x, y).unwrap_or(false)).collect();
                    pair_list(&ps)
                }
                _ => pair_list(&orders::pairs(ord(0)?)),
            },
            "nrel" | "comparable_pairs" => q(orders::pairs(ord(0)?).len() as i128),
            "links" => pair_list(&orders::links(ord(0)?)?),
            "nlinks" => q(orders::links(ord(0)?)?.len() as i128),
            "reduction" => {
                let p = ord(0)?;
                let mut r = Rel::identity(p.n());
                for (x, y) in orders::links(p)? {
                    r.insert(x, y)?;
                }
                CV::Rel(r)
            }
            "interval" => {
                let s = orders::interior(ord(0)?, nat_of(arg(1)?)?, nat_of(arg(2)?)?)?;
                nat_list(&s.iter().collect::<Vec<_>>())
            }
            "icard" => q(orders::interior(ord(0)?, nat_of(arg(1)?)?, nat_of(arg(2)?)?)?.len() as i128),
            "height" => q(ord(0)?.height()?.value() as i128),
            "width" => q(orders::width(ord(0)?) as i128),
            "size" => q(ord(0)?.n() as i128),
            "chain_cover" => {
                let parts: Vec<Vec<usize>> = list_of(arg(1)?)?.iter().map(nats).collect::<R<_>>()?;
                q(orders::chain_cover(ord(0)?, &parts)? as i128)
            }
            "antichain_partition" => {
                let parts: Vec<Vec<usize>> = list_of(arg(1)?)?.iter().map(nats).collect::<R<_>>()?;
                q(orders::antichain_partition(ord(0)?, &parts)? as i128)
            }
            "minimal" => nat_list(&orders::minimal(ord(0)?)),
            "maximal" => nat_list(&orders::maximal(ord(0)?)),
            "max_antichains" => CV::L(orders::max_antichains(ord(0)?)?.iter().map(|a| nat_list(a)).collect()),
            "n_linext" => q(orders::n_linext(ord(0)?)? as i128),
            "nat_label" => {
                orders::nat_label(ord(0)?, &nats(arg(1)?)?)?;
                CV::B(true)
            }
            "exists_linext" => {
                orders::exists_linext(ord(0)?, &nats(arg(1)?)?)?;
                CV::B(true)
            }
            "aut_cert" => {
                let ps: Vec<Vec<usize>> = list_of(arg(1)?)?.iter().map(nats).collect::<R<_>>()?;
                q(orders::aut_cert(ord(0)?, &ps)? as i128)
            }
            "aut_count" => q(orders::aut_count(ord(0)?)? as i128),
            "ordering_fraction" => CV::Q(orders::ordering_fraction(ord(0)?)?),
            "nint" => q(orders::nint(ord(0)?, nat_of(arg(1)?)?)? as i128),
            "bd_action" => q(orders::bd_action(ord(0)?)?),
            "reverse" => CV::Ord(orders::reverse(ord(0)?)?),
            // permutations and 2D orders
            "perm" => CV::Perm(Perm::new(nats(arg(0)?)?)?),
            "perm_reverse" => {
                let p = perm_of(arg(0)?)?;
                let n = p.n();
                CV::Perm(Perm::new(p.as_slice().iter().map(|&x| n - 1 - x).collect())?)
            }
            "order2d" => CV::O2(Order2D::new(perm_of(arg(0)?)?, perm_of(arg(1)?)?)?),
            "to_order" => match arg(0)? {
                CV::O2(o) => CV::Ord(o.to_order()?),
                o => return m(format!("to_order expects an Order2D, got {}", show(o))),
            },
            "is_2d" => CV::B(growth::is_2d(ord(0)?)?),
            "count_2d" => {
                let mut seen = std::collections::BTreeSet::new();
                growth::for_all_2d(nat_of(arg(0)?)?, |o| {
                    seen.insert(format!("{:?}", o.relation()));
                    Ok(())
                })?;
                q(seen.len() as i128)
            }
            "avg_of_2d" => {
                let (mut sum, mut cnt) = (Rat::ZERO, 0i128);
                growth::for_all_2d(nat_of(arg(0)?)?, |o| {
                    sum = sum.add(orders::ordering_fraction(o)?)?;
                    cnt += 1;
                    Ok(())
                })?;
                CV::Q(div_rat(sum, Rat::from_int(cnt))?)
            }
            "lightcone" => CV::Ord(lightcone(&ints(arg(0)?)?, &ints(arg(1)?)?)?),
            "mono" => {
                let (u, v) = (ints(arg(0)?)?, ints(arg(1)?)?);
                CV::B(u.len() == v.len() && (0..u.len()).all(|i| (0..u.len()).all(|j| (u[i] < u[j]) == (v[i] < v[j]))))
            }
            "vpoly" => {
                let (u, c) = (ints(arg(0)?)?, ints(arg(1)?)?);
                let mut out = Vec::new();
                for x in u {
                    let mut acc = Rat::ZERO;
                    for (k, ck) in c.iter().enumerate() {
                        acc = acc.add(Rat::from_int(*ck).mul(rpow(Rat::from_int(x), k as i128)?)?)?;
                    }
                    out.push(CV::Q(acc));
                }
                CV::L(out)
            }
            "vpow2" => CV::L(ints(arg(0)?)?.iter().map(|&x| Ok(CV::Q(rpow(Rat::from_int(2), x)?))).collect::<R<_>>()?),
            "ranks" => nat_list(&ranks(&ints(arg(0)?)?)),
            // enumerations
            "count_labeled" => q(growth::labelled_posets(nat_of(arg(0)?)?)?.len() as i128),
            "count_natural" => q(growth::natural_causets(nat_of(arg(0)?)?)?.len() as i128),
            "count_unlabeled" => {
                let mut seen = std::collections::BTreeSet::new();
                for d in growth::labelled_posets(nat_of(arg(0)?)?)? {
                    seen.insert(growth::canonical(&growth::order_of(&d)?)?);
                }
                q(seen.len() as i128)
            }
            "class_sums" => {
                let (c, a, b) = growth::class_sums(nat_of(arg(0)?)?)?;
                CV::L(vec![q(c as i128), q(a as i128), q(b as i128)])
            }
            // Myrheim–Meyer and growth dynamics
            "mm_f" => CV::Q(mm_f(nat_of(arg(0)?)?)?),
            "gamma_ratio" => CV::Q(gamma_ratio(int_of(arg(0)?)?, int_of(arg(1)?)?)?),
            "mm_f_gamma" => {
                let d = nat_of(arg(0)?)?;
                CV::Q(div_rat(fact(d)?.mul(gamma_ratio(d as i128, 3 * d as i128)?)?, Rat::from_int(2))?)
            }
            "eq12_vs_eq6" => {
                let p = rat_of(arg(0)?)?;
                let nmax = nat_of(arg(1)?)? as u64;
                let qq = Rat::ONE.sub(p)?;
                let ratio = div_rat(p, qq)?;
                let t: Vec<Rat> = (0..=nmax as i128).map(|k| rpow(ratio, k)).collect::<R<_>>()?;
                let mut equal = 0i128;
                for n in 0..=nmax {
                    let mut triples = vec![(0u64, 0u64)];
                    for varpi in 1..=n {
                        for mm in 1..=varpi {
                            triples.push((varpi, mm));
                        }
                    }
                    for (varpi, mm) in triples {
                        let a = growth::transition(&Dynamics::Csg(t.clone()), n, varpi, mm)?;
                        let b = growth::transition(&Dynamics::Percolation(p), n, varpi, mm)?;
                        if a == b {
                            equal += 1;
                        } else {
                            return m(format!("eq12 ≠ eq6 at (n={n}, ϖ={varpi}, m={mm}): {a} vs {b}"));
                        }
                    }
                }
                q(equal)
            }
            "prob" => {
                let r = rat_of(arg(0)?)?;
                if r < Rat::ZERO || r > Rat::ONE {
                    return kerr(ErrorCode::NotInGrain, format!("probability {r} outside [0,1]"));
                }
                CV::Q(r)
            }
            "fact" => CV::Q(fact(nat_of(arg(0)?)?)?),
            "binom" => CV::Q(binom(nat_of(arg(0)?)?, nat_of(arg(1)?)?)?),
            // estimates
            "estimator" => {
                let name = self.tag_of(arg(0)?)?;
                let r = rat_of(arg(1)?)?;
                if spec_v02_shapes() {
                    // v0.2 (A4.3): the half-width comes from the registry entry only;
                    // estimator(name, r) with any other arity is refused by the format check.
                    if a.len() != 2 {
                        return ferr("estimator takes (name, r) (v0.2 A4.3: a bound written in a claim is not a certificate)");
                    }
                    match crate::library::estreg::lookup(name) {
                        Some(entry) => CV::Bound(entry.bound(&[r])?),
                        None => return m(format!("unknown estimator {name} (not in the registry)")),
                    }
                } else {
                    match name {
                        "bernoulli" => CV::Bound(rat::bernoulli(r)?),
                        other => return m(format!("unknown estimator {other}")),
                    }
                }
            }
            "bound_interval" => CV::Bound(Bound::Interval { lo: rat_of(arg(0)?)?, hi: rat_of(arg(1)?)? }),
            "est" => {
                let v = rat_of(arg(0)?)?;
                let n = u64::try_from(int_of(arg(1)?)?).map_err(|_| Fail::K(KernelError::new(ErrorCode::NotInGrain, "n")))?;
                let (bound, rule) = match a.len() {
                    3 => (None, self.tag_of(arg(2)?)?),
                    4 => match arg(2)? {
                        CV::Bound(b) => (Some(b.clone()), self.tag_of(arg(3)?)?),
                        o => return m(format!("est: bound expected, got {}", show(o))),
                    },
                    _ => return m("est takes 3 or 4 arguments"),
                };
                CV::Est(Est::from_parts(v, n, bound, rule)?)
            }
            "exact_est" => CV::Est(Est::exact(rat_of(arg(0)?)?)),
            "est_le" if !spec_v02_shapes() => match (arg(0)?, arg(1)?) {
                (CV::Est(e), x) => CV::EstB(e.le_exact(&rat_of(x)?)?),
                (x, CV::Est(e)) => CV::EstB(e.ge_exact(&rat_of(x)?)?),
                _ => return m("est_le needs one Est"),
            },
            "eq_exact" | "count" => {
                if a.iter().any(|x| matches!(x, CV::Est(_) | CV::EstB(_))) {
                    return kerr(ErrorCode::EstimateAsExact(None), format!("{f} on an Est"));
                }
                match f {
                    "count" => CV::Q(rat_of(arg(0)?)?),
                    _ => CV::B(rat_of(arg(0)?)? == rat_of(arg(1)?)?),
                }
            }
            // v0.2: one comparison path; exact = Est with half-width 0; three outcomes
            "le" | "lt" | "eq" if spec_v02_shapes() => {
                if a.len() != 2 {
                    return ferr(format!("{f} takes two arguments, got {} (v0.2 A4.4)", a.len()));
                }
                use crate::library::estcmp::{self, Span};
                let span = |v: &CV| -> R<Span> {
                    match v {
                        CV::Est(e) => Ok(Span::of_est(e)?),
                        CV::EstB(_) => kerr(ErrorCode::EstimateAsExact(None), format!("{f}: an Est[Bool] is not comparable")),
                        CV::Undet => undetermined(),
                        x => Ok(Span::exact(rat_of(x)?)),
                    }
                };
                let (x, y) = (span(arg(0)?)?, span(arg(1)?)?);
                let t = match f {
                    "le" => estcmp::le(&x, &y)?,
                    "lt" => estcmp::lt(&x, &y)?,
                    _ => estcmp::eq(&x, &y)?,
                };
                match t {
                    crate::Tri::True => CV::B(true),
                    crate::Tri::False => CV::B(false),
                    // never satisfies an expected value: EstimateAsExact[undetermined] on use
                    crate::Tri::Undetermined => CV::Undet,
                }
            }
            "est_le" if spec_v02_shapes() => return ferr("est_le is retired in v0.2 (no alias; the migrator rewrites it to le)"),
            // spec-owner ruling: the v0.2 vocabulary is exactly le, lt, eq. `ge`/`gt` are
            // normally refused before evaluation by `closed_objects`; this is the backstop.
            "ge" | "gt" if spec_v02_shapes() => return ferr(format!("{f} is not a v0.2 built-in (comparisons are le, lt, eq; the migrator swaps the arguments)")),
            other => return m(format!("unknown function {other}")),
        })
    }
}

// ----------------------------------------------------------------------------- comparisons

fn jrat(j: &J) -> Option<Rat> {
    match j {
        J::Num(s) | J::Str(s) => match s.split_once('/') {
            Some((a, b)) => {
                let num = crate::BigInt::from_decimal(a.trim()).ok()?;
                let den = crate::BigInt::from_decimal(b.trim()).ok()?;
                Rat::ratio_big(num, den).ok()
            }
            None => crate::BigInt::from_decimal(s.trim()).ok().map(Rat::from_bigint),
        },
        _ => None,
    }
}

fn jshow(j: &J) -> String {
    match j {
        J::Null => "null".into(),
        J::Bool(b) => b.to_string(),
        J::Num(s) => s.clone(),
        J::Str(s) => format!("{s:?}"),
        J::Arr(a) => format!("[{}]", a.iter().map(jshow).collect::<Vec<_>>().join(", ")),
        J::Obj(o) => format!("{{{}}}", o.iter().map(|(k, v)| format!("{k}: {}", jshow(v))).collect::<Vec<_>>().join(", ")),
    }
}

fn same(v: &CV, j: &J) -> bool {
    match (v, j) {
        (CV::B(b), J::Bool(c)) => b == c,
        (CV::Q(r), _) => jrat(j) == Some(*r),
        (CV::L(xs), J::Arr(ys)) => xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y)),
        _ => false,
    }
}

fn check_bound(b: &Bound<Rat>, j: &J) -> bool {
    match b {
        Bound::Interval { lo, hi } => {
            let iv = j.get("interval").map(J::arr).unwrap_or(&[]);
            iv.len() == 2 && jrat(&iv[0]) == Some(*lo) && jrat(&iv[1]) == Some(*hi)
        }
        Bound::Estimator(eb) => {
            j.get("estimator").map(J::str) == Some(eb.name()) && j.get("value").and_then(jrat) == Some(*eb.value())
        }
    }
}

/// v0.2 record `{est: {est, n, bound: [lo, hi] | {estimator, params: {r}}}, estimator: rule}`.
/// The crate's bernoulli bound value is the variance r(1−r), derived from params.r.
fn check_est_v02(v: &CV, j: &J) -> Result<(), String> {
    let CV::Est(e) = v else { return Err(format!("got {} (not an Est)", show(v))) };
    let inner = j.get("est").ok_or("record needs est")?;
    let bound_ok = match (e.bound(), inner.get("bound")) {
        (Bound::Interval { lo, hi }, Some(J::Arr(iv))) => iv.len() == 2 && jrat(&iv[0]) == Some(*lo) && jrat(&iv[1]) == Some(*hi),
        (Bound::Estimator(eb), Some(b @ J::Obj(_))) => {
            // the record names a registry entry and its params; the crate's value is the
            // entry's value for those params (bernoulli: the variance r(1−r), not a bound)
            let name = eb.name();
            let value = *eb.value();
            b.get("estimator").map(J::str) == Some(name)
                && crate::library::estreg::lookup(name).is_some_and(|entry| {
                    let ps: Option<Vec<Rat>> = entry.params().iter().map(|p| b.get("params").and_then(|q| q.get(p)).and_then(jrat)).collect();
                    ps.and_then(|ps| entry.bound(&ps).ok())
                        .is_some_and(|b2| matches!(b2, Bound::Estimator(eb2) if *eb2.value() == value))
                })
        }
        _ => false,
    };
    let ok = inner.get("est").and_then(jrat) == Some(*e.declassify_for_report())
        && inner.get("n").and_then(J::int) == Some(e.n().value() as i128)
        && j.get("estimator").map(J::str) == Some(e.rule())
        && bound_ok;
    if ok { Ok(()) } else { Err(format!("got {}", show(v))) }
}

fn check_est(v: &CV, j: &J) -> Result<(), String> {
    if spec_v02_shapes() {
        return check_est_v02(v, j);
    }
    let n_ok = |n: u128| j.get("n").and_then(J::int) == Some(n as i128);
    let rule_ok = |r: &str| j.get("rule").map(J::str) == Some(r);
    let ok = match v {
        CV::Est(e) => {
            jrat(j.get("value").unwrap_or(&J::Null)) == Some(*e.declassify_for_report())
                && n_ok(e.n().value())
                && rule_ok(e.rule())
                && j.get("bound").is_some_and(|b| check_bound(e.bound(), b))
        }
        CV::EstB(e) => {
            matches!(j.get("value"), Some(J::Bool(b)) if b == e.declassify_for_report())
                && n_ok(e.n().value())
                && rule_ok(e.rule())
                && j.get("bound").is_some_and(|b| check_bound(e.bound(), b))
        }
        _ => false,
    };
    if ok { Ok(()) } else { Err(format!("got {}", show(v))) }
}

// ----------------------------------------------------------------------------- methods

fn new_ctx(c: &J) -> R<Ctx> {
    let mut cx = Ctx { env: BTreeMap::new(), tags: BTreeMap::new(), sym_nonzero: Vec::new(), q_lim: None };
    for (k, v) in c.get("tags").map(J::obj).unwrap_or(&[]) {
        cx.tags.insert(k.clone(), intern_tag(v.str()));
    }
    for (k, v) in c.get("inputs").map(J::obj).unwrap_or(&[]) {
        cx.env.insert(k.clone(), jval(v)?);
    }
    Ok(cx)
}

fn jval(v: &J) -> R<CV> {
    match v {
        J::Arr(xs) => Ok(CV::L(xs.iter().map(jval).collect::<R<_>>()?)),
        J::Bool(b) => Ok(CV::B(*b)),
        _ => jrat(v).map(CV::Q).ok_or_else(|| Fail::M(format!("bad literal {}", jshow(v)))),
    }
}

fn run_lets(cx: &mut Ctx, c: &J) -> R<()> {
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let pair = l.arr();
        if pair.len() != 2 {
            return ferr("let entry must be a [name, expr] pair");
        }
        let (name, src) = (pair[0].str().to_string(), pair[1].str());
        let v = cx.eval_str(src)?;
        cx.env.insert(name, v);
    }
    Ok(())
}

fn check_expect(cx: &Ctx, c: &J) -> R<()> {
    for (k, want) in c.get("expect").map(J::obj).unwrap_or(&[]) {
        let got = cx.env.get(k).ok_or_else(|| Fail::M(format!("{k} not computed")))?;
        if matches!(got, CV::Undet) {
            return undetermined();
        }
        if !same(got, want) {
            return m(format!("{k}: crate = {}, suite = {}", show(got), jshow(want)));
        }
    }
    for k in c.get("expect_exact").map(J::arr).unwrap_or(&[]) {
        match cx.env.get(k.str()) {
            Some(CV::Undet) => return undetermined(),
            Some(CV::Est(_) | CV::EstB(_)) | None => return m(format!("{} should be exact", k.str())),
            _ => {}
        }
    }
    for (k, want) in c.get("expect_est").map(J::obj).unwrap_or(&[]) {
        let got = cx.env.get(k).ok_or_else(|| Fail::M(format!("{k} not computed")))?;
        check_est(got, want).map_err(|g| Fail::M(format!("{k}: crate {g}, suite {}", jshow(want))))?;
    }
    Ok(())
}

fn m_compute(c: &J) -> R<()> {
    let mut q_lim = None;
    if let Some(d) = c.get("domain") {
        let g = d.get("grain").map(J::str).unwrap_or("Q");
        if g != "Q" {
            return Err(Fail::U(format!("causal evaluator only supports Q, not domain {}", jshow(d))));
        }
        if let Some(wj) = d.get("width") {
            let J::Num(raw) = wj else {
                return ferr("domain.width must be an integer");
            };
            let Some(w_i) = wj.int() else {
                return kerr(ErrorCode::Overflow, format!("domain.width {raw} exceeds integer range"));
            };
            if w_i > 1024 {
                return Err(Fail::U(format!("domain width {w_i} > 1024 exceeds BigInt ceiling")));
            }
            let w32 = u32::try_from(w_i)
                .map_err(|_| Fail::K(KernelError::new(ErrorCode::WidthMismatch, format!("width {w_i} out of range"))))?;
            q_lim = Some(crate::BigInt::signed_limit(w32)?);
        }
    }
    for key in ["nonzero", "certificate", "types", "defs", "decimal", "inverse_witness"] {
        if c.get(key).is_some() {
            return Err(Fail::U(format!("causal compute does not support algebra field '{key}'")));
        }
    }
    let mut cx = new_ctx(c)?;
    cx.q_lim = q_lim;
    for v in cx.env.values() {
        cx.chk_cv(v)?;
    }
    run_lets(&mut cx, c)?;
    for v in cx.env.values() {
        cx.chk_cv(v)?;
    }
    check_expect(&cx, c)
}

fn slot_fail(e: common::SlotErr) -> Fail {
    match e {
        common::SlotErr::Kernel(k) => Fail::K(k),
        common::SlotErr::Unsupported(u) => Fail::U(u),
        common::SlotErr::Format(f) => Fail::F(crate::FormatError::new(f)),
    }
}

/// v0.2 `order`: slot R (bare matrix | construct; reflexive, or strict with
/// `strict: true`), optional `strict_form` (bare matrix | {construct}; strict
/// slot, path `order.strict_form`, OQ-C8). The sealed order is
/// bound as `R` for `let`/`expect` (reserved in this form).
fn m_order_v02(c: &J) -> R<()> {
    let mut cx = new_ctx(c)?;
    let strict = matches!(c.get("strict"), Some(J::Bool(true)));
    let sf = c.get("strict_form");
    let (sf_lit, sf_k) = match sf {
        Some(J::Obj(_)) => (None, sf.and_then(|x| x.get("construct"))),
        other => (other, None),
    };
    common::precheck_slot(c.get("R"), c.get("construct"), strict, "order.R").map_err(slot_fail)?;
    if sf.is_some() {
        common::precheck_slot(sf_lit, sf_k, true, "order.strict_form").map_err(slot_fail)?;
    }
    let o = common::fill_slot(c.get("R"), c.get("construct"), strict, "order.R").map_err(slot_fail)?;
    let v = match o {
        common::Sealed::Order(p) => {
            if sf.is_some() {
                let common::Sealed::Strict(s) = common::fill_slot(sf_lit, sf_k, true, "order.strict_form").map_err(slot_fail)? else {
                    return kerr(ErrorCode::KindMismatch, "order.strict_form: takes a StrictOrder");
                };
                conv_pair(&p, &s)?;
            }
            CV::Ord(p)
        }
        common::Sealed::Strict(s) => {
            if sf.is_some() {
                return m("strict_form is for reflexive orders");
            }
            CV::Strict(s)
        }
    };
    cx.env.insert("R".into(), v);
    run_lets(&mut cx, c)?;
    check_expect(&cx, c)
}

fn m_order(c: &J) -> R<()> {
    if spec_v02_shapes() {
        return m_order_v02(c);
    }
    let mut cx = new_ctx(c)?;
    let p = if let Some(pp) = c.get("perm2d") {
        let rows = pp.arr();
        if rows.len() != 2 {
            return ferr("perm2d must be a 2-element array [sigma, tau]");
        }
        let mut ps = Vec::with_capacity(2);
        for r in rows {
            let mut perm = Vec::new();
            for x in r.arr() {
                let xi = x.int().ok_or_else(|| Fail::F(crate::FormatError::new("perm2d entry must be an integer")))?;
                let xu = usize::try_from(xi).map_err(|_| Fail::F(crate::FormatError::new("perm2d entry must be >= 0")))?;
                perm.push(xu);
            }
            ps.push(perm);
        }
        Order2D::new(Perm::new(ps[0].clone())?, Perm::new(ps[1].clone())?)?.to_order()?
    } else {
        let r = match c.get("R").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'R'")))? {
            J::Str(s) => rel_of(&cx.eval_str(s)?)?,
            J::Arr(rows) => {
                let mut m = Vec::with_capacity(rows.len());
                for row in rows {
                    let J::Arr(cells) = row else { return ferr("R matrix row must be an array") };
                    let mut rr = Vec::with_capacity(cells.len());
                    for x in cells {
                        match x {
                            J::Num(_) if x.int() == Some(0) => rr.push(false),
                            J::Num(_) if x.int() == Some(1) => rr.push(true),
                            _ => return ferr("R matrix entries must be 0 or 1"),
                        }
                    }
                    m.push(rr);
                }
                Rel::from_matrix(&m)?
            }
            _ => return ferr("bad R"),
        };
        if matches!(c.get("strict"), Some(J::Bool(true))) {
            StrictOrder::strict_order(r)?;
            return Ok(());
        }
        Order::order(r)?
    };
    if let Some(sf) = c.get("strict_form") {
        let s = match cx.eval_str(sf.str())? {
            CV::Strict(s) => s,
            o => return m(format!("strict_form is not a StrictOrder: {}", show(&o))),
        };
        conv_pair(&p, &s)?;
    }
    cx.env.insert("P".into(), CV::Ord(p));
    run_lets(&mut cx, c)?;
    check_expect(&cx, c)
}

fn m_identity(c: &J) -> R<()> {
    for key in ["certificate", "field_p", "truncate", "series"] {
        if c.get(key).is_some() {
            return Err(Fail::U(format!("causal identity does not support algebra field '{key}'")));
        }
    }
    let Some(J::Arr(claims)) = c.get("claims") else {
        return ferr("identity: 'claims' must be a non-empty array of [lhs, rhs] pairs");
    };
    if claims.is_empty() {
        return ferr("identity: 'claims' must be non-empty");
    }
    let mut cx = new_ctx(c)?;
    for (i, v) in c.get("vars").map(J::arr).unwrap_or(&[]).iter().enumerate() {
        cx.env.insert(v.str().to_string(), CV::Sym(RatFn::poly(Poly::var(&(), i)?)?));
    }
    let mut deferred_nz: Vec<&str> = Vec::new();
    for h in c.get("nonzero").map(J::arr).unwrap_or(&[]) {
        match cx.eval_str(h.str()) {
            Ok(v) => {
                let rf = sym_of(&v)?;
                if rf.num().is_zero_poly() {
                    return Err(Fail::K(KernelError::new(ErrorCode::DivisionByZero, format!("nonzero hypothesis {} is identically zero", h.str()))));
                }
                cx.sym_nonzero.push(rf.num().clone());
            }
            Err(Fail::M(_)) => deferred_nz.push(h.str()),
            Err(e) => return Err(e),
        }
    }
    run_lets(&mut cx, c)?;
    for hs in deferred_nz {
        let rf = sym_of(&cx.eval_str(hs)?)?;
        if rf.num().is_zero_poly() {
            return Err(Fail::K(KernelError::new(ErrorCode::DivisionByZero, format!("nonzero hypothesis {hs} is identically zero"))));
        }
        cx.sym_nonzero.push(rf.num().clone());
    }
    for cl in claims {
        let J::Arr(pair) = cl else {
            return ferr("identity: each claim must be a [lhs, rhs] pair");
        };
        if pair.len() != 2 {
            return ferr("identity: each claim must be a [lhs, rhs] pair");
        }
        let (l, r) = (sym_of(&cx.eval_str(pair[0].str())?)?, sym_of(&cx.eval_str(pair[1].str())?)?);
        mpoly::identity(&l, &r)?;
    }
    Ok(())
}

/// The suite's growth process: the library `Grow` plus declared zero-form
/// invariants (`{"zero": expr}`), evaluated with `P`, `k`, `ea`, `eb` bound.
/// The closed list of built-in decidable predicates usable in `holds`.
const HOLDS: [&str; 5] = ["rel_is_order", "top_maximal", "pasts_unchanged", "natural_rel", "newborn_is_post"];

struct SuiteGrow {
    g: Grow,
    preds: Vec<Pred>,
}

/// An inline predicate invariant (spec §4.1): conjunction of `holds` (boolean
/// expressions), `zero` (= 0) and `nonzero` (≠ 0) parts, evaluated with the
/// state bound as `R` (reflexive relation), `R_prev`, `P` (the order, if `R` is
/// one; else the bare relation, so order functions raise UncertifiedOrder),
/// `k`, `ea`, `eb`. Any evaluation error counts as "does not hold".
struct Pred {
    /// `"over": "step"`: a relation between consecutive states; not checked on the start state.
    over_step: bool,
    holds: Vec<String>,
    zero: Vec<String>,
    nonzero: Vec<String>,
}

fn state_ctx(s: &GrowState) -> R<Ctx> {
    let mut cx = Ctx { env: BTreeMap::new(), tags: BTreeMap::new(), sym_nonzero: Vec::new(), q_lim: None };
    let r = s.relation()?;
    cx.env.insert("P".into(), Order::order(r.clone()).map(CV::Ord).unwrap_or(CV::Rel(r.clone())));
    cx.env.insert("R".into(), CV::Rel(r));
    cx.env.insert("R_prev".into(), CV::Rel(s.previous().relation()?));
    cx.env.insert("k".into(), q(s.k() as i128));
    cx.env.insert("ea".into(), q(s.ea as i128));
    cx.env.insert("eb".into(), q(s.eb as i128));
    Ok(cx)
}

impl Pred {
    fn holds(&self, s: &GrowState) -> R<bool> {
        let cx = state_ctx(s)?;
        for h in &self.holds {
            if !matches!(cx.eval_str(h)?, CV::B(true)) {
                return Ok(false);
            }
        }
        for z in &self.zero {
            if rat_of(&cx.eval_str(z)?)? != Rat::ZERO {
                return Ok(false);
            }
        }
        for z in &self.nonzero {
            if rat_of(&cx.eval_str(z)?)? == Rat::ZERO {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl Process for SuiteGrow {
    type State = GrowState;
    type Input = GrowInput;
    type Out = growth::GrowOut;
    type Wide = usize;
    fn init(&self) -> GrowState {
        self.g.init()
    }
    fn step(&self, s: GrowState, i: &GrowInput) -> (GrowState, Emit<growth::GrowOut, usize>) {
        self.g.step(s, i)
    }
    fn invariant(&self, s: &GrowState) -> bool {
        let start = s.pasts == self.g.start.pasts;
        self.g.invariant(s) && self.preds.iter().all(|p| (p.over_step && start) || p.holds(s).unwrap_or(false))
    }
    fn precondition(&self, s: &GrowState, i: &GrowInput) -> bool {
        self.g.precondition(s, i)
    }
}

fn dynamics(c: &J) -> R<Option<Dynamics>> {
    let Some(d) = c.get("dynamics") else { return Ok(None) };
    Ok(Some(match d.get("kind").map(J::str) {
        Some("percolation") => {
            let pj = d.get("p").ok_or_else(|| Fail::F(crate::FormatError::new("percolation dynamics missing 'p'")))?;
            let p = jrat(pj).ok_or_else(|| Fail::F(crate::FormatError::new("percolation 'p' must be a rational")))?;
            if p.is_neg() || p > Rat::ONE {
                return kerr(ErrorCode::NotInGrain, format!("percolation probability {p} must lie in [0, 1]"));
            }
            Dynamics::Percolation(p)
        }
        Some("csg") => {
            let tj = d.get("t").ok_or_else(|| Fail::F(crate::FormatError::new("csg dynamics missing 't'")))?;
            let mut ts = Vec::new();
            for x in tj.arr() {
                let t = jrat(x).ok_or_else(|| Fail::F(crate::FormatError::new("csg coupling must be a rational")))?;
                if t.is_neg() {
                    return kerr(ErrorCode::NotInGrain, format!("csg coupling {t} must be non-negative"));
                }
                ts.push(t);
            }
            Dynamics::Csg(ts)
        }
        k => return m(format!("unknown dynamics {k:?}")),
    }))
}

fn m_process(c: &J) -> R<()> {
    // Totality of the declared step (spec §5: a step with an unbounded loop is NonTotal).
    let step = c.get("step").unwrap_or(&J::Null);
    if step.get("map").is_some()
        || c.get("conserved").is_some()
        || c.get("base_value").is_some()
        || c.get("certificate").and_then(|x| x.get("inductive")).is_some()
        || c.get("certificate").and_then(|x| x.get("pre_multipliers")).is_some()
    {
        return Err(Fail::U("causal::m_process does not support algebraic map/conservation processes".into()));
    }
    let step_name = match step {
        J::Str(s) => s.as_str(),
        J::Obj(_) => {
            if step.get("loop").is_some() && matches!(step.get("bound"), None | Some(J::Null)) {
                return kerr(ErrorCode::NonTotal, format!("step loop {:?} has no declared bound", step.get("loop").map(J::str)));
            }
            step.get("rule").map(J::str).unwrap_or("")
        }
        _ => "",
    };
    if let Some(d) = c.get("growth").and_then(|g| g.get("delta")) {
        if d.int() != Some(1) {
            return ferr(format!("sequential growth requires growth.delta = 1, got {}", jshow(d)));
        }
    }
    let cap = c.get("growth").and_then(|g| g.get("cap")).and_then(J::int).unwrap_or(0) as usize;
    let mut inv = GrowInvariants::default();
    let mut preds: Vec<Pred> = Vec::new();
    let strs = |j: Option<&J>| -> Vec<String> {
        match j {
            Some(J::Str(s)) => vec![s.clone()],
            Some(J::Arr(a)) => a.iter().map(|x| x.str().to_string()).collect(),
            _ => vec![],
        }
    };
    for i in c.get("invariant").map(J::arr).unwrap_or(&[]) {
        match i {
            J::Str(s) => match s.as_str() {
                "order" => inv.order = true,
                "new_maximal" => inv.new_maximal = true,
                "old_unchanged" => inv.old_unchanged = true,
                "natural" => inv.natural = true,
                "W" => inv.w = true,
                // a bare string is the polynomial form `e = 0` (spec §4.1)
                e => preds.push(Pred { over_step: false, holds: vec![], zero: vec![e.to_string()], nonzero: vec![] }),
            },
            J::Obj(_) => {
                // An invariant object is `{predicate, name?, over?, expect_counterexample?}` (§4.1).
                let keys: Vec<&str> = i.obj().iter().map(|(k, _)| k.as_str()).collect();
                let bad: Vec<&str> = keys.iter().copied().filter(|k| !["predicate", "name", "over", "expect_counterexample"].contains(k)).collect();
                if !bad.is_empty() || i.get("predicate").is_none() {
                    return ferr(format!("invariant keys {bad:?} not allowed (use a plain expression string or predicate.zero)"));
                }
                let body = i.get("predicate").unwrap();
                let over_step = match i.get("over").map(J::str) {
                    None => false,
                    Some("step") => true,
                    Some(o) => return ferr(format!("unknown over = {o:?}")),
                };
                // `holds` names a built-in decidable predicate from a closed list;
                // an unknown name is a format error, never a pass (spec §4.1).
                for h in strs(body.get("holds")) {
                    let name = h.split('(').next().unwrap_or("").trim().to_string();
                    if !HOLDS.contains(&name.as_str()) {
                        return ferr(format!("unknown built-in predicate '{name}' in holds"));
                    }
                    if !over_step && (name == "pasts_unchanged" || h.contains("R_prev")) {
                        return ferr(format!("{h}: a two-state predicate needs over = 'step'"));
                    }
                }
                for k in body.obj().iter().map(|(k, _)| k.as_str()) {
                    if !["holds", "zero", "nonzero"].contains(&k) {
                        return ferr(format!("unsupported predicate part {k:?}"));
                    }
                }
                if !over_step && [body.get("zero"), body.get("nonzero")].iter().flatten().any(|e| jshow(e).contains("R_prev")) {
                    return ferr("R_prev used without over = 'step'");
                }
                preds.push(Pred { over_step, holds: strs(body.get("holds")), zero: strs(body.get("zero")), nonzero: strs(body.get("nonzero")) });
            }
            _ => return m("bad invariant"),
        }
    }
    let p = SuiteGrow { g: Grow { cap, inv, start: GrowState::empty() }, preds };
    let mk_input = |j: &J| -> R<GrowInput> {
        let xs = |j: &J| -> R<Vec<usize>> {
            let J::Arr(arr) = j else {
                return ferr("growth input must be an array of non-negative integers");
            };
            let mut out = Vec::with_capacity(arr.len());
            for x in arr {
                let xi = x.int().ok_or_else(|| Fail::F(crate::FormatError::new("growth input entry must be an integer")))?;
                let xu = usize::try_from(xi).map_err(|_| Fail::F(crate::FormatError::new("growth input entry must be >= 0")))?;
                out.push(xu);
            }
            Ok(out)
        };
        Ok(match step_name {
            "grow_stem" => GrowInput::Stem(xs(j)?),
            "grow_select" => GrowInput::Select(xs(j)?),
            "grow_explicit" => GrowInput::Explicit {
                past: xs(j.get("past").unwrap_or(&J::Arr(vec![])))?,
                future: xs(j.get("future").unwrap_or(&J::Arr(vec![])))?,
            },
            s => return m(format!("unknown step {s}")),
        })
    };
    let dyn_ = dynamics(c)?;
    let mut checked_any = false;

    if let Some(r) = c.get("run") {
        checked_any = true;
        let inputs: Vec<GrowInput> = r.get("inputs").ok_or_else(|| Fail::F(crate::FormatError::new("run missing required 'inputs'")))?.arr().iter().map(mk_input).collect::<R<_>>()?;
        if let Some(st) = r.get("steps") {
            let Some(st_i) = st.int() else {
                return ferr(format!("run.steps must be a non-negative integer, got {}", jshow(st)));
            };
            let Ok(st_u) = usize::try_from(st_i) else {
                return ferr(format!("run.steps must be >= 0, got {st_i}"));
            };
            if st_u != inputs.len() {
                return ferr(format!("run.steps ({st_u}) does not match run.inputs length ({})", inputs.len()));
            }
        }
        let t = run(&p, &inputs)?;
        if let Some(ex) = r.get("expect") {
            let s = &t.state;
            let o = s.order()?;
            let mut got: Vec<(String, String, bool)> = Vec::new();
            let mut cmp = |k: &str, g: CV| {
                if let Some(w) = ex.get(k) {
                    got.push((k.into(), format!("{} vs {}", show(&g), jshow(w)), same(&g, w)));
                }
            };
            cmp("n", q(s.k() as i128));
            cmp("pairs", pair_list(&orders::pairs(&o)));
            cmp("ea", q(s.ea as i128));
            cmp("eb", q(s.eb as i128));
            if let Some(d) = &dyn_ {
                let mut w = Rat::ONE;
                let mut k = 0u64;
                for e in &t.emitted {
                    if let Emit::Out(out) = e {
                        w = w.mul(growth::transition(d, k, k - out.unrelated, out.m)?)?;
                        k += 1;
                    }
                }
                cmp("weight", CV::Q(w));
            } else if ex.get("weight").is_some() {
                return ferr("run.expect.weight requires 'dynamics' to be declared");
            }
            if let Some(want) = ex.get("outputs") {
                let names: Vec<String> = t
                    .emitted
                    .iter()
                    .map(|e| match e {
                        Emit::Out(_) => "Out".to_string(),
                        Emit::Widen(_) => "Widen".to_string(),
                        Emit::Halt(_) => "Halt".to_string(),
                    })
                    .collect();
                let w: Vec<String> = want.arr().iter().map(|x| x.str().to_string()).collect();
                if names != w {
                    return m(format!("outputs: crate = {names:?}, suite = {w:?}"));
                }
            }
            for (k, txt, ok) in got {
                if !ok {
                    return m(format!("{k}: crate {txt} (suite)"));
                }
            }
        }
    }

    if let Some(cert) = c.get("certificate") {
        // `exhaustive` is an object (§4.1); for a growth process `{states_k_max, expect}`.
        // A bare integer is a format error.
        let ex_k = match cert.get("exhaustive") {
            Some(o @ J::Obj(_)) => match o.get("states_k_max").and_then(J::int) {
                Some(k) => Some(k),
                None => return ferr(format!("growth exhaustive needs states_k_max: {}", jshow(o))),
            },
            Some(o) => return ferr(format!("exhaustive must be an object, got {}", jshow(o))),
            None => None,
        };
        if let Some(e_i) = ex_k {
            checked_any = true;
            let e = usize::try_from(e_i).map_err(|_| Fail::F(crate::FormatError::new(format!("states_k_max {e_i} must be >= 0"))))?;
            if e > 8 {
                return kerr(ErrorCode::Overflow, format!("exhaustive states_k_max {e} exceeds cap 8"));
            }
            let (mut states, mut pairs, mut widen) = (0i128, 0i128, 0i128);
            let mut level = vec![p.init()];
            let mut seen: std::collections::BTreeSet<Vec<u64>> = std::collections::BTreeSet::new();
            if !p.invariant(&level[0]) {
                return kerr(ErrorCode::InvariantFails, "initial state");
            }
            for _depth in 0..=e {
                let mut next = Vec::new();
                for s in &level {
                    states += 1;
                    let inputs: Vec<GrowInput> = match step_name {
                        "grow_stem" => growth::try_stems(s)?.into_iter().map(|m| GrowInput::Stem(growth::mask_list(m))).collect(),
                        "grow_select" => {
                            if s.k() > growth::STEMS_CAP {
                                return kerr(ErrorCode::Overflow, format!("grow_select k = {} exceeds cap {}", s.k(), growth::STEMS_CAP));
                            }
                            (0..(1u64 << s.k())).map(|m| GrowInput::Select(growth::mask_list(m))).collect()
                        }
                        o => return m(format!("exhaustive: unsupported step {o}")),
                    };
                    for i in inputs {
                        if !p.precondition(s, &i) {
                            return kerr(ErrorCode::PreconditionFails, "exhaustive input rejected");
                        }
                        let (t, out) = p.step(s.clone(), &i);
                        match out {
                            Emit::Out(_) => {
                                pairs += 1;
                                if !p.invariant(&t) {
                                    // counterexample: the first state whose successor fails (§4.1)
                                    return Err(Fail::KS(
                                        KernelError::new(ErrorCode::InvariantFails, format!("successor of {} fails", state_show(s)))
                                            .at_step(t.k() as u64),
                                        s.clone(),
                                    ));
                                }
                                // distinct states only (raw selections can repeat a stem)
                                if t.k() <= e && seen.insert(t.pasts.clone()) {
                                    next.push(t);
                                }
                            }
                            _ => widen += 1,
                        }
                    }
                }
                level = next;
            }
            if let Some(ex) = cert.get("exhaustive").and_then(|x| x.get("expect")) {
                for (k, g) in [("states", states), ("pairs", pairs), ("widen", widen)] {
                    if let Some(w) = ex.get(k).and_then(J::int) {
                        if w != g {
                            return m(format!("exhaustive {k}: crate = {g}, suite = {w}"));
                        }
                    }
                }
            }
        }
    }

    if let Some(me) = c.get("measure") {
        let d = dyn_.clone().ok_or_else(|| Fail::M("measure without dynamics".into()))?;
        let n_i = me
            .get("n")
            .and_then(J::int)
            .ok_or_else(|| Fail::F(crate::FormatError::new("measure missing integer 'n'")))?;
        let n = usize::try_from(n_i)
            .map_err(|_| Fail::F(crate::FormatError::new(format!("measure.n {n_i} must be >= 0"))))?;
        let all = growth::measure(&d, n)?;
        let mut total = Rat::ZERO;
        let mut classes: BTreeMap<u128, Vec<(Order, Rat)>> = BTreeMap::new();
        for (s, pr) in &all {
            total = total.add(*pr)?;
            let o = s.order()?;
            if matches!(me.get("covariant_form"), Some(J::Bool(true))) {
                if let Dynamics::Percolation(pp) = &d {
                    let l = orders::links(&o)?.len() as i128;
                    let rr = orders::pairs(&o).len() as i128;
                    let pairs_max = (n.saturating_mul(n.saturating_sub(1)) / 2) as i128;
                    let f = rpow(*pp, l)?.mul(rpow(Rat::ONE.sub(*pp)?, pairs_max - rr)?)?;
                    if f != *pr {
                        return m(format!("covariant form: P = {pr}, p^L q^(C(n,2)-R) = {f}"));
                    }
                }
            }
            classes.entry(growth::canonical(&o)?).or_default().push((o, *pr));
        }
        if total != Rat::ONE {
            return m(format!("sum rule: total probability {total}"));
        }
        if let Some(ex) = me.get("expect") {
            for (k, g) in [("labelled", all.len()), ("classes", classes.len())] {
                if let Some(w) = ex.get(k).and_then(J::int) {
                    if w != g as i128 {
                        return m(format!("measure {k}: crate = {g}, suite = {w}"));
                    }
                }
            }
        }
        let mut raw = Rat::ZERO;
        for members in classes.values() {
            let p0 = members[0].1;
            if matches!(me.get("covariance"), Some(J::Bool(true))) && members.iter().any(|(_, x)| *x != p0) {
                return m("covariance fails: labellings of one class have different probabilities");
            }
            let w = members.len() as u128;
            let o = &members[0].0;
            if w != orders::n_linext(o)? / orders::aut_count(o)? {
                return m("W ≠ e/|Aut|");
            }
            raw = raw.add(Rat::from_int(orders::n_linext(o)? as i128).mul(p0)?)?;
        }
        if let Some(r) = me.get("raw_linext_sum") {
            if jrat(r) != Some(raw) {
                return m(format!("raw_linext_sum: crate = {raw}, suite = {}", jshow(r)));
            }
        }
        for (name, cl) in me.get("expect_class").map(J::obj).unwrap_or(&[]) {
            let cx = Ctx { env: BTreeMap::new(), tags: BTreeMap::new(), sym_nonzero: Vec::new(), q_lim: None };
            let causet_s = cl
                .get("causet")
                .ok_or_else(|| Fail::F(crate::FormatError::new(format!("expect_class.{name} missing 'causet'"))))?
                .str();
            let o = match cx.eval_str(causet_s)? {
                CV::Ord(o) => o,
                _ => return m("causet is not an order"),
            };
            if o.n() != n {
                return m(format!("class {name}: causet has {} elements, expected {n}", o.n()));
            }
            let members = classes.get(&growth::canonical(&o)?).ok_or_else(|| Fail::M(format!("class {name} not grown")))?;
            let pc = members.iter().try_fold(Rat::ZERO, |a, (_, x)| a.add(*x))?;
            let w = members.len() as i128;
            let pj = cl
                .get("P")
                .ok_or_else(|| Fail::F(crate::FormatError::new(format!("expect_class.{name} missing 'P'"))))?;
            let p_ok = Some(pc) == jrat(pj);
            let w_ok = match cl.get("W") {
                Some(wj) => Some(w) == wj.int(),
                None => true,
            };
            if !p_ok || !w_ok {
                let ws = cl.get("W").map(jshow).unwrap_or_else(|| "omitted".to_string());
                return m(format!("class {name}: crate P = {pc}, W = {w}; suite P = {}, W = {ws}", jshow(pj)));
            }
        }
    }

    if let Some(lv) = c.get("live") {
        if !spec_v011() {
            return legacy_live(c, lv, cap, p.g.inv);
        }
        // v0.1.1 §4.1: live{within, zero | predicate, starts, inputs, states_k_max?}
        // (field lists already checked by `closed_objects`).
        let within = match lv.get("within") {
            None | Some(J::Null) => return kerr(ErrorCode::UnboundedLiveness, "live without within"),
            Some(w) => match w.int() {
                Some(w) if w >= 1 => w as usize,
                _ => return ferr(format!("live.within must be an integer >= 1, got {}", jshow(w))),
            },
        };
        let target = match (lv.get("predicate"), lv.get("zero")) {
            (Some(pj), None) => {
                if pj.get("member").is_some() {
                    return m("live: predicate.member is not defined for growth states");
                }
                for h in strs(pj.get("holds")) {
                    let name = h.split('(').next().unwrap_or("").trim().to_string();
                    if !HOLDS.contains(&name.as_str()) {
                        return ferr(format!("unknown built-in predicate '{name}' in holds"));
                    }
                    if h.contains("R_prev") {
                        return ferr(format!("{h}: a two-state predicate is not a liveness target"));
                    }
                }
                Pred { over_step: false, holds: strs(pj.get("holds")), zero: strs(pj.get("zero")), nonzero: strs(pj.get("nonzero")) }
            }
            (None, Some(z)) => Pred { over_step: false, holds: vec![], zero: strs(Some(z)), nonzero: vec![] },
            _ => return ferr("live needs exactly one of zero | predicate"),
        };
        let starts: Vec<GrowState> = match lv.get("starts") {
            Some(J::Str(s)) if s == "reachable" => {
                let kmax_i = lv.get("states_k_max").and_then(J::int).ok_or_else(|| Fail::F(crate::FormatError::new("starts = 'reachable' requires states_k_max")))?;
                let kmax = usize::try_from(kmax_i).map_err(|_| Fail::F(crate::FormatError::new(format!("states_k_max {kmax_i} must be >= 0"))))?;
                let mut v = Vec::new();
                for k in 0..=kmax {
                    for s in growth::natural_causets(k)? {
                        v.push(GrowState::from_pasts(s.pasts.clone()));
                    }
                }
                v
            }
            Some(J::Obj(_)) => return m("live.starts box form is for numeric processes, not growth"),
            _ => return ferr("live.starts is required"),
        };
        enum Mode {
            Policy,
            Exists,
            All,
        }
        let mode = match lv.get("inputs") {
            Some(J::Obj(_)) => match lv.get("inputs").and_then(|x| x.get("policy")).map(J::str) {
                Some("gregarious_mod3") => Mode::Policy,
                o => return ferr(format!("unknown input policy {o:?}")),
            },
            Some(J::Str(s)) if s == "exists" => Mode::Exists,
            Some(J::Str(s)) if s == "all" => Mode::All,
            _ => return ferr("live: 'inputs' is required"),
        };
        let g = Grow { cap, inv: p.g.inv, start: GrowState::empty() };
        let input_kind = c.get("input").map(J::str);
        let explicit: Vec<GrowInput> = c.get("input_set").map(J::arr).unwrap_or(&[]).iter().map(&mk_input).collect::<R<_>>()?;
        let enumerate = |s: &GrowState| -> R<Vec<GrowInput>> {
            match input_kind {
                Some("stem") => Ok(growth::try_stems(s)?.into_iter().map(|m| GrowInput::Stem(growth::mask_list(m))).collect()),
                Some("selection") => {
                    if s.k() > growth::STEMS_CAP {
                        return kerr(ErrorCode::Overflow, format!("selection k = {} exceeds cap {}", s.k(), growth::STEMS_CAP));
                    }
                    Ok((0..(1u64 << s.k())).map(|m| GrowInput::Select(growth::mask_list(m))).collect())
                }
                _ => Ok(explicit.clone()),
            }
        };
        let ok_after = |t: &GrowState, e: &Emit<growth::GrowOut, usize>| -> R<bool> { Ok(matches!(e, Emit::Out(_)) && target.holds(t)?) };
        // finite tree search, depth <= within (§5.3)
        fn search(
            g: &Grow,
            s: &GrowState,
            d: usize,
            all: bool,
            en: &dyn Fn(&GrowState) -> R<Vec<GrowInput>>,
            ok: &dyn Fn(&GrowState, &Emit<growth::GrowOut, usize>) -> R<bool>,
        ) -> R<bool> {
            if d == 0 {
                return Ok(false);
            }
            let ins = en(s)?;
            if ins.is_empty() {
                return Ok(false);
            }
            for i in &ins {
                if !g.precondition(s, i) {
                    return kerr(ErrorCode::PreconditionFails, "enumerated input rejected");
                }
                let (t, e) = g.step(s.clone(), i);
                let good = ok(&t, &e)? || (matches!(e, Emit::Out(_)) && search(g, &t, d - 1, all, en, ok)?);
                if all && !good {
                    return Ok(false);
                }
                if !all && good {
                    return Ok(true);
                }
            }
            Ok(all)
        }
        let mut n_starts = 0i128;
        for s in &starts {
            n_starts += 1;
            let reached = match mode {
                Mode::Policy => {
                    let pol = Policy { g: Grow { cap, inv: p.g.inv, start: s.clone() } };
                    let mut cur = s.clone();
                    let mut hit = false;
                    for _ in 0..within {
                        let (t, e) = pol.step(cur, &());
                        if ok_after(&t, &e)? {
                            hit = true;
                            break;
                        }
                        if !matches!(e, Emit::Out(_)) {
                            break;
                        }
                        cur = t;
                    }
                    hit
                }
                Mode::Exists => search(&g, s, within, false, &enumerate, &ok_after)?,
                Mode::All => search(&g, s, within, true, &enumerate, &ok_after)?,
            };
            if !reached {
                return Err(Fail::KS(KernelError::new(ErrorCode::LivenessFails, format!("start {} misses the target within {within}", state_show(s))), s.clone()));
            }
        }
        if let Some(w) = lv.get("expect_starts").and_then(J::int) {
            if w != n_starts {
                return m(format!("live starts: crate = {n_starts}, suite = {w}"));
            }
        }
    }
    if c.get("measure").is_some() || c.get("live").is_some() {
        checked_any = true;
    }
    if !checked_any {
        return Err(Fail::U("causal::m_process has no checked obligation (run, exhaustive, measure, or live)".into()));
    }
    Ok(())
}

/// Frozen v0.1 run only (`GRANUM_SPEC=0.1`): legacy `live{psi, B, policy,
/// states_k_max, expect_checked}`, mapped explicitly as documented in
/// NOT_ENFORCED.md ("legacy live"). Under v0.1.1 these keys are format errors.
fn legacy_live(c: &J, lv: &J, cap: usize, inv: GrowInvariants) -> R<()> {
    let _ = c;
    let p = SuiteGrow { g: Grow { cap, inv, start: GrowState::empty() }, preds: vec![] };

        // Spec v0.1 §4.1 defines `live{within, zero, starts}` (numeric state boxes).
        // Growth entries use the legacy shape `live{psi, B, policy,
        // states_k_max, expect_checked}`. This runner maps it
        // explicitly (NOT_ENFORCED.md, "legacy live"): B -> within, psi -> one of a
        // closed list of growth predicates, policy -> a closed list of input
        // policies, states_k_max -> starts = every natural causet with k <= K0.
        // Any other key or name is a FormatError.
        let keys: Vec<&str> = lv.obj().iter().map(|(k, _)| k.as_str()).collect();
        if keys.iter().any(|k| ["within", "zero", "starts"].contains(k)) {
            return ferr("spec-form live{within, zero, starts} is defined for numeric state boxes, not growth processes");
        }
        if let Some(k) = keys.iter().find(|k| !["psi", "B", "policy", "states_k_max", "expect_checked"].contains(k)) {
            return ferr(format!("unknown live key {k:?}"));
        }
        LEGACY_LIVE.with(|n| n.set(n.get() + 1));
        let bound = match lv.get("B") {
            None | Some(J::Null) => None,
            Some(b) => match b.int() {
                Some(b) if b >= 1 => Some(b as u64),
                _ => return ferr(format!("live.B must be an integer >= 1 or null, got {}", jshow(b))),
            },
        };
        let kmax = match lv.get("states_k_max").and_then(J::int) {
            Some(k) if (0..=7).contains(&k) => k as usize,
            Some(k) => return ferr(format!("legacy live states_k_max = {k} out of range 0..=7")),
            None => return ferr("legacy live needs states_k_max (the start set)"),
        };
        if bound.is_some_and(|b| b > 1000) {
            return ferr("legacy live bound B exceeds 1000");
        }
        match lv.get("psi").map(J::str) {
            Some("newborn is a post" | "newborn is a post (eventually)") => {}
            o => return ferr(format!("unknown liveness predicate psi = {o:?}")),
        }
        if lv.get("policy").map(J::str) != Some("gregarious_mod3") {
            return ferr(format!("unknown liveness policy {:?}", lv.get("policy").map(J::str)));
        }
        let mut checked = 0i128;
        for k in 0..=kmax {
            for s in growth::natural_causets(k)? {
                let pol = Policy { g: Grow { cap, inv: p.g.inv, start: GrowState::from_pasts(s.pasts.clone()) } };
                let steps = vec![(); bound.unwrap_or(0) as usize];
                bounded_live(&pol, bound, &steps, |t: &GrowState, e| {
                    matches!(e, Emit::Out(_)) && t.pasts.last().is_some_and(|last| *last == (1u64 << (t.k() - 1)) - 1)
                })?;
                checked += 1;
            }
        }
        if let Some(w) = lv.get("expect_checked").and_then(J::int) {
            if w != checked {
                return m(format!("liveness: crate checked {checked}, suite {w}"));
            }
        }
        Ok(())
}

/// Closed process: input chosen by the policy "all elements if |C| ≡ 2 (mod 3), else ∅".
struct Policy {
    g: Grow,
}

impl Process for Policy {
    type State = GrowState;
    type Input = ();
    type Out = growth::GrowOut;
    type Wide = usize;
    fn init(&self) -> GrowState {
        self.g.init()
    }
    fn step(&self, s: GrowState, _: &()) -> (GrowState, Emit<growth::GrowOut, usize>) {
        let k = s.k();
        let stem = if k % 3 == 2 { (0..k).collect() } else { Vec::new() };
        self.g.step(s, &GrowInput::Stem(stem))
    }
}

pub fn check(c: &J) -> R<()> {
    if c.get("uses_hypotheses").is_some() {
        return ferr("claim-level uses_hypotheses (it belongs in certificate)");
    }
    if spec_v011() {
        closed_objects(c).map_err(|e| Fail::F(crate::FormatError::new(e)))?;
    }
    match c.get("method").map(J::str).unwrap_or("") {
        "compute" => m_compute(c),
        "order" => m_order(c),
        "identity" => m_identity(c),
        "conv_pair" if spec_v02_shapes() => {
            let k = c.get("construct");
            for (x, strict) in [("P", false), ("S", true)] {
                common::precheck_slot(c.get(x), k.and_then(|k| k.get(x)), strict, &format!("conv_pair.{x}")).map_err(slot_fail)?;
            }
            let p = common::fill_slot(c.get("P"), k.and_then(|k| k.get("P")), false, "conv_pair.P").map_err(slot_fail)?;
            let s = common::fill_slot(c.get("S"), k.and_then(|k| k.get("S")), true, "conv_pair.S").map_err(slot_fail)?;
            match (p, s) {
                (common::Sealed::Order(p), common::Sealed::Strict(s)) => Ok(conv_pair(&p, &s)?),
                _ => kerr(ErrorCode::KindMismatch, "conv_pair needs (Order, StrictOrder)"),
            }
        }
        "conv_pair" => {
            let cx = new_ctx(c)?;
            let pv = cx.eval_str(c.get("P").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'P'")))?.str())?;
            let CV::Strict(sv) = cx.eval_str(c.get("S").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'S'")))?.str())? else {
                return kerr(ErrorCode::UncertifiedOrder, "conv_pair: S must be a StrictOrder");
            };
            conv_pair(need_order(&pv)?, &sv)?;
            Ok(())
        }
        "process" => m_process(c),
        "all" => {
            let Some(J::Arr(subs)) = c.get("checks") else {
                return ferr("all: 'checks' must be a non-empty array");
            };
            if subs.is_empty() {
                return ferr("all: 'checks' must be non-empty");
            }
            for sub in subs {
                check(sub)?;
            }
            Ok(())
        }
        "reject" => {
            let want = c.get("expect_error").ok_or_else(|| Fail::F(crate::FormatError::new("reject: missing required 'expect_error'")))?.str();
            let inner = c.get("inner").ok_or_else(|| Fail::F(crate::FormatError::new("reject: missing required 'inner'")))?;
            let r = check(inner);
            if let Some(ce) = c.get("expect_counterexample") {
                match &r {
                    Err(Fail::KS(_, st)) if state_matches(st, ce) => {}
                    Err(Fail::KS(_, st)) => return m(format!("counterexample: crate {}, suite {}", state_show(st), jshow(ce))),
                    _ => return m("suite expects a counterexample; crate reported none"),
                }
            }
            let r = match r {
                Err(Fail::KS(e, _)) => Err(Fail::K(e)),
                o => o,
            };
            match r {
                Err(Fail::K(e)) => {
                    if e.code.name() != want {
                        return m(format!("crate raised {e}; suite expects {want}"));
                    }
                    if let Some(d) = c.get("expect_detail") {
                        common::detail_matches(d.str(), &e).map_err(Fail::M)?;
                    }
                    if let Some(st) = c.get("expect_at_step").and_then(J::int) {
                        if e.step.map(i128::from) != Some(st) {
                            return m(format!("crate error at step {:?}; suite expects {st}", e.step));
                        }
                    }
                    Ok(())
                }
                Err(Fail::M(s)) => m(format!("inner check disagreed instead of raising {want}: {s}")),
                Err(Fail::KS(..)) => m("unreachable"),
                Err(Fail::F(f)) => m(format!("entry refused as malformed ({f}); suite expects {want}")),
                Err(Fail::U(u)) => Err(Fail::U(u)),
                Ok(()) => m(format!("crate accepted; suite expects {want}")),
            }
        }
        x => Err(Fail::U(format!("unsupported method {x}"))),
    }
}

/// Judge one suite entry exactly as `causal_set_suite` does (envelope, then
/// the claim). Shared with the `granum_check` binary. Ok = PASS, Err = FAIL.
pub fn judge_entry(e: &J) -> R<()> {
    common::v02_envelope(e).map_err(|m| Fail::F(crate::FormatError::new(m)))?;
    let c = e.get("check").ok_or_else(|| Fail::F(crate::FormatError::new("entry: missing required 'check'")))?;
    check(c)
}

/// Judge one `format_tests` item exactly as `causal_set_suite` does. Shared
/// with the `granum_check` binary.
pub fn judge_format_test(e: &J) -> R<()> {
    if let Some(entry) = e.get("entry") {
        return judge_entry(entry);
    }
    let c = e.get("check").ok_or_else(|| Fail::F(crate::FormatError::new("format_test: missing required 'check'")))?;
    check(c)
}

pub fn run_causal_set_suite() {
    let default = concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/causal_sets/causal_set_suite.json");
    let path = std::env::var("CAUSAL_SUITE").unwrap_or_else(|_| default.to_string());
    let path = path.as_str();
    let Ok(text) = std::fs::read_to_string(path) else {
        eprintln!("suite not found at {path}; skipping");
        return;
    };
    let suite = parse_json(&text);
    let entries = suite.get("entries").unwrap().arr();
    let mut fails = Vec::new();
    for e in entries {
        let id = e.get("id").unwrap().str();
        match judge_entry(e) {
            Ok(()) => println!("PASS  {id}"),
            Err(Fail::K(k) | Fail::KS(k, _)) => {
                println!("FAIL  {id}: crate raised {k}; suite expects success");
                fails.push(id.to_string());
            }
            Err(Fail::F(f)) => {
                println!("FAIL  {id}: {f}");
                fails.push(id.to_string());
            }
            Err(Fail::U(s)) => { println!("SKIP {id} ({s})"); }
            Err(Fail::M(s)) => {
                println!("FAIL  {id}: {s}");
                fails.push(id.to_string());
            }
        }
    }
    println!("\ncausal-set suite: {}/{} pass", entries.len() - fails.len(), entries.len());
    // format_tests: each must be refused with a FormatError (not a kernel code, not a pass)
    let fts = suite.get("format_tests").map(J::arr).unwrap_or(&[]);
    let mut ft_ok = 0;
    for e in fts {
        let id = e.get("id").unwrap().str();
        let want = e.get("expect_format_error").map(J::str).unwrap_or("");
        match judge_format_test(e) {
            Err(Fail::F(f)) if f.matches(want) => {
                ft_ok += 1;
                println!("PASS  {id} ({f})");
            }
            Err(Fail::F(f)) => {
                println!("FAIL  {id}: format error {f:?}, suite expects text {want:?}");
                fails.push(id.to_string());
            }
            Ok(()) => {
                println!("FAIL  {id}: accepted; suite expects FormatError {want:?}");
                fails.push(id.to_string());
            }
            Err(Fail::K(k) | Fail::KS(k, _)) => {
                println!("FAIL  {id}: kernel error {k}; suite expects FormatError {want:?}");
                fails.push(id.to_string());
            }
            Err(Fail::U(s)) => { println!("SKIP {id} ({s})"); }
            Err(Fail::M(s)) => {
                println!("FAIL  {id}: {s}; suite expects FormatError {want:?}");
                fails.push(id.to_string());
            }
        }
    }
    println!("causal-set format tests: {ft_ok}/{} pass", fts.len());
    println!("legacy live{{psi,B,policy,states_k_max}} entries checked via the documented mapping: {}", LEGACY_LIVE.with(std::cell::Cell::get));
    assert!(fails.is_empty(), "disagreements: {fails:?}");
}

/// The `inputs: "all"` / `"exists"` search tries exactly the down-closed stems
/// of each state; over every natural causet with k <= 4 (51 states) that is 407
/// stems, the PR-03 step count. (An earlier note quoted 471; an independent Python
/// enumeration also gives 407, so that figure is reported, not assumed.)
pub fn run_stem_count_up_to_four() {
    let mut total = 0usize;
    for k in 0..=4 {
        for s in growth::natural_causets(k).unwrap() {
            total += growth::stems(&GrowState::from_pasts(s.pasts.clone())).len();
        }
    }
    assert_eq!(total, 407);
}

/// Closed objects (v0.1.1): unknown fields in live / predicate / exhaustive /
/// factorization items are format errors; other objects are open.
pub fn run_closed_objects_rules() {
    let bad = parse_json(r#"{"method":"process","input":"stem","live":{"within":1,"predicate":{"holds":["newborn_is_post(R)"]},"inputs":"none","starts":"reachable","states_k_max":1}}"#);
    assert!(closed_objects(&bad).unwrap_err().contains("inputs = 'none'"));
    let bad = parse_json(r#"{"method":"process","certificate":{"factorization":[{"of":"x","c":1,"factors":["x"],"extra":1}]}}"#);
    assert!(closed_objects(&bad).unwrap_err().contains("'extra'"));
    let ok = parse_json(r#"{"method":"process","growth":{"delta":1,"cap":3,"anything":2},"id":"Z"}"#);
    assert!(closed_objects(&ok).is_ok());
}
