//! Sequential growth of causal sets (Rideout–Sorkin), as a kernel [`Process`],
//! plus the finite enumerations the causal-set suite needs (naturally labelled
//! causets, labelled posets, canonical forms, 2D orders, transition
//! probabilities). Library layer; everything is exact and bounded.
//!
//! * State: `pasts[j]` = the past of element `j` (a bitmask over `0..j`), plus
//!   the counters `ea` (links added) and `eb` (non-relations added), and the
//!   previous pasts (for the `old_unchanged` invariant).
//! * `step : S × I → S × (Out + Widen)`: element `k` is born with past = the
//!   input stem (or the down-closure of a raw selection); at `k = cap` the
//!   step emits `Widen(k+1)` instead (δ = 1).
//! * Sizes are capped at [`MAX_N`] = 63 (u64 masks); beyond that is `Overflow`.

use crate::kernel::error::{err, ErrorCode, KResult};
use crate::kernel::order::{Order, Order2D, Perm};
use crate::kernel::process::{Emit, Process};
use crate::kernel::relation::Rel;
use crate::library::orders::{aut_count, n_linext, PERM_CAP};
use crate::library::rat::Rat;

/// Largest supported causet size (u64 masks).
pub const MAX_N: usize = 63;

fn bit(i: usize) -> u64 {
    1u64.checked_shl(u32::try_from(i).unwrap_or(64)).unwrap_or(0)
}

fn members(m: u64) -> impl Iterator<Item = usize> {
    (0..64usize).filter(move |&i| m & bit(i) != 0)
}

fn mask_of(xs: &[usize], k: usize) -> Option<u64> {
    xs.iter().try_fold(0u64, |m, &x| (x < k).then(|| m | bit(x)))
}

/// A growth state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrowState {
    /// `pasts[j]`: the strict past of element `j`.
    pub pasts: Vec<u64>,
    /// Links added so far (Σ |max stem|).
    pub ea: u64,
    /// Non-relations added so far (Σ k − |stem|).
    pub eb: u64,
    prev: Vec<u64>,
}

impl GrowState {
    /// The empty causet.
    pub fn empty() -> Self {
        GrowState { pasts: Vec::new(), ea: 0, eb: 0, prev: Vec::new() }
    }

    /// A state from pasts (counters recomputed: ea = links, eb = C(k,2) − R).
    pub fn from_pasts(pasts: Vec<u64>) -> Self {
        let mut s = GrowState { pasts, ea: 0, eb: 0, prev: Vec::new() };
        s.ea = s.links() as u64;
        s.eb = (pair_count(s.k()).saturating_sub(s.rels())) as u64;
        s.prev = s.pasts.split_last().map(|(_, p)| p.to_vec()).unwrap_or_default();
        s
    }

    /// The pasts before the last step (for `old_unchanged`).
    pub fn prev_pasts(&self) -> &[u64] {
        &self.prev
    }

    /// The state before the last step, with counters and prior prefix reconstructed.
    pub fn previous(&self) -> GrowState {
        GrowState::from_pasts(self.prev.clone())
    }

    /// Number of elements.
    pub fn k(&self) -> usize {
        self.pasts.len()
    }

    /// Number of relations `x < y`.
    pub fn rels(&self) -> usize {
        self.pasts.iter().map(|p| p.count_ones() as usize).sum()
    }

    /// Number of links (covering pairs).
    pub fn links(&self) -> usize {
        let mut n: usize = 0;
        for p in &self.pasts {
            n = n.saturating_add(maximal_in(&self.pasts, *p).count_ones() as usize);
        }
        n
    }

    /// The reflexive relation `≤`. Rejects self-loops in strict `pasts[y]` (`NotCanonical`).
    pub fn relation(&self) -> KResult<Rel> {
        let k = self.k();
        let mut r = Rel::identity(k);
        for (y, p) in self.pasts.iter().enumerate() {
            if *p & bit(y) != 0 {
                return err(ErrorCode::NotCanonical, format!("GrowState pasts[{y}] contains self-loop bit {y}"));
            }
            for x in members(*p) {
                r.insert(x, y)?;
            }
        }
        Ok(r)
    }

    /// The causet as a certified `Order` (POCert).
    pub fn order(&self) -> KResult<Order> {
        Order::order(self.relation()?)
    }

    /// Is the set `m` down-closed?
    pub fn downclosed(&self, m: u64) -> bool {
        members(m).all(|x| self.pasts.get(x).is_some_and(|p| p & !m == 0))
    }

    fn closure(&self, m: u64) -> u64 {
        members(m).fold(m, |a, x| a | self.pasts.get(x).copied().unwrap_or(0))
    }
}

fn pair_count(k: usize) -> usize {
    k.saturating_mul(k.saturating_sub(1)) / 2
}

/// Elements of `m` that are maximal within `m`.
fn maximal_in(pasts: &[u64], m: u64) -> u64 {
    members(m).filter(|&x| !members(m).any(|y| pasts.get(y).is_some_and(|p| p & bit(x) != 0))).fold(0, |a, x| a | bit(x))
}

/// Growth inputs (spec §4.1 `process.input`).
#[derive(Debug, Clone)]
pub enum GrowInput {
    /// A stem: must be down-closed (precondition).
    Stem(Vec<usize>),
    /// A raw selection; its down-closure is the stem.
    Select(Vec<usize>),
    /// An explicit past (must be down-closed) and future set.
    Explicit {
        /// Past of the newborn.
        past: Vec<usize>,
        /// Elements to put above the newborn (makes it non-maximal).
        future: Vec<usize>,
    },
}

/// Output of a growth step: (stem, |max stem|, k − |stem|).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrowOut {
    /// The stem used.
    pub stem: u64,
    /// Number of maximal elements of the stem (links added).
    pub m: u64,
    /// Number of non-relations added.
    pub unrelated: u64,
}

/// Declared invariants.
#[derive(Debug, Clone, Copy, Default)]
pub struct GrowInvariants {
    /// POCert of the causet.
    pub order: bool,
    /// The newborn is maximal.
    pub new_maximal: bool,
    /// The old part is unchanged.
    pub old_unchanged: bool,
    /// Labels are natural (`x < y ⇒ x < y` as integers).
    pub natural: bool,
    /// `ea = links`, `eb = C(k,2) − R`.
    pub w: bool,
}

/// The sequential growth process with cap `K`.
#[derive(Debug, Clone)]
pub struct Grow {
    /// Cap K: at k = K the step emits Widen.
    pub cap: usize,
    /// Declared invariants.
    pub inv: GrowInvariants,
    /// Start state.
    pub start: GrowState,
}

impl Process for Grow {
    type State = GrowState;
    type Input = GrowInput;
    type Out = GrowOut;
    type Wide = usize;

    fn init(&self) -> GrowState {
        self.start.clone()
    }

    fn precondition(&self, s: &GrowState, i: &GrowInput) -> bool {
        let k = s.k();
        match i {
            GrowInput::Stem(st) => mask_of(st, k).is_some_and(|m| s.downclosed(m)),
            GrowInput::Select(sel) => mask_of(sel, k).is_some(),
            GrowInput::Explicit { past, future } => {
                mask_of(past, k).is_some_and(|m| s.downclosed(m)) && mask_of(future, k).is_some()
            }
        }
    }

    fn step(&self, s: GrowState, i: &GrowInput) -> (GrowState, Emit<GrowOut, usize>) {
        let k = s.k();
        if k >= self.cap || k >= MAX_N {
            return (s, Emit::Widen(k.saturating_add(1)));
        }
        let (stem, future) = match i {
            GrowInput::Stem(st) => (mask_of(st, k).unwrap_or(0), 0),
            GrowInput::Select(sel) => (s.closure(mask_of(sel, k).unwrap_or(0)), 0),
            GrowInput::Explicit { past, future } => (mask_of(past, k).unwrap_or(0), mask_of(future, k).unwrap_or(0)),
        };
        let m = u64::from(maximal_in(&s.pasts, stem).count_ones());
        let unrelated = (k as u64).saturating_sub(u64::from(stem.count_ones()));
        let mut t = s.clone();
        t.prev = s.pasts.clone();
        t.pasts.push(stem);
        for y in members(future) {
            if let Some(p) = t.pasts.get_mut(y) {
                *p |= bit(k) | stem;
            }
        }
        t.ea = t.ea.saturating_add(m);
        t.eb = t.eb.saturating_add(unrelated);
        (t, Emit::Out(GrowOut { stem, m, unrelated }))
    }

    fn invariant(&self, s: &GrowState) -> bool {
        let k = s.k();
        let inv = self.inv;
        if inv.order && s.order().is_err() {
            return false;
        }
        if inv.new_maximal && k > 0 && s.pasts.iter().any(|p| p & bit(k.saturating_sub(1)) != 0) {
            return false;
        }
        if inv.old_unchanged && k > 0 && s.pasts.get(..k.saturating_sub(1)) != Some(s.prev.as_slice()) {
            return false;
        }
        if inv.natural && s.pasts.iter().enumerate().any(|(j, p)| p & !(bit(j).wrapping_sub(1)) != 0) {
            return false;
        }
        if inv.w && (s.ea != s.links() as u64 || s.eb != pair_count(k).saturating_sub(s.rels()) as u64) {
            return false;
        }
        true
    }
}

/// Maximum `k` for exhaustive stem enumeration (`2^k` subsets).
pub const STEMS_CAP: usize = 20;

/// Fallible enumeration of all down-closed subsets (stems) of a state, in increasing
/// mask order (`k ≤ STEMS_CAP`, else `Overflow`).
pub fn try_stems(s: &GrowState) -> KResult<Vec<u64>> {
    let k = s.k();
    if k > STEMS_CAP {
        return err(ErrorCode::Overflow, format!("stems: k = {k} exceeds cap {STEMS_CAP}"));
    }
    Ok((0..bit(k)).filter(|&m| s.downclosed(m)).collect())
}

/// All down-closed subsets (stems) of a state, in increasing mask order
/// (returns empty when `k > STEMS_CAP`; prefer [`try_stems`] for checked caps).
pub fn stems(s: &GrowState) -> Vec<u64> {
    try_stems(s).unwrap_or_default()
}

/// Mask → sorted element list.
pub fn mask_list(m: u64) -> Vec<usize> {
    members(m).collect()
}

/// All naturally labelled causets with exactly `n` elements (`n ≤ 8`; beyond
/// is `Overflow` as a declared enumeration cap).
pub fn natural_causets(n: usize) -> KResult<Vec<GrowState>> {
    if n > 8 {
        return err(ErrorCode::Overflow, format!("natural_causets: n = {n} exceeds the cap 8"));
    }
    let mut level = vec![GrowState::empty()];
    for _ in 0..n {
        let mut next = Vec::new();
        for s in &level {
            for st in stems(s) {
                let mut t = s.clone();
                t.prev = s.pasts.clone();
                t.ea = t.ea.saturating_add(u64::from(maximal_in(&s.pasts, st).count_ones()));
                t.eb = t.eb.saturating_add((s.k() as u64).saturating_sub(u64::from(st.count_ones())));
                t.pasts.push(st);
                next.push(t);
            }
        }
        level = next;
    }
    Ok(level)
}

/// All labelled posets on `n ≤ 6` elements, as strict down-set masks.
pub fn labelled_posets(n: usize) -> KResult<Vec<Vec<u64>>> {
    if n > 6 {
        return err(ErrorCode::Overflow, format!("labelled_posets: n = {n} exceeds the cap 6"));
    }
    let mut level: Vec<Vec<u64>> = vec![Vec::new()];
    for k in 0..n {
        let mut next = Vec::new();
        for down in &level {
            let up: Vec<u64> = (0..k).map(|x| (0..k).filter(|&y| down.get(y).copied().unwrap_or(0) & bit(x) != 0).fold(0, |a, y| a | bit(y))).collect();
            for d in 0..bit(k) {
                if !members(d).all(|x| down.get(x).copied().unwrap_or(0) & !d == 0) {
                    continue;
                }
                for u in 0..bit(k) {
                    if u & d != 0 || !members(u).all(|x| up.get(x).copied().unwrap_or(0) & !u == 0) {
                        continue;
                    }
                    if !members(u).all(|y| down.get(y).copied().unwrap_or(0) & d == d) {
                        continue;
                    }
                    let mut nd = down.clone();
                    for y in members(u) {
                        if let Some(v) = nd.get_mut(y) {
                            *v |= bit(k);
                        }
                    }
                    nd.push(d);
                    next.push(nd);
                }
            }
        }
        level = next;
    }
    Ok(level)
}

/// Order from strict down-set masks.
pub fn order_of(down: &[u64]) -> KResult<Order> {
    GrowState { pasts: down.to_vec(), ea: 0, eb: 0, prev: Vec::new() }.order()
}

/// Canonical form: the lexicographically least strict relation bit string over
/// all relabellings (`n ≤ PERM_CAP`).
pub fn canonical(p: &Order) -> KResult<u128> {
    let n = p.n();
    if n > PERM_CAP || n.saturating_mul(n) > 128 {
        return err(ErrorCode::Overflow, format!("canonical: n = {n} exceeds the cap {PERM_CAP}"));
    }
    let mut perm: Vec<usize> = (0..n).collect();
    let mut best = u128::MAX;
    loop {
        let mut key = 0u128;
        for x in 0..n {
            for y in 0..n {
                if x != y && p.le(x, y)? {
                    let (px, py) = (perm.get(x).copied().unwrap_or(0), perm.get(y).copied().unwrap_or(0));
                    let sh = px.saturating_mul(n).saturating_add(py); // < n² ≤ 128
                    key |= 1u128.checked_shl(u32::try_from(sh).unwrap_or(128)).unwrap_or(0);
                }
            }
        }
        best = best.min(key);
        if !next_perm(&mut perm) {
            return Ok(best);
        }
    }
}

/// Lexicographic next permutation; false at the last one.
pub fn next_perm(a: &mut [usize]) -> bool {
    let Some(i) = a.windows(2).rposition(|w| w.first() < w.get(1)) else { return false };
    let piv = a.get(i).copied();
    let Some(j) = a.iter().rposition(|&x| Some(x) > piv) else { return false };
    a.swap(i, j);
    if let Some(tail) = a.get_mut(i.saturating_add(1)..) {
        tail.reverse();
    }
    true
}

/// Isomorphism-class summary of the labelled posets on `n` elements:
/// `[classes, Σ n!/|Aut|, Σ e(P)/|Aut|]` (orbit–stabiliser cross-checks).
pub fn class_sums(n: usize) -> KResult<(usize, u128, u128)> {
    let mut reps: std::collections::BTreeMap<u128, Order> = std::collections::BTreeMap::new();
    for d in labelled_posets(n)? {
        let o = order_of(&d)?;
        reps.entry(canonical(&o)?).or_insert(o);
    }
    let fact: u128 = (1..=n as u128).product();
    let (mut a, mut b) = (0u128, 0u128);
    for o in reps.values() {
        let aut = aut_count(o)?;
        // aut ≥ 1 (the identity is always an automorphism)
        a = a.saturating_add(fact.checked_div(aut).unwrap_or(0));
        b = b.saturating_add(n_linext(o)?.checked_div(aut).unwrap_or(0));
    }
    Ok((reps.len(), a, b))
}

/// Iterate over all `(σ, τ)` pairs of permutations of `0..n` (`n ≤ 6`).
pub fn for_all_2d(n: usize, mut f: impl FnMut(&Order) -> KResult<()>) -> KResult<()> {
    if n > 6 {
        return err(ErrorCode::Overflow, format!("for_all_2d: n = {n} exceeds the cap 6"));
    }
    let mut s: Vec<usize> = (0..n).collect();
    loop {
        let mut t: Vec<usize> = (0..n).collect();
        loop {
            let o = Order2D::new(Perm::new(s.clone())?, Perm::new(t.clone())?)?.to_order()?;
            f(&o)?;
            if !next_perm(&mut t) {
                break;
            }
        }
        if !next_perm(&mut s) {
            return Ok(());
        }
    }
}

/// Is `P` a 2D order? For each linear extension σ the partner τ is forced
/// (comparable pairs agree, incomparable pairs are reversed); it is built and
/// checked by `Order2D` (`n ≤ PERM_CAP`).
pub fn is_2d(p: &Order) -> KResult<bool> {
    let n = p.n();
    if n > PERM_CAP {
        return err(ErrorCode::Overflow, format!("is_2d: n = {n} exceeds the cap {PERM_CAP}"));
    }
    let mut seq: Vec<usize> = (0..n).collect();
    loop {
        let mut pos = vec![0usize; n];
        for (i, &e) in seq.iter().enumerate() {
            if let Some(v) = pos.get_mut(e) {
                *v = i;
            }
        }
        let at = |v: &[usize], i: usize| v.get(i).copied().unwrap_or(0);
        let ext = (0..n).all(|x| (0..n).all(|y| !(x != y && p.le(x, y).unwrap_or(false)) || at(&pos, x) < at(&pos, y)));
        if ext {
            // τ: x before y iff x < y, or x ∥ y and σ puts y before x.
            let before = |x: usize, y: usize| {
                p.le(x, y).unwrap_or(false) || (!p.le(y, x).unwrap_or(false) && at(&pos, y) < at(&pos, x))
            };
            let tr: Vec<usize> = (0..n)
                .map(|x| (0..n).filter(|&y| y != x && before(y, x)).count())
                .collect();
            let Ok(tr_perm) = Perm::new(tr) else {
                if !next_perm(&mut seq) {
                    return Ok(false);
                }
                continue;
            };
            let o = Order2D::new(Perm::new(pos.clone())?, tr_perm)?.to_order()?;
            if o.relation() == p.relation() {
                return Ok(true);
            }
        }
        if !next_perm(&mut seq) {
            return Ok(false);
        }
    }
}

/// Transition dynamics.
#[derive(Debug, Clone)]
#[allow(clippy::large_enum_variant)] // dynamics values are configuration records, not stored in bulk
pub enum Dynamics {
    /// Transitive percolation with probability `p`.
    Percolation(Rat),
    /// Classical sequential growth with couplings `t_0, t_1, …` (missing = 0).
    Csg(Vec<Rat>),
}

fn binom(n: u64, k: u64) -> KResult<Rat> {
    Ok(Rat::from_int(i128::try_from(crate::library::poly::binom(n, k)?).map_err(|_| crate::kernel::error::overflow("binom"))?))
}

fn rpow(mut x: Rat, mut e: u64) -> KResult<Rat> {
    let mut acc = Rat::ONE;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc.mul(x)?;
        }
        e >>= 1;
        if e > 0 {
            x = x.mul(x)?;
        }
    }
    Ok(acc)
}

/// RS99 `λ(ϖ, m) = Σ_{l=m}^{ϖ} C(ϖ−m, l−m) t_l`.
pub fn csg_lambda(t: &[Rat], varpi: u64, m: u64) -> KResult<Rat> {
    if m > varpi {
        return err(ErrorCode::WidthMismatch, format!("csg_lambda: m = {m} > varpi = {varpi}"));
    }
    let mut s = Rat::ZERO;
    for l in m..=varpi {
        let tl = t.get(usize::try_from(l).unwrap_or(usize::MAX)).copied().unwrap_or(Rat::ZERO);
        s = s.add(binom(varpi.saturating_sub(m), l.saturating_sub(m))?.mul(tl)?)?;
    }
    Ok(s)
}

impl Dynamics {
    /// Validate probability parameters (`0 <= p <= 1` for percolation;
    /// nonnegative couplings `t_l >= 0` for CSG).
    pub fn validate(&self) -> KResult<()> {
        match self {
            Dynamics::Percolation(p) => {
                if *p < Rat::ZERO || *p > Rat::ONE {
                    return err(
                        ErrorCode::NotInGrain,
                        format!("percolation probability {p} outside [0, 1]"),
                    );
                }
            }
            Dynamics::Csg(t) => {
                for (i, tl) in t.iter().enumerate() {
                    if *tl < Rat::ZERO {
                        return err(
                            ErrorCode::NotInGrain,
                            format!("CSG coupling t[{i}] = {tl} must be >= 0"),
                        );
                    }
                }
            }
        }
        Ok(())
    }
}

/// Probability of the transition from a `k`-element causet with stem size `ϖ`
/// and `m` maximal stem elements. Percolation: `p^m q^(k−ϖ)` (RS99 eq. 6);
/// CSG: `λ(ϖ,m)/λ(k,0)` (eq. 12); a zero normaliser is `DivisionByZero`.
pub fn transition(d: &Dynamics, k: u64, varpi: u64, m: u64) -> KResult<Rat> {
    d.validate()?;
    if m > varpi || varpi > k {
        return err(ErrorCode::WidthMismatch, format!("transition: invalid (k={k}, varpi={varpi}, m={m})"));
    }
    match d {
        Dynamics::Percolation(p) => rpow(*p, m)?.mul(rpow(Rat::ONE.sub(*p)?, k.saturating_sub(varpi))?),
        Dynamics::Csg(t) => {
            let den = csg_lambda(t, k, 0)?;
            let nz = den.nz().ok_or_else(|| crate::kernel::error::KernelError::new(ErrorCode::DivisionByZero, "λ(k,0) = 0"))?;
            csg_lambda(t, varpi, m)?.div(&nz)
        }
    }
}

/// All naturally labelled `n`-causets with their growth probability (`n ≤ 8`;
/// beyond is `Overflow` as a declared enumeration cap, matching [`natural_causets`]).
pub fn measure(d: &Dynamics, n: usize) -> KResult<Vec<(GrowState, Rat)>> {
    d.validate()?;
    if n > 8 {
        return err(ErrorCode::Overflow, format!("measure: n = {n} exceeds the cap 8"));
    }
    let mut level = vec![(GrowState::empty(), Rat::ONE)];
    for _ in 0..n {
        let mut next = Vec::new();
        for (s, pr) in &level {
            for st in try_stems(s)? {
                let m = u64::from(maximal_in(&s.pasts, st).count_ones());
                let w = transition(d, s.k() as u64, u64::from(st.count_ones()), m)?;
                let mut t = s.clone();
                t.prev = s.pasts.clone();
                t.pasts.push(st);
                t.ea = t.ea.saturating_add(m);
                t.eb = t.eb.saturating_add((s.k() as u64).saturating_sub(u64::from(st.count_ones())));
                next.push((t, pr.mul(w)?));
            }
        }
        level = next;
    }
    Ok(level)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::indexing_slicing)]
mod tests {
    use super::*;
    use crate::kernel::process::run;

    #[test]
    fn counts_and_growth() {
        let nat: Vec<usize> = (0..=6).map(|n| natural_causets(n).unwrap().len()).collect();
        assert_eq!(nat, vec![1, 1, 2, 7, 40, 357, 4824]);
        let lab: Vec<usize> = (0..=4).map(|n| labelled_posets(n).unwrap().len()).collect();
        assert_eq!(lab, vec![1, 1, 3, 19, 219]);
        assert_eq!(class_sums(4).unwrap(), (16, 219, 40));
        let g = Grow { cap: 2, inv: GrowInvariants { order: true, new_maximal: true, old_unchanged: true, natural: true, w: true }, start: GrowState::empty() };
        let t = run(&g, &[GrowInput::Stem(vec![]), GrowInput::Stem(vec![0]), GrowInput::Stem(vec![])]).unwrap();
        assert!(matches!(t.emitted.as_slice(), [Emit::Out(_), Emit::Out(_), Emit::Widen(3)]));
        let bad = run(&g, &[GrowInput::Stem(vec![]), GrowInput::Stem(vec![1])]).unwrap_err();
        assert_eq!((bad.code, bad.step), (ErrorCode::PreconditionFails, Some(2)));
        let p = Rat::ratio(1, 2).unwrap();
        let total = measure(&Dynamics::Percolation(p), 3).unwrap().iter().try_fold(Rat::ZERO, |a, (_, w)| a.add(*w)).unwrap();
        assert_eq!(total, Rat::ONE);
    }

    #[test]
    fn is_2d_three_crown_returns_false_without_panicking() {
        let mut mat = vec![vec![false; 6]; 6];
        for (i, row) in mat.iter_mut().enumerate() {
            if let Some(d) = row.get_mut(i) {
                *d = true;
            }
        }
        for &(a, b) in &[(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)] {
            mat[a][b] = true;
        }
        let o = Order::order(crate::kernel::relation::Rel::from_matrix(&mat).unwrap()).unwrap();
        assert!(!is_2d(&o).unwrap());
    }
}
