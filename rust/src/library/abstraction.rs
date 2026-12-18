//! Sealed finite abstraction certificates: dynamical congruence, nondeterministic
//! worst-case quotients, causal-order coarsening, decimation, Alexandrov profiles,
//! and graph vertex-transitivity witnesses.
//!
//! No projection is silently assumed to commute with dynamics or causal order:
//! - [`CongruenceCert`] verifies deterministic commutation `π(δ(x, i)) = δ̄(π(x), i)` in `O(n · |I|)`.
//! - [`NondetQuotient`] handles non-congruent projections without hidden equiprobability,
//!   returning exact worst-case `Est[Rat]` intervals over reachable microstate fibers.
//! - [`CoarsenCert`] verifies weak acyclic or strong modular order coarsening on `Order[n]`.
//! - [`decimate`] extracts an injective sub-poset `ι : Fin[k] ↪ Fin[n]`.
//! - [`alexandrov_profile`] computes exact `(past_profile, future_profile)` interval counts.
//! - [`verify_vertex_transitive`] verifies a finite graph/lattice automorphism witness.

use std::collections::VecDeque;

use crate::kernel::error::{cert_err, err, CertDetail, ErrorCode, KResult};
use crate::kernel::estimate::{Bound, Est};
use crate::kernel::finset::Set;
use crate::kernel::multiset::MSet;
use crate::kernel::order::Order;

/// Bounds-checked read (every index here is validated earlier; this keeps the code panic-free).
fn ix<T: Copy>(v: &[T], i: usize) -> KResult<T> {
    v.get(i).copied().ok_or_else(|| crate::kernel::error::overflow("abstraction index"))
}

/// Bounds-checked mutable slot.
fn ixm<T>(v: &mut [T], i: usize) -> KResult<&mut T> {
    v.get_mut(i).ok_or_else(|| crate::kernel::error::overflow("abstraction index"))
}

use crate::kernel::projection::Projection;
use crate::kernel::relation::Rel;

use super::rat::Rat;

/// A finite deterministic state machine `(n, |I|, delta)` on `Fin[n]` with inputs `Fin[|I|]`.
/// `delta[s][i]` is the next state in `Fin[n]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteMachine {
    num_states: usize,
    num_inputs: usize,
    delta: Vec<Vec<usize>>,
}

impl FiniteMachine {
    /// Construct and validate a finite deterministic transition table.
    pub fn new(num_states: usize, num_inputs: usize, delta: Vec<Vec<usize>>) -> KResult<FiniteMachine> {
        if num_states == 0 || num_inputs == 0 || delta.len() != num_states {
            return err(
                ErrorCode::WidthMismatch,
                format!("FiniteMachine shape mismatch: states={num_states}, inputs={num_inputs}, rows={}", delta.len()),
            );
        }
        for (s, row) in delta.iter().enumerate() {
            if row.len() != num_inputs {
                return err(
                    ErrorCode::WidthMismatch,
                    format!("FiniteMachine state {s} has {} inputs, expected {num_inputs}", row.len()),
                );
            }
            for (i, &nxt) in row.iter().enumerate() {
                if nxt >= num_states {
                    return err(
                        ErrorCode::WidthMismatch,
                        format!("FiniteMachine delta[{s}][{i}] = {nxt} outside Fin[{num_states}]"),
                    );
                }
            }
        }
        Ok(FiniteMachine { num_states, num_inputs, delta })
    }

    /// Number of states `n`.
    pub fn num_states(&self) -> usize {
        self.num_states
    }
    /// Number of inputs `|I|`.
    pub fn num_inputs(&self) -> usize {
        self.num_inputs
    }
    /// Transition `δ(s, i)`.
    pub fn step(&self, s: usize, i: usize) -> KResult<usize> {
        self.delta
            .get(s)
            .and_then(|r| r.get(i))
            .copied()
            .ok_or_else(|| {
                crate::kernel::error::KernelError::new(
                    ErrorCode::WidthMismatch,
                    format!("FiniteMachine step({s}, {i}) out of bounds ({}, {})", self.num_states, self.num_inputs),
                )
            })
    }
}

/// Sealed dynamical congruence certificate: `π(δ(x, i)) == π(δ(y, i))` whenever `π(x) == π(y)`.
/// Verified in `O(n · |I|)` using one canonical representative per fiber.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CongruenceCert {
    projection: Projection,
    quotient: FiniteMachine,
}

impl CongruenceCert {
    /// Verify congruence of `pi` against `machine` in `O(n · |I|)`.
    /// On failure, returns `CertificateInvalid[congruence]` naming a deterministic
    /// counterexample `(rep, disagree, input)` with `π(rep) == π(disagree)` and
    /// `π(δ(rep, input)) != π(δ(disagree, input))`.
    pub fn verify(machine: &FiniteMachine, pi: &Projection) -> KResult<CongruenceCert> {
        if pi.domain() != machine.num_states() {
            return cert_err(
                CertDetail::Congruence,
                format!("projection domain {} != machine states {}", pi.domain(), machine.num_states()),
            );
        }
        let k = pi.codomain();
        let m = machine.num_inputs();
        let mut rep: Vec<Option<usize>> = vec![None; k];
        let mut q_delta: Vec<Vec<Option<usize>>> = vec![vec![None; m]; k];

        for x in 0..machine.num_states() {
            let c = pi.apply(x)?;
            match ix(&rep, c)? {
                None => {
                    *ixm(&mut rep, c)? = Some(x);
                    for i in 0..m {
                        let nxt = pi.apply(machine.step(x, i)?)?;
                        *ixm(ixm(&mut q_delta, c)?, i)? = Some(nxt);
                    }
                }
                Some(r) => {
                    for i in 0..m {
                        let nxt = pi.apply(machine.step(x, i)?)?;
                        let prev = q_delta.get(c).and_then(|row| row.get(i).copied()).flatten();
                        if prev != Some(nxt) {
                            let r_nxt = prev.unwrap_or(0);
                            return Err(crate::kernel::error::KernelError::new(
                                ErrorCode::CertificateInvalid(CertDetail::Congruence),
                                format!(
                                    "congruence fails for counterexample [rep={r}, disagree={x}, input={i}]: \
                                     pi(delta({r},{i}))={r_nxt} != pi(delta({x},{i}))={nxt}"
                                ),
                            )
                            .with_point(vec![r as i128, x as i128, i as i128]));
                        }
                    }
                }
            }
        }

        // Empty classes (if π is not surjective) self-loop cleanly so quotient is total.
        let mut final_delta = vec![vec![0usize; m]; k];
        for c in 0..k {
            for i in 0..m {
                let qd = q_delta.get(c).and_then(|row| row.get(i).copied()).flatten();
                *ixm(ixm(&mut final_delta, c)?, i)? = qd.unwrap_or(c);
            }
        }
        let quotient = FiniteMachine::new(k, m, final_delta)?;
        Ok(CongruenceCert { projection: pi.clone(), quotient })
    }

    /// The verified projection `π`.
    pub fn projection(&self) -> &Projection {
        &self.projection
    }
    /// The certified deterministic quotient machine on `Fin[k]`.
    pub fn quotient(&self) -> &FiniteMachine {
        &self.quotient
    }
}

/// Nondeterministic quotient of a [`FiniteMachine`] under a (possibly non-congruent) [`Projection`].
/// Tracks exact reachable sets `Set[Fin[k]]` and worst-case [`Est`]`<Rat>` observable intervals
/// with **zero hidden equiprobability**.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NondetQuotient {
    projection: Projection,
    num_inputs: usize,
    /// `table[c][i]` = set of macro-classes reachable from `π⁻¹(c)` on input `i`.
    table: Vec<Vec<Set>>,
}

impl NondetQuotient {
    /// Build the exact nondeterministic quotient transition table `Fin[k] × Fin[|I|] -> Set[Fin[k]]`.
    pub fn from_projection(machine: &FiniteMachine, pi: &Projection) -> KResult<NondetQuotient> {
        if pi.domain() != machine.num_states() {
            return err(
                ErrorCode::WidthMismatch,
                format!("projection domain {} != machine states {}", pi.domain(), machine.num_states()),
            );
        }
        let k = pi.codomain();
        let m = machine.num_inputs();
        let mut table: Vec<Vec<Set>> = (0..k).map(|_| (0..m).map(|_| Set::empty(k)).collect()).collect();
        for x in 0..machine.num_states() {
            let c = pi.apply(x)?;
            for i in 0..m {
                let nxt = pi.apply(machine.step(x, i)?)?;
                ixm(ixm(&mut table, c)?, i)?.insert(nxt)?;
            }
        }
        Ok(NondetQuotient { projection: pi.clone(), num_inputs: m, table })
    }

    /// Reachable macro-classes from class `c` on input `i`.
    pub fn transitions(&self, c: usize, i: usize) -> KResult<&Set> {
        self.table.get(c).and_then(|r| r.get(i)).ok_or_else(|| {
            crate::kernel::error::KernelError::new(
                ErrorCode::WidthMismatch,
                format!("NondetQuotient transitions({c}, {i}) out of bounds"),
            )
        })
    }

    /// Step a set of active macro-classes on input `i`: `⋃_{c ∈ active} table[c][i]`.
    pub fn step_set(&self, active: &Set, i: usize) -> KResult<Set> {
        let k = self.projection.codomain();
        if active.universe() != k {
            return err(ErrorCode::WidthMismatch, format!("active set universe {} != {k}", active.universe()));
        }
        let mut out = Set::empty(k);
        for c in active.iter() {
            let nexts = self.transitions(c, i)?;
            out = out.union(nexts)?;
        }
        Ok(out)
    }

    /// Certified worst-case observable interval `[min, max]` across all microstates
    /// in `⋃_{c ∈ active} π⁻¹(c)`. Returns an `Est[Rat]` with `Bound::Interval { lo, hi }`
    /// and midpoint `(lo + hi) / 2`, making zero distributional assumptions.
    pub fn observable_interval(&self, active: &Set, obs: &[Rat]) -> KResult<Est<Rat>> {
        let k = self.projection.codomain();
        if active.universe() != k {
            return err(ErrorCode::WidthMismatch, format!("active set universe {} != {k}", active.universe()));
        }
        let n = self.projection.domain();
        if obs.len() != n {
            return err(ErrorCode::WidthMismatch, format!("observable len {} != domain {n}", obs.len()));
        }
        let mut lo: Option<Rat> = None;
        let mut hi: Option<Rat> = None;
        let mut count: u128 = 0;
        for c in active.iter() {
            for x in self.projection.fiber(c)? {
                let v = ix(obs, x)?;
                count = count.saturating_add(1);
                lo = Some(match lo {
                    None => v,
                    Some(cur) => if v < cur { v } else { cur },
                });
                hi = Some(match hi {
                    None => v,
                    Some(cur) => if v > cur { v } else { cur },
                });
            }
        }
        let (Some(lo_v), Some(hi_v)) = (lo, hi) else {
            return err(ErrorCode::WidthMismatch, "observable_interval requires at least one reachable microstate");
        };
        let two = crate::kernel::scalar::NonZero::new(Rat::from_int(2))
            .ok_or_else(|| crate::kernel::error::KernelError::new(ErrorCode::DivisionByZero, "2 != 0"))?;
        let mid = lo_v.add(hi_v)?.div(&two)?;
        Est::new(
            mid,
            u64::try_from(count).map_err(|_| crate::kernel::error::KernelError::new(crate::kernel::error::ErrorCode::Overflow, "nondet quotient observation count exceeds u64"))?,
            Bound::Interval { lo: lo_v, hi: hi_v },
            "nondet-quotient-worst-case",
        )
    }
}

/// Coarsening strictness for causal-order projections.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CoarsenMode {
    /// Quotient relation `c1 < c2` iff `∃ x ∈ π⁻¹(c1), y ∈ π⁻¹(c2)` with `x < y`;
    /// verified acyclic via Kahn's topological sort and closed transitively.
    WeakAcyclic,
    /// Modular / order-congruent coarsening: acyclic AND whenever `c1 < c2` in the quotient,
    /// EVERY `x ∈ π⁻¹(c1)` and EVERY `y ∈ π⁻¹(c2)` satisfies `x < y` in the fine order.
    StrongCongruent,
}

/// Sealed causal-order coarsening certificate on `Order[n]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoarsenCert {
    mode: CoarsenMode,
    projection: Projection,
    coarse_order: Order,
}

impl CoarsenCert {
    /// Verify coarsening of `order` under `pi` with the requested `mode`.
    pub fn verify(order: &Order, pi: &Projection, mode: CoarsenMode) -> KResult<CoarsenCert> {
        let n = order.n();
        if pi.domain() != n {
            return cert_err(
                CertDetail::CoarsenOrder,
                format!("projection domain {} != order size {n}", pi.domain()),
            );
        }
        let k = pi.codomain();
        let mut adj = vec![vec![false; k]; k];
        for x in 0..n {
            let cx = pi.apply(x)?;
            for y in 0..n {
                if x != y && order.le(x, y)? {
                    let cy = pi.apply(y)?;
                    if cx != cy {
                        *ixm(ixm(&mut adj, cx)?, cy)? = true;
                    }
                }
            }
        }

        // Kahn's topological sort for acyclicity.
        let mut indeg = vec![0usize; k];
        for row in &adj {
            for (j, &edge) in row.iter().enumerate() {
                if edge {
                    let d = ixm(&mut indeg, j)?;
                    *d = d.saturating_add(1);
                }
            }
        }
        let mut q = VecDeque::new();
        for (c, &d) in indeg.iter().enumerate() {
            if d == 0 {
                q.push_back(c);
            }
        }
        let mut visited = 0usize;
        while let Some(u) = q.pop_front() {
            visited = visited.saturating_add(1);
            let row_u = adj.get(u).cloned().unwrap_or_default();
            for (v, &edge) in row_u.iter().enumerate() {
                if edge {
                    let d = ixm(&mut indeg, v)?;
                    *d = d.saturating_sub(1);
                    if ix(&indeg, v)? == 0 {
                        q.push_back(v);
                    }
                }
            }
        }
        if visited != k {
            return cert_err(
                CertDetail::CoarsenOrder,
                "quotient relation contains a causal cycle (not a valid partial order)",
            );
        }

        // Reflexive-transitive closure via Warshall.
        let mut reach = adj;
        for (i, row) in reach.iter_mut().enumerate() {
            if let Some(d) = row.get_mut(i) {
                *d = true;
            }
        }
        let flag = |m: &[Vec<bool>], a: usize, b: usize| m.get(a).and_then(|r| r.get(b)).copied().unwrap_or(false);
        for mid in 0..k {
            for i in 0..k {
                if flag(&reach, i, mid) {
                    for j in 0..k {
                        if flag(&reach, mid, j) {
                            if let Some(slot) = reach.get_mut(i).and_then(|r| r.get_mut(j)) {
                                *slot = true;
                            }
                        }
                    }
                }
            }
        }

        // StrongCongruent check: whenever c1 < c2 in reach, ALL x in fiber(c1), y in fiber(c2) have x < y.
        if mode == CoarsenMode::StrongCongruent {
            let fibers = pi.fibers();
            for (c1, f1) in fibers.iter().enumerate() {
                for (c2, f2) in fibers.iter().enumerate() {
                    if c1 != c2 && flag(&reach, c1, c2) {
                        for &x in f1 {
                            for &y in f2 {
                                if !order.le(x, y)? {
                                    return cert_err(
                                        CertDetail::CoarsenOrder,
                                        format!(
                                            "strong congruence fails: class {c1} < class {c2}, \
                                             but fine event {x} is not <= {y}"
                                        ),
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut rel = Rel::empty(k);
        for (i, row) in reach.iter().enumerate() {
            for (j, &b) in row.iter().enumerate() {
                if b {
                    rel.insert(i, j)?;
                }
            }
        }
        let coarse_order = Order::order(rel)?;
        Ok(CoarsenCert { mode, projection: pi.clone(), coarse_order })
    }

    /// Coarsening mode verified.
    pub fn mode(&self) -> CoarsenMode {
        self.mode
    }
    /// The verified projection `π`.
    pub fn projection(&self) -> &Projection {
        &self.projection
    }
    /// The certified coarse partial order on `Fin[k]`.
    pub fn coarse_order(&self) -> &Order {
        &self.coarse_order
    }
}

/// Count micro-events per macro-cell (`|π⁻¹(c)|`) for a causal order projection -> `MSet[k, w]`.
pub fn order_volume_count(order: &Order, pi: &Projection, mult_width: u32) -> KResult<MSet> {
    if pi.domain() != order.n() {
        return err(
            ErrorCode::WidthMismatch,
            format!("projection domain {} != order size {}", pi.domain(), order.n()),
        );
    }
    let rec = pi.classify_recoverable(mult_width)?;
    Ok(rec.counts().clone())
}

/// Injective sub-poset decimation `ι : Fin[k] ↪ Fin[n]` preserving the induced causal order.
pub fn decimate(order: &Order, inclusion: &[usize]) -> KResult<Order> {
    let n = order.n();
    let k = inclusion.len();
    let mut seen = Set::empty(n);
    for (idx, &ev) in inclusion.iter().enumerate() {
        if ev >= n {
            return err(ErrorCode::WidthMismatch, format!("decimate inclusion[{idx}] = {ev} >= {n}"));
        }
        if seen.contains(ev)? {
            return cert_err(
                CertDetail::CoarsenOrder,
                format!("decimate inclusion is not injective: duplicate event {ev}"),
            );
        }
        seen.insert(ev)?;
    }
    let mut rel = Rel::empty(k);
    for i in 0..k {
        for j in 0..k {
            if order.le(ix(inclusion, i)?, ix(inclusion, j)?)? {
                rel.insert(i, j)?;
            }
        }
    }
    Order::order(rel)
}

/// Compute the exact discrete Alexandrov interval profile `(past_profile, future_profile)`
/// at `event` in `order`:
/// - `past_profile[m]` = number of strict predecessors `p < event` whose open causal interval
///   `{z : p < z < event}` has exact cardinality `m`.
/// - `future_profile[m]` = number of strict successors `f > event` whose open causal interval
///   `{z : event < z < f}` has exact cardinality `m`.
pub fn alexandrov_profile(order: &Order, event: usize) -> KResult<(Vec<usize>, Vec<usize>)> {
    let n = order.n();
    if event >= n {
        return err(ErrorCode::WidthMismatch, format!("event {event} >= order size {n}"));
    }
    let mut past_counts: Vec<usize> = Vec::new();
    let mut future_counts: Vec<usize> = Vec::new();

    for p in 0..n {
        if p != event && order.le(p, event)? {
            let mut iv = 0usize;
            for z in 0..n {
                if z != p && z != event && order.le(p, z)? && order.le(z, event)? {
                    iv = iv.saturating_add(1);
                }
            }
            if iv >= past_counts.len() {
                past_counts.resize(iv.saturating_add(1), 0);
            }
            let c = ixm(&mut past_counts, iv)?;
            *c = c.saturating_add(1);
        }
    }

    for f in 0..n {
        if f != event && order.le(event, f)? {
            let mut iv = 0usize;
            for z in 0..n {
                if z != event && z != f && order.le(event, z)? && order.le(z, f)? {
                    iv = iv.saturating_add(1);
                }
            }
            if iv >= future_counts.len() {
                future_counts.resize(iv.saturating_add(1), 0);
            }
            let c = ixm(&mut future_counts, iv)?;
            *c = c.saturating_add(1);
        }
    }

    Ok((past_counts, future_counts))
}

/// Verify that a finite graph/lattice `adj` on `Fin[n]` is vertex-transitive via
/// an explicit list of automorphism generators (each a permutation of `0..n`).
/// Checks:
/// 1. Every generator is a valid bijection on `Fin[n]`.
/// 2. Every generator preserves exact adjacency `u -> v <=> g(u) -> g(v)`.
/// 3. The orbit of vertex `0` under the generated subgroup covers all `n` vertices.
pub fn verify_vertex_transitive(adj: &[Vec<usize>], generators: &[Vec<usize>]) -> KResult<()> {
    let n = adj.len();
    if n == 0 {
        return cert_err(CertDetail::SymForm, "graph must be non-empty");
    }
    if generators.is_empty() {
        return cert_err(CertDetail::SymForm, "vertex-transitivity requires at least one generator");
    }
    let mut mat = vec![vec![false; n]; n];
    for (u, nbrs) in adj.iter().enumerate() {
        for &v in nbrs {
            if v >= n {
                return err(ErrorCode::WidthMismatch, format!("adjacency target {v} >= {n}"));
            }
            *ixm(ixm(&mut mat, u)?, v)? = true;
        }
    }

    for (gi, g) in generators.iter().enumerate() {
        if g.len() != n {
            return cert_err(CertDetail::SymForm, format!("generator {gi} length {} != {n}", g.len()));
        }
        let mut seen = vec![false; n];
        for &img in g {
            if img >= n || ix(&seen, img)? {
                return cert_err(CertDetail::SymForm, format!("generator {gi} is not a permutation of Fin[{n}]"));
            }
            *ixm(&mut seen, img)? = true;
        }
        for u in 0..n {
            for v in 0..n {
                let (gu, gv) = (ix(g, u)?, ix(g, v)?);
                let lhs = mat.get(u).and_then(|r| r.get(v)).copied().unwrap_or(false);
                let rhs = mat.get(gu).and_then(|r| r.get(gv)).copied().unwrap_or(false);
                if lhs != rhs {
                    return cert_err(
                        CertDetail::SymForm,
                        format!("generator {gi} fails to preserve adjacency on ({u}, {v})"),
                    );
                }
            }
        }
    }

    // BFS orbit of vertex 0 under generators.
    let mut visited = vec![false; n];
    let mut q = VecDeque::new();
    if let Some(v0) = visited.first_mut() {
        *v0 = true;
    }
    q.push_back(0usize);
    let mut reached = 1usize;
    while let Some(u) = q.pop_front() {
        for g in generators {
            let v = ix(g, u)?;
            if !ix(&visited, v)? {
                *ixm(&mut visited, v)? = true;
                reached = reached.saturating_add(1);
                q.push_back(v);
            }
        }
    }
    if reached != n {
        return cert_err(
            CertDetail::SymForm,
            format!("generators are not vertex-transitive: orbit of 0 has size {reached} != {n}"),
        );
    }
    Ok(())
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn congruence_and_nondet_quotient_worst_case() {
        // 4-state mod-4 counter (0 -> 1 -> 2 -> 3 -> 0) under parity projection {0,2}->0, {1,3}->1.
        let m4 = FiniteMachine::new(4, 1, vec![vec![1], vec![2], vec![3], vec![0]]).unwrap();
        let parity = Projection::new(2, vec![0, 1, 0, 1]).unwrap();
        let cert = CongruenceCert::verify(&m4, &parity).unwrap();
        assert_eq!(cert.quotient().step(0, 0).unwrap(), 1);
        assert_eq!(cert.quotient().step(1, 0).unwrap(), 0);

        // Non-congruent projection: {0, 1} -> 0, {2, 3} -> 1.
        // State 0 -> 1 (class 0) but state 1 -> 2 (class 1)!
        let bad_pi = Projection::new(2, vec![0, 0, 1, 1]).unwrap();
        let err = CongruenceCert::verify(&m4, &bad_pi).unwrap_err();
        assert_eq!(err.code, ErrorCode::CertificateInvalid(CertDetail::Congruence));
        assert!(err.detail.contains("rep=0, disagree=1, input=0"));

        // Nondeterministic quotient handles non-congruent projection with exact Est[Rat] bounds.
        let nq = NondetQuotient::from_projection(&m4, &bad_pi).unwrap();
        let mut s0 = Set::empty(2);
        s0.insert(0).unwrap();
        let next = nq.step_set(&s0, 0).unwrap();
        assert!(next.contains(0).unwrap() && next.contains(1).unwrap());
        let obs = vec![Rat::from_int(10), Rat::from_int(20), Rat::from_int(50), Rat::from_int(100)];
        let est = nq.observable_interval(&s0, &obs).unwrap();
        assert_eq!(est.n().value(), 2);
        assert_eq!(*est.declassify_for_report(), Rat::from_int(15));
    }

    #[test]
    fn coarsen_order_decimate_alexandrov_and_vertex_transitivity() {
        // 4-element diamond: 0 < 1, 0 < 2, 1 < 3, 2 < 3.
        let mut r = Rel::empty(4);
        for &(a, b) in &[(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3)] {
            r.insert(a, b).unwrap();
        }
        let ord = Order::order(r).unwrap();

        // Coarsen {1, 2} -> class 1, 0 -> 0, 3 -> 2: strong modular congruence!
        let pi = Projection::new(3, vec![0, 1, 1, 2]).unwrap();
        let sc = CoarsenCert::verify(&ord, &pi, CoarsenMode::StrongCongruent).unwrap();
        assert!(sc.coarse_order().le(0, 2).unwrap());
        let vol = order_volume_count(&ord, &pi, 8).unwrap();
        assert_eq!(vol.counts(), &[1, 2, 1]);

        // Coarsen {0, 3} -> 0, {1, 2} -> 1 creates a cycle 0 < 1 < 0 -> rejected!
        let cyc = Projection::new(2, vec![0, 1, 1, 0]).unwrap();
        assert_eq!(
            CoarsenCert::verify(&ord, &cyc, CoarsenMode::WeakAcyclic).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::CoarsenOrder)
        );

        // Decimate to [0, 1, 3]: 3-element chain.
        let dec = decimate(&ord, &[0, 1, 3]).unwrap();
        assert_eq!(dec.n(), 3);
        assert!(dec.le(0, 2).unwrap());

        // Alexandrov profile at event 3 (past: 1,2 have 0 between; 0 has 2 between -> [2, 0, 1], future: []).
        let (past, future) = alexandrov_profile(&ord, 3).unwrap();
        assert_eq!(past, vec![2, 0, 1]);
        assert!(future.is_empty());

        // 4-cycle C4 is vertex-transitive via cyclic shift [1, 2, 3, 0].
        let c4 = vec![vec![1, 3], vec![0, 2], vec![1, 3], vec![0, 2]];
        verify_vertex_transitive(&c4, &[vec![1, 2, 3, 0]]).unwrap();
    }
}
