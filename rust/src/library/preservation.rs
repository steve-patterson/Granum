//! Information and conclusion preservation analyses (`spec: "0.5"`).
//!
//! Every analysis answers a concrete preservation question over finite, exact
//! structures built on existing kernel and library types:
//!
//! - [`determines`]: Does an initial projection label determine a requested
//!   observable after a fixed input sequence? If not, returns the
//!   lexicographically least conflicting state pair and the coarsest sufficient
//!   refinement `ρ(x) = (π(x), A(x))`.
//! - [`endpoints`]: Does iterating the one-step abstract quotient relation
//!   produce exactly the attainable final labels? If not, returns the
//!   lexicographically smallest spurious abstract path and the surviving
//!   concrete state sets at every tick.
//! - [`commutes`]: Does a state permutation commute with every transition of a
//!   finite machine (`g(step(x, i)) == step(g(x), i)`)?
//! - [`direct_support`]: Does a weak-acyclic order quotient introduce any
//!   closure-only comparison between classes that has no direct witnessing pair
//!   in the fine order?
//! - [`truncate`]: Does dropping terms of degree `>= below` from a univariate
//!   integer polynomial preserve a predicate across a finite sample set?
//! - [`rescale`]: Does Euclidean rescaling by `divisor` (with checked narrowing
//!   to symmetric `Z[bits]`) preserve a predicate across a finite sample set?
//!
//! Well-formed refutations return `Ok(Decision::Refuted { evidence, witness })`;
//! invalid preconditions, cyclic quotients, or width overflows return
//! `Err(KernelError)`.

use std::collections::BTreeMap;

use crate::kernel::bigint::BigInt;
use crate::kernel::error::{err, ErrorCode, KResult};
use crate::kernel::finset::Set;
use crate::kernel::grain::Grain;
use crate::kernel::order::{Order, Perm};
use crate::kernel::projection::Projection;
use crate::kernel::scalar::Z;

use super::abstraction::{CoarsenCert, CoarsenMode, FiniteMachine, NondetQuotient};
use super::mpoly::Poly;
use super::rat::Rat;

/// Default work-budget caps checked before allocating or expanding analyses.
pub mod limits {
    /// Maximum number of states or events per claim.
    pub const MAX_STATES: usize = 4096;
    /// Maximum number of input columns in a finite machine.
    pub const MAX_INPUTS: usize = 256;
    /// Maximum input-sequence horizon length.
    pub const MAX_HORIZON: usize = 4096;
    /// Maximum polynomial coefficient count (degree + 1).
    pub const MAX_COEFFS: usize = 256;
    /// Maximum number of integer samples for `truncate` / `rescale`.
    pub const MAX_SAMPLES: usize = 4096;
    /// Maximum estimated unit operations (`states * classes * horizon`, etc.).
    pub const MAX_WORK: u64 = 2_000_000;
}

/// Outcome of a well-formed preservation check: either the claimed preservation
/// holds, or it is refuted with structured evidence and a canonical witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decision<E, W> {
    /// Preservation holds across the entire declared finite domain.
    Preserved(E),
    /// Preservation fails; `witness` exhibits the canonical counterexample.
    Refuted {
        /// Full per-class or pointwise evidence computed for the check.
        evidence: E,
        /// Canonical counterexample witness.
        witness: W,
    },
}

impl<E, W> Decision<E, W> {
    /// True iff preservation held.
    pub fn holds(&self) -> bool {
        matches!(self, Decision::Preserved(_))
    }
}

/// Per-label answer sets and canonical coarsest sufficient refinement from [`determines`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AnswerTable {
    /// Sorted, deduplicated observable answers per initial label `0..k`.
    pub answers: Vec<Vec<i64>>,
    /// Coarsest sufficient refinement `ρ(x) = (π(x), A(x))`, numbered by first appearance.
    pub refinement: Vec<usize>,
}

/// Lexicographically least conflicting state pair for [`determines`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairWitness {
    /// `[i, j]` with `i < j`, `π(i) == π(j)`, and `answers[0] != answers[1]`.
    pub states: [usize; 2],
    /// Observable answers `[A(i), A(j)]` in state order.
    pub answers: [i64; 2],
}

/// Exact vs. iterated-quotient endpoint sets from [`endpoints`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EndpointTable {
    /// Sorted, deduplicated attainable final labels per starting class `0..k`.
    pub exact: Vec<Vec<usize>>,
    /// Sorted, deduplicated labels reachable by iterating one-step abstract transitions.
    pub projected: Vec<Vec<usize>>,
}

/// Canonical spurious abstract path and concrete survivor sets from [`endpoints`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpuriousPath {
    /// Lexicographically smallest abstract label path `[c_0, ..., c_T]` reaching an extra endpoint.
    pub labels: Vec<usize>,
    /// Concrete surviving states at each tick `0..=T` (the final set is empty).
    pub survivors: Vec<Vec<usize>>,
}

/// First state/input mismatch where `g(step(x, i)) != step(g(x), i)` in [`commutes`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonCommuting {
    /// State index `x`.
    pub state: usize,
    /// Input column index `i`.
    pub input: usize,
    /// `g(step(x, i))`.
    pub move_then_transform: usize,
    /// `step(g(x), i)`.
    pub transform_then_move: usize,
}

/// Shortest closure-only comparison in a weak-acyclic order quotient from [`direct_support`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureOnly {
    /// Shortest class chain `[c_0, ..., c_L]` (`L >= 2`) whose endpoints lack direct fine support.
    pub labels: Vec<usize>,
    /// Lexicographically least fine witnessing pair `[x, y]` for each step `(c_t, c_{t+1})`.
    pub fine_edges: Vec<[usize; 2]>,
}

/// Pointwise count predicate evaluated in the original output grain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CountPred {
    /// True iff `x ≡ 0 (mod 2)`.
    Even,
    /// True iff `x > value`.
    Gt(i64),
    /// True iff `x >= value`.
    Ge(i64),
    /// True iff `x < value`.
    Lt(i64),
    /// True iff `x <= value`.
    Le(i64),
    /// True iff `x == value`.
    Eq(i64),
}

impl CountPred {
    fn eval(&self, x: BigInt) -> KResult<bool> {
        match *self {
            CountPred::Even => Ok(x.div_rem_euclid(BigInt::from_i128(2))?.1.is_zero()),
            CountPred::Gt(t) => Ok(x > BigInt::from_i128(i128::from(t))),
            CountPred::Ge(t) => Ok(x >= BigInt::from_i128(i128::from(t))),
            CountPred::Lt(t) => Ok(x < BigInt::from_i128(i128::from(t))),
            CountPred::Le(t) => Ok(x <= BigInt::from_i128(i128::from(t))),
            CountPred::Eq(t) => Ok(x == BigInt::from_i128(i128::from(t))),
        }
    }
}

/// Earliest sample where the simplified value flips the predicate answer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChangedAnswer {
    /// Zero-based index into the supplied `samples` list.
    pub index: usize,
    /// Predicate value on the original count.
    pub original: bool,
    /// Predicate value on the simplified / reconstructed count.
    pub simplified: bool,
}

/// Exact symbolic and pointwise evidence from [`truncate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TruncateEvidence {
    /// Trimmed coefficients of the retained polynomial `K` (ascending degree; `[]` for 0).
    pub kept: Vec<i64>,
    /// Trimmed coefficients of the omitted remainder `R = P - K` (ascending degree; `[]` for 0).
    pub remainder: Vec<i64>,
    /// Exact `[min, max]` of `P(x) - K(x)` over all supplied samples.
    pub residual_range: [BigInt; 2],
    /// Earliest sample index maximizing `|P(x) - K(x)|`.
    pub max_abs_index: usize,
}

/// Exact Euclidean division and pointwise evidence from [`rescale`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RescaleEvidence {
    /// Coarsened output grain of the quotients (`input_grain * divisor`).
    pub output_grain: Grain,
    /// Narrowed Euclidean quotients `q_i` (`x_i = divisor * q_i + r_i`, `0 <= r_i < divisor`).
    pub quotients: Vec<i128>,
    /// Euclidean remainders `r_i` in the original grain.
    pub remainders: Vec<i128>,
    /// Exact `[min, max]` of `x_i - divisor * q_i` over all supplied samples.
    pub residual_range: [BigInt; 2],
    /// Earliest sample index maximizing `|x_i - divisor * q_i|`.
    pub max_abs_index: usize,
}

fn require_surjective_projection(projection: &Projection, n: usize) -> KResult<()> {
    if projection.domain() != n {
        return err(
            ErrorCode::WidthMismatch,
            format!("projection domain {} != size {n}", projection.domain()),
        );
    }
    if !projection.is_surjective() {
        return err(
            ErrorCode::NotCanonical,
            "projection map must cover every class 0..k-1 surjectively",
        );
    }
    Ok(())
}

fn advance(machine: &FiniteMachine, mut state: usize, inputs: &[usize]) -> KResult<usize> {
    for &a in inputs {
        state = machine.step(state, a)?;
    }
    Ok(state)
}

/// Check whether an initial projection label determines `observe[final_state]`
/// after running `machine` along `inputs`.
pub fn determines(
    machine: &FiniteMachine,
    projection: &Projection,
    inputs: &[usize],
    observe: &[i64],
) -> KResult<Decision<AnswerTable, PairWitness>> {
    let n = machine.num_states();
    require_surjective_projection(projection, n)?;
    if observe.len() != n {
        return err(
            ErrorCode::WidthMismatch,
            format!("observable length {} != state count {n}", observe.len()),
        );
    }
    let m = machine.num_inputs();
    check_determines_budget(n, m, inputs.len())
        .map_err(|msg| crate::kernel::error::KernelError::new(ErrorCode::Overflow, msg))?;
    for (t, &a) in inputs.iter().enumerate() {
        if a >= m {
            return err(
                ErrorCode::WidthMismatch,
                format!("input[{t}] = {a} out of range 0..{m}"),
            );
        }
    }
    let k = projection.codomain();
    let mut ans = Vec::with_capacity(n);
    let mut class_answers: Vec<Vec<i64>> = vec![Vec::new(); k];
    let mut first_in_class: Vec<Option<usize>> = vec![None; k];
    let mut first_conflict: Vec<Option<usize>> = vec![None; k];

    for x in 0..n {
        let end = advance(machine, x, inputs)?;
        let a = *observe
            .get(end)
            .ok_or_else(|| crate::kernel::error::KernelError::new(ErrorCode::WidthMismatch, "observable index"))?;
        ans.push(a);
        let c = projection.apply(x)?;
        if let Some(bucket) = class_answers.get_mut(c) {
            bucket.push(a);
        }
        match first_in_class.get(c).copied().flatten() {
            None => {
                if let Some(slot) = first_in_class.get_mut(c) {
                    *slot = Some(x);
                }
            }
            Some(first) => {
                let first_ans = ans.get(first).copied();
                if first_ans != Some(a) && first_conflict.get(c).copied().flatten().is_none() {
                    if let Some(slot) = first_conflict.get_mut(c) {
                        *slot = Some(x);
                    }
                }
            }
        }
    }

    for bucket in &mut class_answers {
        bucket.sort_unstable();
        bucket.dedup();
    }

    // Lexicographically least conflicting pair (i, j) across all classes.
    let mut best_pair: Option<(usize, usize)> = None;
    for c in 0..k {
        if let (Some(i), Some(j)) = (
            first_in_class.get(c).copied().flatten(),
            first_conflict.get(c).copied().flatten(),
        ) {
            best_pair = Some(match best_pair {
                Some(prev) if prev <= (i, j) => prev,
                _ => (i, j),
            });
        }
    }

    // Coarsest sufficient refinement ρ(x) = (π(x), A(x)), dense codes by first appearance.
    let mut codes: BTreeMap<(usize, i64), usize> = BTreeMap::new();
    let mut refinement = Vec::with_capacity(n);
    for (x, &a) in ans.iter().enumerate() {
        let key = (projection.apply(x)?, a);
        let next_code = codes.len();
        let code = *codes.entry(key).or_insert(next_code);
        refinement.push(code);
    }

    let evidence = AnswerTable { answers: class_answers, refinement };
    match best_pair {
        None => Ok(Decision::Preserved(evidence)),
        Some((i, j)) => {
            let ai = ans.get(i).copied().unwrap_or(0);
            let aj = ans.get(j).copied().unwrap_or(0);
            Ok(Decision::Refuted {
                evidence,
                witness: PairWitness { states: [i, j], answers: [ai, aj] },
            })
        }
    }
}

/// Check whether iterating the one-step abstract quotient relation along `inputs`
/// yields exactly the attainable final labels for every starting class.
pub fn endpoints(
    machine: &FiniteMachine,
    projection: &Projection,
    inputs: &[usize],
) -> KResult<Decision<EndpointTable, SpuriousPath>> {
    let n = machine.num_states();
    require_surjective_projection(projection, n)?;
    let m = machine.num_inputs();
    let k = projection.codomain();
    check_endpoints_budget(n, m, k, inputs.len())
        .map_err(|msg| crate::kernel::error::KernelError::new(ErrorCode::Overflow, msg))?;
    for (t, &a) in inputs.iter().enumerate() {
        if a >= m {
            return err(
                ErrorCode::WidthMismatch,
                format!("input[{t}] = {a} out of range 0..{m}"),
            );
        }
    }
    let mut exact: Vec<Vec<usize>> = vec![Vec::new(); k];
    for x in 0..n {
        let start_c = projection.apply(x)?;
        let end_c = projection.apply(advance(machine, x, inputs)?)?;
        if let Some(bucket) = exact.get_mut(start_c) {
            bucket.push(end_c);
        }
    }
    for bucket in &mut exact {
        bucket.sort_unstable();
        bucket.dedup();
    }

    let nq = NondetQuotient::from_projection(machine, projection)?;
    let mut projected: Vec<Vec<usize>> = Vec::with_capacity(k);
    for start_c in 0..k {
        let mut active = Set::from_members(k, &[start_c])?;
        for &a in inputs {
            active = nq.step_set(&active, a)?;
        }
        projected.push(active.iter().collect());
    }

    // Find lexicographically least starting class `start_c` that has any extra endpoint
    // in `projected[start_c] \ exact[start_c]`, and collect ALL extra endpoints for it
    // so backward reachability finds the lexicographically smallest entire path.
    let mut first_offending: Option<(usize, Vec<usize>)> = None;
    for c in 0..k {
        let ex = exact.get(c).map(Vec::as_slice).unwrap_or(&[]);
        let pr = projected.get(c).map(Vec::as_slice).unwrap_or(&[]);
        // Every exact endpoint must be present in projected (soundness invariant).
        for &e in ex {
            if pr.binary_search(&e).is_err() {
                return err(
                    ErrorCode::NotCanonical,
                    format!("internal invariant: exact endpoint {e} missing from projected set of class {c}"),
                );
            }
        }
        if first_offending.is_none() {
            let extras: Vec<usize> = pr.iter().copied().filter(|p| ex.binary_search(p).is_err()).collect();
            if !extras.is_empty() {
                first_offending = Some((c, extras));
            }
        }
    }

    let evidence = EndpointTable { exact, projected };
    let Some((start_c, extra_ends)) = first_offending else {
        return Ok(Decision::Preserved(evidence));
    };

    // Backward reachability from ALL extra endpoints of `start_c` so the forward
    // greedy walk picks the lexicographically smallest entire label sequence.
    let horizon = inputs.len();
    let mut can_reach: Vec<Vec<bool>> = vec![vec![false; k]; horizon.saturating_add(1)];
    if let Some(last_row) = can_reach.get_mut(horizon) {
        for target_c in extra_ends {
            if let Some(slot) = last_row.get_mut(target_c) {
                *slot = true;
            }
        }
    }
    for t in (0..horizon).rev() {
        let a = inputs.get(t).copied().unwrap_or(0);
        let next_t = t.saturating_add(1);
        for u in 0..k {
            let tr = nq.transitions(u, a)?;
            let reaches = tr
                .iter()
                .any(|v| can_reach.get(next_t).and_then(|r| r.get(v)).copied().unwrap_or(false));
            if let Some(slot) = can_reach.get_mut(t).and_then(|r| r.get_mut(u)) {
                *slot = reaches;
            }
        }
    }

    let mut labels = Vec::with_capacity(horizon.saturating_add(1));
    labels.push(start_c);
    let mut cur = start_c;
    for (t, &a) in inputs.iter().enumerate() {
        let next_t = t.saturating_add(1);
        let tr = nq.transitions(cur, a)?;
        let Some(next_c) = tr
            .iter()
            .find(|&v| can_reach.get(next_t).and_then(|r| r.get(v)).copied().unwrap_or(false))
        else {
            return err(
                ErrorCode::NotCanonical,
                "internal invariant: failed to reconstruct spurious path",
            );
        };
        labels.push(next_c);
        cur = next_c;
    }

    // Replay concrete survivors along `labels` from fiber(start_c).
    let fibers = projection.fibers();
    let mut survivors: Vec<Vec<usize>> = Vec::with_capacity(horizon.saturating_add(1));
    let init_fiber = fibers.get(start_c).cloned().unwrap_or_default();
    survivors.push(init_fiber);
    for (t, &a) in inputs.iter().enumerate() {
        let want_label = labels.get(t.saturating_add(1)).copied().unwrap_or(0);
        let prev = survivors.get(t).map(Vec::as_slice).unwrap_or(&[]);
        let mut next_surv = Vec::new();
        for &x in prev {
            let y = machine.step(x, a)?;
            if projection.apply(y)? == want_label {
                next_surv.push(y);
            }
        }
        next_surv.sort_unstable();
        next_surv.dedup();
        survivors.push(next_surv);
    }

    if survivors.last().is_some_and(|s| !s.is_empty()) {
        return err(
            ErrorCode::NotCanonical,
            "internal invariant: reconstructed spurious path retained concrete survivors",
        );
    }

    Ok(Decision::Refuted {
        evidence,
        witness: SpuriousPath { labels, survivors },
    })
}

/// Check whether a state permutation `perm` commutes with every transition of `machine`:
/// `perm(step(x, i)) == step(perm(x), i)` for all states `x` and inputs `i`.
pub fn commutes(machine: &FiniteMachine, perm: &Perm) -> KResult<Decision<(), NonCommuting>> {
    let n = machine.num_states();
    if perm.n() != n {
        return err(
            ErrorCode::WidthMismatch,
            format!("permutation size {} != state count {n}", perm.n()),
        );
    }
    let m = machine.num_inputs();
    check_commutes_budget(n, m)
        .map_err(|msg| crate::kernel::error::KernelError::new(ErrorCode::Overflow, msg))?;
    for x in 0..n {
        let gx = perm.apply(x)?;
        for i in 0..m {
            let move_then_transform = perm.apply(machine.step(x, i)?)?;
            let transform_then_move = machine.step(gx, i)?;
            if move_then_transform != transform_then_move {
                return Ok(Decision::Refuted {
                    evidence: (),
                    witness: NonCommuting {
                        state: x,
                        input: i,
                        move_then_transform,
                        transform_then_move,
                    },
                });
            }
        }
    }
    Ok(Decision::Preserved(()))
}

/// Check whether a weak-acyclic order quotient contains only directly witnessed
/// cross-class comparisons (no extra comparison introduced solely by transitive closure).
///
/// Fails with `CertificateInvalid[coarsen-order]` if the induced quotient is cyclic.
pub fn direct_support(
    order: &Order,
    projection: &Projection,
) -> KResult<Decision<(), ClosureOnly>> {
    let n = order.n();
    require_surjective_projection(projection, n)?;
    let k = projection.codomain();
    check_order_budget(n, k)
        .map_err(|msg| crate::kernel::error::KernelError::new(ErrorCode::Overflow, msg))?;
    let cert = CoarsenCert::verify(order, projection, CoarsenMode::WeakAcyclic)?;

    // Collect lexicographically least fine pair [i, j] witnessing each direct cross-class edge (a, b).
    let mut direct: BTreeMap<(usize, usize), [usize; 2]> = BTreeMap::new();
    for i in 0..n {
        let a = projection.apply(i)?;
        for j in 0..n {
            let b = projection.apply(j)?;
            if a != b && order.le(i, j)? {
                direct.entry((a, b)).or_insert([i, j]);
            }
        }
    }

    // Whenever transitive closure on a finite DAG adds any non-direct edge, there is
    // always a 2-hop witness `a -> b -> c` with no direct `a -> c` (otherwise the
    // first two hops of any shortest closure-only path could be shortcut). Scanning
    // triples `(a, b, c)` in lexicographic order finds the shortest AND lexicographically
    // smallest witness directly.
    for a in 0..k {
        for b in 0..k {
            if b == a {
                continue;
            }
            let Some(&ab_edge) = direct.get(&(a, b)) else {
                continue;
            };
            for c in 0..k {
                if c == a || c == b {
                    continue;
                }
                if let Some(&bc_edge) = direct.get(&(b, c)) {
                    if !direct.contains_key(&(a, c)) {
                        return Ok(Decision::Refuted {
                            evidence: (),
                            witness: ClosureOnly {
                                labels: vec![a, b, c],
                                fine_edges: vec![ab_edge, bc_edge],
                            },
                        });
                    }
                }
            }
        }
    }

    // Soundness cross-check: if no 2-hop closure-only triple exists, direct == coarse.
    let coarse = cert.coarse_order();
    for a in 0..k {
        for b in 0..k {
            if a != b && coarse.le(a, b)? && !direct.contains_key(&(a, b)) {
                return err(
                    ErrorCode::NotCanonical,
                    "internal invariant: closure-only pair existed without 2-hop witness",
                );
            }
        }
    }
    Ok(Decision::Preserved(()))
}

fn trim_i64(mut v: Vec<i64>) -> Vec<i64> {
    while v.last().copied() == Some(0) {
        v.pop();
    }
    v
}

fn poly_from_i64(coeff: &[i64]) -> KResult<Poly<Rat>> {
    let mut acc = Poly::<Rat>::zero(&());
    let x = Poly::<Rat>::var(&(), 0)?;
    let mut xp = Poly::constant(Rat::ONE);
    for &c in coeff {
        if c != 0 {
            let term = xp.scale(&Rat::from_int(i128::from(c)))?;
            acc = acc.add(&term)?;
        }
        xp = xp.mul(&x)?;
    }
    Ok(acc)
}

fn eval_poly_bigint(coeff: &[i64], x: i64) -> KResult<BigInt> {
    let xb = BigInt::from_i128(i128::from(x));
    let mut acc = BigInt::ZERO;
    for &c in coeff.iter().rev() {
        acc = acc.checked_mul(xb)?;
        acc = acc.checked_add(BigInt::from_i128(i128::from(c)))?;
    }
    Ok(acc)
}

/// Check whether truncating a univariate integer polynomial `P` (ascending degree
/// coefficients in output `grain`) to degrees `< below` preserves `test` across `samples`.
pub fn truncate(
    _grain: &Grain,
    coeff: &[i64],
    below: u32,
    samples: &[i64],
    test: CountPred,
) -> KResult<Decision<TruncateEvidence, ChangedAnswer>> {
    if samples.is_empty() {
        return err(ErrorCode::WidthMismatch, "truncate requires at least one sample");
    }
    check_numeric_budget(coeff.len(), samples.len())
        .map_err(|msg| crate::kernel::error::KernelError::new(ErrorCode::Overflow, msg))?;
    let cutoff = usize::try_from(below).unwrap_or(usize::MAX);
    // Symbolic polynomial identity check P == K + R using library::mpoly::Poly<Rat>.
    let p_sym = poly_from_i64(coeff)?;
    let k_sym = p_sym.truncate_weighted(&[(0, 1)], u64::from(below));
    let r_sym = p_sym.sub(&k_sym)?;
    if !p_sym.eq_poly(&k_sym.add(&r_sym)?)? {
        return err(
            ErrorCode::NotCanonical,
            "internal invariant: symbolic truncation identity P == K + R failed",
        );
    }

    let kept_raw: Vec<i64> = coeff.iter().take(cutoff).copied().collect();
    let rem_raw: Vec<i64> = coeff
        .iter()
        .enumerate()
        .map(|(i, &c)| if i >= cutoff { c } else { 0 })
        .collect();
    let kept = trim_i64(kept_raw);
    let remainder = trim_i64(rem_raw);

    let mut min_res: Option<BigInt> = None;
    let mut max_res: Option<BigInt> = None;
    let mut max_abs: Option<(BigInt, usize)> = None;
    let mut first_change: Option<ChangedAnswer> = None;

    for (idx, &x) in samples.iter().enumerate() {
        let full = eval_poly_bigint(coeff, x)?;
        let coarse = eval_poly_bigint(&kept, x)?;
        let rem_val = eval_poly_bigint(&remainder, x)?;
        let res = full.checked_sub(coarse)?;
        if res != rem_val {
            return err(
                ErrorCode::NotCanonical,
                "internal invariant: pointwise residual != remainder(x)",
            );
        }
        min_res = Some(match min_res {
            Some(m) if m <= res => m,
            _ => res,
        });
        max_res = Some(match max_res {
            Some(m) if m >= res => m,
            _ => res,
        });
        let a = res.abs();
        let better = match max_abs {
            None => true,
            Some((prev, _)) => a > prev,
        };
        if better {
            max_abs = Some((a, idx));
        }
        if first_change.is_none() {
            let orig = test.eval(full)?;
            let simp = test.eval(coarse)?;
            if orig != simp {
                first_change = Some(ChangedAnswer { index: idx, original: orig, simplified: simp });
            }
        }
    }

    let evidence = TruncateEvidence {
        kept,
        remainder,
        residual_range: [min_res.unwrap_or(BigInt::ZERO), max_res.unwrap_or(BigInt::ZERO)],
        max_abs_index: max_abs.map_or(0, |(_, i)| i),
    };
    match first_change {
        None => Ok(Decision::Preserved(evidence)),
        Some(witness) => Ok(Decision::Refuted { evidence, witness }),
    }
}

/// Check whether Euclidean rescaling `x = divisor * q + r` (`0 <= r < divisor`)
/// with checked signed narrowing of `q` into `Z[bits]` preserves `test` on
/// reconstructed counts `divisor * q` across `samples`.
///
/// Overflow on *any* sample returns `Err(ErrorCode::Overflow)` without a report.
pub fn rescale(
    grain: &Grain,
    divisor: u64,
    bits: u32,
    samples: &[i64],
    test: CountPred,
) -> KResult<Decision<RescaleEvidence, ChangedAnswer>> {
    if divisor == 0 {
        return err(ErrorCode::DivisionByZero, "rescale divisor must be >= 1");
    }
    if bits == 0 || bits > 128 {
        return err(ErrorCode::WidthMismatch, format!("rescale bits {bits} outside 1..=128"));
    }
    if samples.is_empty() {
        return err(ErrorCode::WidthMismatch, "rescale requires at least one sample");
    }
    check_numeric_budget(1, samples.len())
        .map_err(|msg| crate::kernel::error::KernelError::new(ErrorCode::Overflow, msg))?;

    let div_bi = BigInt::from_u128(u128::from(divisor));
    let mut quotients = Vec::with_capacity(samples.len());
    let mut remainders = Vec::with_capacity(samples.len());
    let mut min_res: Option<BigInt> = None;
    let mut max_res: Option<BigInt> = None;
    let mut max_abs: Option<(BigInt, usize)> = None;
    let mut first_change: Option<ChangedAnswer> = None;
    let mut output_grain: Option<Grain> = None;

    // Validate narrowing on EVERY sample before issuing a decision.
    for (idx, &x) in samples.iter().enumerate() {
        let z = Z::new(i128::from(x), 65, grain.clone())?;
        let (q, r) = z.divmod(divisor)?;
        let q_fit = q.narrow(bits)?;
        if output_grain.is_none() {
            output_grain = Some(q_fit.grain().clone());
        }
        let q_val = q_fit.value();
        let r_val = r.value();
        quotients.push(q_val);
        remainders.push(r_val);

        let full = BigInt::from_i128(i128::from(x));
        let coarse = BigInt::from_i128(q_val).checked_mul(div_bi)?;
        let res = full.checked_sub(coarse)?;
        if res != BigInt::from_i128(r_val) {
            return err(
                ErrorCode::NotCanonical,
                "internal invariant: rescaled reconstruction residual mismatch",
            );
        }
        min_res = Some(match min_res {
            Some(m) if m <= res => m,
            _ => res,
        });
        max_res = Some(match max_res {
            Some(m) if m >= res => m,
            _ => res,
        });
        let a = res.abs();
        let better = match max_abs {
            None => true,
            Some((prev, _)) => a > prev,
        };
        if better {
            max_abs = Some((a, idx));
        }
        if first_change.is_none() {
            let orig = test.eval(full)?;
            let simp = test.eval(coarse)?;
            if orig != simp {
                first_change = Some(ChangedAnswer { index: idx, original: orig, simplified: simp });
            }
        }
    }

    let evidence = RescaleEvidence {
        output_grain: match output_grain {
            Some(g) => g,
            None => grain.times(divisor)?,
        },
        quotients,
        remainders,
        residual_range: [min_res.unwrap_or(BigInt::ZERO), max_res.unwrap_or(BigInt::ZERO)],
        max_abs_index: max_abs.map_or(0, |(_, i)| i),
    };
    match first_change {
        None => Ok(Decision::Preserved(evidence)),
        Some(witness) => Ok(Decision::Refuted { evidence, witness }),
    }
}

/// Check pre-expansion work limits for `determines` (no quotient-relation `k²` cost).
pub fn check_determines_budget(n: usize, m: usize, horizon: usize) -> Result<(), String> {
    if n > limits::MAX_STATES {
        return Err(format!("state count {n} exceeds work limit {}", limits::MAX_STATES));
    }
    if m > limits::MAX_INPUTS {
        return Err(format!("input alphabet {m} exceeds work limit {}", limits::MAX_INPUTS));
    }
    if horizon > limits::MAX_HORIZON {
        return Err(format!("horizon {horizon} exceeds work limit {}", limits::MAX_HORIZON));
    }
    let sim_work = u64::try_from(n)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(horizon.max(1)).unwrap_or(u64::MAX));
    let table_work = u64::try_from(n)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(m).unwrap_or(u64::MAX));
    let total = sim_work.saturating_add(table_work);
    if total > limits::MAX_WORK {
        return Err(format!("estimated work {total} exceeds limit {}", limits::MAX_WORK));
    }
    Ok(())
}

/// Check pre-expansion work limits for `endpoints` (includes `k²·h` quotient transitions).
pub fn check_endpoints_budget(n: usize, m: usize, k: usize, horizon: usize) -> Result<(), String> {
    if n > limits::MAX_STATES {
        return Err(format!("state count {n} exceeds work limit {}", limits::MAX_STATES));
    }
    if m > limits::MAX_INPUTS {
        return Err(format!("input alphabet {m} exceeds work limit {}", limits::MAX_INPUTS));
    }
    if horizon > limits::MAX_HORIZON {
        return Err(format!("horizon {horizon} exceeds work limit {}", limits::MAX_HORIZON));
    }
    let sim_work = u64::try_from(n)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(horizon.max(1)).unwrap_or(u64::MAX));
    let q_work = u64::try_from(k)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(k).unwrap_or(u64::MAX))
        .saturating_mul(u64::try_from(horizon.max(1)).unwrap_or(u64::MAX));
    let table_work = u64::try_from(n)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(m).unwrap_or(u64::MAX));
    let total = sim_work.saturating_add(q_work).saturating_add(table_work);
    if total > limits::MAX_WORK {
        return Err(format!("estimated work {total} exceeds limit {}", limits::MAX_WORK));
    }
    Ok(())
}

/// Check pre-expansion work limits for `commutes` (`O(n·m)` transition comparisons).
pub fn check_commutes_budget(n: usize, m: usize) -> Result<(), String> {
    if n > limits::MAX_STATES {
        return Err(format!("state count {n} exceeds work limit {}", limits::MAX_STATES));
    }
    if m > limits::MAX_INPUTS {
        return Err(format!("input alphabet {m} exceeds work limit {}", limits::MAX_INPUTS));
    }
    let total = u64::try_from(n)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(m).unwrap_or(u64::MAX));
    if total > limits::MAX_WORK {
        return Err(format!("estimated work {total} exceeds limit {}", limits::MAX_WORK));
    }
    Ok(())
}

/// Compatibility alias for [`check_endpoints_budget`].
pub fn check_machine_budget(n: usize, m: usize, k: usize, horizon: usize) -> Result<(), String> {
    check_endpoints_budget(n, m, k, horizon)
}

/// Check pre-expansion work limits for `direct_support` (covers `O(n³)` fine-order
/// transitivity and `O(k³)` coarse closure since `k <= n`).
pub fn check_order_budget(n: usize, k: usize) -> Result<(), String> {
    if n > limits::MAX_STATES {
        return Err(format!("event count {n} exceeds work limit {}", limits::MAX_STATES));
    }
    if k > limits::MAX_STATES {
        return Err(format!("class count {k} exceeds work limit {}", limits::MAX_STATES));
    }
    let nu = u64::try_from(n).unwrap_or(u64::MAX);
    let n3 = nu.saturating_mul(nu).saturating_mul(nu);
    if n3 > limits::MAX_WORK {
        return Err(format!("estimated order work {n3} exceeds limit {}", limits::MAX_WORK));
    }
    Ok(())
}

/// Check pre-expansion work limits for `truncate` / `rescale`.
pub fn check_numeric_budget(coeffs: usize, samples: usize) -> Result<(), String> {
    if coeffs > limits::MAX_COEFFS {
        return Err(format!("polynomial length {coeffs} exceeds work limit {}", limits::MAX_COEFFS));
    }
    if samples > limits::MAX_SAMPLES {
        return Err(format!("sample count {samples} exceeds work limit {}", limits::MAX_SAMPLES));
    }
    let work = u64::try_from(coeffs.max(1))
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(samples).unwrap_or(u64::MAX));
    if work > limits::MAX_WORK {
        return Err(format!("estimated numeric work {work} exceeds limit {}", limits::MAX_WORK));
    }
    Ok(())
}
