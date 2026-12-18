//! Processes (spec §5): `step : S × I → S × (O + Widen + Halt)`.
//!
//! A process is never run to completion; only finite prefixes
//! [`run`]`(P, inputs)` are functions. The runner checks the declared invariant on
//! the initial state and after every step (`InvariantFails`, with the step), and
//! refuses prefixes longer than a declared step bound (`NonTotal`). A step that
//! emits `Widen` or `Halt` ends the prefix (the capped discipline G2: the driver
//! must `lift` to a wider state type and restart).
//!
//! Rust cannot check that `step` terminates or is total; see NOT_ENFORCED.md.

use super::error::{err, ErrorCode, KResult, KernelError};
use super::scalar::Z;

/// One step's output: `O + Widen + Halt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Emit<O, V> {
    /// A regular output.
    Out(O),
    /// The next state would exceed the declared width; carries the offending value.
    Widen(V),
    /// The process stops with a code (e.g. a failed liveness search).
    Halt(ErrorCode),
}

/// A process `Proc[S, I, O]`.
pub trait Process {
    /// State type `S`.
    type State: Clone;
    /// Input type `I` (use `()` for closed processes).
    type Input;
    /// Output type `O`.
    type Out;
    /// Payload of `Widen`.
    type Wide;
    /// Initial state.
    fn init(&self) -> Self::State;
    /// The step function. Must be total and terminating (not checkable by Rust).
    fn step(&self, s: Self::State, i: &Self::Input) -> (Self::State, Emit<Self::Out, Self::Wide>);
    /// Declared invariant on states (default: none). Failure: `InvariantFails`.
    fn invariant(&self, _s: &Self::State) -> bool {
        true
    }
    /// Declared precondition on an input in a state (default: none). Failure:
    /// `PreconditionFails` — a bad *input*, distinct from a bad *state*.
    fn precondition(&self, _s: &Self::State, _i: &Self::Input) -> bool {
        true
    }
    /// Declared maximum prefix length (default: unbounded prefix lengths allowed,
    /// each prefix still finite).
    fn step_bound(&self) -> Option<u64> {
        None
    }
}

/// A finite prefix of a run.
#[derive(Debug, Clone)]
pub struct Trace<S, O, V> {
    /// State after the last executed step.
    pub state: S,
    /// One emission per executed step.
    pub emitted: Vec<Emit<O, V>>,
    /// `Some(t)` if step `t` (1-based) emitted `Widen`/`Halt` and ended the prefix.
    pub stopped_at: Option<u64>,
}

/// `run(P, n, inputs)` with `n = inputs.len()`.
#[allow(clippy::type_complexity)]
pub fn run<P: Process>(p: &P, inputs: &[P::Input]) -> KResult<Trace<P::State, P::Out, P::Wide>> {
    let n = u64::try_from(inputs.len()).map_err(|_| KernelError::new(ErrorCode::NonTotal, "prefix too long"))?;
    if let Some(b) = p.step_bound() {
        if n > b {
            return err(ErrorCode::NonTotal, format!("requested {n} steps, declared bound {b}"));
        }
    }
    let mut s = p.init();
    if !p.invariant(&s) {
        return Err(KernelError::new(ErrorCode::InvariantFails, "initial state").at_step(0));
    }
    let mut emitted = Vec::new();
    let mut t: u64 = 0;
    for i in inputs {
        t = t.saturating_add(1); // ≤ n
        if !p.precondition(&s, i) {
            return Err(KernelError::new(ErrorCode::PreconditionFails, "input rejected by the step precondition").at_step(t));
        }
        let (s2, e) = p.step(s, i);
        s = s2;
        if !p.invariant(&s) {
            return Err(KernelError::new(ErrorCode::InvariantFails, "after step").at_step(t));
        }
        let stop = !matches!(e, Emit::Out(_));
        emitted.push(e);
        if stop {
            return Ok(Trace { state: s, emitted, stopped_at: Some(t) });
        }
    }
    Ok(Trace { state: s, emitted, stopped_at: None })
}

/// Monitor a bounded-liveness claim "ψ holds within `bound` steps" on one
/// finite prefix. A claim without a bound is `UnboundedLiveness`; exceeding
/// `p.step_bound()` is `NonTotal`; a state invariant breach is `InvariantFails`;
/// fewer than `bound` inputs without reaching ψ (or halting/widening) is
/// `PreconditionFails`; emitting `Widen` before reaching ψ is `Overflow`
/// (exhausted capacity cap, distinct from a tested negative); ψ not reached
/// within `bound` steps is `LivenessFails`.
/// (Per spec §5.3 a runtime monitor is a *test*, not a certificate.)
pub fn bounded_live<P: Process>(
    p: &P,
    bound: Option<u64>,
    inputs: &[P::Input],
    psi: impl Fn(&P::State, &Emit<P::Out, P::Wide>) -> bool,
) -> KResult<u64> {
    let Some(b) = bound else {
        return err(ErrorCode::UnboundedLiveness, "liveness claim has no declared bound");
    };
    if let Some(sb) = p.step_bound() {
        if b > sb {
            return err(ErrorCode::NonTotal, format!("liveness bound {b} exceeds declared step bound {sb}"));
        }
    }
    let mut s = p.init();
    if !p.invariant(&s) {
        return Err(KernelError::new(ErrorCode::InvariantFails, "initial state").at_step(0));
    }
    let mut t: u64 = 0;
    for i in inputs {
        if t >= b {
            break;
        }
        t = t.saturating_add(1);
        if !p.precondition(&s, i) {
            return Err(KernelError::new(ErrorCode::PreconditionFails, "input rejected").at_step(t));
        }
        let (s2, e) = p.step(s, i);
        s = s2;
        if !p.invariant(&s) {
            return Err(KernelError::new(ErrorCode::InvariantFails, "after step").at_step(t));
        }
        match &e {
            Emit::Out(_) => {
                if psi(&s, &e) {
                    return Ok(t);
                }
            }
            Emit::Widen(_) => {
                return Err(
                    KernelError::new(ErrorCode::Overflow, "process widened (cap exhausted) before reaching target")
                        .at_step(t),
                );
            }
            Emit::Halt(code) => {
                return Err(KernelError::new(*code, "process halted before reaching target").at_step(t));
            }
        }
    }
    if t < b {
        return Err(
            KernelError::new(ErrorCode::PreconditionFails, format!("supplied {t} inputs, fewer than liveness bound {b}"))
                .at_step(t),
        );
    }
    Err(KernelError::new(ErrorCode::LivenessFails, format!("ψ not reached within {b} steps")).at_step(t))
}

/// A declared state invariant (spec §5.1): either a list of exact expressions
/// in the state that must all equal 0, or a decidable predicate on a finite
/// state. Use it from [`Process::invariant`] via [`Invariant::holds`].
pub enum Invariant<S> {
    /// Every expression evaluates to 0 (an evaluation error, e.g. `Overflow`, is
    /// propagated, never treated as "holds").
    Zero(Vec<fn(&S) -> KResult<Z>>),
    /// A decidable (total, terminating) predicate on the finite state.
    Pred(fn(&S) -> bool),
}

impl<S> Invariant<S> {
    /// Does the invariant hold in `s`?
    pub fn holds(&self, s: &S) -> KResult<bool> {
        match self {
            Invariant::Zero(es) => {
                for e in es {
                    if e(s)?.value() != 0 {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Invariant::Pred(p) => Ok(p(s)),
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing, clippy::arithmetic_side_effects)]
mod tests {
    use super::*;

    #[test]
    fn invariant_forms() {
        // State (a, b) with a declared conserved quantity a + b − 10 = 0.
        let zero: Invariant<(i128, i128)> = Invariant::Zero(vec![|s| Z::lit(s.0 + s.1 - 10)]);
        assert!(zero.holds(&(3, 7)).unwrap());
        assert!(!zero.holds(&(3, 8)).unwrap());
        let pred: Invariant<Vec<u8>> = Invariant::Pred(|s| s.windows(2).all(|w| w[0] <= w[1]));
        assert!(pred.holds(&vec![1, 2, 2, 5]).unwrap());
        assert!(!pred.holds(&vec![3, 1]).unwrap());
        let ovf: Invariant<u8> = Invariant::Zero(vec![|_| Z::lit(i128::MIN)]);
        assert_eq!(ovf.holds(&0).unwrap_err().code, ErrorCode::Overflow);
    }

    struct Bad;
    impl Process for Bad {
        type State = u8;
        type Input = ();
        type Out = ();
        type Wide = ();
        fn init(&self) -> u8 {
            0
        }
        fn step(&self, s: u8, _: &()) -> (u8, Emit<(), ()>) {
            (s.saturating_add(1), Emit::Out(()))
        }
        fn invariant(&self, s: &u8) -> bool {
            *s < 3
        }
        fn step_bound(&self) -> Option<u64> {
            Some(5)
        }
    }

    struct Picky;
    impl Process for Picky {
        type State = u8;
        type Input = u8;
        type Out = ();
        type Wide = ();
        fn init(&self) -> u8 {
            0
        }
        fn step(&self, s: u8, i: &u8) -> (u8, Emit<(), ()>) {
            (s.saturating_add(*i), Emit::Out(()))
        }
        fn precondition(&self, _: &u8, i: &u8) -> bool {
            *i <= 2
        }
    }

    #[test]
    fn precondition_and_liveness() {
        let e = run(&Picky, &[1, 2, 5]).unwrap_err();
        assert_eq!((e.code, e.step), (ErrorCode::PreconditionFails, Some(3)));
        assert_eq!(bounded_live(&Picky, Some(3), &[1, 1, 1, 1], |s, _| *s == 3).unwrap(), 3);
        assert_eq!(bounded_live(&Picky, Some(2), &[1, 1, 1, 1], |s, _| *s == 3).unwrap_err().code, ErrorCode::LivenessFails);
        assert_eq!(bounded_live(&Picky, None, &[1], |_, _| true).unwrap_err().code, ErrorCode::UnboundedLiveness);
    }

    #[test]
    fn invariant_and_bound_enforced() {
        let e = run(&Bad, &[(); 5]).unwrap_err();
        assert_eq!((e.code, e.step), (ErrorCode::InvariantFails, Some(3)));
        assert_eq!(run(&Bad, &[(); 6]).unwrap_err().code, ErrorCode::NonTotal);
        assert_eq!(run(&Bad, &[(); 2]).unwrap().state, 2);
    }

    /// Regression: bounded_live enforces invariant, step_bound, and sufficient input length.
    #[test]
    fn bounded_live_checks_invariant_step_bound_and_short_inputs() {
        assert_eq!(bounded_live(&Bad, Some(6), &[(); 6], |_, _| false).unwrap_err().code, ErrorCode::NonTotal);
        let inv = bounded_live(&Bad, Some(5), &[(); 5], |_, _| false).unwrap_err();
        assert_eq!((inv.code, inv.step), (ErrorCode::InvariantFails, Some(3)));
        let short = bounded_live(&Picky, Some(4), &[1, 1], |s, _| *s == 10).unwrap_err();
        assert_eq!((short.code, short.step), (ErrorCode::PreconditionFails, Some(2)));
    }
}
