//! Kernel error codes (`docs/SPEC.md` §5).
//!
//! Every fallible operation returns `Result<_, KernelError>`; nothing panics on
//! valid input. A [`KernelError`] carries a spec [`ErrorCode`], a human-readable
//! detail (including any witness), and optionally the process step at which it
//! occurred (the suite's `expect_at_step`).

use core::fmt;

/// The spec's error codes. The first ten are the suite's; the rest are the
/// spec's `[suite+]` additions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ErrorCode {
    /// Division by a value with no nonzero derivation (or that is zero).
    DivisionByZero,
    /// A value does not fit its declared width (explicit `narrow`, a closed-width
    /// domain, or a representation limit). Never a wrap.
    Overflow,
    /// A value leaves its grain (e.g. a non-integer in grain Z, a negative in N).
    NotInGrain,
    /// A spread involving a null line (zero quadrance in the chosen form).
    NullLine,
    /// A projective quadrance involving a null point.
    NullPoint,
    /// Series composition whose inner series has a constant term.
    NotGrounded,
    /// Compositional inverse requested for a series with c0 ≠ 0 or c1 = 0.
    NoCompositionalInverse,
    /// An identity claim's residual is not zero.
    IdentityFails,
    /// A certificate was rejected. The detail is **required** (spec ruling) and
    /// names the failing part.
    CertificateInvalid(CertDetail),
    /// A literal is not in canonical form (e.g. residue ≥ p in F[p]).
    NotCanonical,
    /// Operands of `+`, `−`, `≤`, `=` have different grains. [suite+]
    GrainMismatch,
    /// Operands of `+`, `−`, `≤` have different measure kinds. [suite+]
    KindMismatch,
    /// Declared and inferred widths/sizes disagree. [suite+]
    WidthMismatch,
    /// A non-total construct (unbounded run, missing bound). [suite+]
    NonTotal,
    /// A floating-point/decimal literal. [suite+] (In Rust: a lint/compile error.)
    FloatLiteral,
    /// An unbounded quantifier. [suite+] (Unrepresentable in this API.)
    UnboundedQuantifier,
    /// An estimate used where an exact value is required. [suite+] (In Rust: a compile error.)
    /// v0.2 (ADDENDUM A4.5): an Undetermined comparison carries the detail
    /// [`EstDetail::Undetermined`] (`EstimateAsExact[undetermined]`); other causes carry none.
    EstimateAsExact(Option<EstDetail>),
    /// A declared process invariant failed. [suite+]
    InvariantFails,
    /// A declared bounded-liveness property failed. [suite+]
    LivenessFails,
    /// A liveness claim was declared without a bound. [spec ruling]
    UnboundedLiveness,
    /// An uncertified relation was used where an `Order` is required. [spec ruling]
    /// (In this crate it is mostly a compile error: functions take `&Order`.)
    UncertifiedOrder,
    /// A process input violates the step's precondition (bad input; bad *states*
    /// are `InvariantFails`). [spec ruling]
    PreconditionFails,
    /// An `Est` has no producer-declared bound (spec §6.2).
    UndeclaredBound,
    /// Cross-site operation, rotation, or congruence invoked without a sealed `SymCert` / `TransportCert`.
    UndeclaredSymmetry,
    /// Merging distinct labeled elements or taking a quotient without a `Projection` / `CongruenceCert`.
    UndeclaredAbstraction,
}

/// Detail of an `EstimateAsExact` (v0.2, ADDENDUM A4.5: `undetermined` joins the
/// spec §4.2 detail tags).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EstDetail {
    /// `undetermined`: a three-valued comparison neither held nor failed.
    Undetermined,
}

impl EstDetail {
    /// The short tag (`expect_detail`).
    pub fn tag(self) -> &'static str {
        match self {
            EstDetail::Undetermined => "undetermined",
        }
    }
}

/// Which part of a certificate failed (required on `CertificateInvalid`).
/// The 21 tags are the suites' short tags (spec §4.2 + `sos`/`ident`/`grid` + v0.3 tags).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CertDetail {
    /// `refl`: POCert reflexivity, some `¬R[i][i]`.
    Refl,
    /// `irrefl`: SPOCert irreflexivity, some `R[i][i]`.
    Irrefl,
    /// `antisym`: POCert antisymmetry (strict orders: asymmetry).
    Antisym,
    /// `trans`: POCert or SPOCert transitivity.
    Trans,
    /// `roundtrip`: a `conv_pair(P, S)` claim fails (S ≠ P − Δ).
    Roundtrip,
    /// `perm`: PermCert, not a permutation of `Fin[n]`.
    Perm,
    /// `aut`: a declared symmetry is not an automorphism.
    Aut,
    /// `aut-complete`: a declared automorphism list is incomplete (or not inverse-closed).
    AutComplete,
    /// `natural`: a claimed natural labelling is not a linear extension.
    Natural,
    /// `chain-cover`: a claimed chain cover is not a partition into chains.
    ChainCover,
    /// `antichain-partition`: a claimed antichain partition is not one.
    AntichainPartition,
    /// `est-bound`: a declared `Est` interval is empty or does not contain the value.
    /// (A *missing* bound is `UndeclaredBound`.)
    EstBound,
    /// `witness`: an existential claim's supplied witness fails its predicate (a
    /// Bertrand prime in `(n, 2n)`, a factor, an element). Not a catch-all.
    Witness,
    /// `sos`: an SOS certificate's weights or multiplier are invalid.
    Sos,
    /// `ident`: the polynomial identity inside a certificate does not hold.
    Ident,
    /// `grid`: a bounded universal (grid) check fails: a counterexample, or the
    /// (checked, skipped) counts differ (also F[p] "no factor" primality).
    Grid,
    /// `sym-form`: generator fails `det(R) != 0`, `|det(R)| = 1` (lattice), grain check, or `R^T M R = M`.
    SymForm,
    /// `sym-stencil`: generator or transport map does not preserve the declared finite stencil `S`.
    SymStencil,
    /// `sym-transport`: edge map `T` fails grain compatibility, invertibility, or `T^T M(q) T = M(p)`.
    SymTransport,
    /// `congruence`: `π(a) = π(b)` but `π(f(a, i)) != π(f(b, i))` (carries counterexample pair).
    Congruence,
    /// `coarsen-order`: induced quotient relation has a cycle (weak) or non-uniform fibers (strong).
    CoarsenOrder,
}

impl CertDetail {
    /// All 21 tags.
    pub const ALL: [CertDetail; 21] = [
        CertDetail::Refl,
        CertDetail::Irrefl,
        CertDetail::Antisym,
        CertDetail::Trans,
        CertDetail::Roundtrip,
        CertDetail::Perm,
        CertDetail::Aut,
        CertDetail::AutComplete,
        CertDetail::Natural,
        CertDetail::ChainCover,
        CertDetail::AntichainPartition,
        CertDetail::EstBound,
        CertDetail::Witness,
        CertDetail::Sos,
        CertDetail::Ident,
        CertDetail::Grid,
        CertDetail::SymForm,
        CertDetail::SymStencil,
        CertDetail::SymTransport,
        CertDetail::Congruence,
        CertDetail::CoarsenOrder,
    ];

    /// The suites' short tag (`expect_detail`).
    pub fn tag(self) -> &'static str {
        match self {
            CertDetail::Refl => "refl",
            CertDetail::Irrefl => "irrefl",
            CertDetail::Antisym => "antisym",
            CertDetail::Trans => "trans",
            CertDetail::Roundtrip => "roundtrip",
            CertDetail::Perm => "perm",
            CertDetail::Aut => "aut",
            CertDetail::AutComplete => "aut-complete",
            CertDetail::Natural => "natural",
            CertDetail::ChainCover => "chain-cover",
            CertDetail::AntichainPartition => "antichain-partition",
            CertDetail::EstBound => "est-bound",
            CertDetail::Witness => "witness",
            CertDetail::Sos => "sos",
            CertDetail::Ident => "ident",
            CertDetail::Grid => "grid",
            CertDetail::SymForm => "sym-form",
            CertDetail::SymStencil => "sym-stencil",
            CertDetail::SymTransport => "sym-transport",
            CertDetail::Congruence => "congruence",
            CertDetail::CoarsenOrder => "coarsen-order",
        }
    }

    /// Parse a short tag.
    pub fn from_tag(t: &str) -> Option<CertDetail> {
        CertDetail::ALL.iter().copied().find(|d| d.tag() == t)
    }
}

impl fmt::Display for ErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())?;
        if let Some(t) = self.detail_tag() {
            write!(f, "[{t}]")?;
        }
        Ok(())
    }
}

/// A kernel error: spec code + detail + optional process step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelError {
    /// The spec error code.
    pub code: ErrorCode,
    /// Human-readable detail, including witnesses where available.
    pub detail: String,
    /// Process step at which the error occurred, if any.
    pub step: Option<u64>,
    /// For `CertificateInvalid[grid]`: the first failing point, in declared range order.
    pub counterexample: Option<Vec<i128>>,
}

impl KernelError {
    /// Construct an error with a detail message.
    pub fn new(code: ErrorCode, detail: impl Into<String>) -> Self {
        KernelError { code, detail: detail.into(), step: None, counterexample: None }
    }

    /// Attach a grid counterexample point.
    pub fn with_point(mut self, pt: Vec<i128>) -> Self {
        self.counterexample = Some(pt);
        self
    }

    /// Attach the process step.
    pub fn at_step(mut self, step: u64) -> Self {
        self.step = Some(step);
        self
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)?;
        if let Some(s) = self.step {
            write!(f, " (step {s})")?;
        }
        if let Some(p) = &self.counterexample {
            write!(f, " (counterexample {p:?})")?;
        }
        Ok(())
    }
}

impl std::error::Error for KernelError {}

impl ErrorCode {
    /// Number of codes (spec §4.2).
    pub const COUNT: usize = 25;

    /// The spec name of the code (without the detail tag).
    pub fn name(&self) -> &'static str {
        use ErrorCode::*;
        match self {
            DivisionByZero => "DivisionByZero",
            Overflow => "Overflow",
            NotInGrain => "NotInGrain",
            NullLine => "NullLine",
            NullPoint => "NullPoint",
            NotGrounded => "NotGrounded",
            NoCompositionalInverse => "NoCompositionalInverse",
            IdentityFails => "IdentityFails",
            CertificateInvalid(_) => "CertificateInvalid",
            NotCanonical => "NotCanonical",
            GrainMismatch => "GrainMismatch",
            KindMismatch => "KindMismatch",
            WidthMismatch => "WidthMismatch",
            NonTotal => "NonTotal",
            FloatLiteral => "FloatLiteral",
            UnboundedQuantifier => "UnboundedQuantifier",
            EstimateAsExact(_) => "EstimateAsExact",
            InvariantFails => "InvariantFails",
            LivenessFails => "LivenessFails",
            UnboundedLiveness => "UnboundedLiveness",
            UncertifiedOrder => "UncertifiedOrder",
            PreconditionFails => "PreconditionFails",
            UndeclaredBound => "UndeclaredBound",
            UndeclaredSymmetry => "UndeclaredSymmetry",
            UndeclaredAbstraction => "UndeclaredAbstraction",
        }
    }

    /// The `CertificateInvalid` detail, if any.
    pub fn detail(&self) -> Option<CertDetail> {
        match self {
            ErrorCode::CertificateInvalid(d) => Some(*d),
            _ => None,
        }
    }

    /// The short detail tag of any code that carries one (`CertificateInvalid[..]`,
    /// `EstimateAsExact[undetermined]`).
    pub fn detail_tag(&self) -> Option<&'static str> {
        match self {
            ErrorCode::CertificateInvalid(d) => Some(d.tag()),
            ErrorCode::EstimateAsExact(Some(d)) => Some(d.tag()),
            _ => None,
        }
    }
}

/// Kernel result type.
pub type KResult<T> = Result<T, KernelError>;

/// Shorthand constructor.
pub(crate) fn err<T>(code: ErrorCode, detail: impl Into<String>) -> KResult<T> {
    Err(KernelError::new(code, detail))
}

/// Shorthand for a certificate failure with its required detail.
pub(crate) fn cert_err<T>(d: CertDetail, detail: impl Into<String>) -> KResult<T> {
    Err(KernelError::new(ErrorCode::CertificateInvalid(d), detail))
}

/// Shorthand for a representation-limit / width overflow.
pub(crate) fn overflow(what: &str) -> KernelError {
    KernelError::new(ErrorCode::Overflow, what.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn twenty_one_unique_tags_round_trip() {
        let mut tags: Vec<&str> = CertDetail::ALL.iter().map(|d| d.tag()).collect();
        for d in CertDetail::ALL {
            assert_eq!(CertDetail::from_tag(d.tag()), Some(d));
        }
        tags.sort_unstable();
        tags.dedup();
        assert_eq!(tags.len(), 21);
        assert_eq!(ErrorCode::CertificateInvalid(CertDetail::Grid).to_string(), "CertificateInvalid[grid]");
        let und = ErrorCode::EstimateAsExact(Some(EstDetail::Undetermined));
        assert_eq!(und.to_string(), "EstimateAsExact[undetermined]");
        assert_eq!((und.name(), und.detail_tag()), ("EstimateAsExact", Some("undetermined")));
        assert_eq!(ErrorCode::EstimateAsExact(None).to_string(), "EstimateAsExact");
    }
}
