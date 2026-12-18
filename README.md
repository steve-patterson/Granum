# Granum — verification for discrete, exact, explicit-grain mathematics.

Granum is a deterministic, zero-dependency Rust verification kernel and CLI (`granum_check`) for discrete algebra, rational geometry, finite orders, and bounded processes. It runs entirely on exact integers, reduced rationals, and finite certificates—no real numbers or floating-point arithmetic, no square roots, and no completed infinities.

Granum sits in the space between heavyweight general-purpose proof assistants (Lean, Rocq/Coq, Isabelle) on one side and informal floating-point scientific code on the other.

---

## Why Granum Exists

Most scientific software silently rounds numbers into floating-point approximations, quietly mixes incompatible quantities, and treats noisy statistical estimates as if they were exact facts. Most formal proof assistants eliminate rounding errors, but do so atop classical set theory or infinitary type theories built around the continuum.

Granum takes a different starting point: **mathematics built from finite, indivisible grains and exact rational ratios.**

Granum also focuses on **tracking silent assumptions**—making the simplifying assumptions that math and physics routinely rely on explicit, inspectable, and toggleable, rather than invisible:

- **No floating-point drift.** Decimal literals like `0.5` are rejected by the lexer (`FloatLiteral`). Exact fractions are written as reduced integer pairs (`1/2`) backed by finite 1024-bit exact integers.
- **No silent mixing of incompatible measurements.** Every dimensional quantity carries an explicit **grain** (such as `px`, `px/2`, or `px^2`), a **measure kind** (such as `axis`, `path`, or a quadrance `quad(F)` in a named grain-typed form `F`), an optional **site** anchor, and a finite **width**. So for example, adding a Euclidean quadrance (`Q_b`) to a taxicab lattice path (`path`) is rejected as `KindMismatch`; adding `px` to `px/2` is rejected as `GrainMismatch` unless you explicitly call `regrain`.
- **No silent overflow or unverified division.** Integer widths grow syntactically (`+` widens by 1 bit, `×` adds widths) and narrowing is an explicit, fallible operation (`Overflow`). Division requires a verified nonzero proof (`NonZero` / `NZ` derivation) or, in modular rings `Z/n`, a multiplied-out inverse witness (`a · u ≡ 1 (mod n)`).
- **No mistaking estimates for exact facts.** Statistical or approximate quantities live in a quarantined type `Est[τ]`. An estimate cannot be compared with exact `=` or coerced to an exact value (`EstimateAsExact`). Comparisons (`le`, `lt`, `eq`) require a certified bound—an explicit rational interval `[lo, hi]` or a registry-sealed half-width (`RegCert`)—and return **True**, **False**, or **Undetermined** via exact, square-root-free squared-rational tests.
- **Tracking silent geometric and abstraction assumptions.** Working in a flat homogeneous space, switching geometries, or coarse-graining distinct states into counts are all normal and useful simplifications. Granum keeps those assumptions explicit and trackable: spatial symmetries (`SymCert`), cross-site transport with discrete holonomy (`TransportCert`), and finite projections (`Projection`, recoverable or explicitly lossy) are represented directly so you can verify your logic checks out and see exactly which simplifications it depends on.
- **Toggleable spaces to work in.** Rather than re-specifying a metric or geometry from scratch every time, Granum provides composable space presets (`euclidean_2d`, `euclidean_3d`, `red_2d`, `green_2d`, `hexagonal_2d`, `hyperbolic_3d`, `minkowski_1_1`, `minkowski_1_3`) with named stencils (`axial`, `hexagonal`), site replication, and per-site overrides—so you can switch between Euclidean, relativistic, anisotropic, or curved discrete settings cleanly while every assumption stays explicit.

For the deeper foundational case—and a line-by-line technical analysis of why Granum is not built on Lean 4's kernel—see [WHY_NOT_LEAN.md](WHY_NOT_LEAN.md).

---

## What Granum Checks (`v0.3.2`)

Granum currently provides a Rust verification library (`granum_kernel`) and a single-claim JSON certificate verifier (`granum_check`).

| Domain | What is verified |
|---|---|
| **Exact rational & modular algebra** | 1024-bit `BigInt`-backed reduced rationals (`Rat`), prime fields `F[p]` (deterministic Miller–Rabin), composite modular rings `Z/n` with checked inverse witnesses, univariate polynumbers & truncated formal power series (`scomp`, `sinv`). |
| **Symbolic identities & inequalities** | Multivariate rational-function `identity` checks over `Q[vars]` (with `nonzero` derivations and multiplied-out `factorization` certificates), sum-of-squares (`sos` / `sos_multi`) certificates with explicit `assumptions_nonneg` constraint and denominator checking, and exhaustive integer-box `grid` checks with first-counterexample reporting. |
| **Rational geometry & chromogeometry** | Blue, red, green, and hyperbolic/projective quadrances and spreads (`Q_b`/`Q_r`/`Q_g`, `s_b`/`s_r`/`s_g`, `q_h`/`S_h`, `sline_*`, `join`) with explicit `NullLine`/`NullPoint` checks. |
| **Explicit spatial symmetry & transport** | Finite site tables `Space` over `Fin[m]` (`m = 1` is the homogeneous case) with composable space and stencil presets plus per-site overrides, sealed `SymCert` (lattice `GL_n(Z)` or rational `GL_n(Q)` with explicit `regrain_factor`, optional stencil preservation and group order), and path-indexed `TransportCert` whose closed loops expose exact discrete holonomy (`is_flat_loop`, `holonomy`). |
| **Sealed finite orders & causal sets** | Certified `Perm[n]`, reflexive `Order[n]` (`POCert`), strict `StrictOrder[n]` (`SPOCert`), `Order2D[n]`, explicit `to_strict`/`to_reflexive`/`conv_pair` round-trips, heights, widths, linear extensions, automorphism certificates, Benincasa–Dowker actions, and Rideout–Sorkin sequential growth. |
| **Bounded processes** | Total step relations `S × I → S × (O + Widen + Halt)`, input preconditions (`PreconditionFails`), inductive and exhaustive invariants (`InvariantFails`), and bounded liveness (`live{within, ...}`). Unbounded liveness is rejected (`UnboundedLiveness`). |
| **Explicit finite abstraction** | Labeled `Plurality`, sealed `Projection` `π : Fin[n] → Fin[k]` with recoverable ledgers (fibers kept) or explicitly lossy ledgers (non-empty `dropped` record), `CongruenceCert` for deterministic quotient dynamics (with counterexample `[rep, disagree, input]`), `NondetQuotient` with certified worst-case `Est[Rat]` observable intervals, `CoarsenCert` (weak acyclic / strong congruent), `order_volume_count`, injective `decimate`, `alexandrov_profile`, and `verify_vertex_transitive`. |
| **Quarantined estimates (`Est[τ]`)** | Three-valued root-free comparisons (`le`, `lt`, `eq`) over intervals and sealed registry estimators (`RegCert`), separating exact invariants from statistical dispersion (such as Bernoulli variance `r(1 − r)`). |
| **Scalars, grains & kinds** | Bounded `Z[w]@g` and `N[w]@g`, free-abelian grains with `regrain`/`divmod`, kinded, site-anchored measures (`axis`, `path`, `quad(F)`, `spread(F)`) on generic `n`-dimensional points `Pt`, grain-typed symmetric forms `Form` identified by a deterministic `FormId`, zero `sqrt`. Combining two values checks **site → kind → grain → width**, in that order. |

Every failure maps to one of **25 typed kernel error codes** (plus **21 mandatory `CertificateInvalid` detail tags** with no catch-all tag) or a distinct `FormatError` for malformed claims. See [docs/KERNEL_SPEC_v0.3.md](docs/KERNEL_SPEC_v0.3.md) and [schemas/](schemas/).

---

## Where Granum Is Useful

Granum is designed to be practical even for researchers who do not share a strictly finitist philosophy:

- **Exact Discrete Geometry & Quantized Hardware Datapaths:** Floating-point-free rational trigonometry and chromogeometry, plus syntactic bit-width growth that directly models zero-overflow fixed-point and low-bit FPGA/ASIC accumulators.
- **Discrete Quantum Gravity & Causal Set Theory:** Exact verification of finite poset combinatorics, Rideout–Sorkin discrete general covariance, Benincasa–Dowker actions, and sequential growth invariants—while keeping exact poset counts separated from statistical dimension estimators (such as Myrheim–Meyer).
- **Verified Scientific Computing & Uncertainty Quantification:** A standalone type discipline (`Est[τ]` + `RegCert` + three-valued root-free comparisons) that keeps statistical dispersion distinct from certified error bounds, and makes spatial and coarse-graining assumptions explicit.
- **Neuro-Symbolic Math & AI Verification Oracles:** Separates untrusted search (LLMs, CAS tools, SOS solvers, witness generators) from a fast, offline, deterministic JSON verifier returning structured diagnostics (`CertificateInvalid[ident]`, `CertificateInvalid[sos]`, `KindMismatch[order.R]`, first failing grid point, congruence counterexamples).
- **Constructive Foundations & Executable Bounded Arithmetic:** A concrete testbed for finitary mathematics in the spirit of Skolem's Primitive Recursive Arithmetic (PRA), exploring how much geometry, algebra, and discrete physics can be formalized cleanly without completed infinities.

---

## Quick Start

Requires **Rust 1.85+**. Granum has **zero external crate dependencies**—no network access is needed to build or test.

```sh
cd rust

# Run all unit, integration, doc-test, and conformance suites
cargo test --release

# Verify strict static lints (no unsafe, no floats, no unchecked arithmetic)
cargo clippy --all-targets -- -D warnings

# Build the single-claim CLI verifier
cargo build --release --bin granum_check
```

### Checking a single claim

`granum_check` reads one JSON claim from a file or stdin and emits a single-line JSON verdict (`pass`, `reject`, `undetermined`, `skip`, `format_error`, or `internal_error`):

```sh
./target/release/granum_check claim.json
./target/release/granum_check < claim.json
./target/release/granum_check --suite causal claim.json
```

**Exit codes:** `0` judged (`pass`/`reject`/`undetermined`), `2` malformed JSON or schema (`format_error`), `3` unsupported (`skip`), `4` unexpected (`internal_error`). See [docs/USAGE_granum_check.md](docs/USAGE_granum_check.md) for output schema details and worked examples.

---

## Architecture, TCB & Direction

Rust is the fast, memory-safe host executing Granum's verifier today; the longer-term goal is a standalone surface syntax ([docs/CONSOLE_GRAMMAR.md](docs/CONSOLE_GRAMMAR.md)) and `fold`-only total core language compiling down to this kernel. Every compile-time vs. runtime enforcement boundary is documented in [docs/NOT_ENFORCED.md](docs/NOT_ENFORCED.md).

### Trusted Computing Base (`v0.3.2`)

We measure the full end-to-end TCB of `granum_check`:

- **Core kernel primitives (`rust/src/kernel/`):** `4,903` lines (including the zero-dependency 1024-bit `BigInt` module)
- **Exact math & certificate library (`rust/src/library/`):** `5,745` lines (`Rat`, `mpoly`, `chromo`, `symmetry`, `abstraction`, `orders`, `estcmp`, `estreg`, `growth`, `zmod`, `primes`)
- **JSON claim checker, semantic router & CLI (`rust/src/checker/`, `format.rs`, `lib.rs`, `granum_check.rs`):** `7,981` lines
- **Total end-to-end `granum_check` TCB:** **`18,629` lines** of zero-dependency, `#![forbid(unsafe_code)]`, float-free Rust.

### Next Steps (`v0.4`+)

- **Unified validator & external registries:** Consolidating the `algebra` and `causal` JSON checkers into one engine, wiring an external `estreg` registry file, and unifying `chromo` onto `Form`/`QtyRat`.
- **Surface language & smaller TCB:** Implementing the static elaborator for the `fold`-only total core language and quantifier-free induction (`KERNEL_SPEC_v0.1.1.md` §2.5, §10 Q3) so domain libraries move above a compact core kernel.

---

## Repository Map

```text
.
├── README.md
├── WHY_NOT_LEAN.md                         # Philosophy & technical comparison with Lean 4
├── docs/
│   ├── KERNEL_SPEC_v0.1.1.md               # Core kernel specification
│   ├── KERNEL_SPEC_v0.2_ADDENDUM.md        # v0.2 addendum (A1 paths, Est comparisons)
│   ├── KERNEL_SPEC_v0.3.md                 # v0.3 symmetry, transport, abstraction & v0.3.1/v0.3.2 hardening
│   ├── NOT_ENFORCED.md                     # Audit of compile-time vs. runtime enforcement
│   ├── USAGE_granum_check.md               # CLI checker usage & verdict format
│   └── CONSOLE_GRAMMAR.md                  # Draft human-readable console grammar
├── rust/
│   ├── Cargo.toml                          # Zero-dependency `granum_kernel` crate & lints
│   ├── src/kernel/                         # Trusted core primitives (incl. 1024-bit BigInt)
│   ├── src/library/                        # Rationals, polynomials, chromo, symmetry, abstraction, orders, Est
│   ├── src/checker/                        # JSON claim checker, v0.3 checker & semantic router
│   ├── src/bin/granum_check.rs             # Single-claim CLI verifier
│   └── tests/                              # Conformance, adversarial audit, format-rule & hardening tests
├── schemas/
│   ├── envelope_and_algebra.schema.json    # Closed v0.2 JSON schema (envelope & algebra)
│   ├── causal.schema.json                  # Closed v0.2 JSON schema (orders & causal sets)
│   └── granum_v0.3.schema.json             # v0.3 symmetry / transport / abstraction / reject schema
└── tests/
    ├── wildberger_suite.json               # Historic algebra & rational geometry suite
    ├── causal_sets/causal_set_suite.json   # Historic finite orders & causal-set suite
    ├── audit_cases/                        # 21 adversarial audit cases (AU-01..AU-21) & manifest
    ├── review_cases/                       # 44 v0.3.1 review regression cases (RV-01..RV-44) & manifest
    └── compass/                            # 4 symmetry-vs-dynamics worked examples (EX-01..EX-04)
```
