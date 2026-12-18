# Granum — verification for discrete, exact, explicit-grain mathematics.

Granum is a deterministic, zero-dependency Rust verification kernel and CLI (`granum_check`) for discrete models, rational geometry, finite orders, and bounded processes. It runs entirely on exact integers, reduced rationals, and finite certificates—no real numbers or floating-point arithmetic, no square roots, and no completed infinities.

Granum sits in the space between heavyweight general-purpose proof assistants (Lean, Rocq/Coq, Isabelle) on one side and informal floating-point scientific code on the other.

---

## Why Granum Exists

Most scientific software silently rounds numbers into floating-point approximations, quietly mixes incompatible quantities, and treats noisy statistical estimates or coarse simplifications as if they were exact facts. Most formal proof assistants eliminate rounding errors, but do so atop classical set theory or infinitary type theories built around the continuum.

Granum takes a different starting point: **mathematics built from finite, indivisible grains and exact rational ratios—and a discipline for checking which mathematical conclusions survive simplification.**

Granum focuses on **tracking silent assumptions**—making the simplifying assumptions that math and physics routinely rely on explicit, inspectable, and toggleable, rather than invisible:

- **No floating-point drift.** Decimal literals like `0.5` are rejected by the parser (`FloatLiteral`). Exact fractions are written as reduced integer pairs (`1/2`) backed by finite 1024-bit exact integers.
- **No silent mixing of incompatible measurements.** Every dimensional quantity carries an explicit **grain** (such as `px`, `px/2`, or `px^2`), a **measure kind** (such as `axis`, `path`, or a quadrance `quad(F)` in a named grain-typed form `F`), an optional **site** anchor, and a finite **width**. Adding a Euclidean quadrance (`Q_b`) to a taxicab lattice path (`path`) is rejected as `KindMismatch`; adding `px` to `px/2` is rejected as `GrainMismatch` unless you explicitly call `regrain`.
- **No silent overflow or unverified division.** Integer widths grow syntactically (`+` widens by 1 bit, `×` adds widths) and narrowing is an explicit, fallible operation (`Overflow`). Division requires a verified nonzero proof (`NonZero` / `NZ` derivation) or, in modular rings `Z/n`, a multiplied-out inverse witness (`a · u ≡ 1 (mod n)`).
- **No mistaking estimates for exact facts.** Statistical or approximate quantities live in a quarantined type `Est[τ]`. An estimate cannot be compared with exact `=` or coerced to an exact value (`EstimateAsExact`). Comparisons (`le`, `lt`, `eq`) require a certified bound—an explicit rational interval `[lo, hi]` or a registry-sealed half-width (`RegCert`)—and return **True**, **False**, or **Undetermined** via exact, square-root-free squared-rational tests.
- **Testing whether conclusions survive simplification.** Merging states into coarse labels, composing coarse transitions, permuting states by a symmetry, coarsening a causal order, truncating a polynomial, or rescaling to a coarser grain all discard information. Granum checks directly whether the retained information still determines your conclusion, and whenever it fails, returns the **canonical counterexample witness** (the conflicting state pair, spurious coarse path with empty fine survivors, non-commuting step, closure-only order link, or changed predicate sample).
- **Toggleable spaces to work in.** Rather than re-specifying a metric or geometry from scratch every time, Granum provides composable space presets (`euclidean_2d`, `euclidean_3d`, `red_2d`, `green_2d`, `hexagonal_2d`, `hyperbolic_3d`, `minkowski_1_1`, `minkowski_1_3`) with named stencils (`axial`, `hexagonal`), site replication, and per-site overrides—so you can switch between Euclidean, relativistic, anisotropic, or curved discrete settings cleanly while every assumption stays explicit.

For the deeper foundational case—and a line-by-line technical analysis of why Granum is not built on Lean 4's kernel—see [WHY_NOT_LEAN.md](WHY_NOT_LEAN.md).

---

## What Granum Checks (`v0.5.0`)

Granum provides a Rust verification library (`granum_kernel`) and a strict single-claim JSON verifier (`granum_check`) behind one versioned `{id, spec, check}` wire contract.

### CLI & Library Preservation Analyses (`granum_check`)

| Method | Question Checked | On Refutation (Canonical Witness) |
|---|---|---|
| **`determines`** | Does a coarse state map `map` still uniquely determine an observable `observe` after input word `inputs`? | First conflicting fine state pair `[s1, s2]` with their distinct answers, per-label answer sets, and minimal canonical `refinement`. |
| **`endpoints`** | Does composing 1-step coarse transitions over `inputs` match the exact fine reachability endpoints? | Lexicographically smallest `spurious_path` of coarse labels with exact shrinking fine `survivors` ending in `[]`. |
| **`commutes`** | Does a state bijection `permutation` commute with the transition dynamics `step`? | Lexicographically smallest `(state, input)` where `perm(step(s, i)) ≠ step(perm(s), i)`. |
| **`direct_support`** | Is an acyclic coarsened partial order backed by direct fine edges, or did transitive closure invent new links? | Shortest/lexicographically smallest `closure_only` coarse path with witnessing fine edges for each hop (or `CertificateInvalid[coarsen-order]` if cyclic). |
| **`truncate`** | Does dropping high-degree polynomial terms (`>= below`) preserve a count predicate (`even`, `gt`, `ge`, `lt`, `le`, `eq`) on the declared finite `samples` list? | First sample `index` where the predicate flips, plus exact `kept`, `remainder`, `residual_range`, and `max_abs_index`. |
| **`rescale`** | Does coarsening integer counts by Euclidean `divmod` (`divisor`, symmetric signed `Z[bits]`: `\|q\| <= 2^(bits-1) - 1`) preserve a count predicate on the declared finite `samples` list? | First sample `index` where the predicate flips, plus exact `output_grain`, `quotients`, `remainders`, `residual_range`, and `max_abs_index`. |
| **`symmetry`** | Do matrix generators preserve a site's grain-typed form (and optional stencil / group order) over a toggleable space preset or custom `Space`? | Typed kernel error (`CertificateInvalid[sym-form]`, `CertificateInvalid[sym-stencil]`, `GrainMismatch`, ...). |
| **`transport`** | Are cross-site maps form-preserving, and is a closed transport loop flat or curved (non-trivial discrete holonomy)? | Typed kernel error (`CertificateInvalid[sym-transport]`, `UndeclaredSymmetry`, `GrainMismatch`, ...) or exact holonomy mismatch. |
| **`abstraction`** | Does a finite projection form a deterministic `CongruenceCert`, worst-case `NondetQuotient` `Est[Rat]` interval, weak/strong `CoarsenCert`, injective `decimate`, or `LossyLedger`? | Typed kernel error (`CertificateInvalid[congruence]`, `CertificateInvalid[coarsen-order]`, `UndeclaredAbstraction`, ...). |
| **`estimate`** | Does a root-free three-valued comparison (`le`, `lt`, `eq`) hold across exact rationals, `[lo, hi]` intervals, or registry estimators? | `undetermined` when spans overlap, `reject` when certified false, or `EstimateAsExact` / `CertificateInvalid[est-bound]`. |
| **`order`** | Is a `0/1` matrix a valid reflexive or strict partial order, and what are its exact `height`, `width`, `links`, `bd_action`, `linear_extensions`, `max_antichains`, `automorphisms`, and `ordering_fraction`? | `CertificateInvalid[refl\|irrefl\|antisym\|trans]` or exact computed `report` on mismatch (`skip` above exponential caps). |
| **`chromo`** | What is the exact blue, red, green, or hyperbolic quadrance/spread (`Q_b`/`Q_r`/`Q_g`, `s_b`/`s_r`/`s_g`, `q_h`/`S_h`, `sline_*`, `det2`)? | Exact rational `report`, `NullLine` / `NullPoint`, or `WidthMismatch`. |

### Core Rust Library Modules (`granum_kernel`)

Alongside the CLI checker, the Rust crate exposes the full exact kernel and mathematical library:

- **Scalars, grains, kinds & sites:** Bounded `Z[w]@g` and `N[w]@g`, 1024-bit `BigInt`, free-abelian `Grain` with `regrain`/`divmod`, site-anchored `Pt`, grain-typed `Form` with deterministic `FormId`, checking **site → kind → grain → width** in order.
- **Exact algebra & certificates:** Reduced rationals (`Rat`), prime fields `F[p]` (deterministic 7-base `u64` Miller–Rabin), composite modular rings `Z/n` with inverse witnesses, univariate polynomials & truncated power series, multivariate rational identities, constrained `sos_check` with declared nonnegativity & denominator proofs, and integer-box `grid` checks.
- **Rational geometry, finite orders & processes:** Blue/red/green/hyperbolic chromogeometry (`NullLine`/`NullPoint`), sealed `Perm[n]`, `Order[n]`, `StrictOrder[n]`, `Order2D[n]`, Benincasa–Dowker actions, Rideout–Sorkin sequential growth, bounded total processes (`UnboundedLiveness` without a finite `within` bound), and quarantined `Est[τ]` with root-free three-valued comparisons.

Every kernel failure maps to one of **25 typed error codes** (plus **21 mandatory `CertificateInvalid` detail tags** with no catch-all tag) or a distinct `FormatError` for malformed claims. See [docs/SPEC.md](docs/SPEC.md) and [schemas/granum.schema.json](schemas/granum.schema.json).

---

## Where Granum Is Useful

Granum is designed to be practical even for researchers who do not share a strictly finitist philosophy:

- **Model Reduction & Coarse-Graining Diagnostics:** Given a finite dynamical system, causal order, polynomial model, or quantized grid and a proposed simplification, determine exactly what survives, what fails, and the minimal refinement or counterexample witness.
- **Discrete Physics & Causal Set Theory:** Exact verification of finite poset combinatorics, order coarsening (detecting closure-invented causal links), spatial symmetry vs. dynamics commutation, Rideout–Sorkin growth, and discrete holonomy—while keeping exact counts separated from statistical estimators.
- **Exact Discrete Geometry & Quantized Hardware Datapaths:** Floating-point-free rational trigonometry and chromogeometry, plus syntactic bit-width growth and exact Euclidean rescaling that directly model zero-overflow fixed-point and low-bit FPGA/ASIC datapaths.
- **Verified Scientific Computing & Uncertainty Quantification:** A standalone type discipline (`Est[τ]` + `RegCert` + three-valued root-free comparisons) that keeps statistical dispersion distinct from certified error bounds, and makes spatial and abstraction assumptions explicit.
- **Neuro-Symbolic Math & AI Verification Oracles:** Separates untrusted search (LLMs, CAS tools, witness generators) from a fast, offline, deterministic JSON verifier returning structured diagnostics and canonical counterexamples.

---

## Quick Start

Requires **Rust 1.85+**. Granum has **zero external crate dependencies**—no network access is needed to build or test.

```sh
cd rust

# Run all unit, integration, contract-vector, and doc-test suites
cargo test --release

# Verify strict static lints (no unsafe, no floats, no unchecked arithmetic)
cargo clippy --all-targets -- -D warnings

# Build the single-claim CLI verifier
cargo build --release --bin granum_check
```

### Checking a single claim

`granum_check` reads one strict `{id, spec, check}` JSON claim from a file or stdin and emits a single-line JSON reply (`pass`, `reject`, `undetermined`, `skip`, `format_error`, or `internal_error`):

```sh
./target/release/granum_check claim.json
./target/release/granum_check < claim.json
```

**Exit codes:** `0` judged (`pass`/`reject`/`undetermined`), `2` malformed JSON or schema (`format_error`), `3` unsupported spec/method or work budget exceeded (`skip`), `4` unexpected (`internal_error`). See [docs/USAGE_granum_check.md](docs/USAGE_granum_check.md) for the output schema and live worked examples.

---

## Architecture, TCB & Direction

Rust is the fast, memory-safe host executing Granum's verifier today. Every compile-time vs. runtime enforcement boundary is audited in [docs/NOT_ENFORCED.md](docs/NOT_ENFORCED.md).

### Trusted Computing Base (`v0.5.0`)

We measure the full crate TCB of `granum_check`:

- **Core kernel primitives (`rust/src/kernel/`):** `4,906` lines (including the zero-dependency 1024-bit `BigInt` module)
- **Exact math, preservation & certificate library (`rust/src/library/`):** `6,643` lines (`4,563` lines called by `granum_check` + `2,080` lines of Rust-only library modules `mpoly`, `poly`, `growth`, `primes`, `zmod`, `field` kept ready for future surfaces)
- **Single strict JSON checker & CLI (`rust/src/checker/`, `format.rs`, `lib.rs`, `granum_check.rs`):** `2,849` lines
- **Total crate TCB:** **`14,398` lines** (`12,318` lines on the active `granum_check` path) of zero-dependency, `#![forbid(unsafe_code)]`, float-free Rust.

### Next Steps

- **Multi-stage integer datapath narrowing (`v0.5.1+`):** Adding optional symmetric rounding modes (toward zero / nearest-even alongside Euclidean floor) and chained multi-stage narrowing with cumulative `Est` drift bounds for quantized AI and DSP datapaths.
- **External estimator registries & unified geometry types:** Wiring an external `estreg` registry file, unifying `chromo` onto `Form`/`QtyRat`, and revisiting dimensionless scalar scaling in `Z::mul`.
- **Surface language, profiles & smaller TCB:** Building inspectable workspace profiles and a `fold`-only total core language with quantifier-free induction so domain libraries move above a compact core kernel.

---

## Repository Map

```text
.
├── README.md
├── WHY_NOT_LEAN.md                  # Philosophy & technical comparison with Lean 4
├── docs/
│   ├── SPEC.md                      # Granum v0.5.0 specification & wire contract
│   ├── NOT_ENFORCED.md              # Audit of compile-time vs. runtime enforcement
│   └── USAGE_granum_check.md        # CLI checker usage, exit codes & worked examples
├── rust/
│   ├── Cargo.toml                   # Zero-dependency `granum_kernel` crate & lints
│   ├── README.md                    # Crate layout & developer quick reference
│   ├── src/kernel/                  # Trusted core primitives (incl. 1024-bit BigInt)
│   ├── src/library/                 # Preservation, symmetry, abstraction, exact math library
│   ├── src/checker/                 # Single strict RFC 8259 JSON decoder & dispatcher
│   ├── src/bin/granum_check.rs      # Single-claim CLI verifier
│   └── tests/                       # Preservation contract, property, symmetry & hardening tests
├── schemas/
│   └── granum.schema.json           # Closed Draft 2020-12 JSON schema (`spec` 0.4 / 0.5)
└── tests/
    └── contract/
        ├── v04.jsonl                # 20 spec 0.4 contract vectors (`determines`, `endpoints`)
        └── v05.jsonl                # 22 spec 0.5 contract vectors (all 6 preservation methods)
```
