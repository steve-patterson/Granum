# Granum — verification for discrete, exact, explicit-grain mathematics.

Granum is a deterministic, zero-dependency Rust verification kernel and CLI (`granum_check`) for discrete models, rational geometry, finite orders, and bounded processes. Give Granum a finite model, the distinctions you intend to keep, and a question you need answered: it checks whether the retained information determines the answer, tests whether a simplified calculation agrees, and returns a concrete counterexample witness whenever it fails.

It runs entirely on exact integers, reduced rationals, and finite certificates—no real numbers or floating-point arithmetic, no irrational square roots, and no completed infinities.

---

## Why Granum Exists

Conventional scientific software often rounds numbers into floating-point approximations, mixes incompatible quantities, and treats coarse simplifications or noisy statistical estimates as exact facts. General-purpose proof assistants eliminate rounding errors, but typically sit atop classical set theory or infinitary type theories built around the continuum.

Granum takes a different starting point: **mathematics built from finite, indivisible grains and exact rational ratios—and a discipline for checking which mathematical conclusions survive simplification.**

Granum focuses on **tracking silent assumptions**—making the simplifying assumptions that math and physics routinely rely on explicit, inspectable, and toggleable, rather than invisible:

- **No floating-point drift.** Decimal literals like `0.5` are rejected by the parser (`FloatLiteral`). Exact fractions are written as reduced integer pairs (`1/2`) backed by finite 1024-bit exact integers.
- **No silent mixing of incompatible measurements.** Every dimensional quantity carries an explicit **grain** (such as `px`, `px/2`, or `px^2`), a **measure kind** (such as `axis`, `path`, or a quadrance `quad(F)` in a named grain-typed form `F`), an optional **site** anchor, and a finite **width**. Adding a Euclidean quadrance (`Q_b`) to a taxicab lattice path (`path`) is rejected as `KindMismatch`; adding `px` to `px/2` is rejected as `GrainMismatch` unless you explicitly call `regrain`.
- **No silent overflow or unverified division.** Integer widths grow syntactically (`+` widens by 1 bit, `×` adds widths) and narrowing is an explicit, fallible operation (`Overflow`). Capacity exhaustion never silently coerces to `false`. Division requires a verified nonzero proof (`NonZero` / `NZ` derivation) or, in modular rings `Z/n`, a multiplied-out inverse witness (`a · u ≡ 1 (mod n)`).
- **No mistaking estimates for exact facts.** Statistical or approximate quantities live in a quarantined type `Est[τ]`. An estimate cannot be compared with exact `=` or coerced to an exact value (`EstimateAsExact`). Comparisons (`le`, `lt`, `eq`) require a certified bound—an explicit rational interval `[lo, hi]` or a registry-sealed half-width (`RegCert`)—and return **True**, **False**, or **Undetermined** via exact squared-rational tests.
- **Testing whether conclusions survive simplification.** Merging states into coarse labels, composing coarse transitions, permuting states by a symmetry, coarsening a causal order, truncating a polynomial, or rescaling to a coarser grain may discard or rearrange distinctions. Granum checks directly whether the retained information still determines your conclusion, and whenever it fails, returns a **canonical counterexample witness** (the conflicting state pair, lexicographically smallest spurious coarse path with fine survivors, non-commuting step, 2-hop closure-only order link, or first changed predicate sample).
- **Toggleable spaces to work in.** Rather than re-specifying a metric or geometry from scratch every time, Granum provides composable space presets (`euclidean_2d`, `euclidean_3d`, `red_2d`, `green_2d`, `hexagonal_2d`, `hyperbolic_3d`, `minkowski_1_1`, `minkowski_1_3`) with named stencils (`axial`, `hexagonal`), site replication, and per-site overrides—so you can switch between Euclidean, relativistic, anisotropic, or curved discrete settings cleanly while every assumption stays explicit.

For the deeper foundational case—and a line-by-line technical analysis of why Granum is not built on Lean 4's kernel—see [WHY_NOT_LEAN.md](WHY_NOT_LEAN.md).

---

### A concrete example (Rule 150 on an 8-cell ring)

Take elementary cellular automaton Rule 150 on a periodic 8-cell ring (`256` states) and keep only the live-cell population (`0..8`):

- Every starting configuration returns to itself after 4 ticks ($F^4 = I$ over $\mathbb{F}_2$). Asking `determines` whether initial population determines population at tick 4 returns **`pass`** ([examples/rule150_determines.json](examples/rule150_determines.json)).
- Yet iterating the 1-step population-only transition relation for 4 ticks invents impossible outcomes (`1 → {1, 3, 5, 7}` instead of `{1}`). Asking `endpoints` returns **`reject`** with the canonical spurious history `[1, 3, 3, 3, 3]` and exact surviving fine-state counts `[8, 8, 8, 0, 0]`—pinpointing tick 3 as the exact step where no concrete ring state survives.

---

## What Granum Checks (`v0.5.1`)

Granum provides a Rust verification library (`granum_kernel`) and a strict single-claim JSON verifier (`granum_check`) behind one single-version `{id, spec: "0.5", check}` wire contract.

### CLI Methods (`granum_check`, `spec: "0.5"`)

| Method | Question Checked | On Refutation / Output |
|---|---|---|
| **`determines`** | Does a coarse state map `map` still uniquely determine an observable `observe` after input word `inputs`? | First conflicting fine state pair `[s1, s2]` with their distinct answers, per-label answer sets, and coarsest sufficient `refinement`. |
| **`endpoints`** | Does composing 1-step coarse transitions over `inputs` match the exact fine reachability endpoints? | Lexicographically smallest `spurious_path` across all impossible endpoints, with exact shrinking fine `survivors` ending in `[]`. |
| **`commutes`** | Does a state bijection `permutation` commute with the transition dynamics `step`? | Lexicographically smallest `(state, input)` where `perm(step(s, i)) ≠ step(perm(s), i)`. |
| **`direct_support`** | Is an acyclic coarsened partial order backed by direct fine edges, or did transitive closure invent new links? | Lexicographically smallest 2-hop `closure_only` triple `[a, b, c]` with witnessing fine edges (or `CertificateInvalid[coarsen-order]` if cyclic). |
| **`truncate`** | Does dropping high-degree polynomial terms (`>= below`) preserve a count predicate (`even`, `gt`, `ge`, `lt`, `le`, `eq`) on the declared finite `samples` list? | First sample `index` where the predicate flips, plus exact `kept`, `remainder`, `residual_range`, and `max_abs_index`. |
| **`rescale`** | Does coarsening integer counts by Euclidean `divmod` (`divisor`, symmetric signed `Z[bits]`: `\|q\| <= 2^(bits-1) - 1`) preserve a count predicate on the declared finite `samples` list? | First sample `index` where the predicate flips, plus exact `output_grain`, `quotients`, `remainders`, `residual_range`, and `max_abs_index`. |
| **`symmetry`** | Do matrix generators preserve a site's grain-typed form (and optional stencil / group order) over a toggleable space preset or custom `Space`? | Typed kernel error (`CertificateInvalid[sym-form]`, `CertificateInvalid[sym-stencil]`, `GrainMismatch`, ...). |
| **`transport`** | Are cross-site maps form-preserving, and is a closed transport loop flat or curved (non-trivial discrete holonomy)? | Typed kernel error (`CertificateInvalid[sym-transport]`, `UndeclaredSymmetry`, `GrainMismatch`, ...) or exact holonomy mismatch. |
| **`abstraction`** | Does a finite projection form a deterministic `CongruenceCert`, worst-case `NondetQuotient` `Est[Rat]` interval, weak/strong `CoarsenCert`, injective `decimate`, or `LossyLedger`? | Typed kernel error (`CertificateInvalid[congruence]`, `CertificateInvalid[coarsen-order]`, `UndeclaredAbstraction`, ...). |
| **`estimate`** | Does a squared-rational three-valued comparison (`le`, `lt`, `eq`) hold across exact rationals, `[lo, hi]` intervals, or registry estimators? | `undetermined` when spans overlap, `reject` when certified false, or `EstimateAsExact` / `CertificateInvalid[est-bound]`. |
| **`order`** | Is a `0/1` matrix a valid reflexive or strict partial order, and what are its exact `height`, `width`, `links`, `bd_action`, `linear_extensions`, `max_antichains`, `automorphisms`, and `ordering_fraction`? | `CertificateInvalid[refl\|irrefl\|antisym\|trans]` or exact computed `report` on mismatch (`skip` above exponential caps). |
| **`chromo`** | What is the exact blue, red, green, or hyperbolic quadrance/spread (`Q_b`/`Q_r`/`Q_g`, `s_b`/`s_r`/`s_g`, `q_h`/`S_h`, `sline_*`, `det2`)? | Exact rational `report`, `NullLine` / `NullPoint`, or `WidthMismatch`. |

### Core Rust Library Modules (`granum_kernel`)

Alongside the CLI checker, the Rust crate exposes the full exact kernel and mathematical library:

- **Scalars, grains, kinds & sites:** Bounded symmetric `Z[w]@g` and `N[w]@g`, 1024-bit `BigInt`, free-abelian `Grain` with `parse`/`to_ascii`/`regrain`/`divmod`, site-anchored `Pt`, grain-typed `Form` with deterministic `FormId`, checking **site → kind → grain → width** in order.
- **Exact algebra & certificates:** Reduced rationals (`Rat`), fallible `ExactField::eq_exact`, prime fields `F[p]` (deterministic 7-base `u64` Miller–Rabin), composite modular rings `Z/n` with inverse witnesses, univariate polynomials & truncated power series, multivariate polynomials (`Poly<F>` / `RatFn<F>`), constrained `sos_check` with declared nonnegativity & denominator proofs, and integer-box `grid` checks.
- **Rational geometry, finite orders & processes:** Blue/red/green/hyperbolic chromogeometry (`NullLine`/`NullPoint`), sealed `Perm[n]`, `Order[n]`, `StrictOrder[n]`, `Order2D[n]`, Benincasa–Dowker actions, Rideout–Sorkin sequential growth with validated probability dynamics, bounded total processes (`UnboundedLiveness` without a finite `within` bound; `Overflow` when `Emit::Widen` exhausts a cap), and quarantined `Est[τ]` with three-valued comparisons.

Every kernel failure maps to one of **25 typed error codes** (plus **21 mandatory `CertificateInvalid` detail tags** with no catch-all tag) or a distinct `FormatError` for malformed claims. See [docs/SPEC.md](docs/SPEC.md) and [schemas/granum.schema.json](schemas/granum.schema.json).

---

## Where Granum Is Useful

Granum is designed to be practical even for researchers who do not share a strictly finitist philosophy:

- **Model Reduction & Coarse-Graining Diagnostics:** Given a finite dynamical system, cellular automaton, causal order, polynomial model, or quantized grid and a proposed simplification, determine exactly what survives, what fails, and the coarsest sufficient refinement or counterexample witness.
- **Discrete Physics & Causal Set Theory:** Exact verification of finite poset combinatorics, order coarsening (detecting closure-invented causal links), spatial symmetry vs. dynamics commutation, Rideout–Sorkin growth, and discrete holonomy—while keeping exact counts separated from statistical estimators.
- **Exact Discrete Geometry & Quantized Hardware Datapaths:** Floating-point-free rational trigonometry and chromogeometry, plus syntactic bit-width growth and exact Euclidean rescaling with explicit output grains.
- **Verified Scientific Computing & Uncertainty Quantification:** A standalone type discipline (`Est[τ]` + `RegCert` + three-valued squared-rational comparisons) that keeps statistical dispersion distinct from certified error bounds, and makes spatial and abstraction assumptions explicit.
- **Neuro-Symbolic Math & AI Verification Oracles:** Separates untrusted search (LLMs, CAS tools, witness generators) from a fast, offline, deterministic JSON verifier returning structured diagnostics and canonical counterexamples.

---

## Quick Start

Requires **Rust 1.85+**. Granum has **zero external crate dependencies**—no network access is needed to build or test.

```sh
cd rust

# Run all unit, integration, contract-vector, and doc-test suites
cargo test --release

# Verify strict static lints and rustdoc (no unsafe, no floats, no unchecked arithmetic)
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps

# Build the single-claim CLI verifier
cargo build --release --bin granum_check
```

### Checking a single claim

From the repository root, `granum_check` reads one strict `{id, spec: "0.5", check}` JSON claim from a file or stdin (up to `16 MiB`) and emits a single-line JSON reply (`pass`, `reject`, `undetermined`, `skip`, `format_error`, or `internal_error`):

```sh
./rust/target/release/granum_check examples/rule150_determines.json
./rust/target/release/granum_check examples/rule150_endpoints.json
./rust/target/release/granum_check < claim.json
```

**Exit codes:** `0` judged (`pass`/`reject`/`undetermined`), `2` malformed JSON or schema (`format_error`), `3` unsupported spec/method or work/size budget exceeded (`skip`), `4` unexpected (`internal_error`). See [docs/USAGE_granum_check.md](docs/USAGE_granum_check.md) for the output schema, Python lossless-integer client snippet, and live worked examples.

### Optional Python helper (stdlib-only, outside the trusted kernel)

Once `granum_check` is built, you can drive it from Python with zero extra dependencies using [python/granum.py](python/granum.py) (`determines`, `endpoints`, `sufficiency`, `refine_to_congruence`):

```sh
python3 python/demo_rule150.py
```

---

## Architecture, Source Inventory & Direction

Rust is the fast, memory-safe host executing Granum's verifier today. Every compile-time vs. runtime enforcement boundary is audited in [docs/NOT_ENFORCED.md](docs/NOT_ENFORCED.md).

### Source-Size Inventory (`v0.5.1`)

Physical line counts across `rust/src/` (including inline unit tests, comments, and blank lines; zero external crates, `#![forbid(unsafe_code)]`, float-free):

- **Core kernel primitives (`rust/src/kernel/`):** `4,921` lines (including the zero-dependency 1024-bit `BigInt` module)
- **Exact math, preservation & certificate library (`rust/src/library/`):** `6,714` lines (`preservation`, `symmetry`, `abstraction`, `orders`, `chromo`, `estcmp`, `estreg`, `rat`, `field`, `mpoly`, `poly`, `growth`, `zmod`, `primes`)
- **Single strict JSON checker & CLI (`rust/src/checker/`, `format.rs`, `lib.rs`, `bin/granum_check.rs`):** `3,018` lines
- **Total `rust/src/`:** **`14,653` lines**.

### Next Steps

- **Sample-level sufficiency + rule diagnosis:** Connecting `rescale` / `truncate` directly with `determines` so one check reports both whether the retained value suffices and whether the proposed simplified rule uses it correctly.
- **Multi-stage integer datapath narrowing:** Adding optional symmetric rounding modes (toward zero / nearest-even alongside Euclidean floor) and chained multi-stage narrowing with cumulative `Est` drift bounds.
- **External estimator registries, profiles & surface language:** Wiring an external `estreg` registry file, inspectable workspace profiles, and eventually a `fold`-only total core language with quantifier-free induction so domain libraries move above a compact core kernel.

---

## Repository Map

```text
.
├── README.md
├── WHY_NOT_LEAN.md                  # Foundational position paper & Lean 4 comparison
├── docs/
│   ├── SPEC.md                      # Granum v0.5.1 specification, budgets & wire contract
│   ├── NOT_ENFORCED.md              # Audit of compile-time vs. runtime enforcement
│   └── USAGE_granum_check.md        # CLI checker usage, exit codes & worked examples
├── examples/
│   ├── rule150_determines.json      # Rule 150 on 8-cell ring: exact 4-tick population (pass)
│   └── rule150_endpoints.json       # Rule 150 on 8-cell ring: spurious count-only history (reject)
├── python/
│   ├── granum.py                    # Optional stdlib-only CLI client (outside trusted kernel)
│   └── demo_rule150.py              # Runnable Rule 150 refinement & quotient-sign demo
├── rust/
│   ├── Cargo.toml                   # Zero-dependency `granum_kernel` crate & lints
│   ├── README.md                    # Crate layout & developer quick reference
│   ├── src/kernel/                  # Trusted core primitives (incl. 1024-bit BigInt)
│   ├── src/library/                 # Preservation, symmetry, abstraction, exact math library
│   ├── src/checker/                 # Single strict RFC 8259 JSON decoder & dispatcher
│   ├── src/bin/granum_check.rs      # Single-claim CLI verifier
│   └── tests/                       # Contract, property, discrete, symmetry & hardening tests
├── schemas/
│   └── granum.schema.json           # Closed Draft 2020-12 JSON schema (`spec: "0.5"`)
└── tests/
    └── contract/
        └── vectors.jsonl            # 42 spec 0.5 contract vectors for all 6 preservation methods
```
