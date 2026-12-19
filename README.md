# Granum — A Foundation for Discrete, Exact, Explicit-Grain Mathematics

Granum is a deterministic, zero-dependency Rust mathematical kernel (`granum_kernel`) and JSON verifier (`granum_check`) designed as the foundation for a **universal discrete mathematical language and proof system**.

It runs entirely on exact integers, reduced rationals, explicit measurement grains, and finite certificates—no real numbers, no floating-point arithmetic, no irrational square roots, and no completed infinities.

At its current stage (`v0.5.1`), Granum provides the exact mathematical kernel as a Rust library and a strict single-claim CLI verifier whose most developed application is **auditing information preservation and loss**: given a finite model, the distinctions you intend to keep, and a question you need answered, it checks whether the retained information determines the answer, tests whether a simplified calculation agrees, and returns a minimal concrete counterexample whenever it fails.

---

## Three Connected Ideas

Granum is organized around three principles that reinforce one another: **discrete models**, **exact mathematics**, and **information preservation**.

### 1. Discrete Models
Granum starts from finite, indivisible units rather than the continuum: finite state spaces, bounded integer widths, explicit measurement units (**grains**), finite partial orders, rational geometry, and bounded processes. Every state, step, and quantity has a sharp identity—two values are either the same grain or distinct grains, never "within $10^{-12}$." Likewise, discrete spaces and finite causal orders refuse to smuggle in continuous symmetry, isotropy, or spatial homogeneity unless those properties are explicitly declared and verified.

### 2. Exact Mathematics (and Why Continuous Mathematics Loses Information)
Conventional scientific computing models the world with real numbers and then approximates them in floating point. That foundation quietly bakes information loss into the floor of the language before any analysis begins:
- Real numbers carry infinitely many digits, so every finite representation or measurement is already an uncounted truncation.
- Limits, smooth approximations, and floating-point rounding treat "small" remainders as zero by default, silently erasing distinctions every time you add, multiply, or take a square root.

Granum replaces that substrate with **exact integers, reduced rationals, and finite algebraic structures**. When you coarsen an integer by a divisor (`rescale`) or drop high-degree terms (`truncate`), discrete arithmetic splits the result cleanly into *what was kept* and *what was discarded*—an exact quotient plus an exact remainder, or kept terms plus an exact residual. Nothing disappears off the end of a mantissa.

### 3. Information Preservation and Loss
Discreteness is not merely a philosophical preference—it is what makes **exact information accounting** possible.

Whenever you simplify a system—merging states into coarse labels, composing coarse transitions, permuting states by a symmetry, coarsening a causal order, truncating a polynomial, or rescaling to a coarser grain—you may discard distinctions that change the answer. Over a finite, discrete domain, that question is **decidable and witnessable**:
- **Did we keep enough information?** (`determines`) — either every coarse label uniquely determines the answer, or Granum returns the first conflicting state pair `[s1, s2]` and the coarsest refinement that repairs it.
- **Did we use that information well?** (`rescale`, `truncate`) — separates unavoidable collisions (missing information) from a flawed simplified rule or threshold.
- **Can we iterate the reduced model safely?** (`endpoints`) — checks whether composing one-step coarse transitions invents impossible multi-step histories.

In one line: **discreteness gives you an exact ledger of distinctions, and information preservation is the audit on that ledger.** Without discreteness, the books are already smudged before the audit begins.

For the deeper foundational case—and a line-by-line comparison with Lean 4—see [WHY_NOT_LEAN.md](WHY_NOT_LEAN.md).

---

## Promising Applications

Even for researchers who do not hold a strictly finitist philosophy, an exact finite mathematical kernel and witness engine has immediate practical uses:

- **Quantized Arithmetic & Low-Bit Hardware/Algorithm Auditing:** Audit integer rescaling, bit-width narrowing, and finite decision tables—separating true quantization collisions from fixable threshold or readout errors, and testing exact remainder bounds before committing to low-bit kernels or custom hardware datapaths.
- **Discrete Physics, Causal Orders & Trace Auditing:** Verify finite poset combinatorics, Benincasa–Dowker actions, Rideout–Sorkin sequential growth, geometric and spacetime symmetry vs. dynamics commutation, discrete parallel transport and holonomy, and order coarsening—catching spurious causal links invented by transitive closure (which applies both to causal-set coarse-graining and to distributed-systems trace merging).
- **Rational Geometry & Verified Uncertainty Quantification:** Compute floating-point-free rational trigonometry and chromogeometry, and quarantine statistical or approximate quantities inside a distinct type (`Est[τ]`) with explicit rational bounds and three-valued comparisons (`True`, `False`, `Undetermined`), keeping estimates strictly separate from exact facts.
- **Model Reduction & Sensor Design:** Test whether a reduced set of observables or coarse states still determines a target outcome, locate the exact colliding configurations, and verify minimal repairs (such as adding a single extra measurement bit to resolve every ambiguity).
- **Neuro-Symbolic Verification Oracles:** Pair untrusted search (LLMs, computer algebra systems, heuristic generators) with a fast, offline, deterministic verifier that returns structured counterexamples rather than opaque guesses.

### A Concrete Example: Rule 150 on an 8-Cell Ring
Take elementary cellular automaton Rule 150 on a periodic 8-cell ring (`256` states) and keep only the live-cell population (`0..8`):
- Every starting configuration returns to itself after 4 ticks ($F^4 = I$ over $\mathbb{F}_2$). Asking `determines` whether initial population determines population at tick 4 returns **`pass`** ([examples/rule150_determines.json](examples/rule150_determines.json)).
- Yet iterating the one-step population-only transition relation for 4 ticks invents impossible outcomes (`1 -> {1, 3, 5, 7}` instead of `{1}`). Asking `endpoints` returns **`reject`** with the canonical spurious history `[1, 3, 3, 3, 3]` and exact surviving fine-state counts `[8, 8, 8, 0, 0]`—pinpointing tick 3 as the exact step where no concrete ring state survives ([examples/rule150_endpoints.json](examples/rule150_endpoints.json)).

---

## Tracking Silent Assumptions

Under the hood, the kernel enforces five core disciplines so that simplifying assumptions remain explicit, inspectable, and toggleable:

- **No floating-point drift:** Decimal literals like `0.5` are rejected (`FloatLiteral`). Exact fractions are reduced integer pairs (`1/2`) backed by 1024-bit exact integers.
- **No silent mixing of incompatible measurements:** Every dimensional quantity carries an explicit **grain** (such as `px`, `px/2`, or `px^2`), a **measure kind** (`axis`, `path`, or a quadrance `quad(F)` in a named grain-typed form `F`), an optional **site** anchor, and a finite **width**. Adding incompatible kinds (`KindMismatch`) or grains (`GrainMismatch`) is rejected unless explicitly regrained.
- **No silent overflow or unverified division:** Integer widths grow syntactically (`+` widens by 1 bit, `*` adds widths) and narrowing is explicit and fallible (`Overflow`); capacity exhaustion never silently coerces to `false`. Division requires a verified nonzero proof (`NonZero`) or, in modular rings `Z/n`, a multiplied-out inverse witness (`a * u = 1 (mod n)`).
- **No mistaking estimates for exact facts:** Approximate values live in `Est[τ]`, cannot be compared with exact `=` (`EstimateAsExact`), and evaluate inequalities via exact squared-rational three-valued logic.
- **Toggleable discrete spaces:** Composable space presets (`euclidean_2d`, `euclidean_3d`, `red_2d`, `green_2d`, `hexagonal_2d`, `hyperbolic_3d`, `minkowski_1_1`, `minkowski_1_3`) with named stencils, site replication, and per-site overrides let you switch between Euclidean, relativistic, anisotropic, or curved discrete settings while keeping every assumption explicit.

---

## Present Scope and Layered Architecture

Granum is built from the bottom up so that a small, auditable mathematical core can support broader tools without compromising exactness:

1. **Core Mathematical Kernel (`granum_kernel`, available now):** The zero-dependency Rust foundation containing exact `BigInt` and `Rat` arithmetic, explicit grains and measure kinds, prime fields `F[p]`, modular rings `Z/n`, multivariate polynomials and rational functions, chromogeometry, toggleable discrete spaces and holonomy, finite partial orders, bounded total processes, and quarantined estimates `Est[τ]`.
2. **Verification CLI (`granum_check`, available now):** A language-agnostic JSON verifier (`spec: "0.5"`) designed to be called from Python, C, Rust, or any host environment. Today, external scripts handle large-scale simulation, data collection, or training, while `granum_check` audits explicit finite slices (up to a few thousand states or samples) and returns minimal counterexamples.
3. **Planned Upper Layers (built on the same kernel):**
   - **Surface Language & Proof Layer:** A dedicated human-readable discrete math language (`fold`-only total definitions, algebraic elaboration, and quantifier-free induction) sitting above `granum_kernel`.
   - **Interactive Visual Workbench:** Because `granum_kernel` is `#![forbid(unsafe_code)]` with zero external dependencies, it can compile cleanly to WebAssembly—allowing a companion browser interface to visualize cellular automata, causal posets, discrete lattices, and live counterexamples directly on the exact kernel without bloating the core repository.
   - **Exact Discrete Physics Modeling & Simulation:** The kernel already holds the geometric, causal-order, and transport primitives needed for discrete physics; adding an evolution and simulation layer above `granum_kernel` would enable float-free discrete modeling where every step is guaranteed free of silent rounding, unit errors, and unstated continuum symmetries.

---

## Technical Reference (`v0.5.1`)

### CLI Methods (`granum_check`, `spec: "0.5"`)

| Method | Question Checked | On Refutation / Output |
|---|---|---|
| **`determines`** | Does a coarse state map `map` still uniquely determine an observable `observe` after input word `inputs`? | First conflicting fine state pair `[s1, s2]` with their distinct answers, per-label answer sets, and coarsest sufficient `refinement`. |
| **`endpoints`** | Does composing 1-step coarse transitions over `inputs` match the exact fine reachability endpoints? | Lexicographically smallest `spurious_path` across all impossible endpoints, with exact shrinking fine `survivors` ending in `[]`. |
| **`commutes`** | Does a state bijection `permutation` commute with the transition dynamics `step`? | Lexicographically smallest `(state, input)` where `perm(step(s, i)) != step(perm(s), i)`. |
| **`direct_support`** | Is an acyclic coarsened partial order backed by direct fine edges, or did transitive closure invent new links? | Lexicographically smallest 2-hop `closure_only` triple `[a, b, c]` with witnessing fine edges (or `CertificateInvalid[coarsen-order]` if cyclic). |
| **`truncate`** | Does dropping high-degree polynomial terms (`>= below`) preserve a count predicate (`even`, `gt`, `ge`, `lt`, `le`, `eq`) on the declared finite `samples` list? | First sample `index` where the predicate flips, plus exact `kept`, `remainder`, `residual_range`, and `max_abs_index`. |
| **`rescale`** | Does coarsening integer counts by Euclidean `divmod` (`divisor`, symmetric signed `w`-bit range `|q| <= 2^(w-1) - 1`) preserve a count predicate on `samples`? | First sample `index` where the predicate flips, plus exact `output_grain`, `quotients`, `remainders`, `residual_range`, and `max_abs_index`. |
| **`symmetry`** | Do matrix generators preserve a site's grain-typed form (and optional stencil / group order) over a toggleable space preset or custom `Space`? | Typed kernel error (`CertificateInvalid[sym-form]`, `CertificateInvalid[sym-stencil]`, `GrainMismatch`, ...). |
| **`transport`** | Are cross-site maps form-preserving, and is a closed transport loop flat or curved (non-trivial discrete holonomy)? | Typed kernel error (`CertificateInvalid[sym-transport]`, `UndeclaredSymmetry`, `GrainMismatch`, ...) or exact holonomy mismatch. |
| **`abstraction`** | Does a finite projection form a deterministic `CongruenceCert`, worst-case `NondetQuotient` `Est[Rat]` interval, weak/strong `CoarsenCert`, injective `decimate`, or `LossyLedger`? | Typed kernel error (`CertificateInvalid[congruence]`, `CertificateInvalid[coarsen-order]`, `UndeclaredAbstraction`, ...). |
| **`estimate`** | Does a squared-rational three-valued comparison (`le`, `lt`, `eq`) hold across exact rationals, `[lo, hi]` intervals, or registry estimators? | `undetermined` when spans overlap, `reject` when certified false, or `EstimateAsExact` / `CertificateInvalid[est-bound]`. |
| **`order`** | Is a `0/1` matrix a valid reflexive or strict partial order, and what are its exact `height`, `width`, `links`, `bd_action`, `linear_extensions`, `max_antichains`, `automorphisms`, and `ordering_fraction`? | `CertificateInvalid[refl|irrefl|antisym|trans]` or exact computed `report` on mismatch (`skip` above exponential caps). |
| **`chromo`** | What is the exact blue, red, green, or hyperbolic quadrance/spread (`Q_b`/`Q_r`/`Q_g`, `s_b`/`s_r`/`s_g`, `q_h`/`S_h`, `sline_*`, `det2`)? | Exact rational `report`, `NullLine` / `NullPoint`, or `WidthMismatch`. |

### Core Rust Library Modules (`granum_kernel`)

In addition to backing every CLI check, the Rust crate provides exact-math modules directly for Rust callers:
- **Scalars, grains, kinds & sites:** Bounded symmetric signed `Z[w]@g` and natural `N[w]@g` (`w`-bit width at explicit grain `g`), 1024-bit `BigInt`, free-abelian `Grain` (`parse`/`to_ascii`/`regrain`/`divmod`), site-anchored `Pt`, and grain-typed `Form` with deterministic `FormId`, checking **site -> kind -> grain -> width** in order.
- **Exact algebra & certificates:** Reduced rationals (`Rat`), fallible `ExactField::eq_exact`, prime fields `F[p]` (deterministic 7-base `u64` Miller–Rabin), composite modular rings `Z/n` with inverse witnesses, univariate polynomials & truncated power series, multivariate polynomials (`Poly<F>` / `RatFn<F>`), constrained `sos_check` with declared nonnegativity & denominator proofs, and integer-box `grid` checks.
- **Rational geometry, finite orders & processes:** Blue/red/green/hyperbolic chromogeometry (`NullLine`/`NullPoint`), sealed `Perm[n]`, `Order[n]`, `StrictOrder[n]`, `Order2D[n]`, Benincasa–Dowker actions, Rideout–Sorkin sequential growth with validated probability dynamics, bounded total processes (`UnboundedLiveness` without a finite `within` bound; `Overflow` when `Emit::Widen` exhausts a cap), and quarantined `Est[τ]` with three-valued comparisons.

Every kernel failure maps to one of **25 typed error codes** (plus **21 mandatory `CertificateInvalid` detail tags** with no catch-all tag) or a distinct `FormatError` for malformed claims. See [docs/SPEC.md](docs/SPEC.md) and [schemas/granum.schema.json](schemas/granum.schema.json).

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

### Checking a Single Claim

From the repository root, `granum_check` reads one strict `{id, spec: "0.5", check}` JSON claim from a file or stdin (up to `16 MiB`) and emits a single-line JSON reply (`pass`, `reject`, `undetermined`, `skip`, `format_error`, or `internal_error`):

```sh
./rust/target/release/granum_check examples/rule150_determines.json
./rust/target/release/granum_check examples/rule150_endpoints.json
./rust/target/release/granum_check < claim.json
```

**Exit codes:** `0` judged (`pass`/`reject`/`undetermined`), `2` malformed JSON or schema (`format_error`), `3` unsupported spec/method or work/size budget exceeded (`skip`), `4` unexpected (`internal_error`). See [docs/USAGE_granum_check.md](docs/USAGE_granum_check.md) for the output schema, Python lossless-integer client snippet, and worked examples.

### Optional Python Helper (stdlib-only, outside the trusted kernel)

Once `granum_check` is built, you can drive it from Python with zero extra dependencies using [python/granum.py](python/granum.py) (`determines`, `endpoints`, `sufficiency`, `refine_to_congruence`):

```sh
python3 python/demo_rule150.py
```

---

## Architecture & Source Inventory (`v0.5.1`)

Rust is the fast, memory-safe host executing Granum's verifier today. Every compile-time vs. runtime enforcement boundary is audited in [docs/NOT_ENFORCED.md](docs/NOT_ENFORCED.md).

Physical line counts across `rust/src/` (including inline unit tests, comments, and blank lines; zero external crates, `#![forbid(unsafe_code)]`, float-free):

- **Core kernel primitives (`rust/src/kernel/`):** `4,921` lines (including the zero-dependency 1024-bit `BigInt` module)
- **Exact math, preservation & certificate library (`rust/src/library/`):** `6,714` lines (`preservation`, `symmetry`, `abstraction`, `orders`, `chromo`, `estcmp`, `estreg`, `rat`, `field`, `mpoly`, `poly`, `growth`, `zmod`, `primes`)
- **Single strict JSON checker & CLI (`rust/src/checker/`, `format.rs`, `lib.rs`, `bin/granum_check.rs`):** `3,018` lines
- **Total `rust/src/`:** **`14,653` lines**.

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
