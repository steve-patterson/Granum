# Granum Specification (`v0.5.1`)

Granum is a deterministic, zero-dependency verification kernel and CLI (`granum_check`) for **finite, explicit-grain mathematics** and **conclusion preservation under simplification**.

Every computation in Granum uses exact finite integers (`Z[w]@g`, `N[w]@g`, 1024-bit `BigInt`), reduced exact rationals (`Rat`), and finite certificates. There is no floating-point arithmetic, no irrational square-root adjoining (only exact integer arithmetic and squared-rational tests), and no completed infinities.

---

## 1. Organizing Principle

Simplifying or transforming a model—merging states into coarse labels, composing coarse transitions, permuting states by a symmetry, coarsening a causal order, truncating a polynomial, or rescaling to a coarser grain—may discard or rearrange distinctions. Granum treats that information change as an explicit mathematical object and answers one central question:

> **Does the information retained by a simplification still determine a stated mathematical conclusion—and if not, what is the canonical witness showing where it fails?**

Four rules apply across every analysis:

1. **Exact finite arithmetic only.** All integers, rationals, polynomials, bit matrices, and grains are finite and exact. Decimal float tokens are rejected everywhere (`FormatError` / `FloatLiteral`). Capacity exhaustion returns a typed `Overflow` error rather than wrapping or fabricating a `false` Boolean.
2. **Explicit measurement discipline.** Dimensional scalars carry an explicit **site** (`Option<SiteId>`), **measure kind** (`Axis`, `Path`, `Quad(FormId)`, `Spread(FormId)`), **grain** (`Grain`), and **width** (`w <= 128`, or 1024-bit `BigInt` in `Rat` / `mpoly`). Combining two values checks **site → kind → grain → width** in that order (`UndeclaredSymmetry` → `KindMismatch` → `GrainMismatch` → `WidthMismatch`/`Overflow`). Dimensionless unitless scaling (`Grain::one()`, `Kind::None`, no site) and `pow(1)` preserve `Kind`.
3. **Quarantined estimates.** Statistical or bounded approximations live in `Est[τ]` with a required bound (an exact rational interval `[lo, hi]` or a registry-sealed `RegCert`). Estimates cannot be compared with exact `=` or coerced to exact values (`EstimateAsExact`); comparisons are three-valued (`True`, `False`, `Undetermined`) and squared-rational (no square roots).
4. **Canonical witnesses and strict failure.** Every preservation analysis returns a deterministic `Decision<Evidence, Witness>`: either `Preserved(evidence)` (`verdict: "pass"`) or `Refuted { evidence, witness }` (`verdict: "reject"`), where the witness follows the exact priority order defined in §3. Malformed inputs return `format_error`, unsupported specs/methods or work-budget overruns return `skip`, and kernel invariant or capacity failures return `reject` with a typed `ErrorCode` tag (`report: null`).

---

## 2. Core Primitives (`rust/src/kernel/` & `rust/src/library/`)

### 2.1 Kernel Types (`rust/src/kernel/`)
- **`BigInt`**: stack-allocated 1024-bit exact signed integer (`Overflow` on ceiling exceedance).
- **`Z` / `N` (`scalar`)**: bounded signed/unsigned integers (`w <= 128`) carrying `(width, grain, kind, site)`. `Z[w]` uses symmetric signed bounds `|v| <= 2^(w-1) - 1` so negation is total. Addition widens by 1 bit (`max(w1, w2) + 1`); multiplication adds widths (`w1 + w2`); `narrow(w)` is explicit and fallible. `NonZero<T>` witnesses nonzero divisors.
- **`Grain`**: free-abelian group of named indivisible units (`px`, `tick`, `cell`, `px/tick`, `px^2`, ...) with exact rational scale factors, canonical `parse` / `to_ascii`, $O(\log |p|)$ `pow`, `regrain`, and `divmod`.
- **`SiteId`, `FormId`, `Form`, `Pt` (`measure`)**: generic `n`-dimensional site-anchored points and grain-typed symmetric bilinear forms identified by deterministic SHA-256 `FormId`.
- **`Fin`, `FinSet`, `MSet`, `Rel`**: finite sets, multisets, and bit-matrix relations over `Fin[n]`.
- **`Perm`, `Order`, `StrictOrder`, `Order2D`**: sealed finite permutations and certified partial orders (`POCert`, `SPOCert`, `to_strict`, `to_reflexive`, `conv_pair`).
- **`Plurality`, `Projection`, `RecoverableLedger`, `LossyLedger`**: labeled finite pluralities and sealed projections `π : Fin[n] → Fin[k]`. `Plurality::combine_without_projection` always fails with `UndeclaredAbstraction`; `LossyLedger` records counts and a required non-empty `dropped` description while omitting fibers and `Projection`.
- **`Fp`**: prime fields `F[p]` verified by deterministic 7-base `u64` Miller–Rabin (zero floats, zero `sqrt`).
- **`Process`**: total finite step relations `S × I → S × (O + Widen + Halt)`, invariants, preconditions, and bounded liveness (`UnboundedLiveness` when no `within` bound is declared; `Overflow` if `Emit::Widen` exhausts a cap before reaching the target).
- **`Est` / `Bound`**: quarantined estimates with sealed `EstimatorBound` constructors.
- **`ErrorCode` / `CertDetail`**: **25 typed kernel error codes** and **21 mandatory `CertificateInvalid` detail tags** (no catch-all tag).

### 2.2 Library Modules (`rust/src/library/`)
- **`preservation`**: the 6 preservation analyses (`determines`, `endpoints`, `commutes`, `direct_support`, `truncate`, `rescale`), typed `Decision<E, W>`, canonical witnesses, and method-specific work budgets.
- **`symmetry`**: finite site tables `Space`, composable space/form/stencil presets (`euclidean_2d`, `euclidean_3d`, `red_2d`, `green_2d`, `hexagonal_2d`, `hyperbolic_3d`, `minkowski_1_1`, `minkowski_1_3`, `axial`, `hexagonal`, plus site replication and per-site overrides), sealed `SymCert` (lattice `GL_n(Z)` or rational `GL_n(Q)` with `regrain_factor`, stencil check, group order), path-indexed `TransportCert` with exact closed-loop discrete holonomy, and fallible-equality `QtyRat`.
- **`abstraction`**: `FiniteMachine`, `CongruenceCert`, `NondetQuotient` (with worst-case `Est[Rat]` observable intervals), `CoarsenCert` (`CoarsenMode::WeakAcyclic` / `CoarsenMode::StrongCongruent`), `order_volume_count`, injective `decimate`, `alexandrov_profile`, and `verify_vertex_transitive`.
- **`estreg` & `estcmp`**, **`orders`**, **`chromo`**: quarantined estimate registry & root-free three-valued comparisons (with exact-point fast path), finite order combinatorics & Benincasa–Dowker actions, and blue/red/green/hyperbolic chromogeometry.
- **Additional exact math modules (`rust/src/library/`):** `rat` (`Rat`), `field` (`ExactField` with fallible `eq_exact`), `mpoly` (multivariate polynomials used by `truncate`, plus rational identities, constrained `sos_check`, integer-box `grid`, `nz_derive`), `poly` (univariate polynomials & truncated power series), `zmod` (`Z/n` with inverse witnesses), `primes` (sieve & Bertrand witnesses), and `growth` (Rideout–Sorkin sequential growth with validated probability dynamics and complete predecessor recovery).

---

## 3. Preservation Analyses (`library::preservation`)

All six methods return `Decision<Evidence, Witness>` (`Preserved(evidence)` or `Refuted { evidence, witness }`) with deterministic canonical witnesses, and enforce the unified work budgets of §4.3 in both public Rust calls (`Err(Overflow)`) and CLI pre-checks (`verdict: "skip"`).

### 3.1 `determines`
Given a deterministic `FiniteMachine` (`step[s][i]`), a surjective map `map : Fin[n] → Fin[k]`, an input word `inputs = [i_0, ..., i_{t-1}]`, and an integer observable `observe[s]`:

- Evaluates `q(s) = observe[run(s, inputs)]` for every fine state `s`.
- **Preserved** iff `q` is constant on every fiber of `map` (each coarse label determines a single answer).
- **Evidence:** `answers[c]` (sorted unique answers per coarse label `c`) and `refinement` (coarsest sufficient refinement grouping states by `(map[s], q(s))`, canonically numbered in order of first appearance by fine state `0..n`).
- **Canonical witness on refutation:** `PairWitness { states: [s1, s2], answers: [a1, a2] }` — the lexicographically smallest pair `s1 < s2` with `map[s1] == map[s2]` and `q(s1) != q(s2)`.

### 3.2 `endpoints`
Given a deterministic `FiniteMachine` (`step`), a surjective `map : Fin[n] → Fin[k]`, and an input word `inputs`:

- Computes `exact[c]` (sorted unique labels `map[run(s, inputs)]` for `s` in fiber `c`) and `projected[c]` (sorted unique labels reachable by composing the 1-step coarse nondeterministic transition graph along `inputs`).
- **Preserved** iff `exact == projected` for every starting coarse label `c`. (Note: endpoint agreement is weaker than full-history path agreement; see `W03`.)
- **Canonical witness on refutation:** `SpuriousPath { labels, survivors }` — for the lexicographically least starting label `c_0` with any extra endpoint in `projected[c_0] \ exact[c_0]`, the **lexicographically smallest entire coarse label sequence** `[c_0, c_1, ..., c_t]` reachable in the projected transition graph whose endpoint `c_t` is absent from `exact[c_0]`, together with `survivors[r]` (the exact fine states in fiber `c_r` still alive after following `[c_0, ..., c_r]`, ending with `survivors[t] = []`).

### 3.3 `commutes`
Given a deterministic `FiniteMachine` (`step`) and a bijection `permutation` (`Perm[n]`):

- Checks whether `perm(step(s, i)) == step(perm(s), i)` for all states `s` and inputs `i`.
- **Canonical witness on refutation:** `NonCommuting { state, input, move_then_transform, transform_then_move }` — lexicographically smallest `(state, input)` where the two paths diverge.

### 3.4 `direct_support`
Given a reflexive partial order `order` (`Order[n]`, verified via `POCert`) and a surjective `map : Fin[n] → Fin[k]`:

- First seals `CoarsenCert::verify(&order, &pi, CoarsenMode::WeakAcyclic)` (failing with `CertificateInvalid[coarsen-order]` if the coarse quotient contains a cycle).
- Checks whether every transitive coarse order edge `a < c` in the quotient order is already witnessed by at least one direct fine edge `x < y` with `map[x] = a` and `map[y] = c` (no closure-only invented links).
- **Canonical witness on refutation:** `ClosureOnly { labels, fine_edges }` — whenever closure adds any non-direct comparison to a finite DAG, a 2-hop witness always exists. Returns the lexicographically smallest 2-hop triple `[a, b, c]` with direct coarse edges `a -> b` and `b -> c` and no direct `a -> c`, paired with the lexicographically smallest fine witness edge `[x_j, y_j]` for each hop.

### 3.5 `truncate`
Given a declared `grain` (any valid `Grain::parse` expression such as `"cell"`, `"px/2"`, or `"1"`), an integer polynomial `coeff = [a_0, ..., a_d]`, a degree cutoff `below`, a finite list of exact integer `samples`, and a count predicate `test` (`even`, `gt`, `ge`, `lt`, `le`, `eq`):

- Splits `P(x)` into `kept` (degrees `< below`) and `remainder` (degrees `>= below`), verifies the symbolic identity `P == K + R` in `Poly<Rat>`, evaluates `P(x)` and `kept(x)` exactly via `BigInt` Horner evaluation, and compares `test(P(x))` vs. `test(kept(x))` at every sample.
- **Scope:** Certifies preservation over the **declared finite `samples` list** (not universally across all integers).
- **Evidence:** `kept`, `remainder` (trimmed of trailing zeros), `residual_range: [min_r, max_r]`, and `max_abs_index` (first sample index maximizing `|P(x) - kept(x)|`).
- **Canonical witness on refutation:** `ChangedAnswer { index, original, simplified }` — smallest sample index where the predicate answer flips.

### 3.6 `rescale`
Given a declared `grain` (any valid `Grain::parse` expression), a positive integer `divisor` (`1..=u64::MAX`), symmetric bit width `bits` (`1..=128`), a finite list of exact integer `samples`, and a count predicate `test` (`even`, `gt`, `ge`, `lt`, `le`, `eq`):

- Applies exact Euclidean `divmod` (`x = divisor * q + r` with `0 <= r < divisor`, coarsening the grain to `output_grain = grain * divisor`) via kernel `Z::divmod`, checks that every quotient `q` fits in **symmetric signed `Z[bits]`** (`|q| <= 2^(bits-1) - 1`, so e.g. `bits = 8` allows `-127..=+127` and `-128` overflows; `bits = 2` allows `{-1, 0, +1}`; `bits = 1` allows `{0}`), and compares `test(x)` against `test(divisor * q)` on every sample.
- **Scope:** Certifies preservation over the **declared finite `samples` list** (not universally across all integers). Overflow on *any* sample returns `Err(Overflow)` without a partial report.
- **Evidence:** `output_grain` (canonical ASCII grain expression round-tripping through `Grain::parse` for stage chaining), `quotients`, `remainders`, `residual_range: [min_r, max_r]`, and `max_abs_index`.
- **Canonical witness on refutation:** `ChangedAnswer { index, original, simplified }` — smallest sample index where `test(x) != test(divisor * q)`.
- **Planned (post-`v0.5.1`):** Optional symmetric rounding modes (toward zero / nearest-even alongside Euclidean floor) and multi-stage chained narrowing with cumulative `Est` drift bounds for integer-native DSP and AI datapaths.

---

## 4. Wire Contract (`granum_check` & `schemas/granum.schema.json`)

### 4.1 Request Envelope
Every request is a single strict RFC 8259 JSON object (no duplicate keys, no trailing garbage, no float tokens, max nesting depth `128`, max input size `16 MiB`) with **exactly three keys**:

```json
{
  "id": "<non-empty string>",
  "spec": "0.5",
  "check": { "method": "...", ... }
}
```

- Single accepted spec version: `"0.5"`. Any other `spec` string returns `verdict: "skip"` (exit `3`, `report: null`).
- Supported methods (12 total): `determines`, `endpoints`, `commutes`, `direct_support`, `truncate`, `rescale`, `symmetry`, `transport`, `abstraction`, `estimate`, `order`, `chromo`.
- Unknown `method` strings return `verdict: "skip"` (exit `3`, `report: null`).
- Every method and variant object is decoded in full before evaluation. Missing, extra, mode-inapplicable, or malformed fields return `verdict: "format_error"` (exit `2`, `report: null`).
- Rational string grammar: `^-?[0-9]+(/[1-9][0-9]*)?$` (strictly positive denominator; `1/-2` and `1/0` are `format_error`).
- **Large integer interoperability (RFC 8259 §6):** `granum_check` emits exact JSON integers up to `i64`/`i128` without precision loss. Downstream consumers in IEEE-754 binary64 environments (such as JavaScript `JSON.parse`) should use a lossless integer parser (`BigInt`, Python `json`, or Rust) when reading integers outside `±(2^53 - 1)`.

### 4.2 Reply Envelope
`granum_check` writes exactly one JSON line to stdout:

```json
{
  "id": "<request id | null>",
  "partial": false,
  "verdict": "pass" | "reject" | "undetermined" | "skip" | "format_error" | "internal_error",
  "tag": "<ErrorCode tag | null>",
  "reason": "<concise explanation>",
  "report": { ... } | null,
  "kernel": "granum v0.5.1"
}
```

| `verdict` | Meaning | Exit Code |
|---|---|---:|
| `pass` | Claim verified (`report.holds: true` for preservation methods; certificate/quantity verified for geometry, order, estimate, or chromo). | `0` |
| `reject` | Preservation claim refuted with canonical witness (`report.holds: false`, `tag: null`), computed result differed from `expect`, or a kernel invariant/capacity error occurred (`tag` set, `report: null`). | `0` |
| `undetermined` | Three-valued `estimate` comparison had overlapping spans (when no explicit `expect` overrides it). | `0` |
| `skip` | Unsupported `spec`, unsupported `method`, or declared work/size budget exceeded. | `3` |
| `format_error` | Invalid JSON, float token, duplicate key, or schema/shape violation. | `2` |
| `internal_error` | Unexpected internal panic caught at the CLI boundary. | `4` |

### 4.3 Unified Work & Capacity Budgets (`skip` on CLI, `Overflow` in Rust)
The authoritative constants in `library::preservation::limits`, `checker::discrete`, `checker::geometry`, and `bin::granum_check` are:

| Scope / Budget | Exact Cap |
|---|---:|
| CLI input size (`granum_check`) | `16,777,216` bytes (`16 MiB`) |
| JSON nesting depth (`checker::json`) | `128` (`format_error`) |
| `determines`: `n` states, `m` inputs, `h` horizon, work `n·max(h,1) + n·m` | `4,096` / `256` / `4,096` / `2,000,000` |
| `endpoints`: `n` states, `m` inputs, `h` horizon, work `(n + k²)·max(h,1) + n·m` | `4,096` / `256` / `4,096` / `2,000,000` |
| `commutes`: `n` states, `m` inputs, work `n·m` | `4,096` / `256` / `2,000,000` |
| `direct_support` & `abstraction` orders: `n` events, `k` classes, work `n³` | `4,096` / `4,096` / `2,000,000` (`n <= 125`) |
| `truncate` / `rescale`: `coeff.len()`, `samples.len()`, work `max(coeff.len(),1)·samples.len()` | `256` / `4,096` / `2,000,000` |
| `order` (standalone): matrix `n`, subset ops (`linear_extensions`, `max_antichains`), `automorphisms` | `64` / `20` / `9` |
| `abstraction` projection: `codomain`, `map.len()` | `256` / `4,096` |
| `symmetry` / `transport` preset `space.sites` | `256` (`format_error`) |

---

## 5. Error Codes & Certificate Detail Tags

Every kernel failure maps to one of **25 typed `ErrorCode`s** (`rust/src/kernel/error.rs`):

`DivisionByZero`, `Overflow`, `NotInGrain`, `NullLine`, `NullPoint`, `NotGrounded`, `NoCompositionalInverse`, `IdentityFails`, `CertificateInvalid`, `NotCanonical`, `GrainMismatch`, `KindMismatch`, `WidthMismatch`, `NonTotal`, `FloatLiteral`, `UnboundedQuantifier`, `EstimateAsExact`, `InvariantFails`, `LivenessFails`, `UnboundedLiveness`, `UncertifiedOrder`, `PreconditionFails`, `UndeclaredBound`, `UndeclaredSymmetry`, `UndeclaredAbstraction`.

Every `CertificateInvalid` carries one of **21 mandatory `CertDetail` tags** (no catch-all):

`refl`, `irrefl`, `antisym`, `trans`, `roundtrip`, `perm`, `aut`, `aut-complete`, `natural`, `chain-cover`, `antichain-partition`, `est-bound`, `witness`, `sos`, `ident`, `grid`, `sym-form`, `sym-stencil`, `sym-transport`, `congruence`, `coarsen-order`.
