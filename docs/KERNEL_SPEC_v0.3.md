# Kernel Specification v0.3: Explicit Symmetry, Transport, and Finite Abstraction

Status: implemented by `granum_kernel` v0.3.2. This document summarizes the v0.3
additions and v0.3.1/v0.3.2 hardening on top of `KERNEL_SPEC_v0.1.1.md` and
`KERNEL_SPEC_v0.2_ADDENDUM.md`.
`schemas/granum_v0.3.schema.json` is authoritative for the JSON field lists of the
new claim methods; this document is authoritative for their semantics.

## 1. Thesis: No Silent Abstractions

Every abstraction in Granum must be declared and sealed:

- **No silent symmetry.** Two sites of a space are never interchangeable unless a
  sealed `SymCert` or `TransportCert` says so. Measures carry a site anchor, and
  combining measures anchored at different sites fails with `UndeclaredSymmetry`.
- **No silent transport.** Moving a measure from one site to another is possible
  only through `TransportCert::transport_quad`, along an explicit path. Closed
  paths expose their exact discrete holonomy; flatness is never assumed.
- **No silent merging.** Distinct labeled states of a `Plurality` are never
  combined or counted unless an explicit `Projection` is applied, and a lossy
  projection must record what it dropped. Violations fail with
  `UndeclaredAbstraction`.

No rotational isotropy, translational homogeneity, or equiprobable quotient is a
default. A homogeneous space is simply a space with one site.

## 2. Kernel / library split

- **Kernel** (`src/kernel/`): `SiteId`, `FormId`, `Kind`, `Grain`, site-anchored
  `Z`, generic points `Pt`, grain-typed forms `Form`, `Plurality`, `Projection`,
  and the recoverable/lossy ledgers. Also the error codes
  `UndeclaredSymmetry` and `UndeclaredAbstraction` and the detail tags
  `sym-form`, `sym-stencil`, `sym-transport`, `congruence`, `coarsen-order`.
- **Library** (`src/library/`): `symmetry.rs` (`QtyRat`, `GrainMatrix`, `Space`,
  `SymCert`, `TransportCert`, geometry presets) and `abstraction.rs`
  (`FiniteMachine`, `CongruenceCert`, `NondetQuotient`, `CoarsenCert`,
  `order_volume_count`, `decimate`, `alexandrov_profile`,
  `verify_vertex_transitive`).
- **Checker** (`src/checker/v03.rs`): JSON claims with methods `symmetry`,
  `transport`, `abstraction`.

## 3. Sites, forms, and kinds

- `SiteId(usize)` indexes a site table `Fin[m]`. `SiteId::HOMOGENEOUS = SiteId(0)`.
- `FormId` is a deterministic SHA-256 digest of a normalized grain-typed form
  (optional tag, axis grains, target grain, entries), computed by a
  zero-dependency SHA-256 implementation, so it is stable across runs.
- `Kind` is `None | Axis(i) | Path | Quad(FormId) | Spread(FormId)`. Site anchors
  are stored separately on each value (`Z::site()`, `QtyRat::site()`).
  In `v0.3.1`, `Z::with_site`, `Z::with_kind`, `Z::retag_site_and_form`, and
  `QtyRat::new` are crate-internal (`pub(crate)`), and `QtyRat` omits `PartialEq`
  in favor of fallible `QtyRat::eq_value`, so sites and kinds are earned solely
  through sealed operations.
- `Pt`: a point at a site with per-axis grains. Coordinates are unkinded and
  must not carry a conflicting site anchor (`UndeclaredSymmetry`).
  `axis(i, a, b)`, `path(a, b)`, and `Form::quad(a, b)` require `a` and `b` at
  the same site (`UndeclaredSymmetry` otherwise). `path` additionally requires one
  uniform axis grain.
- `Form`: a sealed symmetric integer bilinear form whose nonzero entry `(i, j)`
  carries grain `g_Q / (u_i · u_j)`; zero entries adopt that slot grain.
  `Form::dot_vec` validates coordinate sites and folds products in a balanced
  binary tree (`clog2(k)` width growth). `Form::quad_vec` / `quad` return `Z`
  with kind `Quad(form.id())`, grain `g_Q`, and the point's site. Unit entries
  (`-1`, `1`) act through `Z::tern_mul`, so a `BLUE`/`RED`/`GREEN` quadrance of
  `Z[w]` coordinates keeps width `2w + 3`.

## 4. Global precedence

When two values are combined (`+`, `−`, equality), checks run in this order:

1. **site**: both anchored and different → `UndeclaredSymmetry`
2. **kind**: different kinds → `KindMismatch`
3. **grain**: different grains → `GrainMismatch`
4. **width**: range/width limits → `WidthMismatch` / `Overflow`

Multiplication drops the kind to `None` (including when multiplying by a
dimensionless unitless scalar `1@1`; preserving `Kind` under dimensionless
scalar scaling is under consideration for `v0.4`), keeps the site, and still
refuses two different sites (`UndeclaredSymmetry`). The same precedence applies
to kinded rationals `QtyRat` (so `s_b + s_r` is `KindMismatch`).

## 5. Symmetry and transport

- `GrainMatrix`: a rational matrix mapping column-axis grains to row-axis grains;
  nonzero entry `(i, j)` carries grain `row_i / col_j`. Determinants are exact.
- `Space`: a non-empty site table; each site has a `Form` and an optional finite
  stencil of step vectors. Toggleable space presets (`euclidean_2d`,
  `euclidean_3d`, `red_2d`, `green_2d`, `hexagonal_2d`, `hyperbolic_3d`,
  `minkowski_1_1`, `minkowski_1_3`) and composable builders (`Space::uniform`,
  `with_sites`, `with_stencil`, `with_site`, `with_site_form`,
  `with_site_stencil`) plus stencil presets (`axial_stencil`,
  `hexagonal_stencil`) and verified helpers (`d4_lattice_sym`,
  `hex_lattice_sym`, `flat_transport`) expand into the exact same explicit
  `Space` and sealed certificates without hiding any assumptions.
- `SymCert::verify(space, site, lattice_only, generators, expect_group_order)`:
  every generator must be non-singular, preserve the site form
  (`Rᵀ M R = M`, tag `sym-form`), and preserve the stencil if present
  (`sym-stencil`). Lattice mode also requires integer entries and `|det| = 1`.
  Rational mode records `regrain_factor`, the LCM of generator denominators
  needed to realize the generators on an integer lattice. An expected group order
  is checked by closing the generated subgroup (cap 4096).
- `TransportCert::verify(space, edges)`: edges must form a contiguous path; each
  edge map must be non-singular and satisfy `Tᵀ M(to) T = M(from)`
  (`sym-transport`), and map stencils bijectively when both ends declare one.
  `holonomy()` requires a closed loop and returns the composed map;
  `is_flat_loop()` is true iff that map is the identity.
  `transport_quad(q)` retags a quadrance from the start site/form/grain to the
  end site/form; a wrong site is `UndeclaredSymmetry`, a wrong form is
  `KindMismatch`, and a wrong grain (`!= from_grain`) is `GrainMismatch`.

## 6. Finite abstraction

- `Plurality`: distinct non-empty labeled states (`Plurality::new` rejects empty,
  whitespace-only, or duplicate labels as `NotCanonical`).
  `combine_without_projection` always fails with `UndeclaredAbstraction`.
- `Projection`: a total map `π : Fin[n] → Fin[k]`, `k ≥ 1`. `Projection::count(n)`
  is the collapse to one class. `Projection::apply_to(&plurality)` groups labels
  into macro-class fibers. `classify_recoverable` keeps counts and exact fibers;
  `classify_lossy(w, dropped)` keeps only `domain`, `codomain`, counts, and a
  non-empty `dropped` description (dropping both fibers and the fine map `π`;
  empty `dropped` → `UndeclaredAbstraction`).
- `CongruenceCert::verify(machine, π)`: checks `π(a) = π(b) ⇒ π(δ(a, i)) = π(δ(b, i))`.
  Failure is `CertificateInvalid[congruence]` with deterministic counterexample
  `[rep, disagree, input]`. For non-surjective projections, any empty macro-class
  receives a conventional self-loop so the quotient machine stays total (whereas
  `NondetQuotient` records no witnessed transitions from an empty class).
- `NondetQuotient`: exact set-valued quotient transitions for any projection.
  `observable_interval` verifies `active.universe() == projection.codomain()`
  (`WidthMismatch` otherwise) and returns an `Est[Rat]` whose bound is the
  interval `[min, max]` of the observable over all microstates in the active
  fibers; no distribution is assumed. In JSON, supplied `observable` and `active`
  fields are always parsed and validated even if `expect.intervals` is omitted.
- `CoarsenCert::verify(order, π, mode)`: `WeakAcyclic` forms initial cross-class
  edges witnessed by cross-fiber pairs, requires the resulting graph to be
  acyclic, and takes its transitive closure (which can introduce closure-induced
  relations between outer classes even when no direct pair between them was
  related). `StrongCongruent` additionally requires every cross-fiber pair to
  agree. Failure is `CertificateInvalid[coarsen-order]`.
- `order_volume_count`: fiber sizes as an `MSet`. `decimate(order, inclusion)`:
  the induced sub-order on an injective list of events.
- `alexandrov_profile(order, x)`: `(past_profile, future_profile)`, where entry
  `m` counts related elements whose open interval with `x` has size `m`.
- `verify_vertex_transitive(adjacency, generators)`: generators must be
  permutations preserving adjacency, and the orbit of vertex 0 must be the whole
  vertex set.

## 7. JSON claims

| method | required fields | checks |
|---|---|---|
| `symmetry` | `space`, `site`, `kind` (`lattice`/`rational`), `generators` | `SymCert`; optional `expect.group_order`, `expect.regrain_factor` |
| `transport` | `space`, `edges` | `TransportCert`; optional `expect.flat_loop`, `expect.holonomy` |
| `abstraction` | `target` (`projection` when the target needs one) | congruence, nondet quotient, coarsen order (incl. `volume_only`, `decimate`), `alexandrov_profile`, `vertex_transitive` |

A `reject` wrapper with `expect_error` (and required `expect_detail` when
`expect_error` is `CertificateInvalid`, plus optional `expect_counterexample`)
follows the v0.2 CLI contract: `verdict` and `tag` report the kernel's ruling on
the inner claim, and `matches_expected` is `true` iff it matches the expectation.
`space` accepts homogeneous shorthand (`axes`/`form`), an explicit `sites` array,
or a named preset object (`{"preset": "euclidean_2d" | "euclidean_3d" | "red_2d"
| "green_2d" | "hexagonal_2d" | "hyperbolic_3d" | "minkowski_1_1" | "minkowski_1_3",
"grain"?, "time_grain"?, "space_grain"?, "sites"? (1..=256), "stencil"? ("axial"
| "hexagonal" | vectors), "tag"?, "overrides"?}`) that deterministically lowers
to an explicit `Space`. v0.3 claims run under v0.2's strict RFC 8259 JSON parser,
`no_floats` check, closed `expect` objects, and strict `0`/`1` bit matrices.
Unknown fields and malformed rationals are `format_error`. Form matrix entries
(`form.M`) are grained integers.

Constrained-domain `method: "sos"` claims accept an optional `assumptions_nonneg`
list of expressions (default empty); every constraint `g_j` used in
`certificate.constraints` must come from `assumptions_nonneg`, and denominators
of `target`, `multiplier`, `multiplier_sos`, `squares`, and `constraints` must
derive from `nonzero`.

## 8. Explicitly Deferred to v0.4

The following items are consciously deferred to `v0.4` rather than partially
implemented in `v0.3.1`:

1. **External `estreg` registry file (v0.2 Addendum A3 / A4.7):** `library::estreg`
   remains a static built-in table in `v0.3.1` (with `Bound::Estimator` sealed via
   `EstimatorBound` and `RegCert` cryptographically/structurally bound to
   `(name, params, n, value, h2)` so bounds cannot be forged or transplanted).
2. **Unifying `library::chromo` onto `Form`/`QtyRat`:** `chromo.rs` retains its
   standalone `Rat`-based rational geometry helpers for v0.1/v0.2 compatibility in
   `v0.3.1` (hardened with exact dimension checks and square symmetric matrix
   validation on `Form::Matrix`).
3. **Single unified `algebra`/`causal` claim validator:** `v0.3.2` keeps the two
   runners with scoped method-aware semantic routing, per-child `method: "all"`
   dispatch, unambiguous claim envelopes, and strict fail-closed guards in
   `causal.rs`; consolidating them into one validator (alongside migrating
   historic v0.1/v0.1.1 fixtures) is scheduled for `v0.4`.
4. **Dimensionless scalar scaling on `Z::mul`:** `v0.3.2` keeps the current rule
   that `Z::mul` clears `Kind` to `None`; preserving `Kind` under dimensionless
   `Grain::one()`, `Kind::None` scaling is scheduled for review in `v0.4`.
