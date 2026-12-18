# Granum (`granum_kernel`)

`granum_kernel` is a finite, exact kernel for Granum (explicit-grain mathematics), written in Rust (v0.3.2). It implements `KERNEL_SPEC_v0.1.1.md`, the v0.2 addendum, and `docs/KERNEL_SPEC_v0.3.md`.

- There are no floats, reals or infinite objects. The crate uses `#![forbid(unsafe_code)]` and strict clippy.
- Every value has a width, a grain and a kind. Widths follow the spec's conservative rules, and narrowing is explicit. Overflow is an error and never wraps.
- Functions are total. They fail with a `KernelError` carrying one of the 25 `ErrorCode`s; `CertificateInvalid` also carries one of 21 detail tags. Suite-format problems are reported separately as a `FormatError`.

Layout:
- `src/kernel/` (trusted): bigint (1024-bit finite exact integer), scalar, grain (incl. `SiteId`, `FormId`), finset, multiset, relation, order (Perm, Order, StrictOrder, Order2D, conv_pair), fp, measure (site-anchored `Pt`, grain-typed `Form`), projection (`Plurality`, `Projection`, ledgers), process, estimate, error.
- `src/library/`: rat, zmod (Z/n with inverse witnesses), chromo, poly, mpoly (identity / sos / grid checkers and nonzero derivations), primes, orders, estreg, estcmp, growth (sequential growth of causal sets), symmetry (`SymCert`, `TransportCert`, `QtyRat`, toggleable space/form/stencil presets), abstraction (congruence, nondeterministic quotients, order coarsening, decimation, Alexandrov profiles, vertex transitivity).
- `src/format.rs`: `FormatError`.
- `src/checker/`: unified JSON claim checker (`algebra`, `causal`, `common`, `v03` for `symmetry` / `transport` / `abstraction` claims, and semantic router) shared by `granum_check` and the conformance test harnesses (`tests/suite.rs`, `tests/causal.rs`).
- `schema_v0.1.1.json`: the v0.1.1 closed objects, as a JSON Schema (hand-written).

```sh
cargo test --release
cargo clippy --all-targets -- -D warnings
```

Environment variables: `GRANUM_SPEC=0.1` switches to v0.1 rules; `GRANUM_SPEC=0.2` adds the v0.2-only format rules (see `docs/NOT_ENFORCED.md`). `WILDBERGER_SUITE` and `CAUSAL_SUITE` override the suite paths.

`docs/NOT_ENFORCED.md` lists the rules Rust cannot enforce statically and how this crate handles each one.

## granum_check (one claim, one line of JSON)

`cargo build --release` also builds `target/release/granum_check`. It judges a single suite entry, read from stdin or from `argv[1]`, with v0.2 semantics (v0.3 methods are routed to the v0.3 checker under the same v0.2 `no_floats` and `reject` CLI contract), using the harness's own code path. It prints one line: `{"verdict":"pass|reject|undetermined|skip|format_error|internal_error","tag":…,"path":…,"reason":…,"matches_expected":…,"kernel":"granum v0.3.2"}`. Exit codes: 0 judged, 2 format error, 3 skip, 4 internal error. See `docs/USAGE_granum_check.md` for the full format and examples.
