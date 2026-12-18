# Granum (`granum_kernel`)

`granum_kernel` is a finite, exact verification kernel and library for Granum (explicit-grain mathematics and conclusion preservation under simplification), written in Rust (`v0.5.1`, provisional pre-1.0 public API). See [`../docs/SPEC.md`](../docs/SPEC.md) for the full specification.

- There are no floats, reals, irrational square roots, or completed infinite objects. The crate uses `#![forbid(unsafe_code)]`, zero external crate dependencies, strict Clippy lints, and `RUSTDOCFLAGS="-D warnings"`.
- Every dimensional value carries a site, kind, grain, and width. Signed `Z[w]` uses symmetric bounds `|v| <= 2^(w-1) - 1`, narrowing is explicit, and overflow is an error that never wraps or coerces to `false`.
- Built-in kernel and library operations fail cleanly within declared work and host-resource budgets with a `KernelError` carrying one of 25 `ErrorCode`s (`CertificateInvalid` always carries one of 21 detail tags). Termination of caller-provided `Process::step` closures is a caller obligation (`../docs/NOT_ENFORCED.md`). Malformed JSON inputs return a distinct `FormatError`.

## Layout

- `src/kernel/` (trusted): `bigint` (1024-bit finite exact integer), `scalar`, `grain` (incl. `SiteId`, `FormId`, `parse`/`to_ascii`), `finset`, `multiset`, `relation`, `order` (`Perm`, `Order`, `StrictOrder`, `Order2D`, `conv_pair`), `fp` (deterministic 7-base `u64` Miller–Rabin), `measure` (site-anchored `Pt`, grain-typed `Form`), `projection` (`Plurality`, `Projection`, `RecoverableLedger`, `LossyLedger`), `process`, `estimate`, `error`.
- `src/library/`: `preservation` (`determines`, `endpoints`, `commutes`, `direct_support`, `truncate`, `rescale` with unified budgets), `symmetry` (`SymCert`, `TransportCert`, `QtyRat`, composable space/form/stencil presets), `abstraction` (`FiniteMachine`, `CongruenceCert`, `NondetQuotient`, `CoarsenCert`, `decimate`, `alexandrov_profile`, `verify_vertex_transitive`), plus exact math modules (`rat`, `zmod`, `field`, `chromo`, `poly`, `mpoly`, `primes`, `orders`, `estreg`, `estcmp`, `growth`).
- `src/format.rs`: `FormatError`.
- `src/checker/`: single strict RFC 8259 JSON parser (`json.rs`), preservation decoder (`preservation.rs`), geometry/abstraction decoder (`geometry.rs`), discrete `estimate`/`order`/`chromo` decoder (`discrete.rs`), and single-version `{id, spec: "0.5", check}` dispatcher (`mod.rs`).
- `src/bin/granum_check.rs`: single-claim CLI verifier (16 MiB input cap, full panic boundary).
- `tests/`: contract vector, property & Rule 150 tests (`preservation.rs`), symmetry/abstraction & preset tests (`symmetry_abstraction.rs`), `estimate`/`order`/`chromo` tests (`discrete_chromo.rs`), and kernel/library hardening tests (`kernel_hardening.rs`).

## Test, Lint & Docs

```sh
cargo test --release
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
```

`../docs/NOT_ENFORCED.md` documents the compile-time vs. runtime enforcement boundary for every invariant.

## `granum_check` (One Claim, One Line of JSON)

`cargo build --release --bin granum_check` builds `target/release/granum_check`. It reads one `{id, spec: "0.5", check}` JSON claim from stdin or `argv[1]` and prints one line:

```json
{"id":...,"partial":false,"verdict":"pass|reject|undetermined|skip|format_error|internal_error","tag":...,"reason":...,"report":...,"kernel":"granum v0.5.1"}
```

Exit codes: `0` judged (`pass`/`reject`/`undetermined`), `2` `format_error`, `3` `skip`, `4` `internal_error`. See `../docs/USAGE_granum_check.md` for full details and worked examples.
