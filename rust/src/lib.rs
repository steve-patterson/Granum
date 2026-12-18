//! # granum_kernel — finite, exact kernel for Granum (explicit-grain mathematics) (v0.3.1)
//!
//! Reference implementation of the runtime checks of `KERNEL_SPEC_v0.3.md`.
//!
//! * No floating point anywhere (lints + a source-scan test), no reals, no
//!   infinite objects.
//! * Every value has a declared **width**, **grain** and **kind**; result widths
//!   follow the spec's conservative syntactic rules (`+`: `max+1`, `×`: `w1+w2`),
//!   so arithmetic is exact by construction. Narrowing is explicit and yields
//!   `Overflow`. Nothing wraps.
//! * Division only accepts a [`NonZero`] divisor.
//! * Every public function is total: failures are [`KernelError`]s carrying the
//!   spec's [`ErrorCode`]s, never panics.
//!
//! Layout: [`kernel`] (trusted: scalars, grains, sets, multisets, relations,
//! certified orders, `F[p]`, kinded measures, processes, estimates) and
//! [`library`] (built on the kernel: rationals, chromogeometry, polynumbers).
//! Rules Rust cannot enforce statically are logged in `NOT_ENFORCED.md`.
#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]
#![deny(missing_docs)]

pub mod checker;
pub mod format;
pub mod kernel;
pub mod library;

pub use format::FormatError;
pub use kernel::bigint::BigInt;
pub use kernel::error::{CertDetail, ErrorCode, EstDetail, KResult, KernelError};
pub use kernel::estimate::{Bound, Est, EstCmp, EstimatorBound, RegCert, Tri};
pub use kernel::finset::{Elem, Fin, Set};
pub use kernel::fp::{Field, Fp};
pub use kernel::grain::{FormId, Grain, Kind, SiteId};
pub use kernel::measure::{Form, Pt};
pub use kernel::projection::{LossyLedger, Plurality, Projection, RecoverableLedger};
pub use library::abstraction::{
    alexandrov_profile, decimate, order_volume_count, verify_vertex_transitive, CoarsenCert,
    CoarsenMode, CongruenceCert, FiniteMachine, NondetQuotient,
};
pub use library::chromo::Colour;
pub use library::symmetry::{
    presets, GrainMatrix, QtyRat, SiteSpec, Space, SymCert, SymKind, TransportCert, TransportEdge,
};
pub use kernel::multiset::MSet;
pub use kernel::order::{conv_pair, AnyOrder, Order, Order2D, Perm, StrictOrder};
pub use kernel::process::{run, Emit, Process, Trace};
pub use kernel::relation::Rel;
pub use kernel::scalar::{NonZero, Tern, N, Z};
pub use library::field::ExactField;
pub use library::rat::Rat;

#[cfg(test)]
mod source_scan {
    //! No float type or float literal suffix may appear in the library sources
    //! (lints cover arithmetic; this covers everything else).
    const SOURCES: &[(&str, &str)] = &[
        ("lib.rs", include_str!("lib.rs")),
        ("kernel/mod.rs", include_str!("kernel/mod.rs")),
        ("kernel/bigint.rs", include_str!("kernel/bigint.rs")),
        ("kernel/error.rs", include_str!("kernel/error.rs")),
        ("kernel/estimate.rs", include_str!("kernel/estimate.rs")),
        ("kernel/finset.rs", include_str!("kernel/finset.rs")),
        ("kernel/fp.rs", include_str!("kernel/fp.rs")),
        ("kernel/grain.rs", include_str!("kernel/grain.rs")),
        ("kernel/measure.rs", include_str!("kernel/measure.rs")),
        ("kernel/multiset.rs", include_str!("kernel/multiset.rs")),
        ("kernel/order.rs", include_str!("kernel/order.rs")),
        ("kernel/process.rs", include_str!("kernel/process.rs")),
        ("kernel/projection.rs", include_str!("kernel/projection.rs")),
        ("kernel/relation.rs", include_str!("kernel/relation.rs")),
        ("kernel/scalar.rs", include_str!("kernel/scalar.rs")),
        ("library/mod.rs", include_str!("library/mod.rs")),
        ("library/abstraction.rs", include_str!("library/abstraction.rs")),
        ("library/symmetry.rs", include_str!("library/symmetry.rs")),
        ("library/chromo.rs", include_str!("library/chromo.rs")),
        ("library/estcmp.rs", include_str!("library/estcmp.rs")),
        ("library/estreg.rs", include_str!("library/estreg.rs")),
        ("library/field.rs", include_str!("library/field.rs")),
        ("library/mpoly.rs", include_str!("library/mpoly.rs")),
        ("library/growth.rs", include_str!("library/growth.rs")),
        ("library/zmod.rs", include_str!("library/zmod.rs")),
        ("library/orders.rs", include_str!("library/orders.rs")),
        ("library/poly.rs", include_str!("library/poly.rs")),
        ("library/primes.rs", include_str!("library/primes.rs")),
        ("library/rat.rs", include_str!("library/rat.rs")),
        ("format.rs", include_str!("format.rs")),
        ("checker/mod.rs", include_str!("checker/mod.rs")),
        ("checker/common.rs", include_str!("checker/common.rs")),
        ("checker/algebra.rs", include_str!("checker/algebra.rs")),
        ("checker/causal.rs", include_str!("checker/causal.rs")),
        ("checker/v03.rs", include_str!("checker/v03.rs")),
    ];

    #[test]
    fn no_float_tokens_in_sources() {
        // Built at runtime so this file does not contain the tokens itself.
        let banned = [["f", "32"].concat(), ["f", "64"].concat()];
        for (name, src) in SOURCES {
            for tok in src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                for b in &banned {
                    let literal_suffix = tok.ends_with(b.as_str()) && tok.starts_with(|c: char| c.is_ascii_digit());
                    assert!(!(tok == b.as_str() || literal_suffix), "float token `{tok}` found in {name}");
                }
            }
        }
    }

    #[test]
    fn source_list_is_complete() {
        // Guard against adding a module without scanning it.
        let n = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/src/kernel")).map(|d| d.count()).unwrap_or(0)
            .saturating_add(std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/src/library")).map(|d| d.count()).unwrap_or(0))
            .saturating_add(std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/src/checker")).map(|d| d.count()).unwrap_or(0));
        assert_eq!(n.saturating_add(2), SOURCES.len());
    }
}
