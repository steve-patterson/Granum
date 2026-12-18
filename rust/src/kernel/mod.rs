//! The trusted kernel (`docs/SPEC.md` §2): bounded scalars with width, grain
//! and kind; finite sets and multisets; certified relations and orders; prime
//! fields; kinded measures; processes; estimates.

pub mod bigint;
pub mod error;
pub mod estimate;
pub mod finset;
pub mod fp;
pub mod grain;
pub mod measure;
pub mod multiset;
pub mod order;
pub mod process;
pub mod projection;
pub mod relation;
pub mod scalar;
