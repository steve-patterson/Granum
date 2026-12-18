//! The library layer: exact algorithms built *on* the kernel, not part of the
//! trusted kernel. Per the room decision, rationals (`Fr[w]`) live here.

pub mod chromo;
pub mod estcmp;
pub mod estreg;
pub mod field;
pub mod growth;
pub mod mpoly;
pub mod orders;
pub mod poly;
pub mod primes;
pub mod rat;
pub mod zmod;

pub mod abstraction;
pub mod preservation;
pub mod symmetry;
