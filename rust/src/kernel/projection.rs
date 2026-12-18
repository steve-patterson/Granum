//! Sub-arithmetical plurality and explicit finite projections `π : Fin[n] -> Fin[k]`.
//!
//! Distinct labeled states (`1a`, `1b`) cannot be combined directly (`UndeclaredAbstraction`).
//! Counting and ledgers (`MSet`) are earned strictly by applying a sealed [`Projection`],
//! either **recoverably** (retaining exact fibers `π⁻¹(c)`) or **explicitly lossy**
//! (recording what distinction was dropped).

use std::collections::BTreeSet;

use super::error::{err, ErrorCode, KResult};
use super::finset::index_err;
use super::multiset::MSet;

/// A finite plurality of `n` distinct, individually labeled states.
/// Combining distinct elements without a [`Projection`] fails closed with `UndeclaredAbstraction`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Plurality {
    labels: Vec<String>,
}

impl Plurality {
    /// Construct a finite plurality of distinct labeled states.
    /// Rejects empty/whitespace labels and duplicate labels (`NotCanonical`).
    pub fn new(labels: Vec<String>) -> KResult<Plurality> {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for (i, label) in labels.iter().enumerate() {
            if label.trim().is_empty() {
                return err(ErrorCode::NotCanonical, format!("plurality label[{i}] must be non-empty"));
            }
            if !seen.insert(label.as_str()) {
                return err(ErrorCode::NotCanonical, format!("duplicate plurality label '{label}'"));
            }
        }
        Ok(Plurality { labels })
    }

    /// Construct a plurality of `n` canonically labeled states (`"s0"`, `"s1"`, ...).
    pub fn canonical(n: usize) -> Plurality {
        let labels = (0..n).map(|i| format!("s{i}")).collect();
        Plurality { labels }
    }

    /// Number of distinct states (`Fin[n]`).
    pub fn len(&self) -> usize {
        self.labels.len()
    }

    /// Is the plurality empty?
    pub fn is_empty(&self) -> bool {
        self.labels.is_empty()
    }

    /// State labels.
    pub fn labels(&self) -> &[String] {
        &self.labels
    }

    /// Attempting to directly combine/sum distinct states `i` and `j` without a projection
    /// always fails closed with `UndeclaredAbstraction` (`1a + 1b = 1a + 1b`).
    pub fn combine_without_projection(&self, i: usize, j: usize) -> KResult<()> {
        if i >= self.labels.len() {
            return index_err(i, self.labels.len());
        }
        if j >= self.labels.len() {
            return index_err(j, self.labels.len());
        }
        err(
            ErrorCode::UndeclaredAbstraction,
            format!(
                "cannot combine distinct states '{}' and '{}' without an explicit Projection",
                self.labels.get(i).map_or("", String::as_str),
                self.labels.get(j).map_or("", String::as_str)
            ),
        )
    }
}

/// A total finite map `π : Fin[n] -> Fin[k]` (`k >= 1`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Projection {
    domain: usize,
    codomain: usize,
    map: Vec<usize>,
}

impl Projection {
    /// Construct and verify a total map `Fin[n] -> Fin[k]`.
    pub fn new(codomain: usize, map: Vec<usize>) -> KResult<Projection> {
        if codomain == 0 {
            return err(ErrorCode::WidthMismatch, "projection codomain must be >= 1");
        }
        for (i, &target) in map.iter().enumerate() {
            if target >= codomain {
                return err(
                    ErrorCode::WidthMismatch,
                    format!("projection target map[{i}] = {target} outside Fin[{codomain}]"),
                );
            }
        }
        let domain = map.len();
        Ok(Projection { domain, codomain, map })
    }

    /// The maximal forgetful projection `count : Fin[n] -> Fin[1]` (retaining only plurality).
    pub fn count(n: usize) -> KResult<Projection> {
        Projection::new(1, vec![0; n])
    }

    /// Domain size `n`.
    pub fn domain(&self) -> usize {
        self.domain
    }

    /// Codomain size `k`.
    pub fn codomain(&self) -> usize {
        self.codomain
    }

    /// Raw target table `map[x] = π(x)`.
    pub fn map(&self) -> &[usize] {
        &self.map
    }

    /// Apply `π(x)`.
    pub fn apply(&self, x: usize) -> KResult<usize> {
        match self.map.get(x) {
            Some(&y) => Ok(y),
            None => index_err(x, self.domain),
        }
    }

    /// Exact fiber `π⁻¹(c)` in ascending order.
    pub fn fiber(&self, c: usize) -> KResult<Vec<usize>> {
        if c >= self.codomain {
            return index_err(c, self.codomain);
        }
        let mut out = Vec::new();
        for (i, &y) in self.map.iter().enumerate() {
            if y == c {
                out.push(i);
            }
        }
        Ok(out)
    }

    /// All fibers `[π⁻¹(0), ..., π⁻¹(k-1)]`.
    pub fn fibers(&self) -> Vec<Vec<usize>> {
        let mut out: Vec<Vec<usize>> = vec![Vec::new(); self.codomain];
        for (i, &y) in self.map.iter().enumerate() {
            if let Some(f) = out.get_mut(y) {
                f.push(i);
            }
        }
        out
    }

    /// True iff `π` is injective (no two distinct elements map to the same class).
    pub fn is_injective(&self) -> bool {
        let mut seen = vec![false; self.codomain];
        for &y in &self.map {
            match seen.get_mut(y) {
                Some(s) if *s => return false,
                Some(s) => *s = true,
                None => return false,
            }
        }
        true
    }

    /// True iff every class `c ∈ Fin[k]` has a nonempty fiber.
    pub fn is_surjective(&self) -> bool {
        let mut seen = vec![false; self.codomain];
        for &y in &self.map {
            if let Some(s) = seen.get_mut(y) {
                *s = true;
            }
        }
        seen.into_iter().all(|b| b)
    }

    /// Apply `π` to a [`Plurality`], grouping its distinct labels into macro-class fibers.
    /// Fails with `WidthMismatch` if `plurality.len() != self.domain()`.
    pub fn apply_to<'a>(&self, plurality: &'a Plurality) -> KResult<Vec<Vec<&'a str>>> {
        if plurality.len() != self.domain {
            return err(
                ErrorCode::WidthMismatch,
                format!("projection domain {} != plurality size {}", self.domain, plurality.len()),
            );
        }
        let mut classes: Vec<Vec<&'a str>> = vec![Vec::new(); self.codomain];
        for (label, &c) in plurality.labels().iter().zip(&self.map) {
            if let Some(bucket) = classes.get_mut(c) {
                bucket.push(label.as_str());
            }
        }
        Ok(classes)
    }

    /// Recoverable classification: produces class counts (`MSet[k, w]`) while retaining
    /// the exact fibers `π⁻¹(c)` so discarded distinctions stay recoverable.
    pub fn classify_recoverable(&self, mult_width: u32) -> KResult<RecoverableLedger> {
        let fibers = self.fibers();
        let counts: Vec<u128> = fibers.iter().map(|f| f.len() as u128).collect();
        let mset = MSet::from_counts(counts, mult_width)?;
        Ok(RecoverableLedger { projection: self.clone(), counts: mset, fibers })
    }

    /// Explicitly lossy classification: drops fibers and records what distinction was discarded.
    pub fn classify_lossy(
        &self,
        mult_width: u32,
        dropped: impl Into<String>,
    ) -> KResult<LossyLedger> {
        let dropped = dropped.into();
        if dropped.trim().is_empty() {
            return err(
                ErrorCode::UndeclaredAbstraction,
                "lossy projection must record a non-empty 'dropped' description",
            );
        }
        let mut counts = vec![0u128; self.codomain];
        for &y in &self.map {
            let slot = counts.get_mut(y).ok_or_else(|| super::error::overflow("projection class"))?;
            *slot = slot
                .checked_add(1)
                .ok_or_else(|| super::error::overflow("projection count"))?;
        }
        let mset = MSet::from_counts(counts, mult_width)?;
        Ok(LossyLedger { domain: self.domain, codomain: self.codomain, counts: mset, dropped })
    }
}

/// A recoverable abstraction ledger: retains both the class multiset and exact fibers `π⁻¹(c)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoverableLedger {
    projection: Projection,
    counts: MSet,
    fibers: Vec<Vec<usize>>,
}

impl RecoverableLedger {
    /// The projection `π`.
    pub fn projection(&self) -> &Projection {
        &self.projection
    }
    /// Class counts as `MSet[k, w]`.
    pub fn counts(&self) -> &MSet {
        &self.counts
    }
    /// Exact fibers `[π⁻¹(0), ..., π⁻¹(k-1)]`.
    pub fn fibers(&self) -> &[Vec<usize>] {
        &self.fibers
    }
}

/// An explicitly lossy abstraction ledger: fibers and the fine map `π` are dropped,
/// retaining only domain/codomain sizes, class counts, and the explicit `dropped` record.
///
/// ```compile_fail
/// use granum_kernel::Projection;
/// let p = Projection::new(2, vec![0, 0, 1, 1]).unwrap();
/// let ledger = p.classify_lossy(8, "low bit").unwrap();
/// let _ = ledger.projection(); // error: no method `projection` on `LossyLedger`
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LossyLedger {
    domain: usize,
    codomain: usize,
    counts: MSet,
    dropped: String,
}

impl LossyLedger {
    /// Fine domain size `n`.
    pub fn domain(&self) -> usize {
        self.domain
    }
    /// Coarse codomain size `k`.
    pub fn codomain(&self) -> usize {
        self.codomain
    }
    /// Class counts as `MSet[k, w]`.
    pub fn counts(&self) -> &MSet {
        &self.counts
    }
    /// Explicit record of what information was discarded.
    pub fn dropped(&self) -> &str {
        &self.dropped
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn plurality_and_projections() {
        let p = Plurality::new(vec!["apple_a".into(), "apple_b".into(), "orange_c".into()]).unwrap();
        assert_eq!(p.combine_without_projection(0, 1).unwrap_err().code, ErrorCode::UndeclaredAbstraction);

        // Classify into {apple: 0, orange: 1} recoverably.
        let pi = Projection::new(2, vec![0, 0, 1]).unwrap();
        assert!(!pi.is_injective());
        assert!(pi.is_surjective());
        let rec = pi.classify_recoverable(8).unwrap();
        assert_eq!(rec.counts().counts(), &[2, 1]);
        assert_eq!(rec.fibers(), &[vec![0, 1], vec![2]]);

        // Lossy projection requires a non-empty 'dropped' description.
        assert_eq!(pi.classify_lossy(8, "  ").unwrap_err().code, ErrorCode::UndeclaredAbstraction);
        let lossy = pi.classify_lossy(8, "individual apple identity").unwrap();
        assert_eq!(lossy.counts().counts(), &[2, 1]);
        assert_eq!(lossy.dropped(), "individual apple identity");

        // Maximal forgetful map: pure cardinality ("three-ness").
        let cnt = Projection::count(3).unwrap().classify_lossy(8, "all attributes except distinctness").unwrap();
        assert_eq!(cnt.counts().counts(), &[3]);
    }
}
