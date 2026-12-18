//! Sealed spatial symmetry, path-indexed transport, kinded rationals, and
//! library-level geometry presets (v0.3).
//!
//! No rotational isotropy or translational homogeneity is assumed by default:
//! spaces are `Fin[m]` site tables (`m = 1` is homogeneous), symmetries are
//! sealed finite certificates ([`SymCert`]), and cross-site transport is
//! path-indexed ([`TransportCert`]) so discrete holonomy stays explicit.

use std::collections::BTreeSet;

use crate::kernel::bigint::BigInt;
use crate::kernel::error::{cert_err, err, CertDetail, ErrorCode, KResult};
use crate::kernel::grain::{FormId, Grain, Kind, SiteId};
use crate::kernel::measure::Form;
use crate::kernel::scalar::{IsZero, NonZero, Z};

use super::rat::Rat;

/// Bounds-checked matrix/vector read (indices are shape-validated earlier).
fn g2(m: &[Vec<Rat>], i: usize, j: usize) -> Rat {
    m.get(i).and_then(|r| r.get(j)).copied().unwrap_or(Rat::ZERO)
}

/// Bounds-checked form entry as a rational.
fn f2(f: &Form, i: usize, j: usize) -> Rat {
    f.entries().get(i).and_then(|r| r.get(j)).map_or(Rat::ZERO, |z| Rat::from_int(z.value()))
}

/// A kinded, grain-typed, site-anchored rational (`src/library/` counterpart to `Z`).
/// Keeps bare [`Rat`] fast and `Copy` while enforcing `s_b + s_r -> KindMismatch`
/// and cross-site `UndeclaredSymmetry` at runtime.
///
/// No `PartialEq` is derived: equality is fallible via [`QtyRat::eq_value`]
/// (checking site -> kind -> grain), and construction is crate-internal so kinds
/// and site anchors are earned only through sealed operations:
///
/// ```compile_fail
/// use granum_kernel::library::symmetry::QtyRat;
/// use granum_kernel::{Grain, Kind, Rat};
/// let _ = QtyRat::new(Rat::ONE, Grain::ONE, Kind::Pure, None); // error: private
/// ```
///
/// ```compile_fail
/// use granum_kernel::library::symmetry::QtyRat;
/// fn eq_check(a: &QtyRat, b: &QtyRat) -> bool { a == b } // error: no PartialEq
/// ```
#[derive(Debug, Clone, Hash)]
pub struct QtyRat {
    val: Rat,
    grain: Grain,
    kind: Kind,
    site: Option<SiteId>,
}

impl QtyRat {
    /// Construct a `QtyRat` (crate-internal: external callers earn kinds/sites via sealed ops).
    pub(crate) fn new(val: Rat, grain: Grain, kind: Kind, site: Option<SiteId>) -> Self {
        QtyRat { val, grain, kind, site }
    }

    /// Underlying rational value.
    pub fn value(&self) -> Rat {
        self.val
    }
    /// Grain.
    pub fn grain(&self) -> &Grain {
        &self.grain
    }
    /// Measure kind.
    pub fn kind(&self) -> Kind {
        self.kind
    }
    /// Site anchor.
    pub fn site(&self) -> Option<SiteId> {
        self.site
    }

    fn same_type_family(&self, o: &QtyRat, op: &str) -> KResult<()> {
        if let (Some(s1), Some(s2)) = (self.site, o.site) {
            if s1 != s2 {
                return err(
                    ErrorCode::UndeclaredSymmetry,
                    format!("{op}: cross-site QtyRat {s1} vs {s2} requires TransportCert"),
                );
            }
        }
        if self.kind != o.kind {
            return err(ErrorCode::KindMismatch, format!("{op}: kind {:?} vs {:?}", self.kind, o.kind));
        }
        if self.grain != o.grain {
            return err(ErrorCode::GrainMismatch, format!("{op}: grain {} vs {}", self.grain, o.grain));
        }
        Ok(())
    }

    /// `a + b` (site -> kind -> grain checked).
    pub fn add(&self, o: &QtyRat) -> KResult<QtyRat> {
        self.same_type_family(o, "add")?;
        Ok(QtyRat {
            val: self.val.add(o.val)?,
            grain: self.grain.clone(),
            kind: self.kind,
            site: self.site.or(o.site),
        })
    }

    /// `a - b` (site -> kind -> grain checked).
    pub fn sub(&self, o: &QtyRat) -> KResult<QtyRat> {
        self.same_type_family(o, "sub")?;
        Ok(QtyRat {
            val: self.val.sub(o.val)?,
            grain: self.grain.clone(),
            kind: self.kind,
            site: self.site.or(o.site),
        })
    }

    /// `a * b`: drops `Kind` to `None`, preserves `site` (cross-site -> `UndeclaredSymmetry`).
    pub fn mul(&self, o: &QtyRat) -> KResult<QtyRat> {
        if let (Some(s1), Some(s2)) = (self.site, o.site) {
            if s1 != s2 {
                return err(
                    ErrorCode::UndeclaredSymmetry,
                    format!("mul: cross-site QtyRat {s1} vs {s2} requires TransportCert"),
                );
            }
        }
        Ok(QtyRat {
            val: self.val.mul(o.val)?,
            grain: self.grain.mul(&o.grain)?,
            kind: Kind::None,
            site: self.site.or(o.site),
        })
    }

    /// Exact equality (site -> kind -> grain checked).
    pub fn eq_value(&self, o: &QtyRat) -> KResult<bool> {
        self.same_type_family(o, "compare")?;
        Ok(self.val == o.val)
    }
}

/// A grain-typed rational matrix `M : col_grains -> row_grains`.
/// Every nonzero entry `(i, j)` must carry grain `row_grains[i] / col_grains[j]`;
/// numeric `0` adopts the required slot grain automatically.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GrainMatrix {
    row_grains: Vec<Grain>,
    col_grains: Vec<Grain>,
    entries: Vec<Vec<Rat>>,
}

impl GrainMatrix {
    /// Construct and verify a grain-typed rational matrix.
    /// `entries[i][j]` is `(val, Some(grain))` or `(Rat::ZERO, None)` (0 adopts slot grain).
    pub fn new(
        row_grains: Vec<Grain>,
        col_grains: Vec<Grain>,
        entries: Vec<Vec<(Rat, Option<Grain>)>>,
    ) -> KResult<GrainMatrix> {
        let r = row_grains.len();
        let c = col_grains.len();
        if r == 0 || c == 0 || entries.len() != r {
            return err(
                ErrorCode::WidthMismatch,
                format!("matrix shape mismatch: expected {r}x{c}, got {} rows", entries.len()),
            );
        }
        let mut vals = Vec::with_capacity(r);
        for (i, (row_in, row_g)) in entries.iter().zip(&row_grains).enumerate() {
            if row_in.len() != c {
                return err(
                    ErrorCode::WidthMismatch,
                    format!("matrix row {i} length {}, expected {c}", row_in.len()),
                );
            }
            let mut row = Vec::with_capacity(c);
            for (j, ((v, g_opt), col_g)) in row_in.iter().zip(&col_grains).enumerate() {
                let expected = row_g.div(col_g)?;
                if !v.is_zero() {
                    match g_opt {
                        Some(g) if g == &expected => {}
                        Some(g) => {
                            return err(
                                ErrorCode::GrainMismatch,
                                format!("matrix entry ({i},{j}) grain {g} != expected {expected}"),
                            );
                        }
                        None => {
                            if !expected.is_one() {
                                return err(
                                    ErrorCode::GrainMismatch,
                                    format!("matrix entry ({i},{j}) missing grain, expected {expected}"),
                                );
                            }
                        }
                    }
                }
                row.push(*v);
            }
            vals.push(row);
        }
        Ok(GrainMatrix { row_grains, col_grains, entries: vals })
    }

    /// Construct from raw exact rationals assuming they already satisfy the grain slots
    /// (crate-internal, used after verified matrix multiplication).
    fn from_verified(row_grains: Vec<Grain>, col_grains: Vec<Grain>, entries: Vec<Vec<Rat>>) -> Self {
        GrainMatrix { row_grains, col_grains, entries }
    }

    /// Row count.
    pub fn rows(&self) -> usize {
        self.row_grains.len()
    }
    /// Column count.
    pub fn cols(&self) -> usize {
        self.col_grains.len()
    }
    /// Target (row) axis grains.
    pub fn row_grains(&self) -> &[Grain] {
        &self.row_grains
    }
    /// Source (column) axis grains.
    pub fn col_grains(&self) -> &[Grain] {
        &self.col_grains
    }
    /// Exact rational entries.
    pub fn entries(&self) -> &[Vec<Rat>] {
        &self.entries
    }

    /// True iff square and equal to the identity matrix `I`.
    pub fn is_identity(&self) -> bool {
        if self.rows() != self.cols() || self.row_grains != self.col_grains {
            return false;
        }
        for i in 0..self.rows() {
            for j in 0..self.cols() {
                let want = if i == j { Rat::ONE } else { Rat::ZERO };
                if g2(&self.entries, i, j) != want {
                    return false;
                }
            }
        }
        true
    }

    /// True iff every entry has denominator `1`.
    pub fn is_integer_matrix(&self) -> bool {
        self.entries.iter().all(|row| row.iter().all(|e| e.den_big() == BigInt::ONE))
    }

    /// Least common multiple of all entry denominators (the minimum `regrain` factor
    /// needed to realize a rational symmetry on an integer lattice).
    pub fn lcm_denominator(&self) -> KResult<BigInt> {
        let mut acc = BigInt::ONE;
        for row in &self.entries {
            for e in row {
                let d = e.den_big();
                let g = BigInt::gcd(acc, d);
                let (q, _) = acc.div_rem(g)?;
                acc = q.checked_mul(d)?;
            }
        }
        Ok(acc)
    }

    /// Exact `O(n^3)` determinant via exact `Rat` Gaussian elimination.
    pub fn det(&self) -> KResult<Rat> {
        let n = self.rows();
        if n != self.cols() {
            return err(ErrorCode::WidthMismatch, "det requires a square matrix");
        }
        let mut a = self.entries.clone();
        let mut sign = Rat::ONE;
        let mut det = Rat::ONE;
        for col in 0..n {
            let mut pivot_row = None;
            for (r, row) in a.iter().enumerate().skip(col) {
                if !row.get(col).is_none_or(Rat::is_zero) {
                    pivot_row = Some(r);
                    break;
                }
            }
            let Some(p) = pivot_row else {
                return Ok(Rat::ZERO);
            };
            if p != col {
                a.swap(p, col);
                sign = sign.neg()?;
            }
            let piv = g2(&a, col, col);
            det = det.mul(piv)?;
            let Some(piv_nz) = NonZero::new(piv) else {
                return Ok(Rat::ZERO);
            };
            for r in col.saturating_add(1)..n {
                let lead = g2(&a, r, col);
                if lead.is_zero() {
                    continue;
                }
                let factor = lead.div(&piv_nz)?;
                for c in col..n {
                    let sub_term = factor.mul(g2(&a, col, c))?;
                    let cur = g2(&a, r, c);
                    if let Some(slot) = a.get_mut(r).and_then(|row| row.get_mut(c)) {
                        *slot = cur.sub(sub_term)?;
                    }
                }
            }
        }
        det.mul(sign)
    }

    /// Grain-checked matrix product `self * other`.
    pub fn mul(&self, other: &GrainMatrix) -> KResult<GrainMatrix> {
        if self.cols() != other.rows() {
            return err(
                ErrorCode::WidthMismatch,
                format!("matrix mul: {}x{} vs {}x{}", self.rows(), self.cols(), other.rows(), other.cols()),
            );
        }
        if self.col_grains != other.row_grains {
            return err(ErrorCode::GrainMismatch, "matrix mul: inner axis grains do not match");
        }
        let r = self.rows();
        let k = self.cols();
        let c = other.cols();
        let mut out = vec![vec![Rat::ZERO; c]; r];
        for (i, out_row) in out.iter_mut().enumerate() {
            for (j, slot) in out_row.iter_mut().enumerate() {
                let mut sum = Rat::ZERO;
                for m in 0..k {
                    let prod = g2(&self.entries, i, m).mul(g2(&other.entries, m, j))?;
                    sum = sum.add(prod)?;
                }
                *slot = sum;
            }
        }
        Ok(GrainMatrix::from_verified(self.row_grains.clone(), other.col_grains.clone(), out))
    }

    /// Apply `self` to a rational vector `v`.
    pub fn apply_vec_rat(&self, v: &[Rat]) -> KResult<Vec<Rat>> {
        if v.len() != self.cols() {
            return err(
                ErrorCode::WidthMismatch,
                format!("apply_vec_rat: expected len {}, got {}", self.cols(), v.len()),
            );
        }
        let mut out = Vec::with_capacity(self.rows());
        for row in &self.entries {
            let mut sum = Rat::ZERO;
            for (e, vj) in row.iter().zip(v) {
                sum = sum.add(e.mul(*vj)?)?;
            }
            out.push(sum);
        }
        Ok(out)
    }
}

/// Check `mat^T * to_form * mat == from_form` over exact rationals.
fn check_preserves_form(mat: &GrainMatrix, from_form: &Form, to_form: &Form, detail: CertDetail) -> KResult<()> {
    let n = from_form.dim();
    let m = to_form.dim();
    if mat.rows() != m || mat.cols() != n {
        return cert_err(detail, format!("matrix shape {}x{} does not match forms {n} -> {m}", mat.rows(), mat.cols()));
    }
    if mat.col_grains() != from_form.axis_grains() || mat.row_grains() != to_form.axis_grains() {
        return cert_err(detail, "matrix axis grains do not match source/target form");
    }
    if from_form.target_grain() != to_form.target_grain() {
        return cert_err(detail, "source and target forms have different target quadrance grains");
    }
    // Compute tmp = M_to * mat (m x n), then res = mat^T * tmp (n x n).
    let mut tmp = vec![vec![Rat::ZERO; n]; m];
    for i in 0..m {
        for j in 0..n {
            let mut s = Rat::ZERO;
            for k in 0..m {
                let mk = f2(to_form, i, k);
                s = s.add(mk.mul(g2(mat.entries(), k, j))?)?;
            }
            if let Some(slot) = tmp.get_mut(i).and_then(|row| row.get_mut(j)) {
                *slot = s;
            }
        }
    }
    for i in 0..n {
        for j in 0..n {
            let mut s = Rat::ZERO;
            for k in 0..m {
                s = s.add(g2(mat.entries(), k, i).mul(g2(&tmp, k, j))?)?;
            }
            let want = f2(from_form, i, j);
            if s != want {
                return cert_err(
                    detail,
                    format!("R^T M R != M at ({i},{j}): got {s}, expected {want}"),
                );
            }
        }
    }
    Ok(())
}

/// Check `mat(from_stencil) == to_stencil` as finite sets of rational vectors.
fn check_preserves_stencil(
    mat: &GrainMatrix,
    from_stencil: &[Vec<i128>],
    to_stencil: &[Vec<i128>],
) -> KResult<()> {
    let to_set: BTreeSet<Vec<(BigInt, BigInt)>> = to_stencil
        .iter()
        .map(|v| v.iter().map(|&x| (BigInt::from_i128(x), BigInt::ONE)).collect())
        .collect();
    let mut mapped: BTreeSet<Vec<(BigInt, BigInt)>> = BTreeSet::new();
    for s in from_stencil {
        let rv: Vec<Rat> = s.iter().map(|&x| Rat::from_int(x)).collect();
        let img = mat.apply_vec_rat(&rv)?;
        let key: Vec<(BigInt, BigInt)> = img.into_iter().map(|r| (r.num_big(), r.den_big())).collect();
        if !to_set.contains(&key) {
            return cert_err(CertDetail::SymStencil, "matrix maps a stencil step outside target stencil");
        }
        mapped.insert(key);
    }
    if mapped.len() != to_set.len() {
        return cert_err(CertDetail::SymStencil, "matrix does not map stencil bijectively onto target stencil");
    }
    Ok(())
}

/// Local geometry at one site of a [`Space`].
#[derive(Debug, Clone)]
pub struct SiteSpec {
    axis_grains: Vec<Grain>,
    form: Form,
    stencil: Option<Vec<Vec<i128>>>,
}

impl SiteSpec {
    /// Construct a site specification (validating stencil vector lengths against `form.dim()`).
    pub fn new(form: Form, stencil: Option<Vec<Vec<i128>>>) -> KResult<SiteSpec> {
        let dim = form.dim();
        if let Some(ref st) = stencil {
            if st.is_empty() {
                return err(ErrorCode::WidthMismatch, "stencil must be non-empty");
            }
            for (i, v) in st.iter().enumerate() {
                if v.len() != dim {
                    return err(
                        ErrorCode::WidthMismatch,
                        format!("stencil vector {i} has len {}, expected {dim}", v.len()),
                    );
                }
            }
        }
        let axis_grains = form.axis_grains().to_vec();
        Ok(SiteSpec { axis_grains, form, stencil })
    }

    /// Per-axis grains at this site.
    pub fn axis_grains(&self) -> &[Grain] {
        &self.axis_grains
    }
    /// Symmetric bilinear form at this site.
    pub fn form(&self) -> &Form {
        &self.form
    }
    /// Optional finite step stencil at this site.
    pub fn stencil(&self) -> Option<&[Vec<i128>]> {
        self.stencil.as_deref()
    }
}

/// A finite discrete space `Fin[m]` of sites.
/// Homogeneous space is simply the `m = 1` case (`SiteId::HOMOGENEOUS`).
#[derive(Debug, Clone)]
pub struct Space {
    sites: Vec<SiteSpec>,
}

impl Space {
    /// General `Fin[m]` site table (`m >= 1`).
    pub fn new(sites: Vec<SiteSpec>) -> KResult<Space> {
        if sites.is_empty() {
            return err(ErrorCode::WidthMismatch, "space must have at least 1 site");
        }
        Ok(Space { sites })
    }

    /// Homogeneous shorthand (`m = 1`, `SiteId::HOMOGENEOUS`).
    pub fn homogeneous(form: Form, stencil: Option<Vec<Vec<i128>>>) -> KResult<Space> {
        Ok(Space { sites: vec![SiteSpec::new(form, stencil)?] })
    }

    /// Replicate one [`SiteSpec`] identically across `num_sites` (`m >= 1`) sites.
    pub fn uniform(
        num_sites: usize,
        form: Form,
        stencil: Option<Vec<Vec<i128>>>,
    ) -> KResult<Space> {
        if num_sites == 0 {
            return err(ErrorCode::WidthMismatch, "space must have at least 1 site");
        }
        let spec = SiteSpec::new(form, stencil)?;
        Ok(Space { sites: vec![spec; num_sites] })
    }

    /// Replicate a homogeneous (1-site) space across `num_sites` identical sites.
    /// Fails with `WidthMismatch` if `num_sites == 0` or if this space already has
    /// multiple sites (to avoid silently discarding per-site heterogeneity).
    pub fn with_sites(self, num_sites: usize) -> KResult<Space> {
        if num_sites == 0 {
            return err(ErrorCode::WidthMismatch, "space must have at least 1 site");
        }
        if self.sites.len() != 1 {
            return err(
                ErrorCode::WidthMismatch,
                format!("with_sites requires a 1-site space, got {} sites", self.sites.len()),
            );
        }
        let Some(first) = self.sites.into_iter().next() else {
            return err(ErrorCode::WidthMismatch, "space must have at least 1 site");
        };
        Ok(Space { sites: vec![first; num_sites] })
    }

    /// Toggle or replace the stencil across every site (re-validating dimensions).
    pub fn with_stencil(self, stencil: Option<Vec<Vec<i128>>>) -> KResult<Space> {
        let mut sites = Vec::with_capacity(self.sites.len());
        for s in self.sites {
            sites.push(SiteSpec::new(s.form, stencil.clone())?);
        }
        Ok(Space { sites })
    }

    /// Override a single site with a custom [`SiteSpec`].
    pub fn with_site(mut self, site: SiteId, spec: SiteSpec) -> KResult<Space> {
        let slot = self
            .sites
            .get_mut(site.0)
            .ok_or_else(|| crate::kernel::error::KernelError::new(ErrorCode::WidthMismatch, format!("invalid site {site}")))?;
        *slot = spec;
        Ok(self)
    }

    /// Swap the bilinear form at a single site, preserving and re-validating its stencil.
    pub fn with_site_form(mut self, site: SiteId, form: Form) -> KResult<Space> {
        let existing_stencil = self.site(site)?.stencil.clone();
        let spec = SiteSpec::new(form, existing_stencil)?;
        let slot = self
            .sites
            .get_mut(site.0)
            .ok_or_else(|| crate::kernel::error::KernelError::new(ErrorCode::WidthMismatch, format!("invalid site {site}")))?;
        *slot = spec;
        Ok(self)
    }

    /// Toggle or replace the stencil at a single site (re-validating dimensions).
    pub fn with_site_stencil(mut self, site: SiteId, stencil: Option<Vec<Vec<i128>>>) -> KResult<Space> {
        let existing_form = self.site(site)?.form.clone();
        let spec = SiteSpec::new(existing_form, stencil)?;
        let slot = self
            .sites
            .get_mut(site.0)
            .ok_or_else(|| crate::kernel::error::KernelError::new(ErrorCode::WidthMismatch, format!("invalid site {site}")))?;
        *slot = spec;
        Ok(self)
    }

    /// Homogeneous 2D Euclidean (`blue`) space at axis grain `grain`.
    pub fn euclidean_2d(grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::blue(grain)?, None)
    }

    /// Homogeneous 3D Euclidean space (`diag(1, 1, 1)`) at axis grain `grain`.
    pub fn euclidean_3d(grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::euclidean(3, grain)?, None)
    }

    /// Homogeneous 2D relativistic (`red`, `diag(1, -1)`) space at axis grain `grain`.
    pub fn red_2d(grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::red(grain)?, None)
    }

    /// Homogeneous 2D null-basis (`green`, `[[0, 1], [1, 0]]`) space at axis grain `grain`.
    pub fn green_2d(grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::green(grain)?, None)
    }

    /// Homogeneous 2D hexagonal lattice (`[[2, 1], [1, 2]]`) space at axis grain `grain`.
    pub fn hexagonal_2d(grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::hexagonal(grain)?, None)
    }

    /// Homogeneous 3D hyperbolic (`diag(1, 1, -1)`) space at axis grain `grain`.
    pub fn hyperbolic_3d(grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::hyperbolic(grain)?, None)
    }

    /// Homogeneous 1+1D Minkowski spacetime (`diag(1@space^2/time^2, -1@1)`).
    pub fn minkowski_1_1(time_grain: Grain, space_grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::minkowski(1, time_grain, space_grain)?, None)
    }

    /// Homogeneous 1+3D Minkowski spacetime (`diag(1@space^2/time^2, -1@1, -1@1, -1@1)`).
    pub fn minkowski_1_3(time_grain: Grain, space_grain: Grain) -> KResult<Space> {
        Space::homogeneous(presets::minkowski(3, time_grain, space_grain)?, None)
    }

    /// Number of sites `m`.
    pub fn num_sites(&self) -> usize {
        self.sites.len()
    }

    /// True iff `m == 1` (homogeneous).
    pub fn is_homogeneous(&self) -> bool {
        self.sites.len() == 1
    }

    /// Look up site `s`.
    pub fn site(&self, s: SiteId) -> KResult<&SiteSpec> {
        self.sites
            .get(s.0)
            .ok_or_else(|| crate::kernel::error::KernelError::new(ErrorCode::WidthMismatch, format!("invalid site {s}")))
    }
}

/// Classification of a certified symmetry group: integer lattice vs. rational (with regrain factor).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymKind {
    /// Exact integer lattice symmetry (`GL_n(Z)`, `|det(R)| = 1`, no `regrain` needed).
    Lattice,
    /// Rational orthogonal symmetry (`GL_n(Q)`), carrying the LCM denominator `regrain_factor`
    /// needed to realize the generators on an integer lattice.
    Rational {
        /// LCM of all generator denominators.
        regrain_factor: BigInt,
    },
}

/// Sealed symmetry certificate at one site of a [`Space`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymCert {
    site: SiteId,
    form_id: FormId,
    kind: SymKind,
    generators: Vec<GrainMatrix>,
    group_order: Option<usize>,
}

const MAX_GROUP_CLOSURE: usize = 4096;

impl SymCert {
    /// Verify a finite set of symmetry generators at `site`.
    /// - `lattice_only = true`: requires integer entries and `|det(R)| = 1` (`SymForm`).
    /// - Checks `det(R) != 0`, `R^T M R == M` (`SymForm`), and `R(S) == S` if site has a stencil (`SymStencil`).
    /// - If `expect_group_order` is `Some(k)`, closes the subgroup generated by `generators`
    ///   (up to `MAX_GROUP_CLOSURE`) and checks that its order equals `k` (`SymForm`).
    pub fn verify(
        space: &Space,
        site: SiteId,
        lattice_only: bool,
        generators: Vec<GrainMatrix>,
        expect_group_order: Option<usize>,
    ) -> KResult<SymCert> {
        if generators.is_empty() {
            return cert_err(CertDetail::SymForm, "SymCert requires at least one generator");
        }
        let spec = space.site(site)?;
        let form = spec.form();
        let mut lcm_all = BigInt::ONE;

        for (idx, g) in generators.iter().enumerate() {
            if g.rows() != form.dim() || g.cols() != form.dim() {
                return cert_err(
                    CertDetail::SymForm,
                    format!(
                        "generator {idx} has shape {}x{}, expected {}x{}",
                        g.rows(),
                        g.cols(),
                        form.dim(),
                        form.dim()
                    ),
                );
            }
            let d = g.det()?;
            if d.is_zero() {
                return cert_err(CertDetail::SymForm, format!("generator {idx} is singular (det = 0)"));
            }
            if lattice_only {
                if !g.is_integer_matrix() {
                    return cert_err(CertDetail::SymForm, format!("lattice generator {idx} has non-integer entry"));
                }
                if d != Rat::ONE && d != Rat::from_int(-1) {
                    return cert_err(CertDetail::SymForm, format!("lattice generator {idx} has |det| != 1 ({d})"));
                }
            } else {
                let d_lcm = g.lcm_denominator()?;
                let gcd_v = BigInt::gcd(lcm_all, d_lcm);
                let (q, _) = lcm_all.div_rem(gcd_v)?;
                lcm_all = q.checked_mul(d_lcm)?;
            }
            check_preserves_form(g, form, form, CertDetail::SymForm)?;
            if let Some(st) = spec.stencil() {
                check_preserves_stencil(g, st, st)?;
            }
        }

        let group_order = if let Some(want_order) = expect_group_order {
            let n = form.dim();
            let mut id_entries = vec![vec![Rat::ZERO; n]; n];
            for (i, row) in id_entries.iter_mut().enumerate() {
                if let Some(d) = row.get_mut(i) {
                    *d = Rat::ONE;
                }
            }
            let id_mat = GrainMatrix::from_verified(
                form.axis_grains().to_vec(),
                form.axis_grains().to_vec(),
                id_entries,
            );
            let mut elements: Vec<GrainMatrix> = vec![id_mat];
            let mut cursor = 0usize;
            while cursor < elements.len() {
                let Some(cur) = elements.get(cursor).cloned() else { break };
                cursor = cursor.saturating_add(1);
                for gen in &generators {
                    let prod = cur.mul(gen)?;
                    if !elements.contains(&prod) {
                        if elements.len() >= MAX_GROUP_CLOSURE {
                            return cert_err(
                                CertDetail::SymForm,
                                format!("group closure exceeded cap {MAX_GROUP_CLOSURE} (expected {want_order})"),
                            );
                        }
                        elements.push(prod);
                    }
                }
            }
            if elements.len() != want_order {
                return cert_err(
                    CertDetail::SymForm,
                    format!("generated group order {}, expected {want_order}", elements.len()),
                );
            }
            Some(elements.len())
        } else {
            None
        };

        let kind = if lattice_only {
            SymKind::Lattice
        } else {
            SymKind::Rational { regrain_factor: lcm_all }
        };

        Ok(SymCert { site, form_id: form.id(), kind, generators, group_order })
    }

    /// Site this symmetry applies to.
    pub fn site(&self) -> SiteId {
        self.site
    }
    /// Form ID preserved by this symmetry.
    pub fn form_id(&self) -> FormId {
        self.form_id
    }
    /// Lattice vs. rational symmetry classification.
    pub fn kind(&self) -> &SymKind {
        &self.kind
    }
    /// Verified generators.
    pub fn generators(&self) -> &[GrainMatrix] {
        &self.generators
    }
    /// Verified finite group order, if checked.
    pub fn group_order(&self) -> Option<usize> {
        self.group_order
    }

    /// Apply a word `[g_0, g_1, ...]` of certified generators to a rational vector at `self.site`.
    pub fn apply_word_rat(&self, word: &[usize], v: &[Rat]) -> KResult<Vec<Rat>> {
        let mut cur = v.to_vec();
        for &idx in word {
            let g = self.generators.get(idx).ok_or_else(|| {
                crate::kernel::error::KernelError::new(
                    ErrorCode::WidthMismatch,
                    format!("generator index {idx} out of range {}", self.generators.len()),
                )
            })?;
            cur = g.apply_vec_rat(&cur)?;
        }
        Ok(cur)
    }
}

/// One step in a transport path `from -> to`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransportEdge {
    /// Source site.
    pub from: SiteId,
    /// Target site.
    pub to: SiteId,
    /// Grain-typed linear transport map `T : u(from) -> u(to)`.
    pub map: GrainMatrix,
}

/// Sealed path-indexed transport certificate `p_0 -> p_1 -> ... -> p_k`.
/// Never assumes flatness: closed loops expose exact discrete holonomy `T_k · ... · T_1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransportCert {
    path: Vec<SiteId>,
    edges: Vec<TransportEdge>,
    total_map: GrainMatrix,
    from_form: FormId,
    from_grain: Grain,
    to_form: FormId,
    to_grain: Grain,
}

impl TransportCert {
    /// Verify every edge `p_{r-1} -> p_r` along the path.
    pub fn verify(space: &Space, edges: Vec<TransportEdge>) -> KResult<TransportCert> {
        if edges.is_empty() {
            return cert_err(CertDetail::SymTransport, "TransportCert requires at least one edge");
        }
        let mut path = Vec::with_capacity(edges.len().saturating_add(1));
        let Some(first_edge) = edges.first() else {
            return cert_err(CertDetail::SymTransport, "TransportCert requires at least one edge");
        };
        path.push(first_edge.from);

        let mut total_map: Option<GrainMatrix> = None;
        for (idx, edge) in edges.iter().enumerate() {
            if idx > 0 && edges.get(idx.saturating_sub(1)).is_some_and(|prev| prev.to != edge.from) {
                return cert_err(
                    CertDetail::SymTransport,
                    format!("transport path discontinuity at edge {idx}"),
                );
            }
            let s_from = space.site(edge.from).map_err(|e| {
                crate::kernel::error::KernelError::new(ErrorCode::CertificateInvalid(CertDetail::SymTransport), e.detail)
            })?;
            let s_to = space.site(edge.to).map_err(|e| {
                crate::kernel::error::KernelError::new(ErrorCode::CertificateInvalid(CertDetail::SymTransport), e.detail)
            })?;
            if edge.map.rows() != s_to.form().dim()
                || edge.map.cols() != s_from.form().dim()
                || edge.map.rows() != edge.map.cols()
            {
                return cert_err(
                    CertDetail::SymTransport,
                    format!(
                        "transport edge {idx} shape {}x{} incompatible with square isometry {} -> {}",
                        edge.map.rows(),
                        edge.map.cols(),
                        s_from.form().dim(),
                        s_to.form().dim()
                    ),
                );
            }
            if edge.map.det()?.is_zero() {
                return cert_err(CertDetail::SymTransport, format!("transport edge {idx} is singular"));
            }
            check_preserves_form(&edge.map, s_from.form(), s_to.form(), CertDetail::SymTransport)?;
            if let (Some(st_from), Some(st_to)) = (s_from.stencil(), s_to.stencil()) {
                check_preserves_stencil(&edge.map, st_from, st_to)?;
            }
            total_map = Some(match total_map {
                None => edge.map.clone(),
                Some(acc) => edge.map.mul(&acc)?,
            });
            path.push(edge.to);
        }

        let from_site = first_edge.from;
        let to_site = edges.last().map_or(first_edge.to, |e| e.to);
        let from_spec = space.site(from_site)?;
        let from_form = from_spec.form().id();
        let from_grain = from_spec.form().target_grain().clone();
        let to_spec = space.site(to_site)?;
        let to_form = to_spec.form().id();
        let to_grain = to_spec.form().target_grain().clone();
        let total_map = total_map.ok_or_else(|| {
            crate::kernel::error::KernelError::new(ErrorCode::CertificateInvalid(CertDetail::SymTransport), "empty path")
        })?;

        Ok(TransportCert { path, edges, total_map, from_form, from_grain, to_form, to_grain })
    }

    /// Start site `p_0`.
    pub fn from(&self) -> SiteId {
        self.path.first().copied().unwrap_or(SiteId::HOMOGENEOUS)
    }
    /// End site `p_k`.
    pub fn to(&self) -> SiteId {
        self.path.last().copied().unwrap_or(SiteId::HOMOGENEOUS)
    }
    /// Explicit path `[p_0, p_1, ..., p_k]`.
    pub fn path(&self) -> &[SiteId] {
        &self.path
    }
    /// Edges along the path.
    pub fn edges(&self) -> &[TransportEdge] {
        &self.edges
    }
    /// Composed transport map `T_k · ... · T_1`.
    pub fn total_map(&self) -> &GrainMatrix {
        &self.total_map
    }

    /// Transport a quadrance `Kind::Quad(from_form)` at `from()` to `Kind::Quad(to_form)` at `to()`.
    /// Checks global precedence: site (`UndeclaredSymmetry`) -> kind (`KindMismatch`) -> grain (`GrainMismatch`).
    pub fn transport_quad(&self, q: &Z) -> KResult<Z> {
        if q.site() != Some(self.from()) {
            return err(
                ErrorCode::UndeclaredSymmetry,
                format!("transport_quad: expected site {}, got {:?}", self.from(), q.site()),
            );
        }
        if q.kind() != Kind::Quad(self.from_form) {
            return err(
                ErrorCode::KindMismatch,
                format!("transport_quad: expected Quad({}), got {:?}", self.from_form, q.kind()),
            );
        }
        if q.grain() != &self.from_grain {
            return err(
                ErrorCode::GrainMismatch,
                format!(
                    "transport_quad: expected quadrance grain {}, got {}",
                    self.from_grain,
                    q.grain()
                ),
            );
        }
        Ok(q.clone().retag_site_and_form(Some(self.to()), Kind::Quad(self.to_form), self.to_grain.clone()))
    }

    /// Exact discrete holonomy matrix for a closed loop (`from() == to()`, else `SymTransport`).
    pub fn holonomy(&self) -> KResult<&GrainMatrix> {
        if self.from() != self.to() {
            return cert_err(
                CertDetail::SymTransport,
                format!("holonomy requires a closed loop ({} != {})", self.from(), self.to()),
            );
        }
        Ok(&self.total_map)
    }

    /// True iff `from() == to()` and `holonomy() == I`.
    pub fn is_flat_loop(&self) -> KResult<bool> {
        Ok(self.holonomy()?.is_identity())
    }
}

/// Library-level geometry presets (zero implied rotational symmetry).
pub mod presets {
    use super::*;

    fn z1(v: i128) -> KResult<Z> {
        Z::lit(v)
    }

    /// Blue (Euclidean) preset `diag(1, 1)` at uniform grain `u`.
    pub fn blue(u: Grain) -> KResult<Form> {
        blue_tagged(u, None)
    }

    /// Blue preset with optional nominal tag.
    pub fn blue_tagged(u: Grain, tag: Option<String>) -> KResult<Form> {
        let u2 = u.mul(&u)?;
        Form::new(tag, vec![u.clone(), u], u2, vec![vec![z1(1)?, z1(0)?], vec![z1(0)?, z1(1)?]])
    }

    /// Red (relativistic) preset `diag(1, -1)` at uniform grain `u`.
    pub fn red(u: Grain) -> KResult<Form> {
        red_tagged(u, None)
    }

    /// Red preset with optional nominal tag.
    pub fn red_tagged(u: Grain, tag: Option<String>) -> KResult<Form> {
        let u2 = u.mul(&u)?;
        Form::new(tag, vec![u.clone(), u], u2, vec![vec![z1(1)?, z1(0)?], vec![z1(0)?, z1(-1)?]])
    }

    /// Green preset `[[0, 1], [1, 0]]` at uniform grain `u`.
    pub fn green(u: Grain) -> KResult<Form> {
        green_tagged(u, None)
    }

    /// Green preset with optional nominal tag.
    pub fn green_tagged(u: Grain, tag: Option<String>) -> KResult<Form> {
        let u2 = u.mul(&u)?;
        Form::new(tag, vec![u.clone(), u], u2, vec![vec![z1(0)?, z1(1)?], vec![z1(1)?, z1(0)?]])
    }

    /// Hyperbolic 3D preset `diag(1, 1, -1)` at uniform grain `u`.
    pub fn hyperbolic(u: Grain) -> KResult<Form> {
        hyperbolic_tagged(u, None)
    }

    /// Hyperbolic 3D preset with optional nominal tag.
    pub fn hyperbolic_tagged(u: Grain, tag: Option<String>) -> KResult<Form> {
        let u2 = u.mul(&u)?;
        Form::new(
            tag,
            vec![u.clone(), u.clone(), u],
            u2,
            vec![
                vec![z1(1)?, z1(0)?, z1(0)?],
                vec![z1(0)?, z1(1)?, z1(0)?],
                vec![z1(0)?, z1(0)?, z1(-1)?],
            ],
        )
    }

    /// Hexagonal lattice preset `[[2, 1], [1, 2]]` at uniform grain `u`.
    pub fn hexagonal(u: Grain) -> KResult<Form> {
        hexagonal_tagged(u, None)
    }

    /// Hexagonal lattice preset with optional nominal tag.
    pub fn hexagonal_tagged(u: Grain, tag: Option<String>) -> KResult<Form> {
        let u2 = u.mul(&u)?;
        Form::new(tag, vec![u.clone(), u], u2, vec![vec![z1(2)?, z1(1)?], vec![z1(1)?, z1(2)?]])
    }

    /// `dim`-dimensional Euclidean preset `diag(1, ..., 1)` at uniform grain `u` (`dim >= 1`).
    pub fn euclidean(dim: usize, u: Grain) -> KResult<Form> {
        euclidean_tagged(dim, u, None)
    }

    /// `dim`-dimensional Euclidean preset with optional nominal tag (`dim >= 1`).
    pub fn euclidean_tagged(dim: usize, u: Grain, tag: Option<String>) -> KResult<Form> {
        if dim == 0 {
            return err(ErrorCode::WidthMismatch, "euclidean preset dimension must be >= 1");
        }
        let u2 = u.mul(&u)?;
        let axes = vec![u; dim];
        let mut entries = Vec::with_capacity(dim);
        for i in 0..dim {
            let mut row = Vec::with_capacity(dim);
            for j in 0..dim {
                row.push(z1(if i == j { 1 } else { 0 })?);
            }
            entries.push(row);
        }
        Form::new(tag, axes, u2, entries)
    }

    /// `(1 + spatial_dim)`-dimensional Minkowski spacetime preset on axes
    /// `[time_grain, space_grain, ..., space_grain]` with target grain `space_grain^2`.
    /// Time entry `(0, 0)` carries grain `space_grain^2 / time_grain^2`; spatial entries are `-1@1`.
    pub fn minkowski(spatial_dim: usize, time_grain: Grain, space_grain: Grain) -> KResult<Form> {
        minkowski_tagged(spatial_dim, time_grain, space_grain, None)
    }

    /// Minkowski spacetime preset with optional nominal tag (`spatial_dim >= 1`).
    pub fn minkowski_tagged(
        spatial_dim: usize,
        time_grain: Grain,
        space_grain: Grain,
        tag: Option<String>,
    ) -> KResult<Form> {
        if spatial_dim == 0 {
            return err(ErrorCode::WidthMismatch, "minkowski preset spatial_dim must be >= 1");
        }
        let dim = spatial_dim
            .checked_add(1)
            .ok_or_else(|| crate::kernel::error::overflow("minkowski dimension"))?;
        let s2 = space_grain.mul(&space_grain)?;
        let t2 = time_grain.mul(&time_grain)?;
        let c2 = s2.div(&t2)?;
        let mut axes = Vec::with_capacity(dim);
        axes.push(time_grain);
        for _ in 0..spatial_dim {
            axes.push(space_grain.clone());
        }
        let mut entries = Vec::with_capacity(dim);
        for i in 0..dim {
            let mut row = Vec::with_capacity(dim);
            for j in 0..dim {
                if i == 0 && j == 0 {
                    row.push(Z::lit_in(1, c2.clone())?);
                } else if i == j {
                    row.push(z1(-1)?);
                } else {
                    row.push(z1(0)?);
                }
            }
            entries.push(row);
        }
        Form::new(tag, axes, s2, entries)
    }

    /// Standard `2 * dim` nearest-neighbor axial stencil (`±e_i`) for `dim >= 1`.
    pub fn axial_stencil(dim: usize) -> KResult<Vec<Vec<i128>>> {
        if dim == 0 {
            return err(ErrorCode::WidthMismatch, "axial stencil dimension must be >= 1");
        }
        let cap = dim
            .checked_mul(2)
            .ok_or_else(|| crate::kernel::error::overflow("axial stencil size"))?;
        let mut out = Vec::with_capacity(cap);
        for i in 0..dim {
            let mut pos = vec![0i128; dim];
            let mut neg = vec![0i128; dim];
            if let Some(slot) = pos.get_mut(i) {
                *slot = 1;
            }
            if let Some(slot) = neg.get_mut(i) {
                *slot = -1;
            }
            out.push(pos);
            out.push(neg);
        }
        Ok(out)
    }

    /// Standard 6-neighbor shortest-vector stencil for the 2D hexagonal lattice `[[2, 1], [1, 2]]`.
    pub fn hexagonal_stencil() -> Vec<Vec<i128>> {
        vec![
            vec![1, 0],
            vec![-1, 0],
            vec![0, 1],
            vec![0, -1],
            vec![1, -1],
            vec![-1, 1],
        ]
    }

    /// Verify the standard 2D `D4` (order 8) square-lattice symmetry (`rot90` + `refl`) at `site`.
    /// Runs full `SymCert::verify` against the site's actual form and stencil.
    pub fn d4_lattice_sym(space: &Space, site: SiteId) -> KResult<SymCert> {
        let axes = space.site(site)?.axis_grains().to_vec();
        if axes.len() != 2 {
            return cert_err(
                CertDetail::SymForm,
                format!("d4_lattice_sym requires a 2D site, got {}D", axes.len()),
            );
        }
        let g1 = Some(Grain::one());
        let rot90 = GrainMatrix::new(
            axes.clone(),
            axes.clone(),
            vec![
                vec![(Rat::ZERO, None), (Rat::from_int(-1), g1.clone())],
                vec![(Rat::ONE, g1.clone()), (Rat::ZERO, None)],
            ],
        )?;
        let refl = GrainMatrix::new(
            axes.clone(),
            axes,
            vec![
                vec![(Rat::ONE, g1.clone()), (Rat::ZERO, None)],
                vec![(Rat::ZERO, None), (Rat::from_int(-1), g1)],
            ],
        )?;
        SymCert::verify(space, site, true, vec![rot90, refl], Some(8))
    }

    /// Verify the standard 2D `D6` (order 12) hexagonal-lattice symmetry (`rot60` + `refl`) at `site`.
    /// Runs full `SymCert::verify` against the site's actual form and stencil.
    pub fn hex_lattice_sym(space: &Space, site: SiteId) -> KResult<SymCert> {
        let axes = space.site(site)?.axis_grains().to_vec();
        if axes.len() != 2 {
            return cert_err(
                CertDetail::SymForm,
                format!("hex_lattice_sym requires a 2D site, got {}D", axes.len()),
            );
        }
        let g1 = Some(Grain::one());
        let rot60 = GrainMatrix::new(
            axes.clone(),
            axes.clone(),
            vec![
                vec![(Rat::ZERO, None), (Rat::from_int(-1), g1.clone())],
                vec![(Rat::ONE, g1.clone()), (Rat::ONE, g1.clone())],
            ],
        )?;
        let refl = GrainMatrix::new(
            axes.clone(),
            axes,
            vec![
                vec![(Rat::ZERO, None), (Rat::ONE, g1.clone())],
                vec![(Rat::ONE, g1), (Rat::ZERO, None)],
            ],
        )?;
        SymCert::verify(space, site, true, vec![rot60, refl], Some(12))
    }

    /// Verify flat (identity) transport along a site path `[s0, s1, ..., sk]` (`path.len() >= 2`).
    /// Runs full `TransportCert::verify`, failing if any step crosses incompatible forms or stencils.
    pub fn flat_transport(space: &Space, path: &[SiteId]) -> KResult<TransportCert> {
        if path.len() < 2 {
            return cert_err(
                CertDetail::SymTransport,
                "flat_transport requires a path of at least 2 sites",
            );
        }
        let mut edges = Vec::with_capacity(path.len().saturating_sub(1));
        for pair in path.windows(2) {
            let (Some(&from), Some(&to)) = (pair.first(), pair.get(1)) else {
                return cert_err(CertDetail::SymTransport, "invalid transport path");
            };
            let from_axes = space.site(from)?.axis_grains().to_vec();
            let to_axes = space.site(to)?.axis_grains().to_vec();
            let dim = from_axes.len();
            if to_axes.len() != dim {
                return cert_err(
                    CertDetail::SymTransport,
                    format!("flat_transport dimension mismatch between {from} ({dim}D) and {to} ({}D)", to_axes.len()),
                );
            }
            let mut entries = Vec::with_capacity(dim);
            for i in 0..dim {
                let mut row = Vec::with_capacity(dim);
                for j in 0..dim {
                    if i == j {
                        row.push((Rat::ONE, Some(Grain::one())));
                    } else {
                        row.push((Rat::ZERO, None));
                    }
                }
                entries.push(row);
            }
            let map = GrainMatrix::new(to_axes, from_axes, entries)?;
            edges.push(TransportEdge { from, to, map });
        }
        TransportCert::verify(space, edges)
    }

    /// Dimensionless spread `1 - dot(u, v)^2 / (dot(u, u) * dot(v, v))` -> [`QtyRat`]
    /// tagged with `Kind::Spread(form.id())` and `site: Some(site)`.
    /// Raises `NullLine` if `dot(u, u) == 0` or `dot(v, v) == 0`.
    pub fn spread(form: &Form, site: SiteId, u: &[Z], v: &[Z]) -> KResult<QtyRat> {
        let qu = form.dot_vec(site, u, u)?;
        let qv = form.dot_vec(site, v, v)?;
        let duv = form.dot_vec(site, u, v)?;
        let denom_z = qu.value().checked_mul(qv.value());
        let denom = match denom_z {
            Some(0) => return err(ErrorCode::NullLine, "spread with null direction"),
            Some(d) => Rat::from_int(d),
            None => {
                let d = BigInt::from_i128(qu.value()).checked_mul(BigInt::from_i128(qv.value()))?;
                if d.is_zero() {
                    return err(ErrorCode::NullLine, "spread with null direction");
                }
                Rat::from_bigint(d)
            }
        };
        let num_bi = BigInt::from_i128(duv.value()).checked_mul(BigInt::from_i128(duv.value()))?;
        let Some(denom_nz) = NonZero::new(denom) else {
            return err(ErrorCode::NullLine, "spread with null direction");
        };
        let ratio = Rat::from_bigint(num_bi).div(&denom_nz)?;
        let val = Rat::ONE.sub(ratio)?;
        Ok(QtyRat::new(val, Grain::one(), Kind::Spread(form.id()), Some(site)))
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    fn px() -> Grain {
        Grain::unit("px").unwrap()
    }
    fn tick() -> Grain {
        Grain::unit("tick").unwrap()
    }

    #[test]
    fn d4_lattice_symmetry_and_rational_regrain() {
        let form = presets::blue(px()).unwrap();
        let stencil = vec![vec![1, 0], vec![-1, 0], vec![0, 1], vec![0, -1]];
        let space = Space::homogeneous(form, Some(stencil)).unwrap();
        let axes = vec![px(), px()];
        let g1 = Some(Grain::one());
        // 90-degree rotation + reflection generate D4 (order 8).
        let rot90 = GrainMatrix::new(
            axes.clone(),
            axes.clone(),
            vec![vec![(Rat::ZERO, None), (Rat::from_int(-1), g1.clone())], vec![(Rat::ONE, g1.clone()), (Rat::ZERO, None)]],
        )
        .unwrap();
        let refl = GrainMatrix::new(
            axes.clone(),
            axes.clone(),
            vec![vec![(Rat::ONE, g1.clone()), (Rat::ZERO, None)], vec![(Rat::ZERO, None), (Rat::from_int(-1), g1)]],
        )
        .unwrap();
        let cert = SymCert::verify(&space, SiteId::HOMOGENEOUS, true, vec![rot90, refl], Some(8)).unwrap();
        assert_eq!(cert.kind(), &SymKind::Lattice);
        assert_eq!(cert.group_order(), Some(8));

        // Rational Pythagorean rotation (3/5, 4/5) fails lattice_only and fails square stencil,
        // but succeeds as Rational symmetry on stencil-free homogeneous space with regrain_factor = 5.
        let space_no_st = Space::homogeneous(presets::blue(px()).unwrap(), None).unwrap();
        let r35 = Rat::ratio(3, 5).unwrap();
        let r45 = Rat::ratio(4, 5).unwrap();
        let pyth = GrainMatrix::new(
            axes.clone(),
            axes,
            vec![
                vec![(r35, Some(Grain::one())), (r45.neg().unwrap(), Some(Grain::one()))],
                vec![(r45, Some(Grain::one())), (r35, Some(Grain::one()))],
            ],
        )
        .unwrap();
        assert_eq!(
            SymCert::verify(&space, SiteId::HOMOGENEOUS, true, vec![pyth.clone()], None).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::SymForm)
        );
        let rcert = SymCert::verify(&space_no_st, SiteId::HOMOGENEOUS, false, vec![pyth], None).unwrap();
        assert_eq!(rcert.kind(), &SymKind::Rational { regrain_factor: BigInt::from_i128(5) });
    }

    #[test]
    fn mixed_grain_lorentz_boost_and_nontrivial_holonomy() {
        // 1+1D spacetime with (tick, px), M = diag(1@px^2/tick^2, -1@1).
        let px2 = px().mul(&px()).unwrap();
        let c2 = px2.div(&tick().mul(&tick()).unwrap()).unwrap();
        let form = Form::new(
            None,
            vec![tick(), px()],
            px2,
            vec![vec![Z::new(1, 4, c2).unwrap(), Z::lit(0).unwrap()], vec![Z::lit(0).unwrap(), Z::new(-1, 4, Grain::one()).unwrap()]],
        )
        .unwrap();
        let space = Space::homogeneous(form, None).unwrap();
        // Rational Lorentz boost [[5/4, 3/4 * tick/px], [3/4 * px/tick, 5/4]].
        let r54 = Rat::ratio(5, 4).unwrap();
        let r34 = Rat::ratio(3, 4).unwrap();
        let t_per_px = tick().div(&px()).unwrap();
        let px_per_t = px().div(&tick()).unwrap();
        let boost = GrainMatrix::new(
            vec![tick(), px()],
            vec![tick(), px()],
            vec![
                vec![(r54, Some(Grain::one())), (r34, Some(t_per_px))],
                vec![(r34, Some(px_per_t)), (r54, Some(Grain::one()))],
            ],
        )
        .unwrap();
        let cert = SymCert::verify(&space, SiteId::HOMOGENEOUS, false, vec![boost], None).unwrap();
        assert_eq!(cert.kind(), &SymKind::Rational { regrain_factor: BigInt::from_i128(4) });

        // 2-site curved loop: 0 -> 1 via I, 1 -> 0 via 90-degree rotation -> nontrivial holonomy!
        let f0 = presets::blue(px()).unwrap();
        let f1 = presets::blue(px()).unwrap();
        let sp2 = Space::new(vec![SiteSpec::new(f0, None).unwrap(), SiteSpec::new(f1, None).unwrap()]).unwrap();
        let axes = vec![px(), px()];
        let id_m = GrainMatrix::new(
            axes.clone(),
            axes.clone(),
            vec![vec![(Rat::ONE, Some(Grain::one())), (Rat::ZERO, None)], vec![(Rat::ZERO, None), (Rat::ONE, Some(Grain::one()))]],
        )
        .unwrap();
        let rot90 = GrainMatrix::new(
            axes.clone(),
            axes,
            vec![vec![(Rat::ZERO, None), (Rat::from_int(-1), Some(Grain::one()))], vec![(Rat::ONE, Some(Grain::one())), (Rat::ZERO, None)]],
        )
        .unwrap();
        let tc = TransportCert::verify(
            &sp2,
            vec![
                TransportEdge { from: SiteId(0), to: SiteId(1), map: id_m },
                TransportEdge { from: SiteId(1), to: SiteId(0), map: rot90 },
            ],
        )
        .unwrap();
        assert!(!tc.is_flat_loop().unwrap());
    }

    #[test]
    fn spread_kind_separation() {
        let fb = presets::blue(px()).unwrap();
        let fr = presets::red(px()).unwrap();
        let u = vec![Z::new(1, 8, px()).unwrap(), Z::new(0, 8, px()).unwrap()];
        let v = vec![Z::new(3, 8, px()).unwrap(), Z::new(4, 8, px()).unwrap()];
        let sb = presets::spread(&fb, SiteId(0), &u, &v).unwrap();
        let sr = presets::spread(&fr, SiteId(0), &u, &v).unwrap();
        assert_eq!(sb.value(), Rat::ratio(16, 25).unwrap());
        assert_eq!(sb.add(&sr).unwrap_err().code, ErrorCode::KindMismatch);
    }
}
