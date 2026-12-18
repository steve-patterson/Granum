//! Generic site-anchored points, kinded measures, and symmetric grain-typed
//! bilinear forms.
//!
//! No geometry presets (`Q_b`, `Q_r`, `Q_g`) live in the kernel. Every spatial
//! point carries a [`SiteId`] and per-axis [`Grain`]s; every symmetric bilinear
//! form [`Form`] checks that nonzero entries satisfy `grain(M[i][j]) == g_Q / (u_i · u_j)`
//! (zero entries adopt the required slot grain automatically).

use super::error::{err, overflow, ErrorCode, KResult};
use super::finset::{index_err, size_err, wide};
use super::grain::{sha256, FormId, Grain, Kind, SiteId};
use super::scalar::{clog2, Tern, MAX_WIDTH, Z};

/// A site-anchored point with per-axis grains `(u_0, ..., u_{n-1})`.
/// Invariant: every coordinate has `Kind::None`.
#[derive(Debug, Clone)]
pub struct Pt {
    site: SiteId,
    coords: Vec<Z>,
}

fn check_unkinded(z: &Z) -> KResult<()> {
    if z.kind() != Kind::None {
        return err(
            ErrorCode::KindMismatch,
            format!("point coordinate must be unkinded, got {:?}", z.kind()),
        );
    }
    Ok(())
}

fn check_site_compat(z: &Z, site: SiteId, what: &str) -> KResult<()> {
    if let Some(s) = z.site() {
        if s != site {
            return err(
                ErrorCode::UndeclaredSymmetry,
                format!("{what}: coordinate anchored at {s} cannot be used at {site} without TransportCert"),
            );
        }
    }
    Ok(())
}

impl Pt {
    /// Per-axis point at `site`. Rejects empty coordinate lists (`WidthMismatch`),
    /// coordinates anchored at a different site (`UndeclaredSymmetry`), or any
    /// coordinate with `Kind != Kind::None` (`KindMismatch`).
    pub fn new(site: SiteId, coords: Vec<Z>) -> KResult<Pt> {
        if coords.is_empty() {
            return err(ErrorCode::WidthMismatch, "point must have dimension >= 1");
        }
        for c in &coords {
            check_site_compat(c, site, "Pt::new")?;
            check_unkinded(c)?;
        }
        Ok(Pt { site, coords })
    }

    /// Homogeneous shorthand (`SiteId::HOMOGENEOUS`).
    pub fn homogeneous(coords: Vec<Z>) -> KResult<Pt> {
        Pt::new(SiteId::HOMOGENEOUS, coords)
    }

    /// Uniform-grain shorthand: verifies all coordinates share one grain (else `GrainMismatch`).
    pub fn uniform(site: SiteId, coords: Vec<Z>) -> KResult<Pt> {
        let pt = Pt::new(site, coords)?;
        let Some(u0) = pt.coords.first().map(Z::grain) else {
            return err(ErrorCode::WidthMismatch, "uniform point: at least one coordinate required");
        };
        for c in pt.coords.iter().skip(1) {
            if c.grain() != u0 {
                return err(
                    ErrorCode::GrainMismatch,
                    format!("uniform point: mixed coordinate grains {} and {}", u0, c.grain()),
                );
            }
        }
        Ok(pt)
    }

    /// Site anchor of this point.
    pub fn site(&self) -> SiteId {
        self.site
    }

    /// Dimension `n`.
    pub fn dim(&self) -> usize {
        self.coords.len()
    }

    /// Coordinate slice.
    pub fn coords(&self) -> &[Z] {
        &self.coords
    }

    /// Per-axis grains `(u_0, ..., u_{n-1})`.
    pub fn axis_grains(&self) -> Vec<Grain> {
        self.coords.iter().map(|c| c.grain().clone()).collect()
    }
}

fn check_same_site(a: &Pt, b: &Pt, op: &str) -> KResult<()> {
    if a.site != b.site {
        return err(
            ErrorCode::UndeclaredSymmetry,
            format!("{op}: cross-site points {} and {} require TransportCert", a.site, b.site),
        );
    }
    Ok(())
}

/// Signed displacement along axis `i` -> `Z` with `Kind::Axis(i)` and `site: Some(a.site)`.
pub fn axis(i: usize, a: &Pt, b: &Pt) -> KResult<Z> {
    check_same_site(a, b, "axis")?;
    if a.dim() != b.dim() {
        return size_err(a.dim(), b.dim());
    }
    let ca = a.coords.get(i).ok_or_else(|| index_err::<Z>(i, a.dim()).err().unwrap_or_else(|| super::error::overflow("axis index")))?;
    let cb = b.coords.get(i).ok_or_else(|| index_err::<Z>(i, b.dim()).err().unwrap_or_else(|| super::error::overflow("axis index")))?;
    Ok(cb.sub(ca)?.with_kind(Kind::Axis(i)).with_site(Some(a.site)))
}

/// Taxicab path count `Σ|b_i - a_i|` -> `Z` with `Kind::Path` and `site: Some(a.site)`.
/// Requires all axes to share one uniform grain (else `GrainMismatch`).
pub fn path(a: &Pt, b: &Pt) -> KResult<Z> {
    check_same_site(a, b, "path")?;
    if a.dim() != b.dim() {
        return size_err(a.dim(), b.dim());
    }
    let Some(u) = a.coords.first().map(Z::grain) else {
        return err(ErrorCode::WidthMismatch, "path: at least one coordinate required");
    };
    let mut w = 0u32;
    let mut total: i128 = 0;
    for (x, y) in a.coords.iter().zip(&b.coords) {
        if x.grain() != u {
            return err(ErrorCode::GrainMismatch, format!("path: mixed coordinate grains {} and {}", u, x.grain()));
        }
        if y.grain() != u {
            return err(ErrorCode::GrainMismatch, format!("path: mixed coordinate grains {} and {}", u, y.grain()));
        }
        let d = y.sub(x)?;
        w = w.max(d.width());
        total = total
            .checked_add(d.value().checked_abs().unwrap_or(i128::MAX))
            .ok_or_else(|| overflow("path"))?;
    }
    let w = w.saturating_add(clog2(wide(a.dim())));
    if w > MAX_WIDTH {
        return Err(overflow("path width exceeds MAX_WIDTH"));
    }
    Ok(Z::new(total, w, u.clone())?.with_kind(Kind::Path).with_site(Some(a.site)))
}

/// A sealed symmetric grain-typed integer bilinear form `M` on axis grains `(u_0, ..., u_{n-1})`
/// producing target quadrance grain `g_Q`.
#[derive(Debug, Clone)]
pub struct Form {
    id: FormId,
    tag: Option<String>,
    axis_grains: Vec<Grain>,
    target_grain: Grain,
    entries: Vec<Vec<Z>>,
}

impl Form {
    /// Construct and seal a symmetric grain-typed bilinear form.
    /// Zero entries (`v == 0`) adopt the required slot grain `g_Q / (u_i · u_j)` automatically.
    pub fn new(
        tag: Option<String>,
        axis_grains: Vec<Grain>,
        target_grain: Grain,
        entries: Vec<Vec<Z>>,
    ) -> KResult<Form> {
        let n = axis_grains.len();
        if n == 0 || entries.len() != n {
            return err(
                ErrorCode::WidthMismatch,
                format!("form dimension mismatch: {n} axis grains vs {} rows", entries.len()),
            );
        }
        for (i, row) in entries.iter().enumerate() {
            if row.len() != n {
                return err(
                    ErrorCode::WidthMismatch,
                    format!("form row {i} has length {}, expected {n}", row.len()),
                );
            }
        }
        let mut normalized: Vec<Vec<Z>> = Vec::with_capacity(n);
        for (i, (row_in, axis_i)) in entries.iter().zip(&axis_grains).enumerate() {
            let mut row_norm = Vec::with_capacity(n);
            for (j, (entry, axis_j)) in row_in.iter().zip(&axis_grains).enumerate() {
                if let Some(s) = entry.site() {
                    return err(
                        ErrorCode::UndeclaredSymmetry,
                        format!("form entry ({i},{j}) must be site-independent, got {s}"),
                    );
                }
                if entry.kind() != Kind::None {
                    return err(
                        ErrorCode::KindMismatch,
                        format!("form entry ({i},{j}) must be unkinded, got {:?}", entry.kind()),
                    );
                }
                let transposed = entries.get(j).and_then(|r| r.get(i)).map_or(entry.value(), Z::value);
                if entry.value() != transposed {
                    return err(
                        ErrorCode::NotCanonical,
                        format!(
                            "form is not symmetric at ({i},{j}): {} vs {}",
                            entry.value(),
                            transposed
                        ),
                    );
                }
                let ui_uj = axis_i.mul(axis_j)?;
                let expected = target_grain.div(&ui_uj)?;
                if entry.value() == 0 {
                    row_norm.push(Z::new(0, entry.width(), expected)?);
                } else {
                    if entry.grain() != &expected {
                        return err(
                            ErrorCode::GrainMismatch,
                            format!(
                                "form entry ({i},{j}) has grain {}, expected {}",
                                entry.grain(),
                                expected
                            ),
                        );
                    }
                    row_norm.push(entry.clone().with_site(None));
                }
            }
            normalized.push(row_norm);
        }

        // Canonical deterministic SHA-256 FormId over (optional_tag, axis_grains, target_grain, entries).
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(b"granum:form:v0.3:");
        match &tag {
            Some(t) => {
                buf.push(1);
                buf.extend_from_slice(&(t.len() as u64).to_be_bytes());
                buf.extend_from_slice(t.as_bytes());
            }
            None => buf.push(0),
        }
        buf.extend_from_slice(&(n as u64).to_be_bytes());
        for g in &axis_grains {
            g.encode_canonical(&mut buf);
        }
        target_grain.encode_canonical(&mut buf);
        for row in &normalized {
            for e in row {
                buf.extend_from_slice(&e.value().to_be_bytes());
            }
        }
        let id = FormId::from_bytes(sha256(&buf));

        Ok(Form { id, tag, axis_grains, target_grain, entries: normalized })
    }

    /// Canonical [`FormId`].
    pub fn id(&self) -> FormId {
        self.id
    }

    /// Optional nominal tag.
    pub fn tag(&self) -> Option<&str> {
        self.tag.as_deref()
    }

    /// Dimension `n`.
    pub fn dim(&self) -> usize {
        self.axis_grains.len()
    }

    /// Axis grains `(u_0, ..., u_{n-1})`.
    pub fn axis_grains(&self) -> &[Grain] {
        &self.axis_grains
    }

    /// Target quadrance grain `g_Q`.
    pub fn target_grain(&self) -> &Grain {
        &self.target_grain
    }

    /// Normalized symmetric matrix entries.
    pub fn entries(&self) -> &[Vec<Z>] {
        &self.entries
    }

    /// Bilinear form `u^T M v` at `site` -> unkinded `Z` at `Some(site)` with grain `target_grain`.
    /// Unit entries (`-1, 0, 1`) multiply via `Z::tern_mul` (adding 0 bits of width),
    /// yielding width `2w + 3` for unit 2D forms on `Z[w]` points.
    pub fn dot_vec(&self, site: SiteId, u: &[Z], v: &[Z]) -> KResult<Z> {
        let n = self.dim();
        if u.len() != n || v.len() != n {
            return err(
                ErrorCode::WidthMismatch,
                format!("dot_vec: expected dim {n}, got ({}, {})", u.len(), v.len()),
            );
        }
        for (i, ((ui, vi), axis_i)) in u.iter().zip(v).zip(&self.axis_grains).enumerate() {
            check_site_compat(ui, site, "dot_vec")?;
            check_site_compat(vi, site, "dot_vec")?;
            check_unkinded(ui)?;
            check_unkinded(vi)?;
            if ui.grain() != axis_i {
                return err(
                    ErrorCode::GrainMismatch,
                    format!("dot_vec: u[{i}] grain {} != axis grain {}", ui.grain(), axis_i),
                );
            }
            if vi.grain() != axis_i {
                return err(
                    ErrorCode::GrainMismatch,
                    format!("dot_vec: v[{i}] grain {} != axis grain {}", vi.grain(), axis_i),
                );
            }
        }
        let mut terms: Vec<Z> = Vec::new();
        for (row, ui) in self.entries.iter().zip(u) {
            for (m, vj) in row.iter().zip(v) {
                if m.value() == 0 {
                    continue;
                }
                let uv = ui.mul(vj)?;
                let term = match m.value() {
                    1 => Z::new(uv.value(), uv.width(), self.target_grain.clone())?,
                    -1 => Z::new(uv.value(), uv.width(), self.target_grain.clone())?.tern_mul(Tern::Neg),
                    _ => m.mul(&uv)?,
                };
                terms.push(term);
            }
        }
        if terms.is_empty() {
            return Ok(Z::new(0, 1, self.target_grain.clone())?.with_site(Some(site)));
        }
        // Balanced binary-tree reduction adds clog2(k) bits instead of k - 1.
        let mut cur = terms;
        while cur.len() > 1 {
            let mut next = Vec::with_capacity(cur.len().saturating_add(1) / 2);
            let mut it = cur.into_iter();
            while let Some(a) = it.next() {
                match it.next() {
                    Some(b) => next.push(a.add(&b)?),
                    None => next.push(a),
                }
            }
            cur = next;
        }
        let acc = cur
            .into_iter()
            .next()
            .unwrap_or(Z::new(0, 1, self.target_grain.clone())?);
        Ok(acc.with_site(Some(site)))
    }

    /// Quadrance `v^T M v` at `site` -> `Z` with `Kind::Quad(self.id)` and `site: Some(site)`.
    pub fn quad_vec(&self, site: SiteId, v: &[Z]) -> KResult<Z> {
        Ok(self.dot_vec(site, v, v)?.with_kind(Kind::Quad(self.id)))
    }

    /// Quadrance `(b - a)^T M (b - a)` between two points at the same site.
    /// Fails with `UndeclaredSymmetry` if `a.site() != b.site()`.
    pub fn quad(&self, a: &Pt, b: &Pt) -> KResult<Z> {
        check_same_site(a, b, "quad")?;
        if a.dim() != self.dim() || b.dim() != self.dim() {
            return err(
                ErrorCode::WidthMismatch,
                format!("quad: form dim {} vs points ({}, {})", self.dim(), a.dim(), b.dim()),
            );
        }
        let mut diff = Vec::with_capacity(self.dim());
        for (x, y) in a.coords.iter().zip(&b.coords) {
            diff.push(y.sub(x)?);
        }
        self.quad_vec(a.site, &diff)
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

    fn blue_form(u: Grain) -> Form {
        let u2 = u.mul(&u).unwrap();
        let one = Z::lit(1).unwrap();
        let zero = Z::lit(0).unwrap();
        Form::new(None, vec![u.clone(), u], u2, vec![vec![one.clone(), zero.clone()], vec![zero, one]]).unwrap()
    }

    fn red_form(u: Grain) -> Form {
        let u2 = u.mul(&u).unwrap();
        let one = Z::lit(1).unwrap();
        let neg = Z::lit(-1).unwrap();
        let zero = Z::lit(0).unwrap();
        Form::new(None, vec![u.clone(), u], u2, vec![vec![one, zero.clone()], vec![zero, neg]]).unwrap()
    }

    #[test]
    fn quadrance_widths_and_kind_separation() {
        let a = Pt::uniform(SiteId::HOMOGENEOUS, vec![Z::new(0, 8, px()).unwrap(), Z::new(0, 8, px()).unwrap()]).unwrap();
        let b = Pt::uniform(SiteId::HOMOGENEOUS, vec![Z::new(3, 8, px()).unwrap(), Z::new(4, 8, px()).unwrap()]).unwrap();
        let fb = blue_form(px());
        let fr = red_form(px());
        let qb = fb.quad(&a, &b).unwrap();
        let qr = fr.quad(&a, &b).unwrap();
        assert_eq!((qb.value(), qb.width(), qb.kind()), (25, 19, Kind::Quad(fb.id())));
        assert_eq!((qr.value(), qr.width(), qr.kind()), (-7, 19, Kind::Quad(fr.id())));
        // RJ-18: Q_b + Q_r is KindMismatch.
        assert_eq!(qb.add(&qr).unwrap_err().code, ErrorCode::KindMismatch);
        // Axis(0) vs Axis(1) is KindMismatch.
        let ax0 = axis(0, &a, &b).unwrap();
        let ax1 = axis(1, &a, &b).unwrap();
        assert_eq!(ax0.add(&ax1).unwrap_err().code, ErrorCode::KindMismatch);
        // Path works on uniform grain.
        let p = path(&a, &b).unwrap();
        assert_eq!((p.value(), p.width(), p.kind()), (7, 10, Kind::Path));
    }

    #[test]
    fn mixed_grain_spacetime_form_and_site_isolation() {
        let px2 = px().mul(&px()).unwrap();
        let c2_grain = px2.div(&tick().mul(&tick()).unwrap()).unwrap();
        let m_tt = Z::new(1, 4, c2_grain).unwrap();
        let m_xx = Z::new(-1, 4, Grain::one()).unwrap();
        let z0 = Z::lit(0).unwrap();
        let mink = Form::new(
            Some("spacetime_1p1".to_string()),
            vec![tick(), px()],
            px2.clone(),
            vec![vec![m_tt, z0.clone()], vec![z0, m_xx]],
        )
        .unwrap();

        let p0 = Pt::new(SiteId(0), vec![Z::new(0, 8, tick()).unwrap(), Z::new(0, 8, px()).unwrap()]).unwrap();
        let p1 = Pt::new(SiteId(0), vec![Z::new(5, 8, tick()).unwrap(), Z::new(3, 8, px()).unwrap()]).unwrap();
        let q0 = mink.quad(&p0, &p1).unwrap();
        assert_eq!(q0.value(), 16);
        assert_eq!(q0.grain(), &px2);
        assert_eq!(q0.site(), Some(SiteId(0)));

        // Path rejects mixed-grain points.
        assert_eq!(path(&p0, &p1).unwrap_err().code, ErrorCode::GrainMismatch);

        // Cross-site points fail closed with UndeclaredSymmetry.
        let q_pt = Pt::new(SiteId(1), vec![Z::new(1, 8, tick()).unwrap(), Z::new(1, 8, px()).unwrap()]).unwrap();
        assert_eq!(mink.quad(&p0, &q_pt).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
        assert_eq!(axis(0, &p0, &q_pt).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
    }
}
